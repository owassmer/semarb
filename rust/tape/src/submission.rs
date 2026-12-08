//! Submissions: statements another process on the host hands the tape's one appender.
//!
//! One process appends to a tape. Another process (the desk that decides, the principal's
//! signer) puts a statement on it by submitting the statement to that process: the channel the
//! statement is on, and its bytes. The appender writes each as a record of its own, a
//! `What::Stated` on that channel, stamped when it took the submission, and answers with the
//! record's number. The number locates the record in the tape's order, and is not evidence that
//! the record is on the tape: that is a reader being given it, after a mark covers it, which is
//! what the submitter's own fold of the tape reads. It takes submissions only on the channels it was opened with, so nothing
//! submitted is written on a channel of the appender's own. Who made a statement is not the
//! appender's to say: it is the signature the statement carries, which intake verifies.
//!
//! Submissions arrive on a Unix domain socket in the tape's directory, at the name [`SOCKET`],
//! which only the appender's user may open. The tape's lock holds that place for the appender,
//! so a socket file found there when the tape is taken is one its last appender left.
//!
//! A submission is a frame: its length (a `u32`, little-endian, at most [`ITEM_BYTES`]), then the
//! channel (a string) and the statement's bytes, which run to the frame's end. Its answer is a
//! frame: the byte 0 and the record's number (a varint), or the byte 1 and why the statement was
//! not written (a string). A connection carries any number of submissions, each answered before
//! the next is read.

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};

use crate::encoding::{put_string, put_varint, Fault, In};
use crate::receipt::Receipt;
use crate::record::{Seq, What};
use crate::segment::{self, ITEM_BYTES};

/// The name of the socket in the tape's directory.
pub const SOCKET: &str = "submissions";

const WRITTEN: u8 = 0;
const REFUSED: u8 = 1;

/// An appender taking submissions, for as long as this lives.
pub struct Submissions {
    path: PathBuf,
    stop: Arc<AtomicBool>,
    accepting: Option<JoinHandle<io::Result<()>>>,
}

impl Submissions {
    /// Take submissions on these channels, at the socket in the tape's directory, writing each
    /// through this receipt.
    pub(crate) fn open(
        directory: &Path,
        receipt: Receipt,
        channels: Vec<String>,
    ) -> io::Result<Submissions> {
        let path = directory.join(SOCKET);
        // A socket the last appender left: the lock is ours, so nobody else takes submissions here.
        match fs::remove_file(&path) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
        let listener = UnixListener::bind(&path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?;
        let stop = Arc::new(AtomicBool::new(false));
        let channels: Arc<BTreeSet<String>> = Arc::new(channels.into_iter().collect());
        let accepting = {
            let stop = stop.clone();
            thread::Builder::new()
                .name("tape submissions".to_owned())
                .spawn(move || accept(&listener, &receipt, &channels, &stop))?
        };
        Ok(Submissions {
            path,
            stop,
            accepting: Some(accepting),
        })
    }

    /// The socket submissions arrive on.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Take no more submissions, and remove the socket. A submitter already connected is
    /// answered until it closes its connection.
    pub fn close(mut self) -> io::Result<()> {
        self.stop_accepting()
    }

    fn stop_accepting(&mut self) -> io::Result<()> {
        let Some(accepting) = self.accepting.take() else {
            return Ok(());
        };
        self.stop.store(true, Ordering::SeqCst);
        // The accepting thread waits in accept: a connection wakes it, and it sees the stop.
        let woken = UnixStream::connect(&self.path);
        let accepted = accepting
            .join()
            .map_err(|_| io::Error::other("the thread taking submissions panicked"))?;
        let removed = fs::remove_file(&self.path);
        woken?;
        accepted?;
        removed
    }
}

impl Drop for Submissions {
    /// Dropped without being closed, it takes no more submissions all the same. What `close`
    /// would have said of stopping is not observable here.
    fn drop(&mut self) {
        match self.stop_accepting() {
            Ok(()) | Err(_) => {}
        }
    }
}

/// Accept submitters until told to stop, each served on a thread of its own.
fn accept(
    listener: &UnixListener,
    receipt: &Receipt,
    channels: &Arc<BTreeSet<String>>,
    stop: &AtomicBool,
) -> io::Result<()> {
    for connection in listener.incoming() {
        if stop.load(Ordering::SeqCst) {
            return Ok(());
        }
        let stream = connection?;
        let receipt = receipt.clone();
        let channels = channels.clone();
        // A connection that fails ends with its submitter, who finds it closed.
        thread::Builder::new()
            .name("tape submitter".to_owned())
            .spawn(move || serve(stream, &receipt, &channels))?;
    }
    Ok(())
}

/// Take a submitter's statements in order, and answer each, until it closes its connection.
fn serve(mut stream: UnixStream, receipt: &Receipt, channels: &BTreeSet<String>) -> io::Result<()> {
    while let Some(frame) = read_frame(&mut stream)? {
        let answer = match submission_of(&frame) {
            Ok((channel, statement)) => write_statement(receipt, channels, &channel, statement),
            Err(fault) => Answer::Refused(format!("not a submission: {fault:?}")),
        };
        write_frame(&mut stream, &answer.bytes())?;
    }
    Ok(())
}

/// The channel and the statement a submission's frame holds.
fn submission_of(frame: &[u8]) -> Result<(String, &[u8]), Fault> {
    let mut input = In { bytes: frame };
    let channel = input.string()?;
    Ok((channel, input.rest()))
}

/// Write a statement, where it is on a channel taken and has a place in a record.
fn write_statement(
    receipt: &Receipt,
    channels: &BTreeSet<String>,
    channel: &str,
    statement: &[u8],
) -> Answer {
    if !channels.contains(channel) {
        return Answer::Refused(format!(
            "this tape takes no submission on the channel {channel}"
        ));
    }
    let stated = What::Stated {
        run: receipt.run(),
        channel: channel.to_owned(),
        bytes: statement.to_vec(),
    };
    // A statement from another process is answered: one with no place in a segment is refused
    // here, and never handed over.
    if !segment::has_place(&stated) {
        return Answer::Refused("a statement with no place in a record of 2^28 bytes".to_owned());
    }
    match receipt.hand_over(stated, receipt.stamp()) {
        Ok(seq) => Answer::Written(seq),
        Err(shut) => Answer::Refused(shut.to_string()),
    }
}

/// What the appender answers a submission.
enum Answer {
    Written(Seq),
    Refused(String),
}

impl Answer {
    fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Answer::Written(seq) => {
                out.push(WRITTEN);
                put_varint(&mut out, seq.0);
            }
            Answer::Refused(why) => {
                out.push(REFUSED);
                put_string(&mut out, why);
            }
        }
        out
    }
}

/// The next frame, or none where the connection closed at a frame's boundary.
fn read_frame(stream: &mut impl Read) -> io::Result<Option<Vec<u8>>> {
    let mut length = [0u8; 4];
    let mut got = 0;
    while got < length.len() {
        match stream.read(&mut length[got..]) {
            Ok(0) if got == 0 => return Ok(None),
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "the connection closed inside a frame's length",
                ))
            }
            Ok(read) => got += read,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    let length = usize::try_from(u32::from_le_bytes(length))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "a frame longer than memory"))?;
    if length > ITEM_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "a frame over 2^28 bytes",
        ));
    }
    let mut body = vec![0u8; length];
    stream.read_exact(&mut body)?;
    Ok(Some(body))
}

fn write_frame(stream: &mut impl Write, body: &[u8]) -> io::Result<()> {
    let length = u32::try_from(body.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "a frame over 2^32 bytes"))?;
    stream.write_all(&length.to_le_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

/// Why a submitted statement is not known to be written.
#[derive(Debug)]
pub enum NotWritten {
    /// The appender refused it, and says why. Nothing was written.
    Refused(String),
    /// The connection failed. Whether the statement was written is not known: the tape says.
    Io(io::Error),
    /// The answer is not of the form an answer has.
    Answer(Fault),
}

impl fmt::Display for NotWritten {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotWritten::Refused(why) => write!(f, "refused: {why}"),
            NotWritten::Io(error) => write!(f, "the connection failed: {error}"),
            NotWritten::Answer(fault) => write!(f, "an answer not of its form: {fault:?}"),
        }
    }
}

impl std::error::Error for NotWritten {}

/// A connection to a tape's appender, on which to submit statements.
pub struct Submitter {
    stream: UnixStream,
}

impl Submitter {
    /// Connect to the appender of the tape in this directory.
    pub fn connect(directory: &Path) -> io::Result<Submitter> {
        Ok(Submitter {
            stream: UnixStream::connect(directory.join(SOCKET))?,
        })
    }

    /// Submit a statement on a channel, and wait for the number of the record that holds it in the
    /// tape's order. That the record is on the tape is what a reader of the tape is given.
    pub fn submit(&mut self, channel: &str, statement: &[u8]) -> Result<Seq, NotWritten> {
        let mut body = Vec::with_capacity(channel.len() + statement.len() + 10);
        put_string(&mut body, channel);
        body.extend_from_slice(statement);
        write_frame(&mut self.stream, &body).map_err(NotWritten::Io)?;
        let Some(answer) = read_frame(&mut self.stream).map_err(NotWritten::Io)? else {
            return Err(NotWritten::Io(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "the appender closed the connection before answering",
            )));
        };
        let mut input = In { bytes: &answer };
        let answered = match input.byte().map_err(NotWritten::Answer)? {
            WRITTEN => Ok(Seq(input.varint().map_err(NotWritten::Answer)?)),
            REFUSED => Err(NotWritten::Refused(
                input.string().map_err(NotWritten::Answer)?,
            )),
            other => return Err(NotWritten::Answer(Fault::Tag(other))),
        };
        input.end().map_err(NotWritten::Answer)?;
        answered
    }
}
