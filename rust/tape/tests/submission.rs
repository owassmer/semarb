//! Submissions: statements another process hands the tape's one appender, written on their
//! channel as the appender's own records, and refused on any channel it was not opened to take.

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tape::directory::{Next, Reader};
use tape::receipt::{self, Clock, Settings};
use tape::record::{Digest, Record, Run, RunId, Seq, Stamp, What};
use tape::submission::{NotWritten, Submitter, SOCKET};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!("semarb-sub-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

fn clock() -> Clock {
    let began = Instant::now();
    Arc::new(move || Stamp {
        wall_ns: u64::try_from(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        )
        .unwrap(),
        monotonic_ns: u64::try_from(began.elapsed().as_nanos()).unwrap(),
    })
}

fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "std::time::Instant, nanoseconds since the test began".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 1 << 20,
        mark_every: Duration::from_millis(5),
        hold_bytes: 64 << 20,
        feeds: 0,
    }
}

fn records(directory: &Path) -> Vec<Record> {
    let mut reader = Reader::open(directory);
    let mut records = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => records.push(record),
            Next::Marked { .. } => {}
            Next::End(_) => return records,
        }
    }
}

const INSTRUCTIONS: &str = "desk/instructions";
const MANDATES: &str = "principal/statements";

/// A statement submitted on a channel the appender takes is written as the appender's own
/// record on that channel, with the statement's bytes, at the place the answer names.
#[test]
fn a_statement_submitted_is_the_appender_s_record_on_its_channel() {
    let directory = scratch("written");
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock()).unwrap();
    let appender = tape.receipt().run();
    let submissions = tape
        .take_submissions(vec![INSTRUCTIONS.to_owned(), MANDATES.to_owned()])
        .unwrap();
    let mut submitter = Submitter::connect(&directory).unwrap();
    let first = submitter.submit(INSTRUCTIONS, b"an instruction").unwrap();
    let second = submitter.submit(MANDATES, b"").unwrap();
    assert!(second > first);
    submissions.close().unwrap();
    tape.close().unwrap();
    let all = records(&directory);
    let at = |seq: Seq| all.iter().find(|record| record.seq == seq).unwrap();
    assert_eq!(
        at(first).what,
        What::Stated {
            run: appender,
            channel: INSTRUCTIONS.to_owned(),
            bytes: b"an instruction".to_vec(),
        }
    );
    // A statement may be of no bytes.
    assert_eq!(
        at(second).what,
        What::Stated {
            run: appender,
            channel: MANDATES.to_owned(),
            bytes: Vec::new(),
        }
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// A submission on a channel the appender was not opened to take is refused, and nothing of it
/// is written: a submitter cannot write on the appender's own channels.
#[test]
fn a_submission_on_a_channel_not_taken_is_refused_and_not_written() {
    let directory = scratch("refused");
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock()).unwrap();
    let submissions = tape
        .take_submissions(vec![INSTRUCTIONS.to_owned()])
        .unwrap();
    let mut submitter = Submitter::connect(&directory).unwrap();
    for channel in ["tape/held", "custodian/tie", "desk/instructions "] {
        match submitter.submit(channel, b"forged") {
            Err(NotWritten::Refused(why)) => assert!(why.len() > channel.len(), "{why}"),
            other => panic!("{channel}: {other:?}"),
        }
    }
    // The connection still serves a submission that is taken.
    let taken = submitter.submit(INSTRUCTIONS, b"taken").unwrap();
    submissions.close().unwrap();
    tape.close().unwrap();
    let stated: Vec<(Seq, String)> = records(&directory)
        .into_iter()
        .filter_map(|record| match record.what {
            What::Stated { channel, .. } => Some((record.seq, channel)),
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. } => None,
        })
        .collect();
    assert_eq!(stated, [(taken, INSTRUCTIONS.to_owned())]);
    fs::remove_dir_all(&directory).unwrap();
}

/// Submitters on connections of their own are each written in the order each submitted.
#[test]
fn each_submitter_s_statements_are_written_in_its_order() {
    let directory = scratch("order");
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock()).unwrap();
    let submissions = tape
        .take_submissions(vec![INSTRUCTIONS.to_owned()])
        .unwrap();
    let threads: Vec<_> = (0..4u8)
        .map(|submitter_number| {
            let directory = directory.clone();
            thread::spawn(move || {
                let mut submitter = Submitter::connect(&directory).unwrap();
                (0..50u8)
                    .map(|n| {
                        submitter
                            .submit(INSTRUCTIONS, &[submitter_number, n])
                            .unwrap()
                    })
                    .collect::<Vec<Seq>>()
            })
        })
        .collect();
    let answered: Vec<Vec<Seq>> = threads
        .into_iter()
        .map(|handle| handle.join().unwrap())
        .collect();
    submissions.close().unwrap();
    tape.close().unwrap();
    let all = records(&directory);
    for (submitter_number, seqs) in answered.iter().enumerate() {
        assert!(seqs.windows(2).all(|pair| pair[0] < pair[1]));
        for (n, seq) in seqs.iter().enumerate() {
            let record = all.iter().find(|record| record.seq == *seq).unwrap();
            let expected = [
                u8::try_from(submitter_number).unwrap(),
                u8::try_from(n).unwrap(),
            ];
            assert!(
                matches!(&record.what, What::Stated { bytes, .. } if bytes[..] == expected[..])
            );
        }
    }
    fs::remove_dir_all(&directory).unwrap();
}

/// The socket is in the tape's directory, only its user may open it, a socket a stopped
/// appender left is replaced, and closing removes it.
#[test]
fn the_socket_is_the_appender_s_alone_and_goes_with_it() {
    let directory = scratch("socket");
    fs::create_dir_all(&directory).unwrap();
    // What a stopped appender left at the socket's place.
    fs::write(directory.join(SOCKET), b"left").unwrap();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock()).unwrap();
    let submissions = tape
        .take_submissions(vec![INSTRUCTIONS.to_owned()])
        .unwrap();
    assert_eq!(submissions.path(), directory.join(SOCKET));
    let mode = fs::metadata(submissions.path())
        .unwrap()
        .permissions()
        .mode();
    assert_eq!(mode & 0o777, 0o600);
    let mut submitter = Submitter::connect(&directory).unwrap();
    assert!(submitter.submit(INSTRUCTIONS, b"x").is_ok());
    submissions.close().unwrap();
    assert!(!directory.join(SOCKET).try_exists().unwrap());
    assert!(Submitter::connect(&directory).is_err());
    // The tape's reader passes over the socket's place: it is not named as a segment is.
    tape.close().unwrap();
    assert!(records(&directory)
        .iter()
        .any(|record| matches!(record.what, What::Stopped { run, by } if run == by && run == RunId(Seq(0)))));
    fs::remove_dir_all(&directory).unwrap();
}
