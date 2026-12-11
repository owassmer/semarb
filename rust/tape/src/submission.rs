//! Local mode-0600 Unix domain socket boundary between key-less `desk` and key-holding `capture`.

use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Socket filename inside a tape directory.
pub const SOCKET_NAME: &str = "submissions";
/// Independent derived-record lane. Persisting shadow decisions must never require order
/// authorization or occupy the order admission queue.
pub const DECISIONS_SOCKET_NAME: &str = "decisions";

/// Maximum size of one submission message (4 MiB).
const MAX_SUBMISSION_BYTES: usize = 4 * 1024 * 1024;
/// The derived-record lane accepts up to the tape's record bound. The order lane keeps its own
/// smaller wire-message bound; whole-view witnesses do not occupy the order admission queue.
const MAX_DECISION_BYTES: usize = crate::record::MAX_ENVELOPE_BYTES;
/// Maximum size of one reply message (64 KiB).
const MAX_REPLY_BYTES: usize = 64 * 1024;
/// Bounded socket I/O timeout so a stalled client can never hang `order-boundary` or shutdown.
const IO_TIMEOUT: Duration = Duration::from_secs(5);

/// Accepted submission awaiting validation, WAL commit, and explicit acknowledgement reply.
pub struct PendingSubmission {
    pub payload: Vec<u8>,
    stream: UnixStream,
}

impl PendingSubmission {
    /// Reply to the submitting client with explicit status (`accepted`) and detail message.
    pub fn reply(mut self, accepted: bool, detail: &str) -> io::Result<()> {
        let detail_bytes = detail.as_bytes();
        let trimmed = if detail_bytes.len() > MAX_REPLY_BYTES {
            &detail_bytes[..MAX_REPLY_BYTES]
        } else {
            detail_bytes
        };
        let len = u32::try_from(trimmed.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "reply too long"))?;
        self.stream.write_all(&[if accepted { 1u8 } else { 0u8 }])?;
        self.stream.write_all(&len.to_le_bytes())?;
        self.stream.write_all(trimmed)?;
        self.stream.flush()
    }
}

/// Listener owned by `capture` to accept order intents or durable forecasts from `desk`.
pub struct Submissions {
    path: PathBuf,
    listener: UnixListener,
    max_bytes: usize,
}

impl Submissions {
    pub fn bind(tape_dir: &Path) -> io::Result<Self> {
        Self::bind_at(tape_dir, SOCKET_NAME, MAX_SUBMISSION_BYTES)
    }

    pub fn bind_decisions(tape_dir: &Path) -> io::Result<Self> {
        Self::bind_at(tape_dir, DECISIONS_SOCKET_NAME, MAX_DECISION_BYTES)
    }

    fn bind_at(tape_dir: &Path, name: &str, max_bytes: usize) -> io::Result<Self> {
        fs::create_dir_all(tape_dir)?;
        let _ = fs::set_permissions(tape_dir, fs::Permissions::from_mode(0o700));
        let path = tape_dir.join(name);
        if path.exists() {
            let _ = fs::remove_file(&path);
        }
        let listener = UnixListener::bind(&path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?;
        listener.set_nonblocking(true)?;
        Ok(Self {
            path,
            listener,
            max_bytes,
        })
    }

    /// Non-blocking accept of one length-prefixed submission payload. The caller MUST validate
    /// and WAL-commit before calling [`PendingSubmission::reply`].
    pub fn try_accept(&self) -> io::Result<Option<PendingSubmission>> {
        match self.listener.accept() {
            Ok((mut stream, _)) => {
                stream.set_nonblocking(false)?;
                stream.set_read_timeout(Some(IO_TIMEOUT))?;
                stream.set_write_timeout(Some(IO_TIMEOUT))?;
                let mut len_buf = [0u8; 4];
                stream.read_exact(&mut len_buf)?;
                let len = usize::try_from(u32::from_le_bytes(len_buf)).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "submission length overflow")
                })?;
                if len > self.max_bytes {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "submission exceeds maximum size",
                    ));
                }
                let mut payload = vec![0u8; len];
                stream.read_exact(&mut payload)?;
                Ok(Some(PendingSubmission { payload, stream }))
            }
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => Ok(None),
            Err(err) => Err(err),
        }
    }
}

impl Drop for Submissions {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Client used by `desk` to submit a payload to `capture`.
pub struct Submitter {
    path: PathBuf,
    max_bytes: usize,
}

impl Submitter {
    pub fn new(tape_dir: &Path) -> Self {
        Self {
            path: tape_dir.join(SOCKET_NAME),
            max_bytes: MAX_SUBMISSION_BYTES,
        }
    }

    pub fn decisions(tape_dir: &Path) -> Self {
        Self {
            path: tape_dir.join(DECISIONS_SOCKET_NAME),
            max_bytes: MAX_DECISION_BYTES,
        }
    }

    /// Submit `payload` and wait for `capture`'s post-validation, post-WAL reply.
    pub fn send(&self, payload: &[u8]) -> io::Result<String> {
        if payload.len() > self.max_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "submission exceeds maximum size",
            ));
        }
        let len = u32::try_from(payload.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "submission length overflow")
        })?;
        let mut stream = UnixStream::connect(&self.path)?;
        stream.set_read_timeout(Some(Duration::from_secs(20)))?;
        stream.set_write_timeout(Some(IO_TIMEOUT))?;
        stream.write_all(&len.to_le_bytes())?;
        stream.write_all(payload)?;
        stream.flush()?;
        let mut status = [0u8; 1];
        stream.read_exact(&mut status)?;
        let mut rlen_buf = [0u8; 4];
        stream.read_exact(&mut rlen_buf)?;
        let rlen = usize::try_from(u32::from_le_bytes(rlen_buf))
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "reply length overflow"))?;
        if rlen > MAX_REPLY_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "reply exceeds maximum size",
            ));
        }
        let mut detail = vec![0u8; rlen];
        stream.read_exact(&mut detail)?;
        let text = String::from_utf8(detail)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("utf8: {err}")))?;
        if status[0] != 1 {
            return Err(io::Error::other(format!("submission refused: {text}")));
        }
        Ok(text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::now;

    #[test]
    fn submission_roundtrip_waits_for_explicit_reply() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-sub-test-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ));
        fs::create_dir_all(&dir).expect("mkdir");
        let server = Submissions::bind(&dir).expect("bind");
        let client = Submitter::new(&dir);
        let handle = std::thread::spawn(move || client.send(b"hello-order"));
        let pending = loop {
            if let Some(sub) = server.try_accept().expect("accept") {
                break sub;
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        };
        assert_eq!(pending.payload, b"hello-order");
        pending.reply(true, "accepted").expect("reply");
        let detail = handle.join().expect("join").expect("send");
        assert_eq!(detail, "accepted");
        let _ = fs::remove_dir_all(&dir);
    }
}
