//! Local mode-0600 Unix domain socket boundary between key-less `desk` and key-holding `capture`.

use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};

/// Socket filename inside a tape directory.
pub const SOCKET_NAME: &str = "submissions";

/// Maximum size of one submission message (4 MiB).
const MAX_SUBMISSION_BYTES: usize = 4 * 1024 * 1024;

/// Listener owned by `capture` to accept order intents or durable forecasts from `desk`.
pub struct Submissions {
    path: PathBuf,
    listener: UnixListener,
}

impl Submissions {
    pub fn bind(tape_dir: &Path) -> io::Result<Self> {
        let path = tape_dir.join(SOCKET_NAME);
        if path.exists() {
            let _ = fs::remove_file(&path);
        }
        let listener = UnixListener::bind(&path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?;
        listener.set_nonblocking(true)?;
        Ok(Self { path, listener })
    }

    /// Non-blocking accept of one length-prefixed submission payload.
    pub fn try_accept(&self) -> io::Result<Option<Vec<u8>>> {
        match self.listener.accept() {
            Ok((mut stream, _)) => {
                stream.set_nonblocking(false)?;
                let mut len_buf = [0u8; 4];
                stream.read_exact(&mut len_buf)?;
                let len = usize::try_from(u32::from_le_bytes(len_buf)).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "submission length overflow")
                })?;
                if len > MAX_SUBMISSION_BYTES {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "submission exceeds maximum size",
                    ));
                }
                let mut payload = vec![0u8; len];
                stream.read_exact(&mut payload)?;
                stream.write_all(&[1u8])?;
                Ok(Some(payload))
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
}

impl Submitter {
    pub fn new(tape_dir: &Path) -> Self {
        Self {
            path: tape_dir.join(SOCKET_NAME),
        }
    }

    pub fn send(&self, payload: &[u8]) -> io::Result<()> {
        if payload.len() > MAX_SUBMISSION_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "submission exceeds maximum size",
            ));
        }
        let len = u32::try_from(payload.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "submission length overflow")
        })?;
        let mut stream = UnixStream::connect(&self.path)?;
        stream.write_all(&len.to_le_bytes())?;
        stream.write_all(payload)?;
        let mut ack = [0u8; 1];
        stream.read_exact(&mut ack)?;
        if ack[0] != 1 {
            return Err(io::Error::other("submission not acknowledged"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::now;

    #[test]
    fn submission_roundtrip_over_unix_socket() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-sub-test-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ));
        fs::create_dir_all(&dir).expect("mkdir");
        let server = Submissions::bind(&dir).expect("bind");
        let client = Submitter::new(&dir);
        let handle = std::thread::spawn(move || client.send(b"hello-order"));
        let received = loop {
            if let Some(bytes) = server.try_accept().expect("accept") {
                break bytes;
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        };
        handle.join().expect("join").expect("send");
        assert_eq!(received, b"hello-order");
        let _ = fs::remove_dir_all(&dir);
    }
}
