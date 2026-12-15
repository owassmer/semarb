//! Keep a replacement read-only until it has checked the same checkpoint
//! and the outgoing process (including its reaction threads) has exited.
use super::load_seed_evidence;
use std::fs::File;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

static OWNER: OnceLock<File> = OnceLock::new();

fn acquire(tape: &Path) -> Result<File, String> {
    // The directory inode is stable across checkpoint renames. Capture
    // locks its own LOCK file; only live decision writers lock the directory.
    let file = File::open(tape).map_err(|e| e.to_string())?;
    file.try_lock()
        .map_err(|e| format!("live decision ownership: {e}"))?;
    Ok(file)
}

pub(super) fn own(tape: &Path) -> Result<(), String> {
    OWNER
        .set(acquire(tape)?)
        .map_err(|_| "already owns execution".to_owned())
}

pub(super) struct Standby {
    socket: UnixStream,
    path: PathBuf,
    digest: String,
    first_ns: u64,
}

pub(super) fn start(
    endpoint: Option<PathBuf>,
    state: &Path,
    seed: Option<&super::SeedEvidence>,
) -> Result<Option<Standby>, String> {
    let Some(endpoint) = endpoint else {
        return Ok(None);
    };
    let seed = seed.ok_or("standby requires a live checkpoint")?;
    let socket = UnixStream::connect(endpoint).map_err(|e| e.to_string())?;
    Ok(Some(Standby {
        socket,
        path: state.to_owned(),
        digest: seed.digest.clone(),
        first_ns: seed.source.first_ns,
    }))
}

impl Standby {
    pub(super) fn activate(mut self, tape: &Path, first_ns: u64, cut: u64) -> Result<(), String> {
        if first_ns != self.first_ns {
            return Err("standby checkpoint belongs to a different tape".to_owned());
        }
        let ready = serde_json::json!({"cut": cut, "digest": self.digest});
        writeln!(self.socket, "{ready}").map_err(|e| e.to_string())?;
        let mut command = [0; 1];
        self.socket
            .read_exact(&mut command)
            .map_err(|e| e.to_string())?;
        if command != *b"+" {
            return Err("standby activation cancelled".to_owned());
        }
        own(tape)?;
        if load_seed_evidence(&self.path)?.digest != self.digest {
            return Err("checkpoint changed during handoff".to_owned());
        }
        self.socket.write_all(b"+").map_err(|e| e.to_string())
    }
}

/// The reload helper takes the same lock before checking the final
/// checkpoint, so it cannot interrupt a decision between WAL and seed.
pub(super) fn publishing(tape: &Path) -> Result<File, String> {
    if OWNER.get().is_none() {
        return Err("standby cannot publish".to_owned());
    }
    let file = File::options()
        .create(true)
        .append(true)
        .open(tape.join("decision-publish.lock"))
        .map_err(|e| e.to_string())?;
    file.lock().map_err(|e| e.to_string())?;
    Ok(file)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_one_process_can_own_a_tape_even_across_seed_replacement() {
        let tape = std::env::temp_dir().join(format!("sa-owner-{}", std::process::id()));
        std::fs::create_dir_all(&tape).expect("directory");
        let owner = acquire(&tape).expect("first owner");
        std::fs::write(tape.join("next"), b"new").expect("stage");
        std::fs::rename(tape.join("next"), tape.join("state")).expect("rename");
        assert!(acquire(&tape).is_err());
        drop(owner);
        assert!(acquire(&tape).is_ok());
        std::fs::remove_dir_all(tape).expect("cleanup");
    }
}
