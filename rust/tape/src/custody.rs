//! The custody file: what makes an order's record durable before its order is sent, without the
//! market's bytes.
//!
//! A record this process appends durably (an intent, an outcome, the word, a recorded decision,
//! a run's first and last record) takes its place in the tape's one sequence at once and is
//! written to the tape in that place by the disk's thread, behind every receipt sequenced before
//! it. What its caller waits for is this file: the record's envelope appended here and synced, a
//! few hundred bytes on a file nothing else writes. So an order's durability costs one small
//! sync, whatever market data is still on its way to the disk.
//!
//! The file is the tape's write-ahead for those records alone. When a tape is opened, a record
//! here that the tape does not hold (the process ended between this file's sync and the disk
//! thread reaching the record) is appended to the tape before anything else is sequenced, and
//! the file is emptied: the tape then holds every record whose caller was told it was durable.
//! Such a record keeps its own bytes; the receipts sequenced before it that the disk never
//! wrote are lost with the process, as they are in any such ending.

use std::fs::{File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::Arc;

use crate::record::{decode_body, encode_envelope, Envelope};
use crate::sha256::Sha256;

const NAME: &str = "write_ahead";

/// The digest that closes each record: over its framed envelope.
fn digest(framed: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(framed);
    hash.finalize()
}

pub(crate) struct Custody {
    file: File,
}

impl Custody {
    /// The custody file of the tape at `dir` and the records it holds, where the tape has one:
    /// `None` for a tape no live writer has written.
    pub(crate) fn held(dir: &Path) -> io::Result<Option<(Custody, Vec<Envelope>)>> {
        if dir.join(NAME).try_exists()? {
            Self::open(dir).map(Some)
        } else {
            Ok(None)
        }
    }

    /// Open the custody file of the tape at `dir`, and every whole record it holds, in the order
    /// they were written. A torn last record (one whose caller was never answered) is not one.
    pub(crate) fn open(dir: &Path) -> io::Result<(Custody, Vec<Envelope>)> {
        let mut file = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(dir.join(NAME))?;
        let mut bytes = Vec::new();
        file.seek(SeekFrom::Start(0))?;
        file.read_to_end(&mut bytes)?;
        let mut held = Vec::new();
        let mut rest = bytes.as_slice();
        while let Some((prefix, after)) = rest.split_first_chunk::<4>() {
            let Ok(len) = usize::try_from(u32::from_le_bytes(*prefix)) else {
                break;
            };
            let Some((body, after)) = after.split_at_checked(len) else {
                break;
            };
            let Some((stated, after)) = after.split_first_chunk::<32>() else {
                break;
            };
            let framed = &rest[..prefix.len() + len];
            if digest(framed) != *stated {
                break;
            }
            held.push(decode_body(body)?);
            rest = after;
        }
        Ok((Custody { file }, held))
    }

    /// Append `env` and sync it. When this returns, the record survives the process.
    pub(crate) fn append(&mut self, env: &Envelope) -> io::Result<()> {
        let mut framed = encode_envelope(env)?;
        let closing = digest(&framed);
        framed.extend_from_slice(&closing);
        self.file.write_all(&framed)?;
        self.file.sync_data()
    }

    /// Append a contiguous batch of envelopes in one write and one `sync_data()` barrier.
    pub(crate) fn append_batch(&mut self, envs: &[Arc<Envelope>]) -> io::Result<()> {
        if envs.is_empty() {
            return Ok(());
        }
        let mut buf = Vec::new();
        for env in envs {
            let framed = encode_envelope(env)?;
            let closing = digest(&framed);
            buf.extend_from_slice(&framed);
            buf.extend_from_slice(&closing);
        }
        self.file.write_all(&buf)?;
        self.file.sync_data()
    }

    /// Empty the file: the tape holds everything it held.
    pub(crate) fn clear(&mut self) -> io::Result<()> {
        self.file.set_len(0)?;
        self.file.sync_all()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::Stamp;
    use crate::record::{Record, Seq};

    fn word(seq: u64) -> Envelope {
        Envelope {
            seq: Seq(seq),
            stamp: Stamp { wall_ns: seq, monotonic_ns: seq },
            record: Record::Stopped { reason: format!("r{seq}") },
        }
    }

    #[test]
    fn a_synced_record_is_read_back_and_a_torn_or_altered_one_is_not() {
        let dir = std::env::temp_dir().join(format!("semarb-custody-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("dir");
        let (mut custody, held) = Custody::open(&dir).expect("open");
        assert!(held.is_empty());
        custody.append(&word(7)).expect("append");
        custody.append(&word(9)).expect("append");
        drop(custody);
        let (_, held) = Custody::open(&dir).expect("reopen");
        assert!(held.iter().map(|env| env.seq.0).eq([7, 9]));
        // A torn tail: the last record's bytes cut short is no record, and the first stands.
        let path = dir.join(NAME);
        let whole = std::fs::read(&path).expect("read");
        std::fs::write(&path, &whole[..whole.len() - 5]).expect("tear");
        let (_, held) = Custody::open(&dir).expect("torn");
        assert!(held.iter().map(|env| env.seq.0).eq([7]));
        // An altered byte in the first record: nothing after it is trusted.
        let mut altered = whole.clone();
        altered[6] ^= 1;
        std::fs::write(&path, &altered).expect("alter");
        let (mut custody, held) = Custody::open(&dir).expect("altered");
        assert!(held.is_empty());
        custody.clear().expect("clear");
        custody.append(&word(11)).expect("append after clear");
        let (_, held) = Custody::open(&dir).expect("cleared");
        assert!(held.iter().map(|env| env.seq.0).eq([11]));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
