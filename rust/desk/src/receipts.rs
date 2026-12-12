//! Source for independent model, economic and verifier cursors. Each cursor
//! advances at its own evidence cut. Recent records come from the exact bytes
//! hashed into the physical prefix; only evicted history uses cold storage.
use std::{
    collections::VecDeque,
    io,
    path::{Path, PathBuf},
    sync::{Arc, RwLock},
};
use tape::{
    blob::{sha256_bytes, BlobStore},
    record::{decode_body, Envelope},
    store::{TapeReader, DEFAULT_SEGMENT_BYTES},
};

#[derive(Default)]
struct Window {
    identity: Option<[u8; 32]>,
    next: u64,
    bytes: u64,
    rows: VecDeque<Arc<Vec<u8>>>,
}

#[derive(Clone, Default)]
pub(crate) struct Receipts(Arc<RwLock<Window>>);
impl Receipts {
    pub(crate) fn push(&self, seq: u64, bytes: Vec<u8>) -> io::Result<()> {
        let mut w = self.0.write().expect("receipt window");
        if seq != w.next {
            return Err(io::Error::other("noncontiguous receipt window"));
        }
        if seq == 0 {
            w.identity = Some(sha256_bytes(&bytes));
        }
        w.next = seq
            .checked_add(1)
            .ok_or_else(|| io::Error::other("receipt overflow"))?;
        w.bytes += u64::try_from(bytes.len()).expect("envelope size");
        w.rows.push_back(Arc::new(bytes));
        // Cache budget only, not a cut on admissible evidence. Never drop
        // the most recent record, even if larger than a storage segment.
        while w.bytes > DEFAULT_SEGMENT_BYTES && w.rows.len() > 1 {
            let old = w.rows.pop_front().expect("nonempty window");
            w.bytes -= u64::try_from(old.len()).expect("envelope size");
        }
        Ok(())
    }
    pub(crate) fn identity(&self) -> Result<[u8; 32], String> {
        self.0
            .read()
            .expect("receipt window")
            .identity
            .ok_or_else(|| "missing tape origin".to_owned())
    }
    fn get(&self, seq: u64) -> io::Result<Option<Arc<Vec<u8>>>> {
        let w = self.0.read().expect("receipt window");
        let distance = w
            .next
            .checked_sub(seq)
            .filter(|n| *n > 0)
            .ok_or_else(|| io::Error::other("requested future receipt"))?;
        let Ok(n) = usize::try_from(distance) else {
            return Ok(None);
        };
        Ok(w.rows.len().checked_sub(n).map(|i| Arc::clone(&w.rows[i])))
    }
}

pub(crate) enum Reader {
    Tape(TapeReader),
    Prefix {
        rows: Receipts,
        next: u64,
        dir: PathBuf,
        archive: Option<PathBuf>,
        blobs: BlobStore,
        cold: Option<TapeReader>,
    },
}
impl Reader {
    pub(crate) fn prefix(
        rows: Receipts,
        dir: &Path,
        archive: Option<&Path>,
        blobs: BlobStore,
    ) -> Self {
        Self::Prefix {
            rows,
            next: 0,
            dir: dir.to_owned(),
            archive: archive.map(Path::to_owned),
            blobs,
            cold: None,
        }
    }
    pub(crate) fn receipts(&self) -> Option<Receipts> {
        match self {
            Self::Tape(_) => None,
            Self::Prefix { rows, .. } => Some(rows.clone()),
        }
    }
    pub(crate) fn blob_store(&self) -> BlobStore {
        match self {
            Self::Tape(t) => t.blob_store(),
            Self::Prefix { blobs, .. } => blobs.clone(),
        }
    }
    pub(crate) fn set_blob_dir(&mut self, path: PathBuf) {
        match self {
            Self::Tape(t) => t.set_blob_dir(path),
            Self::Prefix { blobs, .. } => *blobs = BlobStore::new(path),
        }
    }
    pub(crate) fn read_next(&mut self) -> io::Result<Option<Envelope>> {
        let (rows, next, dir, archive, cold) = match self {
            Self::Tape(t) => return t.read_next(),
            Self::Prefix {
                rows,
                next,
                dir,
                archive,
                cold,
                ..
            } => (rows, next, dir, archive, cold),
        };
        let env = if let Some(bytes) = rows.get(*next)? {
            decode_body(&bytes[4..])?
        } else {
            // A delayed model can name an arbitrarily old cut. Check every
            // physical coordinate, including when a previously hot reader
            // has fallen behind. No retention jump or substitution.
            if cold.is_none() {
                *cold = Some(match archive {
                    Some(a) => TapeReader::open_with_archive(dir, a)?,
                    None => TapeReader::open(dir)?,
                });
            }
            let reader = cold.as_mut().expect("opened history");
            loop {
                let expected = reader.next_seq();
                let row = reader
                    .read_next()?
                    .ok_or_else(|| io::Error::other("evicted receipt not published"))?;
                if row.seq != expected || row.seq.0 > *next {
                    return Err(io::Error::other("missing archived receipt"));
                }
                if row.seq.0 == *next {
                    break row;
                }
            }
        };
        if env.seq.0 != *next {
            return Err(io::Error::other("wrong receipt at replay coordinate"));
        }
        *next = env.seq.next().0;
        Ok(Some(env))
    }
}
