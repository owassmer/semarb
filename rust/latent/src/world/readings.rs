//! Readings that outlive a run (`NEIGHBORHOOD.md`, "Readings").
//!
//! A text's reading, its tokens read by the reader and pooled by learned attention, is a function
//! of the reader's weights, the pooling's weights and the tokens alone. So a reading is kept on
//! disk under the digest of those weights (the coder's) and the digest of the token ids: a text is
//! read once per coder, whichever run, tape or device meets it next, and a pass whose texts were
//! read before runs without reading them again.
//!
//! The first reading stored is the reading. A writer links its file into place only where none is
//! there, and one that finds a reading already stored uses that one. So runs reading one text at
//! once, on any device, use the same numbers, and a run repeated later reads exactly what the
//! first one did. Each file states what it is (its coder and its tokens) and the digest of its
//! contents; a file that does not is refused, never read as a reading.

use super::history::Text;
use reading::encoder::HIDDEN;
use sha2::{Digest, Sha256};
use std::{
    io::ErrorKind,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

/// What a stored reading's file begins with.
const MAGIC: &[u8; 16] = b"zstar-reading-1\0";
// classified(wire_fact): SHA-256 digests are 32 bytes, and an f32 is 4
/// A stored reading's file: the magic, the coder's digest, the tokens' digest, the reading, and the
/// digest of everything before it.
const LEN: usize = MAGIC.len() + 32 + 32 + 4 * HIDDEN + 32;

/// Writes of this process, so two of its writers never share a staging file.
static WRITES: AtomicU64 = AtomicU64::new(0);

/// The digest a text's reading is kept under: of its token ids, in order, as the reader reads
/// them. Two texts of one key read alike only where their tokens agree, so the tokens, not the
/// key, name what was read.
pub fn tokens_digest(text: &Text) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"zstar tokens\0");
    let mut bytes = Vec::with_capacity(4 * text.tokens.len());
    for id in text.tokens.iter() {
        bytes.extend_from_slice(&id.to_le_bytes());
    }
    h.update(&bytes);
    h.finalize().into()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The readings one coder has made, kept on disk.
pub struct Store {
    dir: PathBuf,
    coder: [u8; 32],
}

impl Store {
    /// The readings coder `coder` has made, under `root`.
    pub fn open(root: &Path, coder: [u8; 32]) -> Result<Store, String> {
        let dir = root.join(hex(&coder));
        std::fs::create_dir_all(&dir).map_err(|e| format!("readings {}: {e}", dir.display()))?;
        Ok(Store { dir, coder })
    }

    pub fn coder(&self) -> &[u8; 32] {
        &self.coder
    }

    fn path(&self, tokens: &[u8; 32]) -> PathBuf {
        let name = hex(tokens);
        self.dir.join(&name[..2]).join(&name[2..])
    }

    /// Whether a reading is kept for tokens of digest `tokens`: its file is there. A sweep that
    /// reads ahead of a pass passes over what is there without reading it; a file that is not a
    /// reading is refused where a pass reads it ([`Self::get`]).
    pub fn holds(&self, tokens: &[u8; 32]) -> bool {
        self.path(tokens).exists()
    }

    /// The reading kept for tokens of digest `tokens`, where one is.
    pub fn get(&self, tokens: &[u8; 32]) -> Result<Option<[f32; HIDDEN]>, String> {
        let path = self.path(tokens);
        let bytes = match std::fs::read(&path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("reading {}: {e}", path.display())),
        };
        self.parse(tokens, &bytes)
            .map(Some)
            .map_err(|fault| format!("reading {}: {fault}", path.display()))
    }

    /// Keep `reading` for tokens of digest `tokens`, and give the reading kept: this one, or the
    /// one another writer kept first.
    pub fn put(&self, tokens: &[u8; 32], reading: &[f32; HIDDEN]) -> Result<[f32; HIDDEN], String> {
        let path = self.path(tokens);
        let shard = path.parent().ok_or("a reading with no directory")?;
        std::fs::create_dir_all(shard).map_err(|e| format!("readings {}: {e}", shard.display()))?;
        let staged = shard.join(format!(
            ".{}.{}.{}",
            hex(tokens),
            std::process::id(),
            WRITES.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::write(&staged, self.encode(tokens, reading))
            .map_err(|e| format!("reading {}: {e}", staged.display()))?;
        let linked = std::fs::hard_link(&staged, &path);
        std::fs::remove_file(&staged).map_err(|e| format!("reading {}: {e}", staged.display()))?;
        match linked {
            Ok(()) => Ok(*reading),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => self
                .get(tokens)?
                .ok_or_else(|| format!("reading {}: kept and then gone", path.display())),
            Err(e) => Err(format!("reading {}: {e}", path.display())),
        }
    }

    fn encode(&self, tokens: &[u8; 32], reading: &[f32; HIDDEN]) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(LEN);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&self.coder);
        bytes.extend_from_slice(tokens);
        for x in reading {
            bytes.extend_from_slice(&x.to_le_bytes());
        }
        let sealed: [u8; 32] = Sha256::digest(&bytes).into();
        bytes.extend_from_slice(&sealed);
        bytes
    }

    fn parse(&self, tokens: &[u8; 32], bytes: &[u8]) -> Result<[f32; HIDDEN], String> {
        if bytes.len() != LEN {
            return Err(format!("{} bytes, not {LEN}", bytes.len()));
        }
        let (body, sealed) = bytes.split_at(LEN - 32);
        if Sha256::digest(body)[..] != *sealed {
            return Err("contents that are not what its digest states".into());
        }
        let (magic, rest) = body.split_at(MAGIC.len());
        let (coder, rest) = rest.split_at(32);
        let (stated, values) = rest.split_at(32);
        if magic != MAGIC {
            return Err("not a reading".into());
        }
        if coder != self.coder || stated != tokens {
            return Err("a reading of another coder or other tokens".into());
        }
        let (floats, left) = values.as_chunks::<4>();
        if !left.is_empty() || floats.len() != HIDDEN {
            return Err("a reading of the wrong width".into());
        }
        let mut reading = [0f32; HIDDEN];
        for (slot, x) in reading.iter_mut().zip(floats) {
            *slot = f32::from_le_bytes(*x);
            if !slot.is_finite() {
                return Err("a reading that is not finite".into());
            }
        }
        Ok(reading)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        name::{Scoped, Source},
        schema::{Digest, SourceVersion},
    };
    use std::sync::Arc;

    fn text(tokens: Vec<u32>) -> Text {
        let key = [7u8; 32];
        Text {
            version: SourceVersion {
                source: Source::of(Scoped::of(b"registry", b"test")),
                digest: Digest::from_bytes(&key).expect("32 bytes"),
            },
            key,
            tokens: Arc::new(tokens),
        }
    }

    fn reading(seed: f32) -> [f32; HIDDEN] {
        let mut r = [0f32; HIDDEN];
        for (i, x) in r.iter_mut().enumerate() {
            *x = seed + f32::from(u16::try_from(i).expect("a small index"));
        }
        r
    }

    /// A reading kept is the reading read back, the first kept is the one every later writer
    /// gets, and a reading is kept by its tokens, not its key.
    #[test]
    fn the_first_reading_kept_is_the_reading() -> Result<(), String> {
        let root = std::env::temp_dir().join(format!("zstar-readings-{}", std::process::id()));
        let store = Store::open(&root, [1u8; 32])?;
        let a = tokens_digest(&text(vec![1, 2, 3]));
        let b = tokens_digest(&text(vec![1, 2, 4]));
        assert_ne!(a, b, "texts of one key and other tokens are other readings");
        assert_eq!(store.get(&a)?, None);
        assert_eq!(store.put(&a, &reading(0.5))?, reading(0.5));
        assert_eq!(store.get(&a)?, Some(reading(0.5)));
        // A second writer of the same tokens gets the first one's reading.
        assert_eq!(store.put(&a, &reading(9.))?, reading(0.5));
        assert_eq!(store.get(&b)?, None);
        // Another coder's readings are its own.
        let other = Store::open(&root, [2u8; 32])?;
        assert_eq!(other.get(&a)?, None);
        std::fs::remove_dir_all(&root).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// A file altered, cut short, or stated for other tokens is refused, never read as a reading.
    #[test]
    fn a_reading_that_is_not_what_it_states_is_refused() -> Result<(), String> {
        let root = std::env::temp_dir().join(format!("zstar-readings-bad-{}", std::process::id()));
        let store = Store::open(&root, [3u8; 32])?;
        let a = tokens_digest(&text(vec![5, 6]));
        store.put(&a, &reading(1.))?;
        let path = store.path(&a);
        let good = std::fs::read(&path).map_err(|e| e.to_string())?;
        let mut altered = good.clone();
        altered[MAGIC.len() + 64 + 10] ^= 1;
        std::fs::write(&path, &altered).map_err(|e| e.to_string())?;
        assert!(store.get(&a).is_err());
        std::fs::write(&path, &good[..good.len() - 1]).map_err(|e| e.to_string())?;
        assert!(store.get(&a).is_err());
        // The same bytes under another tokens' name.
        let b = tokens_digest(&text(vec![5, 7]));
        let moved = store.path(&b);
        std::fs::create_dir_all(moved.parent().ok_or("a parent")?).map_err(|e| e.to_string())?;
        std::fs::write(&moved, &good).map_err(|e| e.to_string())?;
        assert!(store.get(&b).is_err());
        std::fs::remove_dir_all(&root).map_err(|e| e.to_string())?;
        Ok(())
    }
}
