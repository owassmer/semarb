//! Content-addressed document/payload store with explicit collision detection and tape cut custody.
//!
//! Realizes `Realization/Latent.lean` Eq. 5 and closes `sierra-centre-3a26ad9c.md` §4:
//! - Each admitted raw payload is stored once under its SHA-256 [`Digest`], checking exact byte
//!   equality on re-admission and refusing any digest collision explicitly (`Error::DigestCollision`).
//! - Reading back a payload verifies its SHA-256 on disk (`Error::Corrupt` on tampering).
//! - Writer-scoped source bindings (`BlobCustody`) enter the tape as explicit `tape/blob` statements
//!   at their own cut, separating raw byte storage from independent source authority, validity, and
//!   withdrawal (so two bindings carrying identical bytes remain completely independent).

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::encoding::{put_string, put_varint, Fault, In};
use crate::receipt::{Receipt, Shut};
use crate::record::{Digest, Seq, Stamp};

/// The tape statement channel recording cut custody for admitted source payloads.
pub const BLOB_CUSTODY: &str = "tape/blob";

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    /// Another distinct byte sequence was already stored under the same 256-bit digest.
    DigestCollision {
        digest: Digest,
    },
    /// Stored bytes on disk no longer hash to their filename digest.
    Corrupt {
        expected: Digest,
        actual: Digest,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(err) => write!(f, "{err}"),
            Error::DigestCollision { digest } => {
                write!(f, "digest collision on admitted payload {digest}")
            }
            Error::Corrupt { expected, actual } => {
                write!(
                    f,
                    "stored payload {expected} corrupted on disk (got {actual})"
                )
            }
        }
    }
}

impl std::error::Error for Error {}

#[derive(Debug)]
pub enum AdmitError {
    Blob(Error),
    Tape(Shut),
}

impl fmt::Display for AdmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AdmitError::Blob(err) => write!(f, "{err}"),
            AdmitError::Tape(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for AdmitError {}

/// A writer-scoped source custody statement recorded on channel [`BLOB_CUSTODY`].
/// Separates source identity and version custody from raw content-addressed payload storage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlobCustody {
    pub source_registry: String,
    pub source_code: String,
    pub version_id: String,
    pub payload_digest: Digest,
    pub byte_len: u64,
    pub extraction_ref: Option<Digest>,
}

impl BlobCustody {
    /// Encode canonically in `tape::encoding` form.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.source_registry);
        put_string(&mut out, &self.source_code);
        put_string(&mut out, &self.version_id);
        out.extend_from_slice(&self.payload_digest.0);
        put_varint(&mut out, self.byte_len);
        match self.extraction_ref {
            None => out.push(0),
            Some(ref_digest) => {
                out.push(1);
                out.extend_from_slice(&ref_digest.0);
            }
        }
        out
    }

    /// Decode canonically from `tape::encoding` form.
    pub fn decode(bytes: &[u8]) -> Result<BlobCustody, Fault> {
        let mut input = In { bytes };
        let source_registry = input.string()?;
        let source_code = input.string()?;
        let version_id = input.string()?;
        let payload_digest = input.digest()?;
        let byte_len = input.varint()?;
        let extraction_ref = match input.byte()? {
            0 => None,
            1 => Some(input.digest()?),
            tag => return Err(Fault::Tag(tag)),
        };
        input.end()?;
        Ok(BlobCustody {
            source_registry,
            source_code,
            version_id,
            payload_digest,
            byte_len,
            extraction_ref,
        })
    }
}

/// Content-addressed directory of immutable admitted raw payloads.
#[derive(Debug, Clone)]
pub struct BlobStore {
    root: PathBuf,
}

fn sync_file(file: &File) -> io::Result<()> {
    rustix::fs::fsync(file).map_err(io::Error::from)
}

fn sync_dir(dir: &Path) -> io::Result<()> {
    let handle = File::open(dir)?;
    rustix::fs::fsync(&handle).map_err(io::Error::from)
}

impl BlobStore {
    /// Open or create a blob store rooted at `directory`.
    pub fn open(directory: &Path) -> io::Result<BlobStore> {
        fs::create_dir_all(directory)?;
        Ok(BlobStore {
            root: directory.to_path_buf(),
        })
    }

    /// Directory path of this store.
    pub fn root(&self) -> &Path {
        &self.root
    }

    fn path_for(&self, digest: Digest) -> PathBuf {
        self.root.join(format!("{digest}.blob"))
    }

    /// Store `bytes` atomically under its SHA-256 digest. If an entry already exists at that
    /// digest, verifies exact byte equality and returns [`Error::DigestCollision`] on mismatch.
    pub fn put(&self, bytes: &[u8]) -> Result<Digest, Error> {
        let digest = Digest::of(bytes);
        let final_path = self.path_for(digest);
        if final_path.exists() {
            let existing = fs::read(&final_path).map_err(Error::Io)?;
            if existing == bytes {
                return Ok(digest);
            }
            return Err(Error::DigestCollision { digest });
        }
        let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_path = self
            .root
            .join(format!("{digest}.tmp.{}.{n}", std::process::id()));
        {
            let mut file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&tmp_path)
                .map_err(Error::Io)?;
            if let Err(err) = file.write_all(bytes).and_then(|()| sync_file(&file)) {
                let _ = fs::remove_file(&tmp_path);
                return Err(Error::Io(err));
            }
        }
        if let Err(err) = fs::rename(&tmp_path, &final_path) {
            let _ = fs::remove_file(&tmp_path);
            if final_path.exists() {
                let existing = fs::read(&final_path).map_err(Error::Io)?;
                if existing == bytes {
                    return Ok(digest);
                }
                return Err(Error::DigestCollision { digest });
            }
            return Err(Error::Io(err));
        }
        sync_dir(&self.root).map_err(Error::Io)?;
        Ok(digest)
    }

    /// Read back an admitted payload by `digest`, verifying its SHA-256 on disk.
    pub fn get(&self, digest: Digest) -> Result<Option<Vec<u8>>, Error> {
        let path = self.path_for(digest);
        match fs::read(&path) {
            Ok(bytes) => {
                let actual = Digest::of(&bytes);
                if actual != digest {
                    return Err(Error::Corrupt {
                        expected: digest,
                        actual,
                    });
                }
                Ok(Some(bytes))
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(Error::Io(err)),
        }
    }

    /// Admit `bytes` into the collision-checked store FIRST (durable on disk), then state a
    /// writer-scoped [`BlobCustody`] record onto `receipt` at `at`, binding exact bytes to a tape
    /// cut without conflating distinct bindings that share identical content.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_to_receipt(
        &self,
        receipt: &Receipt,
        source_registry: &str,
        source_code: &str,
        version_id: &str,
        bytes: &[u8],
        extraction_ref: Option<Digest>,
        at: Stamp,
    ) -> Result<(Digest, Seq), AdmitError> {
        let payload_digest = self.put(bytes).map_err(AdmitError::Blob)?;
        let byte_len = u64::try_from(bytes.len()).expect("a length in memory fits 64 bits");
        let custody = BlobCustody {
            source_registry: source_registry.to_owned(),
            source_code: source_code.to_owned(),
            version_id: version_id.to_owned(),
            payload_digest,
            byte_len,
            extraction_ref,
        };
        let seq = receipt
            .state(BLOB_CUSTODY, custody.encode(), at)
            .map_err(AdmitError::Tape)?;
        Ok((payload_digest, seq))
    }
}
