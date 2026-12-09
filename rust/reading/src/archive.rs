//! The reader's access to the content-addressed archive of governing documents.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use exact::schema::{Digest, SourceVersion};
use serde_json::Value;
use sha2::{Digest as _, Sha256};

use crate::corpus::Document;

#[derive(Debug)]
pub enum Error {
    Io {
        path: PathBuf,
        source: io::Error,
    },
    Manifest(serde_json::Error),
    Member {
        position: usize,
        member: &'static str,
    },
    Entries,
    Duplicate {
        position: usize,
    },
    Absent {
        digest: String,
    },
    Digest {
        path: PathBuf,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, source } => write!(f, "{}: {source}", path.display()),
            Self::Manifest(source) => write!(f, "the archive manifest: {source}"),
            Self::Member { position, member } => {
                write!(f, "manifest document {position} does not give its {member}")
            }
            Self::Entries => f.write_str("the archive manifest does not give its documents"),
            Self::Duplicate { position } => {
                write!(
                    f,
                    "manifest document {position} names a digest at a different file"
                )
            }
            Self::Absent { digest } => write!(f, "the archive does not give version {digest}"),
            Self::Digest { path } => {
                write!(f, "{} differs from its manifest digest", path.display())
            }
        }
    }
}

impl std::error::Error for Error {}

pub struct Archive {
    root: PathBuf,
    names: BTreeMap<[u8; 32], PathBuf>,
}

fn read(path: &Path) -> Result<Vec<u8>, Error> {
    fs::read(path).map_err(|source| Error::Io {
        path: path.to_owned(),
        source,
    })
}

impl Archive {
    pub fn open(root: &Path) -> Result<Archive, Error> {
        let manifest: Value =
            serde_json::from_slice(&read(&root.join("manifest.json"))?).map_err(Error::Manifest)?;
        let entries = manifest["documents"].as_array().ok_or(Error::Entries)?;
        let mut names = BTreeMap::new();
        for (position, entry) in entries.iter().enumerate() {
            let field = |member| {
                entry[member]
                    .as_str()
                    .ok_or(Error::Member { position, member })
            };
            let bytes = field("sha256")?.as_bytes();
            let digest = Digest::from_lower_hex(bytes).ok_or(Error::Member {
                position,
                member: "sha256",
            })?;
            let file = Path::new(field("file")?);
            if file.file_name() != Some(file.as_os_str()) {
                return Err(Error::Member {
                    position,
                    member: "file",
                });
            }
            let key: [u8; 32] = digest.bytes().try_into().expect("SHA-256 has 32 bytes");
            match names.insert(key, file.to_owned()) {
                Some(prior) if prior != file => return Err(Error::Duplicate { position }),
                Some(_) | None => {}
            }
        }
        Ok(Archive {
            root: root.to_owned(),
            names,
        })
    }

    pub fn digests(&self) -> impl Iterator<Item = Digest> + '_ {
        self.names
            .keys()
            .map(|bytes| Digest::from_bytes(bytes).expect("SHA-256 has 32 bytes"))
    }

    fn path(&self, digest: &Digest) -> Result<PathBuf, Error> {
        self.names
            .get(digest.bytes())
            .map(|file| self.root.join(file))
            .ok_or_else(|| Error::Absent {
                digest: String::from_utf8_lossy(&digest.lower_hex()).into_owned(),
            })
    }

    pub fn bytes(&self, digest: &Digest) -> Result<Vec<u8>, Error> {
        let path = self.path(digest)?;
        let bytes = read(&path)?;
        if Sha256::digest(&bytes).as_slice() != digest.bytes() {
            return Err(Error::Digest { path });
        }
        Ok(bytes)
    }

    pub fn document(&self, version: SourceVersion) -> Result<Document, Error> {
        let path = self.path(&version.digest)?;
        let bytes = read(&path)?;
        Document::of(version, bytes.into()).map_err(|_| Error::Digest { path })
    }
}
