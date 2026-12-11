//! Content-addressed governing documents retained alongside their source identity.

use exact::name::Source;
use exact::schema::{Digest, SourceVersion};
use sha2::{Digest as _, Sha256};

/// A source version whose digest was computed from its retained bytes.
///
/// The private fields prevent a digest-only observation from being used as retained evidence.
/// This binds bytes to a version; applicability and the interpretation of those bytes remain
/// properties of the governing term and its occurrence-bound compilation.
#[derive(Clone, PartialEq, Eq)]
pub struct RetainedSourceDocument {
    version: SourceVersion,
    bytes: Vec<u8>,
}

impl RetainedSourceDocument {
    pub fn from_bytes(source: Source, bytes: Vec<u8>) -> Self {
        let digest = sha256_digest(&bytes);
        Self {
            version: SourceVersion { source, digest },
            bytes,
        }
    }

    /// Represent this retained version through the canonical issuer revision event.
    pub fn into_event(self) -> crate::event::Event {
        crate::event::Event::SourceServed {
            source: self.version.source,
            digest: self.version.digest,
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: None,
            body: Some(self.bytes),
        }
    }

    pub fn version(&self) -> &SourceVersion {
        &self.version
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Content identity shared by source decoding and retained revision construction.
pub fn sha256_digest(bytes: &[u8]) -> Digest {
    let hash = Sha256::digest(bytes);
    Digest::from_bytes(&hash).expect("SHA-256 produces exactly 32 bytes")
}
