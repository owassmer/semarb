//! Separate content-addressed [`PayloadStore`] and writer-scoped [`SourceBindingMap`] plus
//! lossless zero-regex UTF-8 byte-span unitization (`reviews/sierra-centre-3a26ad9c.md` §4).
//!
//! Enforces two structural invariants:
//! 1. **Payload storage is orthogonal to governing source bindings:** Two authorities or contracts
//!    may bind identical byte payloads with completely independent validity windows, precedence,
//!    and withdrawal status.
//! 2. **Admitted-blob exactness with explicit collision handling:** `PayloadStore::admit` verifies
//!    exact byte equality whenever a digest already exists, returning
//!    [`ReadingError::DigestCollision`] on distinct bytes (never claiming universal injectivity of
//!    SHA-256 over all finite strings!).

use std::collections::BTreeMap;

use dataset::clock::Instant;
use sha2::{Digest as _, Sha256};
use tape::record::Digest;

use crate::ReadingError;

/// Writer-scoped identity for one version of a governing source (`World/Schema.lean` `SourceVersion`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WriterScopedSourceId {
    pub authority: String,
    pub source_key: String,
    pub version_id: String,
}

impl WriterScopedSourceId {
    pub fn new(
        authority: impl Into<String>,
        source_key: impl Into<String>,
        version_id: impl Into<String>,
    ) -> Self {
        WriterScopedSourceId {
            authority: authority.into(),
            source_key: source_key.into(),
            version_id: version_id.into(),
        }
    }
}

/// Active vs. withdrawn lifecycle status of one writer-scoped source binding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceStatus {
    Active,
    Withdrawn {
        withdrawn_at_permitted_step: u64,
        reason: String,
    },
}

/// Governing source binding keyed strictly by [`WriterScopedSourceId`], referencing an admitted
/// byte payload in [`PayloadStore`] without conflating distinct bindings that share identical bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceVersionBinding {
    pub id: WriterScopedSourceId,
    pub payload_digest: Digest,
    pub valid_from: Option<Instant>,
    pub valid_until: Option<Instant>,
    pub precedence: u32,
    pub status: SourceStatus,
    /// Optional extraction provenance digest when bytes represent a transcript extracted from an
    /// original non-UTF-8 document (e.g. PDF/HTML), mapping back to the original admitted artifact.
    pub extraction_ref: Option<Digest>,
    pub licensed_dependencies: Vec<WriterScopedSourceId>,
}

/// Admitted finite payload store: stores each unique payload once, verifies exact byte equality on
/// insertion, and recovers original bytes strictly over the admitted finite blob set.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PayloadStore {
    blobs: BTreeMap<[u8; 32], Vec<u8>>,
}

impl PayloadStore {
    pub fn new() -> Self {
        PayloadStore {
            blobs: BTreeMap::new(),
        }
    }

    /// Admit raw bytes into the store, checking exact byte equality if `digest` already exists.
    pub fn admit(&mut self, bytes: Vec<u8>) -> Result<Digest, ReadingError> {
        let digest = Digest::of(&bytes);
        if let Some(existing) = self.blobs.get(&digest.0) {
            if existing != &bytes {
                return Err(ReadingError::DigestCollision { digest });
            }
            return Ok(digest);
        }
        self.blobs.insert(digest.0, bytes);
        Ok(digest)
    }

    /// Insert an explicit digest->bytes mapping strictly in unit tests (`#[cfg(test)]`) to verify
    /// collision refusal without exposing forged digest->bytes bindings in non-test builds!
    #[cfg(test)]
    fn admit_with_explicit_digest_for_collision_control(
        &mut self,
        digest: Digest,
        bytes: Vec<u8>,
    ) -> Result<(), ReadingError> {
        if let Some(existing) = self.blobs.get(&digest.0) {
            if existing != &bytes {
                return Err(ReadingError::DigestCollision { digest });
            }
            return Ok(());
        }
        self.blobs.insert(digest.0, bytes);
        Ok(())
    }

    /// Recover exact admitted bytes by `digest`.
    pub fn fetch_by_digest(&self, digest: Digest) -> Option<&[u8]> {
        self.blobs.get(&digest.0).map(Vec::as_slice)
    }

    pub fn len(&self) -> usize {
        self.blobs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.blobs.is_empty()
    }
}

/// Permutation-invariant map of writer-scoped governing source bindings.
///
/// Inserting the same set of bindings in any order produces bit-identical `state_digest()`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SourceBindingMap {
    bindings: BTreeMap<WriterScopedSourceId, SourceVersionBinding>,
}

impl SourceBindingMap {
    pub fn new() -> Self {
        SourceBindingMap {
            bindings: BTreeMap::new(),
        }
    }

    /// Bind or update a writer-scoped source version after verifying its `payload_digest` is admitted.
    pub fn upsert(
        &mut self,
        binding: SourceVersionBinding,
        payloads: &PayloadStore,
    ) -> Result<(), ReadingError> {
        if payloads.fetch_by_digest(binding.payload_digest).is_none() {
            return Err(ReadingError::UnboundSource {
                detail: format!(
                    "binding {}/{}/{} references unadmitted payload digest {}",
                    binding.id.authority,
                    binding.id.source_key,
                    binding.id.version_id,
                    binding.payload_digest
                ),
            });
        }
        self.bindings.insert(binding.id.clone(), binding);
        Ok(())
    }

    /// Withdraw one writer-scoped binding WITHOUT affecting any other binding sharing the same bytes!
    pub fn withdraw(
        &mut self,
        id: &WriterScopedSourceId,
        permitted_step: u64,
        reason: impl Into<String>,
    ) -> Result<(), ReadingError> {
        let Some(binding) = self.bindings.get_mut(id) else {
            return Err(ReadingError::UnboundSource {
                detail: format!(
                    "cannot withdraw unknown source binding {}/{}/{}",
                    id.authority, id.source_key, id.version_id
                ),
            });
        };
        binding.status = SourceStatus::Withdrawn {
            withdrawn_at_permitted_step: permitted_step,
            reason: reason.into(),
        };
        Ok(())
    }

    pub fn get(&self, id: &WriterScopedSourceId) -> Option<&SourceVersionBinding> {
        self.bindings.get(id)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&WriterScopedSourceId, &SourceVersionBinding)> {
        self.bindings.iter()
    }

    pub fn active_bindings(&self) -> impl Iterator<Item = &SourceVersionBinding> {
        self.bindings
            .values()
            .filter(|b| matches!(b.status, SourceStatus::Active))
    }

    /// Canonical permutation-invariant SHA-256 over the ordered `BTreeMap` of bindings.
    pub fn state_digest(&self) -> Digest {
        let mut h = Sha256::new();
        for (id, b) in &self.bindings {
            hash_str(&mut h, &id.authority);
            hash_str(&mut h, &id.source_key);
            hash_str(&mut h, &id.version_id);
            h.update(b.payload_digest.0);
            hash_opt_instant(&mut h, b.valid_from.as_ref());
            hash_opt_instant(&mut h, b.valid_until.as_ref());
            h.update(b.precedence.to_le_bytes());
            match &b.status {
                SourceStatus::Active => h.update([1u8]),
                SourceStatus::Withdrawn {
                    withdrawn_at_permitted_step,
                    reason,
                } => {
                    h.update([0u8]);
                    h.update(withdrawn_at_permitted_step.to_le_bytes());
                    hash_str(&mut h, reason);
                }
            }
            match b.extraction_ref {
                Some(d) => {
                    h.update([1u8]);
                    h.update(d.0);
                }
                None => h.update([0u8]),
            }
            let dep_len = u64::try_from(b.licensed_dependencies.len()).expect("len fits u64");
            h.update(dep_len.to_le_bytes());
            for dep in &b.licensed_dependencies {
                hash_str(&mut h, &dep.authority);
                hash_str(&mut h, &dep.source_key);
                hash_str(&mut h, &dep.version_id);
            }
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    let len = u64::try_from(s.len()).expect("len fits u64");
    h.update(len.to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_opt_instant(h: &mut Sha256, opt: Option<&Instant>) {
    match opt {
        Some(inst) => {
            h.update([1u8]);
            match &inst.domain {
                dataset::clock::ClockDomain::HostMonotonic {
                    host_boot,
                    clock_name,
                } => {
                    h.update([0u8]);
                    hash_str(h, host_boot);
                    hash_str(h, clock_name);
                }
                dataset::clock::ClockDomain::HostWallUtc { host } => {
                    h.update([1u8]);
                    hash_str(h, host);
                }
                dataset::clock::ClockDomain::OriginClock { origin, clock_name } => {
                    h.update([2u8]);
                    hash_str(h, origin);
                    hash_str(h, clock_name);
                }
            }
            h.update(inst.value_ns.to_le_bytes());
            let prec_tag = match inst.precision {
                dataset::clock::TimePrecision::Seconds => 0u8,
                dataset::clock::TimePrecision::Milliseconds => 1u8,
                dataset::clock::TimePrecision::Microseconds => 2u8,
                dataset::clock::TimePrecision::Nanoseconds => 3u8,
            };
            h.update([prec_tag]);
        }
        None => h.update([0u8]),
    }
}

/// One lossless byte-span passage inside an admitted governing source version.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Passage {
    pub binding_id: WriterScopedSourceId,
    pub payload_digest: Digest,
    pub start_byte: u64,
    pub end_byte: u64,
    pub extraction_ref: Option<Digest>,
}

impl Passage {
    /// Recover the exact UTF-8 slice for this passage from `payloads`.
    pub fn text<'a>(&self, payloads: &'a PayloadStore) -> Result<&'a str, ReadingError> {
        let Some(bytes) = payloads.fetch_by_digest(self.payload_digest) else {
            return Err(ReadingError::UnboundSource {
                detail: format!("missing payload digest {}", self.payload_digest),
            });
        };
        let start = usize::try_from(self.start_byte).map_err(|_| ReadingError::InvalidUtf8 {
            detail: "start_byte exceeds addressable range".to_owned(),
        })?;
        let end = usize::try_from(self.end_byte).map_err(|_| ReadingError::InvalidUtf8 {
            detail: "end_byte exceeds addressable range".to_owned(),
        })?;
        if start > end || end > bytes.len() {
            return Err(ReadingError::InvalidUtf8 {
                detail: format!(
                    "passage span [{start}..{end}) out of bounds for {} bytes",
                    bytes.len()
                ),
            });
        }
        std::str::from_utf8(&bytes[start..end]).map_err(|e| ReadingError::InvalidUtf8 {
            detail: e.to_string(),
        })
    }

    /// Verify that this passage's `binding_id` exists in `bindings`, is currently
    /// [`SourceStatus::Active`] (not withdrawn!), matches `binding.payload_digest`, and resolves
    /// to valid UTF-8 admitted bytes in `payloads`.
    pub fn verify_active_on(
        &self,
        payloads: &PayloadStore,
        bindings: &SourceBindingMap,
    ) -> Result<(), ReadingError> {
        let Some(binding) = bindings.get(&self.binding_id) else {
            return Err(ReadingError::UnboundSource {
                detail: format!(
                    "passage references unknown binding {}/{}/{}",
                    self.binding_id.authority,
                    self.binding_id.source_key,
                    self.binding_id.version_id
                ),
            });
        };
        if !matches!(binding.status, SourceStatus::Active) {
            return Err(ReadingError::UnboundSource {
                detail: format!(
                    "passage references withdrawn binding {}/{}/{}",
                    self.binding_id.authority,
                    self.binding_id.source_key,
                    self.binding_id.version_id
                ),
            });
        }
        if binding.payload_digest != self.payload_digest {
            return Err(ReadingError::UnboundSource {
                detail: format!(
                    "passage payload_digest {} != active binding digest {}",
                    self.payload_digest, binding.payload_digest
                ),
            });
        }
        let _ = self.text(payloads)?;
        Ok(())
    }
}

/// Lossless zero-regex byte-span unitizer over an admitted UTF-8 source binding.
///
/// Splits along paragraph breaks (`\n\n`) and line breaks (`\n`) without dropping or altering a
/// single byte: concatenating all returned passage slices equals the admitted payload byte-for-byte!
pub fn unitize_lossless(
    payloads: &PayloadStore,
    binding: &SourceVersionBinding,
) -> Result<Vec<Passage>, ReadingError> {
    let Some(bytes) = payloads.fetch_by_digest(binding.payload_digest) else {
        return Err(ReadingError::UnboundSource {
            detail: format!("payload digest {} not admitted", binding.payload_digest),
        });
    };
    let text = std::str::from_utf8(bytes).map_err(|e| ReadingError::InvalidUtf8 {
        detail: e.to_string(),
    })?;
    if text.is_empty() {
        return Ok(Vec::new());
    }

    let raw = text.as_bytes();
    let mut passages = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < raw.len() {
        if raw[i] == b'\n' {
            // Keep trailing newlines attached to the closing span so concat(passages) == bytes!
            let mut end = i + 1;
            while end < raw.len() && raw[end] == b'\n' {
                end += 1;
            }
            passages.push(Passage {
                binding_id: binding.id.clone(),
                payload_digest: binding.payload_digest,
                start_byte: u64::try_from(start).expect("start fits u64"),
                end_byte: u64::try_from(end).expect("end fits u64"),
                extraction_ref: binding.extraction_ref,
            });
            start = end;
            i = end;
        } else {
            i += 1;
        }
    }
    if start < raw.len() {
        passages.push(Passage {
            binding_id: binding.id.clone(),
            payload_digest: binding.payload_digest,
            start_byte: u64::try_from(start).expect("start fits u64"),
            end_byte: u64::try_from(raw.len()).expect("len fits u64"),
            extraction_ref: binding.extraction_ref,
        });
    }
    Ok(passages)
}

/// Lossless, variable-length UTF-8 byte-span block extractor with **ZERO `max_blocks` cap**!
///
/// Groups consecutive [`unitize_lossless`] spans into contiguous blocks targeting at most
/// `target_block_bytes` per block (splitting any individual line exceeding `target_block_bytes`
/// strictly along valid UTF-8 character boundaries), guaranteeing:
/// 1. Every byte of any arbitrarily long rulebook, filing, or agreement is covered (late void,
///    discretion, and escalation clauses are NEVER truncated!);
/// 2. Concatenating `p.text(payloads)` over the returned spans reproduces the admitted bytes
///    byte-for-byte!
pub fn extract_block_spans(
    payloads: &PayloadStore,
    binding: &SourceVersionBinding,
    target_block_bytes: usize,
) -> Result<Vec<Passage>, ReadingError> {
    if target_block_bytes == 0 {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "extract_block_spans requires target_block_bytes > 0".to_owned(),
        });
    }
    let Some(bytes) = payloads.fetch_by_digest(binding.payload_digest) else {
        return Err(ReadingError::UnboundSource {
            detail: format!("payload digest {} not admitted", binding.payload_digest),
        });
    };
    let text = std::str::from_utf8(bytes).map_err(|e| ReadingError::InvalidUtf8 {
        detail: e.to_string(),
    })?;
    if text.is_empty() {
        return Ok(Vec::new());
    }

    let unit_spans = unitize_lossless(payloads, binding)?;
    let mut blocks: Vec<Passage> = Vec::new();
    let mut cur_start: Option<usize> = None;
    let mut cur_end: usize = 0;

    for span in unit_spans {
        let s = usize::try_from(span.start_byte).map_err(|_| ReadingError::InvalidUtf8 {
            detail: "start_byte exceeds addressable range".to_owned(),
        })?;
        let e = usize::try_from(span.end_byte).map_err(|_| ReadingError::InvalidUtf8 {
            detail: "end_byte exceeds addressable range".to_owned(),
        })?;
        let len = e - s;
        if len > target_block_bytes {
            if let Some(cs) = cur_start.take() {
                blocks.push(Passage {
                    binding_id: binding.id.clone(),
                    payload_digest: binding.payload_digest,
                    start_byte: u64::try_from(cs).expect("start fits u64"),
                    end_byte: u64::try_from(cur_end).expect("end fits u64"),
                    extraction_ref: binding.extraction_ref,
                });
            }
            let mut pos = s;
            while pos < e {
                let mut next_end = (pos + target_block_bytes).min(e);
                while next_end > pos && !text.is_char_boundary(next_end) {
                    next_end -= 1;
                }
                if next_end == pos {
                    let mut step = pos + 1;
                    while step < e && !text.is_char_boundary(step) {
                        step += 1;
                    }
                    next_end = step;
                }
                blocks.push(Passage {
                    binding_id: binding.id.clone(),
                    payload_digest: binding.payload_digest,
                    start_byte: u64::try_from(pos).expect("pos fits u64"),
                    end_byte: u64::try_from(next_end).expect("next_end fits u64"),
                    extraction_ref: binding.extraction_ref,
                });
                pos = next_end;
            }
        } else {
            match cur_start {
                None => {
                    cur_start = Some(s);
                    cur_end = e;
                }
                Some(cs) if e - cs <= target_block_bytes => {
                    cur_end = e;
                }
                Some(cs) => {
                    blocks.push(Passage {
                        binding_id: binding.id.clone(),
                        payload_digest: binding.payload_digest,
                        start_byte: u64::try_from(cs).expect("start fits u64"),
                        end_byte: u64::try_from(cur_end).expect("end fits u64"),
                        extraction_ref: binding.extraction_ref,
                    });
                    cur_start = Some(s);
                    cur_end = e;
                }
            }
        }
    }
    if let Some(cs) = cur_start {
        blocks.push(Passage {
            binding_id: binding.id.clone(),
            payload_digest: binding.payload_digest,
            start_byte: u64::try_from(cs).expect("start fits u64"),
            end_byte: u64::try_from(cur_end).expect("end fits u64"),
            extraction_ref: binding.extraction_ref,
        });
    }
    Ok(blocks)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_digest_collision_control_is_refused() {
        let mut col_store = PayloadStore::new();
        let d = Digest::of(b"payload-1");
        col_store
            .admit_with_explicit_digest_for_collision_control(d, b"payload-1".to_vec())
            .expect("first ok");
        assert_eq!(
            col_store.admit_with_explicit_digest_for_collision_control(d, b"payload-2".to_vec()),
            Err(ReadingError::DigestCollision { digest: d })
        );
    }
}
