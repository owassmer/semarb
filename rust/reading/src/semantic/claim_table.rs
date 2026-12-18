//! Dense `ClaimId(u32)` interning and per-fold `Arc<str>` deduplication for System One's
//! internal state (`live.rs` and `observed.rs`).
//!
//! Each distinct [`ClaimKey`] is allocated once inside [`ClaimTable`] and stored as a 4-byte
//! `Copy` [`ClaimId`] across all internal maps, sets, text families, and reverse token indices,
//! resolving back to [`ClaimKey`] strictly at external lowering/publication boundaries.
//!
//! In a Meaning root (`super::root`), [`ClaimTable`] encodes its `keys` vector once and leaves
//! its reverse lookup `index` derived, rebuilt on restore in one linear pass with zero string
//! reallocations.

use super::egraph::ClaimKey;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use view::encoding::{Encoded, Form, Input, Malformed};

/// Dense 4-byte handle into [`ClaimTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct ClaimId(u32);

impl ClaimId {
    #[cfg(test)]
    pub(super) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    fn index(self) -> usize {
        usize::try_from(self.0).expect("ClaimId u32 fits usize")
    }
}

impl Encoded for ClaimId {
    fn encode(&self, out: &mut Vec<u8>) {
        self.0.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Self(u32::decode(input)?))
    }

    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![("0", <u32 as Encoded>::form)],
        );
    }
}

/// Deterministic append-only intern table mapping each distinct [`ClaimKey`] to one [`ClaimId`].
#[derive(Default)]
pub(super) struct ClaimTable {
    keys: Vec<Arc<ClaimKey>>,
    index: HashMap<Arc<ClaimKey>, ClaimId>,
}

impl ClaimTable {
    /// Intern `key`, allocating it once on first sight and reusing its [`ClaimId`] thereafter.
    pub(super) fn intern(&mut self, key: &ClaimKey) -> ClaimId {
        if let Some(&id) = self.index.get(key) {
            return id;
        }
        let id = ClaimId(u32::try_from(self.keys.len()).expect("claim count fits u32"));
        let shared = Arc::new(key.clone());
        self.keys.push(Arc::clone(&shared));
        self.index.insert(shared, id);
        id
    }

    /// Look up an existing [`ClaimKey`] without allocating.
    pub(super) fn get(&self, key: &ClaimKey) -> Option<ClaimId> {
        self.index.get(key).copied()
    }

    /// Resolve a [`ClaimId`] to its canonical [`ClaimKey`].
    pub(super) fn key(&self, id: ClaimId) -> &ClaimKey {
        &self.keys[id.index()]
    }

    /// Resolve a [`ClaimId`] to its shared [`Arc<ClaimKey>`].
    pub(super) fn arc(&self, id: ClaimId) -> &Arc<ClaimKey> {
        &self.keys[id.index()]
    }

    /// Stream `keys` in bounded chunks for Meaning root persistence (exact wire parity with `Encoded`).
    pub(super) fn encode_stream(&self, out: &mut super::root::RootSink<'_>) -> std::io::Result<()> {
        out.put_slice(&self.keys)
    }

    /// Rebuild the derived reverse lookup map after restoring `keys` from a Meaning root.
    pub(super) fn rebuild_index(&mut self) {
        self.index.clear();
        self.index.reserve(self.keys.len());
        for (idx, shared) in self.keys.iter().enumerate() {
            let id = ClaimId(u32::try_from(idx).expect("claim count fits u32"));
            self.index.insert(Arc::clone(shared), id);
        }
    }
}

impl Encoded for ClaimTable {
    fn encode(&self, out: &mut Vec<u8>) {
        let ClaimTable { keys, index: _ } = self;
        keys.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let keys: Vec<Arc<ClaimKey>> = Encoded::decode(input)?;
        Ok(Self {
            keys,
            index: HashMap::new(),
        })
    }

    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![("keys", <Vec<Arc<ClaimKey>> as Encoded>::form)],
        );
    }
}

/// Per-fold string deduplicator for high-repetition metadata (`pool`, fixing keys, verbatim keys,
/// undeclared reasons). Strictly derived; rebuilt on Meaning root restore.
#[derive(Default)]
pub(super) struct StringInterner {
    held: HashSet<Arc<str>>,
}

impl StringInterner {
    pub(super) fn intern(&mut self, value: &str) -> Arc<str> {
        if let Some(existing) = self.held.get(value) {
            return Arc::clone(existing);
        }
        let shared: Arc<str> = Arc::from(value);
        self.held.insert(Arc::clone(&shared));
        shared
    }

    pub(super) fn intern_shared(&mut self, value: &mut Arc<str>) {
        if let Some(existing) = self.held.get(value.as_ref()) {
            if !Arc::ptr_eq(existing, value) {
                *value = Arc::clone(existing);
            }
            return;
        }
        self.held.insert(Arc::clone(value));
    }
}
