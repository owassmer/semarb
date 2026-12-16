//! One latest edit per identity. A reader may skip any number of cuts.
//! Forked writers must never publish different edits under the same cursor.
use std::{
    collections::BTreeMap,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc,
    },
};

#[derive(Clone)]
pub(in crate::outcome) struct Revisions<K> {
    head: Arc<AtomicU64>,
    revision: u64,
    latest: BTreeMap<K, u64>,
    edits: BTreeMap<u64, K>,
}

impl<K> Default for Revisions<K> {
    fn default() -> Self {
        Self {
            head: Arc::default(),
            revision: 0,
            latest: BTreeMap::new(),
            edits: BTreeMap::new(),
        }
    }
}

#[derive(Default)]
pub(in crate::outcome) struct Cursor {
    head: Arc<AtomicU64>,
    revision: u64,
}

impl<K: Ord + Clone> Revisions<K> {
    pub(in crate::outcome) fn mark(&mut self, key: K) {
        let next = self.revision + 1;
        if self
            .head
            .compare_exchange(self.revision, next, Ordering::Relaxed, Ordering::Relaxed)
            .is_err()
        {
            self.head = Arc::new(AtomicU64::new(next));
        }
        self.revision = next;
        if let Some(old) = self.latest.insert(key.clone(), next) {
            self.edits.remove(&old);
        }
        self.edits.insert(next, key);
    }

    /// A different history, restart or backward read needs the full snapshot.
    pub(in crate::outcome) fn since(
        &self,
        cursor: &mut Cursor,
    ) -> Option<impl Iterator<Item = &K>> {
        let prior = cursor.revision;
        let linked = Arc::ptr_eq(&cursor.head, &self.head) && prior <= self.revision;
        cursor.head = self.head.clone();
        cursor.revision = self.revision;
        linked.then(|| self.edits.range((prior + 1)..).map(|(_, key)| key))
    }
}
