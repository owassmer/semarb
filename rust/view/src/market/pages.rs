use std::collections::BTreeMap;
use std::sync::Arc;

// The root and the ordered pages are shared by in-flight solves. A writer
// copies only the directory and touched pages. Page size affects storage
// locality alone. A split retains both halves and every key.
#[derive(Clone, Debug)]
pub(crate) struct Pages<K, V>(pub(crate) BTreeMap<K, Arc<BTreeMap<K, V>>>);

impl<K, V> Default for Pages<K, V> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<K: Ord + Clone, V: Clone> Pages<K, V> {
    pub(crate) fn floor(&self, key: &K) -> Option<&V> {
        self.0
            .range(..=key)
            .next_back()?
            .1
            .range(..=key)
            .next_back()
            .map(|(_, v)| v)
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        self.0.range(..=key).next_back()?.1.get(key)
    }

    pub(crate) fn remove(&mut self, key: &K) {
        let Some((start, page)) = self.0.range_mut(..=key).next_back() else {
            return;
        };
        if page.contains_key(key) {
            Arc::make_mut(page).remove(key);
            if page.is_empty() {
                let start = start.clone();
                self.0.remove(&start);
            }
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) {
        const PAGE: usize = 128;
        let Some((_, page)) = self.0.range_mut(..=key.clone()).next_back() else {
            self.0
                .insert(key.clone(), Arc::new(BTreeMap::from([(key, value)])));
            return;
        };
        let entries = Arc::make_mut(page);
        entries.insert(key, value);
        if entries.len() > PAGE {
            let mid = entries
                .keys()
                .nth(PAGE / 2)
                .expect("page over capacity")
                .clone();
            let right = entries.split_off(&mid);
            self.0.insert(mid, Arc::new(right));
        }
    }
}
