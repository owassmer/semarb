use std::collections::BTreeMap;
use std::sync::Arc;

// The root and the ordered pages are shared by in-flight solves. A writer
// copies only the directory and touched pages. Page size affects storage
// locality alone. A split retains both halves and every key.
type Directory<K, V> = BTreeMap<K, Arc<BTreeMap<K, V>>>;

#[derive(Clone, Debug)]
pub(crate) struct Pages<K, V>(Arc<Directory<K, V>>);

impl<K, V> Default for Pages<K, V> {
    fn default() -> Self {
        Self(Arc::default())
    }
}

impl<K: Ord + Clone, V: Clone> Pages<K, V> {
    pub(crate) fn floor(&self, key: &K) -> Option<&V> {
        let mut pages = self.0.range(..=key).rev();
        let (_, page) = pages.next()?;
        // Removing the first entry leaves the page boundary in place.
        // A query in the gap still belongs to the preceding range.
        page.range(..=key).next_back()
            .or_else(|| pages.next()?.1.last_key_value())
            .map(|(_, value)| value)
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        self.0.range(..=key).next_back()?.1.get(key)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.0.values().flat_map(|page| page.values())
    }

    pub(crate) fn remove(&mut self, key: &K) {
        let pages = Arc::make_mut(&mut self.0);
        let Some((start, page)) = pages.range_mut(..=key).next_back() else {
            return;
        };
        if page.contains_key(key) {
            Arc::make_mut(page).remove(key);
            if page.is_empty() {
                let start = start.clone();
                pages.remove(&start);
            }
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) {
        // classified(estimated_band): split copy-on-write pages at 128 entries to bound copying per mutation.
        const PAGE: usize = 128;
        let pages = Arc::make_mut(&mut self.0);
        // Descending receipt order grows the leftmost page by moving its
        // lower boundary; it must not create a directory entry per name.
        if pages.first_key_value().is_some_and(|(start, _)| &key < start) {
            let (_, first) = pages.pop_first().expect("existing first page");
            pages.insert(key.clone(), first);
        }
        if pages.is_empty() {
            pages.insert(key.clone(), Arc::default());
        }
        let (_, page) = pages.range_mut(..=&key).next_back().expect("key has a page");
        let entries = Arc::make_mut(page);
        entries.insert(key, value);
        if entries.len() > PAGE {
            let mid = entries
                .keys()
                .nth(PAGE / 2)
                .expect("page over capacity")
                .clone();
            let right = entries.split_off(&mid);
            pages.insert(mid, Arc::new(right));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn descending_names_split_and_removing_a_boundary_preserves_the_previous_range() {
        let mut pages = Pages::default();
        for key in (0..512).rev() {
            pages.insert(key, key);
        }
        assert!(pages.0.len() < 10);
        let frozen = pages.clone();
        let boundary = *frozen.0.keys().nth(1).unwrap();
        pages.remove(&boundary);
        assert_eq!(frozen.get(&boundary), Some(&boundary));
        assert_eq!(pages.get(&boundary), None);
        assert_eq!(pages.floor(&boundary), Some(&(boundary - 1)));
        assert_eq!(pages.values().count(), 511);
    }
}
