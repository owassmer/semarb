//! Canonical compressed binary trie over domain-separated SHA-256 keys.
//! Each fork is the first differing bit of its descendants. Neither insertion
//! order nor the sequence of removed keys can affect the resulting root.
use super::{count, Agreement, Closure, Path, Series};
use sha2::{Digest, Sha256};

pub(super) type Hash = [u8; 32];

#[derive(Clone, Default)]
pub(super) struct Commitment(Option<Node>);

#[derive(Clone)]
struct Node {
    first: Hash,
    root: Hash,
    children: Option<(usize, Box<[Node; 2]>)>,
}

fn divergence(a: &Hash, b: &Hash) -> usize {
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        if x != y {
            return i * 8 + usize::try_from((x ^ y).leading_zeros()).expect("byte prefix");
        }
    }
    a.len() * 8
}

fn side(key: &Hash, bit: usize) -> usize {
    usize::from(key[bit / 8] & (128 >> (bit % 8)) != 0)
}

impl Node {
    fn leaf(first: Hash, value: Hash) -> Self {
        let root = Sha256::new()
            .chain_update(b"observation:leaf:v1")
            .chain_update(first)
            .chain_update(value)
            .finalize()
            .into();
        Self {
            first,
            root,
            children: None,
        }
    }

    fn fork_hash(bit: usize, children: &[Node; 2]) -> Hash {
        Sha256::new()
            .chain_update(b"observation:fork:v1")
            .chain_update(count(bit).to_le_bytes())
            .chain_update(children[0].root)
            .chain_update(children[1].root)
            .finalize()
            .into()
    }

    /// Return true only when this entire subtree was removed. Replacing
    /// a live value rehashes its ancestors in place without allocating.
    fn edit(&mut self, key: Hash, value: Option<Hash>) -> bool {
        let common = divergence(&key, &self.first);
        if let Some((bit, children)) = &mut self.children {
            if *bit <= common {
                let index = side(&key, *bit);
                if children[index].edit(key, value) {
                    let (_, old) = self.children.take().expect("edited fork");
                    let [left, right] = *old;
                    *self = if index == 0 { right } else { left };
                } else {
                    self.first = children[0].first;
                    self.root = Self::fork_hash(*bit, children);
                }
                return false;
            }
        }
        if self.first == key {
            let Some(v) = value else {
                return true;
            };
            *self = Self::leaf(key, v);
            return false;
        }
        let Some(v) = value else {
            return false;
        };
        let previous = Self {
            first: self.first,
            root: self.root,
            children: self.children.take(),
        };
        let leaf = Self::leaf(key, v);
        let pair = Box::new(if key < self.first {
            [leaf, previous]
        } else {
            [previous, leaf]
        });
        self.first = pair[0].first;
        self.root = Self::fork_hash(common, &pair);
        self.children = Some((common, pair));
        false
    }
}

pub(super) fn identity(tag: &[u8], series: &Series) -> Sha256 {
    let mut h = Sha256::new();
    for part in [tag, &series.publisher.0, &series.publisher.1, &series.id] {
        h.update(count(part.len()).to_le_bytes());
        h.update(part);
    }
    h
}

impl Commitment {
    pub fn root(&self) -> Hash {
        match &self.0 {
            Some(node) => node.root,
            None => Sha256::digest(b"observation:empty:v1").into(),
        }
    }

    pub fn set(&mut self, key: Hash, value: Option<Hash>) {
        if let Some(node) = &mut self.0 {
            if node.edit(key, value) {
                self.0 = None;
            }
        } else {
            self.0 = value.map(|v| Node::leaf(key, v));
        }
    }

    pub fn path(&mut self, series: &Series, path: &Path) {
        let key = identity(b"path", series).finalize().into();
        let mut h = Sha256::new();
        h.update(count(path.len()).to_le_bytes());
        if let Some(last) = path.last_ms() {
            h.update(last.to_le_bytes());
        }
        h.update(path.conflicts.to_le_bytes());
        self.set(key, Some(h.finalize().into()));
    }

    pub fn agreement(&mut self, id: &(Series, i64, Closure), a: &Agreement) {
        let key = identity(b"agreement", &id.0)
            .chain_update(id.1.to_le_bytes())
            .chain_update([u8::from(id.2 == Closure::StartOpenEndClosed)])
            .finalize()
            .into();
        let mut h = Sha256::new();
        for n in [a.compared, a.disagreed, a.trials, a.misses, a.unstated] {
            h.update(n.to_le_bytes());
        }
        self.set(key, Some(h.finalize().into()));
    }
}

#[cfg(test)]
#[test]
fn roots_follow_recorded_replacements_and_withdrawals_in_any_order() {
    use view::encoding::Encoded;
    let tape = super::tests::rows();
    let mut tree = Commitment::default();
    let mut rows = std::collections::BTreeMap::new();
    for (index, row) in tape.iter().enumerate() {
        let key = Sha256::digest(count(index).to_le_bytes()).into();
        let mut bytes = Vec::new();
        row.value.encode(&mut bytes);
        let value = Sha256::digest(&bytes).into();
        tree.set(key, Some(value));
        rows.insert(key, value);
    }
    let original = tree.root();
    for (index, (key, value)) in rows.iter().enumerate() {
        if index % 2 == 0 {
            tree.set(*key, None);
        } else {
            tree.set(*key, Some(Sha256::digest(value).into()));
        }
    }
    assert_ne!(original, tree.root());
    let mut reverse = Commitment::default();
    for (index, (key, value)) in rows.iter().enumerate().rev() {
        if index % 2 == 1 {
            reverse.set(*key, Some(Sha256::digest(value).into()));
        }
    }
    assert_eq!(tree.root(), reverse.root());
    for (key, value) in rows.iter().rev() {
        tree.set(*key, Some(*value));
        reverse.set(*key, None);
    }
    assert_eq!(original, tree.root());
    assert_eq!(reverse.root(), Commitment::default().root());
}
