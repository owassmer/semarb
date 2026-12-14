//! The memory an observation's neighbours are recalled from (`NEIGHBORHOOD.md`): every subject the
//! history tracks, keyed by a learned linear map of its latest features for its kind, and scored
//! against a row's query, a learned linear map of the row's own latest features, by their inner
//! product. The network scores every neighbour with the same maps, so what the memory recalls is
//! what the network's attention is trained on.
//!
//! A subject's key is recomputed whenever its track moves, so recall reads every subject as it stands
//! at the asking cut; only the maps themselves are as of the last refresh from the network.
use super::history::{Features, F};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

/// The learned recall maps, copied from the network: per subject kind a key map, and one query map.
/// Each map is `dims` outputs of an affine function of `F` features, row-major by input.
#[derive(Clone)]
pub struct Recall {
    /// How many subjects recall returns for one row.
    pub(super) neighbors: usize,
    dims: usize,
    keys: Vec<Affine>,
    query: Affine,
}

#[derive(Clone)]
struct Affine {
    /// `F * dims` weights, input-major, as the network's `Linear` stores them.
    weight: Vec<f32>,
    bias: Vec<f32>,
}

impl Affine {
    fn new(weight: Vec<f32>, bias: Vec<f32>, dims: usize) -> Result<Self, String> {
        if weight.len() != F * dims || bias.len() != dims {
            return Err("recall map of the wrong shape".into());
        }
        Ok(Self { weight, bias })
    }
    fn apply(&self, x: &Features) -> Vec<f32> {
        let dims = self.bias.len();
        let mut out = self.bias.clone();
        for (i, xi) in x.iter().enumerate() {
            if *xi == 0. {
                continue;
            }
            let row = &self.weight[i * dims..(i + 1) * dims];
            for (o, w) in out.iter_mut().zip(row) {
                *o += xi * w;
            }
        }
        out
    }
}

impl Recall {
    /// `keys[kind]` and `query` as (weight, bias) pairs with `dims` outputs each.
    pub(super) fn new(
        neighbors: usize,
        dims: usize,
        keys: Vec<(Vec<f32>, Vec<f32>)>,
        query: (Vec<f32>, Vec<f32>),
    ) -> Result<Self, String> {
        if dims == 0 || keys.len() != crate::subject::SUBJECT_KINDS {
            return Err("recall maps do not cover every subject kind".into());
        }
        Ok(Self {
            neighbors,
            dims,
            keys: keys
                .into_iter()
                .map(|(w, b)| Affine::new(w, b, dims))
                .collect::<Result<_, _>>()?,
            query: Affine::new(query.0, query.1, dims)?,
        })
    }
    /// Maps that recall nothing: for a history whose observations attend only to declared links.
    #[cfg(test)]
    pub(super) fn unkeyed() -> Self {
        let zero = || (vec![0.; F], vec![0.]);
        Self {
            neighbors: 0,
            dims: 1,
            keys: (0..crate::subject::SUBJECT_KINDS)
                .map(|_| {
                    let (weight, bias) = zero();
                    Affine { weight, bias }
                })
                .collect(),
            query: {
                let (weight, bias) = zero();
                Affine { weight, bias }
            },
        }
    }
    pub(super) fn key(&self, kind: usize, latest: &Features) -> Result<Vec<f32>, String> {
        Ok(self.keys.get(kind).ok_or("unknown subject kind")?.apply(latest))
    }
    pub(super) fn query(&self, latest: &Features) -> Vec<f32> {
        self.query.apply(latest)
    }
}

/// Every tracked subject's key, one row each, in the order subjects were first tracked.
#[derive(Default)]
pub(super) struct Memory {
    recall: Option<Recall>,
    rows: BTreeMap<Vec<u8>, usize>,
    subjects: Vec<Vec<u8>>,
    keys: Vec<f32>,
}

impl Memory {
    /// Key `subject` from its latest features, adding it on its first track.
    pub(super) fn update(&mut self, subject: &[u8], kind: usize, latest: &Features) -> Result<(), String> {
        let Some(recall) = &self.recall else {
            return Ok(());
        };
        let key = recall.key(kind, latest)?;
        match self.rows.get(subject) {
            Some(&row) => {
                self.keys[row * recall.dims..(row + 1) * recall.dims].copy_from_slice(&key);
            }
            None => {
                self.rows.insert(subject.to_vec(), self.subjects.len());
                self.subjects.push(subject.to_vec());
                self.keys.extend_from_slice(&key);
            }
        }
        Ok(())
    }
    /// Take new maps and rekey every subject in `tracked` (subject, kind, latest), in the order the
    /// history first tracked them.
    pub(super) fn refresh<'a>(
        &mut self,
        recall: Recall,
        tracked: impl Iterator<Item = (&'a [u8], usize, &'a Features)>,
    ) -> Result<(), String> {
        self.rows.clear();
        self.subjects.clear();
        self.keys.clear();
        self.recall = Some(recall);
        for (subject, kind, latest) in tracked {
            self.update(subject, kind, latest)?;
        }
        Ok(())
    }
    pub(super) fn maps(&self) -> Option<&Recall> {
        self.recall.as_ref()
    }
    /// The subjects whose keys score highest against the query of `latest`, best first, at most
    /// `neighbors` of them and none of `exclude`. Equal scores go to the subject tracked first.
    pub(super) fn recall(&self, latest: &Features, exclude: &[&[u8]]) -> Vec<&[u8]> {
        let Some(recall) = &self.recall else {
            return Vec::new();
        };
        if recall.neighbors == 0 {
            return Vec::new();
        }
        let query = recall.query(latest);
        // A min-heap of the best seen: (score, earlier row first on ties) under total order.
        let mut best: BinaryHeap<Reverse<(Score, Reverse<usize>)>> = BinaryHeap::new();
        for (row, key) in self.keys.chunks_exact(recall.dims).enumerate() {
            let subject = &self.subjects[row];
            if exclude.iter().any(|x| *x == subject.as_slice()) {
                continue;
            }
            let score = Score(key.iter().zip(&query).map(|(k, q)| k * q).sum());
            let entry = Reverse((score, Reverse(row)));
            if best.len() < recall.neighbors {
                best.push(entry);
            } else if best.peek().is_some_and(|worst| entry < *worst) {
                best.pop();
                best.push(entry);
            }
        }
        let mut ranked: Vec<(Score, Reverse<usize>)> = best.into_iter().map(|Reverse(e)| e).collect();
        ranked.sort_by(|a, b| b.cmp(a));
        ranked
            .into_iter()
            .map(|(_, Reverse(row))| self.subjects[row].as_slice())
            .collect()
    }
}

/// An inner product under the total order of IEEE-754, so ranking never depends on NaN handling.
#[derive(Clone, Copy, PartialEq)]
struct Score(f32);
impl Eq for Score {}
impl PartialOrd for Score {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Score {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.total_cmp(&other.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::subject::SUBJECT_KINDS;

    /// Keys and queries that read one feature each: a subject's key is its feature 0 times its
    /// kind's weight, the query is the row's feature 0.
    fn recall(neighbors: usize, kind_weights: [f32; SUBJECT_KINDS]) -> Recall {
        let map = |w: f32| {
            let mut weight = vec![0.; F];
            weight[0] = w;
            (weight, vec![0.])
        };
        Recall::new(
            neighbors,
            1,
            kind_weights.iter().map(|w| map(*w)).collect(),
            map(1.),
        )
        .expect("shapes")
    }
    fn features(x: f32) -> Features {
        let mut f = [0.; F];
        f[0] = x;
        f
    }

    /// Recall returns the best-scoring subjects, best first, at most `neighbors`, never the asker;
    /// a subject that moves is re-ranked at once; a refresh rekeys every subject under new maps;
    /// equal scores go to the subject tracked first.
    #[test]
    fn recall_ranks_every_tracked_subject_by_its_current_key() {
        let mut memory = Memory::default();
        memory
            .refresh(recall(2, [1.; SUBJECT_KINDS]), std::iter::empty())
            .expect("refresh");
        for (subject, x) in [(b"a", 0.5), (b"b", 2.), (b"c", 1.), (b"d", 3.)] {
            memory.update(subject, 0, &features(x)).expect("update");
        }
        let asking = features(1.);
        assert_eq!(memory.recall(&asking, &[]), vec![b"d".as_slice(), b"b".as_slice()]);
        assert_eq!(memory.recall(&asking, &[b"d".as_slice()]), vec![b"b".as_slice(), b"c".as_slice()]);
        // "a" moves above everything.
        memory.update(b"a", 0, &features(9.)).expect("update");
        assert_eq!(memory.recall(&asking, &[]), vec![b"a".as_slice(), b"d".as_slice()]);
        // New maps that weigh kind 1 negatively: rekeying puts "c", now of kind 1, last.
        let mut kinds = [1.; SUBJECT_KINDS];
        kinds[1] = -1.;
        let tracked = [
            (b"a".as_slice(), 0, features(0.5)),
            (b"b".as_slice(), 0, features(2.)),
            (b"c".as_slice(), 1, features(5.)),
            (b"d".as_slice(), 0, features(2.)),
        ];
        memory
            .refresh(recall(4, kinds), tracked.iter().map(|(s, k, f)| (*s, *k, f)))
            .expect("refresh");
        // "b" and "d" tie at 2: "b" was tracked first.
        assert_eq!(
            memory.recall(&asking, &[]),
            vec![b"b".as_slice(), b"d".as_slice(), b"a".as_slice(), b"c".as_slice()]
        );
        // With no maps yet, nothing is recalled and nothing is keyed.
        let mut unkeyed = Memory::default();
        unkeyed.update(b"a", 0, &features(1.)).expect("update");
        assert!(unkeyed.recall(&asking, &[]).is_empty());
    }
}
