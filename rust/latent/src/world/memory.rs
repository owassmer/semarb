//! The memory an observation's neighbours are recalled from (`NEIGHBORHOOD.md`): every subject the
//! history tracks, under a key with two parts. Its **state part** is a learned affine map of its
//! latest features for its kind, recomputed whenever its track moves; its **text part** is a learned
//! linear map of its text code (its own statements read by the reader), for the subjects the tape
//! states text about. A row's query has the same two parts, from its own latest features and its
//! own code. The network scores every neighbour with the same maps, so what the memory recalls is
//! what the network's attention is trained on.
//!
//! Recall is two-stage. Candidates are the subjects in the inverted-file lists whose centroids score
//! highest against the text part of the query, plus every subject with no text code; candidates are
//! then rescored with the full key and the best `neighbors` kept. The centroids are rebuilt
//! deterministically whenever the maps change, and whenever the coded subjects have quadrupled since
//! the last build, so a list holds about √n subjects and a row reads `probes` of them.
use super::history::{Features, F};
use crate::number::float_of_usize;
use crate::subject::SUBJECT_KINDS;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

/// Width of a subject's text code: its statements pooled by the reader, mapped by `text_code`.
// classified(measured_machine): width of the text code each tracked subject keeps
pub(super) const CODE: usize = 64;
pub(super) type Code = [f32; CODE];

/// The learned recall maps, copied from the network: per subject kind a state key map and a text
/// key map, and the row's state and text query maps.
#[derive(Clone)]
pub struct Recall {
    /// How many subjects recall returns for one row.
    pub(super) neighbors: usize,
    /// How many inverted-file lists one row reads.
    probes: usize,
    dims: usize,
    keys: Vec<Map>,
    text_keys: Vec<Map>,
    query: Map,
    text_query: Map,
}

/// `dims` outputs of a linear map of `input` values, with an offset where the network's map has
/// one; weights input-major, as the network's `Linear` stores them.
#[derive(Clone)]
struct Map {
    input: usize,
    weight: Vec<f32>,
    bias: Option<Vec<f32>>,
}

impl Map {
    fn new(input: usize, dims: usize, weight: Vec<f32>, bias: Option<Vec<f32>>) -> Result<Self, String> {
        if weight.len() != input * dims || bias.as_ref().is_some_and(|b| b.len() != dims) {
            return Err("recall map of the wrong shape".into());
        }
        Ok(Self { input, weight, bias })
    }
    fn apply(&self, x: &[f32], out: &mut [f32]) {
        let dims = out.len();
        match &self.bias {
            Some(bias) => out.copy_from_slice(bias),
            None => out.fill(0.),
        }
        for (i, xi) in x.iter().enumerate().take(self.input) {
            if *xi == 0. {
                continue;
            }
            for (o, w) in out.iter_mut().zip(&self.weight[i * dims..(i + 1) * dims]) {
                *o += xi * w;
            }
        }
    }
}

/// A map's weights and offset as the network hands them over.
pub(super) type Weights = (Vec<f32>, Option<Vec<f32>>);

impl Recall {
    pub(super) fn new(
        neighbors: usize,
        probes: usize,
        dims: usize,
        keys: Vec<Weights>,
        text_keys: Vec<Weights>,
        query: Weights,
        text_query: Weights,
    ) -> Result<Self, String> {
        if dims == 0 || probes == 0 || keys.len() != SUBJECT_KINDS || text_keys.len() != SUBJECT_KINDS {
            return Err("recall maps do not cover every subject kind".into());
        }
        let maps = |input: usize, all: Vec<Weights>| {
            all.into_iter()
                .map(|(w, b)| Map::new(input, dims, w, b))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(Self {
            neighbors,
            probes,
            dims,
            keys: maps(F, keys)?,
            text_keys: maps(CODE, text_keys)?,
            query: Map::new(F, dims, query.0, query.1)?,
            text_query: Map::new(CODE, dims, text_query.0, text_query.1)?,
        })
    }
}

/// Every tracked subject, one row each, in the order subjects were first tracked.
#[derive(Default)]
pub(super) struct Memory {
    recall: Option<Recall>,
    rows: BTreeMap<Vec<u8>, usize>,
    subjects: Vec<Vec<u8>>,
    kinds: Vec<usize>,
    codes: Vec<Option<Code>>,
    /// Per row, `dims` values each: the state part and the text part of its key.
    state: Vec<f32>,
    text: Vec<f32>,
    index: Index,
}

/// The inverted file over the text parts of coded subjects' keys.
#[derive(Default)]
struct Index {
    centroids: Vec<f32>,
    lists: Vec<Vec<usize>>,
    /// Coded subjects not yet under a centroid (before the first build).
    loose: Vec<usize>,
    /// Subjects with no text code, read by every recall.
    uncoded: Vec<usize>,
    /// How many coded subjects the last build indexed.
    built: usize,
}

// classified(measured_machine): Lloyd iterations of each deterministic centroid build
const ITERATIONS: usize = 4;
/// The index is rebuilt once the coded subjects have grown this many times since the last build, so
/// a list stays about √n long while subjects arrive between refreshes.
// classified(measured_machine): growth factor of the coded subjects that triggers a rebuild
const REBUILD_GROWTH: usize = 4;

impl Memory {
    fn dims(&self) -> usize {
        self.recall.as_ref().map(|r| r.dims).into_iter().sum()
    }
    fn row_of(&mut self, subject: &[u8], kind: usize) -> usize {
        if let Some(&row) = self.rows.get(subject) {
            return row;
        }
        let row = self.subjects.len();
        let dims = self.dims();
        self.rows.insert(subject.to_vec(), row);
        self.subjects.push(subject.to_vec());
        self.kinds.push(kind);
        self.codes.push(None);
        self.state.extend(std::iter::repeat_n(0., dims));
        self.text.extend(std::iter::repeat_n(0., dims));
        self.index.uncoded.push(row);
        row
    }
    /// Key `subject`'s state from its latest features, adding it on its first track.
    pub(super) fn update(&mut self, subject: &[u8], kind: usize, latest: &Features) -> Result<(), String> {
        if self.recall.is_none() {
            return Ok(());
        }
        let row = self.row_of(subject, kind);
        let dims = self.dims();
        let recall = self.recall.as_ref().ok_or("unkeyed memory")?;
        recall
            .keys
            .get(kind)
            .ok_or("unknown subject kind")?
            .apply(latest, &mut self.state[row * dims..(row + 1) * dims]);
        Ok(())
    }
    /// Give `subject` its text code, from its own statements.
    pub(super) fn set_code(&mut self, subject: &[u8], code: Code) -> Result<(), String> {
        let &row = self.rows.get(subject).ok_or("code for an untracked subject")?;
        let dims = self.dims();
        let recall = self.recall.as_ref().ok_or("unkeyed memory")?;
        recall.text_keys[self.kinds[row]].apply(&code, &mut self.text[row * dims..(row + 1) * dims]);
        let first = self.codes[row].is_none();
        self.codes[row] = Some(code);
        if first {
            self.index.uncoded.retain(|r| *r != row);
            match self.nearest(row) {
                Some(list) => self.index.lists[list].push(row),
                None => self.index.loose.push(row),
            }
            let coded = self.codes.iter().filter(|c| c.is_some()).count();
            if coded >= self.index.built.max(1) * REBUILD_GROWTH {
                self.build();
            }
        }
        Ok(())
    }
    pub(super) fn code(&self, subject: &[u8]) -> Option<&Code> {
        self.rows.get(subject).and_then(|&row| self.codes[row].as_ref())
    }
    /// The centroid list whose centroid is closest to `row`'s text part.
    fn nearest(&self, row: usize) -> Option<usize> {
        let dims = self.dims();
        let x = &self.text[row * dims..(row + 1) * dims];
        self.index
            .centroids
            .chunks_exact(dims)
            .enumerate()
            .min_by(|(_, a), (_, b)| distance(x, a).total_cmp(&distance(x, b)))
            .map(|(list, _)| list)
    }
    /// Rebuild the centroids over every coded subject: √n of them, started from the first coded
    /// subjects in first-tracked order, refined by a fixed number of Lloyd iterations.
    fn build(&mut self) {
        let dims = self.dims();
        let coded: Vec<usize> = (0..self.subjects.len()).filter(|r| self.codes[*r].is_some()).collect();
        self.index.built = coded.len();
        let count = coded.len().isqrt().max(1);
        if coded.is_empty() || dims == 0 {
            return;
        }
        let mut centroids: Vec<f32> = coded
            .iter()
            .take(count)
            .flat_map(|r| self.text[r * dims..(r + 1) * dims].iter().copied())
            .collect();
        let mut lists = vec![Vec::new(); count];
        for _ in 0..ITERATIONS {
            lists.iter_mut().for_each(Vec::clear);
            for &r in &coded {
                let x = &self.text[r * dims..(r + 1) * dims];
                let list = centroids
                    .chunks_exact(dims)
                    .enumerate()
                    .min_by(|(_, a), (_, b)| distance(x, a).total_cmp(&distance(x, b)))
                    .map(|(list, _)| list)
                    .expect("at least one centroid");
                lists[list].push(r);
            }
            for (list, members) in lists.iter().enumerate() {
                if members.is_empty() {
                    continue;
                }
                let centroid = &mut centroids[list * dims..(list + 1) * dims];
                centroid.fill(0.);
                for &r in members {
                    for (c, x) in centroid.iter_mut().zip(&self.text[r * dims..(r + 1) * dims]) {
                        *c += x;
                    }
                }
                let size = float_of_usize(members.len());
                centroid.iter_mut().for_each(|c| *c /= size);
            }
        }
        self.index.centroids = centroids;
        self.index.lists = lists;
        self.index.loose.clear();
    }
    /// Take new maps and rekey every subject in `tracked` (subject, kind, latest, code), in the
    /// order the history first tracked them; the index is rebuilt under the new text maps.
    pub(super) fn refresh<'a>(
        &mut self,
        recall: Recall,
        tracked: impl Iterator<Item = (&'a [u8], usize, &'a Features, Option<Code>)>,
    ) -> Result<(), String> {
        *self = Memory {
            recall: Some(recall),
            ..Memory::default()
        };
        for (subject, kind, latest, code) in tracked {
            self.update(subject, kind, latest)?;
            if let Some(code) = code {
                let row = self.rows[subject];
                let dims = self.dims();
                let recall = self.recall.as_ref().ok_or("unkeyed memory")?;
                recall.text_keys[kind].apply(&code, &mut self.text[row * dims..(row + 1) * dims]);
                self.codes[row] = Some(code);
                self.index.uncoded.retain(|r| *r != row);
            }
        }
        self.build();
        Ok(())
    }
    pub(super) fn maps(&self) -> Option<&Recall> {
        self.recall.as_ref()
    }
    /// Every tracked subject's code, by subject, for a refresh.
    pub(super) fn codes(&self) -> BTreeMap<Vec<u8>, Code> {
        self.subjects
            .iter()
            .zip(&self.codes)
            .filter_map(|(s, c)| c.map(|c| (s.clone(), c)))
            .collect()
    }
    /// The subjects whose keys score highest against the query of `latest` and `own` (the asking
    /// listing's code), best first, at most `neighbors`, none of `exclude`. Equal scores go to the
    /// subject tracked first.
    pub(super) fn recall(&self, latest: &Features, own: Option<&Code>, exclude: &[&[u8]]) -> Vec<&[u8]> {
        let Some(recall) = &self.recall else {
            return Vec::new();
        };
        if recall.neighbors == 0 {
            return Vec::new();
        }
        let dims = recall.dims;
        let mut q_state = vec![0.; dims];
        recall.query.apply(latest, &mut q_state);
        let mut q_text = vec![0.; dims];
        if let Some(own) = own {
            recall.text_query.apply(own, &mut q_text);
        }
        let query: Vec<f32> = q_state.iter().zip(&q_text).map(|(a, b)| a + b).collect();
        // Stage one: the lists whose centroids score highest against the text query.
        let mut lists: Vec<(Score, usize)> = self
            .index
            .centroids
            .chunks_exact(dims)
            .enumerate()
            .map(|(list, c)| (Score(dot(c, &q_text)), list))
            .collect();
        lists.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        let candidates = lists
            .iter()
            .take(recall.probes)
            .flat_map(|(_, list)| self.index.lists[*list].iter())
            .chain(&self.index.loose)
            .chain(&self.index.uncoded);
        // Stage two: the full key against the full query.
        let mut best: BinaryHeap<Reverse<(Score, Reverse<usize>)>> = BinaryHeap::new();
        for &row in candidates {
            let subject = &self.subjects[row];
            if exclude.iter().any(|x| *x == subject.as_slice()) {
                continue;
            }
            let key = (0..dims).map(|d| self.state[row * dims + d] + self.text[row * dims + d]);
            let score = Score(key.zip(&query).map(|(k, q)| k * q).sum());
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

fn dot(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}
fn distance(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b).map(|(x, y)| (x - y) * (x - y)).sum()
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

    /// One-dimensional maps: a subject's state key is its feature 0 times its kind's weight, its
    /// text key is its code's entry 0; the query reads the row's feature 0 and its code's entry 0.
    fn recall(neighbors: usize, probes: usize, kind_weights: [f32; SUBJECT_KINDS]) -> Recall {
        let pick = |input: usize, w: f32| {
            let mut weight = vec![0.; input];
            weight[0] = w;
            (weight, None)
        };
        Recall::new(
            neighbors,
            probes,
            1,
            kind_weights.iter().map(|w| pick(F, *w)).collect(),
            (0..SUBJECT_KINDS).map(|_| pick(CODE, 1.)).collect(),
            pick(F, 1.),
            pick(CODE, 1.),
        )
        .expect("shapes")
    }
    fn features(x: f32) -> Features {
        let mut f = [0.; F];
        f[0] = x;
        f
    }
    fn code(x: f32) -> Code {
        let mut c = [0.; CODE];
        c[0] = x;
        c
    }

    /// Recall ranks every tracked subject by its full key, best first, at most `neighbors`, never
    /// the asker; a subject that moves is re-ranked at once; a refresh rekeys every subject under new
    /// maps; equal scores go to the subject tracked first.
    #[test]
    fn recall_ranks_every_tracked_subject_by_its_current_key() {
        let mut memory = Memory::default();
        memory
            .refresh(recall(2, 1, [1.; SUBJECT_KINDS]), std::iter::empty())
            .expect("refresh");
        for (subject, x) in [(b"a", 0.5), (b"b", 2.), (b"c", 1.), (b"d", 3.)] {
            memory.update(subject, 0, &features(x)).expect("update");
        }
        let asking = features(1.);
        assert_eq!(memory.recall(&asking, None, &[]), vec![b"d".as_slice(), b"b".as_slice()]);
        assert_eq!(
            memory.recall(&asking, None, &[b"d".as_slice()]),
            vec![b"b".as_slice(), b"c".as_slice()]
        );
        memory.update(b"a", 0, &features(9.)).expect("update");
        assert_eq!(memory.recall(&asking, None, &[]), vec![b"a".as_slice(), b"d".as_slice()]);
        let mut kinds = [1.; SUBJECT_KINDS];
        kinds[1] = -1.;
        let tracked = [
            (b"a".as_slice(), 0, features(0.5), None),
            (b"b".as_slice(), 0, features(2.), None),
            (b"c".as_slice(), 1, features(5.), None),
            (b"d".as_slice(), 0, features(2.), None),
        ];
        memory
            .refresh(recall(4, 1, kinds), tracked.iter().map(|(s, k, f, c)| (*s, *k, f, *c)))
            .expect("refresh");
        assert_eq!(
            memory.recall(&asking, None, &[]),
            vec![b"b".as_slice(), b"d".as_slice(), b"a".as_slice(), b"c".as_slice()]
        );
        let mut unkeyed = Memory::default();
        unkeyed.update(b"a", 0, &features(1.)).expect("update");
        assert!(unkeyed.recall(&asking, None, &[]).is_empty());
    }

    /// Two subjects in the same state are told apart by their text, and the asking listing's own
    /// code decides which it recalls.
    #[test]
    fn text_separates_subjects_with_the_same_state() {
        let mut memory = Memory::default();
        memory
            .refresh(recall(1, 1, [0.; SUBJECT_KINDS]), std::iter::empty())
            .expect("refresh");
        for subject in [b"bitcoin-ladder".as_slice(), b"rain-ladder".as_slice()] {
            memory.update(subject, 0, &features(1.)).expect("update");
        }
        memory.set_code(b"bitcoin-ladder", code(1.)).expect("code");
        memory.set_code(b"rain-ladder", code(-1.)).expect("code");
        let asking = features(1.);
        assert_eq!(memory.recall(&asking, Some(&code(1.)), &[]), vec![b"bitcoin-ladder".as_slice()]);
        assert_eq!(memory.recall(&asking, Some(&code(-1.)), &[]), vec![b"rain-ladder".as_slice()]);
    }

    /// Stage one reads only the probed lists: with the index built over many coded subjects and one
    /// list probed, the recalled subject is the best in the list nearest the text query, and a
    /// subject with no code is always a candidate.
    #[test]
    fn the_index_probes_the_lists_nearest_the_text_query() {
        let mut memory = Memory::default();
        memory
            .refresh(recall(1, 1, [0.; SUBJECT_KINDS]), std::iter::empty())
            .expect("refresh");
        // Two clusters of text: far negative and far positive.
        let mut subjects = Vec::new();
        for i in 0..64u8 {
            let s = vec![b'p', i];
            memory.update(&s, 0, &features(0.)).expect("update");
            subjects.push(s);
        }
        for (i, s) in subjects.iter().enumerate() {
            let x = if i % 2 == 0 { -10. - float_of_usize(i) } else { 10. + float_of_usize(i) };
            memory.set_code(s, code(x)).expect("code");
        }
        assert!(memory.index.centroids.len() > 1, "the index is built");
        let recalled = memory.recall(&features(0.), Some(&code(1.)), &[]);
        assert_eq!(recalled.len(), 1);
        assert_eq!(recalled[0], subjects[63].as_slice(), "the best of the positive cluster");
        // A subject with no code competes in every recall.
        memory.update(b"series", 3, &features(0.)).expect("update");
        let mut series_wins = recall(1, 1, [0.; SUBJECT_KINDS]);
        series_wins.keys[3].bias = Some(vec![1e9]);
        let tracked: Vec<(Vec<u8>, usize, Features, Option<Code>)> = subjects
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let x = if i % 2 == 0 { -10. - float_of_usize(i) } else { 10. + float_of_usize(i) };
                (s.clone(), 0, features(0.), Some(code(x)))
            })
            .chain([(b"series".to_vec(), 3, features(0.), None)])
            .collect();
        memory
            .refresh(series_wins, tracked.iter().map(|(s, k, f, c)| (s.as_slice(), *k, f, *c)))
            .expect("refresh");
        assert_eq!(memory.recall(&features(0.), Some(&code(1.)), &[]), vec![b"series".as_slice()]);
    }
}
