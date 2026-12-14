//! The memory an observation's neighbours are recalled from (`NEIGHBORHOOD.md`): every subject the
//! history tracks, one row each, in the order subjects were first tracked.
//!
//! A subject's recall key is a learned map of its **content**, its latest features and, where the
//! tape states text about it, its text code: key = A_kind · latest + T_kind · code + b_kind. The
//! score q · key of a row's query q is linear in the content, so it equals w_kind · content + β_kind,
//! with w_kind = [A_kindᵀ q; T_kindᵀ q] and β_kind = q · b_kind pulled back once per row. The memory
//! therefore indexes content, which no learned map changes: the maps an optimizer step hands over
//! replace the maps and touch no subject.
//!
//! Each kind's subjects are partitioned into inverted-file lists: by text code where the subject has
//! one (codes are fixed once computed), and by latest features where it has none (such a subject
//! moves to its nearest list as it moves). Every list keeps the sum of its members' content as they
//! stand, so its score under any query is exactly its members' mean score. Recall ranks the lists by
//! that score, rescores the members of the best `probes` lists exactly, and keeps the best
//! `neighbors`. A partition is rebuilt (deterministic k-means, about √n lists) once as many subjects
//! have arrived in it since its last build as that build placed, so its builds cost O(n^1.5) per
//! doubling of its subjects, and a recall reads about `probes` · √n subjects.
use super::history::{Features, F};
use crate::number::float_of_usize;
use crate::subject::SUBJECT_KINDS;
use burn::tensor::ElementConversion;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

// classified(measured_machine): width of the text code each tracked subject keeps
/// Width of a subject's text code: its statements pooled by the reader, mapped by `text_code`.
pub(super) const CODE: usize = 64;
pub(super) type Code = [f32; CODE];
/// What a subject's key is a map of: its latest features, then its text code (zero where none).
const CONTENT: usize = F + CODE;
type Content = [f32; CONTENT];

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
    /// `out` = W x + b.
    fn apply(&self, x: &[f32], out: &mut [f32]) {
        let dims = out.len();
        match &self.bias {
            Some(bias) => out.copy_from_slice(bias),
            None => out.fill(0.),
        }
        for (xi, row) in x.iter().zip(self.weight.chunks_exact(dims)).take(self.input) {
            if *xi == 0. {
                continue;
            }
            for (o, w) in out.iter_mut().zip(row) {
                *o += xi * w;
            }
        }
    }
    /// `out` = Wᵀ q, so that out · x = q · (W x) for every x; returns q · b, the offset's part.
    fn pullback(&self, q: &[f32], out: &mut [f32]) -> f32 {
        for (o, row) in out.iter_mut().zip(self.weight.chunks_exact(q.len())) {
            *o = dot(row, q);
        }
        match &self.bias {
            Some(bias) => dot(bias, q),
            None => 0.,
        }
    }
}

/// A map's weights and offset as the network hands them over.
pub(super) type Weights = (Vec<f32>, Option<Vec<f32>>);

/// One row's query pulled back onto each kind's content: a subject of kind `k` scores
/// `weights[k] · content + offsets[k]`, which is the query times its key.
struct Pulled {
    weights: Vec<Content>,
    offsets: Vec<f32>,
}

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
    /// The query of a row with features `latest` and the asking listing's code `own`.
    fn query_of(&self, latest: &Features, own: Option<&Code>) -> Vec<f32> {
        let mut q = vec![0.; self.dims];
        self.query.apply(latest, &mut q);
        if let Some(own) = own {
            let mut text = vec![0.; self.dims];
            self.text_query.apply(own, &mut text);
            for (a, b) in q.iter_mut().zip(&text) {
                *a += b;
            }
        }
        q
    }
    fn pull(&self, q: &[f32]) -> Pulled {
        let mut weights = vec![[0.; CONTENT]; SUBJECT_KINDS];
        let mut offsets = vec![0.; SUBJECT_KINDS];
        for (((w, offset), key), text_key) in weights
            .iter_mut()
            .zip(&mut offsets)
            .zip(&self.keys)
            .zip(&self.text_keys)
        {
            let (state, text) = w.split_at_mut(F);
            *offset = key.pullback(q, state) + text_key.pullback(q, text);
        }
        Pulled { weights, offsets }
    }
}

/// What places a subject among its kind's lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Basis {
    /// Its text code, fixed once computed.
    Text,
    /// Its latest features, for a subject the tape states no text about; it moves as they do.
    State,
}

/// Where a placed subject is: its partition, its list, and its position among the list's members.
#[derive(Clone, Copy)]
struct Place {
    basis: Basis,
    list: usize,
    position: usize,
}

#[derive(Default)]
struct List {
    members: Vec<usize>,
    /// The sum of the members' content as it stands, so the list's score is their mean score.
    sum: Vec<f64>,
}

/// One kind's subjects of one basis, in lists around centroids of that basis.
#[derive(Default)]
struct Partition {
    /// Each list's centroid, `width` values each.
    centroids: Vec<f32>,
    lists: Vec<List>,
    /// How many subjects the last build placed, and how many have been placed since.
    built: usize,
    arrived: usize,
}

#[derive(Default)]
struct Kind {
    text: Partition,
    state: Partition,
}
impl Kind {
    fn part(&self, basis: Basis) -> &Partition {
        match basis {
            Basis::Text => &self.text,
            Basis::State => &self.state,
        }
    }
    fn part_mut(&mut self, basis: Basis) -> &mut Partition {
        match basis {
            Basis::Text => &mut self.text,
            Basis::State => &mut self.state,
        }
    }
}

fn width(basis: Basis) -> usize {
    match basis {
        Basis::Text => CODE,
        Basis::State => F,
    }
}

/// A row's latest features, read where the history keeps them.
pub(super) type Latest<'a> = &'a (dyn Fn(usize) -> &'a Features + Sync);

/// What recall has cost and how near the exhaustive ranking it came, counted as it happened
/// (`NEIGHBORHOOD.md`, "Recall at the universe's scale").
#[derive(Clone, Debug, Default)]
pub struct RecallCensus {
    /// Per subject kind, the subjects placed by their text code and by their state.
    pub placed_by_text: Vec<usize>,
    pub placed_by_state: Vec<usize>,
    /// Per subject kind, the lists of each partition.
    pub text_lists: Vec<usize>,
    pub state_lists: Vec<usize>,
    /// Partition builds: how many, the members they placed, their time, and the slowest and largest.
    pub builds: u64,
    pub built: u64,
    pub build_ns: u128,
    pub slowest_build_ns: u128,
    pub largest_build: usize,
    /// Recalls: how many, the subjects they scored in their second stage, the most one scored, and
    /// their time.
    pub recalls: u64,
    pub scored: u64,
    pub most_scored: u64,
    pub recall_ns: u128,
    /// Recalls also ranked exhaustively: how many, the subjects the exhaustive rankings returned,
    /// and how many of those recall returned too.
    pub audits: u64,
    pub audited: u64,
    pub found: u64,
    /// Citations the tape makes that locate no passage in the document they cite (counted by the
    /// history, which reads such a document whole).
    pub unlocated_citations: usize,
    /// Legs of combinations read through their legs whose instrument the view did not hold when
    /// they were read: such a leg says nothing of the combination (counted by the history).
    pub unstated_legs: u64,
    /// Subjects coded from their statements by the reader, and the time that took, reading their
    /// texts included (counted by the history, which codes them).
    pub coded: u64,
    pub coding_ns: u128,
    /// Texts the coder read through the reader, and texts it found kept by an earlier run of the
    /// same weights (`readings`), so read by none here.
    pub readings_read: u64,
    pub readings_found: u64,
}

/// Every tracked subject, one row each, in the order subjects were first tracked.
pub(super) struct Memory {
    recall: Option<Recall>,
    kinds: Vec<usize>,
    /// Per row, where its text code is in `codes`.
    coded: Vec<Option<usize>>,
    codes: Vec<Code>,
    places: Vec<Option<Place>>,
    partitions: Vec<Kind>,
    /// Rows first tracked, or newly coded, since the last settle, in that order.
    pending: Vec<usize>,
    census: RecallCensus,
}

impl Default for Memory {
    fn default() -> Self {
        Self {
            recall: None,
            kinds: Vec::new(),
            coded: Vec::new(),
            codes: Vec::new(),
            places: Vec::new(),
            partitions: (0..SUBJECT_KINDS).map(|_| Kind::default()).collect(),
            pending: Vec::new(),
            census: RecallCensus::default(),
        }
    }
}

// classified(measured_machine): Lloyd iterations of each deterministic centroid build
const ITERATIONS: usize = 4;

impl Memory {
    /// Take the maps the model has learned. The index holds content, so nothing is rekeyed.
    pub(super) fn set_maps(&mut self, recall: Recall) {
        self.recall = Some(recall);
    }
    /// Whether recall reads this memory: it has maps that ask for at least one neighbour.
    pub(super) fn recalling(&self) -> bool {
        self.recall.as_ref().is_some_and(|recall| recall.neighbors > 0)
    }
    /// Forget every subject, keeping the maps and the census, for a history that starts again.
    pub(super) fn clear(&mut self) {
        *self = Memory {
            recall: self.recall.take(),
            census: std::mem::take(&mut self.census),
            ..Memory::default()
        };
    }
    /// Take `row`, a subject first tracked, of `kind`; it is placed at the next settle.
    pub(super) fn track(&mut self, row: usize, kind: usize) -> Result<(), String> {
        if row != self.kinds.len() || kind >= SUBJECT_KINDS {
            return Err("memory rows out of step with the history".into());
        }
        self.kinds.push(kind);
        self.coded.push(None);
        self.places.push(None);
        self.pending.push(row);
        Ok(())
    }
    pub(super) fn code(&self, row: usize) -> Option<&Code> {
        self.coded
            .get(row)
            .copied()
            .flatten()
            .and_then(|at| self.codes.get(at))
    }
    fn content(&self, row: usize, latest: &Features) -> Content {
        let mut content = [0.; CONTENT];
        let (state, text) = content.split_at_mut(F);
        state.copy_from_slice(latest);
        if let Some(code) = self.code(row) {
            text.copy_from_slice(code);
        }
        content
    }
    /// `row`'s latest features moved from `old` to `new`. Its list's sum follows; a subject placed
    /// by its state moves to the list nearest its new state.
    pub(super) fn moved(&mut self, row: usize, old: &Features, new: &Features) -> Result<(), String> {
        let Some(place) = self.places.get(row).copied().flatten() else {
            // Not placed yet: the next settle places it with its features as they are then.
            return Ok(());
        };
        let kind = self.kinds[row];
        let part = self.partitions[kind].part_mut(place.basis);
        let list = part.lists.get_mut(place.list).ok_or("a place in no list")?;
        for ((s, n), o) in list.sum.iter_mut().zip(new).zip(old) {
            *s += f64::from(*n) - f64::from(*o);
        }
        if place.basis == Basis::State {
            let target = nearest(new, &part.centroids, F).ok_or("a placed subject in an unbuilt partition")?;
            if target != place.list {
                let content = self.content(row, new);
                self.remove(row, &content)?;
                self.insert(row, Basis::State, target, &content);
            }
        }
        Ok(())
    }
    /// Give `row` its text code, from its own statements. A subject already placed by its state is
    /// taken out and placed by its text at the next settle.
    pub(super) fn set_code(&mut self, row: usize, code: Code, latest: &Features) -> Result<(), String> {
        if row >= self.kinds.len() {
            return Err("code for an untracked subject".into());
        }
        if self.places[row].is_some() {
            let content = self.content(row, latest);
            self.remove(row, &content)?;
            self.pending.push(row);
        }
        match self.coded[row] {
            Some(at) => self.codes[at] = code,
            None => {
                self.coded[row] = Some(self.codes.len());
                self.codes.push(code);
            }
        }
        Ok(())
    }
    fn remove(&mut self, row: usize, content: &Content) -> Result<(), String> {
        let place = self.places[row].take().ok_or("removing a subject not placed")?;
        let part = self.partitions[self.kinds[row]].part_mut(place.basis);
        let list = part.lists.get_mut(place.list).ok_or("a place in no list")?;
        if list.members.get(place.position) != Some(&row) {
            return Err("a place that does not hold its subject".into());
        }
        list.members.swap_remove(place.position);
        for (s, c) in list.sum.iter_mut().zip(content) {
            *s -= f64::from(*c);
        }
        if let Some(&moved) = list.members.get(place.position) {
            if let Some(p) = self.places[moved].as_mut() {
                p.position = place.position;
            }
        }
        Ok(())
    }
    fn insert(&mut self, row: usize, basis: Basis, list: usize, content: &Content) {
        let part = self.partitions[self.kinds[row]].part_mut(basis);
        let target = &mut part.lists[list];
        self.places[row] = Some(Place {
            basis,
            list,
            position: target.members.len(),
        });
        target.members.push(row);
        for (s, c) in target.sum.iter_mut().zip(content) {
            *s += f64::from(*c);
        }
    }
    /// The vector `row` is placed by under `basis`.
    fn basis_vector<'s, 'l: 's>(&'s self, row: usize, basis: Basis, latest: Latest<'l>) -> Result<&'s [f32], String> {
        match basis {
            Basis::Text => Ok(self.code(row).ok_or("placing by text a subject with no code")?),
            Basis::State => Ok(latest(row)),
        }
    }
    /// Place every row first tracked or newly coded since the last settle: by its text code where it
    /// has one, else by its latest features. A partition is rebuilt instead once as many subjects
    /// have arrived in it since its last build as that build placed.
    pub(super) fn settle(&mut self, latest: Latest) -> Result<(), String> {
        let mut arriving: BTreeMap<(usize, Basis), Vec<usize>> = BTreeMap::new();
        for row in std::mem::take(&mut self.pending) {
            if self.places[row].is_some() {
                continue;
            }
            let basis = match self.coded[row] {
                Some(_) => Basis::Text,
                None => Basis::State,
            };
            arriving.entry((self.kinds[row], basis)).or_default().push(row);
        }
        for ((kind, basis), rows) in arriving {
            let part = self.partitions[kind].part(basis);
            if part.arrived + rows.len() >= part.built {
                self.rebuild(kind, basis, rows, latest)?;
                continue;
            }
            for row in rows {
                let list = nearest(
                    self.basis_vector(row, basis, latest)?,
                    &self.partitions[kind].part(basis).centroids,
                    width(basis),
                )
                .ok_or("placing into an unbuilt partition")?;
                let content = self.content(row, latest(row));
                self.insert(row, basis, list, &content);
                self.partitions[kind].part_mut(basis).arrived += 1;
            }
        }
        Ok(())
    }
    /// Rebuild one partition over its members and `arriving`: about √n centroids, started from
    /// members evenly spaced in first-tracked order, refined by Lloyd iterations; every member is
    /// then in the list of its nearest centroid.
    fn rebuild(&mut self, kind: usize, basis: Basis, arriving: Vec<usize>, latest: Latest) -> Result<(), String> {
        let started = std::time::Instant::now();
        let old = std::mem::take(self.partitions[kind].part_mut(basis));
        let mut rows: Vec<usize> = old
            .lists
            .iter()
            .flat_map(|l| l.members.iter().copied())
            .chain(arriving)
            .collect();
        rows.sort_unstable();
        let w = width(basis);
        let count = rows.len().isqrt().max(1);
        let (centroids, assigned) = {
            let vectors = rows
                .iter()
                .map(|r| self.basis_vector(*r, basis, latest))
                .collect::<Result<Vec<_>, _>>()?;
            let mut centroids: Vec<f32> = (0..count)
                .flat_map(|i| vectors[i * rows.len() / count].iter().copied())
                .collect();
            let mut assigned = assign(&vectors, &centroids, w)?;
            for _ in 0..ITERATIONS {
                let mut sums = vec![0f64; count * w];
                let mut sizes = vec![0usize; count];
                for (v, &list) in vectors.iter().zip(&assigned) {
                    sizes[list] += 1;
                    for (s, x) in sums[list * w..(list + 1) * w].iter_mut().zip(v.iter()) {
                        *s += f64::from(*x);
                    }
                }
                for ((centroid, sum), size) in centroids.chunks_exact_mut(w).zip(sums.chunks_exact(w)).zip(&sizes) {
                    if *size == 0 {
                        continue;
                    }
                    let n = f64::from(float_of_usize(*size));
                    for (c, s) in centroid.iter_mut().zip(sum) {
                        *c = (s / n).elem::<f32>();
                    }
                }
                assigned = assign(&vectors, &centroids, w)?;
            }
            (centroids, assigned)
        };
        let part = self.partitions[kind].part_mut(basis);
        part.centroids = centroids;
        part.lists = (0..count)
            .map(|_| List {
                members: Vec::new(),
                sum: vec![0.; CONTENT],
            })
            .collect();
        part.built = rows.len();
        part.arrived = 0;
        let members = rows.len();
        for (row, list) in rows.into_iter().zip(assigned) {
            let content = self.content(row, latest(row));
            self.insert(row, basis, list, &content);
        }
        let ns = started.elapsed().as_nanos();
        let census = &mut self.census;
        census.builds += 1;
        census.built += u64::try_from(members).map_err(|_| "build size")?;
        census.build_ns += ns;
        census.slowest_build_ns = census.slowest_build_ns.max(ns);
        census.largest_build = census.largest_build.max(members);
        Ok(())
    }
    /// The census as it stands, with each partition's subjects and lists as they are now.
    pub(super) fn census(&self) -> RecallCensus {
        let mut census = self.census.clone();
        let count = |basis: Basis| -> (Vec<usize>, Vec<usize>) {
            self.partitions
                .iter()
                .map(|k| {
                    let part = k.part(basis);
                    (part.lists.iter().map(|l| l.members.len()).sum::<usize>(), part.lists.len())
                })
                .unzip()
        };
        (census.placed_by_text, census.text_lists) = count(Basis::Text);
        (census.placed_by_state, census.state_lists) = count(Basis::State);
        census
    }
    /// The subjects whose keys score highest against the query of a row with features `latest` and
    /// the asking listing's code `own`, best first, at most `neighbors`, none of `exclude`. Equal
    /// scores go to the subject tracked first. Only placed subjects are recalled: settle first.
    /// With `audit`, every placed subject is also ranked exhaustively and the census counts how many
    /// of the exhaustive ranking's subjects recall returned.
    pub(super) fn recall(
        &mut self,
        latest: &Features,
        own: Option<&Code>,
        exclude: &[usize],
        latest_of: Latest,
        audit: bool,
    ) -> Result<Vec<usize>, String> {
        let started = std::time::Instant::now();
        let Some(recall) = &self.recall else {
            return Ok(Vec::new());
        };
        if recall.neighbors == 0 {
            return Ok(Vec::new());
        }
        let pulled = recall.pull(&recall.query_of(latest, own));
        // Stage one: every list by its members' mean score under this query.
        let mut lists: Vec<(Score, usize, Basis, usize)> = Vec::new();
        for (kind, partitions) in self.partitions.iter().enumerate() {
            for basis in [Basis::Text, Basis::State] {
                for (i, list) in partitions.part(basis).lists.iter().enumerate() {
                    if list.members.is_empty() {
                        continue;
                    }
                    let total: f64 = pulled.weights[kind]
                        .iter()
                        .zip(&list.sum)
                        .map(|(w, s)| f64::from(*w) * s)
                        .sum();
                    let mean = total.elem::<f32>() / float_of_usize(list.members.len());
                    lists.push((Score(mean + pulled.offsets[kind]), kind, basis, i));
                }
            }
        }
        lists.sort_by(|a, b| b.0.cmp(&a.0).then((a.1, a.2, a.3).cmp(&(b.1, b.2, b.3))));
        // Stage two: each member of the best lists by its own score.
        let probed = lists
            .iter()
            .take(recall.probes)
            .map(|&(_, kind, basis, i)| (kind, basis, i));
        let (recalled, scored) = self.best(&pulled, probed, exclude, latest_of, recall.neighbors);
        let census = &mut self.census;
        census.recalls += 1;
        census.scored += scored;
        census.most_scored = census.most_scored.max(scored);
        census.recall_ns += started.elapsed().as_nanos();
        if audit {
            let every = self.partitions.iter().enumerate().flat_map(|(kind, k)| {
                [Basis::Text, Basis::State]
                    .into_iter()
                    .flat_map(move |basis| (0..k.part(basis).lists.len()).map(move |i| (kind, basis, i)))
            });
            let neighbors = match &self.recall {
                Some(recall) => recall.neighbors,
                None => return Err("recall maps went away".into()),
            };
            let (exhaustive, _) = self.best(&pulled, every, exclude, latest_of, neighbors);
            let census = &mut self.census;
            census.audits += 1;
            census.audited += u64::try_from(exhaustive.len()).map_err(|_| "audit size")?;
            census.found += u64::try_from(exhaustive.iter().filter(|r| recalled.contains(r)).count())
                .map_err(|_| "audit size")?;
        }
        Ok(recalled)
    }
    /// The best `neighbors` members of `lists` by their own scores under `pulled`, best first, ties
    /// to the subject tracked first, none of `exclude`; and how many subjects were scored.
    fn best(
        &self,
        pulled: &Pulled,
        lists: impl Iterator<Item = (usize, Basis, usize)>,
        exclude: &[usize],
        latest_of: Latest,
        neighbors: usize,
    ) -> (Vec<usize>, u64) {
        let mut best: BinaryHeap<Reverse<(Score, Reverse<usize>)>> = BinaryHeap::new();
        let mut scored = 0;
        for (kind, basis, i) in lists {
            let weights = &pulled.weights[kind];
            let (state, text) = weights.split_at(F);
            for &row in &self.partitions[kind].part(basis).lists[i].members {
                if exclude.contains(&row) {
                    continue;
                }
                scored += 1;
                let mut score = dot(state, latest_of(row)) + pulled.offsets[kind];
                if let Some(code) = self.code(row) {
                    score += dot(text, code);
                }
                let entry = Reverse((Score(score), Reverse(row)));
                if best.len() < neighbors {
                    best.push(entry);
                } else if best.peek().is_some_and(|worst| entry < *worst) {
                    best.pop();
                    best.push(entry);
                }
            }
        }
        let mut ranked: Vec<(Score, Reverse<usize>)> = best.into_iter().map(|Reverse(e)| e).collect();
        ranked.sort_by(|a, b| b.cmp(a));
        (ranked.into_iter().map(|(_, Reverse(row))| row).collect(), scored)
    }
}

/// Each vector's nearest centroid, computed on every available core; each answer depends only on
/// its own vector, so the result is the same on any number of cores.
fn assign(vectors: &[&[f32]], centroids: &[f32], width: usize) -> Result<Vec<usize>, String> {
    let mut out: Vec<Option<usize>> = vec![None; vectors.len()];
    let cores = match std::thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 1,
    };
    let chunk = vectors.len().div_ceil(cores).max(1);
    std::thread::scope(|scope| {
        for (vs, os) in vectors.chunks(chunk).zip(out.chunks_mut(chunk)) {
            scope.spawn(move || {
                for (v, o) in vs.iter().zip(os) {
                    *o = nearest(v, centroids, width);
                }
            });
        }
    });
    out.into_iter()
        .collect::<Option<Vec<usize>>>()
        .ok_or_else(|| "assigning to no centroids".to_owned())
}

/// The list whose centroid is nearest `v` in squared distance, ties to the first; none when there
/// are no centroids.
fn nearest(v: &[f32], centroids: &[f32], width: usize) -> Option<usize> {
    let mut best: Option<(f32, usize)> = None;
    for (i, c) in centroids.chunks_exact(width).enumerate() {
        let d = distance(v, c);
        if best.is_none_or(|(b, _)| d < b) {
            best = Some((d, i));
        }
    }
    best.map(|(_, i)| i)
}

// classified(measured_machine): f32 lanes of one 256-bit vector register, the width each sum accumulates in
const LANES: usize = 8;
/// a · b, accumulated in `LANES` independent sums, so the loop vectorizes and the result is the same
/// on every machine.
fn dot(a: &[f32], b: &[f32]) -> f32 {
    let (a_lanes, a_rest) = a.as_chunks::<LANES>();
    let (b_lanes, b_rest) = b.as_chunks::<LANES>();
    let mut acc = [0f32; LANES];
    for (x, y) in a_lanes.iter().zip(b_lanes) {
        for ((s, x), y) in acc.iter_mut().zip(x).zip(y) {
            *s += x * y;
        }
    }
    let mut sum: f32 = acc.iter().sum();
    for (x, y) in a_rest.iter().zip(b_rest) {
        sum += x * y;
    }
    sum
}
/// The squared distance between a and b, accumulated as `dot` is.
fn distance(a: &[f32], b: &[f32]) -> f32 {
    let (a_lanes, a_rest) = a.as_chunks::<LANES>();
    let (b_lanes, b_rest) = b.as_chunks::<LANES>();
    let mut acc = [0f32; LANES];
    for (x, y) in a_lanes.iter().zip(b_lanes) {
        for ((s, x), y) in acc.iter_mut().zip(x).zip(y) {
            *s += (x - y) * (x - y);
        }
    }
    let mut sum: f32 = acc.iter().sum();
    for (x, y) in a_rest.iter().zip(b_rest) {
        sum += (x - y) * (x - y);
    }
    sum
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

    /// Deterministic test values in {-1, 0, 1} from a fixed integer sequence, so every product and
    /// sum below is an integer that f32 holds exactly, and every comparison is by equality (ties
    /// included, which both rankings break by row).
    struct Values(u64);
    impl Values {
        fn next(&mut self) -> f32 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            match self.0 >> 62 {
                0 => -1.,
                3 => 1.,
                _ => 0.,
            }
        }
        fn features(&mut self) -> Features {
            std::array::from_fn(|_| self.next())
        }
        fn code(&mut self) -> Code {
            std::array::from_fn(|_| self.next())
        }
        fn weights(&mut self, input: usize, dims: usize, bias: bool) -> Weights {
            let w = (0..input * dims).map(|_| self.next()).collect();
            let b = bias.then(|| (0..dims).map(|_| self.next()).collect());
            (w, b)
        }
        fn recall(&mut self, neighbors: usize, probes: usize, dims: usize) -> Recall {
            Recall::new(
                neighbors,
                probes,
                dims,
                (0..SUBJECT_KINDS).map(|_| self.weights(F, dims, true)).collect(),
                (0..SUBJECT_KINDS).map(|_| self.weights(CODE, dims, false)).collect(),
                self.weights(F, dims, true),
                self.weights(CODE, dims, false),
            )
            .expect("shapes")
        }
    }

    /// The score the network computes: the query times the key, each by its forward map.
    fn forward_score(recall: &Recall, latest: &Features, own: Option<&Code>, kind: usize, x: &Features, code: Option<&Code>) -> f32 {
        let q = recall.query_of(latest, own);
        let mut key = vec![0.; recall.dims];
        recall.keys[kind].apply(x, &mut key);
        if let Some(code) = code {
            let mut text = vec![0.; recall.dims];
            recall.text_keys[kind].apply(code, &mut text);
            for (k, t) in key.iter_mut().zip(&text) {
                *k += t;
            }
        }
        q.iter().zip(&key).map(|(a, b)| a * b).sum()
    }

    /// A population of subjects of every kind, some coded, kept as the history would keep them.
    struct Population {
        memory: Memory,
        latest: Vec<Features>,
    }
    impl Population {
        fn new(recall: Recall, values: &mut Values, subjects: usize) -> Self {
            let mut memory = Memory::default();
            memory.set_maps(recall);
            let mut latest = Vec::new();
            for row in 0..subjects {
                let kind = row % SUBJECT_KINDS;
                memory.track(row, kind).expect("track");
                let x = values.features();
                if kind % 2 == 0 {
                    memory.set_code(row, values.code(), &x).expect("code");
                }
                latest.push(x);
            }
            let mut population = Self { memory, latest };
            population.settle();
            population
        }
        fn settle(&mut self) {
            let latest = &self.latest;
            self.memory.settle(&|r| &latest[r]).expect("settle");
        }
        fn recall(&mut self, row: &Features, own: Option<&Code>, exclude: &[usize]) -> Vec<usize> {
            let latest = &self.latest;
            self.memory
                .recall(row, own, exclude, &|r| &latest[r], true)
                .expect("recall")
        }
        /// Every subject ranked by the network's own score, best first, ties to the first tracked.
        fn exhaustive(&self, row: &Features, own: Option<&Code>, exclude: &[usize]) -> Vec<usize> {
            let recall = self.memory.recall.as_ref().expect("maps");
            let mut all: Vec<(Score, Reverse<usize>)> = (0..self.latest.len())
                .filter(|r| !exclude.contains(r))
                .map(|r| {
                    let score = forward_score(recall, row, own, self.memory.kinds[r], &self.latest[r], self.memory.code(r));
                    (Score(score), Reverse(r))
                })
                .collect();
            all.sort_by(|a, b| b.cmp(a));
            all.into_iter().take(recall.neighbors).map(|(_, Reverse(r))| r).collect()
        }
        fn lists(&self) -> usize {
            self.memory
                .partitions
                .iter()
                .map(|k| k.text.lists.len() + k.state.lists.len())
                .sum()
        }
        /// Every list's sum equals the sum of its members' content as they stand.
        fn sums_hold(&self) -> bool {
            self.memory.partitions.iter().all(|k| {
                [&k.text, &k.state].iter().all(|p| {
                    p.lists.iter().all(|l| {
                        let mut sum = vec![0f64; CONTENT];
                        for &r in &l.members {
                            for (s, c) in sum.iter_mut().zip(self.memory.content(r, &self.latest[r])) {
                                *s += f64::from(c);
                            }
                        }
                        sum == l.sum
                    })
                })
            })
        }
    }

    /// With every list probed, recall is the exhaustive ranking by the network's own score: the
    /// pullback of the query onto content is the query times the key.
    #[test]
    fn recall_with_every_list_probed_is_the_exhaustive_ranking() {
        let mut values = Values(7);
        let recall = values.recall(9, usize::MAX, 4);
        let mut population = Population::new(recall, &mut values, 300);
        for _ in 0..20 {
            let row = values.features();
            let own = values.code();
            let exclude = [3, 17];
            assert_eq!(
                population.recall(&row, Some(&own), &exclude),
                population.exhaustive(&row, Some(&own), &exclude)
            );
            assert_eq!(population.recall(&row, None, &[]), population.exhaustive(&row, None, &[]));
        }
        // The census agrees: every audited subject found, every subject placed and scored.
        let census = population.memory.census();
        assert_eq!((census.audits, census.recalls), (40, 40));
        assert_eq!(census.found, census.audited);
        assert_eq!(census.audited, 40 * 9);
        let placed: usize = census.placed_by_text.iter().chain(&census.placed_by_state).sum();
        assert_eq!(placed, 300);
        assert_eq!(census.most_scored, 300);
    }

    /// New maps rekey nothing: every subject stays where it was placed, and recall under the new
    /// maps is the exhaustive ranking under them.
    #[test]
    fn new_maps_move_no_subject() {
        let mut values = Values(11);
        let recall = values.recall(7, usize::MAX, 3);
        let mut population = Population::new(recall, &mut values, 200);
        let before: Vec<Vec<usize>> = population
            .memory
            .partitions
            .iter()
            .flat_map(|k| [&k.text, &k.state])
            .flat_map(|p| p.lists.iter().map(|l| l.members.clone()))
            .collect();
        population.memory.set_maps(values.recall(7, usize::MAX, 3));
        let after: Vec<Vec<usize>> = population
            .memory
            .partitions
            .iter()
            .flat_map(|k| [&k.text, &k.state])
            .flat_map(|p| p.lists.iter().map(|l| l.members.clone()))
            .collect();
        assert_eq!(before, after);
        let row = values.features();
        let own = values.code();
        assert_eq!(
            population.recall(&row, Some(&own), &[]),
            population.exhaustive(&row, Some(&own), &[])
        );
    }

    /// Moves keep every list's sum exact, a subject placed by its state follows its state to the
    /// nearest list, and a coded subject stays in its text list.
    #[test]
    fn lists_follow_their_members() {
        let mut values = Values(13);
        let recall = values.recall(5, usize::MAX, 2);
        let mut population = Population::new(recall, &mut values, 400);
        assert!(population.sums_hold());
        for step in 0..2000 {
            let row = step * 7 % 400;
            let new = values.features();
            let old = population.latest[row];
            population.memory.moved(row, &old, &new).expect("move");
            population.latest[row] = new;
            let place = population.memory.places[row].expect("placed");
            let kind = population.memory.kinds[row];
            match place.basis {
                Basis::State => {
                    let centroids = &population.memory.partitions[kind].state.centroids;
                    assert_eq!(Some(place.list), nearest(&new, centroids, F));
                }
                Basis::Text => assert!(population.memory.code(row).is_some()),
            }
        }
        assert!(population.sums_hold());
        let row = values.features();
        assert_eq!(population.recall(&row, None, &[]), population.exhaustive(&row, None, &[]));
    }

    /// A partition is rebuilt once as many subjects have arrived in it since its last build as that
    /// build placed; arrivals in between go to their nearest list.
    #[test]
    fn a_partition_rebuilds_once_its_subjects_double() {
        let mut values = Values(17);
        let mut memory = Memory::default();
        memory.set_maps(values.recall(3, 2, 2));
        let mut latest: Vec<Features> = Vec::new();
        let mut builds = Vec::new();
        for row in 0..256 {
            memory.track(row, 3).expect("track");
            latest.push(values.features());
            let held = &latest;
            memory.settle(&|r| &held[r]).expect("settle");
            let part = &memory.partitions[3].state;
            if part.arrived == 0 {
                builds.push(part.built);
            }
            assert_eq!(part.lists.len(), part.built.isqrt().max(1));
        }
        assert_eq!(builds, vec![1, 2, 4, 8, 16, 32, 64, 128, 256]);
    }

    /// Text tells apart two subjects in the same state, and the asking listing's own code decides
    /// which it recalls; a subject coded after it was placed by its state moves to the text lists.
    #[test]
    fn text_separates_subjects_with_the_same_state() {
        let mut values = Values(19);
        let mut recall = values.recall(1, usize::MAX, 1);
        for map in &mut recall.keys {
            map.weight.fill(0.);
            map.bias = None;
        }
        for map in &mut recall.text_keys {
            map.weight.fill(0.);
            map.weight[0] = 1.;
        }
        recall.query.weight.fill(0.);
        recall.query.bias = None;
        recall.text_query.weight.fill(0.);
        recall.text_query.weight[0] = 1.;
        let mut memory = Memory::default();
        memory.set_maps(recall);
        let same = values.features();
        let latest = vec![same; 2];
        let held = &latest;
        for row in 0..2 {
            memory.track(row, 0).expect("track");
        }
        memory.settle(&|r| &held[r]).expect("settle");
        let mut bitcoin = [0.; CODE];
        bitcoin[0] = 1.;
        let mut rain = [0.; CODE];
        rain[0] = -1.;
        memory.set_code(0, bitcoin, &same).expect("code");
        memory.set_code(1, rain, &same).expect("code");
        memory.settle(&|r| &held[r]).expect("settle");
        assert!((0..2).all(|r| memory.places[r].is_some_and(|p| p.basis == Basis::Text)));
        let mut recall = |own: &Code| memory.recall(&same, Some(own), &[], &|r| &held[r], false).expect("recall");
        assert_eq!(recall(&bitcoin), vec![0]);
        assert_eq!(recall(&rain), vec![1]);
    }

    /// With one list probed, recall reads only that list: the best list's best member, and nothing
    /// from the others, even a member that would score higher alone.
    #[test]
    fn one_probe_reads_one_list() {
        let mut values = Values(23);
        let recall = values.recall(1_000, 1, 4);
        let mut population = Population::new(recall, &mut values, 900);
        assert!(population.lists() > 1);
        let row = values.features();
        let recalled = population.recall(&row, None, &[]);
        let lists: Vec<(usize, Basis, usize)> = recalled
            .iter()
            .map(|&r| {
                let p = population.memory.places[r].expect("placed");
                (population.memory.kinds[r], p.basis, p.list)
            })
            .collect();
        assert!(lists.windows(2).all(|w| w[0] == w[1]), "one list read");
        let (kind, basis, list) = lists[0];
        let members = population.memory.partitions[kind].part(basis).lists[list].members.len();
        assert_eq!(recalled.len(), members);
        // It scored that list alone; the exhaustive ranking holds subjects of other lists too.
        let census = population.memory.census();
        assert_eq!(census.scored, u64::try_from(members).expect("count"));
        assert!(census.found < census.audited);
    }
}
