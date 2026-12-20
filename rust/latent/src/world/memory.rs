//! The memory an observation's neighbours are recalled from (`NEIGHBORHOOD.md`, Pillar 2):
//! every subject the history tracks, one row each, in the order subjects were first tracked.
//!
//! A subject's recall key is a learned linear map of its **content** — its orthogonal physical
//! state `Physical` (`P = 71`) and, where the tape states text about it, its whitened text code
//! (`CODE = 64`):
//!   `key = A_kind * physical + T_kind * code + b_kind`.
//! The score `q . key` of a row's query `q` is linear in content, so it equals
//! `w_kind . content + beta_kind` with `w_kind = [A_kind^T q; T_kind^T q]` pulled back once per
//! row. Optimizer steps replace the maps with zero rekeying cost.
//!
//! Subjects are partitioned by `(kind, ended)` strata — separating live `Agreement`, live
//! `Reported`, live `Source`, and settled/ended `Agreement` exemplars — so hundreds of thousands
//! of settled or parlay contracts can never crowd out live price-discovery feeds (`Reported`,
//! live `Agreement`, `Source`). Each stratum's IVF lists track exact content sums for Stage-1
//! ranking, followed by exact Stage-2 rescoring with per-stratum reserved quotas plus global
//! top-scoring overflow.

use super::physical::{Physical, P};
use crate::number::float_of_usize;
use crate::subject::SUBJECT_KINDS;
use burn::tensor::ElementConversion;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

// classified(measured_machine): width of the whitened text code each tracked subject keeps
/// Width of a subject's text code: its statements pooled by global attention, whitened and
/// projected by orthonormal-initialized `text_code`.
pub(super) const CODE: usize = 64;
pub(super) type Code = [f32; CODE];
/// What a subject's key is a map of: its physical state, then its text code (zero where none).
const CONTENT: usize = P + CODE;
type Content = [f32; CONTENT];

// classified(measured_machine): 2 lifecycle states (live, ended) per subject kind
/// Number of `(kind, ended)` lifecycle strata (`live` and `ended` per subject kind).
const STRATA: usize = SUBJECT_KINDS * 2;

#[inline]
const fn stratum_of(kind: usize, ended: bool) -> usize {
    kind * 2 + if ended { 1 } else { 0 }
}

#[inline]
const fn kind_of_stratum(stratum: usize) -> usize {
    stratum / 2
}

/// Live `Agreement` stratum index (`kind = 0, ended = false`).
const STRATUM_LIVE_AGREEMENT: usize = stratum_of(0, false);
// classified(wire_fact): Subject::Source::kind() == 2
/// Live `Source` stratum index (`kind = 2, ended = false`).
const STRATUM_LIVE_SOURCE: usize = stratum_of(2, false);
// classified(wire_fact): Subject::Reported::kind() == 3
/// Live `Reported` stratum index (`kind = 3, ended = false`).
const STRATUM_LIVE_REPORTED: usize = stratum_of(3, false);

// classified(measured_machine): reserved recall denominator (1/4 of neighbors) guaranteeing live Reported & live Agreement slots
const LIVE_PRIMARY_QUOTA_DIV: usize = 4;
// classified(measured_machine): reserved recall denominator (1/8 of neighbors) guaranteeing live Source slots
const LIVE_SOURCE_QUOTA_DIV: usize = 8;

/// Reserved minimum neighbor quota for `stratum` given total `neighbors` budget.
/// Returns `0` for non-reserved strata (including ended/settled strata, which still compete freely
/// for all remaining global slots).
fn reserved_quota(stratum: usize, neighbors: usize) -> usize {
    if neighbors < LIVE_PRIMARY_QUOTA_DIV {
        return 0;
    }
    match stratum {
        STRATUM_LIVE_REPORTED | STRATUM_LIVE_AGREEMENT => (neighbors / LIVE_PRIMARY_QUOTA_DIV).max(1),
        STRATUM_LIVE_SOURCE => (neighbors / LIVE_SOURCE_QUOTA_DIV).max(1),
        _ => 0,
    }
}

/// The learned recall maps, copied from the network: per subject kind a physical-state key map and
/// a fused text key map (`P_0 + Delta_W_{k,j}`), plus the row's physical-state and fused text query
/// maps (`P_0 + Delta_W_q`).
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
    fn new(
        input: usize,
        dims: usize,
        weight: Vec<f32>,
        bias: Option<Vec<f32>>,
    ) -> Result<Self, String> {
        if weight.len() != input * dims || bias.as_ref().is_some_and(|b| b.len() != dims) {
            return Err("recall map of the wrong shape".into());
        }
        Ok(Self {
            input,
            weight,
            bias,
        })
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
    /// `out` = W^T q, so that out . x = q . (W x) for every x; returns q . b, the offset's part.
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
/// `weights[k] . content + offsets[k]`, which is the query times its key.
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
        if dims == 0
            || probes == 0
            || keys.len() != SUBJECT_KINDS
            || text_keys.len() != SUBJECT_KINDS
        {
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
            keys: maps(P, keys)?,
            text_keys: maps(CODE, text_keys)?,
            query: Map::new(P, dims, query.0, query.1)?,
            text_query: Map::new(CODE, dims, text_query.0, text_query.1)?,
        })
    }
    /// The query of a row with physical state `latest` and the asking listing's code `own`.
    fn query_of(&self, latest: &Physical, own: Option<&Code>) -> Vec<f32> {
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
            let (state, text) = w.split_at_mut(P);
            *offset = key.pullback(q, state) + text_key.pullback(q, text);
        }
        Pulled { weights, offsets }
    }
}

/// What places a subject among its stratum's lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Basis {
    /// Its text code, fixed once computed.
    Text,
    /// Its latest physical state, for a subject the tape states no text about; it moves as it does.
    State,
}

/// Where a placed subject is: its stratum, partition basis, list, and position in that list.
#[derive(Clone, Copy)]
struct Place {
    stratum: usize,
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

/// One stratum's subjects of one basis, in lists around centroids of that basis.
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
struct Stratum {
    text: Partition,
    state: Partition,
}
impl Stratum {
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
        Basis::State => P,
    }
}

/// A row's latest physical state, read where the history keeps it.
pub(super) type Latest<'a> = &'a (dyn Fn(usize) -> &'a Physical + Sync);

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
    /// Whether each tracked subject has reached an ended/settled/closed lifecycle state.
    ended: Vec<bool>,
    /// Whether each row slot has been evicted from hot memory and is awaiting reuse.
    retired: Vec<bool>,
    /// Per row, where its text code is in `codes`.
    coded: Vec<Option<usize>>,
    codes: Vec<Code>,
    /// Freed indices inside `codes` ready for reuse when evicted rows are recycled.
    free_codes: Vec<usize>,
    places: Vec<Option<Place>>,
    /// Per row, whether a `Basis::State` subject's physical vector moved since the last `settle`
    /// or `recall` and still needs nearest-centroid reassignment (amortizing `O(centroids * P)`
    /// across bursts of high-rate book/RFQ events without changing any `recall` output).
    state_dirty: Vec<bool>,
    dirty_state_rows: Vec<usize>,
    partitions: Vec<Stratum>,
    /// Rows first tracked, newly coded, or transitioning lifecycle stratum since the last settle.
    pending: Vec<usize>,
    census: RecallCensus,
}

impl Default for Memory {
    fn default() -> Self {
        Self {
            recall: None,
            kinds: Vec::new(),
            ended: Vec::new(),
            retired: Vec::new(),
            coded: Vec::new(),
            codes: Vec::new(),
            free_codes: Vec::new(),
            places: Vec::new(),
            state_dirty: Vec::new(),
            dirty_state_rows: Vec::new(),
            partitions: (0..STRATA).map(|_| Stratum::default()).collect(),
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
    /// Take `row`, a subject first tracked (or recycled from an evicted slot), of `kind`;
    /// it starts live and is placed at settle.
    pub(super) fn track(&mut self, row: usize, kind: usize) -> Result<(), String> {
        if kind >= SUBJECT_KINDS {
            return Err("memory rows out of step with the history".into());
        }
        if row == self.kinds.len() {
            self.kinds.push(kind);
            self.ended.push(false);
            self.retired.push(false);
            self.coded.push(None);
            self.places.push(None);
            self.state_dirty.push(false);
            self.pending.push(row);
            return Ok(());
        }
        if row < self.kinds.len() && self.retired[row] {
            self.kinds[row] = kind;
            self.ended[row] = false;
            self.retired[row] = false;
            self.coded[row] = None;
            self.places[row] = None;
            self.state_dirty[row] = false;
            self.pending.push(row);
            return Ok(());
        }
        Err("memory rows out of step with the history".into())
    }
    /// Evict `row` from all recall partitions and reclaim its text-code slot for future reuse.
    pub(super) fn forget(&mut self, row: usize, latest: &Physical) -> Result<(), String> {
        if row >= self.kinds.len() {
            return Err("evicting an untracked subject".into());
        }
        if self.retired[row] {
            return Ok(());
        }
        if self.places[row].is_some() {
            let content = self.content(row, latest);
            self.remove(row, &content)?;
        }
        if let Some(code_idx) = self.coded[row].take() {
            self.free_codes.push(code_idx);
        }
        self.state_dirty[row] = false;
        self.retired[row] = true;
        Ok(())
    }
    pub(super) fn code(&self, row: usize) -> Option<&Code> {
        self.coded
            .get(row)
            .copied()
            .flatten()
            .and_then(|at| self.codes.get(at))
    }
    fn stratum(&self, row: usize) -> usize {
        stratum_of(self.kinds[row], self.ended[row])
    }
    fn content(&self, row: usize, latest: &Physical) -> Content {
        let mut content = [0.; CONTENT];
        let (state, text) = content.split_at_mut(P);
        state.copy_from_slice(latest);
        if let Some(code) = self.code(row) {
            text.copy_from_slice(code);
        }
        content
    }
    /// Move `row` between live and ended/settled lifecycle strata when its world status changes.
    pub(super) fn set_ended(
        &mut self,
        row: usize,
        ended: bool,
        latest: &Physical,
    ) -> Result<(), String> {
        if row >= self.ended.len() {
            return Err("lifecycle update for an untracked subject".into());
        }
        if self.ended[row] == ended {
            return Ok(());
        }
        if self.places[row].is_some() {
            let content = self.content(row, latest);
            self.remove(row, &content)?;
            self.pending.push(row);
        }
        self.ended[row] = ended;
        Ok(())
    }
    /// `row`'s latest physical state moved from `old` to `new`. Its list's sum follows
    /// immediately; any `Basis::State` centroid reassignment is deferred and deduplicated until
    /// `settle` or `recall` so high-rate ticks never scan hundreds of centroids per event.
    pub(super) fn moved(
        &mut self,
        row: usize,
        old: &Physical,
        new: &Physical,
    ) -> Result<(), String> {
        let Some(place) = self.places.get(row).copied().flatten() else {
            return Ok(());
        };
        let stratum = place.stratum;
        let part = self.partitions[stratum].part_mut(place.basis);
        let list = part.lists.get_mut(place.list).ok_or("a place in no list")?;
        let mut changed = false;
        for ((s, n), o) in list.sum.iter_mut().zip(new).zip(old) {
            if *n != *o {
                *s += f64::from(*n) - f64::from(*o);
                changed = true;
            }
        }
        if changed && place.basis == Basis::State && !self.state_dirty[row] {
            self.state_dirty[row] = true;
            self.dirty_state_rows.push(row);
        }
        Ok(())
    }

    fn flush_dirty_state(&mut self, latest: Latest) -> Result<(), String> {
        if self.dirty_state_rows.is_empty() {
            return Ok(());
        }
        for row in std::mem::take(&mut self.dirty_state_rows) {
            if !self.state_dirty[row] || self.retired[row] {
                continue;
            }
            self.state_dirty[row] = false;
            let Some(place) = self.places.get(row).copied().flatten() else {
                continue;
            };
            if place.basis != Basis::State {
                continue;
            }
            let new = latest(row);
            let target = nearest(
                new,
                &self.partitions[place.stratum].part(Basis::State).centroids,
                P,
            )
            .ok_or("a placed subject in an unbuilt partition")?;
            if target != place.list {
                let content = self.content(row, new);
                self.remove(row, &content)?;
                self.insert(row, place.stratum, Basis::State, target, &content);
            }
        }
        Ok(())
    }
    /// Give `row` its text code, from its own statements. A subject already placed by its state is
    /// taken out and placed by its text at the next settle.
    pub(super) fn set_code(
        &mut self,
        row: usize,
        code: Code,
        latest: &Physical,
    ) -> Result<(), String> {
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
                let at = match self.free_codes.pop() {
                    Some(slot) => {
                        self.codes[slot] = code;
                        slot
                    }
                    None => {
                        let slot = self.codes.len();
                        self.codes.push(code);
                        slot
                    }
                };
                self.coded[row] = Some(at);
            }
        }
        Ok(())
    }
    fn remove(&mut self, row: usize, content: &Content) -> Result<(), String> {
        let place = self.places[row]
            .take()
            .ok_or("removing a subject not placed")?;
        let part = self.partitions[place.stratum].part_mut(place.basis);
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
    fn insert(&mut self, row: usize, stratum: usize, basis: Basis, list: usize, content: &Content) {
        let part = self.partitions[stratum].part_mut(basis);
        let target = &mut part.lists[list];
        self.places[row] = Some(Place {
            stratum,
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
    fn basis_vector<'s, 'l: 's>(
        &'s self,
        row: usize,
        basis: Basis,
        latest: Latest<'l>,
    ) -> Result<&'s [f32], String> {
        match basis {
            Basis::Text => Ok(self
                .code(row)
                .ok_or("placing by text a subject with no code")?),
            Basis::State => Ok(latest(row)),
        }
    }
    /// Place every row first tracked, newly coded, or moved across lifecycle strata since the last
    /// settle: by its text code where it has one, else by its latest physical state.
    pub(super) fn settle(&mut self, latest: Latest) -> Result<(), String> {
        self.flush_dirty_state(latest)?;
        let mut arriving: BTreeMap<(usize, Basis), Vec<usize>> = BTreeMap::new();
        for row in std::mem::take(&mut self.pending) {
            if self.retired[row] || self.places[row].is_some() {
                continue;
            }
            let basis = match self.coded[row] {
                Some(_) => Basis::Text,
                None => Basis::State,
            };
            arriving
                .entry((self.stratum(row), basis))
                .or_default()
                .push(row);
        }
        for ((stratum, basis), mut rows) in arriving {
            rows.sort_unstable();
            rows.dedup();
            let part = self.partitions[stratum].part(basis);
            if part.arrived + rows.len() >= part.built {
                self.rebuild(stratum, basis, rows, latest)?;
                continue;
            }
            for row in rows {
                if self.places[row].is_some() {
                    continue;
                }
                let list = nearest(
                    self.basis_vector(row, basis, latest)?,
                    &self.partitions[stratum].part(basis).centroids,
                    width(basis),
                )
                .ok_or("placing into an unbuilt partition")?;
                let content = self.content(row, latest(row));
                self.insert(row, stratum, basis, list, &content);
                self.partitions[stratum].part_mut(basis).arrived += 1;
            }
        }
        Ok(())
    }
    /// Rebuild one stratum's partition over its members and `arriving`.
    fn rebuild(
        &mut self,
        stratum: usize,
        basis: Basis,
        arriving: Vec<usize>,
        latest: Latest,
    ) -> Result<(), String> {
        let started = std::time::Instant::now();
        let old = std::mem::take(self.partitions[stratum].part_mut(basis));
        let mut rows: Vec<usize> = old
            .lists
            .iter()
            .flat_map(|l| l.members.iter().copied())
            .chain(arriving)
            .collect();
        rows.sort_unstable();
        rows.dedup();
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
                for ((centroid, sum), size) in centroids
                    .chunks_exact_mut(w)
                    .zip(sums.chunks_exact(w))
                    .zip(&sizes)
                {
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
        let part = self.partitions[stratum].part_mut(basis);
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
            self.insert(row, stratum, basis, list, &content);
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
    /// The census as it stands, aggregated by subject kind across live & ended strata.
    pub(super) fn census(&self) -> RecallCensus {
        let mut census = self.census.clone();
        let count = |basis: Basis| -> (Vec<usize>, Vec<usize>) {
            let mut placed = vec![0usize; SUBJECT_KINDS];
            let mut lists = vec![0usize; SUBJECT_KINDS];
            for (stratum, s) in self.partitions.iter().enumerate() {
                let kind = kind_of_stratum(stratum);
                let part = s.part(basis);
                placed[kind] += part.lists.iter().map(|l| l.members.len()).sum::<usize>();
                lists[kind] += part.lists.len();
            }
            (placed, lists)
        };
        (census.placed_by_text, census.text_lists) = count(Basis::Text);
        (census.placed_by_state, census.state_lists) = count(Basis::State);
        census
    }
    /// Recall up to `neighbors` subjects with per-stratum live quotas (guaranteeing live
    /// `Reported`, live `Agreement`, and live `Source` visibility even amidst 500k settled
    /// contracts), returning `(rows, max_similarity_score)`.
    pub(super) fn recall(
        &mut self,
        latest: &Physical,
        own: Option<&Code>,
        exclude: &[usize],
        latest_of: Latest,
        audit: bool,
    ) -> Result<(Vec<usize>, f32), String> {
        let started = std::time::Instant::now();
        let Some(neighbors) = self.recall.as_ref().map(|r| r.neighbors) else {
            return Ok((Vec::new(), 0.0));
        };
        if neighbors == 0 {
            return Ok((Vec::new(), 0.0));
        }
        self.flush_dirty_state(latest_of)?;
        let Some(recall) = &self.recall else {
            return Ok((Vec::new(), 0.0));
        };
        let pulled = recall.pull(&recall.query_of(latest, own));
        // Stage one: score every non-empty list by its members' mean score under this query.
        let mut lists: Vec<(Score, usize, Basis, usize)> = Vec::new();
        for (stratum, part_pair) in self.partitions.iter().enumerate() {
            let kind = kind_of_stratum(stratum);
            for basis in [Basis::Text, Basis::State] {
                for (i, list) in part_pair.part(basis).lists.iter().enumerate() {
                    if list.members.is_empty() {
                        continue;
                    }
                    let total: f64 = pulled.weights[kind]
                        .iter()
                        .zip(&list.sum)
                        .map(|(w, s)| f64::from(*w) * s)
                        .sum();
                    let mean = total.elem::<f32>() / float_of_usize(list.members.len());
                    lists.push((Score(mean + pulled.offsets[kind]), stratum, basis, i));
                }
            }
        }
        lists.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then((a.1, a.2, a.3).cmp(&(b.1, b.2, b.3)))
        });
        // Guarantee probe coverage across live reserved strata when probe budget permits so
        // settled/ended lists cannot monopolize Stage-1 probes.
        let mut probed: Vec<(usize, Basis, usize)> = Vec::new();
        if recall.probes >= lists.len() {
            probed.extend(lists.iter().map(|&(_, s, b, i)| (s, b, i)));
        } else {
            let mut chosen = vec![false; lists.len()];
            let mut used = 0usize;
            if recall.probes > 1 && recall.neighbors >= LIVE_PRIMARY_QUOTA_DIV {
                for target_stratum in [
                    STRATUM_LIVE_REPORTED,
                    STRATUM_LIVE_AGREEMENT,
                    STRATUM_LIVE_SOURCE,
                ] {
                    if used >= recall.probes {
                        break;
                    }
                    if let Some((idx, &(_, s, b, i))) = lists
                        .iter()
                        .enumerate()
                        .find(|(idx, &(_, s, _, _))| !chosen[*idx] && s == target_stratum)
                    {
                        chosen[idx] = true;
                        probed.push((s, b, i));
                        used += 1;
                    }
                }
            }
            for (idx, &(_, s, b, i)) in lists.iter().enumerate() {
                if used >= recall.probes {
                    break;
                }
                if !chosen[idx] {
                    chosen[idx] = true;
                    probed.push((s, b, i));
                    used += 1;
                }
            }
        }
        let (recalled, max_sim, scored) = self.best_stratified(
            &pulled,
            probed.into_iter(),
            exclude,
            latest_of,
            recall.neighbors,
        );
        let census = &mut self.census;
        census.recalls += 1;
        census.scored += scored;
        census.most_scored = census.most_scored.max(scored);
        census.recall_ns += started.elapsed().as_nanos();
        if audit {
            let every = self.partitions.iter().enumerate().flat_map(|(stratum, s)| {
                [Basis::Text, Basis::State]
                    .into_iter()
                    .flat_map(move |basis| {
                        (0..s.part(basis).lists.len()).map(move |i| (stratum, basis, i))
                    })
            });
            let neighbors = match &self.recall {
                Some(recall) => recall.neighbors,
                None => return Err("recall maps went away".into()),
            };
            let (exhaustive, _, _) =
                self.best_stratified(&pulled, every, exclude, latest_of, neighbors);
            let census = &mut self.census;
            census.audits += 1;
            census.audited += u64::try_from(exhaustive.len()).map_err(|_| "audit size")?;
            census.found +=
                u64::try_from(exhaustive.iter().filter(|r| recalled.contains(r)).count())
                    .map_err(|_| "audit size")?;
        }
        Ok((recalled, max_sim))
    }
    /// Stratified Stage-2 candidate selection over `lists`: preserves per-stratum reserved quotas
    /// for live `Reported`, live `Agreement`, and live `Source`, then fills remaining slots up to
    /// `neighbors` with global highest-scoring candidates across all strata (including settled
    /// exemplars), returning `(rows, max_score, scored_count)`.
    fn best_stratified(
        &self,
        pulled: &Pulled,
        lists: impl Iterator<Item = (usize, Basis, usize)>,
        exclude: &[usize],
        latest_of: Latest,
        neighbors: usize,
    ) -> (Vec<usize>, f32, u64) {
        type RankedHeap = BinaryHeap<Reverse<(Score, Reverse<usize>)>>;
        let mut per_stratum: Vec<RankedHeap> = (0..STRATA).map(|_| BinaryHeap::new()).collect();
        let mut global: RankedHeap = BinaryHeap::new();
        let mut scored = 0u64;
        for (stratum, basis, i) in lists {
            let kind = kind_of_stratum(stratum);
            let weights = &pulled.weights[kind];
            let (state, text) = weights.split_at(P);
            let quota = reserved_quota(stratum, neighbors);
            for &row in &self.partitions[stratum].part(basis).lists[i].members {
                if exclude.contains(&row) {
                    continue;
                }
                scored += 1;
                let mut score = dot(state, latest_of(row)) + pulled.offsets[kind];
                if let Some(code) = self.code(row) {
                    score += dot(text, code);
                }
                let entry = Reverse((Score(score), Reverse(row)));
                if quota > 0 {
                    let heap = &mut per_stratum[stratum];
                    if heap.len() < quota {
                        heap.push(entry);
                    } else if heap.peek().is_some_and(|worst| entry < *worst) {
                        heap.pop();
                        heap.push(entry);
                    }
                }
                if global.len() < neighbors {
                    global.push(entry);
                } else if global.peek().is_some_and(|worst| entry < *worst) {
                    global.pop();
                    global.push(entry);
                }
            }
        }
        let mut selected: Vec<(Score, Reverse<usize>)> = Vec::with_capacity(neighbors);
        for heap in per_stratum {
            let mut items: Vec<(Score, Reverse<usize>)> =
                heap.into_iter().map(|Reverse(e)| e).collect();
            items.sort_by(|a, b| b.cmp(a));
            for item in items {
                if selected.len() < neighbors
                    && !selected.iter().any(|(_, Reverse(r))| *r == item.1 .0)
                {
                    selected.push(item);
                }
            }
        }
        let mut rest: Vec<(Score, Reverse<usize>)> =
            global.into_iter().map(|Reverse(e)| e).collect();
        rest.sort_by(|a, b| b.cmp(a));
        for item in rest {
            if selected.len() >= neighbors {
                break;
            }
            if !selected.iter().any(|(_, Reverse(r))| *r == item.1 .0) {
                selected.push(item);
            }
        }
        selected.sort_by(|a, b| b.cmp(a));
        let max_sim = match selected.first() {
            Some((Score(s), _)) if s.is_finite() => *s,
            Some(_) | None => 0.0,
        };
        let rows = selected
            .into_iter()
            .map(|(_, Reverse(row))| row)
            .collect();
        (rows, max_sim, scored)
    }
}

/// Each vector's nearest centroid, computed on every available core.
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

/// The list whose centroid is nearest `v` in squared distance, ties to the first.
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
/// a . b, accumulated in `LANES` independent sums for deterministic cross-machine vectorization.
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
        fn physical(&mut self) -> Physical {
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
                (0..SUBJECT_KINDS)
                    .map(|_| self.weights(P, dims, true))
                    .collect(),
                (0..SUBJECT_KINDS)
                    .map(|_| self.weights(CODE, dims, false))
                    .collect(),
                self.weights(P, dims, true),
                self.weights(CODE, dims, false),
            )
            .expect("shapes")
        }
    }

    fn forward_score(
        recall: &Recall,
        latest: &Physical,
        own: Option<&Code>,
        kind: usize,
        x: &Physical,
        code: Option<&Code>,
    ) -> f32 {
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

    struct Population {
        memory: Memory,
        latest: Vec<Physical>,
    }
    impl Population {
        fn new(recall: Recall, values: &mut Values, subjects: usize) -> Self {
            let mut memory = Memory::default();
            memory.set_maps(recall);
            let mut latest = Vec::new();
            for row in 0..subjects {
                let kind = row % SUBJECT_KINDS;
                memory.track(row, kind).expect("track");
                let x = values.physical();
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
        fn recall(&mut self, row: &Physical, own: Option<&Code>, exclude: &[usize]) -> Vec<usize> {
            let latest = &self.latest;
            let (rows, _) = self
                .memory
                .recall(row, own, exclude, &|r| &latest[r], true)
                .expect("recall");
            rows
        }
        fn exhaustive_stratified(
            &self,
            row: &Physical,
            own: Option<&Code>,
            exclude: &[usize],
        ) -> Vec<usize> {
            let recall = self.memory.recall.as_ref().expect("maps");
            let mut per_stratum: Vec<Vec<(Score, Reverse<usize>)>> = vec![Vec::new(); STRATA];
            let mut all: Vec<(Score, Reverse<usize>)> = Vec::new();
            for r in 0..self.latest.len() {
                if exclude.contains(&r) {
                    continue;
                }
                let score = forward_score(
                    recall,
                    row,
                    own,
                    self.memory.kinds[r],
                    &self.latest[r],
                    self.memory.code(r),
                );
                let item = (Score(score), Reverse(r));
                per_stratum[self.memory.stratum(r)].push(item);
                all.push(item);
            }
            let mut selected: Vec<(Score, Reverse<usize>)> = Vec::new();
            for (s, list) in per_stratum.iter_mut().enumerate() {
                let q = reserved_quota(s, recall.neighbors);
                if q == 0 {
                    continue;
                }
                list.sort_by(|a, b| b.cmp(a));
                for &item in list.iter().take(q) {
                    if selected.len() < recall.neighbors
                        && !selected.iter().any(|(_, Reverse(r))| *r == item.1 .0)
                    {
                        selected.push(item);
                    }
                }
            }
            all.sort_by(|a, b| b.cmp(a));
            for item in all {
                if selected.len() >= recall.neighbors {
                    break;
                }
                if !selected.iter().any(|(_, Reverse(r))| *r == item.1 .0) {
                    selected.push(item);
                }
            }
            selected.sort_by(|a, b| b.cmp(a));
            selected.into_iter().map(|(_, Reverse(r))| r).collect()
        }
        fn lists(&self) -> usize {
            self.memory
                .partitions
                .iter()
                .map(|k| k.text.lists.len() + k.state.lists.len())
                .sum()
        }
        fn sums_hold(&self) -> bool {
            self.memory.partitions.iter().all(|k| {
                [&k.text, &k.state].iter().all(|p| {
                    p.lists.iter().all(|l| {
                        let mut sum = vec![0f64; CONTENT];
                        for &r in &l.members {
                            for (s, c) in sum
                                .iter_mut()
                                .zip(self.memory.content(r, &self.latest[r]))
                            {
                                *s += f64::from(c);
                            }
                        }
                        sum == l.sum
                    })
                })
            })
        }
    }

    #[test]
    fn recall_with_every_list_probed_is_the_exhaustive_ranking() {
        let mut values = Values(7);
        let recall = values.recall(9, usize::MAX, 4);
        let mut population = Population::new(recall, &mut values, 300);
        for _ in 0..20 {
            let row = values.physical();
            let own = values.code();
            let exclude = [3, 17];
            assert_eq!(
                population.recall(&row, Some(&own), &exclude),
                population.exhaustive_stratified(&row, Some(&own), &exclude)
            );
            assert_eq!(
                population.recall(&row, None, &[]),
                population.exhaustive_stratified(&row, None, &[])
            );
        }
        let census = population.memory.census();
        assert_eq!((census.audits, census.recalls), (40, 40));
        assert_eq!(census.found, census.audited);
        assert_eq!(census.audited, 40 * 9);
        let placed: usize = census
            .placed_by_text
            .iter()
            .chain(&census.placed_by_state)
            .sum();
        assert_eq!(placed, 300);
        assert_eq!(census.most_scored, 300);
    }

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
        let row = values.physical();
        let own = values.code();
        assert_eq!(
            population.recall(&row, Some(&own), &[]),
            population.exhaustive_stratified(&row, Some(&own), &[])
        );
    }

    #[test]
    fn lists_follow_their_members() {
        let mut values = Values(13);
        let recall = values.recall(5, usize::MAX, 2);
        let mut population = Population::new(recall, &mut values, 400);
        assert!(population.sums_hold());
        for step in 0..2000 {
            let row = step * 7 % 400;
            let new = values.physical();
            let old = population.latest[row];
            population.memory.moved(row, &old, &new).expect("move");
            population.latest[row] = new;
        }
        assert!(population.sums_hold(), "list sums stay exact before settle");
        population.settle();
        for row in 0..400 {
            let place = population.memory.places[row].expect("placed");
            match place.basis {
                Basis::State => {
                    let centroids = &population.memory.partitions[place.stratum].state.centroids;
                    assert_eq!(Some(place.list), nearest(&population.latest[row], centroids, P));
                }
                Basis::Text => assert!(population.memory.code(row).is_some()),
            }
        }
        assert!(population.sums_hold());
        let row = values.physical();
        assert_eq!(
            population.recall(&row, None, &[]),
            population.exhaustive_stratified(&row, None, &[])
        );
    }

    #[test]
    fn a_partition_rebuilds_once_its_subjects_double() {
        let mut values = Values(17);
        let mut memory = Memory::default();
        memory.set_maps(values.recall(3, 2, 2));
        let mut latest: Vec<Physical> = Vec::new();
        let mut builds = Vec::new();
        for row in 0..256 {
            memory.track(row, 3).expect("track");
            latest.push(values.physical());
            let held = &latest;
            memory.settle(&|r| &held[r]).expect("settle");
            let part = &memory.partitions[stratum_of(3, false)].state;
            if part.arrived == 0 {
                builds.push(part.built);
            }
            assert_eq!(part.lists.len(), part.built.isqrt().max(1));
        }
        assert_eq!(builds, vec![1, 2, 4, 8, 16, 32, 64, 128, 256]);
    }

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
        let same = values.physical();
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
        let mut recall = |own: &Code| {
            memory
                .recall(&same, Some(own), &[], &|r| &held[r], false)
                .expect("recall")
                .0
        };
        assert_eq!(recall(&bitcoin), vec![0]);
        assert_eq!(recall(&rain), vec![1]);
    }

    /// Even when hundreds of settled/ended Agreements carry much higher hub scores than live
    /// Reported feeds and live Agreements, per-stratum quotas guarantee live feeds & live listings
    /// are always recalled alongside settled exemplars.
    #[test]
    fn settled_agreements_never_crowd_out_live_reported_or_live_agreements() {
        let mut values = Values(31);
        let mut recall = values.recall(16, 8, 1);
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
        let zero = [0.0f32; P];
        let mut latest = Vec::new();
        // 400 ended Agreements with huge score (10.0)
        for row in 0..400 {
            memory.track(row, 0).expect("track");
            latest.push(zero);
            let mut c = [0.0f32; CODE];
            c[0] = 10.0;
            memory.set_code(row, c, &zero).expect("code");
            memory.set_ended(row, true, &zero).expect("ended");
        }
        // 4 live Reported feeds with moderate score (1.0)
        for row in 400..404 {
            memory.track(row, 3).expect("track");
            latest.push(zero);
            let mut c = [0.0f32; CODE];
            c[0] = 1.0;
            memory.set_code(row, c, &zero).expect("code");
        }
        // 4 live Agreements with moderate score (1.0)
        for row in 404..408 {
            memory.track(row, 0).expect("track");
            latest.push(zero);
            let mut c = [0.0f32; CODE];
            c[0] = 1.0;
            memory.set_code(row, c, &zero).expect("code");
        }
        let held = &latest;
        memory.settle(&|r| &held[r]).expect("settle");
        let mut q = [0.0f32; CODE];
        q[0] = 1.0;
        let (recalled, max_sim) = memory
            .recall(&zero, Some(&q), &[], &|r| &held[r], false)
            .expect("recall");
        assert_eq!(recalled.len(), 16);
        assert!(max_sim >= 10.0);
        let live_rep = recalled.iter().filter(|&&r| (400..404).contains(&r)).count();
        let live_agr = recalled.iter().filter(|&&r| (404..408).contains(&r)).count();
        let ended_agr = recalled.iter().filter(|&&r| r < 400).count();
        assert_eq!(live_rep, 4, "all 4 live Reported feeds reserved");
        assert_eq!(live_agr, 4, "all 4 live Agreements reserved");
        assert_eq!(ended_agr, 8, "remaining 8 slots take settled exemplars");
    }

    #[test]
    fn one_probe_reads_one_list() {
        let mut values = Values(23);
        let recall = values.recall(1_000, 1, 4);
        let mut population = Population::new(recall, &mut values, 900);
        assert!(population.lists() > 1);
        let row = values.physical();
        let recalled = population.recall(&row, None, &[]);
        let lists: Vec<(usize, Basis, usize)> = recalled
            .iter()
            .map(|&r| {
                let p = population.memory.places[r].expect("placed");
                (p.stratum, p.basis, p.list)
            })
            .collect();
        assert!(lists.windows(2).all(|w| w[0] == w[1]), "one list read");
        let (stratum, basis, list) = lists[0];
        let members = population.memory.partitions[stratum]
            .part(basis)
            .lists[list]
            .members
            .len();
        assert_eq!(recalled.len(), members);
        let census = population.memory.census();
        assert_eq!(census.scored, u64::try_from(members).expect("count"));
        assert!(census.found < census.audited);
    }
}
