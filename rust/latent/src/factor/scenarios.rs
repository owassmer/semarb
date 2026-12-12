//! A panel row is one complete realization. Collapse repeated subqueries at
//! the boundaries of independent factors, never by identical historical bits:
//! two columns with equal histories can receive different next observations.
//! This is a statistical representation only, not an execution or a payment.
use super::Error;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Measurement {
    Absent,
    Observed(bool),
}

pub struct Panel {
    pub weights: Vec<f64>,
    pub columns: BTreeMap<String, Vec<Measurement>>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Distribution {
    /// At least one subject did not participate, all present but too many
    /// misses, all present and within the requested miss allowance.
    pub joint: [f64; 3],
    pub independent: [f64; 3],
    pub conditional_product: [f64; 3],
    pub groups: usize,
}
fn classes(total: f64, hit: f64) -> Result<[f64; 3], Error> {
    if !total.is_finite()
        || !hit.is_finite()
        || total < 0.0
        || hit < 0.0
        || total > 1.0 + 1e-10
        || hit > total + 1e-10
    {
        return Err(Error::Numerical);
    }
    let p = total.min(1.0);
    let success = hit.min(p);
    Ok([1.0 - p, p - success, success])
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Word {
    present: u64,
    yes: u64,
}
#[derive(PartialEq, Eq)]
struct Column {
    panel: usize,
    words: Vec<Word>,
}
impl Column {
    fn pack(panel: usize, data: &[Measurement]) -> Self {
        let mut words = vec![Word::default(); data.len().div_ceil(64)];
        for (i, &v) in data.iter().enumerate() {
            if let Measurement::Observed(yes) = v {
                let bit = 1_u64 << (i % 64);
                let w = &mut words[i / 64];
                w.present |= bit;
                if yes {
                    w.yes |= bit;
                }
            }
        }
        Self { panel, words }
    }
}

/// Sum in original row order. The table reproduces repeated floating
/// additions bit-for-bit for exchangeable atoms, including a short last word.
#[derive(PartialEq)]
struct Weights {
    mass: Vec<f64>,
    uniform: Option<Vec<f64>>,
}
impl Weights {
    fn compile(mut mass: Vec<f64>) -> Result<Self, Error> {
        let total: f64 = mass.iter().sum();
        if !total.is_finite() || total <= 0.0 || mass.iter().any(|x| *x < 0.0) {
            return Err(Error::Dimension);
        }
        for w in &mut mass {
            *w /= total;
        }
        let uniform = if mass.iter().all(|x| *x == mass[0]) {
            let mut p = vec![0.0; mass.len() + 1];
            for i in 0..mass.len() {
                p[i + 1] = p[i] + mass[i];
            }
            Some(p)
        } else {
            None
        };
        Ok(Self { mass, uniform })
    }
    fn sum(&self, bits: impl Iterator<Item = u64>) -> f64 {
        if let Some(table) = &self.uniform {
            let n: usize = bits
                .map(|b| usize::try_from(b.count_ones()).expect("popcount"))
                .sum();
            return table[n];
        }
        let mut total = 0.0;
        for (word, mut mask) in bits.enumerate() {
            while mask != 0 {
                total += self.mass
                    [word * 64 + usize::try_from(mask.trailing_zeros()).expect("bit offset")];
                mask &= mask - 1;
            }
        }
        total
    }
}

#[derive(PartialOrd, Ord, PartialEq, Eq)]
struct Key {
    panel: usize,
    legs: Vec<(usize, bool)>,
    cap: usize,
}

/// One reusable polynomial and two matched ablations. Never resample
/// availability independently when computing the conditional product.
struct Part {
    complete: f64,
    coefficients: Vec<f64>,
    individual: Vec<[f64; 2]>,
    conditional: Vec<[f64; 2]>,
}

pub struct Panels {
    weights: Vec<Weights>,
    columns: Vec<Column>,
    index: BTreeMap<String, usize>,
}
impl Panels {
    pub fn covers(&self, name: &str) -> bool {
        self.index.contains_key(name)
    }
    pub fn compile(panels: Vec<Panel>) -> Result<Self, Error> {
        let mut weights = Vec::new();
        let mut columns = Vec::new();
        let mut index = BTreeMap::new();
        for (i, p) in panels.into_iter().enumerate() {
            if p.columns.is_empty() {
                return Err(Error::Dimension);
            }
            let w = Weights::compile(p.weights)?;
            for (name, c) in p.columns {
                if name.is_empty() || c.len() != w.mass.len() {
                    return Err(Error::Dimension);
                }
                if index.insert(name, columns.len()).is_some() {
                    return Err(Error::DuplicateLeg);
                }
                columns.push(Column::pack(i, &c));
            }
            weights.push(w);
        }
        if index.is_empty() {
            return Err(Error::MissingDriver);
        }
        Ok(Self {
            weights,
            columns,
            index,
        })
    }
    fn keys(&self, legs: &[(String, bool)], misses: usize) -> Result<Vec<Key>, Error> {
        if legs.is_empty() || misses >= legs.len() {
            return Err(Error::Dimension);
        }
        let mut groups = BTreeMap::<usize, Vec<(usize, bool)>>::new();
        let mut seen = BTreeSet::new();
        for (name, yes) in legs {
            let &i = self.index.get(name).ok_or(Error::MissingDriver)?;
            if !seen.insert(i) {
                return Err(Error::DuplicateLeg);
            }
            groups
                .entry(self.columns[i].panel)
                .or_default()
                .push((i, *yes));
        }
        Ok(groups
            .into_iter()
            .map(|(panel, mut legs)| {
                legs.sort_unstable();
                Key {
                    panel,
                    cap: misses.min(legs.len()),
                    legs,
                }
            })
            .collect())
    }
    fn evaluate(&self, k: &Key) -> Part {
        let weights = &self.weights[k.panel];
        let n = weights.mass.len().div_ceil(64);
        let mut active = vec![u64::MAX; n];
        let mut masks = vec![vec![0; n]; k.cap + 1];
        masks[0].fill(u64::MAX);
        let mut individual = Vec::with_capacity(k.legs.len());
        for &(id, yes) in &k.legs {
            let words = &self.columns[id].words;
            let pick = |w: &Word| if yes { w.yes } else { w.present ^ w.yes };
            individual.push([
                weights.sum(words.iter().map(pick)),
                weights.sum(words.iter().map(|w| w.present ^ pick(w))),
            ]);
            for (i, w) in words.iter().enumerate() {
                active[i] &= w.present;
                let win = pick(w);
                let loss = w.present ^ win;
                for j in (1..=k.cap).rev() {
                    masks[j][i] = (masks[j][i] & win) | (masks[j - 1][i] & loss);
                }
                masks[0][i] &= win;
            }
        }
        let coefficients = masks
            .into_iter()
            .map(|row| weights.sum(row.into_iter()))
            .collect();
        let complete = weights.sum(active.iter().copied());
        let mut conditional = Vec::with_capacity(k.legs.len());
        if complete > 0.0 {
            for &(id, yes) in &k.legs {
                let words = &self.columns[id].words;
                let mass = |hit| {
                    weights.sum(
                        words
                            .iter()
                            .zip(&active)
                            .map(|(w, a)| a & if yes == hit { w.yes } else { !w.yes }),
                    ) / complete
                };
                conditional.push([mass(true), mass(false)]);
            }
        }
        Part {
            complete,
            coefficients,
            individual,
            conditional,
        }
    }
    /// Ad hoc queries and compiled subscriptions share exactly one evaluator.
    pub fn price(&self, legs: &[(String, bool)], misses: usize) -> Result<Distribution, Error> {
        let parts = self
            .keys(legs, misses)?
            .iter()
            .map(|k| self.evaluate(k))
            .collect::<Vec<_>>();
        Scratch::new(misses)?.combine(parts.iter(), misses)
    }
    /// Stable handles follow input order. The symbolic key is the complete
    /// signed, scoped set; the numerical outcomes do not participate in it.
    pub fn subscribe<'a>(
        self,
        requests: impl IntoIterator<Item = (&'a [(String, bool)], usize)>,
    ) -> Result<Engine, Error> {
        let identity = Arc::new(());
        let mut ids = BTreeMap::new();
        let mut handles = Vec::new();
        let mut max_misses = 0;
        let mut parents = Vec::<Vec<usize>>::new();
        for (legs, misses) in requests {
            let mut parts = Vec::new();
            max_misses = max_misses.max(misses);
            for key in self.keys(legs, misses)? {
                let id = *ids.entry(key).or_insert_with(|| {
                    parents.push(Vec::new());
                    parents.len() - 1
                });
                parts.push(id);
                parents[id].push(handles.len());
            }
            handles.push(Handle {
                slot: handles.len(),
                identity: identity.clone(),
                parts,
                misses,
            });
        }
        let mut by_column = vec![Vec::new(); self.columns.len()];
        let mut by_panel = vec![Vec::new(); self.weights.len()];
        let mut sorted = ids.into_iter().collect::<Vec<_>>();
        sorted.sort_unstable_by_key(|p| p.1);
        let keys = sorted
            .into_iter()
            .map(|(key, id)| {
                by_panel[key.panel].push(id);
                for &(col, _) in &key.legs {
                    by_column[col].push(id);
                }
                key
            })
            .collect::<Vec<_>>();
        let pages = keys
            .chunks(PAGE)
            .map(|keys| Arc::new(keys.iter().map(|k| Arc::new(self.evaluate(k))).collect()))
            .collect();
        Ok(Engine {
            source: self,
            handles,
            keys,
            parents,
            by_column,
            by_panel,
            current: Snapshot {
                identity,
                pages,
                generation: 0,
                max_misses,
            },
        })
    }
}

/// Caller-owned scratch. No allocator, symbol lookup, sampling, lock, or cache
/// mutation on a compiled read, including arbitrary miss allowances.
pub struct Scratch {
    joint: Vec<f64>,
    independent: Vec<f64>,
    conditional: Vec<f64>,
}
impl Scratch {
    fn new(m: usize) -> Result<Self, Error> {
        let v = vec![0.0; m.checked_add(1).ok_or(Error::Dimension)?];
        Ok(Self {
            joint: v.clone(),
            independent: v.clone(),
            conditional: v,
        })
    }
    fn combine<'a>(
        &mut self,
        parts: impl Iterator<Item = &'a Part>,
        m: usize,
    ) -> Result<Distribution, Error> {
        if m >= self.joint.len() {
            return Err(Error::Dimension);
        }
        let mut groups = 0;
        let mut full = 1.0;
        let mut independent_mass = 1.0;
        let mut j = 1.0;
        let mut a = 1.0;
        let mut c = 1.0;
        if m == 0 {
            for part in parts {
                groups += 1;
                full *= part.complete;
                j *= part.coefficients[0];
                for cell in &part.individual {
                    independent_mass *= cell[0] + cell[1];
                    a *= cell[0];
                }
                for cell in &part.conditional {
                    c *= cell[0];
                }
            }
        } else {
            let u = &mut self.joint[..=m];
            let v = &mut self.independent[..=m];
            let w = &mut self.conditional[..=m];
            for p in [&mut *u, &mut *v, &mut *w] {
                p.fill(0.0);
                p[0] = 1.0;
            }
            for part in parts {
                groups += 1;
                full *= part.complete;
                convolve(u, &part.coefficients);
                for cell in &part.individual {
                    independent_mass *= cell[0] + cell[1];
                    convolve(v, cell);
                }
                for cell in &part.conditional {
                    convolve(w, cell);
                }
            }
            j = u.iter().sum();
            a = v.iter().sum();
            c = w.iter().sum();
        }
        Ok(Distribution {
            joint: classes(full, j)?,
            independent: classes(independent_mass, a)?,
            conditional_product: classes(full, full * c)?,
            groups,
        })
    }
}
fn convolve(base: &mut [f64], factor: &[f64]) {
    for n in (0..base.len()).rev() {
        base[n] = factor
            .iter()
            .take(n + 1)
            .enumerate()
            .map(|(j, p)| base[n - j] * p)
            .sum();
    }
}

// Copy-on-write granularity only. The statistical domain is never truncated.
const PAGE: usize = 64;
type Page = Arc<Vec<Arc<Part>>>;
#[derive(Clone)]
pub struct Snapshot {
    identity: Arc<()>,
    pages: Vec<Page>,
    generation: u64,
    max_misses: usize,
}
#[derive(Clone)]
pub struct Handle {
    slot: usize,
    identity: Arc<()>,
    parts: Vec<usize>,
    misses: usize,
}
impl Snapshot {
    pub fn generation(&self) -> u64 {
        self.generation
    }
    pub fn scratch(&self) -> Result<Scratch, Error> {
        Scratch::new(self.max_misses)
    }
    pub fn read(&self, h: &Handle, scratch: &mut Scratch) -> Result<Distribution, Error> {
        if !Arc::ptr_eq(&self.identity, &h.identity) {
            return Err(Error::MissingSelection);
        }
        scratch.combine(
            h.parts
                .iter()
                .map(|&i| self.pages[i / PAGE][i % PAGE].as_ref()),
            h.misses,
        )
    }
}

pub struct Engine {
    source: Panels,
    handles: Vec<Handle>,
    keys: Vec<Key>,
    parents: Vec<Vec<usize>>,
    by_column: Vec<Vec<usize>>,
    by_panel: Vec<Vec<usize>>,
    current: Snapshot,
}
#[derive(Debug)]
pub struct Impact {
    identity: Arc<()>,
    generation: u64,
    pub recomputed: usize,
    affected: Vec<usize>,
}
impl Impact {
    pub fn affected(&self) -> &[usize] {
        &self.affected
    }
}

/// Optional read-mostly view, prepared outside the reaction path. A handle
/// from a different compilation or a stale view cannot return a price. Warm
/// subscriptions cost one dense indexed read, independent of basket arity.
#[derive(Clone)]
pub struct Board {
    identity: Arc<()>,
    generation: u64,
    pages: Vec<Arc<Vec<Distribution>>>,
}
impl Board {
    pub fn read(&self, handle: &Handle, expected: u64) -> Result<Distribution, Error> {
        if self.generation != expected {
            return Err(Error::Chronology);
        }
        if !Arc::ptr_eq(&self.identity, &handle.identity) {
            return Err(Error::MissingSelection);
        }
        Ok(self.pages[handle.slot / PAGE][handle.slot % PAGE])
    }
    pub fn generation(&self) -> u64 {
        self.generation
    }
}
impl Engine {
    pub fn source(&self) -> &Panels {
        &self.source
    }
    pub fn snapshot(&self) -> &Snapshot {
        &self.current
    }
    pub fn parts(&self) -> usize {
        self.keys.len()
    }
    pub fn handles(&self) -> &[Handle] {
        &self.handles
    }
    pub fn materialize(&self) -> Result<Board, Error> {
        let mut scratch = self.current.scratch()?;
        let pages = self
            .handles
            .chunks(PAGE)
            .map(|chunk| {
                let row = chunk
                    .iter()
                    .map(|h| self.current.read(h, &mut scratch))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Arc::new(row))
            })
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(Board {
            identity: self.current.identity.clone(),
            generation: self.current.generation,
            pages,
        })
    }
    /// A delta belongs to exactly one graph and consecutive pair of revisions.
    /// Reprice every affected handle into a new persistent board; on any error
    /// the previous board remains readable. No whole-universe replay.
    pub fn advance(&self, prior: &Board, delta: &Impact) -> Result<Board, Error> {
        if !Arc::ptr_eq(&self.current.identity, &prior.identity)
            || !Arc::ptr_eq(&self.current.identity, &delta.identity)
        {
            return Err(Error::MissingSelection);
        }
        if prior.generation.checked_add(1) != Some(delta.generation)
            || self.current.generation != delta.generation
        {
            return Err(Error::Chronology);
        }
        let mut board = prior.clone();
        let mut scratch = self.current.scratch()?;
        for &i in &delta.affected {
            let d = self.current.read(&self.handles[i], &mut scratch)?;
            Arc::make_mut(&mut board.pages[i / PAGE])[i % PAGE] = d;
        }
        board.generation = delta.generation;
        Ok(board)
    }
    /// Publish numeric changes atomically at a new generation. Structural
    /// changes (new rows, membership or claims) require a new compilation.
    /// Old snapshots stay independently readable on another thread.
    pub fn refresh(
        &mut self,
        expected: u64,
        columns: &[(&str, &[Measurement])],
        weights: &[(usize, &[f64])],
    ) -> Result<Impact, Error> {
        if self.current.generation != expected {
            return Err(Error::Chronology);
        }
        let generation = expected.checked_add(1).ok_or(Error::Chronology)?;
        let mut cols = BTreeMap::new();
        let mut mass = BTreeMap::new();
        for &(name, values) in columns {
            let &id = self.source.index.get(name).ok_or(Error::MissingDriver)?;
            let panel = self.source.columns[id].panel;
            if values.len() != self.source.weights[panel].mass.len() {
                return Err(Error::Dimension);
            }
            if cols.insert(id, Column::pack(panel, values)).is_some() {
                return Err(Error::DuplicateLeg);
            }
        }
        for &(id, values) in weights {
            if self
                .source
                .weights
                .get(id)
                .is_none_or(|w| w.mass.len() != values.len())
            {
                return Err(Error::Dimension);
            }
            if mass
                .insert(id, Weights::compile(values.to_vec())?)
                .is_some()
            {
                return Err(Error::DuplicateLeg);
            }
        }
        // Every fallible input check precedes mutation. No partial response
        // can be observed: publishing happens under one exclusive writer.
        let mut dirty = Vec::new();
        for (id, c) in cols {
            if self.source.columns[id] != c {
                self.source.columns[id] = c;
                dirty.extend_from_slice(&self.by_column[id]);
            }
        }
        for (id, w) in mass {
            if self.source.weights[id] != w {
                self.source.weights[id] = w;
                dirty.extend_from_slice(&self.by_panel[id]);
            }
        }
        dirty.sort_unstable();
        dirty.dedup();
        let mut affected = Vec::new();
        for &id in &dirty {
            let part = self.source.evaluate(&self.keys[id]);
            Arc::make_mut(&mut self.current.pages[id / PAGE])[id % PAGE] = Arc::new(part);
            affected.extend_from_slice(&self.parents[id]);
        }
        affected.sort_unstable();
        affected.dedup();
        self.current.generation = generation;
        Ok(Impact {
            identity: self.current.identity.clone(),
            generation,
            recomputed: dirty.len(),
            affected,
        })
    }
}
