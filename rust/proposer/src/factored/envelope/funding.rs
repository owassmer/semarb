//! Dantzig-Wolfe pricing for the direction LP. Local constraints never
//! enter the master. A missing convex weight means staying at the incumbent.
use super::*;
use crate::sparse_portfolio::numerical::Dictionary;
use exact::sparse::check_sparse_lp;

mod frontier;
pub(super) use frontier::bounded;

use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{Arc, OnceLock, RwLock};

// classified(measured_machine): bound shared funding path cache across concurrent Milestone B component lanes
const PATHS_CACHE_MAX: usize = 65_536;
// classified(measured_machine): retain per-component joint direction LP solutions across concurrent Milestone B components
const JOINT_CACHE_MAX: usize = 128;

fn hash_q<H: Hasher>(q: &Q, state: &mut H) {
    match q {
        Q::Zero => false.hash(state),
        Q::Of { sign, size } => {
            true.hash(state);
            matches!(sign, exact::num::Sign::Pos).hash(state);
            for mag in [size.numer().as_mag(), size.denom().as_mag()] {
                mag.limb_len().hash(state);
                for i in 0..mag.limb_len() {
                    mag.limb_at(i).hash(state);
                }
            }
        }
    }
}

fn hash_matrix<H: Hasher>(m: &SparseMatrix, state: &mut H) {
    m.rows.hash(state);
    m.columns.hash(state);
    m.coefficients.len().hash(state);
    for e in &m.coefficients {
        e.row.hash(state);
        e.column.hash(state);
        hash_q(&e.value, state);
    }
}

fn block_key(matrix: &SparseMatrix, rhs: &[Q], cost: &[Q], native: usize) -> u64 {
    let mut h = DefaultHasher::new();
    native.hash(&mut h);
    hash_matrix(matrix, &mut h);
    rhs.len().hash(&mut h);
    for v in rhs {
        hash_q(v, &mut h);
    }
    cost.len().hash(&mut h);
    for v in cost {
        hash_q(v, &mut h);
    }
    h.finish()
}

fn joint_key(a: &SparseMatrix, b: &[Q], c: &[Q], n: usize, resources: usize) -> u64 {
    let mut h = DefaultHasher::new();
    n.hash(&mut h);
    resources.hash(&mut h);
    hash_matrix(a, &mut h);
    b.len().hash(&mut h);
    for v in b {
        hash_q(v, &mut h);
    }
    c.len().hash(&mut h);
    for v in c {
        hash_q(v, &mut h);
    }
    h.finish()
}

// Ties are path-dependent. Reuse only an exact prefix of the sequence of
// effective local costs on an identical matrix, RHS and native dimension.
struct PathPrices {
    matrix: SparseMatrix,
    rhs: Vec<Q>,
    native: usize,
    steps: Vec<(Vec<Q>, Vec<Q>)>,
    // The first basis predates shared repricing. The terminal basis
    // covers complete price-path hits and further master iterations.
    initial: Arc<Dictionary>,
    terminal: Arc<Dictionary>,
}

static PATHS: OnceLock<RwLock<HashMap<u64, Arc<PathPrices>>>> = OnceLock::new();

struct Block {
    columns: Vec<usize>,
    rows: Vec<usize>,
    links: Vec<SparseCoefficient>,
    matrix: SparseMatrix,
    rhs: Vec<Q>,
    cost: Vec<Q>,
    basis: Arc<Dictionary>,
    initial: Option<Arc<Dictionary>>,
    prefix: usize,
    history: Vec<(Vec<Q>, Vec<Q>)>,
    cached: usize,
    materialized: bool,
    failed: bool,
    last: Option<(Vec<Q>, Vec<Q>)>,
    reduced: Option<Q>,
    unchanged: usize,
}

#[derive(Default)]
struct Builder {
    columns: Vec<usize>,
    rows: Vec<usize>,
    links: Vec<SparseCoefficient>,
    constraints: Rows,
}

struct Partition {
    shared: Vec<usize>,
    blocks: Vec<Block>,
}

// Connect native variables through every non-resource row, including
// evidence multipliers and joint world predicates. A resource touching
// only one resulting block is local, regardless of venue or sign.
fn partition(a: &SparseMatrix, b: &[Q], c: &[Q], n: usize, resources: usize) -> Partition {
    let mut parent: Vec<_> = (0..n).collect();
    let mut owner = vec![None; a.rows];
    for e in &a.coefficients {
        if e.column < n && e.row >= resources {
            let first = *owner[e.row].get_or_insert(e.column);
            let i = support::root(&mut parent, first);
            let j = support::root(&mut parent, e.column);
            parent[j] = i;
        }
    }
    let mut ids = vec![None; n];
    let mut builders = Vec::new();
    let mut location = Vec::with_capacity(n);
    for j in 0..n {
        let id = *ids[support::root(&mut parent, j)].get_or_insert_with(|| {
            builders.push(Builder::default());
            builders.len() - 1
        });
        location.push((id, builders[id].columns.len()));
        builders[id].columns.push(j);
    }
    let mut linked = vec![false; a.rows];
    for e in &a.coefficients {
        if e.column < n && e.row < resources {
            let first = *owner[e.row].get_or_insert(e.column);
            linked[e.row] |= location[first].0 != location[e.column].0;
        }
    }
    let mut shared = Vec::new();
    let mut index = vec![0; a.rows];
    for (r, column) in owner.into_iter().enumerate() {
        if let Some(j) = column {
            if linked[r] {
                index[r] = shared.len();
                shared.push(r);
            } else {
                let block = &mut builders[location[j].0];
                index[r] = block.constraints.push(b[r].clone());
                block.rows.push(r);
            }
        }
    }
    for e in &a.coefficients {
        if e.column < n {
            let (id, column) = location[e.column];
            let row = index[e.row];
            if linked[e.row] {
                builders[id].links.push(SparseCoefficient {
                    row,
                    column,
                    value: e.value.clone(),
                });
            } else {
                builders[id].constraints.add(row, column, e.value.clone());
            }
        }
    }
    let blocks = builders
        .into_iter()
        .map(|builder| {
            let cost = builder.columns.iter().map(|&j| c[j].clone()).collect();
            let (matrix, rhs, cost) = builder.constraints.standard(cost);
            Block {
                columns: builder.columns,
                rows: builder.rows,
                links: builder.links,
                matrix,
                rhs,
                cost,
                basis: Arc::default(),
                initial: None,
                prefix: 0,
                history: Vec::new(),
                cached: 0,
                materialized: false,
                failed: false,
                last: None,
                reduced: None,
                unchanged: 0,
            }
        })
        .collect();
    Partition { shared, blocks }
}

struct Proposal {
    block: usize,
    primal: Vec<Q>,
    usage: Vec<Q>,
    cost: Q,
}

impl Block {
    fn restore_basis(&mut self, pivots: &mut usize) -> Result<()> {
        if !self.materialized {
            for (cost, expected) in &self.history[self.prefix..] {
                check_deadline()?;
                let Some((primal, count)) =
                    Arc::make_mut(&mut self.basis).price_block(&self.matrix, &self.rhs, cost, self.columns.len())?
                else { return Err(invalid("funding basis replay failed")) };
                if primal != *expected {
                    return Err(invalid("funding basis replay diverged"));
                }
                *pivots += count;
            }
            self.materialized = true;
        }
        Ok(())
    }

    fn price(&mut self, prices: &[Q], pivots: &mut usize, old: Option<&PathPrices>) -> Result<bool> {
        let mut cost = self.cost.clone();
        for link in &self.links {
            if prices[link.row].is_zero() {
                continue;
            }
            let change = prices[link.row].mul(&link.value);
            cost[link.column] = cost[link.column].sub(&change);
        }
        if self.last.as_ref().is_none_or(|(old, _)| *old != cost) {
            if !self.materialized {
                if let Some(path) = old.filter(|path| (self.cached > 0 ||
                    (path.native == self.columns.len() && path.rhs == self.rhs && path.matrix == self.matrix))
                    && path.steps.get(self.cached).is_some_and(|(old, _)| old == &cost))
                {
                    let step = &path.steps[self.cached];
                    self.cached += 1;
                    if self.cached == 1 {
                        self.initial = Some(path.initial.clone());
                        self.basis = path.initial.clone();
                        self.prefix = 1;
                    }
                    if self.cached == path.steps.len() {
                        self.basis = path.terminal.clone();
                        self.prefix = self.cached;
                    }
                    self.history.push(step.clone());
                    self.last = Some(step.clone());
                    return Ok(true);
                }
                self.restore_basis(pivots)?;
            }
            let Some((primal, count)) =
                Arc::make_mut(&mut self.basis)
                    .price_block(&self.matrix, &self.rhs, &cost, self.columns.len())?
            else {
                self.failed = true;
                return Ok(false);
            };
            *pivots += count;
            if self.history.is_empty() {
                self.initial = Some(self.basis.clone());
            }
            self.history.push((cost.clone(), primal.clone()));
            self.last = Some((cost, primal));
        }
        Ok(true)
    }
}

/// Only a stationary result uses duals. Positive proposals must pass
/// exact same-law separation and funding checks after integer rounding.
#[derive(Clone)]
pub(super) struct DirectionPrice {
    pub primal: Vec<Q>,
    pub dual: Vec<Q>,
    pub objective: Q,
    pub pivots: usize,
}

struct JointPrice {
    a: SparseMatrix,
    b: Vec<Q>,
    c: Vec<Q>,
    native: usize,
    resources: usize,
    price: DirectionPrice,
}

static JOINT: OnceLock<RwLock<HashMap<u64, Arc<JointPrice>>>> = OnceLock::new();

pub(super) fn solve(
    a: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    n: usize,
    resources: usize,
) -> Result<Option<DirectionPrice>> {
    let start = std::time::Instant::now();
    check_deadline()?;
    let jkey = joint_key(a, b, c, n, resources);
    let joint_cache = JOINT.get_or_init(Default::default);
    let prior = match joint_cache.read() {
        Ok(map) => map.get(&jkey).cloned(),
        Err(_) => None,
    };
    if let Some(saved) = prior.filter(|old| old.native == n && old.resources == resources
        && old.b == b && old.c == c && old.a == *a)
    {
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("funding_work joint_reused=1 blocks_visited=0 recomputed=0 pivots=0");
        }
        let mut price = saved.price.clone();
        price.pivots = 0;
        return Ok(Some(price));
    }
    let Partition { shared, mut blocks } = partition(a, b, c, n, resources);
    let block_keys: Vec<u64> = blocks
        .iter()
        .map(|block| block_key(&block.matrix, &block.rhs, &block.cost, block.columns.len()))
        .collect();
    let paths_cache = PATHS.get_or_init(Default::default);
    let cached_paths: Vec<Option<Arc<PathPrices>>> = match paths_cache.read() {
        Ok(map) => block_keys.iter().map(|k| map.get(k).cloned()).collect(),
        Err(_) => vec![None; blocks.len()],
    };
    let m = shared.len();
    let mut prices = vec![Q::zero(); m + blocks.len()];
    let mut changed = vec![true; m];
    let mut proposals = Vec::new();
    let mut weights = Vec::new();
    let mut pivots = 0;
    let mut master_pivots = 0;
    let mut rounds = 0;
    let mut dual = vec![Q::zero(); a.rows];
    let threads = worker_threads();
    // classified(measured_machine): parallel thread dispatch threshold avoids spawning overhead on small problems
    let parallel_threshold = 32usize;
    let deadline = current_deadline();
    let interrupt = current_interrupt();
    let profile = std::env::var_os("SEMARB_JOINT_PROFILE").is_some();
    loop {
        rounds += 1;
        let before = proposals.len();
        let price_one = |id: usize, block: &mut Block, prices: &[Q], local_pivots: &mut usize| -> Result<Option<Proposal>> {
            check_deadline()?;
            let slot = cached_paths[id].as_deref();
            // Convexity prices change the admission threshold only. A block
            // reads no shared prices outside the rows named by its links.
            let covered = block.reduced.is_some() && !block.links.iter().any(|link| changed[link.row]);
            #[cfg(test)]
            if covered {
                let mut cold = block.cost.clone();
                for link in &block.links {
                    cold[link.column] = cold[link.column].sub(&prices[link.row].mul(&link.value));
                }
                assert!(block.last.as_ref().is_some_and(|(cost, _)| *cost == cold));
            }
            if !covered && !block.price(prices, local_pivots, slot)? {
                if profile {
                    eprintln!("funding: unresolved block {id} with {} rows in round {rounds}", block.rows.len());
                }
                // Keep proposals from prior rounds and other components
                // eligible for exact certification. A missing face never
                // serves as a supporting law for hold.
                block.last = None;
                block.reduced = None;
                return Ok(None);
            }
            let (cost, quantities) = block.last.as_ref().expect("priced block");
            if covered {
                block.unchanged += 1;
            } else {
                block.reduced = Some(q_dot(&cost[..quantities.len()], quantities)?);
            }
            let reduced = block.reduced.as_ref().expect("priced objective");
            #[cfg(test)]
            assert!(*reduced == q_dot(&cost[..quantities.len()], quantities)?);
            if q_lt(reduced, &prices[m + id]) {
                let primal = quantities.clone();
                let mut usage = vec![Q::zero(); m];
                for link in &block.links {
                    usage[link.row] = usage[link.row].add(&link.value.mul(&primal[link.column]));
                }
                let cost = q_dot(&block.cost[..primal.len()], &primal)?;
                return Ok(Some(Proposal {
                    block: id,
                    primal,
                    usage,
                    cost,
                }));
            }
            Ok(None)
        };
        if threads > 1 && blocks.len() >= parallel_threshold {
            let chunk_size = blocks.len().div_ceil(threads);
            let prices_ref = &prices;
            let wave = crate::factored::current_wave_deadline();
            type FundingChunkResult = Result<(usize, Vec<Proposal>)>;
            let chunk_count = blocks.len().div_ceil(chunk_size);
            let slots: Vec<std::sync::Mutex<Option<FundingChunkResult>>> =
                (0..chunk_count).map(|_| std::sync::Mutex::new(None)).collect();
            crate::parallel::pool().scope(|s| {
                for (chunk_idx, (chunk, slot)) in
                    blocks.chunks_mut(chunk_size).zip(&slots).enumerate()
                {
                    let base_id = chunk_idx * chunk_size;
                    let run = &price_one;
                    let int_flag = interrupt.clone();
                    let wave_flag = wave.clone();
                    s.spawn(move |_| {
                        let out = with_deadline(deadline, || {
                            with_interrupt(int_flag, || {
                                crate::factored::with_wave_deadline(wave_flag, || {
                                    let mut local_pivots = 0usize;
                                    let mut chunk_proposals = Vec::new();
                                    for (offset, block) in chunk.iter_mut().enumerate() {
                                        if let Some(prop) =
                                            run(base_id + offset, block, prices_ref, &mut local_pivots)?
                                        {
                                            chunk_proposals.push(prop);
                                        }
                                    }
                                    Ok((local_pivots, chunk_proposals))
                                })
                            })
                        });
                        *slot.lock().expect("funding chunk slot") = Some(out);
                    });
                }
            });
            for slot in slots {
                let chunk = slot
                    .into_inner()
                    .expect("funding chunk slot")
                    .expect("funding chunk result");
                let (local_pivots, chunk_proposals) = chunk?;
                pivots += local_pivots;
                proposals.extend(chunk_proposals);
            }
        } else {
            for (id, block) in blocks.iter_mut().enumerate() {
                if let Some(prop) = price_one(id, block, &prices, &mut pivots)? {
                    proposals.push(prop);
                }
            }
        }
        if proposals.len() == before {
            break;
        }
        let mut master = Rows::default();
        for &row in &shared {
            master.push(b[row].clone());
        }
        let mut convexity = vec![None; blocks.len()];
        let mut costs = Vec::new();
        for (j, offer) in proposals.iter().enumerate() {
            let row = *convexity[offer.block].get_or_insert_with(|| master.push(Q::one()));
            master.add(row, j, Q::one());
            for (i, value) in offer.usage.iter().enumerate() {
                master.add(i, j, value.clone());
            }
            costs.push(offer.cost.clone());
        }
        // Dyadic proposals can differ below binary64 pivot resolution.
        // Repair only this restricted master when the numerical basis
        // cannot establish its exact prices.
        let native = costs.len();
        let (m_a, m_b, m_c) = master.standard(costs);
        let face = if let Some(solved) = frontier::solve(&m_a, &m_b, &m_c, m)? {
            solved
        } else {
            match crate::sparse_portfolio::numerical::checked_face(&m_a, &m_b, &m_c, native, false)? {
                Some(solved) => solved,
                None => GrowingMaster::default().solve(&m_a, &m_b, &m_c, native)?,
            }
        };
        master_pivots += face.pivots;
        for (j, dirty) in changed.iter_mut().enumerate() {
            *dirty = prices[j] != face.dual[j];
        }
        prices[..m].clone_from_slice(&face.dual[..m]);
        for (id, row) in convexity.into_iter().enumerate() {
            if let Some(r) = row {
                prices[m + id] = face.dual[r].clone();
            }
        }
        weights = face.primal;
    }
    for (i, &r) in shared.iter().enumerate() {
        dual[r] = prices[i].clone();
    }
    let mut primal = vec![Q::zero(); a.columns];
    for (weight, offer) in weights.iter().zip(&proposals) {
        if weight.is_zero() {
            continue;
        }
        for (&j, value) in blocks[offer.block].columns.iter().zip(&offer.primal) {
            primal[j] = primal[j].add(&weight.mul(value));
        }
    }
    let objective = q_dot(c, &primal)?;
    if !objective.is_negative() {
        // Recover the supporting law only once, at the final resource
        // prices. Floating reduced costs can never certify a hold.
        for block in &mut blocks {
            block.restore_basis(&mut pivots)?;
            let Some((cost, _)) = &block.last else {
                return Ok(None);
            };
            let Some(face) =
                block
                    .basis
                    .recover(&block.matrix, &block.rhs, cost, block.columns.len())?
            else {
                return Ok(None);
            };
            for (&row, value) in block.rows.iter().zip(face.dual) {
                dual[row] = value;
            }
        }
        primal[..n].fill(Q::zero());
        primal[n..].clone_from_slice(b);
        let exact::certificate::Verdict::Established { checked } =
            check_sparse_lp(a, b, c, &primal, &dual)
        else {
            return Ok(None);
        };
        if !checked.gap.is_zero() {
            return Ok(None);
        }
    }
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!("funding: {} blocks, {m} shared rows, {} proposals, {rounds} rounds, {pivots} local pivots, {master_pivots} master pivots, {:?}", blocks.len(), proposals.len(), start.elapsed());
    }
    if profile || std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        let reused = blocks.iter().map(|b| b.cached).sum::<usize>();
        let count = blocks.iter().map(|b| b.history.len()).sum::<usize>();
        let bases = blocks.iter().filter(|b| b.prefix != 0).count();
        let unchanged = blocks.iter().map(|b| b.unchanged).sum::<usize>();
        eprintln!("funding_work bases_reused={bases} blocks={} visited={} reused={reused} recomputed={} pivots={pivots} unchanged_prices={unchanged}",
            blocks.len(), blocks.len() * rounds, count - reused);
    }
    let mut updated_paths = Vec::new();
    for (block, key) in blocks.into_iter().zip(block_keys) {
        if !block.failed && block.cached != block.history.len() {
            updated_paths.push((
                key,
                Arc::new(PathPrices {
                    initial: block.initial.expect("priced first basis"),
                    terminal: block.basis,
                    matrix: block.matrix,
                    rhs: block.rhs,
                    native: block.columns.len(),
                    steps: block.history,
                }),
            ));
        }
    }
    if !updated_paths.is_empty() {
        if let Ok(mut map) = paths_cache.write() {
            if map.len() > PATHS_CACHE_MAX || updated_paths.len() > PATHS_CACHE_MAX - map.len() {
                map.clear();
            }
            for (k, v) in updated_paths {
                map.insert(k, v);
            }
        }
    }
    let price = DirectionPrice { primal, dual, objective, pivots: pivots + master_pivots };
    let saved = Arc::new(JointPrice {
        a: a.clone(), b: b.to_vec(), c: c.to_vec(), native: n, resources, price: price.clone(),
    });
    if let Ok(mut map) = joint_cache.write() {
        if map.len() >= JOINT_CACHE_MAX && !map.contains_key(&jkey) {
            map.clear();
        }
        map.insert(jkey, saved);
    }
    Ok(Some(price))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_price_prefix_matches_cold_after_shared_price_and_capacity_changes() {
        let mut rows = Rows::default();
        let shared = rows.push(Q::one());
        for column in 0..2 {
            rows.add(shared, column, Q::one());
            let cap = rows.push(Q::one());
            rows.add(cap, column, Q::one());
        }
        let (a, b, c) = rows.standard(vec![Q::one().neg(), Q::one().neg()]);
        let local = |rhs: &[Q]| partition(&a, rhs, &c, 2, 1).blocks.remove(0);
        let mut original = local(&b);
        let mut pivots = 0;
        assert!(original.price(&[Q::zero()], &mut pivots, None).unwrap());
        let path = PathPrices {
            matrix: original.matrix, rhs: original.rhs, native: original.columns.len(),
            steps: original.history,
            initial: original.initial.unwrap(), terminal: original.basis,
        };
        for changed in [false, true] {
            let mut rhs = b.clone();
            if changed {
                rhs[1] = Q::zero();
            }
            let mut warm = local(&rhs);
            let mut cold = local(&rhs);
            for price in [Q::zero(), Q::from_u64(2).neg(), Q::zero()] {
                let prices = [price];
                assert!(warm.price(&prices, &mut pivots, Some(&path)).unwrap());
                assert!(cold.price(&prices, &mut pivots, None).unwrap());
                assert!(warm.last == cold.last);
                assert_eq!(warm.cached, usize::from(!changed));
                assert_eq!(warm.prefix, usize::from(!changed));
            }
        }
    }

    #[test]
    fn alternating_disjoint_components_retain_joint_and_block_path_caches() {
        // Two independent shared-budget problems (modeling concurrent Kalshi & PMUS Milestone B
        // components) must never evict each other's JOINT or PATHS entries across cuts.
        let make = |budget: u64, n_blocks: usize, base_cost: u64, tweak_last: bool| {
            let mut rows = Rows::default();
            let shared = rows.push(Q::from_u64(budget));
            let mut cost = Vec::with_capacity(n_blocks);
            for j in 0..n_blocks {
                rows.add(shared, j, Q::one());
                let cap = rows.push(if tweak_last && j + 1 == n_blocks {
                    Q::from_u64(2)
                } else {
                    Q::one()
                });
                rows.add(cap, j, Q::one());
                cost.push(Q::from_u64(base_cost + u64::try_from(j).unwrap()).neg());
            }
            rows.standard(cost)
        };
        let (a1, b1, c1) = make(2, 4, 1, false);
        let (a2, b2, c2) = make(3, 5, 100, false);

        let p1_cold = solve(&a1, &b1, &c1, 4, 1).unwrap().unwrap();
        assert!(p1_cold.pivots > 0);
        let p2_cold = solve(&a2, &b2, &c2, 5, 1).unwrap().unwrap();
        assert!(p2_cold.pivots > 0);

        // Re-solving component 1 after component 2 must hit JOINT cache with 0 pivots.
        let p1_warm = solve(&a1, &b1, &c1, 4, 1).unwrap().unwrap();
        assert_eq!(p1_warm.pivots, 0);
        assert!(p1_warm.primal == p1_cold.primal && p1_warm.objective == p1_cold.objective);

        // Changing only 1 block of component 2 must reuse PATHS for its 4 unchanged blocks.
        let (a2b, b2b, c2b) = make(3, 5, 100, true);
        let p2_inc = solve(&a2b, &b2b, &c2b, 5, 1).unwrap().unwrap();
        assert!(p2_inc.pivots < p2_cold.pivots);
    }
}
