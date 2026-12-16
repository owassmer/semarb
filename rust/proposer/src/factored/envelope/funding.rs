//! Dantzig-Wolfe pricing for the direction LP. Local constraints never
//! enter the master. A missing convex weight means staying at the incumbent.
use super::*;
use crate::sparse_portfolio::numerical::Dictionary;
use exact::sparse::check_sparse_lp;

mod frontier;

struct Block {
    columns: Vec<usize>,
    rows: Vec<usize>,
    links: Vec<SparseCoefficient>,
    matrix: SparseMatrix,
    rhs: Vec<Q>,
    cost: Vec<Q>,
    basis: Dictionary,
    last: Option<(Vec<Q>, Vec<Q>)>,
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
                basis: Dictionary::default(),
                last: None,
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
    fn price(&mut self, prices: &[Q], pivots: &mut usize) -> Result<bool> {
        let mut cost = self.cost.clone();
        for link in &self.links {
            let change = prices[link.row].mul(&link.value);
            cost[link.column] = cost[link.column].sub(&change);
        }
        if self.last.as_ref().is_none_or(|(old, _)| *old != cost) {
            let Some((primal, count)) =
                self.basis
                    .price_block(&self.matrix, &self.rhs, &cost, self.columns.len())?
            else {
                return Ok(false);
            };
            *pivots += count;
            self.last = Some((cost, primal));
        }
        Ok(true)
    }
}

/// Only a stationary result uses duals. Positive proposals must pass
/// exact same-law separation and funding checks after integer rounding.
pub(super) struct DirectionPrice {
    pub primal: Vec<Q>,
    pub dual: Vec<Q>,
    pub objective: Q,
    pub pivots: usize,
}

pub(super) fn solve(
    a: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    n: usize,
    resources: usize,
) -> Result<Option<DirectionPrice>> {
    let start = std::time::Instant::now();
    let Partition { shared, mut blocks } = partition(a, b, c, n, resources);
    let m = shared.len();
    let mut prices = vec![Q::zero(); m + blocks.len()];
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
            if !block.price(prices, local_pivots)? {
                if profile {
                    eprintln!("funding: unresolved block {id} with {} rows in round {rounds}", block.rows.len());
                }
                // Keep proposals from prior rounds and other components
                // eligible for exact certification. A missing face never
                // serves as a supporting law for hold.
                block.last = None;
                return Ok(None);
            }
            let (cost, quantities) = block.last.as_ref().expect("priced block");
            let reduced = q_dot(&cost[..quantities.len()], quantities)?;
            if q_lt(&reduced, &prices[m + id]) {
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
            let results: Vec<Result<(usize, Vec<Proposal>)>> = std::thread::scope(|s| {
                let mut handles = Vec::new();
                for (chunk_idx, chunk) in blocks.chunks_mut(chunk_size).enumerate() {
                    let base_id = chunk_idx * chunk_size;
                    let run = &price_one;
                    let int_flag = interrupt.clone();
                    handles.push(s.spawn(move || {
                        with_deadline(deadline, || {
                            with_interrupt(int_flag, || {
                                let mut local_pivots = 0usize;
                                let mut chunk_proposals = Vec::new();
                                for (offset, block) in chunk.iter_mut().enumerate() {
                                    if let Some(prop) = run(base_id + offset, block, prices_ref, &mut local_pivots)? {
                                        chunk_proposals.push(prop);
                                    }
                                }
                                Ok((local_pivots, chunk_proposals))
                            })
                        })
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| h.join().expect("funding pricing thread panicked"))
                    .collect()
            });
            for chunk in results {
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
        for block in &blocks {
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
    Ok(Some(DirectionPrice {
        primal,
        dual,
        objective,
        pivots: pivots + master_pivots,
    }))
}
