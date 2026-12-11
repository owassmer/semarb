//! Engine 2 (Pillars 1, 7, 9, 9.2): Combinatorial factor-graph pricing & clique merging,
//! canonical closed `PiecewiseAffinePayoff` algebra over `Q_{>= 0}` (zero closed instrument enum!),
//! exact Top-k / CVaR L2 sub-basket superhedging LP, Joint Acquisition-Packaging-Collateral
//! Combinatorial Dealership LP, Order-Polytope Bernstein-Handelman Positivstellensatz cuts,
//! Online Dual Mirror Descent, and Non-Convex `RandomSet`/`PBox` Choquet short-basket valuation.

use std::collections::BTreeMap;

use exact::num::{Mag, PosMag, PosQ, Sign, Q};

use crate::bracket::{solve_tier1_bracket, InstrumentBook, Tier1Bracket};
use crate::qmath::{
    pos_mag_two, q_cmp, q_div, q_dot, q_from_u64, q_is_nonneg, q_le, q_lt, q_pow_u64, q_sum,
    ProposerError,
};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

// =================================================================================================
// Part A — Exact Factor-Graph Min-Sum VE, Monotone Separator Coordinate Ascent & Clique Merging
// =================================================================================================

/// One discrete factor clique restricting variables `vars` to `allowed_tuples`.
#[derive(Clone, PartialEq, Eq)]
pub struct FactorClique {
    pub vars: Vec<usize>,
    pub allowed_tuples: Vec<Vec<usize>>,
}

/// Discrete semantic factor graph over `alphabet_sizes.len()` variables.
#[derive(Clone, PartialEq, Eq)]
pub struct FactorGraph {
    pub alphabet_sizes: Vec<usize>,
    pub cliques: Vec<FactorClique>,
}

impl FactorGraph {
    pub fn build(
        alphabet_sizes: Vec<usize>,
        cliques: Vec<FactorClique>,
    ) -> Result<Self, ProposerError> {
        let num_vars = alphabet_sizes.len();
        for &sz in &alphabet_sizes {
            if sz == 0 {
                return Err(ProposerError::InvalidInput(
                    "variable domain size must be >= 1".to_owned(),
                ));
            }
        }
        for clq in &cliques {
            for &v in &clq.vars {
                if v >= num_vars {
                    return Err(ProposerError::InvalidInput(format!(
                        "clique variable {v} out of range (num_vars={num_vars})"
                    )));
                }
            }
            for tup in &clq.allowed_tuples {
                if tup.len() != clq.vars.len() {
                    return Err(ProposerError::DimensionMismatch {
                        expected: clq.vars.len(),
                        actual: tup.len(),
                    });
                }
                let mut i: usize = 0;
                while i < tup.len() {
                    if tup[i] >= alphabet_sizes[clq.vars[i]] {
                        return Err(ProposerError::InvalidInput(
                            "clique tuple value exceeds domain size".to_owned(),
                        ));
                    }
                    i += 1;
                }
            }
        }
        Ok(FactorGraph {
            alphabet_sizes,
            cliques,
        })
    }

    /// Check whether a full assignment `world` belongs to every clique's allowed set (`world in Gamma`).
    pub fn contains(&self, world: &[usize]) -> bool {
        if world.len() != self.alphabet_sizes.len() {
            return false;
        }
        for clq in &self.cliques {
            let proj: Vec<usize> = clq.vars.iter().map(|&v| world[v]).collect();
            if !clq.allowed_tuples.contains(&proj) {
                return false;
            }
        }
        true
    }

    /// **Exact world-preserving clique merge (`docs/mathematics.md` Wave 2A `merge_cliques`):**
    /// Merges cliques `idx_a` and `idx_b` (and sums their corresponding tuple costs) into one exact
    /// higher-order clique to close frustrated-cycle pairwise integrality gaps without altering `Gamma`.
    pub fn merge_cliques(
        &self,
        clique_costs: &[Vec<Q>],
        idx_a: usize,
        idx_b: usize,
    ) -> Result<(FactorGraph, Vec<Vec<Q>>), ProposerError> {
        if clique_costs.len() != self.cliques.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: self.cliques.len(),
                actual: clique_costs.len(),
            });
        }
        if idx_a >= self.cliques.len() || idx_b >= self.cliques.len() || idx_a == idx_b {
            return Err(ProposerError::InvalidInput(
                "merge_cliques requires two distinct valid clique indices".to_owned(),
            ));
        }
        let ca = &self.cliques[idx_a];
        let cb = &self.cliques[idx_b];
        if clique_costs[idx_a].len() != ca.allowed_tuples.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: ca.allowed_tuples.len(),
                actual: clique_costs[idx_a].len(),
            });
        }
        if clique_costs[idx_b].len() != cb.allowed_tuples.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: cb.allowed_tuples.len(),
                actual: clique_costs[idx_b].len(),
            });
        }
        let mut union_vars = ca.vars.clone();
        for &v in &cb.vars {
            if !union_vars.contains(&v) {
                union_vars.push(v);
            }
        }
        union_vars.sort_unstable();

        let mut shared: Vec<(usize, usize)> = Vec::new();
        let mut ia: usize = 0;
        while ia < ca.vars.len() {
            let mut ib: usize = 0;
            while ib < cb.vars.len() {
                if ca.vars[ia] == cb.vars[ib] {
                    shared.push((ia, ib));
                }
                ib += 1;
            }
            ia += 1;
        }

        let mut sources: Vec<(bool, usize)> = Vec::with_capacity(union_vars.len());
        for &v in &union_vars {
            let mut src: Option<(bool, usize)> = None;
            let mut p1: usize = 0;
            while p1 < ca.vars.len() {
                if ca.vars[p1] == v {
                    src = Some((true, p1));
                    break;
                }
                p1 += 1;
            }
            if src.is_none() {
                let mut p2: usize = 0;
                while p2 < cb.vars.len() {
                    if cb.vars[p2] == v {
                        src = Some((false, p2));
                        break;
                    }
                    p2 += 1;
                }
            }
            if let Some(s) = src {
                sources.push(s);
            }
        }

        let mut merged_entries: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
        let mut ta: usize = 0;
        while ta < ca.allowed_tuples.len() {
            let mut tb: usize = 0;
            while tb < cb.allowed_tuples.len() {
                let mut ok = true;
                for &(pa, pb) in &shared {
                    if ca.allowed_tuples[ta][pa] != cb.allowed_tuples[tb][pb] {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let mut tup = Vec::with_capacity(sources.len());
                    for &(from_a, pos) in &sources {
                        if from_a {
                            tup.push(ca.allowed_tuples[ta][pos]);
                        } else {
                            tup.push(cb.allowed_tuples[tb][pos]);
                        }
                    }
                    let cost = clique_costs[idx_a][ta].add(&clique_costs[idx_b][tb]);
                    let insert = match merged_entries.get(&tup) {
                        Some(prev) => q_lt(&cost, prev),
                        None => true,
                    };
                    if insert {
                        merged_entries.insert(tup, cost);
                    }
                }
                tb += 1;
            }
            ta += 1;
        }

        let mut new_tuples: Vec<Vec<usize>> = Vec::with_capacity(merged_entries.len());
        let mut new_costs: Vec<Q> = Vec::with_capacity(merged_entries.len());
        for (t, c) in merged_entries {
            new_tuples.push(t);
            new_costs.push(c);
        }

        let mut cliques_out: Vec<FactorClique> = Vec::with_capacity(self.cliques.len() - 1);
        let mut costs_out: Vec<Vec<Q>> = Vec::with_capacity(self.cliques.len() - 1);
        let mut i: usize = 0;
        while i < self.cliques.len() {
            if i != idx_a && i != idx_b {
                cliques_out.push(self.cliques[i].clone());
                costs_out.push(clique_costs[i].clone());
            }
            i += 1;
        }
        cliques_out.push(FactorClique {
            vars: union_vars,
            allowed_tuples: new_tuples,
        });
        costs_out.push(new_costs);

        Ok((
            FactorGraph {
                alphabet_sizes: self.alphabet_sizes.clone(),
                cliques: cliques_out,
            },
            costs_out,
        ))
    }
}

#[derive(Clone)]
struct SparseFactor {
    vars: Vec<usize>,
    entries: BTreeMap<Vec<usize>, (Q, BTreeMap<usize, usize>)>,
}

fn project_tuple(scope: &[usize], assignment: &[usize], sub_scope: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(sub_scope.len());
    for &sv in sub_scope {
        let mut pos: usize = 0;
        while pos < scope.len() {
            if scope[pos] == sv {
                out.push(assignment[pos]);
                break;
            }
            pos += 1;
        }
    }
    out
}

fn join_factors(f1: &SparseFactor, f2: &SparseFactor) -> SparseFactor {
    let mut union_vars = f1.vars.clone();
    for &v in &f2.vars {
        if !union_vars.contains(&v) {
            union_vars.push(v);
        }
    }
    union_vars.sort_unstable();

    let mut shared: Vec<(usize, usize)> = Vec::new();
    let mut i1: usize = 0;
    while i1 < f1.vars.len() {
        let mut i2: usize = 0;
        while i2 < f2.vars.len() {
            if f1.vars[i1] == f2.vars[i2] {
                shared.push((i1, i2));
            }
            i2 += 1;
        }
        i1 += 1;
    }

    let mut sources: Vec<(bool, usize)> = Vec::with_capacity(union_vars.len());
    for &v in &union_vars {
        let mut found_src: Option<(bool, usize)> = None;
        let mut a: usize = 0;
        while a < f1.vars.len() {
            if f1.vars[a] == v {
                found_src = Some((true, a));
                break;
            }
            a += 1;
        }
        if found_src.is_none() {
            let mut b: usize = 0;
            while b < f2.vars.len() {
                if f2.vars[b] == v {
                    found_src = Some((false, b));
                    break;
                }
                b += 1;
            }
        }
        if let Some(src) = found_src {
            sources.push(src);
        }
    }

    let mut entries: BTreeMap<Vec<usize>, (Q, BTreeMap<usize, usize>)> = BTreeMap::new();
    for (k1, (c1, w1)) in &f1.entries {
        for (k2, (c2, w2)) in &f2.entries {
            let mut compat = true;
            for &(p1, p2) in &shared {
                if k1[p1] != k2[p2] {
                    compat = false;
                    break;
                }
            }
            if !compat {
                continue;
            }
            let mut merged_key = Vec::with_capacity(sources.len());
            for &(from_f1, pos) in &sources {
                if from_f1 {
                    merged_key.push(k1[pos]);
                } else {
                    merged_key.push(k2[pos]);
                }
            }
            let cost = c1.add(c2);
            let mut wit = w1.clone();
            for (&wk, &wv) in w2 {
                wit.insert(wk, wv);
            }
            let should_insert = match entries.get(&merged_key) {
                Some((existing_cost, _)) => q_lt(&cost, existing_cost),
                None => true,
            };
            if should_insert {
                entries.insert(merged_key, (cost, wit));
            }
        }
    }
    SparseFactor {
        vars: union_vars,
        entries,
    }
}

fn eliminate_var(factor: &SparseFactor, var: usize) -> SparseFactor {
    let mut new_vars: Vec<usize> = Vec::with_capacity(factor.vars.len());
    let mut var_pos: Option<usize> = None;
    let mut i: usize = 0;
    while i < factor.vars.len() {
        if factor.vars[i] == var {
            var_pos = Some(i);
        } else {
            new_vars.push(factor.vars[i]);
        }
        i += 1;
    }
    let vp = match var_pos {
        Some(pos) => pos,
        None => return factor.clone(),
    };
    let mut entries: BTreeMap<Vec<usize>, (Q, BTreeMap<usize, usize>)> = BTreeMap::new();
    for (k, (cost, wit)) in &factor.entries {
        let mut proj = Vec::with_capacity(new_vars.len());
        let mut idx: usize = 0;
        while idx < k.len() {
            if idx != vp {
                proj.push(k[idx]);
            }
            idx += 1;
        }
        let mut wit_ext = wit.clone();
        wit_ext.insert(var, k[vp]);
        let should_insert = match entries.get(&proj) {
            Some((best_c, _)) => q_lt(cost, best_c),
            None => true,
        };
        if should_insert {
            entries.insert(proj, (cost.clone(), wit_ext));
        }
    }
    SparseFactor {
        vars: new_vars,
        entries,
    }
}

/// **Exact Min-Sum Variable Elimination over `exact::num::Q`:**
/// Finds the exact globally admissible world `w* in Gamma` minimizing `sum_c cost_c(w*_c)`.
/// Returns `Ok(None)` iff `Gamma = empty`.
pub fn min_sum_ve(
    graph: &FactorGraph,
    clique_costs: &[Vec<Q>],
) -> Result<Option<(Vec<usize>, Q)>, ProposerError> {
    if clique_costs.len() != graph.cliques.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: graph.cliques.len(),
            actual: clique_costs.len(),
        });
    }
    let num_vars = graph.alphabet_sizes.len();
    let mut factors: Vec<SparseFactor> = Vec::with_capacity(graph.cliques.len());
    let mut ci: usize = 0;
    while ci < graph.cliques.len() {
        let clq = &graph.cliques[ci];
        if clique_costs[ci].len() != clq.allowed_tuples.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: clq.allowed_tuples.len(),
                actual: clique_costs[ci].len(),
            });
        }
        let mut sorted_vars = clq.vars.clone();
        sorted_vars.sort_unstable();
        let mut entries: BTreeMap<Vec<usize>, (Q, BTreeMap<usize, usize>)> = BTreeMap::new();
        let mut ti: usize = 0;
        while ti < clq.allowed_tuples.len() {
            let tup = project_tuple(&clq.vars, &clq.allowed_tuples[ti], &sorted_vars);
            let cost = clique_costs[ci][ti].clone();
            let should_insert = match entries.get(&tup) {
                Some((prev, _)) => q_lt(&cost, prev),
                None => true,
            };
            if should_insert {
                entries.insert(tup, (cost, BTreeMap::new()));
            }
            ti += 1;
        }
        factors.push(SparseFactor {
            vars: sorted_vars,
            entries,
        });
        ci += 1;
    }

    let mut v: usize = 0;
    while v < num_vars {
        let covered = factors.iter().any(|f| f.vars.contains(&v));
        if !covered {
            let mut entries = BTreeMap::new();
            let mut val: usize = 0;
            while val < graph.alphabet_sizes[v] {
                entries.insert(vec![val], (Q::zero(), BTreeMap::new()));
                val += 1;
            }
            factors.push(SparseFactor {
                vars: vec![v],
                entries,
            });
        }
        v += 1;
    }

    let mut remaining_vars: Vec<usize> = (0..num_vars).collect();
    while !remaining_vars.is_empty() {
        let mut best_idx: usize = 0;
        let mut best_deg = usize::MAX;
        let mut ri: usize = 0;
        while ri < remaining_vars.len() {
            let cand = remaining_vars[ri];
            let mut neighbors: Vec<usize> = Vec::new();
            for f in &factors {
                if f.vars.contains(&cand) {
                    for &fv in &f.vars {
                        if fv != cand && !neighbors.contains(&fv) {
                            neighbors.push(fv);
                        }
                    }
                }
            }
            if neighbors.len() < best_deg {
                best_deg = neighbors.len();
                best_idx = ri;
            }
            ri += 1;
        }
        let elim = remaining_vars.remove(best_idx);

        let mut bucket: Vec<SparseFactor> = Vec::new();
        let mut kept: Vec<SparseFactor> = Vec::new();
        for f in factors {
            if f.vars.contains(&elim) {
                bucket.push(f);
            } else {
                kept.push(f);
            }
        }
        if let Some(first) = bucket.first().cloned() {
            let mut joined = first;
            let mut bi: usize = 1;
            while bi < bucket.len() {
                joined = join_factors(&joined, &bucket[bi]);
                if joined.entries.is_empty() {
                    return Ok(None);
                }
                bi += 1;
            }
            let reduced = eliminate_var(&joined, elim);
            if reduced.entries.is_empty() {
                return Ok(None);
            }
            kept.push(reduced);
        }
        factors = kept;
    }

    let mut total_cost = Q::zero();
    let mut full_wit: BTreeMap<usize, usize> = BTreeMap::new();
    for f in &factors {
        let (cost, wit) = match f.entries.get(&Vec::new()) {
            Some(pair) => pair,
            None => return Ok(None),
        };
        total_cost = total_cost.add(cost);
        for (&wk, &wv) in wit {
            full_wit.insert(wk, wv);
        }
    }
    let mut world = Vec::with_capacity(num_vars);
    let mut vi: usize = 0;
    while vi < num_vars {
        let val = match full_wit.get(&vi) {
            Some(&v) => v,
            None => return Ok(None),
        };
        world.push(val);
        vi += 1;
    }
    if !graph.contains(&world) {
        return Err(ProposerError::VerificationFailed(
            "Min-Sum VE witness failed global graph containment".to_owned(),
        ));
    }
    Ok(Some((world, total_cost)))
}

/// One separator message transfer `delta(sep_tuple)` from clique `from_clique` to `to_clique`
/// over shared separator variables `sep_vars`.
#[derive(Clone, PartialEq, Eq)]
pub struct SeparatorMessage {
    pub from_clique: usize,
    pub to_clique: usize,
    pub sep_vars: Vec<usize>,
    pub values: BTreeMap<Vec<usize>, Q>,
}

/// **Exact Separator-Message Lower Bound (`PricingBound`, `ContextualArb.lean`):**
/// Independently reconstructs `sum_c min_{x_c in C_c} tilde_theta_c(x_c) <= min_{w in Gamma} theta(w)`.
pub fn evaluate_separator_lower_bound(
    graph: &FactorGraph,
    clique_costs: &[Vec<Q>],
    messages: &[SeparatorMessage],
) -> Result<Q, ProposerError> {
    if clique_costs.len() != graph.cliques.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: graph.cliques.len(),
            actual: clique_costs.len(),
        });
    }
    for (clq, costs) in graph.cliques.iter().zip(clique_costs.iter()) {
        if costs.len() != clq.allowed_tuples.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: clq.allowed_tuples.len(),
                actual: costs.len(),
            });
        }
    }
    let mut reparam: Vec<Vec<Q>> = clique_costs.to_vec();
    for msg in messages {
        if msg.from_clique >= graph.cliques.len() || msg.to_clique >= graph.cliques.len() {
            return Err(ProposerError::InvalidInput(
                "separator message clique index out of bounds".to_owned(),
            ));
        }
        let from_clq = &graph.cliques[msg.from_clique];
        let to_clq = &graph.cliques[msg.to_clique];
        for &sv in &msg.sep_vars {
            if !from_clq.vars.contains(&sv) || !to_clq.vars.contains(&sv) {
                return Err(ProposerError::InvalidInput(
                    "separator variable not shared by both cliques".to_owned(),
                ));
            }
        }
        let mut i: usize = 0;
        while i < from_clq.allowed_tuples.len() {
            let key = project_tuple(&from_clq.vars, &from_clq.allowed_tuples[i], &msg.sep_vars);
            if let Some(delta) = msg.values.get(&key) {
                reparam[msg.from_clique][i] = reparam[msg.from_clique][i].sub(delta);
            }
            i += 1;
        }
        let mut j: usize = 0;
        while j < to_clq.allowed_tuples.len() {
            let key = project_tuple(&to_clq.vars, &to_clq.allowed_tuples[j], &msg.sep_vars);
            if let Some(delta) = msg.values.get(&key) {
                reparam[msg.to_clique][j] = reparam[msg.to_clique][j].add(delta);
            }
            j += 1;
        }
    }

    let mut clique_bases: Vec<Vec<exact::certificate::CertPayoffBasis>> =
        Vec::with_capacity(reparam.len());
    for costs in &reparam {
        if costs.is_empty() {
            return Err(ProposerError::EmptyWorldSet);
        }
        clique_bases.push(vec![exact::certificate::CertPayoffBasis::DiscreteWorlds {
            payoffs: costs.clone(),
        }]);
    }
    // Delegate exact additive clique lower-bound summation directly to `#![no_std]`
    // `exact::certificate::check_multi_underlying_additive_infimum`!
    crate::qmath::verdict_to_result(exact::certificate::check_multi_underlying_additive_infimum(
        &clique_bases,
    ))
}

/// **Monotone Coordinate-Ascent Separator-Message Optimizer (`docs/mathematics.md` line 221):**
/// For every overlapping clique pair `(a, b)` with separator `S`, computes exact min-marginals
/// `l_s`, `r_s`, equalizes common-support marginals by transferring `(l_s - r_s) / 2` (bringing both
/// to `(l_s + r_s) / 2`), and lifts one-sided support to `h = (1/2) min_common(l_s + r_s)` so the
/// global dual lower bound `L` increases monotonically at EVERY step.
/// Returns `Ok(None)` if two cliques have disjoint common separator support (immediate contradiction!).
pub fn optimize_separator_messages(
    graph: &FactorGraph,
    clique_costs: &[Vec<Q>],
    rounds: usize,
) -> Result<Option<(Vec<SeparatorMessage>, Q)>, ProposerError> {
    if clique_costs.len() != graph.cliques.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: graph.cliques.len(),
            actual: clique_costs.len(),
        });
    }
    for (clq, costs) in graph.cliques.iter().zip(clique_costs.iter()) {
        if costs.len() != clq.allowed_tuples.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: clq.allowed_tuples.len(),
                actual: costs.len(),
            });
        }
    }
    let two_pos = PosQ::whole(pos_mag_two());
    let mut reparam: Vec<Vec<Q>> = clique_costs.to_vec();
    let mut messages: Vec<SeparatorMessage> = Vec::new();
    let num_c = graph.cliques.len();

    let mut sep_pairs: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    let mut a: usize = 0;
    while a < num_c {
        let mut b = a + 1;
        while b < num_c {
            let mut sep: Vec<usize> = Vec::new();
            for &va in &graph.cliques[a].vars {
                if graph.cliques[b].vars.contains(&va) && !sep.contains(&va) {
                    sep.push(va);
                }
            }
            if !sep.is_empty() {
                sep.sort_unstable();
                sep_pairs.push((a, b, sep));
            }
            b += 1;
        }
        a += 1;
    }

    let mut r_idx: usize = 0;
    while r_idx < rounds {
        for (ca_idx, cb_idx, sep) in &sep_pairs {
            let ca = &graph.cliques[*ca_idx];
            let cb = &graph.cliques[*cb_idx];
            let mut l_min: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
            let mut i: usize = 0;
            while i < ca.allowed_tuples.len() {
                let k = project_tuple(&ca.vars, &ca.allowed_tuples[i], sep);
                let c = &reparam[*ca_idx][i];
                let put = match l_min.get(&k) {
                    Some(prev) => q_lt(c, prev),
                    None => true,
                };
                if put {
                    l_min.insert(k, c.clone());
                }
                i += 1;
            }
            let mut r_min: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
            let mut j: usize = 0;
            while j < cb.allowed_tuples.len() {
                let k = project_tuple(&cb.vars, &cb.allowed_tuples[j], sep);
                let c = &reparam[*cb_idx][j];
                let put = match r_min.get(&k) {
                    Some(prev) => q_lt(c, prev),
                    None => true,
                };
                if put {
                    r_min.insert(k, c.clone());
                }
                j += 1;
            }

            let mut best_sum: Option<Q> = None;
            for (k, lv) in &l_min {
                if let Some(rv) = r_min.get(k) {
                    let s = lv.add(rv);
                    let take = match &best_sum {
                        Some(cur) => q_lt(&s, cur),
                        None => true,
                    };
                    if take {
                        best_sum = Some(s);
                    }
                }
            }
            let common_min = match best_sum {
                Some(s) => s,
                None => return Ok(None), // Empty common support proves `Gamma = empty`!
            };
            let h = common_min.over(Sign::Pos, &two_pos);

            let mut deltas: BTreeMap<Vec<usize>, Q> = BTreeMap::new();
            for (k, lv) in &l_min {
                if let Some(rv) = r_min.get(k) {
                    // Subtract delta from `a` and add delta to `b` -> `lv - delta = rv + delta = (lv + rv)/2`.
                    let delta = lv.sub(rv).over(Sign::Pos, &two_pos);
                    if !delta.is_zero() {
                        deltas.insert(k.clone(), delta);
                    }
                } else {
                    // Only `a` admits `k`: shift `a` up to `h` -> `lv - delta = h` => `delta = lv - h`.
                    let delta = lv.sub(&h);
                    if !delta.is_zero() {
                        deltas.insert(k.clone(), delta);
                    }
                }
            }
            for (k, rv) in &r_min {
                if !l_min.contains_key(k) {
                    // Only `b` admits `k`: shift `b` up to `h` -> `rv + delta = h` => `delta = h - rv`.
                    let delta = h.sub(rv);
                    if !delta.is_zero() {
                        deltas.insert(k.clone(), delta);
                    }
                }
            }

            if !deltas.is_empty() {
                let mut i2: usize = 0;
                while i2 < ca.allowed_tuples.len() {
                    let key = project_tuple(&ca.vars, &ca.allowed_tuples[i2], sep);
                    if let Some(d) = deltas.get(&key) {
                        reparam[*ca_idx][i2] = reparam[*ca_idx][i2].sub(d);
                    }
                    i2 += 1;
                }
                let mut j2: usize = 0;
                while j2 < cb.allowed_tuples.len() {
                    let key = project_tuple(&cb.vars, &cb.allowed_tuples[j2], sep);
                    if let Some(d) = deltas.get(&key) {
                        reparam[*cb_idx][j2] = reparam[*cb_idx][j2].add(d);
                    }
                    j2 += 1;
                }
                messages.push(SeparatorMessage {
                    from_clique: *ca_idx,
                    to_clique: *cb_idx,
                    sep_vars: sep.clone(),
                    values: deltas,
                });
            }
        }
        r_idx += 1;
    }

    let verified_lb = evaluate_separator_lower_bound(graph, clique_costs, &messages)?;
    Ok(Some((messages, verified_lb)))
}

// =================================================================================================
// Part B — Canonical Closed `PiecewiseAffinePayoff` Algebra Over ALL `S in Q_{>= 0}`
//          (ZERO closed instrument taxonomy! Calls, puts, verticals, boxes, collars, butterflies,
//           Kalshi scalar bands, binaries, digital ranges, and ANY portfolio linear combination
//           live in ONE universal algebraic representation!)
// =================================================================================================

/// Exact call vertical payoff `M * (max(0, S - K_lo) - max(0, S - K_hi))` (`Query.lean` §6.3).
pub fn call_vertical_payoff(multiplier: &Q, k_lo: &Q, k_hi: &Q, spot: &Q) -> Q {
    let leg_lo = Q::zero().max(&spot.sub(k_lo));
    let leg_hi = Q::zero().max(&spot.sub(k_hi));
    multiplier.mul(&leg_lo.sub(&leg_hi))
}

/// Exact put vertical payoff `M * (max(0, K_hi - S) - max(0, K_lo - S))` (`Query.lean` §6.3).
pub fn put_vertical_payoff(multiplier: &Q, k_lo: &Q, k_hi: &Q, spot: &Q) -> Q {
    let leg_hi = Q::zero().max(&k_hi.sub(spot));
    let leg_lo = Q::zero().max(&k_lo.sub(spot));
    multiplier.mul(&leg_hi.sub(&leg_lo))
}

/// Side limit at a breakpoint `K` (faithful for jump discontinuities).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KnotSide {
    LeftLimit,
    AtPoint,
    RightLimit,
}

/// One canonical affine piece starting at breakpoint `start_knot`:
/// - At `S == start_knot`: exact value is `at_knot`;
/// - For `S in (start_knot, next_knot)` (or `(start_knot, +infty)` on the last piece):
///   `payoff(S) = right_limit + slope * (S - start_knot)`.
#[derive(Clone, PartialEq, Eq)]
pub struct AffinePiece {
    pub start_knot: Q,
    pub at_knot: Q,
    pub right_limit: Q,
    pub slope: Q,
}

/// **Universal Canonical Piecewise-Affine Payoff Over `Q_{>= 0}` OR ALL of `Q`:**
/// Represents ANY single-underlying payoff (option, vertical, box, butterfly, collar, scalar band,
/// binary digital, range contract, future, perpetual, swap, CPI/GDP/temperature/spread contract,
/// or ANY linear combination thereof) in ONE closed algebraic type — zero closed-enum taxonomy!
#[derive(Clone, PartialEq, Eq)]
pub struct PiecewiseAffinePayoff {
    /// Domain of the underlying: `NonNegative` (`Q_{>= 0}`) or `FullLine` (all of `Q`, allowing
    /// negative knots and left-tail rays).
    domain: exact::certificate::UnderlyingDomain,
    left_tail_slope: Option<Q>,
    left_limit_at_first_knot: Option<Q>,
    /// Strictly increasing non-empty list of pieces (`pieces[0].start_knot == 0` iff `NonNegative`).
    pieces: Vec<AffinePiece>,
}

impl PiecewiseAffinePayoff {
    pub fn from_pieces(mut pieces: Vec<AffinePiece>) -> Result<Self, ProposerError> {
        if pieces.is_empty() {
            return Err(ProposerError::InvalidInput(
                "PiecewiseAffinePayoff requires at least one piece starting at 0".to_owned(),
            ));
        }
        pieces.sort_by(|a, b| q_cmp(&a.start_knot, &b.start_knot));
        if !pieces[0].start_knot.is_zero() {
            return Err(ProposerError::InvalidInput(
                "first AffinePiece must start at 0 on Q_{>= 0}; use from_full_line_pieces for Q"
                    .to_owned(),
            ));
        }
        let mut i: usize = 1;
        while i < pieces.len() {
            if !q_lt(&pieces[i - 1].start_knot, &pieces[i].start_knot) {
                return Err(ProposerError::InvalidInput(
                    "AffinePiece knots must be strictly increasing".to_owned(),
                ));
            }
            i += 1;
        }
        Ok(PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::NonNegative,
            left_tail_slope: None,
            left_limit_at_first_knot: None,
            pieces,
        })
    }

    /// Construct a piecewise-affine payoff over the ENTIRE real/rational line `Q` (supporting
    /// negative strikes/knots and negative underlyings such as CPI, GDP, temperatures, spreads,
    /// futures, and perpetuals).
    pub fn from_full_line_pieces(
        mut pieces: Vec<AffinePiece>,
        left_tail_slope: Q,
        left_limit_at_first_knot: Q,
    ) -> Result<Self, ProposerError> {
        if pieces.is_empty() {
            return Err(ProposerError::InvalidInput(
                "PiecewiseAffinePayoff requires at least one piece".to_owned(),
            ));
        }
        pieces.sort_by(|a, b| q_cmp(&a.start_knot, &b.start_knot));
        let mut i: usize = 1;
        while i < pieces.len() {
            if !q_lt(&pieces[i - 1].start_knot, &pieces[i].start_knot) {
                return Err(ProposerError::InvalidInput(
                    "AffinePiece knots must be strictly increasing".to_owned(),
                ));
            }
            i += 1;
        }
        Ok(PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::FullLine,
            left_tail_slope: Some(left_tail_slope),
            left_limit_at_first_knot: Some(left_limit_at_first_knot),
            pieces,
        })
    }

    pub fn domain(&self) -> exact::certificate::UnderlyingDomain {
        self.domain
    }

    pub fn pieces(&self) -> &[AffinePiece] {
        &self.pieces
    }

    pub fn constant(payout: Q) -> Self {
        PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::NonNegative,
            left_tail_slope: None,
            left_limit_at_first_knot: None,
            pieces: vec![AffinePiece {
                start_knot: Q::zero(),
                at_knot: payout.clone(),
                right_limit: payout,
                slope: Q::zero(),
            }],
        }
    }

    pub fn forward(strike: Q, multiplier: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&strike) {
            return Err(ProposerError::InvalidInput(
                "strike must be non-negative on Q_{>= 0}; use forward_full_line for Q".to_owned(),
            ));
        }
        let v0 = multiplier.mul(&strike.neg());
        Ok(PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::NonNegative,
            left_tail_slope: None,
            left_limit_at_first_knot: None,
            pieces: vec![AffinePiece {
                start_knot: Q::zero(),
                at_knot: v0.clone(),
                right_limit: v0,
                slope: multiplier,
            }],
        })
    }

    /// Linear forward / future / perp payoff `multiplier * (S - strike)` over ALL `S in Q`.
    pub fn forward_full_line(strike: Q, multiplier: Q) -> Self {
        PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::FullLine,
            left_tail_slope: Some(multiplier.clone()),
            left_limit_at_first_knot: Some(Q::zero()),
            pieces: vec![AffinePiece {
                start_knot: strike,
                at_knot: Q::zero(),
                right_limit: Q::zero(),
                slope: multiplier,
            }],
        }
    }

    pub fn call(strike: Q, multiplier: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&strike) {
            return Err(ProposerError::InvalidInput(
                "strike must be non-negative".to_owned(),
            ));
        }
        if strike.is_zero() {
            return Ok(PiecewiseAffinePayoff {
                domain: exact::certificate::UnderlyingDomain::NonNegative,
                left_tail_slope: None,
                left_limit_at_first_knot: None,
                pieces: vec![AffinePiece {
                    start_knot: Q::zero(),
                    at_knot: Q::zero(),
                    right_limit: Q::zero(),
                    slope: multiplier,
                }],
            });
        }
        Ok(PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::NonNegative,
            left_tail_slope: None,
            left_limit_at_first_knot: None,
            pieces: vec![
                AffinePiece {
                    start_knot: Q::zero(),
                    at_knot: Q::zero(),
                    right_limit: Q::zero(),
                    slope: Q::zero(),
                },
                AffinePiece {
                    start_knot: strike,
                    at_knot: Q::zero(),
                    right_limit: Q::zero(),
                    slope: multiplier,
                },
            ],
        })
    }

    pub fn put(strike: Q, multiplier: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&strike) {
            return Err(ProposerError::InvalidInput(
                "strike must be non-negative".to_owned(),
            ));
        }
        if strike.is_zero() {
            return Ok(PiecewiseAffinePayoff::constant(Q::zero()));
        }
        let v0 = multiplier.mul(&strike);
        Ok(PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::NonNegative,
            left_tail_slope: None,
            left_limit_at_first_knot: None,
            pieces: vec![
                AffinePiece {
                    start_knot: Q::zero(),
                    at_knot: v0.clone(),
                    right_limit: v0,
                    slope: multiplier.neg(),
                },
                AffinePiece {
                    start_knot: strike,
                    at_knot: Q::zero(),
                    right_limit: Q::zero(),
                    slope: Q::zero(),
                },
            ],
        })
    }

    /// Call vertical `M * (max(0, S - k_lo) - max(0, S - k_hi))` directly via algebra `call(k_lo) - call(k_hi)`.
    pub fn call_vertical(k_lo: Q, k_hi: Q, multiplier: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&k_lo) || !q_le(&k_lo, &k_hi) || !q_is_nonneg(&multiplier) {
            return Err(ProposerError::InvalidInput(
                "call_vertical requires 0 <= k_lo <= k_hi and multiplier >= 0".to_owned(),
            ));
        }
        let lo = PiecewiseAffinePayoff::call(k_lo, multiplier.clone())?;
        let hi = PiecewiseAffinePayoff::call(k_hi, multiplier)?;
        Ok(lo.add(&hi.scale(&Q::one().neg())))
    }

    /// Put vertical `M * (max(0, k_hi - S) - max(0, k_lo - S))` directly via algebra `put(k_hi) - put(k_lo)`.
    pub fn put_vertical(k_lo: Q, k_hi: Q, multiplier: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&k_lo) || !q_le(&k_lo, &k_hi) || !q_is_nonneg(&multiplier) {
            return Err(ProposerError::InvalidInput(
                "put_vertical requires 0 <= k_lo <= k_hi and multiplier >= 0".to_owned(),
            ));
        }
        let hi = PiecewiseAffinePayoff::put(k_hi, multiplier.clone())?;
        let lo = PiecewiseAffinePayoff::put(k_lo, multiplier)?;
        Ok(hi.add(&lo.scale(&Q::one().neg())))
    }

    /// Scalar linear contract paying `0` for `S <= k_lo`, linear ramp to `max_payout` on `[k_lo, k_hi]`,
    /// and `max_payout` for `S >= k_hi` (exact model for exchange scalar contracts!).
    pub fn scalar_linear_band(k_lo: Q, k_hi: Q, max_payout: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&k_lo) || !q_lt(&k_lo, &k_hi) {
            return Err(ProposerError::InvalidInput(
                "scalar_linear_band requires 0 <= k_lo < k_hi".to_owned(),
            ));
        }
        let width = k_hi.sub(&k_lo);
        let slope = q_div(&max_payout, &width)?;
        PiecewiseAffinePayoff::call_vertical(k_lo, k_hi, slope)
    }

    /// Digital paying `payout` iff `S >= strike`, else `0`.
    pub fn digital_at_or_above(strike: Q, payout: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&strike) {
            return Err(ProposerError::InvalidInput(
                "strike must be non-negative".to_owned(),
            ));
        }
        if strike.is_zero() {
            return Ok(PiecewiseAffinePayoff::constant(payout));
        }
        Ok(PiecewiseAffinePayoff {
            domain: exact::certificate::UnderlyingDomain::NonNegative,
            left_tail_slope: None,
            left_limit_at_first_knot: None,
            pieces: vec![
                AffinePiece {
                    start_knot: Q::zero(),
                    at_knot: Q::zero(),
                    right_limit: Q::zero(),
                    slope: Q::zero(),
                },
                AffinePiece {
                    start_knot: strike,
                    at_knot: payout.clone(),
                    right_limit: payout,
                    slope: Q::zero(),
                },
            ],
        })
    }

    /// Digital paying `payout` iff `k_lo <= S < k_hi`, else `0`.
    pub fn digital_range(k_lo: Q, k_hi: Q, payout: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&k_lo) || !q_lt(&k_lo, &k_hi) {
            return Err(ProposerError::InvalidInput(
                "digital_range requires 0 <= k_lo < k_hi".to_owned(),
            ));
        }
        let lo = PiecewiseAffinePayoff::digital_at_or_above(k_lo, payout.clone())?;
        let hi = PiecewiseAffinePayoff::digital_at_or_above(k_hi, payout)?;
        Ok(lo.add(&hi.scale(&Q::one().neg())))
    }

    /// Exact right-tail slope `lim_{S -> +infty} payoff'(S)`.
    /// Invariant: `self.pieces` is non-empty by construction.
    pub fn tail_slope(&self) -> Q {
        self.pieces[self.pieces.len() - 1].slope.clone()
    }

    /// Exact payoff at `(spot, side)` over the payoff's full domain (`Q_{>= 0}` or all of `Q`).
    pub fn eval_at(&self, spot: &Q, side: KnotSide) -> Q {
        if q_lt(spot, &self.pieces[0].start_knot) {
            if let (Some(ls), Some(ll0)) = (&self.left_tail_slope, &self.left_limit_at_first_knot) {
                return ll0.add(&ls.mul(&spot.sub(&self.pieces[0].start_knot)));
            }
        }
        // Find rightmost piece with `start_knot <= spot`.
        let mut idx: usize = 0;
        let mut i: usize = 1;
        while i < self.pieces.len() {
            if q_le(&self.pieces[i].start_knot, spot) {
                idx = i;
            } else {
                break;
            }
            i += 1;
        }
        let p = &self.pieces[idx];
        if *spot == p.start_knot {
            match side {
                KnotSide::AtPoint => p.at_knot.clone(),
                KnotSide::RightLimit => p.right_limit.clone(),
                KnotSide::LeftLimit => {
                    if idx == 0 {
                        match &self.left_limit_at_first_knot {
                            Some(ll0) => ll0.clone(),
                            None => p.at_knot.clone(),
                        }
                    } else {
                        let prev = &self.pieces[idx - 1];
                        prev.right_limit
                            .add(&prev.slope.mul(&spot.sub(&prev.start_knot)))
                    }
                }
            }
        } else {
            p.right_limit.add(&p.slope.mul(&spot.sub(&p.start_knot)))
        }
    }

    /// Scale payoff pointwise by exact rational `factor`.
    pub fn scale(&self, factor: &Q) -> Self {
        let mut out = Vec::with_capacity(self.pieces.len());
        for p in &self.pieces {
            out.push(AffinePiece {
                start_knot: p.start_knot.clone(),
                at_knot: p.at_knot.mul(factor),
                right_limit: p.right_limit.mul(factor),
                slope: p.slope.mul(factor),
            });
        }
        PiecewiseAffinePayoff {
            domain: self.domain,
            left_tail_slope: self.left_tail_slope.as_ref().map(|s| s.mul(factor)),
            left_limit_at_first_knot: self
                .left_limit_at_first_knot
                .as_ref()
                .map(|v| v.mul(factor)),
            pieces: out,
        }
    }

    /// Closed exact pointwise sum `self + other` over the union of breakpoints!
    pub fn add(&self, other: &Self) -> Self {
        let mut knots: Vec<Q> = Vec::with_capacity(self.pieces.len() + other.pieces.len());
        for p in &self.pieces {
            knots.push(p.start_knot.clone());
        }
        for p in &other.pieces {
            knots.push(p.start_knot.clone());
        }
        knots.sort_by(q_cmp);
        knots.dedup();

        let is_full_line = matches!(
            (self.domain, other.domain),
            (exact::certificate::UnderlyingDomain::FullLine, _)
                | (_, exact::certificate::UnderlyingDomain::FullLine)
        );
        let (domain, left_tail_slope, left_limit_at_first_knot) = if is_full_line {
            let ls_self = match &self.left_tail_slope {
                Some(v) => v.clone(),
                None => Q::zero(),
            };
            let ls_other = match &other.left_tail_slope {
                Some(v) => v.clone(),
                None => Q::zero(),
            };
            let ls = ls_self.add(&ls_other);
            let k0 = &knots[0];
            let ll0 = self
                .eval_at(k0, KnotSide::LeftLimit)
                .add(&other.eval_at(k0, KnotSide::LeftLimit));
            (
                exact::certificate::UnderlyingDomain::FullLine,
                Some(ls),
                Some(ll0),
            )
        } else {
            (
                exact::certificate::UnderlyingDomain::NonNegative,
                None,
                None,
            )
        };

        let mut out: Vec<AffinePiece> = Vec::with_capacity(knots.len());
        for k in knots {
            let at_knot = self
                .eval_at(&k, KnotSide::AtPoint)
                .add(&other.eval_at(&k, KnotSide::AtPoint));
            let right_limit = self
                .eval_at(&k, KnotSide::RightLimit)
                .add(&other.eval_at(&k, KnotSide::RightLimit));
            // Active slope strictly to the right of `k`.
            let s1 = self.slope_right_of(&k);
            let s2 = other.slope_right_of(&k);
            out.push(AffinePiece {
                start_knot: k,
                at_knot,
                right_limit,
                slope: s1.add(&s2),
            });
        }
        PiecewiseAffinePayoff {
            domain,
            left_tail_slope,
            left_limit_at_first_knot,
            pieces: out,
        }
    }

    fn slope_right_of(&self, spot: &Q) -> Q {
        if q_lt(spot, &self.pieces[0].start_knot) {
            if let Some(ls) = &self.left_tail_slope {
                return ls.clone();
            }
        }
        let mut idx: usize = 0;
        let mut i: usize = 1;
        while i < self.pieces.len() {
            if q_le(&self.pieces[i].start_knot, spot) {
                idx = i;
            } else {
                break;
            }
            i += 1;
        }
        self.pieces[idx].slope.clone()
    }

    /// **Exact global infimum verdict over ALL uncountably many `S` in `self.domain`:**
    /// Delegates directly to `#![no_std]` `exact::certificate::check_piecewise_infimum_on_domain`,
    /// preserving exact `Verdict::Established`, `Verdict::Refuted(LeftTailRay | RightTailRay, ...)`,
    /// or `Verdict::Rejected`.
    pub fn exact_infimum_verdict(&self) -> exact::certificate::Verdict<Q> {
        let cert_pieces: Vec<exact::certificate::CertAffinePiece> = self
            .pieces
            .iter()
            .map(|p| exact::certificate::CertAffinePiece {
                start_knot: p.start_knot.clone(),
                at_knot: p.at_knot.clone(),
                right_limit: p.right_limit.clone(),
                slope: p.slope.clone(),
            })
            .collect();
        let ls = match &self.left_tail_slope {
            Some(v) => exact::opt::Opt::Some { value: v.clone() },
            None => exact::opt::Opt::None,
        };
        let ll0 = match &self.left_limit_at_first_knot {
            Some(v) => exact::opt::Opt::Some { value: v.clone() },
            None => exact::opt::Opt::None,
        };
        exact::certificate::check_piecewise_infimum_on_domain(self.domain, &ls, &ll0, &cert_pieces)
    }

    /// **Exact global infimum over ALL uncountably many `S in Q_{>= 0}`:**
    /// Delegates directly to `#![no_std]` `exact::certificate::check_piecewise_infimum`.
    /// Returns `None` iff `tail_slope < 0` (unbounded below as `S -> +infty`).
    pub fn exact_infimum_over_nonneg_q(&self) -> Option<Q> {
        match self.exact_infimum_verdict() {
            exact::certificate::Verdict::Established { checked } => Some(checked),
            exact::certificate::Verdict::Refuted { .. }
            | exact::certificate::Verdict::Rejected { .. } => None,
        }
    }
}

/// Canonical finite quotient of `S in Q_{>= 0}` or `S in Q` for ANY family of `PiecewiseAffinePayoff`s.
#[derive(Clone, PartialEq, Eq)]
pub struct PiecewiseQuotient {
    pub domain: exact::certificate::UnderlyingDomain,
    pub knot_labels: Vec<(Q, KnotSide)>,
    pub world_payoffs: Vec<Vec<Q>>,
    pub tail_slope: Vec<Q>,
    /// Left-tail slopes as `S -> -infty` (empty when `domain == NonNegative`).
    pub left_tail_slope: Vec<Q>,
}

/// Compile the exact canonical knot quotient of `instruments` over their union domain
/// (`Q_{>= 0}` if all are `NonNegative`, or all of `Q` if any is `FullLine`).
pub fn compile_knot_worlds(
    instruments: &[PiecewiseAffinePayoff],
) -> Result<PiecewiseQuotient, ProposerError> {
    if instruments.is_empty() {
        return Err(ProposerError::InvalidInput(
            "at least one instrument required".to_owned(),
        ));
    }
    let is_full_line = instruments
        .iter()
        .any(|inst| matches!(inst.domain, exact::certificate::UnderlyingDomain::FullLine));
    let domain = if is_full_line {
        exact::certificate::UnderlyingDomain::FullLine
    } else {
        exact::certificate::UnderlyingDomain::NonNegative
    };
    let mut knots: Vec<Q> = if is_full_line {
        Vec::new()
    } else {
        vec![Q::zero()]
    };
    for inst in instruments {
        for piece in inst.pieces() {
            knots.push(piece.start_knot.clone());
        }
    }
    knots.sort_by(q_cmp);
    knots.dedup();

    let mut knot_labels: Vec<(Q, KnotSide)> = Vec::new();
    for k in knots {
        let has_left = is_full_line || k.is_positive();
        let mut has_jump = false;
        for inst in instruments {
            let at = inst.eval_at(&k, KnotSide::AtPoint);
            let right = inst.eval_at(&k, KnotSide::RightLimit);
            let left = inst.eval_at(&k, KnotSide::LeftLimit);
            if at != right || (has_left && at != left) {
                has_jump = true;
                break;
            }
        }
        if has_jump {
            if has_left {
                knot_labels.push((k.clone(), KnotSide::LeftLimit));
            }
            knot_labels.push((k.clone(), KnotSide::AtPoint));
            knot_labels.push((k, KnotSide::RightLimit));
        } else {
            knot_labels.push((k, KnotSide::AtPoint));
        }
    }

    let mut world_payoffs: Vec<Vec<Q>> = Vec::with_capacity(knot_labels.len());
    for (spot, side) in &knot_labels {
        let mut row = Vec::with_capacity(instruments.len());
        for inst in instruments {
            row.push(inst.eval_at(spot, *side));
        }
        world_payoffs.push(row);
    }

    let tail_slope: Vec<Q> = instruments
        .iter()
        .map(PiecewiseAffinePayoff::tail_slope)
        .collect();
    let left_tail_slope: Vec<Q> = if is_full_line {
        instruments
            .iter()
            .map(|inst| match &inst.left_tail_slope {
                Some(v) => v.clone(),
                None => Q::zero(),
            })
            .collect()
    } else {
        Vec::new()
    };
    Ok(PiecewiseQuotient {
        domain,
        knot_labels,
        world_payoffs,
        tail_slope,
        left_tail_slope,
    })
}

/// **Exact continuous-spot static arbitrage certification over ALL `S in Q_{>= 0}` or `S in Q`:**
/// Compiles arbitrary `PiecewiseAffinePayoff` claims into their exact knot + tail-slope quotient
/// (including both `S -> +infty` and, on `FullLine`, `S -> -infty` rays), solves the exact
/// finite-depth `Tier1Bracket`, AND cross-verifies the resulting portfolio sum directly via
/// `#![no_std]` `exact::certificate::check_piecewise_infimum_on_domain`!
pub fn propose_piecewise_replication_bracket(
    instruments: &[PiecewiseAffinePayoff],
    books: &[InstrumentBook],
) -> Result<(PiecewiseQuotient, Tier1Bracket), ProposerError> {
    if instruments.len() != books.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: instruments.len(),
            actual: books.len(),
        });
    }
    let quotient = compile_knot_worlds(instruments)?;
    let mut tail_constraints: Vec<Vec<Q>> = Vec::new();
    if quotient.tail_slope.iter().any(|s| !s.is_zero()) {
        tail_constraints.push(quotient.tail_slope.clone());
    }
    // For `FullLine`, `S -> -infty` requires `sum_i w_i * left_tail_slope_i <= 0`, i.e.
    // `sum_i w_i * (-left_tail_slope_i) >= 0`.
    if quotient.left_tail_slope.iter().any(|s| !s.is_zero()) {
        tail_constraints.push(quotient.left_tail_slope.iter().map(Q::neg).collect());
    }
    let bracket = solve_tier1_bracket(books, &quotient.world_payoffs, &tail_constraints, None)?;

    // Independent algebraic cross-check across ALL uncountably many `S` in `quotient.domain`
    // directly inside `#![no_std]` `exact::certificate::check_piecewise_infimum_on_domain`!
    let mut combined = match quotient.domain {
        exact::certificate::UnderlyingDomain::NonNegative => {
            PiecewiseAffinePayoff::constant(Q::zero())
        }
        exact::certificate::UnderlyingDomain::FullLine => {
            PiecewiseAffinePayoff::from_full_line_pieces(
                vec![AffinePiece {
                    start_knot: Q::zero(),
                    at_knot: Q::zero(),
                    right_limit: Q::zero(),
                    slope: Q::zero(),
                }],
                Q::zero(),
                Q::zero(),
            )?
        }
    };
    let mut i: usize = 0;
    while i < instruments.len() {
        if !bracket.primal.weights[i].is_zero() {
            combined = combined.add(&instruments[i].scale(&bracket.primal.weights[i]));
        }
        i += 1;
    }
    let inf_ok = match combined.exact_infimum_verdict() {
        exact::certificate::Verdict::Established { checked } => {
            q_le(&bracket.primal.worst_world_payoff, &checked)
        }
        exact::certificate::Verdict::Refuted { .. }
        | exact::certificate::Verdict::Rejected { .. } => false,
    };
    if !inf_ok {
        return Err(ProposerError::VerificationFailed(
            "portfolio failed exact algebraic infimum check over its underlying domain".to_owned(),
        ));
    }
    Ok((quotient, bracket))
}

// =================================================================================================
// Part C — Pillar 7 Exact Variable-Quantity Top-k / CVaR L2 Sub-Basket Superhedging LP
//          (`CoverableSubBasketPolicy.lean::topk_cvar_strong_duality_exact`)
// =================================================================================================

/// Self-witnessing exact solution to Pillar 7's variable-quantity Top-k / CVaR L2 sub-basket LP:
/// `max_{q >= 0} sum_i B_i(q_i) - min_{t >= 0, u_i >= 0, q_i <= t + u_i} (k * t + sum_i u_i)`.
#[derive(Clone, PartialEq, Eq)]
pub struct TopKCvarSubBasketSolution {
    /// Optimal short quantities `q_i >= 0` per market leg.
    pub short_quantities: Vec<Q>,
    /// Optimal CVaR threshold `t >= 0` and excesses `u_i >= 0`.
    pub cvar_threshold_t: Q,
    pub cvar_excess_u: Vec<Q>,
    /// Total net proceeds collected from hitting L2 bids (after per-contract fees).
    pub bid_proceeds: Q,
    /// Exact worst-case settlement liability `max_{y in [0,1]^n, sum y_i <= k} sum q_i y_i`.
    pub max_settlement_liability: Q,
    /// Certified worst-case surplus `bid_proceeds - max_settlement_liability`.
    pub certified_surplus: Q,
    /// Peak collateral lockup `max_settlement_liability - bid_proceeds` (or gross `sum q_i (1 - b_i)`).
    pub gross_collateral_used: Q,
}

/// **Pillar 7 Variable-Quantity Top-k / CVaR L2 Sub-Basket LP (`topk_cvar_strong_duality_exact`):**
/// Walks multi-tier fractional L2 bid ladders on `books` under worst-case `k`-of-`n` settlement cap
/// `cap_k >= 0` and optional gross short-collateral budget `max_collateral_budget` (where selling
/// `x` at effective receipt `r` locks `x * (1 - r)` of collateral, or `0` if `r >= 1`).
pub fn solve_topk_cvar_subbasket(
    books: &[InstrumentBook],
    cap_k: &Q,
    max_collateral_budget: Option<&Q>,
) -> Result<TopKCvarSubBasketSolution, ProposerError> {
    let n = books.len();
    if n == 0 || !q_is_nonneg(cap_k) {
        return Err(ProposerError::InvalidInput(
            "Top-k sub-basket requires >= 1 book and cap_k >= 0".to_owned(),
        ));
    }
    if let Some(bud) = max_collateral_budget {
        if !q_is_nonneg(bud) {
            return Err(ProposerError::InvalidInput(
                "max_collateral_budget must be non-negative".to_owned(),
            ));
        }
    }

    let mut bid_vars: Vec<(usize, Q, Q, Q)> = Vec::new(); // (inst, qty, receipt, unit_collateral)
    let mut i: usize = 0;
    while i < n {
        for lvl in &books[i].bids {
            if lvl.qty.is_positive() {
                let rec = lvl.effective_sell_receipt();
                let unit_coll = Q::zero().max(&Q::one().sub(&rec));
                bid_vars.push((i, lvl.qty.clone(), rec, unit_coll));
            }
        }
        i += 1;
    }
    let m_bid = bid_vars.len();

    // Columns:
    //   0 .. m_bid                      : x_l (bid fills)
    //   m_bid .. 2*m_bid                : s_l (bid cap slacks: x_l + s_l = qty_l)
    //   t_col = 2*m_bid                 : t >= 0 (CVaR threshold)
    //   u_start .. u_start + n          : u_i >= 0 (CVaR excesses)
    //   w_start .. w_start + n          : w_i >= 0 (slacks for sum_{l in i} x_l - t - u_i + w_i = 0)
    //   optional b_slack_col            : budget slack if max_collateral_budget is Some
    let s_start = m_bid;
    let t_col = s_start + m_bid;
    let u_start = t_col + 1;
    let w_start = u_start + n;
    let has_budget = max_collateral_budget.is_some();
    let total_cols = w_start + n + if has_budget { 1 } else { 0 };
    let total_rows = m_bid + n + if has_budget { 1 } else { 0 };

    let mut a: Vec<Vec<Q>> = Vec::with_capacity(total_rows);
    let mut b: Vec<Q> = Vec::with_capacity(total_rows);

    let mut l: usize = 0;
    while l < m_bid {
        let mut row = vec![Q::zero(); total_cols];
        row[l] = Q::one();
        row[s_start + l] = Q::one();
        a.push(row);
        b.push(bid_vars[l].1.clone());
        l += 1;
    }
    let mut inst: usize = 0;
    while inst < n {
        let mut row = vec![Q::zero(); total_cols];
        let mut l2: usize = 0;
        while l2 < m_bid {
            if bid_vars[l2].0 == inst {
                row[l2] = Q::one();
            }
            l2 += 1;
        }
        row[t_col] = Q::one().neg();
        row[u_start + inst] = Q::one().neg();
        row[w_start + inst] = Q::one();
        a.push(row);
        b.push(Q::zero());
        inst += 1;
    }
    if let Some(bud) = max_collateral_budget {
        let mut row = vec![Q::zero(); total_cols];
        let mut l3: usize = 0;
        while l3 < m_bid {
            row[l3] = bid_vars[l3].3.clone();
            l3 += 1;
        }
        row[w_start + n] = Q::one();
        a.push(row);
        b.push(bud.clone());
    }

    // Objective (minimize): `-sum_l r_l x_l + cap_k * t + sum_i u_i`.
    let mut c = vec![Q::zero(); total_cols];
    let mut l4: usize = 0;
    while l4 < m_bid {
        c[l4] = bid_vars[l4].2.neg();
        l4 += 1;
    }
    c[t_col] = cap_k.clone();
    let mut inst2: usize = 0;
    while inst2 < n {
        c[u_start + inst2] = Q::one();
        inst2 += 1;
    }

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let primal = match sol {
        LpSolution::Optimal {
            primal,
            dual: _,
            objective: _,
            basis: _,
            pivots: _,
        } => primal,
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "Top-k CVaR sub-basket LP must be feasible (0) and bounded".to_owned(),
            ));
        }
    };

    let mut short_quantities = vec![Q::zero(); n];
    let mut bid_proceeds = Q::zero();
    let mut gross_collateral_used = Q::zero();
    let mut l5: usize = 0;
    while l5 < m_bid {
        let x = &primal[l5];
        if x.is_positive() {
            short_quantities[bid_vars[l5].0] = short_quantities[bid_vars[l5].0].add(x);
            bid_proceeds = bid_proceeds.add(&x.mul(&bid_vars[l5].2));
            gross_collateral_used = gross_collateral_used.add(&x.mul(&bid_vars[l5].3));
        }
        l5 += 1;
    }
    // Account for non-convex `flat_ticket_fee` on every touched instrument (`short_quantities[i] > 0`).
    let mut ticket_fees = Q::zero();
    let mut k_f: usize = 0;
    while k_f < n {
        if short_quantities[k_f].is_positive() {
            ticket_fees = ticket_fees.add(&books[k_f].flat_ticket_fee);
        }
        k_f += 1;
    }
    bid_proceeds = bid_proceeds.sub(&ticket_fees);
    gross_collateral_used = gross_collateral_used.add(&ticket_fees);
    let mut cvar_threshold_t = primal[t_col].clone();
    let mut cvar_excess_u = primal[u_start..u_start + n].to_vec();
    let mut max_settlement_liability = cap_k.mul(&cvar_threshold_t).add(&q_sum(&cvar_excess_u));
    let mut certified_surplus = bid_proceeds.sub(&max_settlement_liability);
    let budget_breached = match max_collateral_budget {
        Some(bud) => !matches!(
            exact::certificate::check_pool_funding(
                &[exact::certificate::CertPoolBalance {
                    pool_id: 0,
                    cash: bud.clone(),
                    existing_encumbrance: Q::zero(),
                }],
                &[exact::certificate::CertPoolEntry {
                    pool_id: 0,
                    amount: gross_collateral_used.clone(),
                }],
                &[],
            ),
            exact::certificate::Verdict::Established { .. }
        ),
        None => false,
    };
    if certified_surplus.is_negative() || budget_breached {
        short_quantities = vec![Q::zero(); n];
        bid_proceeds = Q::zero();
        gross_collateral_used = Q::zero();
        cvar_threshold_t = Q::zero();
        cvar_excess_u = vec![Q::zero(); n];
        max_settlement_liability = Q::zero();
        certified_surplus = Q::zero();
    }

    Ok(TopKCvarSubBasketSolution {
        short_quantities,
        cvar_threshold_t,
        cvar_excess_u,
        bid_proceeds,
        max_settlement_liability,
        certified_surplus,
        gross_collateral_used,
    })
}

// =================================================================================================
// Part D — Pillar 9 Combinatorial Dealership Joint Acquisition-Packaging-Collateral LP,
//          Order-Polytope Bernstein-Handelman Positivstellensatz, Online Dual Mirror Descent,
//          & Pillar 9.2 Non-Convex `RandomSet`/`PBox` Choquet Short-Basket Valuation
// =================================================================================================

/// One acquirable parent instrument in Pillar 9's Joint Dealership Packing LP.
#[derive(Clone, PartialEq, Eq)]
pub struct DealershipParentSpec {
    /// Payoff vector `P_i(omega)` across all worlds `omega in Omega`.
    pub world_payoffs: Vec<Q>,
    /// Exact acquisition cash cost per unit `c_i >= 0`.
    pub unit_cost: Q,
    /// Maximum acquirable depth `y_bar_i >= 0`.
    pub max_qty: Q,
}

/// One deliverable customer claim (RFQ / combo / single) in Pillar 9's Joint Dealership Packing LP.
#[derive(Clone, PartialEq, Eq)]
pub struct DealershipClaimSpec {
    /// Liability vector `H_j(omega)` across all worlds `omega in Omega`.
    pub world_liabilities: Vec<Q>,
    /// Net sale proceeds per unit `p_j - f_j` (revenue net of fees).
    pub net_sale_price: Q,
    /// Gross collateral consumed per unit sold `beta_j >= 0` (e.g. `1 - p_j + f_j` under gross clearing).
    pub unit_collateral: Q,
    /// Maximum deliverable customer demand `q_j >= 0`.
    pub max_qty: Q,
}

/// Self-witnessing exact solution to Pillar 9's Joint Acquisition-Packaging-Collateral LP
/// (`CombinatorialDealership.lean::dealership_joint_acquisition_packaging_strong_duality`):
///
///   maximize    sum_j net_sale_price_j * x_j - sum_i unit_cost_i * y_i
///   subject to  forall omega:  sum_j x_j * H_j(omega) - sum_i y_i * P_i(omega) <= R_0(omega)
///               collateral:    sum_i c_i * y_i + sum_j beta_j * x_j <= B_0
///               bounds:        0 <= y_i <= y_bar_i,  0 <= x_j <= q_j
#[derive(Clone, PartialEq, Eq)]
pub struct DealershipPackingSolution {
    pub parent_buys: Vec<Q>,
    pub claim_sales: Vec<Q>,
    pub net_surplus: Q,
    /// Endogenous customer state-price measure `mu*(omega) >= 0` extracted directly from LP dual.
    pub state_prices_mu: Vec<Q>,
    /// Endogenous capital shadow price `lambda* >= 0` extracted directly from LP dual.
    pub capital_shadow_lambda: Q,
    /// Exact gross-collateral reservation ask per claim `j`:
    /// `(sum_w mu*(w) H_j(w) + lambda* * beta_j) / (1 + lambda*)` (or exact break-even net price).
    pub claim_reservation_prices: Vec<Q>,
}

pub fn solve_joint_dealership_packing_lp(
    existing_residual: &[Q],
    cash_budget_b0: &Q,
    parents: &[DealershipParentSpec],
    claims: &[DealershipClaimSpec],
) -> Result<DealershipPackingSolution, ProposerError> {
    let w_count = existing_residual.len();
    if w_count == 0 {
        return Err(ProposerError::EmptyWorldSet);
    }
    if !q_is_nonneg(cash_budget_b0) {
        return Err(ProposerError::InvalidInput(
            "cash_budget_b0 must be non-negative".to_owned(),
        ));
    }
    let m = parents.len();
    let n = claims.len();
    for p in parents {
        if p.world_payoffs.len() != w_count {
            return Err(ProposerError::DimensionMismatch {
                expected: w_count,
                actual: p.world_payoffs.len(),
            });
        }
        if !q_is_nonneg(&p.unit_cost) || !q_is_nonneg(&p.max_qty) {
            return Err(ProposerError::InvalidInput(
                "parent unit_cost and max_qty must be non-negative".to_owned(),
            ));
        }
    }
    for cl in claims {
        if cl.world_liabilities.len() != w_count {
            return Err(ProposerError::DimensionMismatch {
                expected: w_count,
                actual: cl.world_liabilities.len(),
            });
        }
        if !q_is_nonneg(&cl.unit_collateral) || !q_is_nonneg(&cl.max_qty) {
            return Err(ProposerError::InvalidInput(
                "claim unit_collateral and max_qty must be non-negative".to_owned(),
            ));
        }
    }

    // Columns:
    //   0 .. m                     : y_i (parent buys)
    //   m .. m + n                 : x_j (claim sales)
    //   cov_slack: .. + w_count    : s_omega >= 0 (world coverage slacks)
    //   coll_slack: + 1            : s_coll >= 0 (cash budget slack)
    //   y_cap_slack: .. + m        : uy_i >= 0
    //   x_cap_slack: .. + n        : ux_j >= 0
    let x_start = m;
    let cov_slack_start = x_start + n;
    let coll_slack_col = cov_slack_start + w_count;
    let y_cap_start = coll_slack_col + 1;
    let x_cap_start = y_cap_start + m;
    let total_cols = x_cap_start + n;
    let total_rows = w_count + 1 + m + n;

    let mut a: Vec<Vec<Q>> = Vec::with_capacity(total_rows);
    let mut b: Vec<Q> = Vec::with_capacity(total_rows);

    // 1. World coverage rows: -sum_i P_i(w) y_i + sum_j H_j(w) x_j + s_w = R_0(w).
    let mut w: usize = 0;
    while w < w_count {
        let mut row = vec![Q::zero(); total_cols];
        let mut i: usize = 0;
        while i < m {
            row[i] = parents[i].world_payoffs[w].neg();
            i += 1;
        }
        let mut j: usize = 0;
        while j < n {
            row[x_start + j] = claims[j].world_liabilities[w].clone();
            j += 1;
        }
        row[cov_slack_start + w] = Q::one();
        a.push(row);
        b.push(existing_residual[w].clone());
        w += 1;
    }

    // 2. Gross collateral budget row: sum_i c_i y_i + sum_j beta_j x_j + s_coll = B_0.
    let mut coll_row = vec![Q::zero(); total_cols];
    let mut i2: usize = 0;
    while i2 < m {
        coll_row[i2] = parents[i2].unit_cost.clone();
        i2 += 1;
    }
    let mut j2: usize = 0;
    while j2 < n {
        coll_row[x_start + j2] = claims[j2].unit_collateral.clone();
        j2 += 1;
    }
    coll_row[coll_slack_col] = Q::one();
    a.push(coll_row);
    b.push(cash_budget_b0.clone());

    // 3. Depth cap rows: y_i + uy_i = y_bar_i,  x_j + ux_j = q_j.
    let mut i3: usize = 0;
    while i3 < m {
        let mut row = vec![Q::zero(); total_cols];
        row[i3] = Q::one();
        row[y_cap_start + i3] = Q::one();
        a.push(row);
        b.push(parents[i3].max_qty.clone());
        i3 += 1;
    }
    let mut j3: usize = 0;
    while j3 < n {
        let mut row = vec![Q::zero(); total_cols];
        row[x_start + j3] = Q::one();
        row[x_cap_start + j3] = Q::one();
        a.push(row);
        b.push(claims[j3].max_qty.clone());
        j3 += 1;
    }

    // Objective (minimize): `sum_i c_i y_i - sum_j net_sale_price_j x_j`.
    let mut c = vec![Q::zero(); total_cols];
    let mut i4: usize = 0;
    while i4 < m {
        c[i4] = parents[i4].unit_cost.clone();
        i4 += 1;
    }
    let mut j4: usize = 0;
    while j4 < n {
        c[x_start + j4] = claims[j4].net_sale_price.neg();
        j4 += 1;
    }

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let (primal, dual, obj) = match sol {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            basis: _,
            pivots: _,
        } => (primal, dual, objective),
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "dealership packing LP failed feasibility/boundedness".to_owned(),
            ));
        }
    };

    let parent_buys = primal[0..m].to_vec();
    let claim_sales = primal[x_start..x_start + n].to_vec();
    let net_surplus = obj.neg();

    // Dual of `<=` rows under minimization is `<= 0`; negate to obtain `mu* >= 0, lambda* >= 0`.
    let mut state_prices_mu: Vec<Q> = Vec::with_capacity(w_count);
    let mut w2: usize = 0;
    while w2 < w_count {
        state_prices_mu.push(dual[w2].neg());
        w2 += 1;
    }
    let capital_shadow_lambda = dual[w_count].neg();

    let mut claim_reservation_prices: Vec<Q> = Vec::with_capacity(n);
    let mut j5: usize = 0;
    while j5 < n {
        let state_cost = q_dot(&state_prices_mu, &claims[j5].world_liabilities)?;
        let coll_tax = capital_shadow_lambda.mul(&claims[j5].unit_collateral);
        claim_reservation_prices.push(state_cost.add(&coll_tax));
        j5 += 1;
    }

    Ok(DealershipPackingSolution {
        parent_buys,
        claim_sales,
        net_surplus,
        state_prices_mu,
        capital_shadow_lambda,
        claim_reservation_prices,
    })
}

/// **Pillar 9 Order-Polytope Bernstein-Handelman Positivstellensatz Exact Sharp Bound
/// (`CombinatorialDealership.lean::order_polytope_handelman_exact_sharp_bound`):**
/// For any `r >= 1, s >= 1` and entailed poset chain `0 <= u_1..u_r <= t <= v_1..v_s <= 1`,
/// returns the exact sharp rational bound `r^r * s^s / (r + s)^(r + s)`
/// (`1/4` at `(1,1)`, `4/27` at `(2,1)`, `27/256` at `(3,1)` — 2x to 4.74x sharper than McCormick!).
pub fn order_polytope_handelman_bound(r: u64, s: u64) -> Result<Q, ProposerError> {
    if r == 0 || s == 0 {
        return Err(ProposerError::InvalidInput(
            "Handelman order-polytope bound requires r >= 1 and s >= 1".to_owned(),
        ));
    }
    let rs = match r.checked_add(s) {
        Some(v) => v,
        None => {
            return Err(ProposerError::InvalidInput(
                "r + s overflow in Handelman bound".to_owned(),
            ));
        }
    };
    let numer = q_pow_u64(&q_from_u64(r), r).mul(&q_pow_u64(&q_from_u64(s), s));
    let denom = q_pow_u64(&q_from_u64(rs), rs);
    q_div(&numer, &denom)
}

/// **Pillar 9 Online Dual Mirror Descent ("Best of Many Worlds", `projected_dual_mirror_descent_step_bound`):**
/// Exact projected dual update `theta_{t+1}[k] = max(0, theta_t[k] - eta * (rho_k - x_t * a_k))`
/// achieving `O(R G sqrt(T))` sublinear regret over any adversarial or stochastic arrival stream.
pub fn online_dual_mirror_descent_step(
    theta: &[Q],
    step_eta: &PosQ,
    target_rate_rho: &[Q],
    consumption_x_a: &[Q],
) -> Result<Vec<Q>, ProposerError> {
    let d = theta.len();
    if target_rate_rho.len() != d || consumption_x_a.len() != d {
        return Err(ProposerError::DimensionMismatch {
            expected: d,
            actual: target_rate_rho.len(),
        });
    }
    let eta_q = step_eta.to_q();
    let mut next = Vec::with_capacity(d);
    let mut k: usize = 0;
    while k < d {
        let subgrad = target_rate_rho[k].sub(&consumption_x_a[k]);
        let updated = theta[k].sub(&eta_q.mul(&subgrad));
        next.push(Q::zero().max(&updated));
        k += 1;
    }
    Ok(next)
}

/// One focal element `(sup_f, mass)` of a non-convex `s1-lab` `RandomSet` / `PBox`
/// (`PublicationSeam.lean::credal_pbox_settlement_short_basket_floor`).
#[derive(Clone, PartialEq, Eq)]
pub struct FocalCapElement {
    /// Upper settlement-sum cap `sup F_j >= 0` on this focal element.
    pub sup_cap: Q,
    /// Exact belief mass `m_j > 0` (`sum m_j = 1`).
    pub mass: Q,
}

/// Dual pre-collapse valuation of a short basket against a non-convex `RandomSet`/`PBox` (`Pillar 9.2`).
#[derive(Clone, PartialEq, Eq)]
pub struct PBoxShortBasketValuation {
    /// Global supremum cap `K_sup = sup_j sup F_j` (no premature `[1, 5] -> 1` collapse!).
    pub global_sup_cap: Q,
    /// Unconditional structural worst-case floor `P_net - K_sup * q_max`.
    pub unconditional_structural_floor: Q,
    /// Exact Choquet lower expected surplus `P_net - (sum_j m_j * sup F_j) * q_max`.
    pub choquet_lower_expected_surplus: Q,
}

pub fn evaluate_pbox_short_basket(
    net_proceeds: &Q,
    max_leg_short_qty: &Q,
    focal_elements: &[FocalCapElement],
) -> Result<PBoxShortBasketValuation, ProposerError> {
    if focal_elements.is_empty() {
        return Err(ProposerError::EmptyWorldSet);
    }
    if !q_is_nonneg(max_leg_short_qty) {
        return Err(ProposerError::InvalidInput(
            "max_leg_short_qty must be non-negative".to_owned(),
        ));
    }
    let mut masses: Vec<Q> = Vec::with_capacity(focal_elements.len());
    let mut focal_floors: Vec<Q> = Vec::with_capacity(focal_elements.len());
    let mut choquet_cap = Q::zero();
    for el in focal_elements {
        if !el.mass.is_positive() || !q_is_nonneg(&el.sup_cap) {
            return Err(ProposerError::InvalidInput(
                "focal element requires mass > 0 and sup_cap >= 0".to_owned(),
            ));
        }
        masses.push(el.mass.clone());
        focal_floors.push(net_proceeds.sub(&el.sup_cap.mul(max_leg_short_qty)));
        choquet_cap = choquet_cap.add(&el.mass.mul(&el.sup_cap));
    }
    // Verify focal mass distribution validity directly inside `#![no_std]` `exact::certificate`
    // via `check_grow_step` (unit constant e-variable verifies `masses >= 0` and `sum(masses) == 1`)!
    let ones = vec![Q::one(); masses.len()];
    let _ = crate::qmath::verdict_to_result(exact::certificate::check_grow_step(
        &[masses],
        &ones,
        &Q::zero(),
        0,
        &Q::one(),
        &Q::one(),
    ))?;
    // Certify unconditional structural floor over all focal elements directly through `#![no_std]`
    // `exact::certificate::check_multi_basis_payoff_infimum(DiscreteWorlds)`!
    let unconditional_structural_floor =
        crate::qmath::verdict_to_result(exact::certificate::check_multi_basis_payoff_infimum(&[
            exact::certificate::CertPayoffBasis::DiscreteWorlds {
                payoffs: focal_floors,
            },
        ]))?;
    let neg_caps: Vec<Q> = focal_elements.iter().map(|e| e.sup_cap.neg()).collect();
    let global_sup =
        crate::qmath::verdict_to_result(exact::certificate::check_multi_basis_payoff_infimum(&[
            exact::certificate::CertPayoffBasis::DiscreteWorlds { payoffs: neg_caps },
        ]))?
        .neg();
    let choquet_lower_expected_surplus = net_proceeds.sub(&choquet_cap.mul(max_leg_short_qty));
    Ok(PBoxShortBasketValuation {
        global_sup_cap: global_sup,
        unconditional_structural_floor,
        choquet_lower_expected_surplus,
    })
}

/// Exact helper building `PosMag::after(&Mag::from_u64(n - 1))` when `n > 0`.
pub fn pos_mag_nonzero(n: u64) -> Option<PosMag> {
    if n == 0 {
        None
    } else {
        Some(PosMag::after(&Mag::from_u64(n - 1)))
    }
}
