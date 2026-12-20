//! Reduced Ordered Multi-Valued Decision Diagram (ROMDD) for finite settlement relations
//! (`CONSTITUTION.md` §4.2, §10).
//!
//! Stores joint outcome sets (including independent per-claim `VoidRefund` closures) as a
//! canonical, hash-consed DAG over ordered claim coordinates `0..variables`, preventing the
//! exponential `2^N` row explosion (e.g. `11.53M` rows / `73.8 GB` on a 20-claim voidable event)
//! while preserving exact model counting, existential projection, factor conjunction, and
//! `O(|nodes|)` dynamic-programming worst-case payoff minimization over all admissible worlds.

use super::{Resolution, RuleBasisTag};
use exact::num::Q;
use std::collections::{BTreeMap, HashMap};

pub(super) type Symbol = usize;
pub(super) type Outcome = (Resolution, RuleBasisTag);

pub(super) const FALSE_NODE: u32 = 0;
pub(super) const TRUE_NODE: u32 = 1;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct MddNode {
    var: usize,
    /// Strictly sorted by `Symbol` with non-zero children (`child != FALSE_NODE`).
    edges: Vec<(Symbol, u32)>,
}

/// Canonical Reduced Ordered Multi-Valued Decision Diagram over `0..variables`.
/// Every path from `root` to `TRUE_NODE` visits levels in strictly increasing order `0..variables`
/// (a full tuple of claim outcomes), with identical subtrees merged in `unique`.
///
/// Independent per-claim `VoidRefund` closure is carried symbolically in `voidable` so that
/// high-treewidth multi-claim voidable factors (e.g. 80 paired voidable claims) never blow up
/// into exponential void-subset states while `minimize_linear`, `admits_resolutions`, `project`,
/// and `conjoin_factors` remain 100% mathematically exact in `O(|nodes|)`.
#[derive(Clone, PartialEq, Eq)]
pub struct WorldMdd {
    variables: usize,
    outcomes: Vec<Outcome>,
    outcome_ids: BTreeMap<Outcome, Symbol>,
    /// Index `0` = FALSE, `1` = TRUE, `2..` = internal nodes.
    nodes: Vec<MddNode>,
    unique: HashMap<MddNode, u32>,
    root: u32,
    /// Per-variable independent `VoidRefund` closure flag (`voidable.len() == variables`).
    voidable: Vec<bool>,
}

impl WorldMdd {
    fn empty(variables: usize) -> Self {
        let placeholder = MddNode {
            var: usize::MAX,
            edges: Vec::new(),
        };
        Self {
            variables,
            outcomes: Vec::new(),
            outcome_ids: BTreeMap::new(),
            nodes: vec![placeholder.clone(), placeholder],
            unique: HashMap::new(),
            root: FALSE_NODE,
            voidable: vec![false; variables],
        }
    }

    pub fn variables(&self) -> usize {
        self.variables
    }

    pub fn outcomes(&self) -> &[Outcome] {
        &self.outcomes
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.root == FALSE_NODE
    }

    pub fn has_symbolic_voids(&self) -> bool {
        self.voidable.iter().any(|&v| v)
    }

    pub fn is_voidable(&self, var: usize) -> bool {
        self.voidable.get(var).is_some_and(|&v| v)
    }

    pub fn symbol(&mut self, outcome: Outcome) -> Symbol {
        if let Some(&id) = self.outcome_ids.get(&outcome) {
            return id;
        }
        let id = self.outcomes.len();
        self.outcomes.push(outcome.clone());
        self.outcome_ids.insert(outcome, id);
        id
    }

    fn intern(&mut self, var: usize, mut edges: Vec<(Symbol, u32)>) -> u32 {
        edges.retain(|&(_, child)| child != FALSE_NODE);
        if edges.is_empty() {
            return FALSE_NODE;
        }
        edges.sort_by_key(|&(sym, _)| sym);
        edges.dedup();
        let node = MddNode { var, edges };
        if let Some(&id) = self.unique.get(&node) {
            return id;
        }
        let id = u32::try_from(self.nodes.len()).expect("ROMDD node count fits u32");
        self.nodes.push(node.clone());
        self.unique.insert(node, id);
        id
    }

    fn intern_single(
        &mut self,
        var: usize,
        sym: Symbol,
        child: u32,
        single_cache: &mut HashMap<(usize, Symbol, u32), u32>,
    ) -> u32 {
        if child == FALSE_NODE {
            return FALSE_NODE;
        }
        if let Some(&id) = single_cache.get(&(var, sym, child)) {
            return id;
        }
        let id = self.intern(var, vec![(sym, child)]);
        single_cache.insert((var, sym, child), id);
        id
    }

    fn build_from_sorted(
        &mut self,
        var: usize,
        rows: &[&[Symbol]],
        single_cache: &mut HashMap<(usize, Symbol, u32), u32>,
    ) -> u32 {
        if rows.is_empty() {
            return FALSE_NODE;
        }
        if var == self.variables {
            return TRUE_NODE;
        }
        if let [only] = rows {
            let mut cur = TRUE_NODE;
            for v in (var..self.variables).rev() {
                cur = self.intern_single(v, only[v], cur, single_cache);
            }
            return cur;
        }
        let mut edges: Vec<(Symbol, u32)> = Vec::new();
        let mut start = 0usize;
        while start < rows.len() {
            let sym = rows[start][var];
            let mut end = start + 1;
            while end < rows.len() && rows[end][var] == sym {
                end += 1;
            }
            let child = self.build_from_sorted(var + 1, &rows[start..end], single_cache);
            if child != FALSE_NODE {
                edges.push((sym, child));
            }
            start = end;
        }
        if let &[(sym, child)] = edges.as_slice() {
            self.intern_single(var, sym, child, single_cache)
        } else {
            self.intern(var, edges)
        }
    }

    /// Build a canonical ROMDD representing the exact set of full `variables`-tuples in `rows`.
    ///
    /// Sorts row slices lexicographically and builds the canonical DAG bottom-up in a single pass
    /// with zero intermediate `union_nodes` traversals and zero orphan nodes (collapsing e.g.
    /// 602-claim / 302-seed S1 events from 181,373 nodes to ~1,200 nodes).
    pub fn from_rows(variables: usize, outcomes: Vec<Outcome>, rows: &[Vec<Symbol>]) -> Self {
        let mut mdd = Self::empty(variables);
        for outcome in outcomes {
            mdd.symbol(outcome);
        }
        if variables == 0 {
            mdd.root = if rows.is_empty() { FALSE_NODE } else { TRUE_NODE };
            return mdd;
        }
        if rows.is_empty() {
            return mdd;
        }
        let mut sorted: Vec<&[Symbol]> = rows.iter().map(Vec::as_slice).collect();
        for row in &sorted {
            debug_assert_eq!(row.len(), variables);
        }
        sorted.sort_unstable();
        sorted.dedup();
        let mut single_cache: HashMap<(usize, Symbol, u32), u32> = HashMap::new();
        mdd.root = mdd.build_from_sorted(0, &sorted, &mut single_cache);
        mdd
    }

    /// Build a single-variable full-space factor over `columns` embedded into `0..total_vars`
    /// is done via `conjoin_factor`; this helper builds a local ROMDD on `0..factor_vars`.
    fn union_nodes(&mut self, a: u32, b: u32, memo: &mut HashMap<(u32, u32), u32>) -> u32 {
        if a == FALSE_NODE {
            return b;
        }
        if b == FALSE_NODE || a == b {
            return a;
        }
        if a == TRUE_NODE || b == TRUE_NODE {
            return TRUE_NODE;
        }
        let pair = if a <= b { (a, b) } else { (b, a) };
        if let Some(&cached) = memo.get(&pair) {
            return cached;
        }
        let na = self.nodes[usize::try_from(a).expect("u32 fits usize")].clone();
        let nb = self.nodes[usize::try_from(b).expect("u32 fits usize")].clone();
        debug_assert_eq!(na.var, nb.var);
        let mut merged = Vec::with_capacity(na.edges.len() + nb.edges.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < na.edges.len() || j < nb.edges.len() {
            match (na.edges.get(i), nb.edges.get(j)) {
                (Some(&(sa, ca)), Some(&(sb, cb))) if sa == sb => {
                    let child = self.union_nodes(ca, cb, memo);
                    merged.push((sa, child));
                    i += 1;
                    j += 1;
                }
                (Some(&(sa, ca)), Some(&(sb, _))) if sa < sb => {
                    merged.push((sa, ca));
                    i += 1;
                }
                (Some(_), Some(&(sb, cb))) => {
                    merged.push((sb, cb));
                    j += 1;
                }
                (Some(&(sa, ca)), None) => {
                    merged.push((sa, ca));
                    i += 1;
                }
                (None, Some(&(sb, cb))) => {
                    merged.push((sb, cb));
                    j += 1;
                }
                (None, None) => break,
            }
        }
        let res = self.intern(na.var, merged);
        memo.insert(pair, res);
        res
    }

    /// Close this ROMDD under independent `VoidRefund` on coordinate `var` symbolically in `O(1)`.
    /// Every query (`minimize_linear`, `admits_resolutions`, `project`, `conjoin_factors`,
    /// `model_count`, `enumerate`) preserves the exact void-closed world set without allocating
    /// exponential intermediate void-subset nodes.
    pub fn add_void(&mut self, var: usize) {
        if self.root == FALSE_NODE || var >= self.variables {
            return;
        }
        self.symbol((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
        self.voidable[var] = true;
    }

    fn refund_symbol(&self) -> Option<Symbol> {
        self.outcome_ids
            .get(&(Resolution::VoidRefund, RuleBasisTag::VoidRefund))
            .copied()
    }

    /// Materialize the symbolic `voidable` flags on `targets` (or all variables when `None`) in a
    /// single bottom-up pass into a fresh garbage-collected ROMDD.
    fn materialize_voids(&self, targets: Option<&[bool]>) -> Self {
        let needs = match targets {
            Some(mask) => self
                .voidable
                .iter()
                .zip(mask.iter())
                .any(|(&v, &t)| v && t),
            None => self.voidable.iter().any(|&v| v),
        };
        if !needs || self.root == FALSE_NODE || self.root == TRUE_NODE {
            return self.clone();
        }
        let mut out = Self::empty(self.variables);
        for outcome in &self.outcomes {
            out.symbol(outcome.clone());
        }
        let refund = out.symbol((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
        let mut mat_mask = vec![false; self.variables];
        for v in 0..self.variables {
            let expand = self.voidable[v] && targets.is_none_or(|m| m[v]);
            mat_mask[v] = expand;
            out.voidable[v] = self.voidable[v] && !expand;
        }
        let mut memo = HashMap::new();
        let mut union_memo = HashMap::new();
        out.root = materialize_rec(
            self,
            self.root,
            &mat_mask,
            refund,
            &mut out,
            &mut memo,
            &mut union_memo,
        );
        out
    }

    /// Conjoin a set of local factor ROMDDs `(columns, factor_mdd)` over `0..total_vars` by
    /// canonical aligned intersection (matching `Resolution` values on overlapping coordinates,
    /// retaining first-factor `RuleBasisTag` on overlap — identical to `world.rs` join semantics).
    pub fn conjoin_factors(total_vars: usize, factors: &[(Vec<usize>, WorldMdd)]) -> Self {
        let mut out = Self::empty(total_vars);
        if total_vars == 0 {
            out.root = if factors.iter().all(|(_, f)| !f.is_empty()) {
                TRUE_NODE
            } else {
                FALSE_NODE
            };
            return out;
        }
        if factors.iter().any(|(_, f)| f.is_empty()) {
            return out;
        }
        // Track how many factors cover each global variable. Variables covered by only one factor
        // keep their `voidable` closure symbolic with zero node expansion; shared variables that
        // admit `VoidRefund` materialize only those overlap coordinates before intersection.
        let mut cover_count = vec![0usize; total_vars];
        for (cols, _) in factors {
            for &g in cols {
                cover_count[g] += 1;
            }
        }
        let mut factor_var_at: Vec<Vec<Option<usize>>> = vec![vec![None; factors.len()]; total_vars];
        let mut sym_maps: Vec<Vec<Symbol>> = Vec::with_capacity(factors.len());
        let mut aligned: Vec<WorldMdd> = Vec::with_capacity(factors.len());
        for (fi, (cols, fmdd)) in factors.iter().enumerate() {
            let shared_mask: Vec<bool> = cols.iter().map(|&g| cover_count[g] > 1).collect();
            let prepared = fmdd.materialize_voids(Some(&shared_mask));
            let reordered = if cols.windows(2).all(|w| w[0] < w[1]) {
                prepared
            } else {
                let mut perm: Vec<usize> = (0..cols.len()).collect();
                perm.sort_by_key(|&i| cols[i]);
                let rows: Vec<Vec<Symbol>> = prepared
                    .enumerate_seed_rows()
                    .into_iter()
                    .map(|r| perm.iter().map(|&i| r[i]).collect())
                    .collect();
                let mut rebuilt = WorldMdd::from_rows(cols.len(), prepared.outcomes.clone(), &rows);
                for (new_pos, &old_pos) in perm.iter().enumerate() {
                    if prepared.voidable[old_pos] {
                        rebuilt.add_void(new_pos);
                    }
                }
                rebuilt
            };
            let mut sorted_cols = cols.clone();
            sorted_cols.sort_unstable();
            for (local_var, &global_var) in sorted_cols.iter().enumerate() {
                factor_var_at[global_var][fi] = Some(local_var);
                if reordered.voidable[local_var] {
                    out.voidable[global_var] = true;
                }
            }
            let map = reordered.outcomes.iter().cloned().map(|o| out.symbol(o)).collect();
            sym_maps.push(map);
            aligned.push(reordered);
        }
        if out.voidable.iter().any(|&v| v) {
            out.symbol((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
        }

        let state0: Vec<u32> = aligned.iter().map(|f| f.root).collect();
        let mut memo: HashMap<(usize, Vec<u32>), u32> = HashMap::new();
        out.root = conjoin_rec(
            0,
            total_vars,
            &state0,
            &aligned,
            &factor_var_at,
            &sym_maps,
            &mut out,
            &mut memo,
        );
        out
    }

    /// Exact count of admissible worlds represented by this ROMDD (`None` if exceeding `u128::MAX`),
    /// computed in `O(|materialized_nodes|)` without enumerating rows.
    pub fn model_count(&self) -> Option<u128> {
        if self.voidable.iter().any(|&v| v) {
            return self.materialize_voids(None).model_count();
        }
        if self.root == FALSE_NODE {
            return Some(0);
        }
        if self.root == TRUE_NODE {
            return Some(1);
        }
        let mut counts: Vec<Option<u128>> = vec![Some(0u128); self.nodes.len()];
        counts[usize::try_from(TRUE_NODE).expect("1 fits")] = Some(1);
        for id in 2..self.nodes.len() {
            let mut sum = Some(0u128);
            for &(_, child) in &self.nodes[id].edges {
                let add = counts[usize::try_from(child).expect("u32 fits")];
                sum = match (sum, add) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    (None, Some(_)) | (Some(_), None) | (None, None) => None,
                };
            }
            counts[id] = sum;
        }
        counts[usize::try_from(self.root).expect("u32 fits")]
    }

    /// Existential OR projection onto `keep_vars` (strictly increasing indices in `0..variables`).
    /// Projection commutes exactly with independent per-coordinate `VoidRefund` closure.
    pub fn project(&self, keep_vars: &[usize]) -> Self {
        let mut out = Self::empty(keep_vars.len());
        if self.root == FALSE_NODE {
            return out;
        }
        for outcome in &self.outcomes {
            out.symbol(outcome.clone());
        }
        if keep_vars.is_empty() {
            out.root = TRUE_NODE;
            return out;
        }
        let mut map_var = vec![None; self.variables];
        for (new_idx, &old_var) in keep_vars.iter().enumerate() {
            map_var[old_var] = Some(new_idx);
            out.voidable[new_idx] = self.voidable[old_var];
        }
        let mut proj_memo = HashMap::new();
        let mut union_memo = HashMap::new();
        out.root = project_rec(self, self.root, &map_var, &mut out, &mut proj_memo, &mut union_memo);
        out
    }

    /// Exact `O(|nodes|)` dynamic programming minimizing an additive per-claim payoff function
    /// `sum_{v=0..variables} claim_payoffs[v][sym_v]` over ALL admissible worlds in this ROMDD
    /// (including every symbolic `voidable` combination, without materializing `2^N` void subsets).
    pub fn minimize_linear(&self, claim_payoffs: &[BTreeMap<Symbol, Q>]) -> Option<(Q, Vec<Symbol>)> {
        if self.root == FALSE_NODE || claim_payoffs.len() != self.variables {
            return None;
        }
        if self.root == TRUE_NODE {
            return Some((Q::zero(), Vec::new()));
        }
        let refund = self.refund_symbol();
        let n = self.nodes.len();
        let mut best: Vec<Option<(Q, Symbol, u32)>> = vec![None; n];
        best[usize::try_from(TRUE_NODE).expect("1 fits")] = Some((Q::zero(), 0, TRUE_NODE));
        for id in 2..n {
            let node = &self.nodes[id];
            let table = &claim_payoffs[node.var];
            let refund_step = if self.voidable[node.var] {
                refund.and_then(|rsym| table.get(&rsym).map(|v| (rsym, v)))
            } else {
                None
            };
            let mut chosen: Option<(Q, Symbol, u32)> = None;
            for &(sym, child) in &node.edges {
                let Some((child_val, _, _)) = &best[usize::try_from(child).expect("u32 fits")] else {
                    continue;
                };
                let step = match (table.get(&sym), refund_step) {
                    (Some(v), Some((rsym, rv))) => {
                        if matches!(rv.compare(v), exact::num::Cmp::Less) {
                            (rsym, rv)
                        } else {
                            (sym, v)
                        }
                    }
                    (Some(v), None) => (sym, v),
                    (None, Some((rsym, rv))) => (rsym, rv),
                    (None, None) => continue,
                };
                let cand = step.1.add(child_val);
                let better = match &chosen {
                    None => true,
                    Some((prev, _, _)) => matches!(cand.compare(prev), exact::num::Cmp::Less),
                };
                if better {
                    chosen = Some((cand, step.0, child));
                }
            }
            best[id] = chosen;
        }
        let root_idx = usize::try_from(self.root).expect("u32 fits");
        let total = best[root_idx].as_ref()?.0.clone();
        let mut witness = Vec::with_capacity(self.variables);
        let mut cur = self.root;
        while cur != TRUE_NODE {
            let (_, sym, next) = best[usize::try_from(cur).expect("u32 fits")].as_ref()?;
            witness.push(*sym);
            cur = *next;
        }
        Some((total, witness))
    }

    /// Exact `O(|nodes|)` dynamic programming minimizing an additive per-claim payoff function
    /// `sum_{v in active} active[v][sym_v]` over ALL admissible worlds in this ROMDD (including
    /// every symbolic `voidable` combination), treating omitted inactive variables as identically
    /// zero with zero per-claim map allocation.
    pub fn minimize_linear_sparse(
        &self,
        active: &BTreeMap<usize, Vec<Q>>,
    ) -> Option<(Q, Vec<Symbol>)> {
        if self.root == FALSE_NODE {
            return None;
        }
        if self.root == TRUE_NODE {
            return Some((Q::zero(), Vec::new()));
        }
        let refund = self.refund_symbol();
        let n = self.nodes.len();
        let mut best: Vec<Option<(Q, Symbol, u32)>> = vec![None; n];
        best[usize::try_from(TRUE_NODE).expect("1 fits")] = Some((Q::zero(), 0, TRUE_NODE));
        for id in 2..n {
            let node = &self.nodes[id];
            let mut chosen: Option<(Q, Symbol, u32)> = None;
            match active.get(&node.var) {
                None => {
                    for &(sym, child) in &node.edges {
                        let Some((child_val, _, _)) =
                            &best[usize::try_from(child).expect("u32 fits")]
                        else {
                            continue;
                        };
                        let better = match &chosen {
                            None => true,
                            Some((prev, _, _)) => {
                                matches!(child_val.compare(prev), exact::num::Cmp::Less)
                            }
                        };
                        if better {
                            chosen = Some((child_val.clone(), sym, child));
                        }
                    }
                }
                Some(table) => {
                    let refund_step = if self.voidable[node.var] {
                        refund.and_then(|rsym| table.get(rsym).map(|v| (rsym, v)))
                    } else {
                        None
                    };
                    for &(sym, child) in &node.edges {
                        let Some((child_val, _, _)) =
                            &best[usize::try_from(child).expect("u32 fits")]
                        else {
                            continue;
                        };
                        let step = match (table.get(sym), refund_step) {
                            (Some(v), Some((rsym, rv))) => {
                                if matches!(rv.compare(v), exact::num::Cmp::Less) {
                                    (rsym, rv)
                                } else {
                                    (sym, v)
                                }
                            }
                            (Some(v), None) => (sym, v),
                            (None, Some((rsym, rv))) => (rsym, rv),
                            (None, None) => continue,
                        };
                        let cand = step.1.add(child_val);
                        let better = match &chosen {
                            None => true,
                            Some((prev, _, _)) => {
                                matches!(cand.compare(prev), exact::num::Cmp::Less)
                            }
                        };
                        if better {
                            chosen = Some((cand, step.0, child));
                        }
                    }
                }
            }
            best[id] = chosen;
        }
        let root_idx = usize::try_from(self.root).expect("u32 fits");
        let total = best[root_idx].as_ref()?.0.clone();
        let mut witness = Vec::with_capacity(self.variables);
        let mut cur = self.root;
        while cur != TRUE_NODE {
            let (_, sym, next) = best[usize::try_from(cur).expect("u32 fits")].as_ref()?;
            witness.push(*sym);
            cur = *next;
        }
        Some((total, witness))
    }

    /// Enumerate all admissible rows in canonical order (use on compact or projected ROMDDs).
    pub fn enumerate(&self) -> Vec<Vec<Symbol>> {
        if self.voidable.iter().any(|&v| v) {
            return self.materialize_voids(None).enumerate_seed_rows();
        }
        self.enumerate_seed_rows()
    }

    pub(super) fn enumerate_seed_rows(&self) -> Vec<Vec<Symbol>> {
        let mut out = Vec::new();
        if self.root == FALSE_NODE {
            return out;
        }
        let mut path = Vec::with_capacity(self.variables);
        self.enumerate_rec(self.root, &mut path, &mut out);
        out
    }

    fn enumerate_rec(&self, u: u32, path: &mut Vec<Symbol>, out: &mut Vec<Vec<Symbol>>) {
        if u == TRUE_NODE {
            out.push(path.clone());
            return;
        }
        if u == FALSE_NODE {
            return;
        }
        let node = &self.nodes[usize::try_from(u).expect("u32 fits")];
        for &(sym, child) in &node.edges {
            path.push(sym);
            self.enumerate_rec(child, path, out);
            path.pop();
        }
    }

    /// Exact membership query against the ROMDD without enumerating rows.
    pub fn admits_resolutions(&self, want: &[Option<&Resolution>]) -> bool {
        if self.root == FALSE_NODE || want.len() != self.variables {
            return false;
        }
        let mut memo = HashMap::new();
        self.admits_rec(self.root, want, &mut memo)
    }

    fn admits_rec(&self, u: u32, want: &[Option<&Resolution>], memo: &mut HashMap<u32, bool>) -> bool {
        if u == TRUE_NODE {
            return true;
        }
        if u == FALSE_NODE {
            return false;
        }
        if let Some(&cached) = memo.get(&u) {
            return cached;
        }
        let node = &self.nodes[usize::try_from(u).expect("u32 fits")];
        let allows_void = self.voidable[node.var];
        let matched = node.edges.iter().any(|&(sym, child)| {
            let ok = match want[node.var] {
                None => true,
                Some(r) => {
                    &self.outcomes[sym].0 == r
                        || (allows_void && matches!(r, Resolution::VoidRefund))
                }
            };
            ok && self.admits_rec(child, want, memo)
        });
        memo.insert(u, matched);
        matched
    }
}

#[allow(clippy::too_many_arguments)]
fn materialize_rec(
    src: &WorldMdd,
    u: u32,
    mat_mask: &[bool],
    refund: Symbol,
    out: &mut WorldMdd,
    memo: &mut HashMap<u32, u32>,
    union_memo: &mut HashMap<(u32, u32), u32>,
) -> u32 {
    if u == FALSE_NODE || u == TRUE_NODE {
        return u;
    }
    if let Some(&cached) = memo.get(&u) {
        return cached;
    }
    let node = &src.nodes[usize::try_from(u).expect("u32 fits")];
    let mut mapped: Vec<(Symbol, u32)> = Vec::with_capacity(node.edges.len() + 1);
    let mut all_children = FALSE_NODE;
    for &(sym, child) in &node.edges {
        let next = materialize_rec(src, child, mat_mask, refund, out, memo, union_memo);
        if mat_mask[node.var] {
            all_children = out.union_nodes(all_children, next, union_memo);
        }
        mapped.push((sym, next));
    }
    if mat_mask[node.var] && all_children != FALSE_NODE {
        let mut replaced = false;
        for (sym, child) in &mut mapped {
            if *sym == refund {
                *child = out.union_nodes(*child, all_children, union_memo);
                replaced = true;
            }
        }
        if !replaced {
            mapped.push((refund, all_children));
        }
    }
    let res = out.intern(node.var, mapped);
    memo.insert(u, res);
    res
}

#[allow(clippy::too_many_arguments)]
fn conjoin_rec(
    var: usize,
    total_vars: usize,
    state: &[u32],
    factors: &[WorldMdd],
    factor_var_at: &[Vec<Option<usize>>],
    sym_maps: &[Vec<Symbol>],
    out: &mut WorldMdd,
    memo: &mut HashMap<(usize, Vec<u32>), u32>,
) -> u32 {
    if var == total_vars {
        return TRUE_NODE;
    }
    let key = (var, state.to_vec());
    if let Some(&cached) = memo.get(&key) {
        return cached;
    }
    // Collect active factors at this global variable `var`.
    let active: Vec<usize> = factor_var_at[var]
        .iter()
        .enumerate()
        .filter_map(|(fi, opt)| opt.map(|_| fi))
        .collect();
    if active.is_empty() {
        return FALSE_NODE;
    }
    // Group edges of the first active factor by `Resolution`, then intersect with all other
    // active factors at `var` on matching `Resolution` (keeping the first factor's tag).
    let first = active[0];
    let first_node = &factors[first].nodes[usize::try_from(state[first]).expect("u32 fits")];
    let mut edges = Vec::new();
    for &(local_sym, first_child) in &first_node.edges {
        let global_sym = sym_maps[first][local_sym];
        let target_res = &out.outcomes[global_sym].0;
        let mut next_state = state.to_vec();
        next_state[first] = first_child;
        // For remaining active factors, collect every edge whose `Resolution` matches `target_res`.
        let mut combos: Vec<Vec<u32>> = vec![next_state];
        let mut feasible = true;
        for &fi in &active[1..] {
            let fnode = &factors[fi].nodes[usize::try_from(state[fi]).expect("u32 fits")];
            let matching: Vec<u32> = fnode
                .edges
                .iter()
                .filter_map(|&(ls, ch)| {
                    (&factors[fi].outcomes[ls].0 == target_res).then_some(ch)
                })
                .collect();
            if matching.is_empty() {
                feasible = false;
                break;
            }
            if matching.len() == 1 {
                for st in &mut combos {
                    st[fi] = matching[0];
                }
            } else {
                let mut next_combos = Vec::with_capacity(combos.len() * matching.len());
                for st in &combos {
                    for &ch in &matching {
                        let mut c = st.clone();
                        c[fi] = ch;
                        next_combos.push(c);
                    }
                }
                combos = next_combos;
            }
        }
        if !feasible {
            continue;
        }
        let mut child_union = FALSE_NODE;
        let mut umemo = HashMap::new();
        for st in combos {
            let c = conjoin_rec(var + 1, total_vars, &st, factors, factor_var_at, sym_maps, out, memo);
            child_union = out.union_nodes(child_union, c, &mut umemo);
        }
        if child_union != FALSE_NODE {
            edges.push((global_sym, child_union));
        }
    }
    let res = out.intern(var, edges);
    memo.insert(key, res);
    res
}

fn project_rec(
    src: &WorldMdd,
    u: u32,
    map_var: &[Option<usize>],
    out: &mut WorldMdd,
    proj_memo: &mut HashMap<u32, u32>,
    union_memo: &mut HashMap<(u32, u32), u32>,
) -> u32 {
    if u == FALSE_NODE || u == TRUE_NODE {
        return u;
    }
    if let Some(&cached) = proj_memo.get(&u) {
        return cached;
    }
    let node = &src.nodes[usize::try_from(u).expect("u32 fits")];
    let res = match map_var[node.var] {
        Some(new_var) => {
            let mut edges = Vec::with_capacity(node.edges.len());
            for &(sym, child) in &node.edges {
                let pc = project_rec(src, child, map_var, out, proj_memo, union_memo);
                edges.push((sym, pc));
            }
            out.intern(new_var, edges)
        }
        None => {
            let mut acc = FALSE_NODE;
            for &(_, child) in &node.edges {
                let pc = project_rec(src, child, map_var, out, proj_memo, union_memo);
                acc = out.union_nodes(acc, pc, union_memo);
            }
            acc
        }
    };
    proj_memo.insert(u, res);
    res
}
