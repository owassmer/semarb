//! Public whole-order discovery, not economic admission. A row is a joint
//! ordinary fixing, not a probability or a hard restriction on settlement.
//! Keep every singleton and the exact lexicographic optimizer; hold, funding,
//! intervention outcomes and exceptional grades stay in the policy caller.
use super::{agreement, scoped_key, Binder, LimitMode, Request, Side, Q};
use crate::economic::{checked, qs};
use exact::{
    conservation::{claim_value, sum_postings},
    sparse::{SparseCoefficient, SparseMatrix},
};
use proposer::{
    qmath::{q_cmp, q_div},
    sparse_portfolio::solve_with_slack_basis,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

struct Order {
    debit: Q,
    net: Vec<Q>,
}
struct Score {
    floor: Q,
    peak: Q,
    debit: Q,
}
impl Score {
    fn of(net: &[Q], debit: Q) -> Self {
        let mut floor = net[0].clone();
        let mut peak = floor.clone();
        for x in &net[1..] {
            floor = floor.min(x);
            peak = peak.max(x);
        }
        Self { floor, peak, debit }
    }
    fn improves(&self, other: &Self) -> bool {
        q_cmp(&self.floor, &other.floor)
            .then_with(|| q_cmp(&self.peak, &other.peak))
            .then_with(|| q_cmp(&other.debit, &self.debit))
            .is_gt()
    }
}

/// Relax whole tickets to [0,1] and omit cross-side incompatibilities.
/// Dual prices on t <= net_s.x give a convex combination of the original
/// rows after normalization. Its value bounds the minimum for EVERY subset;
/// it is a search witness, never a forecast. Reuse the checked sparse LP.
fn mixture(orders: &[Order], groups: &[Vec<usize>]) -> Result<Vec<Q>, String> {
    let worlds = orders[0].net.len();
    let n = orders.len();
    let native = n + 1;
    let rows = worlds + groups.len();
    let mut matrix = SparseMatrix {
        rows,
        columns: native + rows,
        coefficients: Vec::new(),
    };
    let mut b = vec![Q::zero(); rows];
    let mut c = vec![Q::zero(); matrix.columns];
    c[n] = Q::one().neg();
    for (row, bound) in b.iter_mut().enumerate() {
        let mut add = |column, value: Q| {
            if !value.is_zero() {
                matrix
                    .coefficients
                    .push(SparseCoefficient { row, column, value });
            }
        };
        if row < worlds {
            for (i, o) in orders.iter().enumerate() {
                add(i, o.net[row].neg());
            }
            add(n, Q::one());
        } else {
            for &i in &groups[row - worlds] {
                add(i, Q::one());
            }
            *bound = Q::one();
        }
        add(native + row, Q::one());
    }
    let lp = solve_with_slack_basis(&matrix, &b, &c, native).map_err(|e| e.to_string())?;
    let weights = lp.dual[..worlds].iter().map(Q::neg).collect::<Vec<_>>();
    let mass = sum_postings(&weights);
    if !mass.is_positive() || weights.iter().any(Q::is_negative) {
        return Err("invalid ordinary support prices".into());
    }
    weights
        .iter()
        .map(|q| q_div(q, &mass).map_err(|e| e.to_string()))
        .collect()
}

/// Iterative depth-first branch and bound. Each group is one canonical book
/// side: two tickets for it would be a split order. Suffix maxima let each
/// state independently choose its best remaining tickets, including none.
/// That relaxes feasibility; it never discards a hedge on standalone price.
fn best(
    mut orders: Vec<Order>,
    groups: Vec<Vec<usize>>,
    mut feasible: impl FnMut(&[usize], &Q) -> Result<bool, String>,
) -> Result<(Vec<usize>, Score), String> {
    let w = mixture(&orders, &groups)?;
    let worlds = w.len();
    for order in &mut orders {
        let m = order
            .net
            .iter()
            .zip(&w)
            .fold(Q::zero(), |v, (q, p)| v.add(&q.mul(p)));
        order.net.push(m);
    }
    let mut upper = vec![vec![Q::zero(); worlds + 1]; groups.len() + 1];
    for (g, group) in groups.iter().enumerate().rev() {
        for s in 0..=worlds {
            let optimistic = group
                .iter()
                .fold(Q::zero(), |v, &i| v.max(&orders[i].net[s]));
            upper[g][s] = upper[g + 1][s].add(&optimistic);
        }
    }
    let mut winner = vec![0];
    let mut score = Score::of(&orders[0].net[..worlds], orders[0].debit.clone());
    for (i, o) in orders.iter().enumerate().skip(1) {
        let candidate = Score::of(&o.net[..worlds], o.debit.clone());
        if candidate.improves(&score) {
            winner[0] = i;
            score = candidate;
        }
    }
    let mut net = vec![Q::zero(); worlds + 1];
    let mut debit = Q::zero();
    let mut selected = BTreeSet::new();
    enum Visit {
        Enter(usize),
        Add(usize, usize),
        Remove(usize),
    }
    let mut stack = vec![Visit::Enter(0)];
    while let Some(visit) = stack.pop() {
        let g = match visit {
            Visit::Enter(g) => g,
            Visit::Add(g, i) => {
                let order = &orders[i];
                selected.insert(i);
                debit = debit.add(&order.debit);
                for (v, x) in net.iter_mut().zip(&order.net) {
                    *v = v.add(x);
                }
                stack.push(Visit::Remove(i));
                g
            }
            Visit::Remove(i) => {
                let order = &orders[i];
                selected.remove(&i);
                debit = debit.sub(&order.debit);
                for (v, x) in net.iter_mut().zip(&order.net) {
                    *v = v.sub(x);
                }
                continue;
            }
        };
        let possible = net
            .iter()
            .zip(&upper[g])
            .map(|(a, b)| a.add(b))
            .collect::<Vec<_>>();
        let mut bound = Score::of(&possible[..worlds], debit.clone());
        bound.floor = bound.floor.min(&possible[worlds]);
        if !bound.improves(&score) {
            continue;
        }
        if g == groups.len() {
            if selected.len() > 1 {
                let ids = selected.iter().copied().collect::<Vec<_>>();
                if feasible(&ids, &debit)? {
                    score = bound;
                    winner = ids;
                }
            }
        } else {
            stack.push(Visit::Enter(g + 1));
            for &i in groups[g].iter().rev() {
                stack.push(Visit::Add(g + 1, i));
            }
        }
    }
    Ok((winner, score))
}
impl Binder<'_> {
    pub fn portfolios(
        &self,
        requests: &[Request],
        ordinary: &[Vec<Q>],
        records: &mut Vec<u64>,
        report: &mut Vec<Value>,
    ) -> Result<Vec<Vec<usize>>, String> {
        self.portfolios_for(requests, ordinary, records, report, LimitMode::IOC)
    }

    pub(crate) fn portfolios_for(
        &self,
        requests: &[Request],
        ordinary: &[Vec<Q>],
        records: &mut Vec<u64>,
        report: &mut Vec<Value>,
        mode: LimitMode,
    ) -> Result<Vec<Vec<usize>>, String> {
        if requests.is_empty() {
            return Ok(Vec::new());
        }
        if ordinary.is_empty() || ordinary.iter().any(|row| row.len() != requests.len()) {
            return Err("ordinary support differs from public requests".into());
        }
        let mut orders = Vec::new();
        let mut groups = BTreeMap::<_, Vec<usize>>::new();
        let mut currency = None;
        let mut alternatives = Vec::new();
        let at = self.view.current_utc().ok_or("missing price time")?;
        for (i, r) in requests.iter().enumerate() {
            let one = self.roster(std::slice::from_ref(r), mode)?;
            let terms = self.terms(&r.origin, &r.listing)?;
            if one.debits.len() != 1 || !terms.cash_claim() {
                return Err("ordinary award table cannot value a physical delivery".into());
            }
            let (asset, debit) = one.debits.first_key_value().ok_or("no public debit")?;
            if currency.get_or_insert_with(|| asset.clone()) != asset || debit.is_negative() {
                return Err("incomparable ordinary cash".into());
            }
            let position = checked(terms.award_funding()?.position(r.side, &r.quantity))?;
            let mut net = Vec::new();
            for row in ordinary {
                let q = &row[i];
                if q.is_negative() || terms.full_payout.as_ref().is_some_and(|full| q_cmp(q, full).is_gt()) {
                    return Err("ordinary award outside native claim".into());
                }
                net.push(claim_value(&position, q).sub(debit));
            }
            let book = self
                .view
                .execution_book(&r.origin, &agreement(&r.listing), &at)
                .ok_or("retired native book")?;
            let (side, _) = book.canonical(r.side, &r.limit);
            groups
                .entry((
                    &r.origin,
                    scoped_key(book.authority.listing.id()),
                    side == Side::Buy,
                ))
                .or_default()
                .push(i);
            orders.push(Order {
                net,
                debit: debit.clone(),
            });
            records.extend(one.evidence);
            alternatives.push(vec![i]);
        }
        let mut exclusions = BTreeSet::new();
        let (indices, score) = best(orders, groups.into_values().collect(), |ids, debit| {
            let legs = ids.iter().map(|&i| requests[i].clone()).collect::<Vec<_>>();
            match self.roster(&legs, mode) {
                Ok(roster)
                    if roster
                        .debits
                        .get(currency.as_ref().ok_or("missing currency")?)
                        == Some(debit) =>
                {
                    Ok(true)
                }
                Ok(_) => Err("nonadditive whole ticket debit".into()),
                Err(reason) => {
                    if exclusions.insert(reason.clone()) {
                        report
                            .push(json!({"stage":"joint binding","witness":ids,"refused":reason}));
                    }
                    Ok(false)
                }
            }
        })?;
        let legs = indices
            .iter()
            .map(|&i| requests[i].clone())
            .collect::<Vec<_>>();
        let roster = self.roster(&legs, mode)?;
        records.extend(roster.evidence);
        report.push(json!({"stage":"ordinary whole-ticket optimum","indices":indices,"minimum":qs(&score.floor),"maximum":qs(&score.peak),"gross_debit":qs(&score.debit),"native":roster.receipt}));
        if indices.len() > 1 {
            alternatives.push(indices);
        }
        Ok(alternatives)
    }
}
