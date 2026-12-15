//! Under each law, compare both portfolios on the very same joint point. The
//! world's additive continuation cancels. A lower secant for log X and a tangent
//! upper bound for log H leave an affine function of the two wealths. This also
//! works for fractional bits when the row products describe their joint activity.

use super::{
    check_domain, covered_secants, dual_value, fold_unary_terms, leg_linear, nonnegative, positive,
    world_terms_end, CheckedFactored, FactoredDomain, FactoredDual, FactoredScope,
};
use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::logarithm::log_interval;
use crate::num::{Cmp, Sign, Q};
use crate::opt::Opt;
use alloc::vec::Vec;

/// The first interval starts at the true minimum hold wealth, each following
/// interval at the preceding upper end. The last ends at the true maximum.
/// Add m(H - upper) for m >= 0, or m(H - lower) for m < 0. Either is <= 0
/// throughout its interval and can tighten a minimum over unrestricted worlds.
#[derive(Clone, PartialEq, Eq)]
pub struct HoldRegion {
    pub upper: Q,
    pub tangent: Q,
    pub multiplier: Q,
}

fn hold_range(domain: &FactoredDomain, hold: &[Q]) -> Verdict<(Q, Q)> {
    if hold.len() != domain.columns {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !nonnegative(hold) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let (low, high) = super::wealth_range(domain, hold);
    if !low.is_positive() {
        return Verdict::Refuted {
            kind: WitnessKind::NonPositiveWealth,
            loc: WitnessLoc::Index { index: 1 },
            violation: low.neg(),
        };
    }
    Verdict::Established {
        checked: (low, high),
    }
}

/// Negative product cost -c prod f. Spend up to c of the positive linear
/// coefficients on the inequalities prod f <= f_i. Bound the rest by prod f <= 1.
fn debit(legs: &[usize], cost: Q, linear: Vec<Q>) -> (Q, Vec<Q>) {
    let mut residual = cost;
    let mut linear = linear;
    let mut i = 0usize;
    while i < legs.len() && residual.is_positive() {
        let l = legs[i];
        let used = residual.min(&linear[l].max(&Q::zero()));
        linear[l] = linear[l].sub(&used);
        residual = residual.sub(&used);
        i += 1;
    }
    (residual.neg(), linear)
}

/// c prod f >= d (1 - sum (1 - f_i)) whenever 0 <= d <= c. Increase d
/// until the first negative coefficient is exhausted, then use prod f >= 0.
fn credit(legs: &[usize], amount: Q, linear: Vec<Q>) -> (Q, Vec<Q>) {
    let mut weight = amount;
    let mut i = 0usize;
    while i < legs.len() {
        weight = weight.min(&linear[legs[i]].neg().max(&Q::zero()));
        i += 1;
    }
    let mut constant = weight.clone();
    let mut linear = linear;
    let mut k = 0usize;
    while k < legs.len() {
        let l = legs[k];
        linear[l] = linear[l].add(&weight);
        constant = constant.sub(&weight);
        k += 1;
    }
    (constant, linear)
}

fn product_floor(legs: &[usize], cost: Q, linear: Vec<Q>) -> (Q, Vec<Q>) {
    if cost.is_negative() {
        credit(legs, cost.neg(), linear)
    } else {
        debit(legs, cost, linear)
    }
}

fn affine_floor(
    scope: &FactoredScope,
    first: usize,
    last: usize,
    duals: &[Q],
    base: Q,
    costs: Vec<Q>,
) -> Q {
    let (mut constant, mut linear) = fold_unary_terms(scope, first, last, duals, base, costs);
    let mut t = first;
    while t < last {
        if scope.terms[t].legs.len() > 1 {
            let cost = duals[scope.terms[t].row].mul(&scope.terms[t].coefficient);
            let (offset, next) = product_floor(&scope.terms[t].legs, cost, linear);
            constant = constant.add(&offset);
            linear = next;
        }
        t += 1;
    }
    let mut l = 0usize;
    while l < linear.len() {
        constant = constant.add(&linear[l].min(&Q::zero()));
        l += 1;
    }
    constant
}

/// When only one scope changes incumbent wealth, -log H is itself an
/// additive world term. Price it once per world with no tangent error.
struct WorldAnchor {
    scope: usize,
    logs: Vec<Q>,
}

fn varies(base: &[Q]) -> bool {
    let mut w = 1usize;
    while w < base.len() {
        if !matches!(base[w].compare(&base[0]), Cmp::Equal) {
            return true;
        }
        w += 1;
    }
    false
}

fn no_orders(hold: &[Q]) -> bool {
    let mut j = 0usize;
    while j < hold.len() {
        if !hold[j].is_zero() {
            return false;
        }
        j += 1;
    }
    true
}

fn first_varying(scopes: &[FactoredScope], start: usize) -> usize {
    let mut s = start;
    while s < scopes.len() {
        if varies(&scopes[s].base) {
            return s;
        }
        s += 1;
    }
    s
}

fn varying_scope(domain: &FactoredDomain) -> Opt<(usize, Q)> {
    let index = first_varying(&domain.scopes, 0);
    if index == domain.scopes.len() {
        return Opt::None;
    }
    if first_varying(&domain.scopes, index + 1) < domain.scopes.len() {
        return Opt::None;
    }
    let mut fixed = domain.free_wealth.clone();
    let mut s = 0usize;
    while s < domain.scopes.len() {
        if s != index {
            fixed = fixed.add(&domain.scopes[s].base[0]);
        }
        s += 1;
    }
    Opt::Some {
        value: (index, fixed),
    }
}

fn world_anchor(domain: &FactoredDomain, hold: &[Q], terms: u64) -> Opt<WorldAnchor> {
    if !no_orders(hold) {
        return Opt::None;
    }
    let (scope, fixed) = match varying_scope(domain) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    let mut logs = Vec::new();
    let mut w = 0usize;
    while w < domain.scopes[scope].worlds {
        match log_interval(&fixed.add(&domain.scopes[scope].base[w]), terms) {
            Opt::Some { value } => logs.push(value.upper),
            Opt::None => return Opt::None,
        }
        w += 1;
    }
    Opt::Some {
        value: WorldAnchor { scope, logs },
    }
}

fn next_minimum(first: bool, least: Q, floor: Q) -> Q {
    if first {
        floor
    } else {
        least.min(&floor)
    }
}

fn held_log(anchor: &Opt<WorldAnchor>, scope: usize, world: usize) -> Q {
    match anchor {
        Opt::Some { value } => {
            if value.scope == scope {
                value.logs[world].clone()
            } else {
                Q::zero()
            }
        }
        Opt::None => Q::zero(),
    }
}

fn scope_floor(
    scope: &FactoredScope,
    base_slope: &Q,
    units: &[Q],
    duals: &[Q],
    anchor: &Opt<WorldAnchor>,
    index: usize,
    absolute: bool,
) -> Vec<Q> {
    let mut costs_by_world = Vec::new();
    let mut first = 0usize;
    let mut w = 0usize;
    while w < scope.worlds {
        let last = world_terms_end(scope, first, w);
        let base = base_slope.mul(&scope.base[w]);
        let start = if absolute {
            base.add(&scope.continuation[w])
        } else {
            base.sub(&held_log(anchor, index, w))
        };
        let costs = leg_linear(scope, w, &Q::one(), units);
        let floor = affine_floor(scope, first, last, duals, start, costs);
        costs_by_world.push(floor);
        first = last;
        w += 1;
    }
    costs_by_world
}

fn scaled_units(candidate: &[Q], slope: &Q) -> Vec<Q> {
    let mut units = Vec::new();
    let mut j = 0usize;
    while j < candidate.len() {
        units.push(slope.mul(&candidate[j]));
        j += 1;
    }
    units
}

fn combined_units(candidate: &[Q], hold: &[Q], x_slope: &Q, h_slope: &Q) -> Vec<Q> {
    let mut units = scaled_units(candidate, x_slope);
    let mut j = 0usize;
    while j < candidate.len() {
        let increment = h_slope.mul(&hold[j]);
        units[j] = units[j].add(&increment);
        j += 1;
    }
    units
}

fn portfolio_floor(
    domain: &FactoredDomain,
    units: &[Q],
    duals: &[Q],
    intercept: &Q,
    slope: &Q,
    anchor: &Opt<WorldAnchor>,
    absolute: bool,
) -> Q {
    let total = intercept.add(&slope.mul(&domain.free_wealth));
    let mut costs_by_scope = Vec::new();
    let mut s = 0usize;
    while s < domain.scopes.len() {
        let floor = scope_floor(&domain.scopes[s], slope, units, duals, anchor, s, absolute);
        costs_by_scope.push(floor);
        s += 1;
    }
    total.add(&super::joint::minimum(
        &domain.atoms,
        duals,
        &costs_by_scope,
    ))
}

fn joint_floor(
    domain: &FactoredDomain,
    candidate: &[Q],
    hold: &[Q],
    duals: &[Q],
    piece: &(Q, Q),
    tangent: &(Q, Q),
    anchor: &Opt<WorldAnchor>,
) -> Q {
    let units = combined_units(candidate, hold, &piece.1, &tangent.1);
    let slope = piece.1.add(&tangent.1);
    let intercept = piece.0.add(&tangent.0);
    portfolio_floor(domain, &units, duals, &intercept, &slope, anchor, false)
}

/// Intercept and slope of a lower bound on -log H in this region.
fn tangent_line(t: &Q, terms: u64, multiplier: &Q, endpoint: &Q) -> Opt<(Q, Q)> {
    let inverse = match positive(t) {
        Opt::Some { value } => Q::one().over(Sign::Pos, &value),
        Opt::None => return Opt::None,
    };
    match log_interval(t, terms) {
        Opt::Some { value } => {
            let intercept = Q::one().sub(&value.upper).sub(&multiplier.mul(endpoint));
            Opt::Some {
                value: (intercept, multiplier.sub(&inverse)),
            }
        }
        Opt::None => Opt::None,
    }
}

fn regional_line(r: &HoldRegion, low: &Q, terms: u64) -> Opt<(Q, Q)> {
    if r.multiplier.is_negative() {
        tangent_line(&r.tangent, terms, &r.multiplier, low)
    } else {
        tangent_line(&r.tangent, terms, &r.multiplier, &r.upper)
    }
}

fn region_ordered(low: &Q, upper: &Q, single: bool) -> bool {
    match upper.compare(low) {
        Cmp::Greater => true,
        Cmp::Less => false,
        Cmp::Equal => single,
    }
}

fn partition(range: &(Q, Q), regions: &[HoldRegion], terms: u64) -> Verdict<Vec<(Q, Q)>> {
    let mut lines = Vec::new();
    let mut low = range.0.clone();
    let mut i = 0usize;
    while i < regions.len() {
        if !region_ordered(&low, &regions[i].upper, regions.len() == 1) {
            return Verdict::Rejected {
                reason: RejectReason::KnotsNotOrdered,
            };
        }
        match regional_line(&regions[i], &low, terms) {
            Opt::Some { value } => lines.push(value),
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::LogDomain,
                }
            }
        }
        low = regions[i].upper.clone();
        i += 1;
    }
    if !regions.is_empty() && !matches!(low.compare(&range.1), Cmp::Equal) {
        return Verdict::Rejected {
            reason: RejectReason::LogDomain,
        };
    }
    Verdict::Established { checked: lines }
}

fn adaptive_line(slope: &Q, range: &(Q, Q), terms: u64, anchor: &Opt<WorldAnchor>) -> Opt<(Q, Q)> {
    if matches!(anchor, Opt::Some { .. }) {
        return Opt::Some {
            value: (Q::zero(), Q::zero()),
        };
    }
    let t = match positive(slope) {
        Opt::Some { value } => Q::one().over(Sign::Pos, &value).max(&range.0).min(&range.1),
        Opt::None => range.1.clone(),
    };
    tangent_line(&t, terms, &Q::zero(), &Q::zero())
}

fn partition_floor(
    domain: &FactoredDomain,
    candidate: &[Q],
    hold: &[Q],
    duals: &[Q],
    piece: &(Q, Q),
    lines: &[(Q, Q)],
) -> Q {
    let mut least = Q::zero();
    let mut i = 0usize;
    while i < lines.len() {
        let floor = joint_floor(domain, candidate, hold, duals, piece, &lines[i], &Opt::None);
        least = next_minimum(i == 0, least, floor);
        i += 1;
    }
    least
}

/// Certify an absolute expected log-wealth floor and its dual normalization
/// directly from the price vector. Includes continuation once. Multi-leg
/// products use affine minorants and never enumerate their fill masks.
/// For unary terms the affine and exact pointwise minima coincide.
pub fn check_factored_affine(
    domain: &FactoredDomain,
    candidate: &[Q],
    dual: &FactoredDual,
) -> Verdict<(CheckedFactored, Q)> {
    let covered = match covered_secants(domain, candidate, dual) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    };
    let mut least = Q::zero();
    let mut k = 0usize;
    while k < covered.pieces.len() {
        let piece = &covered.pieces[k];
        let units = scaled_units(candidate, &piece.1);
        let floor = portfolio_floor(
            domain,
            &units,
            &dual.rows,
            &piece.0,
            &piece.1,
            &Opt::None,
            true,
        );
        least = next_minimum(k == 0, least, floor);
        k += 1;
    }
    let lower = dual_value(&least, &dual.rows, &domain.bounds);
    let result = CheckedFactored {
        lower,
        wealth_min: covered.wealth_min,
        wealth_max: covered.wealth_max,
    };
    Verdict::Established {
        checked: (result, least),
    }
}

fn relative(
    domain: &FactoredDomain,
    candidate: &[Q],
    hold: &[Q],
    dual: &FactoredDual,
    regions: &[HoldRegion],
) -> Verdict<Q> {
    let covered = match covered_secants(domain, candidate, dual) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    };
    let range = match hold_range(domain, hold) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    };
    let lines = match partition(&range, regions, dual.log_terms) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    };
    let mut least = Q::zero();
    let anchor = if lines.is_empty() {
        world_anchor(domain, hold, dual.log_terms)
    } else {
        Opt::None
    };
    let mut k = 0usize;
    while k < covered.pieces.len() {
        let floor = if lines.is_empty() {
            let line = match adaptive_line(&covered.pieces[k].1, &range, dual.log_terms, &anchor) {
                Opt::Some { value } => value,
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::LogDomain,
                    }
                }
            };
            joint_floor(
                domain,
                candidate,
                hold,
                &dual.rows,
                &covered.pieces[k],
                &line,
                &anchor,
            )
        } else {
            partition_floor(
                domain,
                candidate,
                hold,
                &dual.rows,
                &covered.pieces[k],
                &lines,
            )
        };
        least = next_minimum(k == 0, least, floor);
        k += 1;
    }
    Verdict::Established {
        checked: dual_value(&least, &dual.rows, &domain.bounds),
    }
}

/// Lower bound for inf_P E_P[log(X/H)]. Recompute the normalization from
/// the rows and covering breakpoints, ignoring the proposed normalization.
/// A positive lower bound establishes improvement for every feasible law.
/// Feasibility of the family itself requires a separate primal witness.
pub fn same_law_lower(
    domain: &FactoredDomain,
    candidate: &[Q],
    hold: &[Q],
    dual: &FactoredDual,
) -> Verdict<Q> {
    relative(domain, candidate, hold, dual, &[])
}

/// As above with a proposer-supplied partition of hold wealth.
pub fn same_law_partition_lower(
    domain: &FactoredDomain,
    candidate: &[Q],
    hold: &[Q],
    dual: &FactoredDual,
    regions: &[HoldRegion],
) -> Verdict<Q> {
    if regions.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    relative(domain, candidate, hold, dual, regions)
}

fn gains_everywhere(delta: &Q, cash: &[Q]) -> bool {
    let mut w = 0usize;
    while w < cash.len() {
        if !delta.mul(&cash[w]).is_positive() {
            return false;
        }
        w += 1;
    }
    true
}

fn scope_change(scope: &FactoredScope, candidate: &[Q], hold: &[Q]) -> (bool, bool) {
    let mut changed = false;
    let mut l = 0usize;
    while l < scope.legs.len() {
        let j = scope.legs[l].column;
        let delta = candidate[j].sub(&hold[j]);
        if !delta.is_zero() {
            if !gains_everywhere(&delta, &scope.legs[l].cash) {
                return (true, false);
            }
            changed = true;
        }
        l += 1;
    }
    (changed, true)
}

/// In this domain every singleton fill is reachable. Strict improvement
/// on every nonempty changed fill is therefore equivalent to a positive
/// increment on each changed leg in every world. No fill ties and a
/// vacuous portfolio change earns no certificate. Credal rows play no part.
pub fn contingent_surplus(domain: &FactoredDomain, candidate: &[Q], hold: &[Q]) -> Verdict<bool> {
    match check_domain(domain, candidate) {
        Verdict::Established { .. } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    match hold_range(domain, hold) {
        Verdict::Established { .. } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    let mut changed = false;
    let mut s = 0usize;
    while s < domain.scopes.len() {
        let (different, safe) = scope_change(&domain.scopes[s], candidate, hold);
        if !safe {
            return Verdict::Established { checked: false };
        }
        changed = changed || different;
        s += 1;
    }
    Verdict::Established { checked: changed }
}
