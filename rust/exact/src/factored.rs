//! Worst-case expected log-wealth bounds over the joint worlds of several scopes, checked one
//! scope at a time.
//!
//! A joint world picks one world in every scope and one fill bit for every leg of every scope.
//! Its wealth, in bankroll units, is
//! `W = free + Σ_s ( base_s[w_s] + Σ_{l in s} bit_l · x[column_l] · cash_l[w_s] )`
//! and its value is `log W + Σ_s continuation_s[w_s]`. A leg's bit says whether the leg filled;
//! a partial fill is a mixture of the two bits, which can only lower the expected logarithm
//! (Jensen), so a bound over mixtures is a bound over partial fills.
//!
//! The credal family is every law `P` over joint worlds with `Σ_ω P(ω) A_r(ω) >= b_r` for every
//! row `r`. A row's coefficient at a joint world is a sum over scopes of terms, each the product of
//! one world of its scope and the bits of a set of that scope's legs. No law makes two scopes
//! independent: the family ranges over every coupling of them.
//!
//! The lower certificate is a dual `(y0, y >= 0)` and breakpoints `z_0 < … < z_K` covering every
//! joint wealth. The secants through `(z_k, log⁻ z_k)` give a concave minorant `m <= log` on
//! `[z_0, z_K]`. The checker establishes `y0 + Σ_r y_r A_r(ω) <= m(W(ω)) + c(ω)` at every joint
//! world without listing them: on each secant `a + b z` the difference is a constant plus one term
//! per scope, each minimized over that scope's worlds and bits alone. So `y0 + Σ_r y_r b_r` is at
//! most the least expected log wealth of any law in the family (weak duality). Exact separation
//! can enumerate a coupled component. The relative checker instead bounds joint products by
//! affine inequalities, in linear work per piece and hold region in the sparse input size.
//!
//! The upper check takes a law on finitely many joint worlds, confirms it lies in the family, and
//! encloses its expected log wealth from above.

use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::logarithm::log_interval;
use crate::num::{Cmp, PosQ, Sign, Q};
use crate::opt::Opt;
use alloc::vec::Vec;

pub mod joint;
mod relative;
pub use relative::{
    check_factored_affine, contingent_surplus, same_law_lower, same_law_partition_lower, HoldRegion,
};

/// One leg of a scope: the portfolio column whose quantity scales it, and the cash one unit of
/// that column brings in bankroll units at each world of the scope when the leg fills.
#[derive(Clone, PartialEq, Eq)]
pub struct FactoredLeg {
    pub column: usize,
    pub cash: Vec<Q>,
}

/// One term of a credal row: `coefficient` at `world` of its scope, times the fill bits of
/// `legs` (indices into the scope's legs, strictly increasing; none for a world term).
#[derive(Clone, PartialEq, Eq)]
pub struct FactoredTerm {
    pub row: usize,
    pub world: usize,
    pub legs: Vec<usize>,
    pub coefficient: Q,
}

/// One scope: its worlds, the wealth held in it and the successor value at each world, its
/// legs, and its credal terms ordered by world, then row.
#[derive(Clone, PartialEq, Eq)]
pub struct FactoredScope {
    pub worlds: usize,
    pub base: Vec<Q>,
    pub continuation: Vec<Q>,
    pub legs: Vec<FactoredLeg>,
    pub terms: Vec<FactoredTerm>,
}

/// Every scope of one decision, the wealth no world changes, the right-hand side of every
/// credal row, and the number of portfolio columns.
#[derive(Clone, PartialEq, Eq)]
pub struct FactoredDomain {
    pub atoms: Vec<joint::JointAtom>,
    pub free_wealth: Q,
    pub scopes: Vec<FactoredScope>,
    pub bounds: Vec<Q>,
    pub columns: usize,
}

/// A lower certificate: the dual of the normalization, one nonnegative dual per credal row, and
/// the breakpoints of the logarithm's minorant.
#[derive(Clone, PartialEq, Eq)]
pub struct FactoredDual {
    pub normalization: Q,
    pub rows: Vec<Q>,
    pub breakpoints: Vec<Q>,
    pub log_terms: u64,
}

/// One joint world: a world of every scope, and a fill bit for every leg of every scope.
#[derive(Clone, PartialEq, Eq)]
pub struct FactoredPoint {
    pub worlds: Vec<usize>,
    pub fills: Vec<Vec<bool>>,
}

/// What the lower check established: the bound, and the range of joint wealth it covered.
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedFactored {
    pub lower: Q,
    pub wealth_min: Q,
    pub wealth_max: Q,
}

/// The least of one scope's part of a secant's dual difference, and a world and bits where
/// it is attained.
#[derive(Clone, PartialEq, Eq)]
pub struct ScopeMinimum {
    pub value: Q,
    pub world: usize,
    pub fills: Vec<bool>,
}

fn le(a: &Q, b: &Q) -> bool {
    !matches!(a.compare(b), Cmp::Greater)
}

fn lt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less)
}

fn positive(q: &Q) -> Opt<PosQ> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Opt::Some {
            value: size.clone(),
        },
        Q::Zero | Q::Of { .. } => Opt::None,
    }
}

/// A term's legs name legs of its scope, strictly increasing.
fn legs_ordered(legs: &[usize], count: usize) -> bool {
    let mut k = 0usize;
    while k < legs.len() {
        if legs[k] >= count || (k > 0 && legs[k - 1] >= legs[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// Each leg names a column of the domain and states its cash at every world of its scope.
fn check_scope_legs(scope: &FactoredScope, columns: usize) -> Verdict<bool> {
    let mut l = 0usize;
    while l < scope.legs.len() {
        if scope.legs[l].column >= columns {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
        if scope.legs[l].cash.len() != scope.worlds {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
        l += 1;
    }
    Verdict::Established { checked: true }
}

/// Whether term `t` comes after the term before it in world-then-row order.
fn term_follows(scope: &FactoredScope, t: usize) -> bool {
    t == 0
        || scope.terms[t - 1].world < scope.terms[t].world
        || (scope.terms[t - 1].world == scope.terms[t].world
            && scope.terms[t - 1].row <= scope.terms[t].row)
}

/// Each term names a row, a world and legs of its scope, in world-then-row order.
fn check_scope_terms(scope: &FactoredScope, rows: usize) -> Verdict<bool> {
    let mut t = 0usize;
    while t < scope.terms.len() {
        if scope.terms[t].row >= rows || scope.terms[t].world >= scope.worlds {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
        if !legs_ordered(&scope.terms[t].legs, scope.legs.len()) || !term_follows(scope, t) {
            return Verdict::Rejected {
                reason: RejectReason::SparseCoordinateOrder,
            };
        }
        t += 1;
    }
    Verdict::Established { checked: true }
}

/// Structural checks of one scope against the domain's rows and columns.
fn check_scope(scope: &FactoredScope, rows: usize, columns: usize) -> Verdict<bool> {
    if scope.worlds == 0 {
        return Verdict::Rejected {
            reason: RejectReason::EmptyWorldSet,
        };
    }
    if scope.base.len() != scope.worlds || scope.continuation.len() != scope.worlds {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_scope_legs(scope, columns) {
        Verdict::Established { .. } => check_scope_terms(scope, rows),
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Verdict::Refuted {
            kind,
            loc,
            violation,
        },
    }
}

/// Every entry is nonnegative.
fn nonnegative(candidate: &[Q]) -> bool {
    let mut j = 0usize;
    while j < candidate.len() {
        if candidate[j].is_negative() {
            return false;
        }
        j += 1;
    }
    true
}

/// Every scope passes its structural checks.
fn check_scopes(domain: &FactoredDomain) -> Verdict<bool> {
    let mut s = 0usize;
    while s < domain.scopes.len() {
        match check_scope(&domain.scopes[s], domain.bounds.len(), domain.columns) {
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
        s += 1;
    }
    Verdict::Established { checked: true }
}

/// Structural checks of the whole domain and a candidate.
pub fn check_domain(domain: &FactoredDomain, candidate: &[Q]) -> Verdict<bool> {
    if domain.scopes.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if candidate.len() != domain.columns || !joint::valid(domain) {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !nonnegative(candidate) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    check_scopes(domain)
}

/// The least and greatest wealth one scope contributes over its worlds and bits.
fn scope_wealth_range(scope: &FactoredScope, candidate: &[Q]) -> (Q, Q) {
    let (mut least, mut most) = world_wealth_range(scope, candidate, 0);
    let mut w = 1usize;
    while w < scope.worlds {
        let (low, high) = world_wealth_range(scope, candidate, w);
        least = least.min(&low);
        most = most.max(&high);
        w += 1;
    }
    (least, most)
}

/// The least and greatest wealth one scope contributes at one of its worlds, over its bits.
fn world_wealth_range(scope: &FactoredScope, candidate: &[Q], w: usize) -> (Q, Q) {
    let mut low = scope.base[w].clone();
    let mut high = scope.base[w].clone();
    let mut l = 0usize;
    while l < scope.legs.len() {
        let amount = candidate[scope.legs[l].column].mul(&scope.legs[l].cash[w]);
        let loses = amount.is_negative();
        low = if loses { low.add(&amount) } else { low };
        high = if loses { high } else { high.add(&amount) };
        l += 1;
    }
    (low, high)
}

/// The least and greatest wealth over every joint world.
pub fn wealth_range(domain: &FactoredDomain, candidate: &[Q]) -> (Q, Q) {
    let mut least = domain.free_wealth.clone();
    let mut most = domain.free_wealth.clone();
    let mut s = 0usize;
    while s < domain.scopes.len() {
        let (low, high) = scope_wealth_range(&domain.scopes[s], candidate);
        least = least.add(&low);
        most = most.add(&high);
        s += 1;
    }
    (least, most)
}

/// Relabel every leg carrying `from` to `to`.
fn relabel(labels: Vec<usize>, from: usize, to: usize) -> Vec<usize> {
    let mut labels = labels;
    let mut l = 0usize;
    while l < labels.len() {
        let current = labels[l];
        labels[l] = if current == from { to } else { current };
        l += 1;
    }
    labels
}

/// Advance a binary counter over `bits`, and whether it moved on: false once every assignment
/// has been visited (the counter has carried out of its last bit, back to all false).
fn next_assignment(bits: Vec<bool>) -> (bool, Vec<bool>) {
    let mut bits = bits;
    let mut carry = true;
    let mut k = 0usize;
    while carry && k < bits.len() {
        if bits[k] {
            bits[k] = false;
            k += 1;
        } else {
            bits[k] = true;
            carry = false;
        }
    }
    (!carry, bits)
}

/// Whether every leg of `legs` is set in `fills`.
fn all_set(fills: &[bool], legs: &[usize]) -> bool {
    let mut k = 0usize;
    while k < legs.len() {
        if !fills[legs[k]] {
            return false;
        }
        k += 1;
    }
    true
}

/// Each leg's part of a secant at one world: `slope · x[column] · cash[world]`.
fn leg_linear(scope: &FactoredScope, world: usize, slope: &Q, candidate: &[Q]) -> Vec<Q> {
    let mut linear = Vec::new();
    let mut l = 0usize;
    while l < scope.legs.len() {
        linear.push(
            slope
                .mul(&candidate[scope.legs[l].column])
                .mul(&scope.legs[l].cash[world]),
        );
        l += 1;
    }
    linear
}

/// Fold the world's terms of no leg into `constant` and of one leg into that leg's linear part,
/// each weighed `-y_row · coefficient`.
fn fold_unary_terms(
    scope: &FactoredScope,
    first: usize,
    last: usize,
    duals: &[Q],
    constant: Q,
    linear: Vec<Q>,
) -> (Q, Vec<Q>) {
    let mut linear = linear;
    let mut constant = constant;
    let mut t = first;
    while t < last {
        let weight = duals[scope.terms[t].row]
            .mul(&scope.terms[t].coefficient)
            .neg();
        let width = scope.terms[t].legs.len();
        constant = if width == 0 { constant.add(&weight) } else { constant };
        if width == 1 {
            let k = scope.terms[t].legs[0];
            linear[k] = linear[k].add(&weight);
        }
        t += 1;
    }
    (constant, linear)
}

/// Whether any of a world's terms couples more than one leg, and the labels joining the legs
/// those terms couple.
fn couple_legs(scope: &FactoredScope, first: usize, last: usize, labels: Vec<usize>) -> (bool, Vec<usize>) {
    let mut labels = labels;
    let mut coupled = false;
    let mut t = first;
    while t < last {
        if scope.terms[t].legs.len() > 1 {
            coupled = true;
            labels = join_term(&scope.terms[t].legs, labels);
        }
        t += 1;
    }
    (coupled, labels)
}

/// Give every leg of one term the label of its first.
fn join_term(legs: &[usize], labels: Vec<usize>) -> Vec<usize> {
    let mut labels = labels;
    let to = labels[legs[0]];
    let mut k = 1usize;
    while k < legs.len() {
        let from = labels[legs[k]];
        labels = relabel(labels, from, to);
        k += 1;
    }
    labels
}

/// How many legs carry `label`.
fn label_count(labels: &[usize], label: usize) -> usize {
    let mut count = 0usize;
    let mut l = 0usize;
    while l < labels.len() {
        count = if labels[l] == label { count + 1 } else { count };
        l += 1;
    }
    count
}

/// Every leg no coupling term reaches fills exactly where its linear part is negative: the
/// least of those legs' parts, added to `constant`, and the fills.
fn alone_minimum(linear: &[Q], labels: &[usize], constant: Q) -> (Q, Vec<bool>) {
    let mut value = constant;
    let mut fills = Vec::new();
    let mut l = 0usize;
    while l < linear.len() {
        let take = label_count(labels, labels[l]) == 1 && linear[l].is_negative();
        value = if take { value.add(&linear[l]) } else { value };
        fills.push(take);
        l += 1;
    }
    (value, fills)
}

/// The legs carrying `label`.
fn members_of(labels: &[usize], label: usize) -> Vec<usize> {
    let mut members = Vec::new();
    let mut l = 0usize;
    while l < labels.len() {
        if labels[l] == label {
            members.push(l);
        }
        l += 1;
    }
    members
}

/// `fills` with each member set to its bit.
fn with_bits(fills: &[bool], members: &[usize], bits: &[bool]) -> Vec<bool> {
    let mut trial = Vec::new();
    let mut l = 0usize;
    while l < fills.len() {
        trial.push(fills[l]);
        l += 1;
    }
    let mut k = 0usize;
    while k < members.len() {
        trial[members[k]] = bits[k];
        k += 1;
    }
    trial
}

/// The members' linear parts where their bits are set.
fn bits_linear(linear: &[Q], members: &[usize], bits: &[bool]) -> Q {
    let mut part = Q::zero();
    let mut k = 0usize;
    while k < members.len() {
        part = if bits[k] { part.add(&linear[members[k]]) } else { part };
        k += 1;
    }
    part
}

/// The coupling terms of the component labelled `root` that `trial` sets, weighed
/// `-y_row · coefficient`.
#[allow(clippy::too_many_arguments)]
fn coupling_part(
    scope: &FactoredScope,
    first: usize,
    last: usize,
    duals: &[Q],
    labels: &[usize],
    root: usize,
    trial: &[bool],
) -> Q {
    let mut part = Q::zero();
    let mut t = first;
    while t < last {
        let counted = scope.terms[t].legs.len() > 1
            && labels[scope.terms[t].legs[0]] == root
            && all_set(trial, &scope.terms[t].legs);
        part = if counted {
            part.sub(&duals[scope.terms[t].row].mul(&scope.terms[t].coefficient))
        } else {
            part
        };
        t += 1;
    }
    part
}

/// The least over every assignment of one coupled component's bits of its linear and coupling
/// parts, and the assignment.
#[allow(clippy::too_many_arguments)]
fn component_minimum(
    scope: &FactoredScope,
    first: usize,
    last: usize,
    duals: &[Q],
    linear: &[Q],
    labels: &[usize],
    root: usize,
    members: &[usize],
    fills: &[bool],
) -> (Q, Vec<bool>) {
    let mut bits = Vec::new();
    let mut k = 0usize;
    while k < members.len() {
        bits.push(false);
        k += 1;
    }
    let mut best = Q::zero();
    let mut best_bits = bits.clone();
    let mut visited = false;
    let mut more = true;
    while more {
        let trial = with_bits(fills, members, &bits);
        let part = bits_linear(linear, members, &bits)
            .add(&coupling_part(scope, first, last, duals, labels, root, &trial));
        let better = !visited || lt(&part, &best);
        best = if better { part.clone() } else { best };
        best_bits = if better { bits.clone() } else { best_bits };
        visited = true;
        let (moved, advanced) = next_assignment(bits);
        more = moved;
        bits = advanced;
    }
    (best, best_bits)
}

/// Every coupled component's least, added to `value`, with its bits written into `fills`.
#[allow(clippy::too_many_arguments)]
fn components_minimum(
    scope: &FactoredScope,
    first: usize,
    last: usize,
    duals: &[Q],
    linear: &[Q],
    labels: &[usize],
    value: Q,
    fills: Vec<bool>,
) -> (Q, Vec<bool>) {
    let mut value = value;
    let mut fills = fills;
    let mut root = 0usize;
    while root < labels.len() {
        let members = members_of(labels, root);
        if members.len() > 1 {
            let (best, bits) = component_minimum(
                scope, first, last, duals, linear, labels, root, &members, &fills,
            );
            value = value.add(&best);
            fills = with_bits(&fills, &members, &bits);
        }
        root += 1;
    }
    (value, fills)
}

/// The least over the bits of one scope at one world of
/// `slope·(base + Σ bit·x·cash) + continuation − Σ_terms y_row·coefficient·Π bits`,
/// with the terms at that world being `scope.terms[first..last]`.
fn world_minimum(
    scope: &FactoredScope,
    world: usize,
    first: usize,
    last: usize,
    slope: &Q,
    candidate: &[Q],
    duals: &[Q],
) -> (Q, Vec<bool>) {
    let n = scope.legs.len();
    let linear = leg_linear(scope, world, slope, candidate);
    let start = slope.mul(&scope.base[world]).add(&scope.continuation[world]);
    let (constant, linear) = fold_unary_terms(scope, first, last, duals, start, linear);
    let mut labels = Vec::new();
    let mut l = 0usize;
    while l < n {
        labels.push(l);
        l += 1;
    }
    let (coupled, labels) = couple_legs(scope, first, last, labels);
    let (value, fills) = alone_minimum(&linear, &labels, constant);
    if !coupled {
        return (value, fills);
    }
    components_minimum(scope, first, last, duals, &linear, &labels, value, fills)
}

/// One past the last of the terms at `world`, scanning from `first` (terms are in world order).
fn world_terms_end(scope: &FactoredScope, first: usize, world: usize) -> usize {
    let mut t = first;
    while t < scope.terms.len() && scope.terms[t].world == world {
        t += 1;
    }
    t
}

/// The first of the terms at or after `world`, scanning from the start (terms are in world
/// order).
fn world_terms_start(scope: &FactoredScope, world: usize) -> usize {
    let mut t = 0usize;
    while t < scope.terms.len() && scope.terms[t].world < world {
        t += 1;
    }
    t
}

/// One world's least: [`world_minimum`]'s value alone.
#[allow(clippy::too_many_arguments)]
fn world_least(
    scope: &FactoredScope,
    world: usize,
    first: usize,
    last: usize,
    slope: &Q,
    candidate: &[Q],
    duals: &[Q],
) -> Q {
    let (value, fills) = world_minimum(scope, world, first, last, slope, candidate, duals);
    let _ = fills.len();
    value
}

/// The world of a scope where its part of a secant's dual difference is least, and that least.
/// The scope has at least one world.
fn scope_argmin(scope: &FactoredScope, slope: &Q, candidate: &[Q], duals: &[Q]) -> (usize, Q) {
    let mut t = world_terms_end(scope, 0, 0);
    let mut best_value = world_least(scope, 0, 0, t, slope, candidate, duals);
    let mut best_world = 0usize;
    let mut w = 1usize;
    while w < scope.worlds {
        let first = t;
        t = world_terms_end(scope, first, w);
        let value = world_least(scope, w, first, t, slope, candidate, duals);
        let better = lt(&value, &best_value);
        best_world = if better { w } else { best_world };
        best_value = if better { value.clone() } else { best_value };
        w += 1;
    }
    (best_world, best_value)
}

/// Minimize the fills at the given world of a checked scope.
pub fn at_world(scope:&FactoredScope, world:usize, slope:&Q, candidate:&[Q], duals:&[Q]) -> ScopeMinimum {
    let first = world_terms_start(scope,world);
    let last = world_terms_end(scope,first,world);
    let (value,fills) = world_minimum(scope,world,first,last,slope,candidate,duals);
    ScopeMinimum {value,world,fills}
}

/// The least of one scope's part of a secant's dual difference over its worlds and bits:
/// `min_{w, bits} slope·(base[w] + Σ bit·x·cash[w]) + continuation[w] − Σ_r y_r A_r(w, bits)`,
/// and a world and bits attaining it. The scope must have passed [`check_domain`].
pub fn scope_minimum(
    scope: &FactoredScope,
    slope: &Q,
    candidate: &[Q],
    duals: &[Q],
) -> ScopeMinimum {
    if scope.worlds == 0 {
        return ScopeMinimum {
            value: Q::zero(),
            world: 0,
            fills: Vec::new(),
        };
    }
    let (world, least) = scope_argmin(scope, slope, candidate, duals);
    let _ = least.is_zero();
    at_world(scope, world, slope, candidate, duals)
}

/// One secant of the minorant: intercept and slope through the lower logarithms of two
/// breakpoints.
fn secant(left: &Q, right: &Q, terms: u64) -> Opt<(Q, Q)> {
    let low = match log_interval(left, terms) {
        Opt::Some { value } => value.lower.clone(),
        Opt::None => return Opt::None,
    };
    let high = match log_interval(right, terms) {
        Opt::Some { value } => value.lower.clone(),
        Opt::None => return Opt::None,
    };
    let width = match positive(&right.sub(left)) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    let slope = high.sub(&low).over(Sign::Pos, &width);
    let intercept = low.sub(&slope.mul(left));
    Opt::Some {
        value: (intercept, slope),
    }
}

/// The secants of the minorant on `breakpoints`, or why the breakpoints cannot carry one.
pub fn secants(breakpoints: &[Q], terms: u64) -> Verdict<Vec<(Q, Q)>> {
    if breakpoints.len() <= 1 {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if !breakpoints[0].is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::LogDomain,
        };
    }
    let mut out = Vec::new();
    let mut k = 1usize;
    while k < breakpoints.len() {
        if !lt(&breakpoints[k - 1], &breakpoints[k]) {
            return Verdict::Rejected {
                reason: RejectReason::KnotsNotOrdered,
            };
        }
        match secant(&breakpoints[k - 1], &breakpoints[k], terms) {
            Opt::Some { value } => out.push(value),
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::LogDomain,
                }
            }
        }
        k += 1;
    }
    Verdict::Established { checked: out }
}

/// The least over every joint world of one secant's dual difference,
/// `intercept + slope·free + Σ_s scope_minimum_s(slope)`.
pub fn secant_minimum(
    domain: &FactoredDomain,
    intercept: &Q,
    slope: &Q,
    candidate: &[Q],
    duals: &[Q],
) -> Q {
    let base = intercept.add(&slope.mul(&domain.free_wealth));
    let mut rows = Vec::new();
    let mut s = 0usize;
    while s < domain.scopes.len() {
        let scope = &domain.scopes[s];
        let mut values = Vec::new();
        let mut w = 0usize;
        let mut first = 0usize;
        while w < scope.worlds {
            let last = world_terms_end(scope, first, w);
            values.push(world_least(scope,w,first,last,slope,candidate,duals));
            first = last;
            w += 1;
        }
        rows.push(values);
        s += 1;
    }
    base.add(&joint::minimum(&domain.atoms,duals,&rows))
}

/// The dual holds on every secant: `y0` is at most each secant's least dual difference.
fn check_pieces(
    domain: &FactoredDomain,
    pieces: &[(Q, Q)],
    candidate: &[Q],
    dual: &FactoredDual,
) -> Verdict<bool> {
    let mut k = 0usize;
    while k < pieces.len() {
        let (intercept, slope) = &pieces[k];
        let least = secant_minimum(domain, intercept, slope, candidate, &dual.rows);
        if !le(&dual.normalization, &least) {
            return Verdict::Refuted {
                kind: WitnessKind::LpDualInfeasible,
                loc: WitnessLoc::Index { index: k },
                violation: dual.normalization.sub(&least),
            };
        }
        k += 1;
    }
    Verdict::Established { checked: true }
}

/// `y0 + Σ_r y_r b_r`.
fn dual_value(normalization: &Q, rows: &[Q], bounds: &[Q]) -> Q {
    let mut lower = normalization.clone();
    let mut r = 0usize;
    while r < rows.len() && r < bounds.len() {
        lower = lower.add(&rows[r].mul(&bounds[r]));
        r += 1;
    }
    lower
}

struct CoveredSecants {
    pieces: Vec<(Q, Q)>,
    wealth_min: Q,
    wealth_max: Q,
}

fn covered_secants(
    domain: &FactoredDomain,
    candidate: &[Q],
    dual: &FactoredDual,
) -> Verdict<CoveredSecants> {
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
    if dual.rows.len() != domain.bounds.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !nonnegative(&dual.rows) {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let (wealth_min, wealth_max) = wealth_range(domain, candidate);
    if !wealth_min.is_positive() {
        return Verdict::Refuted {
            kind: WitnessKind::NonPositiveWealth,
            loc: WitnessLoc::Index { index: 0 },
            violation: wealth_min.neg(),
        };
    }
    let last = dual.breakpoints.len();
    if last <= 1
        || lt(&wealth_min, &dual.breakpoints[0])
        || lt(&dual.breakpoints[last - 1], &wealth_max)
    {
        return Verdict::Rejected {
            reason: RejectReason::LogDomain,
        };
    }
    let pieces = match secants(&dual.breakpoints, dual.log_terms) {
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
    Verdict::Established {
        checked: CoveredSecants {
            pieces,
            wealth_min,
            wealth_max,
        },
    }
}

/// Establish `y0 + Σ_r y_r b_r` as a lower bound on the least expected value of
/// `log W + continuation` over every law of the credal family, at `candidate`.
pub fn check_factored_lower(
    domain: &FactoredDomain,
    candidate: &[Q],
    dual: &FactoredDual,
) -> Verdict<CheckedFactored> {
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
    match check_pieces(domain, &covered.pieces, candidate, dual) {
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
    let lower = dual_value(&dual.normalization, &dual.rows, &domain.bounds);
    Verdict::Established {
        checked: CheckedFactored {
            lower,
            wealth_min: covered.wealth_min,
            wealth_max: covered.wealth_max,
        },
    }
}

/// Whether a point names a world and a bit for every leg of every scope.
fn point_fits(domain: &FactoredDomain, point: &FactoredPoint) -> bool {
    if point.worlds.len() != domain.scopes.len() || point.fills.len() != domain.scopes.len() {
        return false;
    }
    let mut s = 0usize;
    while s < domain.scopes.len() {
        if point.worlds[s] >= domain.scopes[s].worlds
            || point.fills[s].len() != domain.scopes[s].legs.len()
        {
            return false;
        }
        s += 1;
    }
    true
}

/// One scope's wealth at its world and bits of a point.
fn scope_wealth(scope: &FactoredScope, candidate: &[Q], w: usize, fills: &[bool]) -> Q {
    let mut wealth = scope.base[w].clone();
    let mut l = 0usize;
    while l < scope.legs.len() {
        wealth = if fills[l] {
            wealth.add(&candidate[scope.legs[l].column].mul(&scope.legs[l].cash[w]))
        } else {
            wealth
        };
        l += 1;
    }
    wealth
}

/// `rows` with one scope's terms at its world and bits of a point added.
fn scope_activity(
    scope: &FactoredScope,
    w: usize,
    fills: &[bool],
    mass: &Q,
    rows: Vec<Q>,
) -> Vec<Q> {
    let mut rows = rows;
    let mut t = world_terms_start(scope, w);
    while t < scope.terms.len() && scope.terms[t].world == w {
        if all_set(fills, &scope.terms[t].legs) {
            let row = scope.terms[t].row;
            rows[row] = rows[row].add(&mass.mul(&scope.terms[t].coefficient));
        }
        t += 1;
    }
    rows
}

/// The wealth and continuation of one joint world at `candidate`, and its activity in every
/// credal row; `None` where the point does not name a world and bits of every scope.
pub fn point_value(
    domain: &FactoredDomain,
    candidate: &[Q],
    point: &FactoredPoint,
) -> Opt<(Q, Q, Vec<Q>)> {
    if !point_fits(domain, point) || !joint::valid(domain) {
        return Opt::None;
    }
    let mut wealth = domain.free_wealth.clone();
    let mut continuation = Q::zero();
    let mut rows = Vec::new();
    let mut r = 0usize;
    while r < domain.bounds.len() {
        rows.push(Q::zero());
        r += 1;
    }
    let mut s = 0usize;
    while s < domain.scopes.len() {
        let scope = &domain.scopes[s];
        let w = point.worlds[s];
        wealth = wealth.add(&scope_wealth(scope, candidate, w, &point.fills[s]));
        continuation = continuation.add(&scope.continuation[w]);
        rows = scope_activity(scope, w, &point.fills[s], &Q::one(), rows);
        s += 1;
    }
    Opt::Some {
        value: (
            wealth,
            continuation,
            joint::activity(&domain.atoms, &point.worlds, &Q::one(), rows),
        ),
    }
}

fn cumulative_mass(law: &[Q]) -> Vec<Q> {
    let mut sums = Vec::new();
    sums.push(Q::zero());
    let mut j = 0usize;
    while j < law.len() {
        let total = sums[j].add(&law[j]);
        sums.push(total);
        j += 1;
    }
    sums
}

fn same_fills(left: &[bool], right: &[bool]) -> bool {
    let mut i = 0usize;
    while i < left.len() && i < right.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    left.len() == right.len()
}

fn support_fits(domain: &FactoredDomain, support: &[FactoredPoint]) -> bool {
    let mut p = 0usize;
    while p < support.len() {
        if !point_fits(domain, &support[p]) {
            return false;
        }
        p += 1;
    }
    true
}

/// Adjacent points can differ in other scopes while keeping this world's
/// entire fill vector. All inputs, including zero-mass points, were checked.
fn run_end(support: &[FactoredPoint], scope: usize, first: usize) -> usize {
    let mut end = first + 1;
    while end < support.len() {
        if support[end].worlds[scope] != support[first].worlds[scope]
            || !same_fills(&support[end].fills[scope], &support[first].fills[scope])
        {
            return end;
        }
        end += 1;
    }
    end
}

/// Linear activity and continuation use a run's total probability.
/// Wealth changes by the difference between successive local values.
/// Summing those differences through j reconstructs the full joint wealth
/// at j before any logarithm. Joint predicates still see every point.
fn scope_runs(
    scope: &FactoredScope,
    s: usize,
    candidate: &[Q],
    support: &[FactoredPoint],
    cumulative: &[Q],
    mut changes: Vec<Q>,
    mut activity: Vec<Q>,
) -> (Vec<Q>, Vec<Q>, Q) {
    let mut upper = Q::zero();
    let mut previous = Q::zero();
    let mut first = 0usize;
    while first < support.len() {
        let end = run_end(support, s, first);
        let mass = cumulative[end].sub(&cumulative[first]);
        let w = support[first].worlds[s];
        let value = scope_wealth(scope, candidate, w, &support[first].fills[s]);
        changes[first] = changes[first].add(&value.sub(&previous));
        previous = value;
        upper = upper.add(&mass.mul(&scope.continuation[w]));
        activity = scope_activity(scope, w, &support[first].fills[s], &mass, activity);
        first = end;
    }
    (changes, activity, upper)
}

fn active_end(domain: &FactoredDomain, a: usize, support: &[FactoredPoint], first: usize) -> usize {
    let mut end = first + 1;
    while end < support.len() {
        if !joint::active(&domain.atoms[a].tests, &support[end].worlds) {
            return end;
        }
        end += 1;
    }
    end
}

fn atom_probability(
    domain: &FactoredDomain,
    a: usize,
    support: &[FactoredPoint],
    cumulative: &[Q],
) -> Q {
    let mut probability = Q::zero();
    let mut start = 0usize;
    while start < support.len() {
        if joint::active(&domain.atoms[a].tests, &support[start].worlds) {
            let stop = active_end(domain, a, support, start);
            probability = probability.add(&cumulative[stop].sub(&cumulative[start]));
            start = stop;
        } else {
            start += 1;
        }
    }
    probability
}

fn wealth_end(changes: &[Q], first: usize) -> usize {
    let mut end = first + 1;
    while end < changes.len() {
        if !changes[end].is_zero() {
            return end;
        }
        end += 1;
    }
    end
}

fn law_value(
    domain: &FactoredDomain,
    candidate: &[Q],
    support: &[FactoredPoint],
    cumulative: &[Q],
    terms: u64,
) -> Verdict<(Q, Vec<Q>)> {
    let mut activity = Vec::new();
    let mut r = 0usize;
    while r < domain.bounds.len() {
        activity.push(Q::zero());
        r += 1;
    }
    let mut changes = Vec::new();
    let mut i = 0usize;
    while i < support.len() {
        changes.push(Q::zero());
        i += 1;
    }
    let mut upper = Q::zero();
    let mut s = 0usize;
    while s < domain.scopes.len() {
        let (next_changes, next_activity, value) = scope_runs(
            &domain.scopes[s], s, candidate, support, cumulative, changes, activity,
        );
        changes = next_changes;
        activity = next_activity;
        upper = upper.add(&value);
        s += 1;
    }
    // A conjunction contributes its coefficient times the mass of
    // its true runs. The predicate still sees the complete joint world.
    let mut a = 0usize;
    while a < domain.atoms.len() {
        let atom = &domain.atoms[a];
        let probability = atom_probability(domain, a, support, cumulative);
        activity[atom.row] = activity[atom.row].add(&probability.mul(&atom.coefficient));
        a += 1;
    }
    let mut wealth = domain.free_wealth.clone();
    let mut j = 0usize;
    while j < support.len() {
        wealth = wealth.add(&changes[j]);
        let end = wealth_end(&changes, j);
        let log = match log_interval(&wealth, terms) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Refuted {
                    kind: WitnessKind::NonPositiveWealth,
                    loc: WitnessLoc::Index { index: j },
                    violation: wealth.neg(),
                }
            }
        };
        upper = upper.add(&cumulative[end].sub(&cumulative[j]).mul(&log.upper));
        j = end;
    }
    Verdict::Established {
        checked: (upper, activity),
    }
}

/// The law meets every row: `activity_r >= b_r`.
fn rows_met(activity: &[Q], bounds: &[Q]) -> Verdict<bool> {
    let mut r = 0usize;
    while r < activity.len() && r < bounds.len() {
        if lt(&activity[r], &bounds[r]) {
            return Verdict::Refuted {
                kind: WitnessKind::InvalidProbabilityProjection,
                loc: WitnessLoc::Index { index: r },
                violation: bounds[r].sub(&activity[r]),
            };
        }
        r += 1;
    }
    Verdict::Established { checked: true }
}

/// Confirm that `law` on `support` lies in the credal family and enclose its expected value of
/// `log W + continuation` at `candidate` from above: an upper bound on the least over the family.
pub fn check_factored_upper(
    domain: &FactoredDomain,
    candidate: &[Q],
    support: &[FactoredPoint],
    law: &[Q],
    terms: u64,
) -> Verdict<Q> {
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
    if support.is_empty() || support.len() != law.len() || !support_fits(domain, support) {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !nonnegative(law) {
        return Verdict::Rejected { reason: RejectReason::InvalidProbabilityLaw };
    }
    let cumulative = cumulative_mass(law);
    if !matches!(cumulative[law.len()].compare(&Q::one()), Cmp::Equal) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidProbabilityLaw,
        };
    }
    let (upper, activity) = match law_value(domain, candidate, support, &cumulative, terms) {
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
    match rows_met(&activity, &domain.bounds) {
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
    Verdict::Established { checked: upper }
}
