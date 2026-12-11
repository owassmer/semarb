//! Implication certificates on the original continuous state and source event relation.
//!
//! Linear state coefficients are combined before enclosure. Cash and inventory therefore
//! remain unbounded when the source leaves them unbounded; a finite proof partition never
//! becomes a replacement state space. Every split covers its entire parent region.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::certificate::{RejectReason, Verdict};
use crate::num::{Cmp, Q};
use crate::opt::Opt;
use crate::policy_interval::ScalarInterval;
use crate::policy_normalization::normalized_interval;
use crate::policy_operator::{
    add_expression, cash_surpluses, constant_expression, posting_expression, substitute_expression,
    subtract_expression, SymbolicPath, SymbolicTransition,
};

/// `sum coefficients[i] * state[i] + remainder >= 0`. The remainder retains its original
/// shared world coordinates and may be nonlinear, piecewise or rounded.
#[derive(Clone)]
pub struct StateConstraint {
    pub coefficients: Vec<Q>,
    pub remainder: ScalarExpr<usize>,
}

/// A cover is a proof object, not a discretization. Both sides of every split are checked,
/// including its boundary. An unbounded coordinate cannot be clipped to a finite interval.
pub enum ImplicationProof {
    Region {
        multipliers: Vec<Q>,
    },
    Split {
        coordinate: usize,
        at: Q,
        lower: Box<ImplicationProof>,
        upper: Box<ImplicationProof>,
    },
    /// The two bounds are first established under the unchanged parent premises and box.
    /// Only the child may use their intersection. A source state remains unbounded unless
    /// an actual implication proves the narrower conditional enclosure.
    Bounds {
        coordinate: usize,
        interval: ScalarInterval,
        lower: Box<ImplicationProof>,
        upper: Box<ImplicationProof>,
        child: Box<ImplicationProof>,
    },
    /// Both closed halfspaces cover the original unbounded domain. Matching source
    /// conditionals are rewritten within each child; the otherwise proof covers a
    /// conservative closure, but its transfer to the parent is used only when left>right.
    Condition {
        left: ScalarExpr<usize>,
        right: ScalarExpr<usize>,
        when_le: Box<ImplicationProof>,
        otherwise: Box<ImplicationProof>,
    },
}

impl Clone for ImplicationProof {
    fn clone(&self) -> Self {
        match self {
            Self::Region { multipliers } => Self::Region {
                multipliers: multipliers.clone(),
            },
            Self::Split {
                coordinate,
                at,
                lower,
                upper,
            } => Self::Split {
                coordinate: *coordinate,
                at: at.clone(),
                lower: lower.clone(),
                upper: upper.clone(),
            },
            Self::Bounds {
                coordinate,
                interval,
                lower,
                upper,
                child,
            } => Self::Bounds {
                coordinate: *coordinate,
                interval: interval.clone(),
                lower: lower.clone(),
                upper: upper.clone(),
                child: child.clone(),
            },
            Self::Condition {
                left,
                right,
                when_le,
                otherwise,
            } => Self::Condition {
                left: left.clone(),
                right: right.clone(),
                when_le: when_le.clone(),
                otherwise: otherwise.clone(),
            },
        }
    }
}

/// The source identifies exactly which state coordinate each event can change. Coordinates
/// absent here retain their value; their identity is not replaced by a marginal enclosure.
#[derive(Clone)]
pub struct InvariantEvent {
    pub updated: Vec<usize>,
    pub transition: SymbolicTransition,
    pub cash: Vec<CashMaintenance>,
}

#[derive(Clone)]
pub struct CashMaintenance {
    /// Global state coordinate, also present in this event's updated coordinates.
    pub coordinate: usize,
    /// Source maintenance before and after every native posting prefix.
    pub required: Vec<ScalarExpr<usize>>,
}

#[derive(Clone)]
pub struct InvariantProgram {
    pub dimension: usize,
    pub state: Vec<usize>,
    /// Original source relation at the decision cut. Exact observations are equalities;
    /// an unobserved world coordinate is not assigned a fabricated initial number.
    pub initial: Vec<StateConstraint>,
    pub bounds: Vec<Opt<ScalarInterval>>,
    pub premises: Vec<StateConstraint>,
    pub events: Vec<InvariantEvent>,
    /// The source-owned bankroll functional. The certificate cannot replace its numeraire.
    pub wealth: StateConstraint,
}

#[derive(Clone)]
pub struct InvariantWitness {
    pub invariants: Vec<StateConstraint>,
    pub positive_wealth_floor: Q,
    /// Initial invariants, then every event's successor invariants and native cash prefixes.
    pub proofs: Vec<ImplicationProof>,
}

#[derive(Clone)]
pub struct Implication {
    pub target: StateConstraint,
    pub premises: Vec<StateConstraint>,
    pub bounds: Vec<Opt<ScalarInterval>>,
}

fn contains_index(indices: &[usize], index: usize) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < indices.len() {
        found |= indices[i] == index;
        i += 1;
    }
    found
}

fn index_position(indices: &[usize], index: usize) -> Opt<usize> {
    let mut i = 0;
    let mut position = Opt::None;
    while i < indices.len() {
        if indices[i] == index {
            position = Opt::Some { value: i };
        }
        i += 1;
    }
    position
}

/// Information admissibility for a policy/state predicate: every named coordinate must
/// belong to the recorded state, rather than a future fill, price or cash-release outcome.
pub fn state_expression(expression: &ScalarExpr<usize>, state: &[usize]) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name } => contains_index(state, *name),
        ScalarExpr::Neg { a } | ScalarExpr::Round { a, .. } => state_expression(a, state),
        ScalarExpr::Add { a, b }
        | ScalarExpr::Mul { a, b }
        | ScalarExpr::Least { a, b }
        | ScalarExpr::Greatest { a, b } => state_expression(a, state) && state_expression(b, state),
        ScalarExpr::DivOr { a, b, otherwise } => {
            state_expression(a, state)
                && state_expression(b, state)
                && state_expression(otherwise, state)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            state_expression(a, state)
                && state_expression(b, state)
                && state_expression(when_le, state)
                && state_expression(otherwise, state)
        }
    }
}

/// Every input must name a coordinate of the original shared source environment. This is
/// distinct from state observability: valid future fill/release inputs remain admissible here.
pub fn expression_in_dimension(expression: &ScalarExpr<usize>, dimension: usize) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name } => *name < dimension,
        ScalarExpr::Neg { a } | ScalarExpr::Round { a, .. } => {
            expression_in_dimension(a, dimension)
        }
        ScalarExpr::Add { a, b }
        | ScalarExpr::Mul { a, b }
        | ScalarExpr::Least { a, b }
        | ScalarExpr::Greatest { a, b } => {
            expression_in_dimension(a, dimension) && expression_in_dimension(b, dimension)
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            expression_in_dimension(a, dimension)
                && expression_in_dimension(b, dimension)
                && expression_in_dimension(otherwise, dimension)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            expression_in_dimension(a, dimension)
                && expression_in_dimension(b, dimension)
                && expression_in_dimension(when_le, dimension)
                && expression_in_dimension(otherwise, dimension)
        }
    }
}

pub fn state_indices_valid(dimension: usize, state: &[usize]) -> bool {
    let mut i = 0;
    let mut valid = true;
    while i < state.len() {
        valid &= state[i] < dimension;
        let mut j = 0;
        while j < i {
            valid &= state[i] != state[j];
            j += 1;
        }
        i += 1;
    }
    valid
}

fn state_bounds_unbounded(state: &[usize], bounds: &[Opt<ScalarInterval>]) -> bool {
    let mut i = 0;
    let mut valid = true;
    while i < state.len() && valid {
        if state[i] >= bounds.len() {
            valid = false;
        } else {
            match &bounds[state[i]] {
                Opt::None => {}
                Opt::Some { value: _ } => valid = false,
            }
        }
        i += 1;
    }
    valid
}

fn scaled(coefficient: &Q, expression: &ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::Mul {
        a: Box::new(constant_expression(coefficient)),
        b: Box::new(expression.clone()),
    }
}

/// Pure construction of the implication residual. Nonnegative multipliers may use both
/// sides of an equality supplied by the original source relation. No computed inequality
/// or independently reconstructed next state is accepted from the certificate proposer.
pub fn implication_residual(
    state: &[usize],
    target: &StateConstraint,
    premises: &[StateConstraint],
    multipliers: &[Q],
) -> Opt<ScalarExpr<usize>> {
    if target.coefficients.len() != state.len() || premises.len() != multipliers.len() {
        return Opt::None;
    }
    let mut coefficients = target.coefficients.clone();
    let mut expression = target.remainder.clone();
    let mut i = 0;
    let mut valid = true;
    while i < premises.len() && valid {
        let premise = &premises[i];
        let multiplier = &multipliers[i];
        if premise.coefficients.len() != state.len() || multiplier.is_negative() {
            valid = false;
        } else {
            let mut j = 0;
            while j < state.len() {
                let contribution = multiplier.mul(&premise.coefficients[j]);
                coefficients[j] = coefficients[j].sub(&contribution);
                j += 1;
            }
            expression = subtract_expression(&expression, &scaled(multiplier, &premise.remainder));
        }
        i += 1;
    }
    if !valid {
        return Opt::None;
    }
    i = 0;
    while i < state.len() {
        if !coefficients[i].is_zero() {
            let term = scaled(&coefficients[i], &ScalarExpr::Input { name: state[i] });
            expression = add_expression(&expression, &term);
        }
        i += 1;
    }
    Opt::Some { value: expression }
}

/// Each child is a full half of the original finite enclosure. None is never replaced by a
/// guessed finite endpoint; another certificate method can handle that unbounded coordinate.
pub fn split_bounds(
    bounds: &[Opt<ScalarInterval>],
    coordinate: usize,
    at: &Q,
    lower: bool,
) -> Opt<Vec<Opt<ScalarInterval>>> {
    if coordinate >= bounds.len() {
        return Opt::None;
    }
    let interval = match bounds[coordinate].clone() {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let below = matches!(at.compare(&interval.lower), Cmp::Less);
    let above = matches!(at.compare(&interval.upper), Cmp::Greater);
    if below | above {
        return Opt::None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < bounds.len() {
        out.push(bounds[i].clone());
        i += 1;
    }
    out[coordinate] = Opt::Some {
        value: if lower {
            ScalarInterval {
                lower: interval.lower.clone(),
                upper: at.clone(),
            }
        } else {
            ScalarInterval {
                lower: at.clone(),
                upper: interval.upper.clone(),
            }
        },
    };
    Opt::Some { value: out }
}

/// Construct a coordinate bound without moving a state coordinate into the nonlinear
/// remainder. This permits exact cancellation against the original linear premises.
pub fn coordinate_bound(
    dimension: usize,
    state: &[usize],
    coordinate: usize,
    endpoint: &Q,
    lower: bool,
) -> Opt<StateConstraint> {
    if coordinate >= dimension || !state_indices_valid(dimension, state) {
        return Opt::None;
    }
    let coefficient = if lower { Q::one() } else { Q::one().neg() };
    let mut coefficients = Vec::new();
    let mut i = 0;
    while i < state.len() {
        coefficients.push(Q::zero());
        i += 1;
    }
    let endpoint = if lower {
        endpoint.neg()
    } else {
        endpoint.clone()
    };
    let remainder = match index_position(state, coordinate) {
        Opt::Some { value } => {
            coefficients[value] = coefficient;
            constant_expression(&endpoint)
        }
        Opt::None => add_expression(
            &scaled(&coefficient, &ScalarExpr::Input { name: coordinate }),
            &constant_expression(&endpoint),
        ),
    };
    Opt::Some {
        value: StateConstraint {
            coefficients,
            remainder,
        },
    }
}

/// Intersect a proved enclosure with its complete parent domain. No input interval is
/// widened and an inconsistent intersection is rejected rather than silently discarded.
pub fn intersect_bounds(
    bounds: &[Opt<ScalarInterval>],
    coordinate: usize,
    interval: &ScalarInterval,
) -> Opt<Vec<Opt<ScalarInterval>>> {
    let outside = coordinate >= bounds.len();
    let reversed = matches!(interval.lower.compare(&interval.upper), Cmp::Greater);
    if outside | reversed {
        return Opt::None;
    }
    let derived = interval.clone();
    let intersection = match bounds[coordinate].clone() {
        Opt::None => derived,
        Opt::Some { value } => {
            if matches!(value.lower.compare(&value.upper), Cmp::Greater) {
                return Opt::None;
            }
            ScalarInterval {
                lower: value.lower.max(&derived.lower),
                upper: value.upper.min(&derived.upper),
            }
        }
    };
    if matches!(
        intersection.lower.compare(&intersection.upper),
        Cmp::Greater
    ) {
        return Opt::None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < bounds.len() {
        out.push(bounds[i].clone());
        i += 1;
    }
    out[coordinate] = Opt::Some {
        value: intersection,
    };
    Opt::Some { value: out }
}

/// Substitute only the structurally identical source comparison. Every other expression
/// constructor, coordinate, rounding quantum and fallback remains present in the child.
pub fn condition_expression(
    expression: &ScalarExpr<usize>,
    left: &ScalarExpr<usize>,
    right: &ScalarExpr<usize>,
    when_le: bool,
) -> ScalarExpr<usize> {
    match expression {
        ScalarExpr::Const { .. } | ScalarExpr::Input { .. } => expression.clone(),
        ScalarExpr::Add { a, b } => ScalarExpr::Add {
            a: Box::new(condition_expression(a, left, right, when_le)),
            b: Box::new(condition_expression(b, left, right, when_le)),
        },
        ScalarExpr::Mul { a, b } => ScalarExpr::Mul {
            a: Box::new(condition_expression(a, left, right, when_le)),
            b: Box::new(condition_expression(b, left, right, when_le)),
        },
        ScalarExpr::Neg { a } => ScalarExpr::Neg {
            a: Box::new(condition_expression(a, left, right, when_le)),
        },
        ScalarExpr::DivOr { a, b, otherwise } => ScalarExpr::DivOr {
            a: Box::new(condition_expression(a, left, right, when_le)),
            b: Box::new(condition_expression(b, left, right, when_le)),
            otherwise: Box::new(condition_expression(otherwise, left, right, when_le)),
        },
        ScalarExpr::Least { a, b } => ScalarExpr::Least {
            a: Box::new(condition_expression(a, left, right, when_le)),
            b: Box::new(condition_expression(b, left, right, when_le)),
        },
        ScalarExpr::Greatest { a, b } => ScalarExpr::Greatest {
            a: Box::new(condition_expression(a, left, right, when_le)),
            b: Box::new(condition_expression(b, left, right, when_le)),
        },
        ScalarExpr::IfLe {
            a,
            b,
            when_le: selected,
            otherwise,
        } => {
            if **a == *left && **b == *right {
                if when_le {
                    condition_expression(selected, left, right, when_le)
                } else {
                    condition_expression(otherwise, left, right, when_le)
                }
            } else {
                ScalarExpr::IfLe {
                    a: Box::new(condition_expression(a, left, right, when_le)),
                    b: Box::new(condition_expression(b, left, right, when_le)),
                    when_le: Box::new(condition_expression(selected, left, right, when_le)),
                    otherwise: Box::new(condition_expression(otherwise, left, right, when_le)),
                }
            }
        }
        ScalarExpr::Round { mode, quantum, a } => ScalarExpr::Round {
            mode: *mode,
            quantum: quantum.clone(),
            a: Box::new(condition_expression(a, left, right, when_le)),
        },
    }
}

/// Validate and rewrite one original constraint before it enters a conditional proof child.
pub fn condition_constraint(
    state: &[usize],
    constraint: &StateConstraint,
    dimension: usize,
    left: &ScalarExpr<usize>,
    right: &ScalarExpr<usize>,
    when_le: bool,
) -> Opt<StateConstraint> {
    let coefficients_valid = constraint.coefficients.len() == state.len();
    let remainder_valid = expression_in_dimension(&constraint.remainder, dimension);
    if !(coefficients_valid & remainder_valid) {
        return Opt::None;
    }
    Opt::Some {
        value: StateConstraint {
            coefficients: constraint.coefficients.clone(),
            remainder: condition_expression(&constraint.remainder, left, right, when_le),
        },
    }
}

/// Build one proof child without imposing a finite enclosure on any original coordinate.
/// The otherwise child proves left-right>=0 as a stronger obligation than the actual
/// strict branch; equality continues to select the when_le arm in the source expression.
pub fn condition_implication(
    state: &[usize],
    target: &StateConstraint,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    left: &ScalarExpr<usize>,
    right: &ScalarExpr<usize>,
    when_le: bool,
) -> Opt<Implication> {
    if !state_indices_valid(bounds.len(), state)
        || !expression_in_dimension(left, bounds.len())
        || !expression_in_dimension(right, bounds.len())
        || target.coefficients.len() != state.len()
        || !expression_in_dimension(&target.remainder, bounds.len())
    {
        return Opt::None;
    }
    let mut child_premises = Vec::new();
    let mut index = 0;
    let mut valid = true;
    while index < premises.len() && valid {
        match condition_constraint(state, &premises[index], bounds.len(), left, right, when_le) {
            Opt::None => valid = false,
            Opt::Some { value } => child_premises.push(value),
        }
        index += 1;
    }
    if !valid {
        return Opt::None;
    }
    let comparison = if when_le {
        subtract_expression(right, left)
    } else {
        subtract_expression(left, right)
    };
    child_premises.push(crate::policy_state::state_form(state, &comparison));
    let mut child_bounds = Vec::new();
    let mut index = 0;
    while index < bounds.len() {
        child_bounds.push(bounds[index].clone());
        index += 1;
    }
    Opt::Some {
        value: Implication {
            target: StateConstraint {
                coefficients: target.coefficients.clone(),
                remainder: condition_expression(&target.remainder, left, right, when_le),
            },
            premises: child_premises,
            bounds: child_bounds,
        },
    }
}

/// Establish an inequality throughout every original source valuation in the covered box
/// satisfying all supplied source/invariant premises. Failure to enclose is not a fabricated
/// financial counterexample; the certificate search retains the original source domain.
pub fn check_implication(
    state: &[usize],
    target: &StateConstraint,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    proof: &ImplicationProof,
) -> Verdict<()> {
    match proof {
        ImplicationProof::Region { multipliers } => {
            let residual = match implication_residual(state, target, premises, multipliers) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::DimensionMismatch,
                    };
                }
                Opt::Some { value } => value,
            };
            match normalized_interval(&residual, bounds) {
                Opt::Some { value } => {
                    if value.lower.is_negative() {
                        Verdict::Rejected {
                            reason: RejectReason::LowerBoundMismatch,
                        }
                    } else {
                        Verdict::Established { checked: () }
                    }
                }
                Opt::None => Verdict::Rejected {
                    reason: RejectReason::LowerBoundMismatch,
                },
            }
        }
        ImplicationProof::Split {
            coordinate,
            at,
            lower,
            upper,
        } => {
            let lower_bounds = match split_bounds(bounds, *coordinate, at, true) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                Opt::Some { value } => value,
            };
            let upper_bounds = match split_bounds(bounds, *coordinate, at, false) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                Opt::Some { value } => value,
            };
            match check_implication(state, target, premises, &lower_bounds, lower) {
                Verdict::Established { checked: () } => {}
                Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                } => {
                    return Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    };
                }
                Verdict::Rejected { reason } => return Verdict::Rejected { reason },
            }
            check_implication(state, target, premises, &upper_bounds, upper)
        }
        ImplicationProof::Bounds {
            coordinate,
            interval,
            lower,
            upper,
            child,
        } => {
            let lower_target =
                match coordinate_bound(bounds.len(), state, *coordinate, &interval.lower, true) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        };
                    }
                    Opt::Some { value } => value,
                };
            let upper_target =
                match coordinate_bound(bounds.len(), state, *coordinate, &interval.upper, false) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        };
                    }
                    Opt::Some { value } => value,
                };
            match check_implication(state, &lower_target, premises, bounds, lower) {
                Verdict::Established { checked: () } => {}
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
                    };
                }
            }
            match check_implication(state, &upper_target, premises, bounds, upper) {
                Verdict::Established { checked: () } => {}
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
                    };
                }
            }
            let child_bounds = match intersect_bounds(bounds, *coordinate, interval) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                Opt::Some { value } => value,
            };
            check_implication(state, target, premises, &child_bounds, child)
        }
        ImplicationProof::Condition {
            left,
            right,
            when_le,
            otherwise,
        } => {
            let lower =
                match condition_implication(state, target, premises, bounds, left, right, true) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        }
                    }
                    Opt::Some { value } => value,
                };
            let upper =
                match condition_implication(state, target, premises, bounds, left, right, false) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        }
                    }
                    Opt::Some { value } => value,
                };
            match check_implication(
                state,
                &lower.target,
                &lower.premises,
                &lower.bounds,
                when_le,
            ) {
                Verdict::Established { checked: () } => {}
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
                    };
                }
            }
            check_implication(
                state,
                &upper.target,
                &upper.premises,
                &upper.bounds,
                otherwise,
            )
        }
    }
}

/// One source coordinate's original posting increment. Its global index is retained so a
/// constraint can weight it without hiding a state-linear term in a nonlinear remainder.
#[derive(Clone)]
pub struct StateIncrement {
    pub coordinate: usize,
    pub delta: ScalarExpr<usize>,
}

/// The original joint event's full coordinate map and its original posting increments.
/// Untouched coordinates retain their exact identity. No independent successor enclosure or
/// caller-supplied next-state expression enters this constructor.
#[derive(Clone)]
pub struct EventUpdate {
    pub substitution: Vec<ScalarExpr<usize>>,
    pub increments: Vec<StateIncrement>,
}

/// Coordinate identity is independent of control-information membership. In particular a
/// quantified native-price lookup can remain outside the observable global state.
pub fn event_update(
    dimension: usize,
    updated: &[usize],
    transition: &SymbolicTransition,
) -> Opt<EventUpdate> {
    if transition.coordinates.len() != updated.len() || !state_indices_valid(dimension, updated) {
        return Opt::None;
    }
    let mut substitution = Vec::new();
    let mut i = 0;
    while i < dimension {
        substitution.push(ScalarExpr::Input { name: i });
        i += 1;
    }
    let mut increments = Vec::new();
    i = 0;
    let mut valid = true;
    while i < updated.len() && valid {
        let coordinate = updated[i];
        let path = &transition.coordinates[i];
        if !(path.opening == (ScalarExpr::Input { name: coordinate })) {
            valid = false;
        } else {
            let mut delta = constant_expression(&Q::zero());
            let mut j = 0;
            while j < path.postings.len() && valid {
                match posting_expression(&path.postings[j]) {
                    Opt::None => valid = false,
                    Opt::Some { value } => delta = add_expression(&delta, &value),
                }
                j += 1;
            }
            valid &= expression_in_dimension(&delta, dimension);
            substitution[coordinate] = add_expression(&path.opening, &delta);
            increments.push(StateIncrement { coordinate, delta });
        }
        i += 1;
    }
    if valid {
        Opt::Some {
            value: EventUpdate {
                substitution,
                increments,
            },
        }
    } else {
        Opt::None
    }
}

/// Apply the original joint event to a state constraint. State-linear contributions are
/// retained separately for exact dual cancellation; all original postings remain in the
/// nonlinear remainder and share their original fill, price, fee and release coordinates.
pub fn transition_constraint(
    dimension: usize,
    state: &[usize],
    updated: &[usize],
    transition: &SymbolicTransition,
    constraint: &StateConstraint,
) -> Opt<StateConstraint> {
    if constraint.coefficients.len() != state.len() || !state_indices_valid(dimension, state) {
        return Opt::None;
    }
    let update = match event_update(dimension, updated, transition) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut increment = constant_expression(&Q::zero());
    let mut i = 0;
    let mut valid = true;
    while i < update.increments.len() && valid {
        let contribution = &update.increments[i];
        match index_position(state, contribution.coordinate) {
            Opt::None => valid = false,
            Opt::Some { value } => {
                increment = add_expression(
                    &increment,
                    &scaled(&constraint.coefficients[value], &contribution.delta),
                );
            }
        }
        i += 1;
    }
    if !valid {
        return Opt::None;
    }
    match substitute_expression(&constraint.remainder, &update.substitution) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: StateConstraint {
                coefficients: constraint.coefficients.clone(),
                remainder: add_expression(&value, &increment),
            },
        },
    }
}

fn append_constraint(out: &mut Vec<StateConstraint>, added: StateConstraint) {
    out.push(added);
}

pub fn append_constraints(out: &mut Vec<StateConstraint>, added: &[StateConstraint]) {
    let mut i = 0;
    while i < added.len() {
        append_constraint(out, added[i].clone());
        i += 1;
    }
}

fn cash_targets(
    state: &[usize],
    event: &InvariantEvent,
    cash: &CashMaintenance,
) -> Opt<Vec<StateConstraint>> {
    let path_index = match index_position(&event.updated, cash.coordinate) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let state_index = match index_position(state, cash.coordinate) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    if path_index >= event.transition.coordinates.len() {
        return Opt::None;
    }
    let path = &event.transition.coordinates[path_index];
    if !(path.opening
        == (ScalarExpr::Input {
            name: cash.coordinate,
        }))
    {
        return Opt::None;
    }
    let increments = SymbolicPath {
        opening: constant_expression(&Q::zero()),
        postings: path.postings.clone(),
    };
    let remainders = match cash_surpluses(&increments, &cash.required) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut coefficients = Vec::new();
    let mut i = 0;
    while i < state.len() {
        coefficients.push(if i == state_index {
            Q::one()
        } else {
            Q::zero()
        });
        i += 1;
    }
    let mut targets = Vec::new();
    i = 0;
    while i < remainders.len() {
        targets.push(StateConstraint {
            coefficients: coefficients.clone(),
            remainder: remainders[i].clone(),
        });
        i += 1;
    }
    Opt::Some { value: targets }
}

/// One original source domain is shared by all targets in the group. The verifier consumes
/// an initial group and then one event group at a time; it never clones the premise matrix
/// into every target or materializes the Cartesian product of events and invariants.
#[derive(Clone)]
pub struct InvariantClaimGroup {
    pub targets: Vec<StateConstraint>,
    pub premises: Vec<StateConstraint>,
    pub bounds: Vec<Opt<ScalarInterval>>,
}

pub fn invariant_constraints(
    program: &InvariantProgram,
    witness: &InvariantWitness,
) -> Opt<Vec<StateConstraint>> {
    if !state_indices_valid(program.dimension, &program.state)
        || program.bounds.len() != program.dimension
        || !state_bounds_unbounded(&program.state, &program.bounds)
        || !witness.positive_wealth_floor.is_positive()
        || program.wealth.coefficients.len() != program.state.len()
        || !state_expression(&program.wealth.remainder, &program.state)
    {
        return Opt::None;
    }
    let mut j = 0;
    let mut initial_valid = true;
    while j < program.initial.len() && initial_valid {
        let shape = program.initial[j].coefficients.len() == program.state.len();
        let indices = expression_in_dimension(&program.initial[j].remainder, program.dimension);
        initial_valid = shape & indices;
        j += 1;
    }
    if !initial_valid {
        return Opt::None;
    }
    let mut invariants = witness.invariants.clone();
    invariants.push(StateConstraint {
        coefficients: program.wealth.coefficients.clone(),
        remainder: subtract_expression(
            &program.wealth.remainder,
            &constant_expression(&witness.positive_wealth_floor),
        ),
    });
    let mut i = 0;
    let mut valid = true;
    while i < invariants.len() && valid {
        let shape = invariants[i].coefficients.len() == program.state.len();
        let observable = state_expression(&invariants[i].remainder, &program.state);
        valid = shape & observable;
        i += 1;
    }
    if valid {
        Opt::Some { value: invariants }
    } else {
        Opt::None
    }
}

/// Every omitted successor claim is discharged by this exact structural frame property.
/// In particular a nonlinear invariant mentioning a changed coordinate is never omitted.
pub fn constraint_unchanged(
    state: &[usize],
    updated: &[usize],
    constraint: &StateConstraint,
) -> bool {
    if constraint.coefficients.len() != state.len() {
        return false;
    }
    let mut i = 0;
    let mut unchanged = true;
    while i < state.len() && unchanged {
        if contains_index(updated, state[i]) && !constraint.coefficients[i].is_zero() {
            unchanged = false;
        }
        i += 1;
    }
    i = 0;
    while i < updated.len() && unchanged {
        unchanged =
            crate::policy_expression::expression_is_constant(&constraint.remainder, updated[i]);
        i += 1;
    }
    unchanged
}

pub fn initial_claims(
    program: &InvariantProgram,
    witness: &InvariantWitness,
) -> Opt<InvariantClaimGroup> {
    let targets = match invariant_constraints(program, witness) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut premises = program.initial.clone();
    append_constraints(&mut premises, &program.premises);
    Opt::Some {
        value: InvariantClaimGroup {
            targets,
            premises,
            bounds: program.bounds.clone(),
        },
    }
}

fn changed_target(
    dimension: usize,
    state: &[usize],
    event: &InvariantEvent,
    constraint: &StateConstraint,
) -> Opt<Vec<StateConstraint>> {
    if constraint_unchanged(state, &event.updated, constraint) {
        return Opt::Some { value: Vec::new() };
    }
    match transition_constraint(
        dimension,
        state,
        &event.updated,
        &event.transition,
        constraint,
    ) {
        Opt::None => Opt::None,
        Opt::Some { value } => {
            let mut targets = Vec::new();
            append_constraint(&mut targets, value);
            Opt::Some { value: targets }
        }
    }
}

/// Encode the observed source coordinates as an initial relation, never as bounds on
/// continuing wealth or inventory. Missing observations contribute no invented equality.
pub fn observed_state_constraints(
    dimension: usize,
    state: &[usize],
    observations: &[Opt<Q>],
) -> Opt<Vec<StateConstraint>> {
    if state.len() != observations.len() || !state_indices_valid(dimension, state) {
        return Opt::None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    let mut valid = true;
    while i < state.len() && valid {
        match observations[i].clone() {
            Opt::None => {}
            Opt::Some { value } => {
                match coordinate_bound(dimension, state, state[i], &value, true) {
                    Opt::None => valid = false,
                    Opt::Some { value: lower } => append_constraint(&mut out, lower),
                }
                match coordinate_bound(dimension, state, state[i], &value, false) {
                    Opt::None => valid = false,
                    Opt::Some { value: upper } => append_constraint(&mut out, upper),
                }
            }
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: out }
    } else {
        Opt::None
    }
}

/// Every event premise is derived from the original source transition. There is no second
/// caller-supplied list that could omit a joint condition or insert a favorable assumption.
pub fn transition_constraints(
    dimension: usize,
    state: &[usize],
    transition: &SymbolicTransition,
) -> Opt<Vec<StateConstraint>> {
    if !state_indices_valid(dimension, state) {
        return Opt::None;
    }
    let mut constraints = Vec::new();
    let mut i = 0;
    let mut valid = true;
    while i < transition.constraints.len() && valid {
        if expression_in_dimension(&transition.constraints[i], dimension) {
            constraints.push(crate::policy_state::state_form(
                state,
                &transition.constraints[i],
            ));
        } else {
            valid = false;
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: constraints }
    } else {
        Opt::None
    }
}

pub fn event_claims(
    program: &InvariantProgram,
    witness: &InvariantWitness,
    index: usize,
) -> Opt<InvariantClaimGroup> {
    if index >= program.events.len() {
        return Opt::None;
    }
    let invariants = match invariant_constraints(program, witness) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let event = &program.events[index];
    if !state_indices_valid(program.dimension, &event.updated)
        || event.transition.coordinates.len() != event.updated.len()
    {
        return Opt::None;
    }
    // Validate the whole native update even when all candidate predicates are framed.
    match transition_constraint(
        program.dimension,
        &program.state,
        &event.updated,
        &event.transition,
        &program.wealth,
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value: _ } => {}
    }
    let mut premises = program.premises.clone();
    append_constraints(&mut premises, &invariants);
    let source_constraints =
        match transition_constraints(program.dimension, &program.state, &event.transition) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
    append_constraints(&mut premises, &source_constraints);
    let mut targets = Vec::new();
    let mut i = 0;
    let mut valid = true;
    while i < invariants.len() && valid {
        match changed_target(program.dimension, &program.state, event, &invariants[i]) {
            Opt::None => valid = false,
            Opt::Some { value } => append_constraints(&mut targets, &value),
        }
        i += 1;
    }
    i = 0;
    while i < event.cash.len() && valid {
        match cash_targets(&program.state, event, &event.cash[i]) {
            Opt::None => valid = false,
            Opt::Some { value } => append_constraints(&mut targets, &value),
        }
        i += 1;
    }
    if valid {
        Opt::Some {
            value: InvariantClaimGroup {
                targets,
                premises,
                bounds: program.bounds.clone(),
            },
        }
    } else {
        Opt::None
    }
}

pub fn check_claim_group(
    state: &[usize],
    claims: &InvariantClaimGroup,
    proofs: &[ImplicationProof],
    start: usize,
) -> Verdict<usize> {
    if start > proofs.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut next = start;
    let mut i = 0;
    let mut status = Verdict::Established { checked: start };
    let mut valid = true;
    while i < claims.targets.len() && valid {
        if next >= proofs.len() {
            valid = false;
            status = Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        } else {
            match check_implication(
                state,
                &claims.targets[i],
                &claims.premises,
                &claims.bounds,
                &proofs[next],
            ) {
                Verdict::Established { checked: () } => {
                    next += 1;
                    status = Verdict::Established { checked: next };
                }
                Verdict::Rejected { reason } => {
                    valid = false;
                    status = Verdict::Rejected { reason };
                }
                Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                } => {
                    valid = false;
                    status = Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    };
                }
            }
        }
        i += 1;
    }
    status
}

fn check_event_claims(
    program: &InvariantProgram,
    witness: &InvariantWitness,
    index: usize,
    start: usize,
) -> Verdict<usize> {
    match event_claims(program, witness, index) {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        },
        Opt::Some { value } => check_claim_group(&program.state, &value, &witness.proofs, start),
    }
}

pub fn check_invariant_program(
    program: &InvariantProgram,
    witness: &InvariantWitness,
) -> Verdict<()> {
    let initial = match initial_claims(program, witness) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    let mut next = match check_claim_group(&program.state, &initial, &witness.proofs, 0) {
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
            };
        }
    };
    let mut i = 0;
    let mut status = Verdict::Established { checked: () };
    let mut valid = true;
    while i < program.events.len() && valid {
        match check_event_claims(program, witness, i, next) {
            Verdict::Established { checked } => next = checked,
            Verdict::Rejected { reason } => {
                valid = false;
                status = Verdict::Rejected { reason };
            }
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                valid = false;
                status = Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                };
            }
        }
        i += 1;
    }
    if valid && next != witness.proofs.len() {
        Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        }
    } else {
        status
    }
}
