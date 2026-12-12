//! Checked straight-line settlement arithmetic. Slots are the external observations followed
//! by one result per instruction. A binding is a normalized fraction or a predicate, never a
//! wire price, a probability, or an implicit conversion. Intermediate scalars (e.g. counts)
//! need not be fractions. The program's source, orientation and timing are separate evidence.
//!
//! Check the whole graph before running any instruction, including operands of untaken arms.
//! Partial evaluation preserves missing observations. Only the chosen arm of IfLe or DivOr
//! needs a value; a missing active output is a rejection, not a zero award. No tree expansion.

use alloc::vec::Vec;

use crate::amount::{LegCombine, ScalarExpr};
use crate::certificate::{RejectReason, Verdict};
use crate::num::{Cmp, Q};
use crate::opt::Opt;
use crate::unit::{Denominator, Dimension, UnitSpec};

/// The two sorts used by the normalized scalar algebra. No venue or payoff taxonomy.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Flag,
    Scalar,
}

/// Request eligibility and branch guards unconditionally, and settlement amounts under the
/// corresponding post-priority guard. An absent guard means unconditional, not a missing fact.
pub struct Output {
    pub guard: Opt<usize>,
    pub slot: usize,
    pub sort: Sort,
}

type Step = ScalarExpr<usize>;

fn normalized(spec: &UnitSpec) -> bool {
    matches!(spec.numerator(), Dimension::Ratio)
        && matches!(spec.denominator(), Denominator::One)
        && spec.scale().numer().is_one()
        && spec.scale().denom().is_one()
}

fn in_domain(value: &Q, sort: Sort) -> bool {
    match value.compare(&Q::one()) {
        Cmp::Greater => false,
        Cmp::Equal => true,
        Cmp::Less => match sort {
            Sort::Flag => value.is_zero(),
            Sort::Scalar => !value.is_negative(),
        },
    }
}

/// Operator children must be direct addresses. This also bounds expression depth per step.
fn operand(expr: &Step, sorts: &[Sort], end: usize, sort: Sort) -> bool {
    match expr {
        Step::Input { name } => *name < end && sorts[*name] == sort,
        Step::Const { .. }
        | Step::Add { .. }
        | Step::Mul { .. }
        | Step::Neg { .. }
        | Step::DivOr { .. }
        | Step::Least { .. }
        | Step::Greatest { .. }
        | Step::IfLe { .. }
        | Step::Round { .. } => false,
    }
}

fn comparable(a: &Step, b: &Step, sorts: &[Sort], end: usize) -> bool {
    if operand(a, sorts, end, Sort::Scalar) {
        operand(b, sorts, end, Sort::Scalar)
    } else {
        operand(a, sorts, end, Sort::Flag) && operand(b, sorts, end, Sort::Flag)
    }
}

fn well_sorted(expr: &Step, sorts: &[Sort], end: usize) -> bool {
    let sort = sorts[end];
    match expr {
        Step::Const { value } => sort == Sort::Scalar || in_domain(value, sort),
        Step::Input { .. } => operand(expr, sorts, end, sort),
        Step::Add { a, b } | Step::Mul { a, b } => {
            sort == Sort::Scalar && operand(a, sorts, end, sort) && operand(b, sorts, end, sort)
        }
        Step::Least { a, b } | Step::Greatest { a, b } => {
            operand(a, sorts, end, sort) && operand(b, sorts, end, sort)
        }
        Step::Neg { a } | Step::Round { a, .. } => {
            sort == Sort::Scalar && operand(a, sorts, end, sort)
        }
        Step::DivOr { a, b, otherwise } => {
            sort == Sort::Scalar
                && operand(a, sorts, end, sort)
                && operand(b, sorts, end, sort)
                && operand(otherwise, sorts, end, sort)
        }
        Step::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            comparable(a, b, sorts, end)
                && operand(when_le, sorts, end, sort)
                && operand(otherwise, sorts, end, sort)
        }
    }
}

fn valid_output(out: &Output, sorts: &[Sort]) -> bool {
    if out.slot < sorts.len() && sorts[out.slot] == out.sort {
        match out.guard {
            Opt::None => true,
            Opt::Some { value } => value < sorts.len() && sorts[value] == Sort::Flag,
        }
    } else {
        false
    }
}

fn normalized_units(units: &[UnitSpec]) -> bool {
    let mut i = 0;
    while i < units.len() {
        if !normalized(&units[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn valid_steps(start: usize, sorts: &[Sort], steps: &[Step]) -> bool {
    let mut i = 0;
    while i < steps.len() {
        if !well_sorted(&steps[i], sorts, start + i) {
            return false;
        }
        i += 1;
    }
    true
}

fn valid_outputs(outputs: &[Output], sorts: &[Sort]) -> bool {
    let mut i = 0;
    while i < outputs.len() {
        if !valid_output(&outputs[i], sorts) {
            return false;
        }
        i += 1;
    }
    true
}

/// The graph is independent of observations. In particular, changing an observation cannot
/// turn a forward reference in a previously inactive arm into an addressable operand.
pub fn validate(
    units: &[UnitSpec],
    sorts: &[Sort],
    steps: &[Step],
    outputs: &[Output],
) -> Verdict<()> {
    if outputs.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if units.len() > sorts.len() || sorts.len() - units.len() != steps.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !normalized_units(units) {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !valid_steps(units.len(), sorts, steps) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    if !valid_outputs(outputs, sorts) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidProjection,
        };
    }
    Verdict::Established { checked: () }
}

fn read(frame: &[Opt<Q>], expr: &Step) -> Opt<Q> {
    match expr {
        Step::Input { name } => frame[*name].clone(),
        Step::Const { .. }
        | Step::Add { .. }
        | Step::Mul { .. }
        | Step::Neg { .. }
        | Step::DivOr { .. }
        | Step::Least { .. }
        | Step::Greatest { .. }
        | Step::IfLe { .. }
        | Step::Round { .. } => Opt::None,
    }
}

fn combine(frame: &[Opt<Q>], op: LegCombine, a: &Step, b: &Step) -> Opt<Q> {
    match read(frame, a) {
        Opt::None => Opt::None,
        Opt::Some { value: x } => match read(frame, b) {
            Opt::None => Opt::None,
            Opt::Some { value: y } => Opt::Some {
                value: op.step(&x, &y),
            },
        },
    }
}

/// Lift scalar operations over the partial frame. DivOr needs the divisor first, not the
/// numerator. IfLe needs both comparands, not both results.
fn evaluate_step(frame: &[Opt<Q>], expr: &Step) -> Opt<Q> {
    match expr {
        Step::Const { value } => Opt::Some {
            value: value.clone(),
        },
        Step::Input { .. } => read(frame, expr),
        Step::Add { a, b } => combine(frame, LegCombine::Sum, a, b),
        Step::Mul { a, b } => combine(frame, LegCombine::Product, a, b),
        Step::Least { a, b } => combine(frame, LegCombine::Least, a, b),
        Step::Greatest { a, b } => combine(frame, LegCombine::Greatest, a, b),
        Step::Neg { a } => match read(frame, a) {
            Opt::None => Opt::None,
            Opt::Some { value } => Opt::Some { value: value.neg() },
        },
        Step::Round { mode, quantum, a } => match read(frame, a) {
            Opt::None => Opt::None,
            Opt::Some { value } => Opt::Some {
                value: mode.apply(quantum, &value),
            },
        },
        Step::DivOr { a, b, otherwise } => match read(frame, b) {
            Opt::None => Opt::None,
            Opt::Some { value: Q::Zero } => read(frame, otherwise),
            Opt::Some {
                value: Q::Of { sign, size },
            } => match read(frame, a) {
                Opt::None => Opt::None,
                Opt::Some { value } => Opt::Some {
                    value: value.over(sign, &size),
                },
            },
        },
        Step::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => match read(frame, a) {
            Opt::None => Opt::None,
            Opt::Some { value: x } => match read(frame, b) {
                Opt::None => Opt::None,
                Opt::Some { value: y } => match x.compare(&y) {
                    Cmp::Less | Cmp::Equal => read(frame, when_le),
                    Cmp::Greater => read(frame, otherwise),
                },
            },
        },
    }
}

fn project(frame: &[Opt<Q>], out: &Output) -> Verdict<Opt<Q>> {
    if let Opt::Some { value: guard } = out.guard {
        match &frame[guard] {
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::ConditioningUncovered,
                }
            }
            Opt::Some { value } => {
                if value.is_zero() {
                    return Verdict::Established { checked: Opt::None };
                }
            }
        }
    }
    match &frame[out.slot] {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::ConditioningUncovered,
        },
        Opt::Some { value } => {
            if !in_domain(value, out.sort) {
                return Verdict::Rejected {
                    reason: RejectReason::PayoffRangeViolated,
                };
            }
            Verdict::Established {
                checked: Opt::Some {
                    value: value.clone(),
                },
            }
        }
    }
}

fn bind(inputs: &[Opt<Q>], sorts: &[Sort]) -> Opt<Vec<Opt<Q>>> {
    let mut frame = Vec::new();
    let mut i = 0;
    while i < inputs.len() {
        if let Opt::Some { value } = &inputs[i] {
            if !in_domain(value, sorts[i]) {
                return Opt::None;
            }
        }
        frame.push(inputs[i].clone());
        i += 1;
    }
    Opt::Some { value: frame }
}

fn evaluate(mut frame: Vec<Opt<Q>>, steps: &[Step]) -> Vec<Opt<Q>> {
    let mut i = 0;
    while i < steps.len() {
        let value = evaluate_step(&frame, &steps[i]);
        frame.push(value);
        i += 1;
    }
    frame
}

/// Return requested slots in declaration order. `Opt::None` in a successful result means
/// **only** a false guard. Neither eligibility nor an award is authority to move cash.
pub fn check(
    inputs: &[Opt<Q>],
    units: &[UnitSpec],
    sorts: &[Sort],
    steps: &[Step],
    outputs: &[Output],
) -> Verdict<Vec<Opt<Q>>> {
    if inputs.len() != units.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match validate(units, sorts, steps, outputs) {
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
    let frame = match bind(inputs, sorts) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::PayoffRangeViolated,
            }
        }
        Opt::Some { value } => evaluate(value, steps),
    };
    project_all(&frame, outputs)
}

fn project_all(frame: &[Opt<Q>], outputs: &[Output]) -> Verdict<Vec<Opt<Q>>> {
    let mut result = Vec::new();
    let mut k = 0;
    while k < outputs.len() {
        match project(frame, &outputs[k]) {
            Verdict::Established { checked } => result.push(checked),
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
        k += 1;
    }
    Verdict::Established { checked: result }
}
