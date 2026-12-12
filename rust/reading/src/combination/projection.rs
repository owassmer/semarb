//! One output layout, independent of the scorer. Eligibility predicates are
//! requested even for a pending contract. Cash is guarded by the post-override
//! branch. The exact kernel validates and evaluates the whole program.
use super::terms::{Clause, Effect, Program, Qualification};
use exact::{
    certificate::Verdict,
    circuit::{self, Output, Sort},
    num::Q,
    opt::Opt,
};
use std::collections::BTreeMap;

pub(super) fn outputs(
    eligibility: &BTreeMap<Qualification, usize>,
    branches: &[Clause],
) -> Vec<Output> {
    let flag = |slot| Output {
        slot,
        guard: Opt::None,
        sort: Sort::Flag,
    };
    let mut result: Vec<_> = eligibility.values().copied().map(flag).collect();
    for c in branches {
        result.push(flag(c.when));
        let mut award = |slot| {
            result.push(Output {
                slot,
                guard: Opt::Some { value: c.when },
                sort: Sort::Scalar,
            })
        };
        match c.effect {
            Effect::Pay { yes, no } => {
                award(yes);
                if let Some(i) = no {
                    award(i);
                }
            }
            Effect::Return { consideration } => award(consideration),
            Effect::RemainOpen | Effect::Void | Effect::Review => (),
        }
    }
    result
}
impl Program {
    pub fn branches(&self) -> &[Clause] {
        &self.branches
    }
    pub fn qualifications(&self) -> &BTreeMap<Qualification, usize> {
        &self.eligibility
    }
    /// Output order: named qualifications, then for each branch its guard
    /// and zero or more guarded amounts (YES then explicit NO, or refund).
    pub fn outputs(&self) -> &[Output] {
        &self.projection
    }
    pub fn validate(&self) -> Verdict<()> {
        circuit::validate(
            &self.circuit.units,
            &self.circuit.sorts,
            self.circuit.steps(),
            self.outputs(),
        )
    }
    pub fn check(&self, inputs: &[Opt<Q>]) -> Verdict<Vec<Opt<Q>>> {
        circuit::check(
            inputs,
            &self.circuit.units,
            &self.circuit.sorts,
            self.circuit.steps(),
            self.outputs(),
        )
    }
}
