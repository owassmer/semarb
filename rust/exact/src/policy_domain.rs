//! Persistent joint probability and occupation domains.
//!
//! A nonnegative lift z satisfies Az=b. Two projections give, in structural outcome order,
//! p(o|s,a) and m(o|s,a)=E[elapsed * 1_o | s,a]. Timing and outcome probabilities are never
//! multiplied as independent predictions. A Bellman dual is checked against the entire
//! domain; a feasible lift supplies only an actual member for a global upper witness.

use alloc::vec::Vec;

use crate::certificate::{dot_q, RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::logarithm::LogInterval;
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_certificate::{PolicyClock, PolicyModel, PolicyOutcome, PolicyWitness};
use crate::sparse::{
    check_sparse_dual, check_sparse_primal, check_sparse_structure, sparse_matrix_vector,
    sparse_transpose_vector, SparseCoefficient, SparseMatrix,
};

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyMomentDomain {
    pub constraints: SparseMatrix,
    pub rhs: Vec<Q>,
    /// One row for every (action, structural outcome), in model order.
    pub probability: SparseMatrix,
    /// The same row order, in the model's one native elapsed-time unit.
    pub occupation: SparseMatrix,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyLawPoint {
    pub probability: Vec<Q>,
    pub occupation: Vec<Q>,
}

/// A singleton is expressed in the same joint domain as every other credal region.
pub fn point_domain(probability: &[Q], occupation: &[Q]) -> Opt<PolicyMomentDomain> {
    if probability.len() != occupation.len() {
        return Opt::None;
    }
    let count = probability.len();
    let columns = count + count;
    let mut constraints = Vec::new();
    let mut rhs = Vec::new();
    let mut probability_projection = Vec::new();
    let mut occupation_projection = Vec::new();
    let mut index = 0;
    while index < columns {
        constraints.push(SparseCoefficient {
            row: index,
            column: index,
            value: Q::one(),
        });
        if index < count {
            rhs.push(probability[index].clone());
            probability_projection.push(SparseCoefficient {
                row: index,
                column: index,
                value: Q::one(),
            });
        } else {
            rhs.push(occupation[index - count].clone());
            occupation_projection.push(SparseCoefficient {
                row: index - count,
                column: index,
                value: Q::one(),
            });
        }
        index += 1;
    }
    Opt::Some {
        value: PolicyMomentDomain {
            constraints: SparseMatrix {
                rows: columns,
                columns,
                coefficients: constraints,
            },
            rhs,
            probability: SparseMatrix {
                rows: count,
                columns,
                coefficients: probability_projection,
            },
            occupation: SparseMatrix {
                rows: count,
                columns,
                coefficients: occupation_projection,
            },
        },
    }
}

fn support_rows(clock: &PolicyClock) -> usize {
    match clock.latest {
        Opt::None => 1,
        Opt::Some { .. } => 2,
    }
}

fn append_clock_rows(
    clock: &PolicyClock,
    index: usize,
    count: usize,
    row: usize,
    slack: usize,
    coefficients: &mut Vec<SparseCoefficient>,
) {
    coefficients.push(SparseCoefficient {
        row,
        column: index,
        value: clock.earliest.neg(),
    });
    coefficients.push(SparseCoefficient {
        row,
        column: count + index,
        value: Q::one(),
    });
    coefficients.push(SparseCoefficient {
        row,
        column: slack,
        value: Q::one().neg(),
    });
    if let Opt::Some { value } = &clock.latest {
        coefficients.push(SparseCoefficient {
            row: row + 1,
            column: index,
            value: value.clone(),
        });
        coefficients.push(SparseCoefficient {
            row: row + 1,
            column: count + index,
            value: Q::one().neg(),
        });
        coefficients.push(SparseCoefficient {
            row: row + 1,
            column: slack + 1,
            value: Q::one().neg(),
        });
    }
}

/// The unrestricted joint law family on the declared structural outcomes and clock supports.
/// Every action row sums to one; joint occupation satisfies p*earliest <= m and, only for a
/// source-bounded clock, m <= p*latest. No independence, finite dwell mean, or point timing
/// forecast is inserted. Additional justified credal restrictions may constrain this same lift.
/// The linear closure also contains zero-mass escape-to-infinity points; member admission
/// separately enforces p=0 => m=0, while lower duals over the closure remain conservative.
pub fn unrestricted_domain(
    clocks: &[PolicyClock],
    action_outcomes: &[usize],
) -> Opt<PolicyMomentDomain> {
    let count = clocks.len();
    let mut declared_count = 0;
    let mut action = 0;
    while action < action_outcomes.len() {
        if action_outcomes[action] == 0 {
            return Opt::None;
        }
        declared_count += action_outcomes[action];
        action += 1;
    }
    if declared_count != count {
        return Opt::None;
    }
    let mut restrictions = 0;
    let mut index = 0;
    while index < count {
        restrictions += support_rows(&clocks[index]);
        index += 1;
    }
    let columns = count + count + restrictions;
    let rows = action_outcomes.len() + restrictions;
    let mut coefficients = Vec::new();
    let mut rhs = Vec::new();
    let mut probability = Vec::new();
    let mut occupation = Vec::new();
    let mut offset = 0;
    let mut action = 0;
    while action < action_outcomes.len() {
        let mut outcome = 0;
        while outcome < action_outcomes[action] {
            coefficients.push(SparseCoefficient {
                row: action,
                column: offset + outcome,
                value: Q::one(),
            });
            outcome += 1;
        }
        offset += action_outcomes[action];
        rhs.push(Q::one());
        action += 1;
    }
    let mut row = action_outcomes.len();
    let mut slack = count + count;
    let mut index = 0;
    while index < count {
        append_clock_rows(&clocks[index], index, count, row, slack, &mut coefficients);
        let added = support_rows(&clocks[index]);
        let mut bound = 0;
        while bound < added {
            rhs.push(Q::zero());
            bound += 1;
        }
        probability.push(SparseCoefficient {
            row: index,
            column: index,
            value: Q::one(),
        });
        occupation.push(SparseCoefficient {
            row: index,
            column: count + index,
            value: Q::one(),
        });
        row += added;
        slack += added;
        index += 1;
    }
    Opt::Some {
        value: PolicyMomentDomain {
            constraints: SparseMatrix {
                rows,
                columns,
                coefficients,
            },
            rhs,
            probability: SparseMatrix {
                rows: count,
                columns,
                coefficients: probability,
            },
            occupation: SparseMatrix {
                rows: count,
                columns,
                coefficients: occupation,
            },
        },
    }
}

fn rejected<T>(reason: RejectReason) -> Verdict<T> {
    Verdict::Rejected { reason }
}

fn projection(matrix: &SparseMatrix, lift: &[Q]) -> Verdict<Vec<Q>> {
    match check_sparse_structure(matrix) {
        Verdict::Established { checked: _ } => {}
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
        Verdict::Rejected { reason } => return rejected(reason),
    }
    match sparse_matrix_vector(matrix, lift) {
        Opt::Some { value } => Verdict::Established { checked: value },
        Opt::None => rejected(RejectReason::DimensionMismatch),
    }
}

/// Establish one whole-law member without treating it as exhaustive coverage of its region.
pub fn check_region_member(domain: &PolicyMomentDomain, lift: &[Q]) -> Verdict<PolicyLawPoint> {
    if domain.probability.rows != domain.occupation.rows
        || domain.probability.columns != domain.constraints.columns
        || domain.occupation.columns != domain.constraints.columns
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    match check_sparse_primal(&domain.constraints, &domain.rhs, lift) {
        Verdict::Established { checked: _ } => {}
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
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let probability = match projection(&domain.probability, lift) {
        Verdict::Established { checked } => checked,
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
        Verdict::Rejected { reason } => return rejected(reason),
    };
    let occupation = match projection(&domain.occupation, lift) {
        Verdict::Established { checked } => checked,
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
        Verdict::Rejected { reason } => return rejected(reason),
    };
    Verdict::Established {
        checked: PolicyLawPoint {
            probability,
            occupation,
        },
    }
}

/// The support restriction is on the joint occupation moment. In particular, a probability
/// zero outcome cannot carry positive occupation, and a finite mean does not bound Gamma's
/// possible delay. A law may give a finite mean on an unbounded clock support.
pub fn check_occupation_support(
    clock: &PolicyClock,
    probability: &Q,
    occupation: &Q,
) -> Verdict<()> {
    if clock.earliest.is_negative() || probability.is_negative() || occupation.is_negative() {
        return rejected(RejectReason::NegativeQuantity);
    }
    if probability.is_zero() && !occupation.is_zero() {
        return rejected(RejectReason::InvalidProbabilityLaw);
    }
    if occupation
        .sub(&probability.mul(&clock.earliest))
        .is_negative()
    {
        return rejected(RejectReason::PolicyDurationNonPositive);
    }
    if let Opt::Some { value } = &clock.latest {
        if value.sub(&clock.earliest).is_negative()
            || probability.mul(value).sub(occupation).is_negative()
        {
            return rejected(RejectReason::PolicyDurationNonPositive);
        }
    }
    Verdict::Established { checked: () }
}

pub fn check_action_occupation(
    outcomes: &[PolicyOutcome],
    probability: &[Q],
    occupation: &[Q],
) -> Verdict<()> {
    if outcomes.len() != probability.len() || outcomes.len() != occupation.len() {
        return rejected(RejectReason::DimensionMismatch);
    }
    let mut index = 0;
    let mut stopped = false;
    let mut failure = Opt::None;
    while index < outcomes.len() && !stopped {
        match check_occupation_support(
            &outcomes[index].clock,
            &probability[index],
            &occupation[index],
        ) {
            Verdict::Established { checked: () } => {}
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    },
                };
                stopped = true;
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: rejected(reason),
                };
                stopped = true;
            }
        }
        index += 1;
    }
    match failure {
        Opt::None => Verdict::Established { checked: () },
        Opt::Some { value } => value,
    }
}

fn outcome_count(model: &PolicyModel) -> usize {
    let mut count = 0;
    let mut action = 0;
    while action < model.actions.len() {
        count += model.actions[action].outcomes.len();
        action += 1;
    }
    count
}

/// Project a linear combination of the joint moments back to lift coordinates.
pub fn moment_objective(
    domain: &PolicyMomentDomain,
    probability: &[Q],
    occupation: &[Q],
) -> Verdict<Vec<Q>> {
    if domain.probability.rows != probability.len()
        || domain.occupation.rows != occupation.len()
        || domain.probability.columns != domain.constraints.columns
        || domain.occupation.columns != domain.constraints.columns
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    let first = match sparse_transpose_vector(&domain.probability, probability) {
        Opt::Some { value } => value,
        Opt::None => return rejected(RejectReason::DimensionMismatch),
    };
    let second = match sparse_transpose_vector(&domain.occupation, occupation) {
        Opt::Some { value } => value,
        Opt::None => return rejected(RejectReason::DimensionMismatch),
    };
    let mut result = Vec::new();
    let mut index = 0;
    while index < first.len() {
        result.push(first[index].add(&second[index]));
        index += 1;
    }
    Verdict::Established { checked: result }
}

/// The candidate policy's complete lower Bellman functional at one information state.
/// No independent row-wise minimization occurs: the resulting objective uses the same lift
/// for every action, and the whole region's restrictions remain present in the LP.
pub fn lower_objective(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    policy: &[Q],
    bias: &[Q],
    rate: &Q,
    law: usize,
    state: usize,
) -> Verdict<Vec<Q>> {
    if law >= model.laws.len()
        || state >= model.states.len()
        || gains.len() != model.actions.len()
        || policy.len() != model.actions.len()
        || bias.len() != model.states.len()
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    let mut probability = Vec::new();
    let mut occupation = Vec::new();
    let mut action = 0;
    let mut failure = Opt::None;
    let mut stopped = false;
    while action < model.actions.len() && !stopped {
        if gains[action].len() != model.actions[action].outcomes.len() {
            failure = Opt::Some {
                value: RejectReason::DimensionMismatch,
            };
            stopped = true;
        } else {
            let mut outcome = 0;
            while outcome < model.actions[action].outcomes.len() && !stopped {
                let next = model.actions[action].outcomes[outcome].next_state;
                if next >= bias.len() {
                    failure = Opt::Some {
                        value: RejectReason::InvalidIndex,
                    };
                    stopped = true;
                } else if model.actions[action].from_state == state {
                    let value = gains[action][outcome]
                        .lower
                        .add(&bias[next])
                        .sub(&bias[state]);
                    probability.push(policy[action].mul(&value));
                    occupation.push(policy[action].mul(rate).neg());
                } else {
                    probability.push(Q::zero());
                    occupation.push(Q::zero());
                }
                outcome += 1;
            }
        }
        action += 1;
    }
    match failure {
        Opt::Some { value } => rejected(value),
        Opt::None => moment_objective(&model.laws[law].domain, &probability, &occupation),
    }
}

fn check_lower_state(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    witness: &PolicyWitness,
    law: usize,
    state: usize,
) -> Verdict<()> {
    let objective = match lower_objective(
        model,
        gains,
        &witness.action_probability,
        &witness.lower_bias[law],
        &witness.lower_rate,
        law,
        state,
    ) {
        Verdict::Established { checked } => checked,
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
        Verdict::Rejected { reason } => return rejected(reason),
    };
    let domain = &model.laws[law].domain;
    let dual = &witness.lower_domain_duals[law][state];
    match check_sparse_dual(&domain.constraints, &objective, dual) {
        Verdict::Established { checked: _ } => {}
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
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let lower = match dot_q(&domain.rhs, dual) {
        Opt::Some { value } => value,
        Opt::None => return rejected(RejectReason::DimensionMismatch),
    };
    if lower.is_negative() {
        return Verdict::Refuted {
            kind: WitnessKind::PolicyBellmanLower,
            loc: WitnessLoc::Pair {
                primary: law,
                secondary: state,
            },
            violation: lower.neg(),
        };
    }
    Verdict::Established { checked: () }
}

/// Certify the lower inequalities over every law in every source-owned region. Different
/// regions retain different bias functions, preserving persistent-law distinctions. A bias
/// uniform on a nontrivial region may be conservative; the caller must still close the gap.
pub fn check_lower_regions(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    witness: &PolicyWitness,
) -> Verdict<()> {
    if witness.lower_domain_duals.len() != model.laws.len()
        || witness.lower_bias.len() != model.laws.len()
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    let count = outcome_count(model);
    let mut law = 0;
    let mut stopped = false;
    let mut failure = Opt::None;
    while law < model.laws.len() && !stopped {
        match check_lower_region(model, gains, witness, law, count) {
            Verdict::Established { checked: () } => {}
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    },
                };
                stopped = true;
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: rejected(reason),
                };
                stopped = true;
            }
        }
        law += 1;
    }
    match failure {
        Opt::None => Verdict::Established { checked: () },
        Opt::Some { value } => value,
    }
}

fn check_lower_region(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    witness: &PolicyWitness,
    law: usize,
    count: usize,
) -> Verdict<()> {
    if model.laws[law].domain.probability.rows != count
        || model.laws[law].domain.occupation.rows != count
        || witness.lower_domain_duals[law].len() != model.states.len()
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    let mut state = 0;
    let mut stopped = false;
    let mut failure = Opt::None;
    while state < model.states.len() && !stopped {
        match check_lower_state(model, gains, witness, law, state) {
            Verdict::Established { checked: () } => {}
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    },
                };
                stopped = true;
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: rejected(reason),
                };
                stopped = true;
            }
        }
        state += 1;
    }
    match failure {
        Opt::None => Verdict::Established { checked: () },
        Opt::Some { value } => value,
    }
}
