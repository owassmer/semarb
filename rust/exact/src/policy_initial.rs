//! Current native cash correspondence for a continuing policy's initial funding state.
//!
//! Unit identifiers and balances come from the same source compilation as native funding.
//! Native coordinates must match exactly. Capital-normalized coordinates must use one
//! positive scale for every segregated pool; a favorable scale chosen per pool is invalid.

use crate::certificate::{CertPoolBalance, RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::num::{Sign, Q};
use crate::opt::Opt;
use crate::policy_certificate::{PolicyCoordinates, PolicyModel, PolicyState};

fn native_pool(pools: &[CertPoolBalance], id: u64) -> Opt<usize> {
    let mut index = 0;
    while index < pools.len() {
        if pools[index].pool_id == id {
            return Opt::Some { value: index };
        }
        index += 1;
    }
    Opt::None
}

fn repeated_pool(state: &PolicyState, index: usize) -> bool {
    let mut previous = 0;
    while previous < index {
        if state.pools[previous].pool_id == state.pools[index].pool_id {
            return true;
        }
        previous += 1;
    }
    false
}

fn positive_scale(cash: &Q, opening: &crate::num::PosQ) -> Verdict<Q> {
    let scale = cash.over(Sign::Pos, opening);
    if !scale.is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::PolicyScalingUnestablished,
        };
    }
    Verdict::Established { checked: scale }
}

fn choose_scale(state: &PolicyState, pools: &[CertPoolBalance]) -> Verdict<Q> {
    let mut index = 0;
    while index < state.pools.len() {
        let native_index = match native_pool(pools, state.pools[index].pool_id) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::PoolMissing,
                }
            }
        };
        match &state.pools[index].opening_cash {
            Q::Zero => {}
            Q::Of {
                sign: Sign::Neg, ..
            } => {
                return Verdict::Rejected {
                    reason: RejectReason::NegativeQuantity,
                }
            }
            Q::Of {
                sign: Sign::Pos,
                size,
            } => {
                return positive_scale(&pools[native_index].cash, size);
            }
        }
        index += 1;
    }
    Verdict::Established { checked: Q::one() }
}

fn check_cash_scale(pool_id: u64, cash: &Q, opening: &Q, scale: &Q) -> Verdict<()> {
    if opening.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let discrepancy = cash.sub(&opening.mul(scale));
    if !discrepancy.is_zero() {
        return Verdict::Refuted {
            kind: WitnessKind::CashResidual,
            loc: WitnessLoc::Pool { pool_id },
            violation: discrepancy.abs(),
        };
    }
    Verdict::Established { checked: () }
}

fn check_pools_at_scale(
    state: &PolicyState,
    pools: &[CertPoolBalance],
    unit_ids: &[u64],
    scale: &Q,
) -> Verdict<()> {
    let mut index = 0;
    while index < state.pools.len() {
        if repeated_pool(state, index) {
            return Verdict::Rejected {
                reason: RejectReason::DuplicatePool,
            };
        }
        let native_index = match native_pool(pools, state.pools[index].pool_id) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::PoolMissing,
                }
            }
        };
        if state.pools[index].unit_id != unit_ids[native_index] {
            return Verdict::Rejected {
                reason: RejectReason::PolicyModelMismatch,
            };
        }
        match check_cash_scale(
            state.pools[index].pool_id,
            &pools[native_index].cash,
            &state.pools[index].opening_cash,
            scale,
        ) {
            Verdict::Established { .. } => {}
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
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        }
        index += 1;
    }
    Verdict::Established { checked: () }
}

/// Establish source pool identity, native currency and current cash correspondence, returning
/// one common positive capital scale (one in native coordinates). `unit_ids` aligns with the
/// native pool table. Executable funding separately checks every existing encumbrance and new
/// debit through `check_policy_plan_funding`; identity is not itself a solvency claim.
pub fn check_policy_initial_state(
    model: &PolicyModel,
    initial_state: usize,
    pools: &[CertPoolBalance],
    unit_ids: &[u64],
) -> Verdict<Q> {
    if initial_state >= model.states.len()
        || pools.len() != unit_ids.len()
        || model.states[initial_state].pools.len() != pools.len()
    {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let state = &model.states[initial_state];
    let scale = match model.coordinates {
        PolicyCoordinates::NativeBalances => Q::one(),
        PolicyCoordinates::CapitalNormalized => match choose_scale(state, pools) {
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
                }
            }
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        },
    };
    match check_pools_at_scale(state, pools, unit_ids, &scale) {
        Verdict::Established { .. } => Verdict::Established { checked: scale },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Verdict::Refuted {
            kind,
            loc,
            violation,
        },
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::policy_certificate::{PolicyPool, PolicyState};

    fn model(coordinates: PolicyCoordinates) -> PolicyModel {
        PolicyModel {
            coordinates,
            states: vec![PolicyState {
                information_class: 0,
                pools: vec![
                    PolicyPool {
                        pool_id: 2,
                        unit_id: 20,
                        opening_cash: Q::from_u64(2),
                        numeraire_rate: Q::one(),
                    },
                    PolicyPool {
                        pool_id: 1,
                        unit_id: 10,
                        opening_cash: Q::one(),
                        numeraire_rate: Q::one(),
                    },
                ],
            }],
            actions: Vec::new(),
            laws: Vec::new(),
        }
    }

    fn native() -> Vec<CertPoolBalance> {
        vec![
            CertPoolBalance {
                pool_id: 1,
                cash: Q::from_u64(10),
                existing_encumbrance: Q::from_u64(3),
            },
            CertPoolBalance {
                pool_id: 2,
                cash: Q::from_u64(20),
                existing_encumbrance: Q::from_u64(20),
            },
        ]
    }

    #[test]
    fn normalized_initial_state_uses_one_scale_across_reordered_pools() {
        let policy = model(PolicyCoordinates::CapitalNormalized);
        let mut pools = native();
        assert!(
            matches!(check_policy_initial_state(&policy, 0, &pools, &[10, 20]),
            Verdict::Established { checked } if checked == Q::from_u64(10))
        );
        pools[0].cash = Q::from_u64(11);
        assert!(
            matches!(check_policy_initial_state(&policy, 0, &pools, &[10, 20]),
            Verdict::Refuted { kind: WitnessKind::CashResidual, loc: WitnessLoc::Pool { pool_id: 1 }, violation } if violation == Q::one())
        );
    }

    #[test]
    fn native_initial_state_checks_identity_units_and_cash() {
        let mut policy = model(PolicyCoordinates::NativeBalances);
        let mut pools = native();
        policy.states[0].pools[0].opening_cash = Q::from_u64(20);
        policy.states[0].pools[1].opening_cash = Q::from_u64(10);
        assert!(
            matches!(check_policy_initial_state(&policy, 0, &pools, &[10, 20]),
            Verdict::Established { checked } if checked == Q::one())
        );
        assert!(matches!(
            check_policy_initial_state(&policy, 0, &pools, &[20, 10]),
            Verdict::Rejected {
                reason: RejectReason::PolicyModelMismatch
            }
        ));
        pools[1].cash = Q::from_u64(21);
        assert!(matches!(
            check_policy_initial_state(&policy, 0, &pools, &[10, 20]),
            Verdict::Refuted {
                kind: WitnessKind::CashResidual,
                ..
            }
        ));
        pools[1].cash = Q::from_u64(20);
        policy.states[0].pools[1].pool_id = 2;
        assert!(matches!(
            check_policy_initial_state(&policy, 0, &pools, &[10, 20]),
            Verdict::Rejected {
                reason: RejectReason::DuplicatePool
            }
        ));
    }
}
