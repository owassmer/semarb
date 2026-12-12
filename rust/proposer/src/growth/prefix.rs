//! Minimum opening cash for a supplied *ordered* policy path. Derive the
//! witness backwards, check it forwards with the exact kernel. This is not
//! an execution law, liquidation value, keeper credit, or a grant to spend.
//! The caller must supply every admissible path including debit-before-credit
//! ties, fees, margin and uncertain outcomes, independently bind wire limits,
//! and retain gross principal and prior losses under one cumulative bound.

use crate::qmath::{verdict_to_result, ProposerError};
use exact::certificate::RejectReason;
use exact::conservation::{
    check_cash_path, check_continuation_transition, remaining_commitment, sum_postings,
};
use exact::num::Q;
use exact::policy_certificate::{
    derive_path_gains, PolicyCoordinates, PolicyModel, PolicyPoolPath,
};

pub struct PoolPrefix {
    pub pool_id: u64,
    /// Minimum opening INCLUDING required maintenance. Not an incremental debit.
    pub required: Q,
    /// Earliest number of postings at which this opening is necessary.
    pub binding_prefix: usize,
    /// Maximum net debit from the opening, excluding maintenance.
    pub peak_draw: Q,
    pub draw_prefix: usize,
}

pub struct Requirements {
    /// Indexed by original outcome, then original pool. Includes zero masses.
    pub paths: Vec<Vec<PoolPrefix>>,
    /// Componentwise maximum opening over mutually exclusive branches.
    pub reserve: Vec<Q>,
    /// Worst branch sum of peak draws, permitting all cross-pool
    /// interleavings. Conservative if the pools have additional ordering.
    pub cash_draw: Q,
    pub unit: u64,
}

fn pool_prefix(pool_id: u64, path: &PolicyPoolPath) -> Result<PoolPrefix, ProposerError> {
    let amounts = path
        .postings
        .iter()
        .map(|p| p.posting.amount.clone())
        .collect::<Vec<_>>();
    let (last, prior) = path
        .maintenance
        .split_last()
        .ok_or(ProposerError::Rejected(RejectReason::DimensionMismatch))?;
    if prior.len() != amounts.len() {
        return Err(ProposerError::Rejected(RejectReason::DimensionMismatch));
    }
    let mut required = last.clone();
    let mut binding_prefix = amounts.len();
    let mut peak_draw = Q::zero();
    let mut draw_prefix = amounts.len();
    for (i, (floor, posting)) in prior.iter().zip(&amounts).enumerate().rev() {
        let debit = posting.neg();
        let need = required.add(&debit);
        let before = floor.max(&need);
        verdict_to_result(check_continuation_transition(&before, &debit, &required))?;
        if before == *floor {
            binding_prefix = i;
        }
        required = before;
        peak_draw = Q::zero().max(&peak_draw.add(&debit));
        if peak_draw.is_zero() {
            draw_prefix = i;
        }
    }
    // A feasible opening and a binding prefix give both directions of the
    // bound; no smaller amount can fund the same declared maintenance.
    verdict_to_result(check_cash_path(&required, &amounts, &path.maintenance))?;
    verdict_to_result(check_cash_path(
        &peak_draw,
        &amounts,
        &vec![Q::zero(); path.maintenance.len()],
    ))?;
    if required.add(&sum_postings(&amounts[..binding_prefix])) != path.maintenance[binding_prefix]
        || !peak_draw
            .add(&sum_postings(&amounts[..draw_prefix]))
            .is_zero()
    {
        return Err(ProposerError::VerificationFailed(
            "nonbinding prefix witness".into(),
        ));
    }
    Ok(PoolPrefix {
        pool_id,
        required,
        binding_prefix,
        peak_draw,
        draw_prefix,
    })
}

/// For one whole action. Never sum across alternative actions, never
/// substitute model-implied future proceeds for currently available cash.
pub fn requirements(
    model: &PolicyModel,
    action: usize,
    terms: u64,
) -> Result<Requirements, ProposerError> {
    if model.coordinates != PolicyCoordinates::NativeBalances {
        return Err(ProposerError::Rejected(RejectReason::PolicyModelMismatch));
    }
    let act = model
        .actions
        .get(action)
        .ok_or(ProposerError::Rejected(RejectReason::InvalidIndex))?;
    // This validates identity, dimensions, posting laws, each cash path and
    // its successor before any probabilities can exclude an outcome.
    verdict_to_result(derive_path_gains(model, terms))?;
    let pools = &model.states[act.from_state].pools;
    let unit = pools[0].unit_id;
    if pools.iter().any(|p| p.unit_id != unit) {
        return Err(ProposerError::InvalidInput(
            "prefix requires a common native unit".into(),
        ));
    }
    let mut reserve = vec![Q::zero(); pools.len()];
    let mut paths = Vec::with_capacity(act.outcomes.len());
    let mut cash_draw = Q::zero();
    for outcome in &act.outcomes {
        let mut row = Vec::with_capacity(pools.len());
        let mut draw = Q::zero();
        for (i, (pool, path)) in pools.iter().zip(&outcome.pool_paths).enumerate() {
            let witness = pool_prefix(pool.pool_id, path)?;
            verdict_to_result(remaining_commitment(&pool.opening_cash, &witness.required))?;
            reserve[i] = reserve[i].max(&witness.required);
            draw = draw.add(&witness.peak_draw);
            row.push(witness);
        }
        cash_draw = cash_draw.max(&draw);
        paths.push(row);
    }
    Ok(Requirements {
        paths,
        reserve,
        cash_draw,
        unit,
    })
}
