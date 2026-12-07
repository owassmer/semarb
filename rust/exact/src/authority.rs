//! Live dispatch authority, stop instructions, distressed recovery, and barred-lineage enforcement
//! (`World/Authority.lean` and `World/Query.lean::MaySendObligations` realized in `exact`).
//!
//! 100% `#![no_std]`, zero floats, zero signed integers, zero panics, Charon/Aeneas-extractable.

use alloc::vec::Vec;

use crate::num::{Cmp, Q};

/// Precision-aware UTC instant bucket `[ticks_ns, ticks_ns + step_ns)`.
///
/// Mirrors `SemArb.World.Instant .utc`: whole-bucket containment (`bucket_starts_at_or_after` and
/// `bucket_ends_at_or_before`) rejects coarse instants that straddle a mandate boundary.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UtcBucket {
    pub ticks_ns: u64,
    pub step_ns: u64,
}

impl UtcBucket {
    /// Every real instant in `self` lies at or after `lo.ticks_ns`.
    pub fn starts_at_or_after(self, lo: UtcBucket) -> bool {
        lo.ticks_ns <= self.ticks_ns
    }

    /// Every real instant in `self` lies within `[..., hi.ticks_ns + hi.step_ns)`.
    /// Uses `u128` addition so extreme timestamps can never overflow.
    pub fn ends_at_or_before(self, hi: UtcBucket) -> bool {
        let self_end = u128::from(self.ticks_ns) + u128::from(self.step_ns);
        let hi_end = u128::from(hi.ticks_ns) + u128::from(hi.step_ns);
        self_end <= hi_end
    }
}

/// Content-addressed scope of every live desk effect (`World/Authority.lean::ActScope`).
/// Total across all live intents including `Exercise`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ActScope {
    OrderOnRoute {
        account_id: u64,
        route_id: u64,
        protocol_id: u64,
        step_id: u64,
    },
    TransferOnRail {
        rail_id: u64,
        from_account_id: u64,
        to_account_id: u64,
        asset_id: u64,
    },
    Exercise {
        account_id: u64,
        agreement_id: u64,
        provision_id: u64,
    },
    DeskWork {
        kind_id: u64,
        cost_asset_id: u64,
    },
}

/// Whether an authorized act rests on certified surplus (`Certified`) or a calibrated credal law
/// (`RiskBudgeted` with exact downside budget).
#[derive(Clone, PartialEq, Eq)]
pub enum ClaimBasis {
    Certified,
    RiskBudgeted { downside_budget: Q },
}

/// Hard quantitative and temporal bounds carried by an issued `Mandate`.
#[derive(Clone, PartialEq, Eq)]
pub struct MandateBounds {
    pub max_loss: Q,
    pub max_notional_per_act: Q,
    pub max_attempts: u64,
    pub valid_from: UtcBucket,
    pub valid_until: UtcBucket,
    pub admits_risk_budgeted: bool,
    pub risk_budget_limit: Q,
}

/// An explicit authorization issued by the principal and recorded on the tape.
#[derive(Clone, PartialEq, Eq)]
pub struct Mandate {
    pub mandate_id: u64,
    pub issuer_id: u64,
    pub issued_at_cut: u64,
    pub covered_acts: Vec<ActScope>,
    pub bounds: MandateBounds,
}

/// Scope of a principal-issued `StopInstruction`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StopScope {
    AllAccounts,
    Account { account_id: u64 },
    Route { route_id: u64 },
}

impl StopScope {
    pub fn covers_act(self, act: ActScope) -> bool {
        match self {
            StopScope::AllAccounts => true,
            StopScope::Account { account_id } => match act {
                ActScope::OrderOnRoute {
                    account_id: acc, ..
                } => acc == account_id,
                ActScope::TransferOnRail {
                    from_account_id,
                    to_account_id,
                    ..
                } => from_account_id == account_id || to_account_id == account_id,
                ActScope::Exercise {
                    account_id: acc, ..
                } => acc == account_id,
                ActScope::DeskWork { .. } => false,
            },
            StopScope::Route { route_id } => match act {
                ActScope::OrderOnRoute { route_id: rid, .. } => rid == route_id,
                ActScope::TransferOnRail { .. }
                | ActScope::Exercise { .. }
                | ActScope::DeskWork { .. } => false,
            },
        }
    }
}

/// Principal stop instruction recorded on the tape.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StopInstruction {
    pub stop_id: u64,
    pub issuer_id: u64,
    pub issued_at_cut: u64,
    pub scope: StopScope,
}

/// Explicit mandate for distressed-account risk reduction.
#[derive(Clone, PartialEq, Eq)]
pub struct DistressedRecoveryMandate {
    pub mandate_id: u64,
    pub issuer_id: u64,
    pub account_id: u64,
    pub issued_at_cut: u64,
    pub permitted_reductions: Vec<ActScope>,
    pub max_recovery_loss: Q,
    pub valid_until: UtcBucket,
}

/// Running consumption state tracked per mandate.
#[derive(Clone, PartialEq, Eq)]
pub struct MandateUsage {
    pub mandate_id: u64,
    pub attempts_used: u64,
    pub cumulative_worst_loss: Q,
}

/// Positive MECE authorization decision returned by `exact::authority`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AuthorityVerdict {
    AuthorizedLive { mandate_id: u64 },
    AuthorizedRecovery { mandate_id: u64 },
    RefusedBarredLineage,
    RefusedInvalidBounds,
    RefusedNoMatchingMandate,
    RefusedStopped,
    RefusedAttemptsExhausted,
    RefusedNotionalExceeded,
    RefusedLossCapExceeded,
    RefusedOutsideTimeWindow,
    RefusedRiskBudgetUnauthorized,
}

fn contains_act(list: &[ActScope], target: ActScope) -> bool {
    let mut i: usize = 0;
    while i < list.len() {
        if list[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

fn contains_u64(list: &[u64], target: u64) -> bool {
    let mut i: usize = 0;
    while i < list.len() {
        if list[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

fn has_barred_lineage(act_lineage: &[u64], barred_classes: &[u64]) -> bool {
    let mut i: usize = 0;
    while i < act_lineage.len() {
        if contains_u64(barred_classes, act_lineage[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn stop_active(
    principal_id: u64,
    stops: &[StopInstruction],
    mandate_issued_cut: u64,
    act: ActScope,
    dispatch_cut: u64,
) -> bool {
    let mut i: usize = 0;
    while i < stops.len() {
        let s = stops[i];
        if s.issuer_id == principal_id
            && mandate_issued_cut <= s.issued_at_cut
            && s.issued_at_cut <= dispatch_cut
            && s.scope.covers_act(act)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn lookup_usage(usages: &[MandateUsage], mandate_id: u64) -> (u64, Q) {
    let mut i: usize = 0;
    while i < usages.len() {
        if usages[i].mandate_id == mandate_id {
            return (
                usages[i].attempts_used,
                usages[i].cumulative_worst_loss.clone(),
            );
        }
        i += 1;
    }
    (0, Q::zero())
}

fn q_le(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

fn basis_admitted(bounds: &MandateBounds, basis: &ClaimBasis) -> bool {
    match basis {
        ClaimBasis::Certified => true,
        ClaimBasis::RiskBudgeted { downside_budget } => {
            bounds.admits_risk_budgeted
                && !downside_budget.is_negative()
                && q_le(downside_budget, &bounds.risk_budget_limit)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_single_mandate(
    principal_id: u64,
    m: &Mandate,
    stops: &[StopInstruction],
    usages: &[MandateUsage],
    act: ActScope,
    dispatch_cut: u64,
    dispatch_utc: UtcBucket,
    act_notional: &Q,
    act_worst_loss: &Q,
    basis: &ClaimBasis,
    hard_cap_max_loss: &Q,
) -> Option<AuthorityVerdict> {
    if m.issuer_id != principal_id
        || m.issued_at_cut > dispatch_cut
        || !contains_act(&m.covered_acts, act)
    {
        return None;
    }

    if m.bounds.max_loss.is_negative()
        || !m.bounds.max_notional_per_act.is_positive()
        || m.bounds.max_attempts == 0
        || !q_le(&m.bounds.max_loss, hard_cap_max_loss)
    {
        return Some(AuthorityVerdict::RefusedInvalidBounds);
    }

    if stop_active(principal_id, stops, m.issued_at_cut, act, dispatch_cut) {
        return Some(AuthorityVerdict::RefusedStopped);
    }

    if !dispatch_utc.starts_at_or_after(m.bounds.valid_from)
        || !dispatch_utc.ends_at_or_before(m.bounds.valid_until)
    {
        return Some(AuthorityVerdict::RefusedOutsideTimeWindow);
    }

    let (attempts_used, cum_loss) = lookup_usage(usages, m.mandate_id);
    if attempts_used >= m.bounds.max_attempts {
        return Some(AuthorityVerdict::RefusedAttemptsExhausted);
    }

    if !q_le(act_notional, &m.bounds.max_notional_per_act) {
        return Some(AuthorityVerdict::RefusedNotionalExceeded);
    }

    let next_cum_loss = cum_loss.add(act_worst_loss);
    if !q_le(&next_cum_loss, &m.bounds.max_loss) {
        return Some(AuthorityVerdict::RefusedLossCapExceeded);
    }

    if !basis_admitted(&m.bounds, basis) {
        return Some(AuthorityVerdict::RefusedRiskBudgetUnauthorized);
    }

    Some(AuthorityVerdict::AuthorizedLive {
        mandate_id: m.mandate_id,
    })
}

/// Check live dispatch authorization under principal mandates, stops, whole-bucket validity
/// windows, barred-lineage rules (e.g. PMUS Rule 5.3(n)(vii)), and an upper `hard_cap_max_loss`
/// (e.g. `$20.00`).
#[allow(clippy::too_many_arguments)]
pub fn check_live_dispatch_authorized(
    principal_id: u64,
    mandates: &[Mandate],
    stops: &[StopInstruction],
    usages: &[MandateUsage],
    act: ActScope,
    dispatch_cut: u64,
    dispatch_utc: UtcBucket,
    act_notional: &Q,
    act_worst_loss: &Q,
    basis: &ClaimBasis,
    act_lineage: &[u64],
    barred_classes: &[u64],
    hard_cap_max_loss: &Q,
) -> AuthorityVerdict {
    if has_barred_lineage(act_lineage, barred_classes) {
        return AuthorityVerdict::RefusedBarredLineage;
    }
    if act_notional.is_negative() || act_worst_loss.is_negative() || hard_cap_max_loss.is_negative()
    {
        return AuthorityVerdict::RefusedInvalidBounds;
    }

    let mut first_failure = AuthorityVerdict::RefusedNoMatchingMandate;
    let mut i: usize = 0;
    while i < mandates.len() {
        let m = &mandates[i];
        i += 1;
        if let Some(verdict) = check_single_mandate(
            principal_id,
            m,
            stops,
            usages,
            act,
            dispatch_cut,
            dispatch_utc,
            act_notional,
            act_worst_loss,
            basis,
            hard_cap_max_loss,
        ) {
            if matches!(verdict, AuthorityVerdict::AuthorizedLive { .. }) {
                return verdict;
            }
            first_failure = verdict;
        }
    }

    first_failure
}

/// Check distressed-account recovery authorization under explicit `DistressedRecoveryMandate`s.
#[allow(clippy::too_many_arguments)]
pub fn check_recovery_dispatch_authorized(
    principal_id: u64,
    recovery_mandates: &[DistressedRecoveryMandate],
    account_id: u64,
    act: ActScope,
    dispatch_cut: u64,
    dispatch_utc: UtcBucket,
    recovery_loss: &Q,
) -> AuthorityVerdict {
    if recovery_loss.is_negative() {
        return AuthorityVerdict::RefusedInvalidBounds;
    }
    let mut i: usize = 0;
    while i < recovery_mandates.len() {
        let rm = &recovery_mandates[i];
        i += 1;
        if rm.issuer_id == principal_id
            && rm.account_id == account_id
            && rm.issued_at_cut <= dispatch_cut
            && contains_act(&rm.permitted_reductions, act)
            && !rm.max_recovery_loss.is_negative()
            && q_le(recovery_loss, &rm.max_recovery_loss)
            && dispatch_utc.ends_at_or_before(rm.valid_until)
        {
            return AuthorityVerdict::AuthorizedRecovery {
                mandate_id: rm.mandate_id,
            };
        }
    }
    AuthorityVerdict::RefusedNoMatchingMandate
}
