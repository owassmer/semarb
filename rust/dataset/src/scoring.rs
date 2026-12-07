//! Three separated scoring claims on arbitrary-precision Lean-proved `exact::num::Q`
//! (`2026-12-07-dataset-fold.md` §5, zero `i128` overflow cliff!):
//!
//! 1. **Claim A ([`ProperScoreReport`]):** Exact rational Brier score + assumption-free population
//!    censoring brackets `[s / n, (s + m) / n]`.
//! 2. **Claim B ([`EscrowEProcess`]):** Schedule-bound escrow anytime e-process wealth ledger.
//! 3. **Claim C ([`EconomicAssessment`]):** Keeper-tied economic assessment + named baseline.
//! 4. **Observation-verified [`LikelihoodKlBallCertificate`], [`TrajectoryLawTransportCertificate`],
//!    [`verify_pinsker_outer_radius`], and arbitrary-precision [`exact_ln_bounds`].**

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use exact::num::Q;
use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest};

use crate::num_util::{
    hash_q, q_ceil_on_grid, q_div, q_floor_on_grid, q_ge, q_gt, q_le, q_lt, q_ratio_u64,
    q_to_ratio_string,
};
use crate::objects::{Dataset, ForecastId, PosingId, RecordedForecastIssuance};
use crate::DatasetError;

// =================================================================================================
// Claim A: Proper scores + exact population censoring brackets [s/n, (s+m)/n]
// =================================================================================================

#[derive(Clone, PartialEq, Eq)]
pub struct ScoredUnit {
    pub posing_id: PosingId,
    pub forecast_id: ForecastId,
    pub dependence_cluster: String,
    pub issued_prob: Q,
    pub revealed_outcome: Option<Q>,
}

impl fmt::Debug for ScoredUnit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScoredUnit")
            .field("posing_id", &self.posing_id)
            .field("forecast_id", &self.forecast_id)
            .field("issued_prob", &q_to_ratio_string(&self.issued_prob))
            .field(
                "revealed_outcome",
                &self.revealed_outcome.as_ref().map(q_to_ratio_string),
            )
            .finish()
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct ProperScoreReport {
    pub scoring_cut: Cut,
    pub eligible_n: u64,
    pub revealed_n: u64,
    pub missing_n: u64,
    pub revealed_outcome_sum: Q,
    pub population_frequency_bracket: (Q, Q),
    pub revealed_brier: Option<Q>,
    pub population_brier_bracket: (Q, Q),
    pub cluster_counts: BTreeMap<String, (u64, u64)>,
}

impl fmt::Debug for ProperScoreReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProperScoreReport")
            .field("eligible_n", &self.eligible_n)
            .field("revealed_n", &self.revealed_n)
            .field("missing_n", &self.missing_n)
            .field(
                "revealed_brier",
                &self.revealed_brier.as_ref().map(q_to_ratio_string),
            )
            .finish()
    }
}

pub fn score_proper_population(
    scoring_cut: Cut,
    units: &[ScoredUnit],
) -> Result<ProperScoreReport, DatasetError> {
    if units.is_empty() {
        return Err(DatasetError::ScoringViolation {
            detail: "cannot compute proper score report on empty eligible population".to_owned(),
        });
    }
    let eligible_n = u64::try_from(units.len()).expect("units len fits u64");
    let n_q = Q::from_u64(eligible_n);
    let q0 = Q::zero();
    let q1 = Q::one();
    let mut revealed_n = 0u64;
    let mut missing_n = 0u64;
    let mut outcome_sum = Q::zero();
    let mut brier_sum = Q::zero();
    let mut missing_max_brier_sum = Q::zero();
    let mut cluster_counts: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut seen_posings: BTreeSet<PosingId> = BTreeSet::new();
    let mut seen_forecasts: BTreeSet<ForecastId> = BTreeSet::new();

    for u in units {
        if !seen_posings.insert(u.posing_id) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "duplicate posing {} in eligible scoring population",
                    u.posing_id.0
                ),
            });
        }
        if !seen_forecasts.insert(u.forecast_id) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "duplicate forecast {} in eligible scoring population",
                    u.forecast_id.0
                ),
            });
        }
        if q_lt(&u.issued_prob, &q0) || q_gt(&u.issued_prob, &q1) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "forecast {} issued_prob {} outside [0, 1]",
                    u.forecast_id.0,
                    q_to_ratio_string(&u.issued_prob)
                ),
            });
        }
        let cluster = cluster_counts
            .entry(u.dependence_cluster.clone())
            .or_insert((0, 0));
        cluster.0 += 1;

        match &u.revealed_outcome {
            Some(y) => {
                if q_lt(y, &q0) || q_gt(y, &q1) {
                    return Err(DatasetError::ScoringViolation {
                        detail: format!(
                            "posing {} revealed outcome {} outside [0, 1]",
                            u.posing_id.0,
                            q_to_ratio_string(y)
                        ),
                    });
                }
                revealed_n += 1;
                cluster.1 += 1;
                outcome_sum = outcome_sum.add(y);
                let diff = u.issued_prob.sub(y);
                let sq = diff.mul(&diff);
                brier_sum = brier_sum.add(&sq);
            }
            None => {
                missing_n += 1;
                let b0 = u.issued_prob.mul(&u.issued_prob);
                let one_minus_p = q1.sub(&u.issued_prob);
                let b1 = one_minus_p.mul(&one_minus_p);
                let worst = b0.max(&b1);
                missing_max_brier_sum = missing_max_brier_sum.add(&worst);
            }
        }
    }

    let freq_lo = q_div(&outcome_sum, &n_q)?;
    let freq_hi = q_div(&outcome_sum.add(&Q::from_u64(missing_n)), &n_q)?;
    let revealed_brier = if revealed_n > 0 {
        Some(q_div(&brier_sum, &Q::from_u64(revealed_n))?)
    } else {
        None
    };
    let pop_brier_lo = q_div(&brier_sum, &n_q)?;
    let pop_brier_hi = q_div(&brier_sum.add(&missing_max_brier_sum), &n_q)?;

    Ok(ProperScoreReport {
        scoring_cut,
        eligible_n,
        revealed_n,
        missing_n,
        revealed_outcome_sum: outcome_sum,
        population_frequency_bracket: (freq_lo, freq_hi),
        revealed_brier,
        population_brier_bracket: (pop_brier_lo, pop_brier_hi),
        cluster_counts,
    })
}

// =================================================================================================
// Claim B: Schedule-bound Escrow-grounded Anytime E-Process
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TicketId(pub u64);

#[derive(Clone, PartialEq, Eq)]
pub struct OutcomePayoffRule {
    pub settled_factor: Q,
    pub unrevealed_factor: Q,
}

impl fmt::Debug for OutcomePayoffRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutcomePayoffRule")
            .field("settled_factor", &q_to_ratio_string(&self.settled_factor))
            .field(
                "unrevealed_factor",
                &q_to_ratio_string(&self.unrevealed_factor),
            )
            .finish()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PayoffSchedule {
    pub outcomes: BTreeMap<String, OutcomePayoffRule>,
}

impl PayoffSchedule {
    pub fn new(outcomes: BTreeMap<String, OutcomePayoffRule>) -> Result<Self, DatasetError> {
        if outcomes.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "payoff schedule must specify at least one outcome".to_owned(),
            });
        }
        for (k, rule) in &outcomes {
            if rule.settled_factor.is_negative() || rule.unrevealed_factor.is_negative() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "outcome `{k}` has negative factor (settled={}, unrevealed={})",
                        q_to_ratio_string(&rule.settled_factor),
                        q_to_ratio_string(&rule.unrevealed_factor)
                    ),
                });
            }
        }
        Ok(PayoffSchedule { outcomes })
    }

    pub fn permits_unconditional_refund(&self) -> bool {
        let one = Q::one();
        self.outcomes.values().all(|r| r.unrevealed_factor == one)
    }

    pub fn settled_factor_for(&self, observed_outcome: &str) -> Result<Q, DatasetError> {
        self.outcomes
            .get(observed_outcome)
            .map(|r| r.settled_factor.clone())
            .ok_or_else(|| DatasetError::ScoringViolation {
                detail: format!(
                    "observed outcome `{observed_outcome}` is not committed in ticket's opening PayoffSchedule"
                ),
            })
    }

    pub fn effective_factor(&self, outcome_key: &str, revealed: bool) -> Result<Q, DatasetError> {
        let Some(rule) = self.outcomes.get(outcome_key) else {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "null-law atom references outcome `{outcome_key}` absent from PayoffSchedule"
                ),
            });
        };
        Ok(if revealed {
            rule.settled_factor.clone()
        } else {
            rule.unrevealed_factor.clone()
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct ScheduleNullAtom {
    pub outcome_key: String,
    pub revealed: bool,
    pub probability: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct ScheduleNullLaw {
    pub null_law_name: String,
    pub atoms: Vec<ScheduleNullAtom>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct JointNullAtom {
    pub state_label: String,
    pub probability: Q,
    pub effective_factor: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct NullLawCheck {
    pub null_law_name: String,
    pub atoms: Vec<JointNullAtom>,
}

pub fn verify_supermartingale_null_laws(null_laws: &[NullLawCheck]) -> Result<(), DatasetError> {
    if null_laws.is_empty() {
        return Err(DatasetError::ScoringViolation {
            detail: "anytime e-process update requires at least one declared null law".to_owned(),
        });
    }
    let one = Q::one();
    for law in null_laws {
        if law.atoms.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: format!("null law `{}` has zero atoms", law.null_law_name),
            });
        }
        let mut prob_sum = Q::zero();
        let mut mean_factor = Q::zero();
        for atom in &law.atoms {
            if atom.probability.is_negative() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "null law `{}` atom `{}` has negative probability {}",
                        law.null_law_name,
                        atom.state_label,
                        q_to_ratio_string(&atom.probability)
                    ),
                });
            }
            if atom.effective_factor.is_negative() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "null law `{}` atom `{}` violates nonnegative capital with factor {}",
                        law.null_law_name,
                        atom.state_label,
                        q_to_ratio_string(&atom.effective_factor)
                    ),
                });
            }
            prob_sum = prob_sum.add(&atom.probability);
            mean_factor = mean_factor.add(&atom.probability.mul(&atom.effective_factor));
        }
        if prob_sum != one {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "null law `{}` probabilities sum to {}, expected 1",
                    law.null_law_name,
                    q_to_ratio_string(&prob_sum)
                ),
            });
        }
        if q_gt(&mean_factor, &one) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "null law `{}` fails Ville supermartingale bound: E[factor] = {} > 1",
                    law.null_law_name,
                    q_to_ratio_string(&mean_factor)
                ),
            });
        }
    }
    Ok(())
}

pub fn verify_schedule_under_null_laws(
    schedule: &PayoffSchedule,
    null_laws: &[ScheduleNullLaw],
) -> Result<(), DatasetError> {
    if null_laws.is_empty() {
        return Err(DatasetError::ScoringViolation {
            detail: "ticket opening requires at least one null law over its PayoffSchedule"
                .to_owned(),
        });
    }
    let mut derived = Vec::with_capacity(null_laws.len());
    for law in null_laws {
        let mut atoms = Vec::with_capacity(law.atoms.len());
        for a in &law.atoms {
            let factor = schedule.effective_factor(&a.outcome_key, a.revealed)?;
            atoms.push(JointNullAtom {
                state_label: format!("{}(revealed={})", a.outcome_key, a.revealed),
                probability: a.probability.clone(),
                effective_factor: factor,
            });
        }
        derived.push(NullLawCheck {
            null_law_name: law.null_law_name.clone(),
            atoms,
        });
    }
    verify_supermartingale_null_laws(&derived)
}

#[derive(Clone, PartialEq, Eq)]
pub struct OpenEscrowTicket {
    pub id: TicketId,
    pub posing_id: PosingId,
    pub opened_cut: Cut,
    pub escrowed_stake: Q,
    pub schedule: PayoffSchedule,
    pub verified_null_laws: Vec<String>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum TicketResolution {
    Settled {
        ticket_id: TicketId,
        settled_cut: Cut,
        observed_outcome: String,
        applied_factor: Q,
        stake: Q,
        payout: Q,
    },
    Refunded {
        ticket_id: TicketId,
        refunded_cut: Cut,
        stake_returned: Q,
        justification: String,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct EscrowEProcess {
    pub initial_wealth: Q,
    pub free_wealth: Q,
    pub open_tickets: BTreeMap<TicketId, OpenEscrowTicket>,
    pub resolutions: Vec<TicketResolution>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct TicketOpening {
    pub id: TicketId,
    pub posing_id: PosingId,
    pub opened_cut: Cut,
    pub stake: Q,
    pub schedule: PayoffSchedule,
}

impl EscrowEProcess {
    pub fn new(initial_wealth: Q) -> Result<Self, DatasetError> {
        if !initial_wealth.is_positive() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "initial wealth must be positive, got {}",
                    q_to_ratio_string(&initial_wealth)
                ),
            });
        }
        Ok(EscrowEProcess {
            free_wealth: initial_wealth.clone(),
            initial_wealth,
            open_tickets: BTreeMap::new(),
            resolutions: Vec::new(),
        })
    }

    pub fn total_wealth(&self) -> Result<Q, DatasetError> {
        let mut total = self.free_wealth.clone();
        for t in self.open_tickets.values() {
            total = total.add(&t.escrowed_stake);
        }
        Ok(total)
    }

    pub fn open_ticket(
        &mut self,
        opening: TicketOpening,
        schedule_null_laws: &[ScheduleNullLaw],
        joint_portfolio_null_laws: Option<&[NullLawCheck]>,
    ) -> Result<(), DatasetError> {
        if self.open_tickets.contains_key(&opening.id) {
            return Err(DatasetError::ScoringViolation {
                detail: format!("ticket {} already open", opening.id.0),
            });
        }
        if !opening.stake.is_positive() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} stake must be positive, got {}",
                    opening.id.0,
                    q_to_ratio_string(&opening.stake)
                ),
            });
        }
        if q_gt(&opening.stake, &self.free_wealth) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} stake {} exceeds free wealth {}",
                    opening.id.0,
                    q_to_ratio_string(&opening.stake),
                    q_to_ratio_string(&self.free_wealth)
                ),
            });
        }
        verify_schedule_under_null_laws(&opening.schedule, schedule_null_laws)?;
        if let Some(joint) = joint_portfolio_null_laws {
            verify_supermartingale_null_laws(joint)?;
        }
        let verified_null_laws: Vec<String> = schedule_null_laws
            .iter()
            .map(|l| l.null_law_name.clone())
            .collect();
        self.free_wealth = self.free_wealth.sub(&opening.stake);
        self.open_tickets.insert(
            opening.id,
            OpenEscrowTicket {
                id: opening.id,
                posing_id: opening.posing_id,
                opened_cut: opening.opened_cut,
                escrowed_stake: opening.stake,
                schedule: opening.schedule,
                verified_null_laws,
            },
        );
        Ok(())
    }

    pub fn settle_ticket(
        &mut self,
        id: TicketId,
        settled_cut: Cut,
        observed_outcome: &str,
    ) -> Result<Q, DatasetError> {
        let Some(ticket) = self.open_tickets.remove(&id) else {
            return Err(DatasetError::ScoringViolation {
                detail: format!("cannot settle unknown or already closed ticket {}", id.0),
            });
        };
        if settled_cut.next < ticket.opened_cut.next {
            self.open_tickets.insert(id, ticket);
            return Err(DatasetError::CutViolation {
                detail: format!("ticket {} settled_cut precedes opened_cut", id.0),
            });
        }
        let factor = match ticket.schedule.settled_factor_for(observed_outcome) {
            Ok(f) => f,
            Err(err) => {
                self.open_tickets.insert(id, ticket);
                return Err(err);
            }
        };
        let payout = ticket.escrowed_stake.mul(&factor);
        self.free_wealth = self.free_wealth.add(&payout);
        self.resolutions.push(TicketResolution::Settled {
            ticket_id: id,
            settled_cut,
            observed_outcome: observed_outcome.to_owned(),
            applied_factor: factor,
            stake: ticket.escrowed_stake,
            payout: payout.clone(),
        });
        Ok(payout)
    }

    pub fn refund_ticket(
        &mut self,
        id: TicketId,
        refunded_cut: Cut,
        justification: impl Into<String>,
    ) -> Result<(), DatasetError> {
        let Some(ticket) = self.open_tickets.remove(&id) else {
            return Err(DatasetError::ScoringViolation {
                detail: format!("cannot refund unknown or already closed ticket {}", id.0),
            });
        };
        if refunded_cut.next < ticket.opened_cut.next {
            self.open_tickets.insert(id, ticket);
            return Err(DatasetError::CutViolation {
                detail: format!("ticket {} refunded_cut precedes opened_cut", id.0),
            });
        }
        if !ticket.schedule.permits_unconditional_refund() {
            self.open_tickets.insert(id, ticket);
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} opening PayoffSchedule did not prove unrevealed_factor == 1 across all outcomes; refund refused",
                    id.0
                ),
            });
        }
        self.free_wealth = self.free_wealth.add(&ticket.escrowed_stake);
        self.resolutions.push(TicketResolution::Refunded {
            ticket_id: id,
            refunded_cut,
            stake_returned: ticket.escrowed_stake,
            justification: justification.into(),
        });
        Ok(())
    }
}

// =================================================================================================
// Claim C: Keeper-tied economic assessment + named published-price baseline
// =================================================================================================

#[derive(Clone, PartialEq, Eq)]
pub enum EvidenceGrade {
    RealizedKeeperCash {
        keeper_reconciliation_cut: Cut,
        reconciliation_residual: Q,
    },
    CausalReplay {
        input_cut: Cut,
        fit_cutoff_cut: Cut,
        fill_basis: String,
        price_basis: String,
    },
    Modeled {
        model_ref: String,
        assumptions: String,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct PublishedPriceBaseline {
    pub baseline_name: String,
    pub payoff_spec: String,
    pub price_basis: String,
    pub probability_interpretation: String,
    pub baseline_brier: Option<Q>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapitalRecovery {
    AwaitingFirstObservation,
    Observed {
        completed_round_trips: u64,
        median_recovery_ns: u64,
        max_recovery_ns: u64,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct EconomicAssessment {
    pub policy_id: String,
    pub grade: EvidenceGrade,
    pub deduplicated_executable_depth_usd: Q,
    pub gross_trading_pnl_usd: Q,
    pub venue_fees_usd: Q,
    pub incomplete_trade_losses_usd: Q,
    pub peak_funding_and_maintenance_usd: Q,
    pub capital_recovery: CapitalRecovery,
    pub baseline: Option<PublishedPriceBaseline>,
}

impl EconomicAssessment {
    pub fn net_cash_usd(&self) -> Result<Q, DatasetError> {
        Ok(self
            .gross_trading_pnl_usd
            .sub(&self.venue_fees_usd)
            .sub(&self.incomplete_trade_losses_usd))
    }
}

// =================================================================================================
// Observation-Verified Likelihood-Regret KL-Ball Certificate & Certified Outer Enclosures
// =================================================================================================

#[derive(Clone, PartialEq, Eq)]
pub struct LikelihoodKlBallCertificate {
    sample_count_t: u64,
    min_observed_likelihood: Q,
    log_regret_bound_r: Q,
    survival_alpha: Q,
    kl_radius_upper_rho: Q,
    scope_id: String,
    population_id: String,
    observations_verified: bool,
    empirical_yes_rate: Q,
    cand_yes_prob: Q,
    observations_digest: Digest,
}

impl fmt::Debug for LikelihoodKlBallCertificate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LikelihoodKlBallCertificate")
            .field("sample_count_t", &self.sample_count_t)
            .field(
                "kl_radius_upper_rho",
                &q_to_ratio_string(&self.kl_radius_upper_rho),
            )
            .field("scope_id", &self.scope_id)
            .field("population_id", &self.population_id)
            .field("observations_verified", &self.observations_verified)
            .finish()
    }
}

impl LikelihoodKlBallCertificate {
    fn verify_algebraic_premises(
        sample_count_t: u64,
        min_observed_likelihood: &Q,
        log_regret_bound_r: &Q,
        survival_alpha: &Q,
        kl_radius_upper_rho: &Q,
        scope_id: &str,
        population_id: &str,
    ) -> Result<(), DatasetError> {
        let q0 = Q::zero();
        let q1 = Q::one();
        if sample_count_t == 0 {
            return Err(DatasetError::ScoringViolation {
                detail: "KL-ball certificate requires positive count T > 0".to_owned(),
            });
        }
        if scope_id.is_empty() || population_id.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "KL-ball certificate requires non-empty scope_id and population_id"
                    .to_owned(),
            });
        }
        if !min_observed_likelihood.is_positive() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "KL-ball certificate requires strictly positive observed likelihoods, got {}",
                    q_to_ratio_string(min_observed_likelihood)
                ),
            });
        }
        if log_regret_bound_r.is_negative() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "log regret bound {} cannot be negative",
                    q_to_ratio_string(log_regret_bound_r)
                ),
            });
        }
        if q_le(survival_alpha, &q0) || q_ge(survival_alpha, &q1) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "survival alpha {} must lie in (0, 1)",
                    q_to_ratio_string(survival_alpha)
                ),
            });
        }
        let inv_alpha = q_div(&q1, survival_alpha)?;
        let (_, ln_inv_alpha_hi) = exact_ln_bounds(&inv_alpha)?;
        let required_rho = q_div(
            &ln_inv_alpha_hi.add(log_regret_bound_r),
            &Q::from_u64(sample_count_t),
        )?;
        if q_lt(kl_radius_upper_rho, &required_rho) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "claimed KL radius upper bound {} < certified (ln(1/alpha)+R)/T bound {}",
                    q_to_ratio_string(kl_radius_upper_rho),
                    q_to_ratio_string(&required_rho)
                ),
            });
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn verified_from_observations(
        outcomes: &[bool],
        pred_yes_probs: &[Q],
        cand_yes_prob: Q,
        log_regret_bound_r: Q,
        survival_alpha: Q,
        kl_radius_upper_rho: Q,
        scope_id: impl Into<String>,
        population_id: impl Into<String>,
    ) -> Result<Self, DatasetError> {
        let scope_id = scope_id.into();
        let population_id = population_id.into();
        let q0 = Q::zero();
        let q1 = Q::one();
        if outcomes.is_empty() || outcomes.len() != pred_yes_probs.len() {
            return Err(DatasetError::ScoringViolation {
                detail: "outcomes and pred_yes_probs must be non-empty and equal length".to_owned(),
            });
        }
        if q_lt(&cand_yes_prob, &q0) || q_gt(&cand_yes_prob, &q1) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "candidate probability {} must lie in [0, 1]",
                    q_to_ratio_string(&cand_yes_prob)
                ),
            });
        }
        if q_le(&survival_alpha, &q0) || q_ge(&survival_alpha, &q1) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "survival alpha {} must lie in (0, 1)",
                    q_to_ratio_string(&survival_alpha)
                ),
            });
        }

        const GRID: u64 = 1_000_000;
        let t_count = u64::try_from(outcomes.len()).expect("len fits u64");
        let mut yes_count: u64 = 0;
        let mut min_lik = Q::one();
        let mut log_q_lo = Q::zero();
        let mut log_q_hi = Q::zero();
        let mut log_p_lo = Q::zero();

        let mut obs_hasher = Sha256::new();
        obs_hasher.update(b"semarb/kl_observations/v2\0");
        obs_hasher.update(t_count.to_le_bytes());
        hash_q(&mut obs_hasher, &cand_yes_prob);

        for (&y, p_yes) in outcomes.iter().zip(pred_yes_probs.iter()) {
            if q_lt(p_yes, &q0) || q_gt(p_yes, &q1) {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "predictor YES probability {} outside [0, 1]",
                        q_to_ratio_string(p_yes)
                    ),
                });
            }
            obs_hasher.update([u8::from(y)]);
            hash_q(&mut obs_hasher, p_yes);

            let q_t = if y {
                yes_count += 1;
                p_yes.clone()
            } else {
                q1.sub(p_yes)
            };
            let p_t = if y {
                cand_yes_prob.clone()
            } else {
                q1.sub(&cand_yes_prob)
            };
            if !q_t.is_positive() || !p_t.is_positive() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "observed likelihoods must be strictly positive, got q={}, p_cand={}",
                        q_to_ratio_string(&q_t),
                        q_to_ratio_string(&p_t)
                    ),
                });
            }
            if q_lt(&q_t, &min_lik) {
                min_lik = q_t.clone();
            }
            let (lq_lo, lq_hi) = exact_ln_bounds(&q_t)?;
            log_q_lo = q_floor_on_grid(&log_q_lo.add(&lq_lo), GRID)?;
            log_q_hi = q_ceil_on_grid(&log_q_hi.add(&lq_hi), GRID)?;

            let (lp_lo, _) = exact_ln_bounds(&p_t)?;
            log_p_lo = q_floor_on_grid(&log_p_lo.add(&lp_lo), GRID)?;
        }

        let no_count = t_count - yes_count;
        let empirical_yes_rate = q_ratio_u64(yes_count, t_count)?;
        let mut l_emp_hi = Q::zero();
        if yes_count > 0 && yes_count < t_count {
            let p_hat_no = q_ratio_u64(no_count, t_count)?;
            let (_, ln_yes_hi) = exact_ln_bounds(&empirical_yes_rate)?;
            let (_, ln_no_hi) = exact_ln_bounds(&p_hat_no)?;
            let term_yes = Q::from_u64(yes_count).mul(&ln_yes_hi);
            let term_no = Q::from_u64(no_count).mul(&ln_no_hi);
            l_emp_hi = q_ceil_on_grid(&term_yes.add(&term_no), GRID)?;
        }

        let regret_upper = l_emp_hi.sub(&log_q_lo);
        if q_gt(&regret_upper, &log_regret_bound_r) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "empirical MLE regret upper bound {} exceeds claimed log_regret_bound_r {}",
                    q_to_ratio_string(&regret_upper),
                    q_to_ratio_string(&log_regret_bound_r)
                ),
            });
        }

        let inv_alpha = q_div(&q1, &survival_alpha)?;
        let (ln_inv_alpha_lo, _) = exact_ln_bounds(&inv_alpha)?;
        let log_e_upper = log_q_hi.sub(&log_p_lo);
        if q_gt(&log_e_upper, &ln_inv_alpha_lo) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "candidate law fails sufficient survival check: log-e-value upper bound {} > ln_lo(1/alpha) {}",
                    q_to_ratio_string(&log_e_upper),
                    q_to_ratio_string(&ln_inv_alpha_lo)
                ),
            });
        }

        Self::verify_algebraic_premises(
            t_count,
            &min_lik,
            &log_regret_bound_r,
            &survival_alpha,
            &kl_radius_upper_rho,
            &scope_id,
            &population_id,
        )?;

        let mut obs_digest = [0u8; 32];
        obs_digest.copy_from_slice(&obs_hasher.finalize());

        Ok(LikelihoodKlBallCertificate {
            sample_count_t: t_count,
            min_observed_likelihood: min_lik,
            log_regret_bound_r,
            survival_alpha,
            kl_radius_upper_rho,
            scope_id,
            population_id,
            observations_verified: true,
            empirical_yes_rate,
            cand_yes_prob,
            observations_digest: Digest(obs_digest),
        })
    }

    pub fn sample_count_t(&self) -> u64 {
        self.sample_count_t
    }

    pub fn min_observed_likelihood(&self) -> &Q {
        &self.min_observed_likelihood
    }

    pub fn log_regret_bound_r(&self) -> &Q {
        &self.log_regret_bound_r
    }

    pub fn survival_alpha(&self) -> &Q {
        &self.survival_alpha
    }

    pub fn kl_radius_upper_rho(&self) -> &Q {
        &self.kl_radius_upper_rho
    }

    pub fn scope_id(&self) -> &str {
        &self.scope_id
    }

    pub fn population_id(&self) -> &str {
        &self.population_id
    }

    pub fn is_observation_verified(&self) -> bool {
        self.observations_verified
    }

    pub fn empirical_yes_rate(&self) -> &Q {
        &self.empirical_yes_rate
    }

    pub fn cand_yes_prob(&self) -> &Q {
        &self.cand_yes_prob
    }

    pub fn observations_digest(&self) -> Digest {
        self.observations_digest
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TrajectoryConditioningPredicate {
    predicate_id: String,
    scope_description: String,
    predicate_digest: Digest,
}

impl TrajectoryConditioningPredicate {
    pub fn verified(
        predicate_id: impl Into<String>,
        scope_description: impl Into<String>,
        predicate_digest: Digest,
    ) -> Result<Self, DatasetError> {
        let predicate_id = predicate_id.into();
        let scope_description = scope_description.into();
        if predicate_id.is_empty() || scope_description.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryConditioningPredicate requires non-empty predicate_id and scope_description".to_owned(),
            });
        }
        if predicate_digest == Digest([0u8; 32]) {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryConditioningPredicate refuses all-zero predicate_digest"
                    .to_owned(),
            });
        }
        Ok(TrajectoryConditioningPredicate {
            predicate_id,
            scope_description,
            predicate_digest,
        })
    }

    pub fn predicate_id(&self) -> &str {
        &self.predicate_id
    }

    pub fn scope_description(&self) -> &str {
        &self.scope_description
    }

    pub fn predicate_digest(&self) -> Digest {
        self.predicate_digest
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct TrajectoryOutcome {
    outcome_id: String,
    net_cash_payoff: Q,
    worst_prefix_downside: Q,
    capital_occupancy_ns: u64,
}

impl TrajectoryOutcome {
    pub fn new(
        outcome_id: impl Into<String>,
        net_cash_payoff: Q,
        worst_prefix_downside: Q,
        capital_occupancy_ns: u64,
    ) -> Result<Self, DatasetError> {
        let outcome_id = outcome_id.into();
        if outcome_id.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryOutcome requires non-empty outcome_id".to_owned(),
            });
        }
        if worst_prefix_downside.is_negative() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "TrajectoryOutcome `{outcome_id}` worst_prefix_downside ({}) must be >= 0",
                    q_to_ratio_string(&worst_prefix_downside)
                ),
            });
        }
        Ok(TrajectoryOutcome {
            outcome_id,
            net_cash_payoff,
            worst_prefix_downside,
            capital_occupancy_ns,
        })
    }

    pub fn outcome_id(&self) -> &str {
        &self.outcome_id
    }

    pub fn net_cash_payoff(&self) -> &Q {
        &self.net_cash_payoff
    }

    pub fn worst_prefix_downside(&self) -> &Q {
        &self.worst_prefix_downside
    }

    pub fn capital_occupancy_ns(&self) -> u64 {
        self.capital_occupancy_ns
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct TrajectoryCredalLaw {
    law_id: String,
    probabilities: Vec<Q>,
}

impl TrajectoryCredalLaw {
    pub fn new(law_id: impl Into<String>, probabilities: Vec<Q>) -> Result<Self, DatasetError> {
        let law_id = law_id.into();
        if law_id.is_empty() || probabilities.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryCredalLaw requires non-empty law_id and probabilities"
                    .to_owned(),
            });
        }
        let q0 = Q::zero();
        let q1 = Q::one();
        let mut sum = Q::zero();
        for p in &probabilities {
            if q_lt(p, &q0) || q_gt(p, &q1) {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "TrajectoryCredalLaw `{law_id}` entry {} outside [0, 1]",
                        q_to_ratio_string(p)
                    ),
                });
            }
            sum = sum.add(p);
        }
        if sum != q1 {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "TrajectoryCredalLaw `{law_id}` sums to {}, expected 1",
                    q_to_ratio_string(&sum)
                ),
            });
        }
        Ok(TrajectoryCredalLaw {
            law_id,
            probabilities,
        })
    }

    pub fn law_id(&self) -> &str {
        &self.law_id
    }

    pub fn probabilities(&self) -> &[Q] {
        &self.probabilities
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct TrajectoryLawTransportCertificate {
    model_bundle_digest: Digest,
    scope_id: String,
    population_id: String,
    selected_cut: Cut,
    issued_cut: Cut,
    conditioning: TrajectoryConditioningPredicate,
    outcomes: Vec<TrajectoryOutcome>,
    calibrated_credal_family: Vec<TrajectoryCredalLaw>,
    tv_transport_bound: Q,
    censoring_bracket: (Q, Q),
    transport_proof_digest: Digest,
    recorded_issuance_count: u64,
    resolved_issuance_count: u64,
    censored_issuance_count: u64,
    recorded_issuances_digest: Digest,
}

impl fmt::Debug for TrajectoryLawTransportCertificate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrajectoryLawTransportCertificate")
            .field("scope_id", &self.scope_id)
            .field("population_id", &self.population_id)
            .field(
                "tv_transport_bound",
                &q_to_ratio_string(&self.tv_transport_bound),
            )
            .field("recorded_issuance_count", &self.recorded_issuance_count)
            .finish()
    }
}

impl TrajectoryLawTransportCertificate {
    #[allow(clippy::too_many_arguments)]
    pub fn verified_on(
        dataset: &Dataset,
        model_bundle_digest: Digest,
        scope_id: impl Into<String>,
        population_id: impl Into<String>,
        selected_cut: Cut,
        issued_cut: Cut,
        conditioning: TrajectoryConditioningPredicate,
        outcomes: Vec<TrajectoryOutcome>,
        calibrated_credal_family: Vec<TrajectoryCredalLaw>,
        tv_transport_bound: Q,
        censoring_bracket: (Q, Q),
        transport_proof_digest: Digest,
        recorded_issuances: &[RecordedForecastIssuance],
    ) -> Result<Self, DatasetError> {
        let scope_id = scope_id.into();
        let population_id = population_id.into();
        let q0 = Q::zero();
        let q1 = Q::one();
        if scope_id.is_empty() || population_id.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail:
                    "TrajectoryLawTransportCertificate requires non-empty scope_id and population_id"
                        .to_owned(),
            });
        }
        let zero_digest = Digest([0u8; 32]);
        if model_bundle_digest == zero_digest || transport_proof_digest == zero_digest {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate refuses all-zero digests".to_owned(),
            });
        }
        if outcomes.is_empty()
            || calibrated_credal_family.is_empty()
            || recorded_issuances.is_empty()
        {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate requires non-empty outcomes, credal family, and recorded issuances".to_owned(),
            });
        }
        for law in &calibrated_credal_family {
            if law.probabilities.len() != outcomes.len() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "TrajectoryCredalLaw `{}` length {} != outcomes count {}",
                        law.law_id,
                        law.probabilities.len(),
                        outcomes.len()
                    ),
                });
            }
        }
        dataset.assert_authenticated_cut(selected_cut)?;
        dataset.assert_authenticated_cut(issued_cut)?;
        if selected_cut.next > issued_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "TrajectoryLawTransportCertificate selected_cut ({}) post-dates issued_cut ({})",
                    selected_cut.next.0, issued_cut.next.0
                ),
            });
        }
        if q_lt(&tv_transport_bound, &q0) || q_gt(&tv_transport_bound, &q1) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "tv_transport_bound {} must lie in [0, 1]",
                    q_to_ratio_string(&tv_transport_bound)
                ),
            });
        }
        let (ref c_lo, ref c_hi) = censoring_bracket;
        if q_lt(c_lo, &q0) || q_gt(c_hi, &q1) || q_gt(c_lo, c_hi) {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "invalid censoring_bracket [{}, {}]",
                    q_to_ratio_string(c_lo),
                    q_to_ratio_string(c_hi)
                ),
            });
        }

        let mut iss_hasher = Sha256::new();
        iss_hasher.update(b"semarb/trajectory_transport_issuances/v1\0");
        iss_hasher.update(conditioning.predicate_digest.0);
        let mut seen_issuances: BTreeSet<(PosingId, ForecastId)> = BTreeSet::new();
        let mut resolved_issuance_count: u64 = 0;
        let mut censored_issuance_count: u64 = 0;
        for iss in recorded_issuances {
            if !seen_issuances.insert((iss.posing_id(), iss.forecast_id())) {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "duplicate RecordedForecastIssuance (posing={}, forecast={})",
                        iss.posing_id().0,
                        iss.forecast_id().0
                    ),
                });
            }
            let Some(stmt) = dataset.recorded_forecast_statement(iss.forecast_record_seq()) else {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "RecordedForecastIssuance seq {} not found on dataset",
                        iss.forecast_record_seq().0
                    ),
                });
            };
            if stmt.posing_id() != iss.posing_id()
                || stmt.forecast_id() != iss.forecast_id()
                || stmt.recorded_at_cut() != iss.forecast_cut()
                || stmt.model_bundle_digest() != iss.model_bundle_digest()
                || stmt.scope_id() != iss.scope_id()
                || stmt.lineage_digest() != iss.lineage_digest()
            {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "RecordedForecastIssuance at seq {} does not match dataset statement",
                        iss.forecast_record_seq().0
                    ),
                });
            }
            dataset.assert_authenticated_cut(iss.forecast_cut())?;
            if iss.model_bundle_digest() != model_bundle_digest || iss.scope_id() != scope_id {
                return Err(DatasetError::ScoringViolation {
                    detail: "RecordedForecastIssuance bundle/scope mismatch".to_owned(),
                });
            }
            if iss.forecast_cut().next < selected_cut.next
                || iss.forecast_cut().next > issued_cut.next
            {
                return Err(DatasetError::CutViolation {
                    detail:
                        "RecordedForecastIssuance forecast_cut outside [selected_cut, issued_cut]"
                            .to_owned(),
                });
            }
            if let Some(est) = dataset.first_establishing_assessment(iss.posing_id()) {
                dataset.assert_authenticated_cut(est.evaluation_cut)?;
                if iss.forecast_cut().next >= est.evaluation_cut.next {
                    return Err(DatasetError::CutViolation {
                        detail:
                            "RecordedForecastIssuance forecast_cut >= first_establishing_assessment"
                                .to_owned(),
                    });
                }
                if est.evaluation_cut.next <= issued_cut.next {
                    resolved_issuance_count += 1;
                    iss_hasher.update([1u8]);
                    iss_hasher.update(est.evaluation_cut.digest.0);
                } else {
                    censored_issuance_count += 1;
                    iss_hasher.update([0u8]);
                }
            } else {
                censored_issuance_count += 1;
                iss_hasher.update([0u8]);
            }
            iss_hasher.update(iss.posing_id().0.to_le_bytes());
            iss_hasher.update(iss.forecast_id().0.to_le_bytes());
            iss_hasher.update(iss.forecast_record_seq().0.to_le_bytes());
            iss_hasher.update(iss.forecast_cut().digest.0);
        }
        if resolved_issuance_count == 0 {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate requires at least one resolved pre-determination RecordedForecastIssuance by issued_cut".to_owned(),
            });
        }
        let mut iss_digest = [0u8; 32];
        iss_digest.copy_from_slice(&iss_hasher.finalize());

        Ok(TrajectoryLawTransportCertificate {
            model_bundle_digest,
            scope_id,
            population_id,
            selected_cut,
            issued_cut,
            conditioning,
            outcomes,
            calibrated_credal_family,
            tv_transport_bound,
            censoring_bracket,
            transport_proof_digest,
            recorded_issuance_count: u64::try_from(recorded_issuances.len())
                .expect("issuances len fits u64"),
            resolved_issuance_count,
            censored_issuance_count,
            recorded_issuances_digest: Digest(iss_digest),
        })
    }

    pub fn model_bundle_digest(&self) -> Digest {
        self.model_bundle_digest
    }

    pub fn scope_id(&self) -> &str {
        &self.scope_id
    }

    pub fn population_id(&self) -> &str {
        &self.population_id
    }

    pub fn selected_cut(&self) -> Cut {
        self.selected_cut
    }

    pub fn issued_cut(&self) -> Cut {
        self.issued_cut
    }

    pub fn conditioning(&self) -> &TrajectoryConditioningPredicate {
        &self.conditioning
    }

    pub fn outcomes(&self) -> &[TrajectoryOutcome] {
        &self.outcomes
    }

    pub fn calibrated_credal_family(&self) -> &[TrajectoryCredalLaw] {
        &self.calibrated_credal_family
    }

    pub fn tv_transport_bound(&self) -> &Q {
        &self.tv_transport_bound
    }

    pub fn censoring_bracket(&self) -> (&Q, &Q) {
        (&self.censoring_bracket.0, &self.censoring_bracket.1)
    }

    pub fn transport_proof_digest(&self) -> Digest {
        self.transport_proof_digest
    }

    pub fn recorded_issuance_count(&self) -> u64 {
        self.recorded_issuance_count
    }

    pub fn resolved_issuance_count(&self) -> u64 {
        self.resolved_issuance_count
    }

    pub fn censored_issuance_count(&self) -> u64 {
        self.censored_issuance_count
    }

    pub fn recorded_issuances_digest(&self) -> Digest {
        self.recorded_issuances_digest
    }

    pub fn net_cash_expectation_bracket(&self) -> Result<(Q, Q), DatasetError> {
        let mut min_pay = self.outcomes[0].net_cash_payoff.clone();
        let mut max_pay = min_pay.clone();
        for o in &self.outcomes[1..] {
            min_pay = min_pay.min(&o.net_cash_payoff);
            max_pay = max_pay.max(&o.net_cash_payoff);
        }
        let span = max_pay.sub(&min_pay);
        let shift = self.tv_transport_bound.mul(&span);

        let mut min_exp: Option<Q> = None;
        let mut max_exp: Option<Q> = None;
        for law in &self.calibrated_credal_family {
            let mut acc = Q::zero();
            for (p, o) in law.probabilities.iter().zip(self.outcomes.iter()) {
                acc = acc.add(&p.mul(&o.net_cash_payoff));
            }
            min_exp = match min_exp {
                None => Some(acc.clone()),
                Some(cur) => Some(cur.min(&acc)),
            };
            max_exp = match max_exp {
                None => Some(acc),
                Some(cur) => Some(cur.max(&acc)),
            };
        }
        let lo_raw = min_exp.expect("inhabited K").sub(&shift);
        let hi_raw = max_exp.expect("inhabited K").add(&shift);
        Ok((lo_raw.max(&min_pay), hi_raw.min(&max_pay)))
    }

    pub fn worst_prefix_downside_upper_bound(&self) -> Q {
        let mut worst = Q::zero();
        for (idx, o) in self.outcomes.iter().enumerate() {
            let reachable = self.tv_transport_bound.is_positive()
                || self
                    .calibrated_credal_family
                    .iter()
                    .any(|law| law.probabilities[idx].is_positive());
            if reachable {
                worst = worst.max(&o.worst_prefix_downside);
            }
        }
        worst
    }

    pub fn binary_probability_enclosure(&self) -> Result<Option<(Q, Q)>, DatasetError> {
        if self.outcomes.len() != 2 {
            return Ok(None);
        }
        let mut p_min = self.calibrated_credal_family[0].probabilities[0].clone();
        let mut p_max = p_min.clone();
        for law in &self.calibrated_credal_family[1..] {
            p_min = p_min.min(&law.probabilities[0]);
            p_max = p_max.max(&law.probabilities[0]);
        }
        let lo = p_min.sub(&self.tv_transport_bound).max(&Q::zero());
        let hi = p_max.add(&self.tv_transport_bound).min(&Q::one());
        Ok(Some((lo, hi)))
    }
}

/// Verify an outer rational Pinsker TV radius `radius_d`: `2 * d^2 >= kl_upper_rho`.
pub fn verify_pinsker_outer_radius(radius_d: &Q, kl_upper_rho: &Q) -> Result<bool, DatasetError> {
    if radius_d.is_negative() || kl_upper_rho.is_negative() {
        return Ok(false);
    }
    let lhs = Q::from_u64(2).mul(&radius_d.mul(radius_d));
    Ok(q_ge(&lhs, kl_upper_rho))
}

/// Exact rational lower and upper bounds `(ln_lo, ln_hi)` on `ln(x)` for any `x > 0` in `exact::num::Q`.
pub fn exact_ln_bounds(x: &Q) -> Result<(Q, Q), DatasetError> {
    let q1 = Q::one();
    if !x.is_positive() {
        return Err(DatasetError::ScoringViolation {
            detail: format!(
                "exact_ln_bounds requires x > 0, got {}",
                q_to_ratio_string(x)
            ),
        });
    }
    if *x == q1 {
        return Ok((Q::zero(), Q::zero()));
    }
    if q_lt(x, &q1) {
        let inv = q_div(&q1, x)?;
        let (lo, hi) = exact_ln_bounds_ge_one(inv)?;
        return Ok((hi.neg(), lo.neg()));
    }
    exact_ln_bounds_ge_one(x.clone())
}

fn exact_ln_bounds_ge_one(mut x: Q) -> Result<(Q, Q), DatasetError> {
    let two = Q::from_u64(2);
    let five_fourths = q_ratio_u64(5, 4)?;
    let mut k2 = 0u64;
    while q_gt(&x, &two) {
        x = q_div(&x, &two)?;
        k2 += 1;
    }
    let mut k54 = 0u64;
    while q_gt(&x, &five_fourths) {
        x = q_div(&x, &five_fourths)?;
        k54 += 1;
    }
    let (mut lo, mut hi) = exact_ln_series_near_one(&x)?;
    if k54 > 0 {
        let (ln54_lo, ln54_hi) = exact_ln_series_near_one(&five_fourths)?;
        let k_q = Q::from_u64(k54);
        lo = lo.add(&k_q.mul(&ln54_lo));
        hi = hi.add(&k_q.mul(&ln54_hi));
    }
    if k2 > 0 {
        let (ln54_lo, ln54_hi) = exact_ln_series_near_one(&five_fourths)?;
        let (ln128_lo, ln128_hi) = exact_ln_series_near_one(&q_ratio_u64(128, 125)?)?;
        let three = Q::from_u64(3);
        let ln2_lo = three.mul(&ln54_lo).add(&ln128_lo);
        let ln2_hi = three.mul(&ln54_hi).add(&ln128_hi);
        let k_q = Q::from_u64(k2);
        lo = lo.add(&k_q.mul(&ln2_lo));
        hi = hi.add(&k_q.mul(&ln2_hi));
    }
    const OUT_GRID: u64 = 1_000_000_000;
    Ok((
        q_floor_on_grid(&lo, OUT_GRID)?,
        q_ceil_on_grid(&hi, OUT_GRID)?,
    ))
}

fn exact_ln_series_near_one(x: &Q) -> Result<(Q, Q), DatasetError> {
    let q1 = Q::one();
    if *x == q1 {
        return Ok((Q::zero(), Q::zero()));
    }
    const IN_GRID: u64 = 1_000_000;
    const OUT_GRID: u64 = 1_000_000_000;
    let two = Q::from_u64(2);
    let three = Q::from_u64(3);
    let five = Q::from_u64(5);

    let x_lo = q_floor_on_grid(x, IN_GRID)?;
    let x_hi = q_ceil_on_grid(x, IN_GRID)?;

    let lo = if q_le(&x_lo, &q1) {
        Q::zero()
    } else {
        let t_lo = q_floor_on_grid(&q_div(&x_lo.sub(&q1), &x_lo.add(&q1))?, OUT_GRID)?;
        let t2_lo = q_floor_on_grid(&t_lo.mul(&t_lo), OUT_GRID)?;
        let t3_lo = q_floor_on_grid(&t2_lo.mul(&t_lo), OUT_GRID)?;
        let s_lo = t_lo.add(&q_floor_on_grid(&q_div(&t3_lo, &three)?, OUT_GRID)?);
        q_floor_on_grid(&two.mul(&s_lo), OUT_GRID)?
    };

    let t_hi = q_ceil_on_grid(&q_div(&x_hi.sub(&q1), &x_hi.add(&q1))?, OUT_GRID)?;
    let t2_hi = q_ceil_on_grid(&t_hi.mul(&t_hi), OUT_GRID)?;
    let t3_hi = q_ceil_on_grid(&t2_hi.mul(&t_hi), OUT_GRID)?;
    let t5_hi = q_ceil_on_grid(&t3_hi.mul(&t2_hi), OUT_GRID)?;
    let s_hi = t_hi.add(&q_ceil_on_grid(&q_div(&t3_hi, &three)?, OUT_GRID)?);
    let rem_denom = five.mul(&q1.sub(&t2_hi));
    let rem = q_ceil_on_grid(&q_div(&two.mul(&t5_hi), &rem_denom)?, OUT_GRID)?;
    let hi = q_ceil_on_grid(&two.mul(&s_hi).add(&rem), OUT_GRID)?;
    Ok((lo, hi))
}

pub fn exact_binary_kl_bounds(p: &Q, q: &Q) -> Result<(Q, Q), DatasetError> {
    let q0 = Q::zero();
    let q1 = Q::one();
    if q_lt(p, &q0) || q_gt(p, &q1) || q_le(q, &q0) || q_ge(q, &q1) {
        return Err(DatasetError::ScoringViolation {
            detail: format!(
                "exact_binary_kl_bounds requires p in [0,1] and q in (0,1), got p={}, q={}",
                q_to_ratio_string(p),
                q_to_ratio_string(q)
            ),
        });
    }
    let one_minus_p = q1.sub(p);
    let one_minus_q = q1.sub(q);
    let mut lo = Q::zero();
    let mut hi = Q::zero();

    if p.is_positive() {
        let ratio = q_div(p, q)?;
        let (r_lo, r_hi) = exact_ln_bounds(&ratio)?;
        lo = lo.add(&p.mul(&r_lo));
        hi = hi.add(&p.mul(&r_hi));
    }
    if one_minus_p.is_positive() {
        let ratio = q_div(&one_minus_p, &one_minus_q)?;
        let (r_lo, r_hi) = exact_ln_bounds(&ratio)?;
        lo = lo.add(&one_minus_p.mul(&r_lo));
        hi = hi.add(&one_minus_p.mul(&r_hi));
    }
    Ok((lo.max(&q0), hi))
}

#[derive(Clone, PartialEq, Eq)]
pub struct CertifiedBinaryKlEnclosure {
    pub empirical_p: Q,
    pub kl_upper_rho: Q,
    pub lo_outer: Q,
    pub hi_outer: Q,
    pub lo_kl_lower_cert: Option<Q>,
    pub hi_kl_lower_cert: Option<Q>,
}

impl fmt::Debug for CertifiedBinaryKlEnclosure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CertifiedBinaryKlEnclosure")
            .field("empirical_p", &q_to_ratio_string(&self.empirical_p))
            .field("kl_upper_rho", &q_to_ratio_string(&self.kl_upper_rho))
            .field("lo_outer", &q_to_ratio_string(&self.lo_outer))
            .field("hi_outer", &q_to_ratio_string(&self.hi_outer))
            .finish()
    }
}

pub fn certify_binary_kl_enclosure(
    empirical_p: Q,
    kl_upper_rho: Q,
    bisection_steps: u32,
) -> Result<CertifiedBinaryKlEnclosure, DatasetError> {
    let q0 = Q::zero();
    let q1 = Q::one();
    if q_lt(&empirical_p, &q0) || q_gt(&empirical_p, &q1) || kl_upper_rho.is_negative() {
        return Err(DatasetError::ScoringViolation {
            detail: format!(
                "invalid KL enclosure inputs p={}, rho={}",
                q_to_ratio_string(&empirical_p),
                q_to_ratio_string(&kl_upper_rho)
            ),
        });
    }
    let two = Q::from_u64(2);
    let (lo_outer, lo_kl_lower_cert) = if empirical_p.is_zero() || kl_upper_rho.is_zero() {
        (empirical_p.clone(), None)
    } else {
        let mut out_q = Q::zero();
        let mut out_cert: Option<Q> = None;
        let mut in_q = empirical_p.clone();
        for _ in 0..bisection_steps {
            let mid = q_div(&out_q.add(&in_q), &two)?;
            if q_le(&mid, &q0) || q_ge(&mid, &q1) {
                break;
            }
            let (kl_lo, _) = exact_binary_kl_bounds(&empirical_p, &mid)?;
            if q_ge(&kl_lo, &kl_upper_rho) {
                out_q = mid;
                out_cert = Some(kl_lo);
            } else {
                in_q = mid;
            }
        }
        (out_q, out_cert)
    };

    let (hi_outer, hi_kl_lower_cert) = if empirical_p == q1 || kl_upper_rho.is_zero() {
        (empirical_p.clone(), None)
    } else {
        let mut in_q = empirical_p.clone();
        let mut out_q = Q::one();
        let mut out_cert: Option<Q> = None;
        for _ in 0..bisection_steps {
            let mid = q_div(&in_q.add(&out_q), &two)?;
            if q_le(&mid, &q0) || q_ge(&mid, &q1) {
                break;
            }
            let (kl_lo, _) = exact_binary_kl_bounds(&empirical_p, &mid)?;
            if q_ge(&kl_lo, &kl_upper_rho) {
                out_q = mid;
                out_cert = Some(kl_lo);
            } else {
                in_q = mid;
            }
        }
        (out_q, out_cert)
    };

    Ok(CertifiedBinaryKlEnclosure {
        empirical_p,
        kl_upper_rho,
        lo_outer,
        hi_outer,
        lo_kl_lower_cert,
        hi_kl_lower_cert,
    })
}
