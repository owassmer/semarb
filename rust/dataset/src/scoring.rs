//! Three separated scoring claims (`2026-12-07-dataset-fold.md` §5):
//!
//! 1. **Claim A ([`ProperScoreReport`]):** Proper scoring (exact rational Brier score) over the
//!    revealed cohort AND exact population censoring brackets `[s / n, (s + m) / n]` over the full
//!    eligible denominator `n = revealed + missing`, preserving shared-outcome cluster counts.
//! 2. **Claim B ([`EscrowEProcess`]):** Escrow-grounded anytime e-process wealth (`ESREscrowState`
//!    / `FundedTicketLedger` semantics) in exact rationals. Every opened ticket commits to one
//!    predictable [`PayoffSchedule`] (outcome → exact settled factor + disclosure/refund rule),
//!    verified at opening against every null law in the joint filtration. Settlement takes ONLY
//!    the observed outcome key and applies the ticket's committed factor — making arbitrary
//!    caller-substituted multipliers impossible by construction!
//! 3. **Claim C ([`EconomicAssessment`]):** Keeper-tied economic assessment carrying explicit
//!    [`EvidenceGrade`] (realized keeper cash vs. causal replay vs. modeled), deduplicated
//!    executable depth, fees, incomplete-trade losses, funding obligations, capital recovery, and
//!    named published-price baselines.

use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest};

use crate::objects::{Dataset, ForecastId, PosingId, RecordedForecastIssuance};
use crate::rat::ExactRat;
use crate::DatasetError;

// =================================================================================================
// Claim A: Proper scores + exact population censoring brackets [s/n, (s+m)/n]
// =================================================================================================

/// One eligible scored unit in a declared population.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScoredUnit {
    pub posing_id: PosingId,
    pub forecast_id: ForecastId,
    /// Shared-outcome dependence cluster (e.g. event ticker / underlying settlement window).
    pub dependence_cluster: String,
    /// Issued probability / expected unit payoff in `[0, 1]`.
    pub issued_prob: ExactRat,
    /// Revealed outcome in `[0, 1]` (`None` when censored / unrevealed at `scoring_cut`).
    pub revealed_outcome: Option<ExactRat>,
}

/// Exact Claim-A proper-scoring and population-censoring report at `scoring_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProperScoreReport {
    pub scoring_cut: Cut,
    pub eligible_n: u64,
    pub revealed_n: u64,
    pub missing_n: u64,
    /// Exact sum of revealed outcomes `s`.
    pub revealed_outcome_sum: ExactRat,
    /// Exact realized frequency bounds `[s / n, (s + m) / n]` valid with ZERO observation-law
    /// assumptions (`2026-12-07-dataset-fold.md` §5).
    pub population_frequency_bracket: (ExactRat, ExactRat),
    /// Exact mean Brier score on the revealed cohort (`None` when `revealed_n == 0`).
    pub revealed_brier: Option<ExactRat>,
    /// Exact worst/best population mean Brier bracket across ALL possible completions of the `m`
    /// missing labels in `[0, 1]`.
    pub population_brier_bracket: (ExactRat, ExactRat),
    /// Unit counts per shared-outcome dependence cluster (`eligible`, `revealed`).
    pub cluster_counts: BTreeMap<String, (u64, u64)>,
}

/// Compute exact Claim-A proper score and population censoring brackets over `units`.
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
    let n_rat = ExactRat::from_u64(eligible_n);
    let mut revealed_n = 0u64;
    let mut missing_n = 0u64;
    let mut outcome_sum = ExactRat::ZERO;
    let mut brier_sum = ExactRat::ZERO;
    let mut missing_min_brier_sum = ExactRat::ZERO;
    let mut missing_max_brier_sum = ExactRat::ZERO;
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
        if u.issued_prob < ExactRat::ZERO || u.issued_prob > ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "forecast {} issued_prob {} outside [0, 1]",
                    u.forecast_id.0, u.issued_prob
                ),
            });
        }
        let cluster = cluster_counts
            .entry(u.dependence_cluster.clone())
            .or_insert((0, 0));
        cluster.0 += 1;

        match u.revealed_outcome {
            Some(y) => {
                if y < ExactRat::ZERO || y > ExactRat::ONE {
                    return Err(DatasetError::ScoringViolation {
                        detail: format!(
                            "posing {} revealed outcome {} outside [0, 1]",
                            u.posing_id.0, y
                        ),
                    });
                }
                revealed_n += 1;
                cluster.1 += 1;
                outcome_sum = outcome_sum.checked_add(y)?;
                let diff = u.issued_prob.checked_sub(y)?;
                let sq = diff.checked_mul(diff)?;
                brier_sum = brier_sum.checked_add(sq)?;
            }
            None => {
                missing_n += 1;
                let b0 = u.issued_prob.checked_mul(u.issued_prob)?;
                let one_minus_p = ExactRat::ONE.checked_sub(u.issued_prob)?;
                let b1 = one_minus_p.checked_mul(one_minus_p)?;
                let worst = if b0 >= b1 { b0 } else { b1 };
                missing_min_brier_sum = missing_min_brier_sum.checked_add(ExactRat::ZERO)?;
                missing_max_brier_sum = missing_max_brier_sum.checked_add(worst)?;
            }
        }
    }

    let freq_lo = outcome_sum.checked_div(n_rat)?;
    let freq_hi = outcome_sum
        .checked_add(ExactRat::from_u64(missing_n))?
        .checked_div(n_rat)?;
    let revealed_brier = if revealed_n > 0 {
        Some(brier_sum.checked_div(ExactRat::from_u64(revealed_n))?)
    } else {
        None
    };
    let pop_brier_lo = brier_sum
        .checked_add(missing_min_brier_sum)?
        .checked_div(n_rat)?;
    let pop_brier_hi = brier_sum
        .checked_add(missing_max_brier_sum)?
        .checked_div(n_rat)?;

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
// Claim B: Schedule-bound Escrow-grounded Anytime E-Process (ESREscrowState / FundedTicketLedger)
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TicketId(pub u64);

/// Predictable payoff and unrevealed-disclosure rule committed at ticket opening for one outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutcomePayoffRule {
    /// Nonnegative multiplicative payout factor applied when this outcome is revealed.
    pub settled_factor: ExactRat,
    /// Multiplicative factor applied if this outcome is NOT revealed (typically `0` = forfeited, or
    /// `1` = refunded ONLY when proved valid under every joint null law at opening!).
    pub unrevealed_factor: ExactRat,
}

/// Complete predictable payoff & disclosure map bound immutably to an open escrow ticket.
///
/// Settlement looks up the observed outcome strictly in this schedule — the settlement caller
/// CANNOT supply an arbitrary multiplier.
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
                        rule.settled_factor, rule.unrevealed_factor
                    ),
                });
            }
        }
        Ok(PayoffSchedule { outcomes })
    }

    /// True iff EVERY outcome in the schedule was verified with `unrevealed_factor == 1` (refund).
    pub fn permits_unconditional_refund(&self) -> bool {
        self.outcomes
            .values()
            .all(|r| r.unrevealed_factor == ExactRat::ONE)
    }

    /// Look up the committed settled factor for `observed_outcome`.
    pub fn settled_factor_for(&self, observed_outcome: &str) -> Result<ExactRat, DatasetError> {
        self.outcomes
            .get(observed_outcome)
            .map(|r| r.settled_factor)
            .ok_or_else(|| DatasetError::ScoringViolation {
                detail: format!(
                    "observed outcome `{observed_outcome}` is not committed in ticket's opening PayoffSchedule"
                ),
            })
    }

    /// Effective factor realized in joint state `(outcome_key, revealed)`.
    pub fn effective_factor(
        &self,
        outcome_key: &str,
        revealed: bool,
    ) -> Result<ExactRat, DatasetError> {
        let Some(rule) = self.outcomes.get(outcome_key) else {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "null-law atom references outcome `{outcome_key}` absent from PayoffSchedule"
                ),
            });
        };
        Ok(if revealed {
            rule.settled_factor
        } else {
            rule.unrevealed_factor
        })
    }
}

/// One atom `(outcome_key, revealed, probability)` of a null law in the filtration, whose
/// effective factor is derived directly from the committed [`PayoffSchedule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduleNullAtom {
    pub outcome_key: String,
    pub revealed: bool,
    pub probability: ExactRat,
}

/// One null law over `(outcome, revelation)` verified directly against a ticket's [`PayoffSchedule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduleNullLaw {
    pub null_law_name: String,
    pub atoms: Vec<ScheduleNullAtom>,
}

/// One joint state of a discrete multi-ticket null law `(prob, effective_factor)` in the common
/// filtration (used to check concurrent coupled tickets such as correlated-product witnesses).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JointNullAtom {
    pub state_label: String,
    pub probability: ExactRat,
    /// Nonnegative multiplicative factor on staked/total capital in this joint state.
    pub effective_factor: ExactRat,
}

/// One joint null law in the filtration against which Ville's inequality must hold (`E_P[factor] <= 1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NullLawCheck {
    pub null_law_name: String,
    pub atoms: Vec<JointNullAtom>,
}

/// Verify exact nonnegative supermartingale premise (`sum(p) == 1`, every `factor >= 0`, and
/// `E_P[factor] <= 1`) across every null law in `null_laws`.
pub fn verify_supermartingale_null_laws(null_laws: &[NullLawCheck]) -> Result<(), DatasetError> {
    if null_laws.is_empty() {
        return Err(DatasetError::ScoringViolation {
            detail: "anytime e-process update requires at least one declared null law".to_owned(),
        });
    }
    for law in null_laws {
        if law.atoms.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: format!("null law `{}` has zero atoms", law.null_law_name),
            });
        }
        let mut prob_sum = ExactRat::ZERO;
        let mut mean_factor = ExactRat::ZERO;
        for atom in &law.atoms {
            if atom.probability.is_negative() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "null law `{}` atom `{}` has negative probability {}",
                        law.null_law_name, atom.state_label, atom.probability
                    ),
                });
            }
            if atom.effective_factor.is_negative() {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "null law `{}` atom `{}` violates nonnegative capital with factor {}",
                        law.null_law_name, atom.state_label, atom.effective_factor
                    ),
                });
            }
            prob_sum = prob_sum.checked_add(atom.probability)?;
            let contrib = atom.probability.checked_mul(atom.effective_factor)?;
            mean_factor = mean_factor.checked_add(contrib)?;
        }
        if prob_sum != ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "null law `{}` probabilities sum to {}, expected 1",
                    law.null_law_name, prob_sum
                ),
            });
        }
        if mean_factor > ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "null law `{}` fails Ville supermartingale bound: E[factor] = {} > 1",
                    law.null_law_name, mean_factor
                ),
            });
        }
    }
    Ok(())
}

/// Derive exact [`NullLawCheck`]s directly from a committed [`PayoffSchedule`] and verify
/// `E_P[effective_factor(schedule)] <= 1` across every null law in `null_laws`.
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
                probability: a.probability,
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

/// An open escrowed ticket immutably bound to the [`PayoffSchedule`] verified at opening.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenEscrowTicket {
    pub id: TicketId,
    pub posing_id: PosingId,
    pub opened_cut: Cut,
    pub escrowed_stake: ExactRat,
    /// Committed predictable payoff & disclosure map checked at opening.
    pub schedule: PayoffSchedule,
    /// Names of the null laws verified at opening.
    pub verified_null_laws: Vec<String>,
}

/// Settled or refunded ticket record retained in the escrow ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TicketResolution {
    Settled {
        ticket_id: TicketId,
        settled_cut: Cut,
        observed_outcome: String,
        applied_factor: ExactRat,
        stake: ExactRat,
        payout: ExactRat,
    },
    Refunded {
        ticket_id: TicketId,
        refunded_cut: Cut,
        stake_returned: ExactRat,
        justification: String,
    },
}

/// Escrow-grounded anytime e-process wealth ledger (`ESREscrowState` / `FundedTicketLedger`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EscrowEProcess {
    pub initial_wealth: ExactRat,
    pub free_wealth: ExactRat,
    pub open_tickets: BTreeMap<TicketId, OpenEscrowTicket>,
    pub resolutions: Vec<TicketResolution>,
}

/// Parameters for opening a schedule-bound escrowed ticket.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TicketOpening {
    pub id: TicketId,
    pub posing_id: PosingId,
    pub opened_cut: Cut,
    pub stake: ExactRat,
    pub schedule: PayoffSchedule,
}

impl EscrowEProcess {
    pub fn new(initial_wealth: ExactRat) -> Result<Self, DatasetError> {
        if initial_wealth <= ExactRat::ZERO {
            return Err(DatasetError::ScoringViolation {
                detail: format!("initial wealth must be positive, got {initial_wealth}"),
            });
        }
        Ok(EscrowEProcess {
            initial_wealth,
            free_wealth: initial_wealth,
            open_tickets: BTreeMap::new(),
            resolutions: Vec::new(),
        })
    }

    /// Total current wealth = `free_wealth + sum(open escrowed stakes)`.
    pub fn total_wealth(&self) -> Result<ExactRat, DatasetError> {
        let mut total = self.free_wealth;
        for t in self.open_tickets.values() {
            total = total.checked_add(t.escrowed_stake)?;
        }
        Ok(total)
    }

    /// Open a predictable ticket by reserving `opening.stake <= free_wealth` into escrow and
    /// binding it immutably to `opening.schedule`, verified directly against `schedule_null_laws`
    /// (and any joint concurrent-ticket checks in `joint_portfolio_null_laws`).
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
        if opening.stake.is_negative() || opening.stake.is_zero() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} stake must be positive, got {}",
                    opening.id.0, opening.stake
                ),
            });
        }
        if opening.stake > self.free_wealth {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} stake {} exceeds free wealth {} (nonnegative capital violated)",
                    opening.id.0, opening.stake, self.free_wealth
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
        self.free_wealth = self.free_wealth.checked_sub(opening.stake)?;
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

    /// Settle an open ticket strictly by looking up `observed_outcome` in the ticket's committed
    /// opening [`PayoffSchedule`]. The settlement caller CANNOT supply an arbitrary multiplier.
    pub fn settle_ticket(
        &mut self,
        id: TicketId,
        settled_cut: Cut,
        observed_outcome: &str,
    ) -> Result<ExactRat, DatasetError> {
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
        let payout = ticket.escrowed_stake.checked_mul(factor)?;
        self.free_wealth = self.free_wealth.checked_add(payout)?;
        self.resolutions.push(TicketResolution::Settled {
            ticket_id: id,
            settled_cut,
            observed_outcome: observed_outcome.to_owned(),
            applied_factor: factor,
            stake: ticket.escrowed_stake,
            payout,
        });
        Ok(payout)
    }

    /// Refund an open ticket ONLY if its committed opening [`PayoffSchedule`] already proved
    /// unconditional refund (`unrevealed_factor == 1` across every outcome under every null law!).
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
        self.free_wealth = self.free_wealth.checked_add(ticket.escrowed_stake)?;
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

/// Explicit evidence grade separating realized cash, causal replay, and modeled estimates (§5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceGrade {
    /// Tied directly to reconciled exchange/keeper cash with measured residual.
    RealizedKeeperCash {
        keeper_reconciliation_cut: Cut,
        reconciliation_residual: ExactRat,
    },
    /// Causal replay bound to explicit historical `input_cut` and `fit_cutoff_cut`.
    CausalReplay {
        input_cut: Cut,
        fit_cutoff_cut: Cut,
        fill_basis: String,
        price_basis: String,
    },
    /// Modeled estimate carrying its model reference and assumptions.
    Modeled {
        model_ref: String,
        assumptions: String,
    },
}

/// Named published-price baseline with explicit payoff, price basis, and probability reading (§5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedPriceBaseline {
    pub baseline_name: String,
    pub payoff_spec: String,
    pub price_basis: String,
    pub probability_interpretation: String,
    pub baseline_brier: Option<ExactRat>,
}

/// Capital recovery time status: never fabricated before an actual round-trip observation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapitalRecovery {
    AwaitingFirstObservation,
    Observed {
        completed_round_trips: u64,
        median_recovery_ns: u64,
        max_recovery_ns: u64,
    },
}

/// Claim-C keeper-tied economic assessment container (`2026-12-07-dataset-fold.md` §5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EconomicAssessment {
    pub policy_id: String,
    pub grade: EvidenceGrade,
    pub deduplicated_executable_depth_usd: ExactRat,
    pub gross_trading_pnl_usd: ExactRat,
    pub venue_fees_usd: ExactRat,
    pub incomplete_trade_losses_usd: ExactRat,
    pub peak_funding_and_maintenance_usd: ExactRat,
    pub capital_recovery: CapitalRecovery,
    pub baseline: Option<PublishedPriceBaseline>,
}

impl EconomicAssessment {
    /// Net after-fee realized/evaluated cash = `gross - fees - incomplete_trade_losses`.
    pub fn net_cash_usd(&self) -> Result<ExactRat, DatasetError> {
        self.gross_trading_pnl_usd
            .checked_sub(self.venue_fees_usd)?
            .checked_sub(self.incomplete_trade_losses_usd)
    }
}

// =================================================================================================
// Likelihood-Regret KL-Ball Certificate & Certified Rational Outer Enclosures
// (`EndogenousGrowth.lean:944`, `reviews/sierra-centre-08cdd4e.md` §3)
// =================================================================================================

/// Verified likelihood-regret KL-ball certificate carrying ALL FOUR premises required by
/// `EndogenousGrowth.eprocess_implies_empirical_kl_ball` (distinct from a payoff escrow e-value!).
///
/// Sealed so external callers CANNOT forge a certificate via struct literal or bare scalar
/// arithmetic (`sierra-centre-a399a10.md` §3): every public certificate MUST be minted through
/// [`Self::verified_from_observations`], committing to actual observed outcomes, sequential
/// predictor probabilities, empirical rate, and candidate Bernoulli law!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LikelihoodKlBallCertificate {
    sample_count_t: u64,
    min_observed_likelihood: ExactRat,
    log_regret_bound_r: ExactRat,
    survival_alpha: ExactRat,
    /// Certified rational upper bound `rho >= (ln(1/alpha) + R_T) / T`.
    kl_radius_upper_rho: ExactRat,
    scope_id: String,
    population_id: String,
    /// Sealed observation-level proof fields (private so external crates cannot forge!).
    observations_verified: bool,
    empirical_yes_rate: ExactRat,
    cand_yes_prob: ExactRat,
    observations_digest: Digest,
}

impl LikelihoodKlBallCertificate {
    /// Internal algebraic premise check used strictly inside [`Self::verified_from_observations`]
    /// (NEVER exposed publicly so manifests/runtime cannot bypass observation verification!).
    fn verify_algebraic_premises(
        sample_count_t: u64,
        min_observed_likelihood: ExactRat,
        log_regret_bound_r: ExactRat,
        survival_alpha: ExactRat,
        kl_radius_upper_rho: ExactRat,
        scope_id: &str,
        population_id: &str,
    ) -> Result<(), DatasetError> {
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
        if min_observed_likelihood <= ExactRat::ZERO {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "KL-ball certificate requires strictly positive observed likelihoods, got {min_observed_likelihood}"
                ),
            });
        }
        if log_regret_bound_r < ExactRat::ZERO {
            return Err(DatasetError::ScoringViolation {
                detail: format!("log regret bound {log_regret_bound_r} cannot be negative"),
            });
        }
        if survival_alpha <= ExactRat::ZERO || survival_alpha >= ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!("survival alpha {survival_alpha} must lie in (0, 1)"),
            });
        }
        let inv_alpha = ExactRat::ONE.checked_div(survival_alpha)?;
        let (_, ln_inv_alpha_hi) = exact_ln_bounds(inv_alpha)?;
        let required_rho = ln_inv_alpha_hi
            .checked_add(log_regret_bound_r)?
            .checked_div(ExactRat::from_u64(sample_count_t))?;
        if kl_radius_upper_rho < required_rho {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "claimed KL radius upper bound {kl_radius_upper_rho} < certified (ln(1/alpha)+R)/T bound {required_rho}"
                ),
            });
        }
        Ok(())
    }

    /// Construct an **observation-verified** KL-ball certificate tied directly to the actual
    /// observed binary outcomes `outcomes`, sequential predictor YES probabilities
    /// `pred_yes_probs` (`q_t`), and fixed Bernoulli candidate law `cand_yes_prob` (`P`), verifying
    /// BOTH premises of `EndogenousGrowth.eprocess_implies_empirical_kl_ball` (`EndogenousGrowth.lean:944`)
    /// in their **sufficient** outward-rounded directions (`sierra-centre-4170bd1.md` §3,
    /// `sierra-centre-a399a10.md` §3):
    /// 1. Every observed predictor likelihood `q_t(y_t)` and candidate likelihood `P(y_t)` lies in `(0, 1]`;
    /// 2. **Empirical MLE Regret (`hregret`):** `L_emp_hi - logQ_lo <= log_regret_bound_r`, where
    ///    `L_emp = k * ln(k/T) + (T-k) * ln((T-k)/T)` is the exact empirical maximum-likelihood
    ///    log-likelihood and `logQ = sum ln(q_t(y_t))`;
    /// 3. **Candidate Survival (`hsurvive`):** `logQ_hi - L_P_lo <= ln_lo(1/alpha)`, proving
    ///    `logQ - L_P <= ln(1/alpha)`;
    /// 4. **Radius Upper Bound:** `kl_radius_upper_rho >= (ln_hi(1/alpha) + R_T) / T`.
    ///
    /// Note: this certificate applies strictly to an **i.i.d. fixed-Bernoulli candidate law** over
    /// a homogeneous binary cohort; heterogeneous multi-market cohorts MUST NOT claim a single
    /// fixed-Bernoulli KL-ball certificate!
    #[allow(clippy::too_many_arguments)]
    pub fn verified_from_observations(
        outcomes: &[bool],
        pred_yes_probs: &[ExactRat],
        cand_yes_prob: ExactRat,
        log_regret_bound_r: ExactRat,
        survival_alpha: ExactRat,
        kl_radius_upper_rho: ExactRat,
        scope_id: impl Into<String>,
        population_id: impl Into<String>,
    ) -> Result<Self, DatasetError> {
        let scope_id = scope_id.into();
        let population_id = population_id.into();
        if outcomes.is_empty() || outcomes.len() != pred_yes_probs.len() {
            return Err(DatasetError::ScoringViolation {
                detail: "outcomes and pred_yes_probs must be non-empty and equal length".to_owned(),
            });
        }
        if cand_yes_prob < ExactRat::ZERO || cand_yes_prob > ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!("candidate probability {cand_yes_prob} must lie in [0, 1]"),
            });
        }
        if survival_alpha <= ExactRat::ZERO || survival_alpha >= ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!("survival alpha {survival_alpha} must lie in (0, 1)"),
            });
        }

        const GRID: u64 = 1_000_000;
        let t_count = u64::try_from(outcomes.len()).expect("len fits u64");
        let mut yes_count: u64 = 0;
        let mut min_lik = ExactRat::ONE;
        let mut log_q_lo = ExactRat::ZERO;
        let mut log_q_hi = ExactRat::ZERO;
        let mut log_p_lo = ExactRat::ZERO;

        let mut obs_hasher = Sha256::new();
        obs_hasher.update(b"semarb/kl_observations/v1\0");
        obs_hasher.update(t_count.to_le_bytes());
        obs_hasher.update(cand_yes_prob.num().to_le_bytes());
        obs_hasher.update(cand_yes_prob.den().to_le_bytes());

        for (&y, &p_yes) in outcomes.iter().zip(pred_yes_probs.iter()) {
            if p_yes < ExactRat::ZERO || p_yes > ExactRat::ONE {
                return Err(DatasetError::ScoringViolation {
                    detail: format!("predictor YES probability {p_yes} outside [0, 1]"),
                });
            }
            obs_hasher.update([u8::from(y)]);
            obs_hasher.update(p_yes.num().to_le_bytes());
            obs_hasher.update(p_yes.den().to_le_bytes());

            let q_t = if y {
                yes_count += 1;
                p_yes
            } else {
                ExactRat::ONE.checked_sub(p_yes)?
            };
            let p_t = if y {
                cand_yes_prob
            } else {
                ExactRat::ONE.checked_sub(cand_yes_prob)?
            };
            if q_t <= ExactRat::ZERO || p_t <= ExactRat::ZERO {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "observed likelihoods must be strictly positive, got q={q_t}, p_cand={p_t}"
                    ),
                });
            }
            if q_t < min_lik {
                min_lik = q_t;
            }
            let (lq_lo, lq_hi) = exact_ln_bounds(q_t)?;
            log_q_lo = log_q_lo.checked_add(lq_lo)?.floor_on_grid(GRID)?;
            log_q_hi = log_q_hi.checked_add(lq_hi)?.ceil_on_grid(GRID)?;

            let (lp_lo, _) = exact_ln_bounds(p_t)?;
            log_p_lo = log_p_lo.checked_add(lp_lo)?.floor_on_grid(GRID)?;
        }

        // Exact empirical maximum-likelihood log-likelihood UPPER bound `L_emp_hi >= L_emp`:
        // `L_emp = k * ln(k/T) + (T - k) * ln((T - k)/T)`, with `0 * ln(0) = 0`.
        let no_count = t_count - yes_count;
        let empirical_yes_rate =
            ExactRat::from_u64(yes_count).checked_div(ExactRat::from_u64(t_count))?;
        let mut l_emp_hi = ExactRat::ZERO;
        if yes_count > 0 && yes_count < t_count {
            let p_hat_no = ExactRat::from_u64(no_count).checked_div(ExactRat::from_u64(t_count))?;
            let (_, ln_yes_hi) = exact_ln_bounds(empirical_yes_rate)?;
            let (_, ln_no_hi) = exact_ln_bounds(p_hat_no)?;
            let term_yes = ExactRat::from_u64(yes_count).checked_mul(ln_yes_hi)?;
            let term_no = ExactRat::from_u64(no_count).checked_mul(ln_no_hi)?;
            l_emp_hi = term_yes.checked_add(term_no)?.ceil_on_grid(GRID)?;
        }

        // 1. Sufficient empirical-MLE regret premise (`hregret`):
        //    `L_emp - logQ <= L_emp_hi - logQ_lo <= log_regret_bound_r`.
        let regret_upper = l_emp_hi.checked_sub(log_q_lo)?;
        if regret_upper > log_regret_bound_r {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "empirical MLE regret upper bound {regret_upper} exceeds claimed log_regret_bound_r {log_regret_bound_r}"
                ),
            });
        }

        // 2. Sufficient candidate survival premise (`hsurvive`):
        //    `logQ - L_P <= logQ_hi - L_P_lo <= ln_lo(1/alpha) <= ln(1/alpha)`.
        let inv_alpha = ExactRat::ONE.checked_div(survival_alpha)?;
        let (ln_inv_alpha_lo, _) = exact_ln_bounds(inv_alpha)?;
        let log_e_upper = log_q_hi.checked_sub(log_p_lo)?;
        if log_e_upper > ln_inv_alpha_lo {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "candidate law fails sufficient survival check: log-e-value upper bound {log_e_upper} > ln_lo(1/alpha) {ln_inv_alpha_lo}"
                ),
            });
        }

        Self::verify_algebraic_premises(
            t_count,
            min_lik,
            log_regret_bound_r,
            survival_alpha,
            kl_radius_upper_rho,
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

    pub fn min_observed_likelihood(&self) -> ExactRat {
        self.min_observed_likelihood
    }

    pub fn log_regret_bound_r(&self) -> ExactRat {
        self.log_regret_bound_r
    }

    pub fn survival_alpha(&self) -> ExactRat {
        self.survival_alpha
    }

    pub fn kl_radius_upper_rho(&self) -> ExactRat {
        self.kl_radius_upper_rho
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

    pub fn empirical_yes_rate(&self) -> ExactRat {
        self.empirical_yes_rate
    }

    pub fn cand_yes_prob(&self) -> ExactRat {
        self.cand_yes_prob
    }

    pub fn observations_digest(&self) -> Digest {
        self.observations_digest
    }
}

/// **Sealed** open trajectory-conditioning predicate describing which execution/continuation
/// trajectory class a calibrated credal law applies to (NOT a closed 4-label enum! Covers
/// arbitrary multi-leg, partial-fill, hedge-miss, recovery, resting-maker, crossing-taker,
/// options/futures, and settlement continuations across all venues and asset classes!).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TrajectoryConditioningPredicate {
    predicate_id: String,
    scope_description: String,
    /// Non-zero SHA-256 digest committing to the canonical specification of the conditioning predicate.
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

/// **Sealed** discrete trajectory outcome in a general multi-leg, partial-fill, hedge-miss,
/// recovery, or settlement outcome space (`sierra` master-plan review: carries BOTH after-fee
/// cash payoff AND worst-prefix downside + capital occupancy, with binary `$1/$0` as a 2-outcome
/// special case!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrajectoryOutcome {
    outcome_id: String,
    /// After-fee realized net cash payoff along this trajectory (exact rational USD/currency).
    net_cash_payoff: ExactRat,
    /// Peak worst-prefix downside / drawdown (`>= 0`) encountered along any execution prefix.
    worst_prefix_downside: ExactRat,
    /// Capital occupancy duration in nanoseconds until cash/collateral release.
    capital_occupancy_ns: u64,
}

impl TrajectoryOutcome {
    pub fn new(
        outcome_id: impl Into<String>,
        net_cash_payoff: ExactRat,
        worst_prefix_downside: ExactRat,
        capital_occupancy_ns: u64,
    ) -> Result<Self, DatasetError> {
        let outcome_id = outcome_id.into();
        if outcome_id.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryOutcome requires non-empty outcome_id".to_owned(),
            });
        }
        if worst_prefix_downside < ExactRat::ZERO {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "TrajectoryOutcome `{outcome_id}` worst_prefix_downside ({worst_prefix_downside}) must be >= 0"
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

    pub fn net_cash_payoff(&self) -> ExactRat {
        self.net_cash_payoff
    }

    pub fn worst_prefix_downside(&self) -> ExactRat {
        self.worst_prefix_downside
    }

    pub fn capital_occupancy_ns(&self) -> u64 {
        self.capital_occupancy_ns
    }
}

/// One normalized probability distribution `mu` over the trajectory outcomes in a non-convex credal
/// family `K = {mu_1, ..., mu_m}` (all weights `>= 0`, summing exactly to `1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrajectoryCredalLaw {
    law_id: String,
    probabilities: Vec<ExactRat>,
}

impl TrajectoryCredalLaw {
    pub fn new(
        law_id: impl Into<String>,
        probabilities: Vec<ExactRat>,
    ) -> Result<Self, DatasetError> {
        let law_id = law_id.into();
        if law_id.is_empty() || probabilities.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryCredalLaw requires non-empty law_id and probabilities"
                    .to_owned(),
            });
        }
        let mut sum = ExactRat::ZERO;
        for &p in &probabilities {
            if p < ExactRat::ZERO || p > ExactRat::ONE {
                return Err(DatasetError::ScoringViolation {
                    detail: format!("TrajectoryCredalLaw `{law_id}` entry {p} outside [0, 1]"),
                });
            }
            sum = sum.checked_add(p)?;
        }
        if sum != ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!("TrajectoryCredalLaw `{law_id}` sums to {sum}, expected 1"),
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

    pub fn probabilities(&self) -> &[ExactRat] {
        &self.probabilities
    }
}

/// **Sealed** calibrated trajectory-law transport certificate carrying an inhabited non-convex
/// credal family `K` over arbitrary multi-leg, partial-fill, hedge-miss, recovery, and settlement
/// [`TrajectoryOutcome`]s under an open [`TrajectoryConditioningPredicate`], authenticated against
/// non-empty tape-recorded pre-determination [`RecordedForecastIssuance`]s (LCF Rules 2-3,
/// `sierra-centre-a399a10.md` §§1, 3, `sierra-prelive-c791237.md` §4).
///
/// All fields are strictly private (read-only getters only), and [`Self::verified_on`] accepts ONLY
/// `&[RecordedForecastIssuance]` — making passing a retrospective `HistoricalReplayForecast` a
/// **compile-time type error**! Zero binary ceiling, zero closed 4-case enum, zero arbitrary thresholds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrajectoryLawTransportCertificate {
    model_bundle_digest: Digest,
    scope_id: String,
    population_id: String,
    selected_cut: Cut,
    issued_cut: Cut,
    conditioning: TrajectoryConditioningPredicate,
    outcomes: Vec<TrajectoryOutcome>,
    calibrated_credal_family: Vec<TrajectoryCredalLaw>,
    /// Certified nonnegative rational outer total-variation bound (`in [0, 1]`) from the
    /// calibration population to the decision's trajectory outcome law.
    tv_transport_bound: ExactRat,
    /// Exact assumption-free censoring bracket `(lo, hi)` on the evaluation population (`0 <= lo <= hi <= 1`).
    censoring_bracket: (ExactRat, ExactRat),
    /// Non-zero SHA-256 digest committing to the transport derivation / assessment population.
    transport_proof_digest: Digest,
    /// Count of verified tape-recorded [`RecordedForecastIssuance`] witnesses supporting this transport.
    recorded_issuance_count: u64,
    /// Count of supporting issuances whose first establishing determination occurred strictly after
    /// `forecast_cut` and at or before `issued_cut` (must be `>= 1`).
    resolved_issuance_count: u64,
    /// Count of supporting issuances still right-censored as of `issued_cut` (kept in population!).
    censored_issuance_count: u64,
    /// Canonical SHA-256 digest over the supporting [`RecordedForecastIssuance`] witness records.
    recorded_issuances_digest: Digest,
}

impl TrajectoryLawTransportCertificate {
    /// Construct and verify a [`TrajectoryLawTransportCertificate`] strictly against `dataset`'s
    /// authenticated cut chain, an inhabited credal family over trajectory outcomes, and a
    /// non-empty slice of tape-recorded pre-determination [`RecordedForecastIssuance`] witnesses
    /// (compile-time refusal of `HistoricalReplayForecast`!).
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
        tv_transport_bound: ExactRat,
        censoring_bracket: (ExactRat, ExactRat),
        transport_proof_digest: Digest,
        recorded_issuances: &[RecordedForecastIssuance],
    ) -> Result<Self, DatasetError> {
        let scope_id = scope_id.into();
        let population_id = population_id.into();
        if scope_id.is_empty() || population_id.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail:
                    "TrajectoryLawTransportCertificate requires non-empty scope_id and population_id"
                        .to_owned(),
            });
        }
        let zero_digest = Digest([0u8; 32]);
        if model_bundle_digest == zero_digest {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate refuses all-zero model_bundle_digest"
                    .to_owned(),
            });
        }
        if transport_proof_digest == zero_digest {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate refuses all-zero transport_proof_digest"
                    .to_owned(),
            });
        }
        if outcomes.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate requires at least one TrajectoryOutcome"
                    .to_owned(),
            });
        }
        if calibrated_credal_family.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate requires inhabited credal family K"
                    .to_owned(),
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
        if recorded_issuances.is_empty() {
            return Err(DatasetError::ScoringViolation {
                detail: "TrajectoryLawTransportCertificate requires at least one tape-recorded pre-determination RecordedForecastIssuance".to_owned(),
            });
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
        if tv_transport_bound < ExactRat::ZERO || tv_transport_bound > ExactRat::ONE {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "tv_transport_bound {} must lie in [0, 1]",
                    tv_transport_bound
                ),
            });
        }
        let (c_lo, c_hi) = censoring_bracket;
        if c_lo < ExactRat::ZERO || c_hi > ExactRat::ONE || c_lo > c_hi {
            return Err(DatasetError::ScoringViolation {
                detail: format!("invalid censoring_bracket [{c_lo}, {c_hi}]"),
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
            // Re-authenticate against `dataset` itself so an issuance minted on a different tape
            // or invalidated by a determination before `forecast_cut` is refused unconditionally!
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
            if iss.model_bundle_digest() != model_bundle_digest {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "RecordedForecastIssuance model_bundle_digest {} != certificate {}",
                        iss.model_bundle_digest(),
                        model_bundle_digest
                    ),
                });
            }
            if iss.scope_id() != scope_id {
                return Err(DatasetError::ScoringViolation {
                    detail: format!(
                        "RecordedForecastIssuance scope `{}` != certificate scope `{scope_id}`",
                        iss.scope_id()
                    ),
                });
            }
            if iss.forecast_cut().next < selected_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "RecordedForecastIssuance forecast_cut ({}) precedes selected_cut ({})",
                        iss.forecast_cut().next.0,
                        selected_cut.next.0
                    ),
                });
            }
            if iss.forecast_cut().next > issued_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "RecordedForecastIssuance forecast_cut ({}) post-dates issued_cut ({})",
                        iss.forecast_cut().next.0,
                        issued_cut.next.0
                    ),
                });
            }
            if let Some(est) = dataset.first_establishing_assessment(iss.posing_id()) {
                dataset.assert_authenticated_cut(est.evaluation_cut)?;
                if iss.forecast_cut().next >= est.evaluation_cut.next {
                    return Err(DatasetError::CutViolation {
                        detail: format!(
                            "RecordedForecastIssuance forecast_cut ({}) does not strictly precede first_establishing_assessment ({})",
                            iss.forecast_cut().next.0,
                            est.evaluation_cut.next.0
                        ),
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

    pub fn tv_transport_bound(&self) -> ExactRat {
        self.tv_transport_bound
    }

    pub fn censoring_bracket(&self) -> (ExactRat, ExactRat) {
        self.censoring_bracket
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

    /// Universal Kantorovich-Rubinstein / bounded-TV credal expectation bracket over ALL laws
    /// within `tv_transport_bound` of `calibrated_credal_family`:
    /// `[min_{mu in K} E_mu[payoff] - tv * span, max_{mu in K} E_mu[payoff] + tv * span]`
    /// clamped to `[min_payoff, max_payoff]`, where `span = max_payoff - min_payoff`.
    pub fn net_cash_expectation_bracket(&self) -> Result<(ExactRat, ExactRat), DatasetError> {
        let mut min_pay = self.outcomes[0].net_cash_payoff;
        let mut max_pay = min_pay;
        for o in &self.outcomes[1..] {
            if o.net_cash_payoff < min_pay {
                min_pay = o.net_cash_payoff;
            }
            if o.net_cash_payoff > max_pay {
                max_pay = o.net_cash_payoff;
            }
        }
        let span = max_pay.checked_sub(min_pay)?;
        let shift = self.tv_transport_bound.checked_mul(span)?;

        let mut min_exp: Option<ExactRat> = None;
        let mut max_exp: Option<ExactRat> = None;
        for law in &self.calibrated_credal_family {
            let mut acc = ExactRat::ZERO;
            for (&p, o) in law.probabilities.iter().zip(self.outcomes.iter()) {
                acc = acc.checked_add(p.checked_mul(o.net_cash_payoff)?)?;
            }
            min_exp = match min_exp {
                None => Some(acc),
                Some(cur) if acc < cur => Some(acc),
                Some(cur) => Some(cur),
            };
            max_exp = match max_exp {
                None => Some(acc),
                Some(cur) if acc > cur => Some(acc),
                Some(cur) => Some(cur),
            };
        }
        let lo_raw = min_exp.expect("inhabited K").checked_sub(shift)?;
        let hi_raw = max_exp.expect("inhabited K").checked_add(shift)?;
        let lo = if lo_raw < min_pay { min_pay } else { lo_raw };
        let hi = if hi_raw > max_pay { max_pay } else { hi_raw };
        Ok((lo, hi))
    }

    /// Exact worst-prefix downside upper bound across every trajectory reachable under the
    /// transported credal family (`max_i worst_prefix_downside_i` over positive-support outcomes,
    /// or across ALL outcomes whenever `tv_transport_bound > 0`!).
    pub fn worst_prefix_downside_upper_bound(&self) -> ExactRat {
        let mut worst = ExactRat::ZERO;
        for (idx, o) in self.outcomes.iter().enumerate() {
            let reachable = self.tv_transport_bound > ExactRat::ZERO
                || self
                    .calibrated_credal_family
                    .iter()
                    .any(|law| law.probabilities[idx] > ExactRat::ZERO);
            if reachable && o.worst_prefix_downside > worst {
                worst = o.worst_prefix_downside;
            }
        }
        worst
    }

    /// Two-outcome special case projection: when `outcomes.len() == 2`, returns the TV-widened
    /// probability enclosure `[lo, hi]` for outcome 0 (clamped to `[0, 1]`). Returns `None` for
    /// multi-outcome (`!= 2`) trajectory families!
    pub fn binary_probability_enclosure(
        &self,
    ) -> Result<Option<(ExactRat, ExactRat)>, DatasetError> {
        if self.outcomes.len() != 2 {
            return Ok(None);
        }
        let mut p_min = self.calibrated_credal_family[0].probabilities[0];
        let mut p_max = p_min;
        for law in &self.calibrated_credal_family[1..] {
            let p = law.probabilities[0];
            if p < p_min {
                p_min = p;
            }
            if p > p_max {
                p_max = p;
            }
        }
        let lo = if p_min > self.tv_transport_bound {
            p_min.checked_sub(self.tv_transport_bound)?
        } else {
            ExactRat::ZERO
        };
        let hi_sum = p_max.checked_add(self.tv_transport_bound)?;
        let hi = if hi_sum > ExactRat::ONE {
            ExactRat::ONE
        } else {
            hi_sum
        };
        Ok(Some((lo, hi)))
    }
}

/// Verify an outer rational Pinsker TV radius `radius_d` enclosing `{q : D_KL(p || q) <= kl_upper_rho}`
/// (`reviews/sierra-centre-08cdd4e.md` §3):
///
/// With natural logarithms, `TV(p, q) <= sqrt(D_KL(p || q) / 2) <= sqrt(rho / 2)`.
/// Therefore a nonnegative rational **outer** radius `d` is licensed iff **`2 * d * d >= rho`**!
pub fn verify_pinsker_outer_radius(
    radius_d: ExactRat,
    kl_upper_rho: ExactRat,
) -> Result<bool, DatasetError> {
    if radius_d < ExactRat::ZERO || kl_upper_rho < ExactRat::ZERO {
        return Ok(false);
    }
    let two = ExactRat::from_u64(2);
    let d_sq = radius_d.checked_mul(radius_d)?;
    let lhs = two.checked_mul(d_sq)?;
    Ok(lhs >= kl_upper_rho)
}

/// Exact rational lower and upper bounds `(ln_lo, ln_hi)` on `ln(x)` for any exact rational `x > 0`,
/// proved via the non-negative alternating-free arctanh series `ln(x) = 2 * sum_{k>=0} t^{2k+1}/(2k+1)`
/// with `t = (x - 1) / (x + 1)` (with range reduction `x = 2^k * m`, `m in [1/2, 2]` so `|t| <= 1/3`
/// and 5 terms achieve `< 10^-6` width without overflow!).
pub fn exact_ln_bounds(x: ExactRat) -> Result<(ExactRat, ExactRat), DatasetError> {
    if x <= ExactRat::ZERO {
        return Err(DatasetError::ScoringViolation {
            detail: format!("exact_ln_bounds requires x > 0, got {x}"),
        });
    }
    if x == ExactRat::ONE {
        return Ok((ExactRat::ZERO, ExactRat::ZERO));
    }
    if x < ExactRat::ONE {
        let inv = ExactRat::ONE.checked_div(x)?;
        let (lo, hi) = exact_ln_bounds_ge_one(inv)?;
        return Ok((
            ExactRat::ZERO.checked_sub(hi)?,
            ExactRat::ZERO.checked_sub(lo)?,
        ));
    }
    exact_ln_bounds_ge_one(x)
}

fn exact_ln_bounds_ge_one(mut x: ExactRat) -> Result<(ExactRat, ExactRat), DatasetError> {
    // Range-reduce by powers of 2 until x in [1, 2], then by 5/4 (<= 3 times) until x in [1, 5/4],
    // so `t = (x-1)/(x+1) in [0, 1/9]` and outward-rounded bounds stay `< 2e-5` wide with small
    // denominators (zero u128 denominator blowup even at deep bisection!).
    let two = ExactRat::from_u64(2);
    let five_fourths = ExactRat::new(5, 4)?;
    let mut k2 = 0u64;
    while x > two {
        x = x.checked_div(two)?;
        k2 += 1;
    }
    let mut k54 = 0u64;
    while x > five_fourths {
        x = x.checked_div(five_fourths)?;
        k54 += 1;
    }
    let (mut lo, mut hi) = exact_ln_series_near_one(x)?;
    if k54 > 0 {
        let (ln54_lo, ln54_hi) = exact_ln_series_near_one(five_fourths)?;
        let k_rat = ExactRat::from_u64(k54);
        lo = lo.checked_add(k_rat.checked_mul(ln54_lo)?)?;
        hi = hi.checked_add(k_rat.checked_mul(ln54_hi)?)?;
    }
    if k2 > 0 {
        // ln(2) = 3*ln(5/4) + ln(128/125), both in [1, 5/4]!
        let (ln54_lo, ln54_hi) = exact_ln_series_near_one(five_fourths)?;
        let (ln128_lo, ln128_hi) = exact_ln_series_near_one(ExactRat::new(128, 125)?)?;
        let three = ExactRat::from_u64(3);
        let ln2_lo = three.checked_mul(ln54_lo)?.checked_add(ln128_lo)?;
        let ln2_hi = three.checked_mul(ln54_hi)?.checked_add(ln128_hi)?;
        let k_rat = ExactRat::from_u64(k2);
        lo = lo.checked_add(k_rat.checked_mul(ln2_lo)?)?;
        hi = hi.checked_add(k_rat.checked_mul(ln2_hi)?)?;
    }
    const OUT_GRID: u64 = 1_000_000_000;
    Ok((lo.floor_on_grid(OUT_GRID)?, hi.ceil_on_grid(OUT_GRID)?))
}

/// Proved monotone outward-rounded rational bounds for `ln(x)` with `x in [1, 5/4]`:
/// brackets `x_lo <= x <= x_hi` on grid `10^6` and evaluates
/// `2*(t_lo + t_lo^3/3) <= ln(x_lo) <= ln(x) <= ln(x_hi) <= 2*(t_hi + t_hi^3/3) + 2*t_hi^5/(5*(1-t_hi^2))`
/// with outward rounding at every power so intermediate denominators never approach `u128::MAX`.
fn exact_ln_series_near_one(x: ExactRat) -> Result<(ExactRat, ExactRat), DatasetError> {
    if x == ExactRat::ONE {
        return Ok((ExactRat::ZERO, ExactRat::ZERO));
    }
    const IN_GRID: u64 = 1_000_000;
    const OUT_GRID: u64 = 1_000_000_000;
    let two = ExactRat::from_u64(2);
    let three = ExactRat::from_u64(3);
    let five = ExactRat::from_u64(5);

    let x_lo = x.floor_on_grid(IN_GRID)?;
    let x_hi = x.ceil_on_grid(IN_GRID)?;

    // Lower bound from x_lo (monotone: x_lo <= x => ln(x_lo) <= ln(x)).
    let lo = if x_lo <= ExactRat::ONE {
        ExactRat::ZERO
    } else {
        let t_lo = x_lo
            .checked_sub(ExactRat::ONE)?
            .checked_div(x_lo.checked_add(ExactRat::ONE)?)?
            .floor_on_grid(OUT_GRID)?;
        let t2_lo = t_lo.checked_mul(t_lo)?.floor_on_grid(OUT_GRID)?;
        let t3_lo = t2_lo.checked_mul(t_lo)?.floor_on_grid(OUT_GRID)?;
        let s_lo = t_lo.checked_add(t3_lo.checked_div(three)?.floor_on_grid(OUT_GRID)?)?;
        two.checked_mul(s_lo)?.floor_on_grid(OUT_GRID)?
    };

    // Upper bound from x_hi (monotone: x <= x_hi => ln(x) <= ln(x_hi)).
    let t_hi = x_hi
        .checked_sub(ExactRat::ONE)?
        .checked_div(x_hi.checked_add(ExactRat::ONE)?)?
        .ceil_on_grid(OUT_GRID)?;
    let t2_hi = t_hi.checked_mul(t_hi)?.ceil_on_grid(OUT_GRID)?;
    let t3_hi = t2_hi.checked_mul(t_hi)?.ceil_on_grid(OUT_GRID)?;
    let t5_hi = t3_hi.checked_mul(t2_hi)?.ceil_on_grid(OUT_GRID)?;
    let s_hi = t_hi.checked_add(t3_hi.checked_div(three)?.ceil_on_grid(OUT_GRID)?)?;
    let rem_denom = five.checked_mul(ExactRat::ONE.checked_sub(t2_hi)?)?;
    let rem = two
        .checked_mul(t5_hi)?
        .checked_div(rem_denom)?
        .ceil_on_grid(OUT_GRID)?;
    let hi = two
        .checked_mul(s_hi)?
        .checked_add(rem)?
        .ceil_on_grid(OUT_GRID)?;
    Ok((lo, hi))
}

/// Exact rational lower & upper bounds `(kl_lo, kl_hi)` on binary `D_KL((p, 1-p) || (q, 1-q))`!
pub fn exact_binary_kl_bounds(
    p: ExactRat,
    q: ExactRat,
) -> Result<(ExactRat, ExactRat), DatasetError> {
    if p < ExactRat::ZERO || p > ExactRat::ONE || q <= ExactRat::ZERO || q >= ExactRat::ONE {
        return Err(DatasetError::ScoringViolation {
            detail: format!(
                "exact_binary_kl_bounds requires p in [0,1] and q in (0,1), got p={p}, q={q}"
            ),
        });
    }
    let one_minus_p = ExactRat::ONE.checked_sub(p)?;
    let one_minus_q = ExactRat::ONE.checked_sub(q)?;
    let mut lo = ExactRat::ZERO;
    let mut hi = ExactRat::ZERO;

    if p > ExactRat::ZERO {
        let ratio = p.checked_div(q)?;
        let (r_lo, r_hi) = exact_ln_bounds(ratio)?;
        lo = lo.checked_add(p.checked_mul(r_lo)?)?;
        hi = hi.checked_add(p.checked_mul(r_hi)?)?;
    }
    if one_minus_p > ExactRat::ZERO {
        let ratio = one_minus_p.checked_div(one_minus_q)?;
        let (r_lo, r_hi) = exact_ln_bounds(ratio)?;
        lo = lo.checked_add(one_minus_p.checked_mul(r_lo)?)?;
        hi = hi.checked_add(one_minus_p.checked_mul(r_hi)?)?;
    }
    // D_KL is mathematically >= 0; clamp any negative rounding artifact on lo at 0.
    if lo < ExactRat::ZERO {
        lo = ExactRat::ZERO;
    }
    Ok((lo, hi))
}

/// Certified rational outer enclosure `[lo_outer, hi_outer]` of the binary KL ball
/// `{ q in [0, 1] : D_KL((p, 1-p) || (q, 1-q)) <= kl_upper_rho }` (`sierra-centre-08cdd4e.md` §3).
///
/// Even when the true boundary is irrational (e.g. `p = 1 => q >= exp(-rho)`), every `q` inside
/// the KL ball is guaranteed to lie inside `[lo_outer, hi_outer]` because either `lo_outer == 0`
/// or `lo_kl_lower_cert >= kl_upper_rho` (and symmetrically for `hi_outer`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiedBinaryKlEnclosure {
    pub empirical_p: ExactRat,
    pub kl_upper_rho: ExactRat,
    pub lo_outer: ExactRat,
    pub hi_outer: ExactRat,
    /// Certified rational lower bound on `D_KL(p || lo_outer)` (`None` iff `lo_outer == 0`).
    pub lo_kl_lower_cert: Option<ExactRat>,
    /// Certified rational lower bound on `D_KL(p || hi_outer)` (`None` iff `hi_outer == 1`).
    pub hi_kl_lower_cert: Option<ExactRat>,
}

/// Compute a proved rational outer enclosure `[lo_outer, hi_outer]` via exact rational bisection.
pub fn certify_binary_kl_enclosure(
    empirical_p: ExactRat,
    kl_upper_rho: ExactRat,
    bisection_steps: u32,
) -> Result<CertifiedBinaryKlEnclosure, DatasetError> {
    if empirical_p < ExactRat::ZERO || empirical_p > ExactRat::ONE || kl_upper_rho < ExactRat::ZERO
    {
        return Err(DatasetError::ScoringViolation {
            detail: format!("invalid KL enclosure inputs p={empirical_p}, rho={kl_upper_rho}"),
        });
    }
    let two = ExactRat::from_u64(2);
    // Lower boundary: maintain `out_q` strictly certified outside (`kl_lo >= rho`, or `0`) and
    // `in_q = p` inside (`kl = 0 <= rho`).
    let (lo_outer, lo_kl_lower_cert) =
        if empirical_p == ExactRat::ZERO || kl_upper_rho == ExactRat::ZERO {
            (empirical_p, None)
        } else {
            let mut out_q = ExactRat::ZERO;
            let mut out_cert: Option<ExactRat> = None;
            let mut in_q = empirical_p;
            for _ in 0..bisection_steps {
                let mid = out_q.checked_add(in_q)?.checked_div(two)?;
                if mid <= ExactRat::ZERO || mid >= ExactRat::ONE {
                    break;
                }
                let (kl_lo, _) = exact_binary_kl_bounds(empirical_p, mid)?;
                if kl_lo >= kl_upper_rho {
                    out_q = mid;
                    out_cert = Some(kl_lo);
                } else {
                    in_q = mid;
                }
            }
            (out_q, out_cert)
        };

    // Upper boundary: symmetric bisection between `in_q = p` and `out_q = 1`.
    let (hi_outer, hi_kl_lower_cert) =
        if empirical_p == ExactRat::ONE || kl_upper_rho == ExactRat::ZERO {
            (empirical_p, None)
        } else {
            let mut in_q = empirical_p;
            let mut out_q = ExactRat::ONE;
            let mut out_cert: Option<ExactRat> = None;
            for _ in 0..bisection_steps {
                let mid = in_q.checked_add(out_q)?.checked_div(two)?;
                if mid <= ExactRat::ZERO || mid >= ExactRat::ONE {
                    break;
                }
                let (kl_lo, _) = exact_binary_kl_bounds(empirical_p, mid)?;
                if kl_lo >= kl_upper_rho {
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
