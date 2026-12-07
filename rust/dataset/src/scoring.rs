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

use tape::record::Cut;

use crate::objects::{ForecastId, PosingId};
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
