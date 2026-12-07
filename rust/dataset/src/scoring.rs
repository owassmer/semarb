//! Three separated scoring claims (`2026-12-07-dataset-fold.md` §5):
//!
//! 1. **Claim A ([`ProperScoreReport`]):** Proper scoring (exact rational Brier score) over the
//!    revealed cohort AND exact population censoring brackets `[s / n, (s + m) / n]` over the full
//!    eligible denominator `n = revealed + missing`, preserving shared-outcome cluster counts.
//! 2. **Claim B ([`EscrowEProcess`]):** Escrow-grounded anytime e-process wealth (`ESREscrowState`
//!    / `FundedTicketLedger` semantics) in exact rationals, enforcing nonnegative free capital and
//!    exact conditional supermartingale verification `E_P[factor | F_t] <= 1` over every null law
//!    in the joint filtration — explicitly rejecting `sierra`'s selective-refund (`3/2`) and
//!    correlated-product (`2`) witnesses.
//! 3. **Claim C ([`EconomicAssessment`]):** Keeper-tied economic assessment carrying explicit
//!    [`EvidenceGrade`] (realized keeper cash vs. causal replay vs. modeled), deduplicated
//!    executable depth, fees, incomplete-trade losses, funding obligations, capital recovery, and
//!    named published-price baselines.

use std::collections::BTreeMap;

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

    for u in units {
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
                // Best possible completion in [0, 1] has y = p -> Brier = 0;
                // worst possible completion in [0, 1] is at y = 0 or y = 1.
                let b0 = u.issued_prob.checked_mul(u.issued_prob)?;
                let one_minus_p = ExactRat::ONE.checked_sub(u.issued_prob)?;
                let b1 = one_minus_p.checked_mul(one_minus_p)?;
                let worst = if b0 >= b1 { b0 } else { b1 };
                // `missing_min_brier_sum` stays + 0 for continuous [0,1] outcomes.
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
// Claim B: Escrow-grounded anytime e-process wealth (ESREscrowState / FundedTicketLedger)
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TicketId(pub u64);

/// One joint state of a discrete null law `(prob, factor_when_applied)` in the common filtration.
///
/// For a single ticket with selective refund on non-revelation (`R in {0,1}`):
/// `effective_factor = if R == 1 { B } else { 1 }` (i.e. `1 + R * (B - 1)`).
/// For concurrent tickets sharing an outcome (`Y_1 = Y_2`):
/// `effective_factor = joint_product_or_portfolio_return`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JointNullAtom {
    pub state_label: String,
    pub probability: ExactRat,
    /// Nonnegative multiplicative factor on staked/total capital in this joint state.
    pub effective_factor: ExactRat,
}

/// One null law in the filtration against which Ville's inequality must hold (`E_P[factor] <= 1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NullLawCheck {
    pub null_law_name: String,
    pub atoms: Vec<JointNullAtom>,
}

/// Verify exact nonnegative supermartingale premise (`sum(p) == 1`, every `factor >= 0`, and
/// `E_P[factor] <= 1`) across every null law in `null_laws`.
///
/// Directly catches both of `sierra`'s witnesses from `2026-12-07-dataset-fold.md` §5:
/// - Selective refund (`Y ~ Bern(1/2)`, `B = 2Y`, `R = Y` -> `E[1 + R(B-1)] = 3/2 > 1`);
/// - Correlated product (`Y_1 = Y_2 ~ Bern(1/2)`, factors `2Y_1` & `2Y_2` -> `E[4 Y_1 Y_2] = 2 > 1`).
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

/// An open escrowed ticket awaiting settlement or verified refund.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenEscrowTicket {
    pub id: TicketId,
    pub posing_id: PosingId,
    pub opened_cut: Cut,
    pub escrowed_stake: ExactRat,
}

/// Settled or refunded ticket record retained in the escrow ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TicketResolution {
    Settled {
        ticket_id: TicketId,
        settled_cut: Cut,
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

    /// Open a predictable ticket by reserving `stake <= free_wealth` into escrow, after verifying
    /// the joint filtration's supermartingale null laws (including any concurrent open tickets!).
    pub fn open_ticket(
        &mut self,
        id: TicketId,
        posing_id: PosingId,
        opened_cut: Cut,
        stake: ExactRat,
        joint_null_laws: &[NullLawCheck],
    ) -> Result<(), DatasetError> {
        if self.open_tickets.contains_key(&id) {
            return Err(DatasetError::ScoringViolation {
                detail: format!("ticket {} already open", id.0),
            });
        }
        if stake.is_negative() || stake.is_zero() {
            return Err(DatasetError::ScoringViolation {
                detail: format!("ticket {} stake must be positive, got {stake}", id.0),
            });
        }
        if stake > self.free_wealth {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} stake {stake} exceeds free wealth {} (nonnegative capital violated)",
                    id.0, self.free_wealth
                ),
            });
        }
        verify_supermartingale_null_laws(joint_null_laws)?;
        self.free_wealth = self.free_wealth.checked_sub(stake)?;
        self.open_tickets.insert(
            id,
            OpenEscrowTicket {
                id,
                posing_id,
                opened_cut,
                escrowed_stake: stake,
            },
        );
        Ok(())
    }

    /// Settle an open ticket with realized nonnegative `factor` (`payout = stake * factor`).
    pub fn settle_ticket(
        &mut self,
        id: TicketId,
        settled_cut: Cut,
        realized_factor: ExactRat,
    ) -> Result<ExactRat, DatasetError> {
        if realized_factor.is_negative() {
            return Err(DatasetError::ScoringViolation {
                detail: format!(
                    "ticket {} realized factor {realized_factor} is negative",
                    id.0
                ),
            });
        }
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
        let payout = ticket.escrowed_stake.checked_mul(realized_factor)?;
        self.free_wealth = self.free_wealth.checked_add(payout)?;
        self.resolutions.push(TicketResolution::Settled {
            ticket_id: id,
            settled_cut,
            stake: ticket.escrowed_stake,
            payout,
        });
        Ok(payout)
    }

    /// Refund an open ticket ONLY after proving the conditional refund drift premise in the joint
    /// filtration (`verify_supermartingale_null_laws(refund_null_laws)`).
    pub fn refund_ticket(
        &mut self,
        id: TicketId,
        refunded_cut: Cut,
        refund_null_laws: &[NullLawCheck],
        justification: impl Into<String>,
    ) -> Result<(), DatasetError> {
        verify_supermartingale_null_laws(refund_null_laws)?;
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
