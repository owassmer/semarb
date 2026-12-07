//! Exact Kleene 3-valued composition, Fréchet-LP marginal bounds, and non-convex credal choice
//! rules (`lean/S1/CompositionalFidelity.lean`, `lean/S1/CredalComposition.lean`,
//! `lean/SemArb/World/Judgment.lean`).
//!
//! Enforces three mathematical laws in exact rationals (`ExactRat`, zero floats):
//! 1. **Positive MECE dispositions:** [`TextDisposition`] preserves `Settled(v)`,
//!    `NotSettledByText(alternatives ≠ [])`, and `Clashing(passages ≠ [])`.
//! 2. **Zero leaf-independence fabrication:** Conjunction and disjunction over marginals use exact
//!    Fréchet-LP enclosures explicitly scoped to the supplied marginal/structural constraints
//!    (never multiplying leaf probabilities as if independent — `copyVsResampleTVEqBrier` — and
//!    never claiming a complete joint law where only marginals were supplied!).
//! 3. **Non-convex credal choice consistency (`galoisNoReversalForChoiceRules`):**
//!    Computes `E-Admissible ⊆ Maximal ⊆ IntervalUndominated` over a non-convex finite credal
//!    family `K` without convexifying prior to choice and without using Γ-Maximin!

use dataset::rat::ExactRat;

use crate::closure::ClosureResult;
use crate::passage::{Passage, PayloadStore, SourceBindingMap};
use crate::ReadingError;

/// Positive MECE dispositions a governing text can support for answer type `A` (`World/Judgment.lean`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TextDisposition<A> {
    /// Cited passages positively establish `value`.
    Settled(A),
    /// Governing text leaves the outcome open across a non-empty set of compatible alternatives.
    NotSettledByText { alternatives: Vec<A> },
    /// Two or more passages of equal precedence conflict (`KRule`).
    Clashing { conflicting_passages: Vec<Passage> },
}

impl<A> TextDisposition<A> {
    pub fn not_settled(alternatives: Vec<A>) -> Result<Self, ReadingError> {
        if alternatives.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "TextDisposition::NotSettledByText requires non-empty alternatives"
                    .to_owned(),
            });
        }
        Ok(TextDisposition::NotSettledByText { alternatives })
    }

    pub fn clashing(conflicting_passages: Vec<Passage>) -> Result<Self, ReadingError> {
        if conflicting_passages.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "TextDisposition::Clashing requires non-empty conflicting_passages"
                    .to_owned(),
            });
        }
        Ok(TextDisposition::Clashing {
            conflicting_passages,
        })
    }
}

/// Normalized single-pass leaf judgment emitted by System One (`World/Judgment.lean` `LeafJudgment`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafJudgment<A> {
    pub question_id: String,
    pub outcomes: Vec<(TextDisposition<A>, ExactRat)>,
    pub passages: Vec<Passage>,
    pub model_id: String,
    pub model_version: String,
    pub lineage_classes: Vec<String>,
}

impl<A> LeafJudgment<A> {
    /// Construct a verified normalized `LeafJudgment` (`every weight >= 0`, `sum == 1`).
    pub fn new(
        question_id: impl Into<String>,
        outcomes: Vec<(TextDisposition<A>, ExactRat)>,
        passages: Vec<Passage>,
        model_id: impl Into<String>,
        model_version: impl Into<String>,
        lineage_classes: Vec<String>,
    ) -> Result<Self, ReadingError> {
        if outcomes.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "LeafJudgment requires non-empty outcomes".to_owned(),
            });
        }
        let mut total = ExactRat::ZERO;
        for (_, w) in &outcomes {
            if *w < ExactRat::ZERO || *w > ExactRat::ONE {
                return Err(ReadingError::InvalidProbability {
                    detail: format!("leaf judgment outcome weight {w} outside [0, 1]"),
                });
            }
            total = total.checked_add(*w)?;
        }
        if total != ExactRat::ONE {
            return Err(ReadingError::InvalidProbability {
                detail: format!("leaf judgment weights sum to {total}, expected 1"),
            });
        }
        Ok(LeafJudgment {
            question_id: question_id.into(),
            outcomes,
            passages,
            model_id: model_id.into(),
            model_version: model_version.into(),
            lineage_classes,
        })
    }
}

/// Kleene strong 3-valued truth (`CompositionalFidelity.lean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kleene3 {
    True,
    False,
    Unknown,
}

pub fn kleene_not(x: Kleene3) -> Kleene3 {
    match x {
        Kleene3::True => Kleene3::False,
        Kleene3::False => Kleene3::True,
        Kleene3::Unknown => Kleene3::Unknown,
    }
}

pub fn kleene_and(lhs: Kleene3, rhs: Kleene3) -> Kleene3 {
    match (lhs, rhs) {
        (Kleene3::False, Kleene3::True | Kleene3::False | Kleene3::Unknown)
        | (Kleene3::True | Kleene3::Unknown, Kleene3::False) => Kleene3::False,
        (Kleene3::True, Kleene3::True) => Kleene3::True,
        (Kleene3::True, Kleene3::Unknown)
        | (Kleene3::Unknown, Kleene3::True | Kleene3::Unknown) => Kleene3::Unknown,
    }
}

pub fn kleene_or(lhs: Kleene3, rhs: Kleene3) -> Kleene3 {
    match (lhs, rhs) {
        (Kleene3::True, Kleene3::True | Kleene3::False | Kleene3::Unknown)
        | (Kleene3::False | Kleene3::Unknown, Kleene3::True) => Kleene3::True,
        (Kleene3::False, Kleene3::False) => Kleene3::False,
        (Kleene3::False, Kleene3::Unknown)
        | (Kleene3::Unknown, Kleene3::False | Kleene3::Unknown) => Kleene3::Unknown,
    }
}

/// Exact Fréchet-LP probability bracket over supplied marginals (explicitly scoped — NEVER claims
/// a complete joint law beyond the supplied marginal/structural constraints!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrechetBracket {
    pub lo: ExactRat,
    pub hi: ExactRat,
    pub constraint_scope: String,
}

/// Exact n-ary Fréchet conjunction bound `[max(0, sum p_i - (n - 1)), min_i p_i]` with ZERO
/// independence assumption.
pub fn frechet_and(
    marginals: &[ExactRat],
    constraint_scope: impl Into<String>,
) -> Result<FrechetBracket, ReadingError> {
    if marginals.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "frechet_and requires at least one marginal".to_owned(),
        });
    }
    let mut sum = ExactRat::ZERO;
    let mut min_p = ExactRat::ONE;
    for &p in marginals {
        if p < ExactRat::ZERO || p > ExactRat::ONE {
            return Err(ReadingError::InvalidProbability {
                detail: format!("marginal probability {p} outside [0, 1]"),
            });
        }
        sum = sum.checked_add(p)?;
        if p < min_p {
            min_p = p;
        }
    }
    let n_minus_1 = ExactRat::from_u64(u64::try_from(marginals.len() - 1).expect("len fits u64"));
    let lo = if sum > n_minus_1 {
        sum.checked_sub(n_minus_1)?
    } else {
        ExactRat::ZERO
    };
    Ok(FrechetBracket {
        lo,
        hi: min_p,
        constraint_scope: constraint_scope.into(),
    })
}

/// Exact n-ary Fréchet disjunction bound `[max_i p_i, min(1, sum p_i)]` with ZERO independence assumption.
pub fn frechet_or(
    marginals: &[ExactRat],
    constraint_scope: impl Into<String>,
) -> Result<FrechetBracket, ReadingError> {
    if marginals.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "frechet_or requires at least one marginal".to_owned(),
        });
    }
    let mut sum = ExactRat::ZERO;
    let mut max_p = ExactRat::ZERO;
    for &p in marginals {
        if p < ExactRat::ZERO || p > ExactRat::ONE {
            return Err(ReadingError::InvalidProbability {
                detail: format!("marginal probability {p} outside [0, 1]"),
            });
        }
        sum = sum.checked_add(p)?;
        if p > max_p {
            max_p = p;
        }
    }
    let hi = if sum > ExactRat::ONE {
        ExactRat::ONE
    } else {
        sum
    };
    Ok(FrechetBracket {
        lo: max_p,
        hi,
        constraint_scope: constraint_scope.into(),
    })
}

/// One admissible world completion `(omega, y in C(omega) subset Q^n)` in a general graded,
/// set-valued cash-completion correspondence `C : Omega => Q^n` (`NORTH_STAR_AND_REALITY.md` §2).
///
/// Represents binary contracts, fractional/prorated settlements, scalar/range payoffs, option
/// ladders, futures, rates, credit, and partial-void clauses uniformly as exact rational vectors!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CashCompletionWorld {
    pub world_id: String,
    /// Exact rational cash payout per unit of each claim `0..n` in this admissible completion.
    pub payout_vector: Vec<ExactRat>,
    pub citing_passages: Vec<Passage>,
}

/// Non-empty (inhabited `Γ`) graded, set-valued cash-completion correspondence `C : Omega => Q^n`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CashCompletionCorrespondence {
    pub claim_ids: Vec<String>,
    pub admissible_completions: Vec<CashCompletionWorld>,
}

/// Evidence grade of a finite-table payoff bracket (`sierra-centre-4170bd1.md` §3):
/// explicitly separates finite-table minima from full `exact`-certified completeness over all
/// admissible worlds `Γ`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableBracketGrade {
    /// Minimum/maximum over caller-supplied worlds (may omit admissible worlds or lack citations).
    SuppliedTableOnly,
    /// Minimum/maximum over worlds where every listed row cites at least one [`Passage`]
    /// (still does NOT by itself verify binding activity, closure coverage, or full `Γ`!).
    PassageCitedTableOnly,
    /// Minimum/maximum over worlds where every listed row's cited passages are verified active in
    /// `SourceBindingMap`, backed by admitted bytes in `PayloadStore`, and enclosed in a licensed
    /// `ClosureResult` (honestly graded as table-scoped — full `Γ` completeness still lives in `exact`!).
    ClosureVerifiedTableOnly,
}

/// Finite-table payoff bracket `min/max_{omega in table} <w, C(omega)> - execution_cost` together
/// with the explicit adversarial witness world achieving the table floor and its honest [`TableBracketGrade`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TablePayoffBracket {
    pub grade: TableBracketGrade,
    pub min_gross_payout: ExactRat,
    pub max_gross_payout: ExactRat,
    pub table_net_floor: ExactRat,
    pub max_net_upside: ExactRat,
    /// Table world completion attaining `min_gross_payout` (direct counterexample witness when
    /// a proposed arbitrage fails!).
    pub adversarial_witness_world_id: String,
}

impl CashCompletionCorrespondence {
    pub fn new(
        claim_ids: Vec<String>,
        admissible_completions: Vec<CashCompletionWorld>,
    ) -> Result<Self, ReadingError> {
        if claim_ids.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "CashCompletionCorrespondence requires at least one claim".to_owned(),
            });
        }
        if admissible_completions.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "CashCompletionCorrespondence requires inhabited Γ (non-empty completions)"
                    .to_owned(),
            });
        }
        let n = claim_ids.len();
        for w in &admissible_completions {
            if w.payout_vector.len() != n {
                return Err(ReadingError::InvalidProbability {
                    detail: format!(
                        "world `{}` payout_vector len {} != claim count {n}",
                        w.world_id,
                        w.payout_vector.len()
                    ),
                });
            }
        }
        Ok(CashCompletionCorrespondence {
            claim_ids,
            admissible_completions,
        })
    }

    /// Evaluate exact minimum and maximum portfolio payoff strictly **over the supplied table**
    /// (suitable for tentative proposals, discovery, and adversarial testing — does NOT by itself
    /// certify all admissible continuations without passage provenance and full closure!).
    pub fn evaluate_portfolio_bracket(
        &self,
        weights: &[ExactRat],
        execution_cost: ExactRat,
    ) -> Result<TablePayoffBracket, ReadingError> {
        if weights.len() != self.claim_ids.len() {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "portfolio weight len {} != claim count {}",
                    weights.len(),
                    self.claim_ids.len()
                ),
            });
        }
        let mut min_pay: Option<(ExactRat, &str)> = None;
        let mut max_pay: Option<ExactRat> = None;
        for world in &self.admissible_completions {
            let mut dot = ExactRat::ZERO;
            for (&w, &y) in weights.iter().zip(world.payout_vector.iter()) {
                let term = w.checked_mul(y)?;
                dot = dot.checked_add(term)?;
            }
            match min_pay {
                None => min_pay = Some((dot, world.world_id.as_str())),
                Some((cur, _)) if dot < cur => min_pay = Some((dot, world.world_id.as_str())),
                Some(_) => {}
            }
            match max_pay {
                None => max_pay = Some(dot),
                Some(cur) if dot > cur => max_pay = Some(dot),
                Some(_) => {}
            }
        }
        let (min_gross_payout, witness_id) = min_pay.expect("inhabited Γ");
        let max_gross_payout = max_pay.expect("inhabited Γ");
        let table_net_floor = min_gross_payout.checked_sub(execution_cost)?;
        let max_net_upside = max_gross_payout.checked_sub(execution_cost)?;
        Ok(TablePayoffBracket {
            grade: TableBracketGrade::SuppliedTableOnly,
            min_gross_payout,
            max_gross_payout,
            table_net_floor,
            max_net_upside,
            adversarial_witness_world_id: witness_id.to_owned(),
        })
    }

    /// Evaluate a **passage-cited finite-table** payoff bracket requiring EVERY listed world row in
    /// `self` to cite at least one admitted [`Passage`] (`sierra-centre-4170bd1.md` §3: honestly
    /// graded as [`TableBracketGrade::PassageCitedTableOnly`], NOT a proof of `Γ` completeness!).
    pub fn evaluate_provenance_backed_bracket(
        &self,
        weights: &[ExactRat],
        execution_cost: ExactRat,
    ) -> Result<TablePayoffBracket, ReadingError> {
        for world in &self.admissible_completions {
            if world.citing_passages.is_empty() {
                return Err(ReadingError::EmptyNonemptyWitness {
                    detail: format!(
                        "world `{}` lacks citing_passages provenance for passage-cited table bracket",
                        world.world_id
                    ),
                });
            }
        }
        let mut br = self.evaluate_portfolio_bracket(weights, execution_cost)?;
        br.grade = TableBracketGrade::PassageCitedTableOnly;
        Ok(br)
    }

    /// Evaluate a **closure-verified, active-provenance** finite-table payoff bracket checking:
    /// 1. `closure.licenses_full_corpus_closure()` (zero open incoming-amendment premises!);
    /// 2. Every world in `self` has non-empty `citing_passages`;
    /// 3. Every cited passage is **active** (`SourceStatus::Active`, NOT withdrawn!), backed by
    ///    admitted bytes in `payloads` (`verify_active_on`), and belongs to `closure.closed_nodes`!
    pub fn evaluate_checked_provenance_bracket(
        &self,
        weights: &[ExactRat],
        execution_cost: ExactRat,
        payloads: &PayloadStore,
        bindings: &SourceBindingMap,
        closure: &ClosureResult,
    ) -> Result<TablePayoffBracket, ReadingError> {
        if !closure.licenses_full_corpus_closure() {
            return Err(ReadingError::UnboundSource {
                detail: format!(
                    "closure does not license full corpus closure ({} open premises)",
                    closure.open_premises.len()
                ),
            });
        }
        for world in &self.admissible_completions {
            if world.citing_passages.is_empty() {
                return Err(ReadingError::EmptyNonemptyWitness {
                    detail: format!(
                        "world `{}` lacks citing_passages provenance for closure-verified bracket",
                        world.world_id
                    ),
                });
            }
            for p in &world.citing_passages {
                p.verify_active_on(payloads, bindings)?;
                if !closure.closed_nodes.contains(&p.binding_id) {
                    return Err(ReadingError::UnboundSource {
                        detail: format!(
                            "world `{}` cites passage {}/{}/{} outside closure.closed_nodes",
                            world.world_id,
                            p.binding_id.authority,
                            p.binding_id.source_key,
                            p.binding_id.version_id
                        ),
                    });
                }
            }
        }
        let mut br = self.evaluate_portfolio_bracket(weights, execution_cost)?;
        br.grade = TableBracketGrade::ClosureVerifiedTableOnly;
        Ok(br)
    }
}

/// Non-convex finite credal family `K = {mu_1, ..., mu_m}` over `d` discrete world states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteCredalFamily {
    laws: Vec<Vec<ExactRat>>,
    state_count: usize,
}

impl FiniteCredalFamily {
    pub fn new(laws: Vec<Vec<ExactRat>>) -> Result<Self, ReadingError> {
        if laws.is_empty() {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "credal family must be inhabited (non-empty)".to_owned(),
            });
        }
        let state_count = laws[0].len();
        if state_count == 0 {
            return Err(ReadingError::EmptyNonemptyWitness {
                detail: "state space must be non-empty".to_owned(),
            });
        }
        for (idx, law) in laws.iter().enumerate() {
            if law.len() != state_count {
                return Err(ReadingError::InvalidProbability {
                    detail: format!(
                        "credal law {idx} has length {}, expected {state_count}",
                        law.len()
                    ),
                });
            }
            let mut sum = ExactRat::ZERO;
            for &p in law {
                if p < ExactRat::ZERO || p > ExactRat::ONE {
                    return Err(ReadingError::InvalidProbability {
                        detail: format!("credal law {idx} entry {p} outside [0, 1]"),
                    });
                }
                sum = sum.checked_add(p)?;
            }
            if sum != ExactRat::ONE {
                return Err(ReadingError::InvalidProbability {
                    detail: format!("credal law {idx} sums to {sum}, expected 1"),
                });
            }
        }
        Ok(FiniteCredalFamily { laws, state_count })
    }

    pub fn laws(&self) -> &[Vec<ExactRat>] {
        &self.laws
    }

    pub fn state_count(&self) -> usize {
        self.state_count
    }

    /// Exact expectation `E_mu[payoff]` for law index `law_idx`.
    pub fn expect(&self, law_idx: usize, payoff: &[ExactRat]) -> Result<ExactRat, ReadingError> {
        if payoff.len() != self.state_count {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "payoff length {} != state_count {}",
                    payoff.len(),
                    self.state_count
                ),
            });
        }
        let mut acc = ExactRat::ZERO;
        for (&p, &y) in self.laws[law_idx].iter().zip(payoff.iter()) {
            let term = p.checked_mul(y)?;
            acc = acc.checked_add(term)?;
        }
        Ok(acc)
    }

    /// Exact expectation interval `[min_{mu in K} E_mu[payoff], max_{mu in K} E_mu[payoff]]`.
    pub fn expectation_interval(
        &self,
        payoff: &[ExactRat],
    ) -> Result<(ExactRat, ExactRat), ReadingError> {
        let mut lo = self.expect(0, payoff)?;
        let mut hi = lo;
        for idx in 1..self.laws.len() {
            let v = self.expect(idx, payoff)?;
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        Ok((lo, hi))
    }
}

/// Result of non-convex credal choice rules (`CredalComposition.lean`: `E-Admissible ⊆ Maximal ⊆ IntervalUndominated`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CredalChoiceSets {
    /// Optimal under at least one `mu in K`.
    pub e_admissible: Vec<usize>,
    /// Not strictly dominated by any single alternative `b` across ALL `mu in K`.
    pub maximal: Vec<usize>,
    /// Upper expectation `>=` the largest lower expectation among all actions.
    pub interval_undominated: Vec<usize>,
}

/// Evaluate all three Galois-consistent choice rules (`galoisNoReversalForChoiceRules`, banning
/// Γ-Maximin) on `actions` (each a payoff vector over `family.state_count()` states).
pub fn evaluate_credal_choices(
    family: &FiniteCredalFamily,
    actions: &[Vec<ExactRat>],
) -> Result<CredalChoiceSets, ReadingError> {
    if actions.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "action set cannot be empty".to_owned(),
        });
    }
    let m = family.laws().len();
    let n = actions.len();
    let mut table: Vec<Vec<ExactRat>> = vec![vec![ExactRat::ZERO; m]; n];
    for (a, payoff) in actions.iter().enumerate() {
        for (l, cell) in table[a].iter_mut().enumerate() {
            *cell = family.expect(l, payoff)?;
        }
    }

    // E-admissible: exists law l where E_l[a] >= E_l[b] for all b.
    let mut e_admissible = Vec::new();
    for (a, row_a) in table.iter().enumerate() {
        let is_opt_somewhere = (0..m).any(|l| (0..n).all(|b| row_a[l] >= table[b][l]));
        if is_opt_somewhere {
            e_admissible.push(a);
        }
    }

    // Maximal: no action b has E_l[b] > E_l[a] for ALL l (strict dominance across K).
    let mut maximal = Vec::new();
    for (a, row_a) in table.iter().enumerate() {
        let strictly_dominated = (0..n).any(|b| b != a && (0..m).all(|l| table[b][l] > row_a[l]));
        if !strictly_dominated {
            maximal.push(a);
        }
    }

    // Interval undominated: max_l E_l[a] >= max_b min_l E_l[b].
    let mut max_lower = table[0].iter().copied().min().expect("nonempty");
    let mut uppers = Vec::with_capacity(n);
    for row in &table {
        let lo = row.iter().copied().min().expect("nonempty");
        let hi = row.iter().copied().max().expect("nonempty");
        if lo > max_lower {
            max_lower = lo;
        }
        uppers.push(hi);
    }
    let interval_undominated: Vec<usize> = uppers
        .iter()
        .enumerate()
        .filter_map(|(a, &hi)| if hi >= max_lower { Some(a) } else { None })
        .collect();

    Ok(CredalChoiceSets {
        e_admissible,
        maximal,
        interval_undominated,
    })
}
