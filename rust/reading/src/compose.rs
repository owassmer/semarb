//! Exact Kleene 3-valued composition, Fréchet-LP marginal bounds, and non-convex credal choice
//! rules on arbitrary-precision `exact::num::Q` (`lean/S1/CompositionalFidelity.lean`,
//! `lean/S1/CredalComposition.lean`, `lean/SemArb/World/Judgment.lean`).

use std::fmt;

use dataset::num_util::{q_ge, q_gt, q_lt, q_to_ratio_string};
use exact::num::Q;

use crate::closure::ClosureResult;
use crate::passage::{Passage, PayloadStore, SourceBindingMap};
use crate::ReadingError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TextDisposition<A> {
    Settled(A),
    NotSettledByText { alternatives: Vec<A> },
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

#[derive(Clone, PartialEq, Eq)]
pub struct LeafJudgment<A> {
    pub question_id: String,
    pub outcomes: Vec<(TextDisposition<A>, Q)>,
    pub passages: Vec<Passage>,
    pub model_id: String,
    pub model_version: String,
    pub lineage_classes: Vec<String>,
}

impl<A: fmt::Debug> fmt::Debug for LeafJudgment<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let outs: Vec<(&TextDisposition<A>, String)> = self
            .outcomes
            .iter()
            .map(|(d, q)| (d, q_to_ratio_string(q)))
            .collect();
        f.debug_struct("LeafJudgment")
            .field("question_id", &self.question_id)
            .field("outcomes", &outs)
            .field("model_id", &self.model_id)
            .finish()
    }
}

impl<A> LeafJudgment<A> {
    pub fn new(
        question_id: impl Into<String>,
        outcomes: Vec<(TextDisposition<A>, Q)>,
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
        let q0 = Q::zero();
        let q1 = Q::one();
        let mut total = Q::zero();
        for (_, w) in &outcomes {
            if q_lt(w, &q0) || q_gt(w, &q1) {
                return Err(ReadingError::InvalidProbability {
                    detail: format!(
                        "leaf judgment outcome weight {} outside [0, 1]",
                        q_to_ratio_string(w)
                    ),
                });
            }
            total = total.add(w);
        }
        if total != q1 {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "leaf judgment weights sum to {}, expected 1",
                    q_to_ratio_string(&total)
                ),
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

#[derive(Clone, PartialEq, Eq)]
pub struct FrechetBracket {
    pub lo: Q,
    pub hi: Q,
    pub constraint_scope: String,
}

impl fmt::Debug for FrechetBracket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrechetBracket")
            .field("lo", &q_to_ratio_string(&self.lo))
            .field("hi", &q_to_ratio_string(&self.hi))
            .field("constraint_scope", &self.constraint_scope)
            .finish()
    }
}

pub fn frechet_and(
    marginals: &[Q],
    constraint_scope: impl Into<String>,
) -> Result<FrechetBracket, ReadingError> {
    if marginals.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "frechet_and requires at least one marginal".to_owned(),
        });
    }
    let q0 = Q::zero();
    let q1 = Q::one();
    let mut sum = Q::zero();
    let mut min_p = Q::one();
    for p in marginals {
        if q_lt(p, &q0) || q_gt(p, &q1) {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "marginal probability {} outside [0, 1]",
                    q_to_ratio_string(p)
                ),
            });
        }
        sum = sum.add(p);
        min_p = min_p.min(p);
    }
    let n_minus_1 = Q::from_u64(u64::try_from(marginals.len() - 1).expect("len fits u64"));
    let lo = sum.sub(&n_minus_1).max(&q0);
    Ok(FrechetBracket {
        lo,
        hi: min_p,
        constraint_scope: constraint_scope.into(),
    })
}

pub fn frechet_or(
    marginals: &[Q],
    constraint_scope: impl Into<String>,
) -> Result<FrechetBracket, ReadingError> {
    if marginals.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "frechet_or requires at least one marginal".to_owned(),
        });
    }
    let q0 = Q::zero();
    let q1 = Q::one();
    let mut sum = Q::zero();
    let mut max_p = Q::zero();
    for p in marginals {
        if q_lt(p, &q0) || q_gt(p, &q1) {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "marginal probability {} outside [0, 1]",
                    q_to_ratio_string(p)
                ),
            });
        }
        sum = sum.add(p);
        max_p = max_p.max(p);
    }
    Ok(FrechetBracket {
        lo: max_p,
        hi: sum.min(&q1),
        constraint_scope: constraint_scope.into(),
    })
}

#[derive(Clone, PartialEq, Eq)]
pub struct CashCompletionWorld {
    pub world_id: String,
    pub payout_vector: Vec<Q>,
    pub citing_passages: Vec<Passage>,
}

impl fmt::Debug for CashCompletionWorld {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let p: Vec<String> = self.payout_vector.iter().map(q_to_ratio_string).collect();
        f.debug_struct("CashCompletionWorld")
            .field("world_id", &self.world_id)
            .field("payout_vector", &p)
            .finish()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CashCompletionCorrespondence {
    pub claim_ids: Vec<String>,
    pub admissible_completions: Vec<CashCompletionWorld>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableBracketGrade {
    SuppliedTableOnly,
    PassageCitedTableOnly,
    ClosureVerifiedTableOnly,
}

#[derive(Clone, PartialEq, Eq)]
pub struct TablePayoffBracket {
    pub grade: TableBracketGrade,
    pub min_gross_payout: Q,
    pub max_gross_payout: Q,
    pub table_net_floor: Q,
    pub max_net_upside: Q,
    pub adversarial_witness_world_id: String,
}

impl fmt::Debug for TablePayoffBracket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TablePayoffBracket")
            .field("grade", &self.grade)
            .field(
                "min_gross_payout",
                &q_to_ratio_string(&self.min_gross_payout),
            )
            .field(
                "max_gross_payout",
                &q_to_ratio_string(&self.max_gross_payout),
            )
            .field("table_net_floor", &q_to_ratio_string(&self.table_net_floor))
            .field(
                "adversarial_witness_world_id",
                &self.adversarial_witness_world_id,
            )
            .finish()
    }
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

    pub fn evaluate_portfolio_bracket(
        &self,
        weights: &[Q],
        execution_cost: &Q,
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
        let mut min_pay: Option<(Q, &str)> = None;
        let mut max_pay: Option<Q> = None;
        for world in &self.admissible_completions {
            let mut dot = Q::zero();
            for (w, y) in weights.iter().zip(world.payout_vector.iter()) {
                dot = dot.add(&w.mul(y));
            }
            match &min_pay {
                None => min_pay = Some((dot.clone(), world.world_id.as_str())),
                Some((cur, _)) if q_lt(&dot, cur) => {
                    min_pay = Some((dot.clone(), world.world_id.as_str()));
                }
                Some(_) => {}
            }
            match &max_pay {
                None => max_pay = Some(dot),
                Some(cur) if q_gt(&dot, cur) => max_pay = Some(dot),
                Some(_) => {}
            }
        }
        let (min_gross_payout, witness_id) = min_pay.expect("inhabited Γ");
        let max_gross_payout = max_pay.expect("inhabited Γ");
        let table_net_floor = min_gross_payout.sub(execution_cost);
        let max_net_upside = max_gross_payout.sub(execution_cost);
        Ok(TablePayoffBracket {
            grade: TableBracketGrade::SuppliedTableOnly,
            min_gross_payout,
            max_gross_payout,
            table_net_floor,
            max_net_upside,
            adversarial_witness_world_id: witness_id.to_owned(),
        })
    }

    pub fn evaluate_provenance_backed_bracket(
        &self,
        weights: &[Q],
        execution_cost: &Q,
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

    pub fn evaluate_checked_provenance_bracket(
        &self,
        weights: &[Q],
        execution_cost: &Q,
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

#[derive(Clone, PartialEq, Eq)]
pub struct FiniteCredalFamily {
    laws: Vec<Vec<Q>>,
    state_count: usize,
}

impl FiniteCredalFamily {
    pub fn new(laws: Vec<Vec<Q>>) -> Result<Self, ReadingError> {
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
        let q0 = Q::zero();
        let q1 = Q::one();
        for (idx, law) in laws.iter().enumerate() {
            if law.len() != state_count {
                return Err(ReadingError::InvalidProbability {
                    detail: format!(
                        "credal law {idx} has length {}, expected {state_count}",
                        law.len()
                    ),
                });
            }
            let mut sum = Q::zero();
            for p in law {
                if q_lt(p, &q0) || q_gt(p, &q1) {
                    return Err(ReadingError::InvalidProbability {
                        detail: format!(
                            "credal law {idx} entry {} outside [0, 1]",
                            q_to_ratio_string(p)
                        ),
                    });
                }
                sum = sum.add(p);
            }
            if sum != q1 {
                return Err(ReadingError::InvalidProbability {
                    detail: format!(
                        "credal law {idx} sums to {}, expected 1",
                        q_to_ratio_string(&sum)
                    ),
                });
            }
        }
        Ok(FiniteCredalFamily { laws, state_count })
    }

    pub fn laws(&self) -> &[Vec<Q>] {
        &self.laws
    }

    pub fn state_count(&self) -> usize {
        self.state_count
    }

    pub fn expect(&self, law_idx: usize, payoff: &[Q]) -> Result<Q, ReadingError> {
        if payoff.len() != self.state_count {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "payoff length {} != state_count {}",
                    payoff.len(),
                    self.state_count
                ),
            });
        }
        let mut acc = Q::zero();
        for (p, y) in self.laws[law_idx].iter().zip(payoff.iter()) {
            acc = acc.add(&p.mul(y));
        }
        Ok(acc)
    }

    pub fn expectation_interval(&self, payoff: &[Q]) -> Result<(Q, Q), ReadingError> {
        let mut lo = self.expect(0, payoff)?;
        let mut hi = lo.clone();
        for idx in 1..self.laws.len() {
            let v = self.expect(idx, payoff)?;
            lo = lo.min(&v);
            hi = hi.max(&v);
        }
        Ok((lo, hi))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CredalChoiceSets {
    pub e_admissible: Vec<usize>,
    pub maximal: Vec<usize>,
    pub interval_undominated: Vec<usize>,
}

pub fn evaluate_credal_choices(
    family: &FiniteCredalFamily,
    actions: &[Vec<Q>],
) -> Result<CredalChoiceSets, ReadingError> {
    if actions.is_empty() {
        return Err(ReadingError::EmptyNonemptyWitness {
            detail: "action set cannot be empty".to_owned(),
        });
    }
    let m = family.laws().len();
    let n = actions.len();
    let mut table: Vec<Vec<Q>> = vec![vec![Q::zero(); m]; n];
    for (a, payoff) in actions.iter().enumerate() {
        for (l, cell) in table[a].iter_mut().enumerate() {
            *cell = family.expect(l, payoff)?;
        }
    }

    let mut e_admissible = Vec::new();
    for (a, row_a) in table.iter().enumerate() {
        let is_opt_somewhere = (0..m).any(|l| (0..n).all(|b| q_ge(&row_a[l], &table[b][l])));
        if is_opt_somewhere {
            e_admissible.push(a);
        }
    }

    let mut maximal = Vec::new();
    for (a, row_a) in table.iter().enumerate() {
        let strictly_dominated =
            (0..n).any(|b| b != a && (0..m).all(|l| q_gt(&table[b][l], &row_a[l])));
        if !strictly_dominated {
            maximal.push(a);
        }
    }

    let mut max_lower = table[0][0].clone();
    for v in &table[0][1..] {
        max_lower = max_lower.min(v);
    }
    let mut uppers = Vec::with_capacity(n);
    for row in &table {
        let mut lo = row[0].clone();
        let mut hi = row[0].clone();
        for v in &row[1..] {
            lo = lo.min(v);
            hi = hi.max(v);
        }
        max_lower = max_lower.max(&lo);
        uppers.push(hi);
    }
    let interval_undominated: Vec<usize> = uppers
        .iter()
        .enumerate()
        .filter_map(|(a, hi)| if q_ge(hi, &max_lower) { Some(a) } else { None })
        .collect();

    Ok(CredalChoiceSets {
        e_admissible,
        maximal,
        interval_undominated,
    })
}
