//! Exact execution-guided supervision bridge from observed outcomes to `GraphChoice`.
//!
//! Connects executable settlement graphs (`formula::Graph`) to the open-vocabulary
//! compositional learner (`semantic::model`):
//! 1. Evaluates every candidate interpretation in exact rational arithmetic (`Q`) against
//!    independent observed outcomes (recorded determinations, settled awards, or worked
//!    examples).
//! 2. Partitions candidates into compatible vs refuted, retaining the exact refuting
//!    history witness for every excluded candidate.
//! 3. Emits a non-vacuous, distinction-pruned `GraphChoice` whenever the observations
//!    eliminate at least one candidate while leaving at least one compatible — so gradients
//!    flow strictly to the semantic distinctions responsible for the economic difference.
//! 4. When multiple compatible candidates remain, derives an exact separating world history
//!    via `formula::Graph::separate` so active inquiry / corpus acquisition knows the exact
//!    question that distinguishes them.

use crate::formula::{Awards, Bindings, Difference, Program, ValueExpr};
use crate::semantic::graph::{GraphChoice, TypedEdge};

/// An independently observed world history and its realized exact rational award vector.
#[derive(Clone, PartialEq, Eq)]
pub struct ObservedHistory {
    pub facts: Bindings,
    pub expected: Awards,
}

/// One candidate structural interpretation pairing its open-vocabulary semantic edges
/// with the exact executable payoff graph lowered from them.
#[derive(Clone)]
pub struct CandidateInterpretation {
    pub edges: Vec<TypedEdge>,
    pub program: Program,
}

/// Exact outcome of checking one candidate interpretation against all supplied observations.
#[derive(Clone, PartialEq, Eq)]
pub enum ExecutionVerdict {
    Compatible,
    Refuted {
        history_index: usize,
        actual: Awards,
        expected: Awards,
    },
    Invalid(String),
}

/// Result of executing a candidate partition against independent observed outcomes.
pub struct ExecutionSupervision {
    pub verdicts: Vec<ExecutionVerdict>,
    /// `Some(choice)` when `0 < compatible < candidates`, pruned to distinguishing edges.
    /// `None` when every candidate matched every observation (vacuous — zero gradient).
    pub choice: Option<GraphChoice>,
    /// Exact separating world history between the first two remaining compatible programs,
    /// if more than one compatible program survives and they differ on `domain`.
    pub next_distinguishing_world: Option<Difference>,
}

/// Evaluate every candidate program on every independent observation in exact rational
/// arithmetic and derive a verified `GraphChoice` plus optional next separating history.
///
/// Fails closed if:
/// - fewer than two candidates or zero observations are supplied,
/// - any candidate program is structurally invalid or cannot be evaluated on an observation,
/// - zero candidates survive (surfaces a compiler/hypothesis-space defect rather than
///   silently producing corrupted training supervision).
pub fn derive_supervision(
    id: String,
    task: String,
    candidates: &[CandidateInterpretation],
    observations: &[ObservedHistory],
    domain: &[ValueExpr],
    fixed: &Bindings,
) -> Result<ExecutionSupervision, String> {
    // classified(wire_fact): a partition requires at least two candidates
    if candidates.len() < 2 {
        return Err("execution supervision requires at least two candidate interpretations".into());
    }
    if observations.is_empty() {
        return Err("execution supervision requires at least one observed history".into());
    }

    let mut verdicts = Vec::with_capacity(candidates.len());
    let mut compatible = Vec::with_capacity(candidates.len());
    let mut compatible_indices = Vec::new();

    for (cand_idx, cand) in candidates.iter().enumerate() {
        let mut verdict = ExecutionVerdict::Compatible;
        for (hist_idx, obs) in observations.iter().enumerate() {
            match cand.program.evaluate(&obs.facts) {
                Ok(actual) => {
                    if actual != obs.expected {
                        verdict = ExecutionVerdict::Refuted {
                            history_index: hist_idx,
                            actual,
                            expected: obs.expected.clone(),
                        };
                        break;
                    }
                }
                Err(reason) => {
                    verdict = ExecutionVerdict::Invalid(reason);
                    break;
                }
            }
        }
        let is_ok = matches!(verdict, ExecutionVerdict::Compatible);
        if is_ok {
            compatible_indices.push(cand_idx);
        }
        compatible.push(is_ok);
        verdicts.push(verdict);
    }

    if compatible_indices.is_empty() {
        return Err(format!(
            "all {} candidate interpretations refuted by observed outcomes",
            candidates.len()
        ));
    }

    // classified(wire_fact): pairwise separation requires at least two surviving candidates
    let next_distinguishing_world = if compatible_indices.len() >= 2 {
        let first = &candidates[compatible_indices[0]].program;
        let mut found = None;
        for &other_idx in &compatible_indices[1..] {
            if let Some(diff) = first.separate(&candidates[other_idx].program, domain, fixed)? {
                found = Some(diff);
                break;
            }
        }
        found
    } else {
        None
    };

    let choice = if compatible_indices.len() == candidates.len() {
        None
    } else {
        let raw = GraphChoice {
            id,
            task,
            alternatives: candidates.iter().map(|c| c.edges.clone()).collect(),
            compatible,
        };
        Some(raw.distinguishing()?)
    };

    Ok(ExecutionSupervision {
        verdicts,
        choice,
        next_distinguishing_world,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::calendar::Day;
    use crate::corpus::Document;
    use crate::formula::{Clock, Flow, FlowKey as Key, Graph, Requirement, ValueExpr};
    use crate::quantity::quantity;
    use crate::semantic::graph::{BindingTarget, ByteSpan};
    use crate::source_text::SourceText;
    use exact::amount::ScalarExpr as E;
    use exact::num::Q;
    use std::collections::BTreeMap;

    fn q(s: &str) -> Q {
        quantity(s).unwrap()
    }

    fn truth(b: bool) -> ValueExpr {
        E::Const {
            value: if b { Q::one() } else { Q::zero() },
        }
    }

    fn var(name: &str) -> ValueExpr {
        E::Input {
            name: name.to_owned(),
        }
    }

    fn le(a: ValueExpr, b: ValueExpr) -> ValueExpr {
        E::IfLe {
            a: Box::new(a),
            b: Box::new(b),
            when_le: Box::new(truth(true)),
            otherwise: Box::new(truth(false)),
        }
    }

    fn lt(a: ValueExpr, b: ValueExpr) -> ValueExpr {
        E::IfLe {
            a: Box::new(b),
            b: Box::new(a),
            when_le: Box::new(truth(false)),
            otherwise: Box::new(truth(true)),
        }
    }

    fn key() -> Key {
        Key {
            obligation: "settlement".into(),
            asset: (b"currency".to_vec(), b"USD".to_vec()),
            observation: Clock::Scheduled(Day::new(2026, 12, 15).unwrap()),
            due: Clock::Scheduled(Day::new(2026, 12, 16).unwrap()),
        }
    }

    fn program_with_guard(guard: ValueExpr) -> Graph {
        let doc = Document::field(
            b"rules",
            b"m1",
            b"If price >= 100 then pay 1".to_vec().into(),
        )
        .unwrap();
        let text = SourceText::read(&doc).unwrap();
        let evidence = vec![text.cite(1, 0..doc.bytes().len()).unwrap()];
        let one = E::Const { value: q("1") };
        let zero = E::Const { value: q("0") };
        let amount = E::IfLe {
            a: Box::new(guard),
            b: Box::new(truth(false)),
            when_le: Box::new(zero),
            otherwise: Box::new(one),
        };
        Graph {
            requirements: vec![Requirement {
                obligation: "settlement".into(),
                when: truth(true),
                evidence: evidence.clone(),
            }],
            flows: vec![Flow {
                key: key(),
                when: truth(true),
                amount,
                evidence,
            }],
        }
    }

    #[test]
    fn execution_bridge_refutes_wrong_boundary_prunes_shared_edges_and_separates_survivors() {
        let strike = E::Const { value: q("100") };
        let strike_hi = E::Const { value: q("105") };
        // Three candidate interpretations:
        // 0: price >= 100 (le(100, x))
        // 1: price > 100  (lt(100, x))
        // 2: price >= 105 (le(105, x))
        let common = TypedEdge {
            source_layer: "l1".into(),
            source_bytes: ByteSpan::new(0, 5).unwrap(),
            relation: "underlying".into(),
            target: BindingTarget::Descriptor("price".into()),
        };
        let mk = |rel: &str, desc: &str, g: ValueExpr| CandidateInterpretation {
            edges: vec![
                common.clone(),
                TypedEdge {
                    source_layer: "l1".into(),
                    source_bytes: ByteSpan::new(6, 12).unwrap(),
                    relation: rel.into(),
                    target: BindingTarget::Descriptor(desc.into()),
                },
            ],
            program: Program::new(program_with_guard(g)),
        };
        let candidates = vec![
            mk("rule", "gte_100", le(strike.clone(), var("x"))),
            mk("rule", "gt_100", lt(strike, var("x"))),
            mk("rule", "gte_105", le(strike_hi, var("x"))),
        ];

        // Observation 1: at x = 102, market pays 1 -> refutes gte_105 (pays 0), leaves gte_100 & gt_100 compatible!
        let mut obs1_facts = BTreeMap::new();
        obs1_facts.insert("x".into(), q("102"));
        let mut pays_one = Awards::new();
        pays_one.insert(key(), q("1"));
        let obs1 = ObservedHistory {
            facts: obs1_facts,
            expected: pays_one.clone(),
        };

        let sup1 = derive_supervision(
            "boundary-step-1".into(),
            "execution".into(),
            &candidates,
            std::slice::from_ref(&obs1),
            &[],
            &BTreeMap::new(),
        )
        .unwrap();
        assert!(sup1.verdicts[0] == ExecutionVerdict::Compatible);
        assert!(sup1.verdicts[1] == ExecutionVerdict::Compatible);
        assert!(matches!(
            sup1.verdicts[2],
            ExecutionVerdict::Refuted {
                history_index: 0,
                ..
            }
        ));
        let ch1 = sup1
            .choice
            .expect("non-vacuous choice after refuting gte_105");
        assert_eq!(ch1.compatible, vec![true, true, false]);
        // Shared "underlying" edge pruned; only the 1 distinguishing edge remains per alternative.
        assert!(ch1.alternatives.iter().all(|a| a.len() == 1));
        // Exact separating history between surviving gte_100 and gt_100 MUST be x = 100!
        let sep = sup1
            .next_distinguishing_world
            .expect("must separate gte_100 and gt_100");
        assert!(sep.history.get("x") == Some(&q("100")));
        assert!(sep.left != sep.right);

        // Observation 2: supply the separating boundary x = 100 paying 1 -> uniquely selects gte_100!
        let mut obs2_facts = BTreeMap::new();
        obs2_facts.insert("x".into(), q("100"));
        let obs2 = ObservedHistory {
            facts: obs2_facts,
            expected: pays_one,
        };
        let sup2 = derive_supervision(
            "boundary-step-2".into(),
            "execution".into(),
            &candidates,
            &[obs1, obs2],
            &[],
            &BTreeMap::new(),
        )
        .unwrap();
        let ch2 = sup2.choice.expect("uniquely narrowed choice");
        assert_eq!(ch2.compatible, vec![true, false, false]);
        assert!(sup2.next_distinguishing_world.is_none());

        // Adversarial control: observation contradicting ALL candidates fails closed.
        let mut bad_facts = BTreeMap::new();
        bad_facts.insert("x".into(), q("100"));
        let mut pays_two = Awards::new();
        pays_two.insert(key(), q("2"));
        assert!(derive_supervision(
            "impossible".into(),
            "execution".into(),
            &candidates,
            &[ObservedHistory {
                facts: bad_facts,
                expected: pays_two,
            }],
            &[],
            &BTreeMap::new(),
        )
        .is_err());
    }
}
