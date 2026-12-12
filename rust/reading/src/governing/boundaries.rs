//! A boundary comes from the governing definition of the operator, not
//! a settlement outcome. Definitions of a *date* range are not measures.
use super::{disagreement::substitute, Basis, Input, Meaning};
use crate::{
    corpus::{Closure, Document, Rulebook},
    formula::{Bindings, Flow, Grammar, Graph, Statement, ValueExpr},
    source_text::{PassageText, SourceText},
};
use exact::{num::Q, schema::ParamValue};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};
#[derive(Clone)]
pub(crate) struct BoundaryRule {
    included: Option<[bool; 2]>,
    provision: Option<Statement>,
    evidence: Vec<PassageText>,
}
fn extract(doc: &Document) -> Result<Vec<BoundaryRule>, String> {
    static GRAMMAR: OnceLock<Grammar> = OnceLock::new();
    let grammar = GRAMMAR.get_or_init(|| {
        Grammar::fit(concat!(
            include_str!("../../training/extent.jsonl"),
            include_str!("../../training/contingencies.jsonl")
        ))
        .expect("operator definitions")
    });
    let src = SourceText::read(doc).map_err(|e| e.to_string())?;
    let mut rules = vec![];
    for page in 1..=src.page_count() {
        let forest = grammar.read(&src, page)?;
        for root in forest.maximal("inclusion") {
            let mut evidence = vec![forest.cite(root)?];
            let mut included = [false; 2];
            let scope = forest.span(root);
            for (i, role) in ["lower-bound", "upper-bound"].into_iter().enumerate() {
                let mut sites = forest.matches(role).filter(|&id| {
                    let p = forest.span(id);
                    scope.start <= p.start && p.end <= scope.end
                });
                let id = sites.next().ok_or("incomplete interval definition")?;
                if sites.next().is_some() {
                    return Err("competing interval attachment".into());
                }
                let (term, sites) = forest.lower(id, &BTreeMap::new())?;
                let value = term.evaluate(&Bindings::new())?.ok_or("missing boundary")?;
                if value != Q::one() && !value.is_zero() {
                    return Err("non-boolean inclusion".into());
                }
                included[i] = !value.is_zero();
                evidence.extend(sites);
            }
            rules.push(BoundaryRule {
                included: Some(included),
                evidence,
                provision: None,
            });
        }
        for kind in ["conversion", "contingency"] {
            for i in forest.maximal(kind) {
                let (term, evidence) = forest.lower(i, &BTreeMap::new())?;
                rules.push(BoundaryRule {
                    included: None,
                    evidence,
                    provision: Some(term),
                });
            }
        }
    }
    Ok(rules)
}
impl Meaning {
    pub(super) fn govern(
        &mut self,
        book: &Rulebook<'_>,
        scope: &Closure<'_>,
    ) -> Result<(), String> {
        if self.basis.series.is_none()
            && !self
                .basis
                .inputs
                .values()
                .any(|i| matches!(i, Input::Boundary { .. }))
        {
            return Ok(());
        }
        let mut rules = vec![];
        for p in &book.listing.params {
            let ParamValue::Source { source } = &p.value else {
                continue;
            };
            if p.quantity.id().code() != b"contract_terms_url" {
                continue;
            }
            for doc in scope
                .documents
                .iter()
                .filter(|d| &d.version().source == source)
            {
                if !scope.served.iter().any(|s| s.version == *doc.version()) {
                    continue;
                }
                let definitions = doc
                    .boundaries
                    .get_or_init(|| extract(doc))
                    .as_ref()
                    .map_err(Clone::clone)?;
                rules.extend(definitions);
            }
        }
        let mut defs = BTreeMap::new();
        for (key, role) in &self.basis.inputs {
            if let Input::Boundary { lower } = role {
                let answers: BTreeSet<_> = rules
                    .iter()
                    .filter_map(|r: &&BoundaryRule| r.included.map(|x| x[usize::from(!*lower)]))
                    .collect();
                if answers.len() == 1 {
                    defs.insert(
                        key.clone(),
                        ValueExpr::Const {
                            value: if answers.contains(&true) {
                                Q::one()
                            } else {
                                Q::zero()
                            },
                        },
                    );
                }
            }
        }
        if !defs.is_empty() {
            self.graph = substitute(&self.graph, &defs)?;
            self.basis.inputs.retain(|k, _| !defs.contains_key(k));
        }
        for rule in rules {
            if let Some(term) = &rule.provision {
                match term {
                    Statement::Definition(code, ValueExpr::Const { value }) => {
                        if self
                            .basis
                            .conversions
                            .insert(code.clone(), value.clone())
                            .is_some_and(|v| v != *value)
                        {
                            return Err("inconsistent reporting-code definitions".into());
                        }
                    }
                    Statement::Award { .. } => {
                        let [f] = self.graph.flows.as_slice() else {
                            return Err("unbound scope of contingent payment".into());
                        };
                        let names = term
                            .inputs()
                            .into_iter()
                            .map(|p| {
                                (
                                    p.to_owned(),
                                    ValueExpr::Input {
                                        name: serde_json::json!([f.key.obligation, p]).to_string(),
                                    },
                                )
                            })
                            .collect();
                        let Statement::Award { when, amount } = term.resolve(&names)? else {
                            return Err("invalid override".into());
                        };
                        self.basis.overrides.push(Flow {
                            key: f.key.clone(),
                            when,
                            amount,
                            evidence: rule.evidence.clone(),
                        });
                    }
                    Statement::Definition(..) | Statement::Predicate(_) | Statement::Value(_) => {
                        return Err("unconsumed governing definition".into())
                    }
                }
            }
            for flow in &mut self.graph.flows {
                flow.evidence.extend_from_slice(&rule.evidence);
            }
            for r in &mut self.graph.requirements {
                r.evidence.extend_from_slice(&rule.evidence);
            }
        }
        Ok(())
    }
}
impl Basis {
    /// A missing measurement is not evidence that the review condition
    /// holds. The caller must establish every guard. Only an active branch
    /// needs a determined amount. An untriggered alternative pays nothing
    /// here and leaves the ordinary observation necessary.
    pub(super) fn override_at(
        &self,
        world: &Bindings,
    ) -> Result<Option<crate::formula::Awards>, String> {
        let mut paid = crate::formula::Awards::new();
        for f in &self.overrides {
            let guard = Statement::Predicate(f.when.clone());
            for name in guard.inputs() {
                let value = world.get(name).ok_or("unbound contingency")?;
                if !value.is_zero() && value != &Q::one() {
                    return Err("non-boolean review condition".into());
                }
            }
            if guard.evaluate(world)? == Some(Q::one()) {
                let value = Statement::Value(f.amount.clone())
                    .evaluate(world)?
                    .ok_or("unbound determination")?;
                if paid
                    .insert(f.key.clone(), value.clone())
                    .is_some_and(|old| old != value)
                {
                    return Err("conflicting determinations".into());
                }
            }
        }
        Ok((!paid.is_empty()).then_some(paid))
    }
    /// Lift an ordinary conditional effect to the joint history of the
    /// cited overrides. An override has priority over the ordinary clause,
    /// not over a rival override. Simultaneous unequal awards are conflicts.
    pub fn with_overrides(&self, ordinary: &Graph) -> Result<Graph, String> {
        let mut result = ordinary.clone();
        if self.overrides.is_empty() {
            return Ok(result);
        }
        let [r] = result.requirements.as_mut_slice() else {
            return Err("ambiguous scope of override".into());
        };
        let mut any = ValueExpr::Const { value: Q::zero() };
        for f in &self.overrides {
            if !ordinary.flows.iter().any(|g| g.key == f.key) {
                return Err("foreign contingent payment".into());
            }
            any = ValueExpr::Greatest {
                a: Box::new(any),
                b: Box::new(f.when.clone()),
            };
            r.evidence.extend_from_slice(&f.evidence);
        }
        r.when = ValueExpr::Greatest {
            a: Box::new(r.when.clone()),
            b: Box::new(any.clone()),
        };
        for f in &mut result.flows {
            f.when = crate::clause::Order::AtMost.select(
                any.clone(),
                ValueExpr::Const { value: Q::zero() },
                f.when.clone(),
                ValueExpr::Const { value: Q::zero() },
            );
        }
        result.flows.extend_from_slice(&self.overrides);
        result.check_shape()?;
        Ok(result)
    }
}
