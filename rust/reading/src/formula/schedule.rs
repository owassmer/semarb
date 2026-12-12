//! Composition of cited consequences. A schedule is conditional on the
//! supplied scope, phase and bindings. Redemption value, cash at a review,
//! deferred amounts and delivery in kind are distinct projections.
use super::{cells, Bindings, Forest, Statement};
use crate::source_text::PassageText;
use exact::{amount::ScalarExpr as E, num::Q};
use std::collections::BTreeMap;

#[derive(Clone)]
pub struct Provision {
    pub expression: Statement,
    pub evidence: Vec<PassageText>,
}

impl Forest<'_> {
    pub fn provision(
        &self,
        i: usize,
        choices: &BTreeMap<usize, usize>,
    ) -> Result<Provision, String> {
        if !self.complete(i) {
            return Err("unconsumed consequence".into());
        }
        let (expression, evidence) = self.lower(i, choices)?;
        Ok(Provision {
            expression,
            evidence,
        })
    }
}

/// One event, not a product taxonomy. Multiple applicable clauses describing
/// the same payment agree or conflict; they are never added as extra cash.
#[derive(Default, Clone)]
pub struct Schedule {
    pub cases: Vec<Provision>,
    /// A separate event can make an entire group of inner cases applicable.
    /// This is not precedence: all competing applicable awards are retained.
    pub scopes: Vec<Provision>,
    pub exceptions: Vec<Provision>,
    pub definitions: Vec<Provision>,
    pub floors: Vec<Provision>,
    pub supplements: Vec<Provision>,
}

impl Schedule {
    pub fn link(&self) -> Result<Vec<Provision>, String> {
        if self.cases.is_empty() {
            return Err("no complete payment provisions".into());
        }
        let mut defs = BTreeMap::new();
        for provision in &self.definitions {
            let Statement::Definition(name, e) = &provision.expression else {
                return Err("expected a definition".into());
            };
            if defs
                .insert(name.clone(), e.clone())
                .is_some_and(|v| v != *e)
            {
                return Err(format!("competing definitions of {name}"));
            }
        }
        for (name, expr) in &defs {
            Statement::Definition(name.clone(), expr.clone()).resolve(&defs)?;
        }
        if self.scopes.is_empty() != self.exceptions.is_empty() {
            return Err("incomplete outer condition".into());
        }
        if let Some(scope) = self.scopes.first() {
            if self.scopes.iter().any(|p| p.expression != scope.expression) {
                return Err("separate outer scopes need explicit child attachment".into());
            }
        }
        let mut linked = Vec::new();
        for (scoped, p) in self
            .cases
            .iter()
            .map(|p| (true, p))
            .chain(self.exceptions.iter().map(|p| (false, p)))
        {
            let mut evidence = p.evidence.clone();
            let Statement::Award {
                mut when,
                mut amount,
            } = p.expression.clone()
            else {
                return Err("expected a guarded award".into());
            };
            if scoped {
                for scope in &self.scopes {
                    let Statement::Predicate(condition) = &scope.expression else {
                        return Err("expected a scope predicate".into());
                    };
                    evidence.extend_from_slice(&scope.evidence);
                    when = E::Least {
                        a: Box::new(condition.clone()),
                        b: Box::new(when),
                    };
                }
            }
            for floor in &self.floors {
                let Statement::Value(x) = &floor.expression else {
                    return Err("missing lower limit".into());
                };
                evidence.extend_from_slice(&floor.evidence);
                amount = E::Greatest {
                    a: Box::new(amount),
                    b: Box::new(x.clone()),
                };
            }
            // Count an equivalent repeated reference once. Different
            // obligations must be separate entries in the caller's ledger.
            let mut addition = None;
            for extra in &self.supplements {
                let Statement::Value(v) = &extra.expression else {
                    return Err("missing supplementary amount".into());
                };
                evidence.extend_from_slice(&extra.evidence);
                if addition.replace(v).is_some_and(|x| x != v) {
                    return Err("conflicting supplemental amounts".into());
                }
            }
            if let Some(v) = addition {
                amount = E::Add {
                    a: Box::new(amount),
                    b: Box::new(v.clone()),
                };
            }
            let expression = Statement::Award { when, amount }.resolve(&defs)?;
            for d in &self.definitions {
                evidence.extend_from_slice(&d.evidence);
            }
            linked.push(Provision {
                expression,
                evidence,
            });
        }
        Ok(linked)
    }
    /// A quoted amount and the same amount calculated from a rate are
    /// independent equality obligations. An observation may specialize the
    /// latter; it cannot override it, even in an inactive branch.
    pub fn check_bindings(&self, facts: &Bindings) -> Result<(), String> {
        let mut defs = BTreeMap::new();
        for p in &self.definitions {
            let Statement::Definition(name, e) = &p.expression else {
                return Err("expected a definition".into());
            };
            if defs
                .insert(name.clone(), e.clone())
                .is_some_and(|v| v != *e)
            {
                return Err(format!("competing definitions of {name}"));
            }
        }
        for (name, e) in &defs {
            let term = Statement::Value(e.clone()).resolve(&defs)?;
            if let Some(observed) = facts.get(name) {
                if term.evaluate(facts)?.as_ref() != Some(observed) {
                    return Err(format!("conflicting observation of {name}"));
                }
            }
        }
        Ok(())
    }
    /// Test the entire affine slice for coverage, not just the cells observed
    /// in illustrations. Keep the first distinguishing witness on failure.
    pub fn audit(&self, free: &str, facts: &Bindings) -> Result<Vec<cells::Witness>, String> {
        let terms = self
            .link()?
            .into_iter()
            .map(|p| p.expression)
            .collect::<Vec<_>>();
        self.check_bindings(facts)?;
        if self
            .definitions
            .iter()
            .any(|p| matches!(&p.expression,Statement::Definition(key,_) if key==free))
        {
            return Err("fixed coordinate".into());
        }
        cells::distinguish(&terms, free, facts)
    }
}

/// An observation reads the *prior* register file. Its effects and all
/// outgoing registers refer to that same state. The whole step succeeds or
/// none does; in particular a failed cash binding cannot erase a carry.
pub struct Transition {
    pub registers: BTreeMap<String, Provision>,
    pub outputs: BTreeMap<String, Provision>,
}
impl Transition {
    pub fn at(
        &self,
        prior: &Bindings,
        observation: &Bindings,
    ) -> Result<(Bindings, BTreeMap<String, Option<Q>>), String> {
        if !prior.keys().eq(self.registers.keys())
            || prior.keys().any(|k| observation.contains_key(k))
        {
            return Err("wrong or shadowed register scope".into());
        }
        let mut facts = prior.clone();
        facts.extend(observation.clone());
        let mut updates = Bindings::new();
        for (key, p) in &self.registers {
            let Statement::Value(_) = &p.expression else {
                return Err("expected a total next-state expression".into());
            };
            updates.insert(
                key.clone(),
                p.expression.evaluate(&facts)?.ok_or("no transition")?,
            );
        }
        let mut flows = BTreeMap::new();
        for (key, p) in &self.outputs {
            flows.insert(key.clone(), p.expression.evaluate(&facts)?);
        }
        Ok((updates, flows))
    }
}
