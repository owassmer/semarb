//! Separate complete readings, then score them on independent evidence. A
//! model mistake is a counterexample, never permission to edit hard support.
use super::{Basis, Input};
use crate::formula::{Awards, Bindings, Difference, Graph, Statement, ValueExpr as E};
use exact::num::Q;
use std::collections::{BTreeMap, BTreeSet};

/// All occurrences of a named measurement change together, including
/// downstream guards, requirements and amounts. Useful for adjudicating
/// rival definitions and for specializing a nominal claim to a release.
pub fn substitute(graph: &Graph, defs: &BTreeMap<String, E>) -> Result<Graph, String> {
    let names = graph.ports();
    if defs.keys().any(|k| !names.contains(k.as_str())) {
        return Err("definition has no incidence".into());
    }
    let bind = |e: &E| match Statement::Value(e.clone()).resolve(defs)? {
        Statement::Value(x) => Ok(x),
        Statement::Award { .. } | Statement::Predicate(_) | Statement::Definition(..) => {
            Err("sort changed during binding".to_owned())
        }
    };
    let mut out = graph.clone();
    for r in &mut out.requirements {
        r.when = bind(&r.when)?;
    }
    for f in &mut out.flows {
        f.when = bind(&f.when)?;
        f.amount = bind(&f.amount)?;
    }
    Ok(out)
}

/// A sufficient assignment identifies the vector even if e.g. no authority
/// has fixed the convention at an endpoint that was never touched.
pub enum Effects {
    Identified(Awards),
    Disputed(Difference),
}
impl Basis {
    pub fn project(&self, graph: &Graph, world: &Bindings) -> Result<Effects, String> {
        if self.overrides.iter().any(|f| {
            Statement::Award {
                when: f.when.clone(),
                amount: f.amount.clone(),
            }
            .inputs()
            .iter()
            .any(|n| world.contains_key(*n))
        }) {
            if !self
                .overrides
                .iter()
                .all(|f| graph.flows.iter().any(|g| g.key == f.key))
            {
                return Err("foreign contingent payment".into());
            }
            if let Some(effects) = self.override_at(world)? {
                return Ok(Effects::Identified(effects));
            }
        }
        // The reporting-code switch may turn off a numeric operand, in
        // which case no numeric placeholder is a legitimate fact.
        if self.inputs.values().any(|r| matches!(r, Input::Coded)) {
            return self.tagged(graph, world).map(Effects::Identified);
        }
        let support = self.residual(graph, world)?;
        if support.is_empty() {
            return graph.evaluate(world).map(Effects::Identified);
        }
        let reduced = graph.specialize(world)?;
        let graph = &reduced;
        let support = self.residual(graph, world)?;
        if support.is_empty() {
            return graph.evaluate(world).map(Effects::Identified);
        }
        let mut outcomes = Vec::new();
        crate::formula::image::regions(&[graph], &support, world, |mut region| {
            if region.variation.is_some() {
                return Err("varying amount requires the joint image".into());
            }
            let amount = region.sample.awards.remove(0);
            if !outcomes.contains(&amount) {
                outcomes.push(amount);
            }
            Ok(())
        })?;
        match outcomes.len() {
            1 => Ok(Effects::Identified(outcomes.remove(0))),
            2 => {
                // Canonical presentation only: no label preference. Both
                // effects come from complete histories on exactly this cut.
                outcomes.sort_by_key(|a| a.len());
                let right = outcomes.pop().expect("second image");
                let left = outcomes.pop().expect("first image");
                Ok(Effects::Disputed(Difference {
                    history: world.clone(),
                    left,
                    right,
                }))
            }
            _ => Err("not a binary contrast; consume the full joint image".into()),
        }
    }
    /// The typed semantic switches are Boolean, not independent random
    /// variables. Keep their shared names, including arbitrarily many
    /// simultaneous ties. Missing facts must not become switch choices.
    pub fn residual(&self, graph: &Graph, world: &Bindings) -> Result<Vec<E>, String> {
        let mut constraints = vec![];
        for p in graph.ports() {
            let role = self.inputs.get(p).ok_or("uncited free coordinate")?;
            match (role, world.get(p)) {
                (Input::Boundary { .. } | Input::Structured, None) => {
                    let x = E::Input { name: p.into() };
                    constraints.push(crate::formula::image::binary(&x));
                }
                (_, None) => return Err(format!("missing measurement {p}")),
                (Input::UnitAmount, Some(q)) if !q.is_positive() => {
                    return Err("nonpositive unit amount".into())
                }
                (
                    Input::Boundary { .. }
                    | Input::Proposition
                    | Input::Structured
                    | Input::Qualifier { .. }
                    | Input::Coded,
                    Some(q),
                ) if !q.is_zero() && q != &Q::one() => return Err("non-boolean condition".into()),
                _ => (),
            }
        }
        Ok(constraints)
    }
    /// Complete simultaneous image of any number of separately compiled
    /// declarations. The same port is one variable everywhere, including
    /// repeated uses in requirements, guards, amounts and other programs.
    /// A coded report can rule out a numeric subexpression; specialize it
    /// before checking the remaining ports, not by inventing a value.
    pub fn joint(
        programs: &[(&Basis, &Graph)],
        world: &Bindings,
        learned: &crate::formula::image::VersionSpace,
        mut visit: impl FnMut(crate::formula::image::Region) -> Result<(), String>,
    ) -> Result<(), String> {
        use std::borrow::Cow;
        let mut specialized = Vec::with_capacity(programs.len());
        let mut constraints = vec![];
        let mut roles = BTreeMap::new();
        for &(basis, graph) in programs {
            let mut g = if basis
                .inputs
                .values()
                .any(|role| matches!(role, Input::Coded))
            {
                Cow::Owned(basis.specialize_report(graph, world)?)
            } else {
                Cow::Borrowed(graph)
            };
            if !basis.residual(&g, world)?.is_empty() {
                g = Cow::Owned(g.specialize(world)?);
            }
            for name in g.ports() {
                let role = basis
                    .inputs
                    .get(name)
                    .ok_or("unaddressed joint coordinate")?;
                if roles
                    .insert(name.to_string(), role)
                    .is_some_and(|r| r != role)
                {
                    return Err("incompatible shared coordinate roles".into());
                }
            }
            for term in basis.residual(&g, world)? {
                if !constraints.contains(&term) {
                    constraints.push(term);
                }
            }
            specialized.push(g);
        }
        let graphs = specialized.iter().map(|g| g.as_ref()).collect::<Vec<_>>();
        if graphs.is_empty() {
            return Err("empty joint family".into());
        }
        if constraints.is_empty() && learned.is_empty() {
            // Fully bound is the physical fast path, not a special case of
            // the contract language. The exact evaluator checks its guards.
            let awards = graphs
                .iter()
                .map(|g| g.evaluate(world))
                .collect::<Result<_, _>>()?;
            return visit(crate::formula::image::Region {
                conditions: vec![],
                sample: crate::formula::image::Outcome {
                    history: world.clone(),
                    awards,
                },
                variation: None,
            });
        }
        learned.predict(&graphs, &constraints, world, visit)
    }
    /// A declared pair, each member cited in this occurrence's scope. A third
    /// participant, missing opponent or alias collision blocks the subtraction.
    pub fn scores(&self, table: &BTreeMap<String, Q>) -> Result<Bindings, String> {
        if table.len() != 2 || table.keys().any(|k| k.is_empty()) {
            return Err("not a named pair".into());
        }
        let mut values = Bindings::new();
        for (k, role) in &self.inputs {
            if let Input::Participant {
                subject,
                opposite,
                scope,
            } = role
            {
                if !table.contains_key(subject)
                    || !table.keys().all(|name| {
                        let tokens = crate::align::tokens(scope);
                        tokens.iter().any(|t| {
                            let stop = t.span.start + name.len();
                            scope.get(t.span.start..stop) == Some(name.as_str())
                                && tokens.iter().any(|u| u.span.end == stop)
                        })
                    })
                {
                    return Err("score subjects outside declared scope".into());
                }
                let (_, v) = table
                    .iter()
                    .find(|(s, _)| (*s != subject) == *opposite)
                    .ok_or("unbound subject")?;
                values.insert(k.clone(), v.clone());
            }
        }
        if values.is_empty() {
            return Err("no named measurement".into());
        }
        Ok(values)
    }
}

/// Empirical version-space learning: only independent, fully labelled
/// separating histories vote. Each witness is scored once across the entire
/// panel, retaining ties and contradictions instead of multiplying labels.
#[derive(Default)]
pub struct Lessons {
    examples: BTreeMap<Vec<u8>, (Bindings, Awards)>,
}
#[derive(Default, Clone, PartialEq, Eq, Debug)]
pub struct Score {
    pub contradicted: BTreeSet<Vec<u8>>,
    pub distinguished: BTreeSet<Vec<u8>>,
}
impl Lessons {
    pub fn observe(
        &mut self,
        receipt: Vec<u8>,
        history: Bindings,
        label: Awards,
    ) -> Result<(), String> {
        if receipt.is_empty() {
            return Err("unaddressed lesson".into());
        }
        let pair = (history, label);
        if let Some(old) = self.examples.get(&receipt) {
            if old != &pair {
                return Err("competing labels for one receipt".into());
            }
            return Ok(());
        }
        self.examples.insert(receipt, pair);
        Ok(())
    }
    pub fn compare(
        &self,
        a: &Graph,
        b: &Graph,
        domain: &[E],
    ) -> Result<(Option<Difference>, [Score; 2]), String> {
        let witness = a.separate(b, domain, &Bindings::new())?;
        let mut scores = [Score::default(), Score::default()];
        for (id, (h, y)) in &self.examples {
            for d in domain {
                if Statement::Predicate(d.clone()).evaluate(h)? != Some(Q::one()) {
                    return Err("lesson outside supplied history support".into());
                }
            }
            let results = [a.evaluate(h)?, b.evaluate(h)?];
            if results[0] != results[1] && witness.is_none() {
                return Err("negative separation contradicted by observation".into());
            }
            for (i, x) in results.iter().enumerate() {
                if x != y {
                    scores[i].contradicted.insert(id.clone());
                }
                if x == y && results[0] != results[1] {
                    scores[i].distinguished.insert(id.clone());
                }
            }
        }
        Ok((witness, scores))
    }
}
