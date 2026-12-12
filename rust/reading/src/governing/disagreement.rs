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
        if let Some((name, _)) = self
            .inputs
            .iter()
            .find(|(_, r)| matches!(r, Input::Structured))
        {
            if let Some(v) = world.get(name) {
                if !v.is_zero() && v != &Q::one() {
                    return Err("invalid declaration assignment".into());
                }
            } else {
                let mut alternative = self.clone();
                alternative.inputs.remove(name);
                let mut views = vec![];
                for value in [Q::zero(), Q::one()] {
                    let variant =
                        substitute(graph, &BTreeMap::from([(name.clone(), E::Const { value })]))?;
                    match alternative.project(&variant, world)? {
                        Effects::Disputed(d) => return Ok(Effects::Disputed(d)),
                        Effects::Identified(v) => views.push((variant, v)),
                    }
                }
                if views[0].1 == views[1].1 {
                    return Ok(Effects::Identified(views.remove(0).1));
                }
                let mut fixed = world.clone();
                for (k, r) in &alternative.inputs {
                    if matches!(r, Input::Boundary { .. }) {
                        fixed.entry(k.clone()).or_insert_with(Q::zero);
                    }
                }
                let proof = views[0]
                    .0
                    .separate(&views[1].0, &[], &fixed)?
                    .ok_or("declaration disagreement failed to replay")?;
                return Ok(Effects::Disputed(proof));
            }
        }
        if self.inputs.values().any(|r| matches!(r, Input::Coded)) {
            return self.tagged(graph, world).map(Effects::Identified);
        }
        let mut missing = vec![];
        for p in graph.ports() {
            let role = self.inputs.get(p).ok_or("uncited free coordinate")?;
            match (role, world.get(p)) {
                (Input::Boundary { .. }, None) => missing.push(p.to_owned()),
                (_, None) => return Err(format!("missing measurement {p}")),
                (Input::UnitAmount, Some(v)) if !v.is_positive() => {
                    return Err("nonpositive unit amount".into())
                }
                (Input::Boundary { .. } | Input::Qualifier { .. }, Some(v))
                    if !v.is_zero() && v != &Q::one() =>
                {
                    return Err("non-boolean condition".into())
                }
                _ => (),
            }
        }
        if missing.is_empty() {
            return graph.evaluate(world).map(Effects::Identified);
        }
        // Boundary incidence enters only positively (monotone lower/upper
        // membership). Compare simultaneous extremal completions, not independently
        // priced legs. Refuse this shortcut on any other kind of expression.
        if graph.requirements.len() != 1
            || graph.flows.len() != 1
            || graph.flows[0].when != graph.requirements[0].when
            || Statement::Value(graph.flows[0].amount.clone())
                .inputs()
                .iter()
                .any(|x| missing.iter().any(|k| k == x))
        {
            return Err("unresolved boundary outside a single implication".into());
        }
        fn monotone(e: &E, ports: &[String]) -> bool {
            match e {
                E::Input { .. } | E::Const { .. } => true,
                E::Least { a, b } | E::Greatest { a, b } => {
                    monotone(a, ports) && monotone(b, ports)
                }
                E::IfLe {
                    a,
                    b,
                    when_le,
                    otherwise,
                } => {
                    [a, b].iter().all(|x| {
                        Statement::Value((***x).clone())
                            .inputs()
                            .iter()
                            .all(|k| !ports.iter().any(|p| p == k))
                    }) && monotone(when_le, ports)
                        && monotone(otherwise, ports)
                }
                E::Add { .. }
                | E::Neg { .. }
                | E::Mul { .. }
                | E::DivOr { .. }
                | E::Round { .. } => false,
            }
        }
        if !monotone(&graph.flows[0].when, &missing) {
            return Err("non-monotone unresolved predicates".into());
        }
        let mut h = world.clone();
        for p in &missing {
            h.insert(p.clone(), Q::zero());
        }
        let left = graph.evaluate(&h)?;
        for p in &missing {
            h.insert(p.clone(), Q::one());
        }
        let right = graph.evaluate(&h)?;
        if left == right {
            return Ok(Effects::Identified(left));
        }
        let specialize = |value: Q| {
            substitute(
                graph,
                &missing
                    .iter()
                    .map(|p| {
                        (
                            p.clone(),
                            E::Const {
                                value: value.clone(),
                            },
                        )
                    })
                    .collect(),
            )
        };
        let proof = specialize(Q::zero())?
            .separate(&specialize(Q::one())?, &[], world)?
            .ok_or("failed to separate distinct activations")?;
        Ok(Effects::Disputed(proof))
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
