//! Exact image of any family of obligations under partial information.
//! Intersect all guards on one history. A path discovered on one claim
//! constrains *every* claim. There is no list of instrument classes, cut
//! points, source names or discretization of free amounts here.
use super::{
    expression::{constant, truth},
    graph::{and, different, not, or},
    separate::witness,
    Awards, Bindings, Graph, Statement, ValueExpr,
};
use exact::num::Q;

pub(crate) fn binary(x: &ValueExpr) -> ValueExpr {
    or(
        not(different(x, &truth(false))),
        not(different(x, &truth(true))),
    )
}

/// Remove only choices whose predicates have been established by the
/// current history. A dropped operand never becomes a numerical default.
/// The exact kernel evaluates every constant expression, including rounding.
fn reduce(mut expr: ValueExpr, world: &Bindings) -> Result<ValueExpr, String> {
    use exact::amount::ScalarExpr::*;
    fn child(x: &mut Box<ValueExpr>, h: &Bindings) -> Result<(), String> {
        let inner = std::mem::replace(x, Box::new(truth(false)));
        **x = reduce(*inner, h)?;
        Ok(())
    }
    match &mut expr {
        Const { .. } => return Ok(expr),
        Input { name } => {
            return Ok(match world.get(name) {
                Some(v) => constant(v.clone()),
                None => expr,
            })
        }
        Round { a, .. } | Neg { a } => child(a, world)?,
        Add { a, b } | Mul { a, b } | Least { a, b } | Greatest { a, b } => {
            child(a, world)?;
            child(b, world)?;
        }
        DivOr { a, b, otherwise } => {
            child(b, world)?;
            if let Const { value } = &**b {
                if value.is_zero() {
                    return reduce((**otherwise).clone(), world);
                }
                // A proven nonzero divisor makes its alternative unreachable.
                **otherwise = truth(false);
            } else {
                child(otherwise, world)?;
            }
            child(a, world)?;
        }
        IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            child(a, world)?;
            child(b, world)?;
            if let (Const { value: x }, Const { value: y }) = (&**a, &**b) {
                let chosen = if x.sub(y).is_positive() {
                    otherwise
                } else {
                    when_le
                };
                return reduce((**chosen).clone(), world);
            }
            child(when_le, world)?;
            child(otherwise, world)?;
            if when_le == otherwise {
                return Ok((**when_le).clone());
            }
        }
    }
    let term = Statement::Value(expr);
    if term.inputs().is_empty() {
        return Ok(constant(
            term.evaluate(&Bindings::new())?
                .ok_or("constant expression")?,
        ));
    }
    let Statement::Value(expr) = term else {
        unreachable!()
    };
    Ok(expr)
}
impl Graph {
    pub fn specialize(&self, world: &Bindings) -> Result<Self, String> {
        self.check_shape()?;
        let mut result = self.clone();
        for r in &mut result.requirements {
            r.when = reduce(r.when.clone(), world)?;
        }
        for f in &mut result.flows {
            f.when = reduce(f.when.clone(), world)?;
        }
        result.flows.retain(|f| f.when != truth(false));
        for f in &mut result.flows {
            f.amount = reduce(f.amount.clone(), world)?;
        }
        Ok(result)
    }
}
#[derive(Clone, PartialEq, Eq)]
pub struct Outcome {
    pub history: Bindings,
    pub awards: Vec<Awards>,
}
/// An exact guard region, including its boundary. A varying region is
/// represented intensionally, by the original expressions restricted to
/// these predicates. Two different images witness variation; they are not
/// the endpoints of an interval and must not be treated as a finite law.
pub struct Region {
    pub conditions: Vec<ValueExpr>,
    pub sample: Outcome,
    pub variation: Option<Outcome>,
}
fn output(graphs: &[&Graph], mut history: Bindings) -> Result<Outcome, String> {
    for g in graphs {
        g.fill(&mut history);
    }
    let awards = graphs
        .iter()
        .map(|g| g.evaluate(&history))
        .collect::<Result<_, _>>()?;
    Ok(Outcome { history, awards })
}
fn enabled(e: &ValueExpr, world: &Bindings) -> Result<bool, String> {
    let v = Statement::Predicate(e.clone())
        .evaluate(world)?
        .ok_or("absent predicate")?;
    if v.is_zero() {
        Ok(false)
    } else if v == Q::one() {
        Ok(true)
    } else {
        Err("not a predicate".into())
    }
}
/// A failed branch or visitor invalidates the enumeration. No prefix of
/// this stream is a certificate. Callers can stream arbitrarily wide images
/// without allocating the cross product of all local assignments.
pub fn regions(
    graphs: &[&Graph],
    support: &[ValueExpr],
    fixed: &Bindings,
    mut visit: impl FnMut(Region) -> Result<(), String>,
) -> Result<(), String> {
    if graphs.is_empty() {
        return Err("empty family of obligations".into());
    }
    let mut guards: Vec<&ValueExpr> = vec![];
    for g in graphs {
        if let Some(f) = g.audit(support, fixed)? {
            return Err(format!("unclosed obligation: {:?}", f.violation));
        }
        for f in &g.flows {
            if !guards.contains(&&f.when) {
                guards.push(&f.when);
            }
        }
    }
    let seed = witness(support, fixed)?.ok_or("empty history support")?;
    let mut pending = vec![(0, support.to_vec(), output(graphs, seed)?)];
    while let Some((start, mut path, sample)) = pending.pop() {
        // Split only when the opposite really has a feasible history. The
        // current witness discharges one branch at every subsequent split.
        for (i, &g) in guards.iter().enumerate().skip(start) {
            let on = enabled(g, &sample.history)?;
            if Statement::Predicate(g.clone())
                .inputs()
                .iter()
                .all(|n| fixed.contains_key(*n))
            {
                continue;
            }
            path.push(if on { not(g.clone()) } else { g.clone() });
            if let Some(other) = witness(&path, fixed)? {
                pending.push((i + 1, path.clone(), output(graphs, other)?));
            }
            path.pop();
            path.push(if on { g.clone() } else { not(g.clone()) });
        }
        let mut changed = truth(false);
        for (g, awards) in graphs.iter().zip(&sample.awards) {
            for f in &g.flows {
                if enabled(&f.when, &sample.history)? {
                    let q = awards.get(&f.key).ok_or("lost active obligation")?;
                    changed = or(changed, different(&f.amount, &constant(q.clone())));
                }
            }
        }
        path.push(changed);
        let variation = witness(&path, fixed)?
            .map(|h| output(graphs, h))
            .transpose()?;
        if variation
            .as_ref()
            .is_some_and(|v| v.awards == sample.awards)
        {
            return Err("spurious amount separation".into());
        }
        path.pop();
        visit(Region {
            conditions: path,
            sample,
            variation,
        })?;
    }
    Ok(())
}
/// Test a complete joint result for reachability. Match both inclusions
/// so a correct numeral cannot hide a missing asset or changed due date.
pub fn fiber(
    graphs: &[&Graph],
    target: &[Awards],
    support: &[ValueExpr],
    fixed: &Bindings,
) -> Result<Option<Outcome>, String> {
    if graphs.is_empty() || graphs.len() != target.len() {
        return Err("unaligned award vector".into());
    }
    let mut query = support.to_vec();
    for (g, awards) in graphs.iter().zip(target) {
        if let Some(f) = g.audit(support, fixed)? {
            return Err(format!("unclosed obligation: {:?}", f.violation));
        }
        query.extend(preimage(g, awards));
    }
    let Some(h) = witness(&query, fixed)? else {
        return Ok(None);
    };
    let result = output(graphs, h)?;
    if result.awards != target {
        return Err("inverse image failed exact replay".into());
    }
    Ok(Some(result))
}
fn preimage(g: &Graph, awards: &Awards) -> Vec<ValueExpr> {
    let mut query = vec![];
    for f in &g.flows {
        query.push(match awards.get(&f.key) {
            Some(q) => not(and(
                f.when.clone(),
                different(&f.amount, &constant(q.clone())),
            )),
            None => not(f.when.clone()),
        });
    }
    for k in awards.keys() {
        query.push(
            g.flows
                .iter()
                .filter(|f| &f.key == k)
                .fold(truth(false), |a, f| or(a, f.when.clone())),
        );
    }
    query
}

/// Inverse learning on source programs. The shared variables are *the
/// actual free ports*, e.g. a definition's scope, order, conversion or
/// dependency identity. Bind every observed input per lesson before
/// intersecting. Do not let two claims fit the same term differently.
#[derive(Clone, Default)]
pub struct VersionSpace {
    trials: std::collections::BTreeMap<Vec<u8>, Vec<ValueExpr>>,
}
impl VersionSpace {
    /// Each example is one complete observed family. Unobserved local
    /// coordinates must be explicitly shared or given unique identities.
    /// Identical receipts are idempotent. A contested receipt is revoked
    /// by its caller, never silently exchanged for a new training target.
    pub fn observe(
        &mut self,
        receipt: Vec<u8>,
        graphs: &[&Graph],
        target: &[Awards],
        support: &[ValueExpr],
        observed: &Bindings,
    ) -> Result<(), String> {
        if receipt.is_empty() || graphs.is_empty() || target.len() != graphs.len() {
            return Err("unaddressed or misaligned trial".into());
        }
        let defs = observed
            .iter()
            .map(|(name, q)| (name.clone(), constant(q.clone())))
            .collect();
        let mut tests = support.to_vec();
        for (g, awards) in graphs.iter().zip(target) {
            if let Some(f) = g.audit(support, observed)? {
                return Err(format!("unclosed obligation: {:?}", f.violation));
            }
            tests.extend(preimage(g, awards));
        }
        let tests = tests
            .into_iter()
            .map(|p| match Statement::Predicate(p).resolve(&defs)? {
                Statement::Predicate(v) => Ok(v),
                Statement::Definition(..) | Statement::Value(_) | Statement::Award { .. } => {
                    Err("changed evidence sort".to_string())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        if self.trials.get(&receipt).is_some_and(|old| *old != tests) {
            return Err("contested trial".into());
        }
        self.trials.insert(receipt, tests);
        Ok(())
    }
    pub fn is_empty(&self) -> bool {
        self.trials.is_empty()
    }
    pub fn revoke(&mut self, receipt: &[u8]) -> bool {
        self.trials.remove(receipt).is_some()
    }
    /// Separate two surviving readings of one shared history. Only the
    /// specified latent coordinates may differ. Operate on a renamed copy
    /// of the full system, not one clone per use or a product of marginals.
    pub fn challenge(
        &self,
        graphs: &[&Graph],
        support: &[ValueExpr],
        observed: &Bindings,
        latent: &std::collections::BTreeSet<String>,
    ) -> Result<Option<(Outcome, Outcome)>, String> {
        if graphs.is_empty() || latent.is_empty() || latent.iter().any(|k| observed.contains_key(k))
        {
            return Err("unbound family or overlapping observation and hypothesis".into());
        }
        let mut tests = self.constraints();
        tests.extend_from_slice(support);
        let mut used = observed
            .keys()
            .map(String::as_str)
            .collect::<std::collections::BTreeSet<_>>();
        for g in graphs {
            used.extend(g.ports());
            if let Some(f) = g.audit(&tests, observed)? {
                return Err(format!("unclosed obligation: {:?}", f.violation));
            }
        }
        for t in &tests {
            super::expression::names(t, &mut used);
        }
        let mut paired = std::collections::BTreeMap::new();
        for name in latent {
            if !used.contains(name.as_str()) {
                return Err("latent coordinate has no incidence".into());
            }
            let mut other = format!("\0{name}");
            while used.contains(other.as_str()) || paired.values().any(|x| x == &other) {
                other.insert(0, '\0');
            }
            paired.insert(name.clone(), other);
        }
        let defs = paired
            .iter()
            .map(|(key, name)| (key.clone(), ValueExpr::Input { name: name.clone() }))
            .collect::<std::collections::BTreeMap<_, _>>();
        let rename = |x: &ValueExpr| -> Result<ValueExpr, String> {
            let Statement::Value(v) = Statement::Value(x.clone()).resolve(&defs)? else {
                return Err("changed coordinate sort".into());
            };
            Ok(v)
        };
        let mut differs = truth(false);
        for g in graphs {
            let mut b = (*g).clone();
            for r in &mut b.requirements {
                r.when = rename(&r.when)?;
            }
            for f in &mut b.flows {
                f.when = rename(&f.when)?;
                f.amount = rename(&f.amount)?;
            }
            differs = or(differs, or(g.not_in(&b), b.not_in(g)));
        }
        let other = tests.iter().map(rename).collect::<Result<Vec<_>, _>>()?;
        tests.extend(other);
        tests.push(differs);
        let Some(mut left) = witness(&tests, observed)? else {
            return Ok(None);
        };
        let mut right = Bindings::new();
        for (key, name) in paired {
            if let Some(v) = left.remove(&name) {
                right.insert(key, v);
            }
        }
        let first = output(graphs, left)?;
        let mut alternate = first.history.clone();
        alternate.extend(right);
        let second = output(graphs, alternate)?;
        if first.awards == second.awards {
            return Err("joint distinction failed independent evaluation".into());
        }
        Ok(Some((first, second)))
    }
    pub fn constraints(&self) -> Vec<ValueExpr> {
        self.trials.values().flatten().cloned().collect()
    }
    /// Inconsistency is explicit, not an empty-support proof of profit.
    /// Shrinking leaves an inclusion-minimal set of mutually inconsistent
    /// observations, including non-pairwise conflicts.
    pub fn conflict(&self) -> Result<Option<Vec<Vec<u8>>>, String> {
        let mut set = self.clone();
        if witness(&set.constraints(), &Bindings::new())?.is_some() {
            return Ok(None);
        }
        for id in self.trials.keys() {
            let trial = set.trials.remove(id).expect("trial remains until tested");
            if witness(&set.constraints(), &Bindings::new())?.is_some() {
                set.trials.insert(id.clone(), trial);
            }
        }
        Ok(Some(set.trials.into_keys().collect()))
    }
    /// All remaining economic distinctions, not a vote or an arbitrary
    /// best parse. Never install these restrictions in hard support.
    pub fn predict(
        &self,
        graphs: &[&Graph],
        support: &[ValueExpr],
        observed: &Bindings,
        visit: impl FnMut(Region) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut tests = self.constraints();
        tests.extend_from_slice(support);
        regions(graphs, &tests, observed, visit)
    }
}
