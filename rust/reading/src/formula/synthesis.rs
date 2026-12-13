//! Learn conditional payment programs from addressed sources and independent
//! executions, without requiring a successful parse or a gold expression.
//! Search belongs to the teacher. The student takes no outcomes and cannot
//! change hard support. The enclosing agreement supplies the output ports
//! (obligation, asset and clocks); examples do not establish legal scope.
use super::{
    expression::{apply, constant},
    Awards, Bindings, Flow, FlowKey, Graph, Requirement, Statement, ValueExpr,
};
use crate::{
    align::tokens,
    quantity::quantity,
    source_text::{PassageText, SourceText},
};
use exact::num::{Cmp, PosMag, Sign, Q};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
};
mod completion;
mod model;
pub use completion::{Completion, Inquiry};
mod search;
pub use model::{Chart, Model, Prediction, Training};

#[derive(Clone, PartialEq, Eq)]
struct Num(Q);
impl Ord for Num {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.0.compare(&other.0) {
            Cmp::Less => Ordering::Less,
            Cmp::Equal => Ordering::Equal,
            Cmp::Greater => Ordering::Greater,
        }
    }
}
impl PartialOrd for Num {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// All occurrences of a numerical value in one unit. The grounding retains
/// the addresses, not just the training feature representation.
#[derive(Clone)]
struct Field {
    value: Q,
    unit: String,
    sites: Vec<PassageText>,
    context: BTreeSet<String>,
}
/// A declaration, optionally assembled from multiple applicable layers.
/// Numeric values and publisher identities are excluded from the learner.
#[derive(Clone)]
pub struct Source {
    fields: Vec<Field>,
    context: BTreeSet<String>,
    evidence: Vec<PassageText>,
    identity: Vec<Vec<u8>>,
}
impl Source {
    pub fn read(layers: &[&SourceText<'_>]) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        let mut context = BTreeSet::new();
        let mut evidence = vec![];
        let mut identities = BTreeSet::new();
        let mut docs = layers.to_vec();
        docs.sort_by_key(|d| d.original().version().digest.bytes());
        for source in docs {
            if !identities.insert(source.original().version().digest.bytes().to_vec()) {
                continue;
            }
            for page in 1..=source.page_count() {
                let raw = source.page(page).ok_or("unaddressed layer")?;
                if raw.is_empty() {
                    continue;
                }
                evidence.push(source.cite(page, 0..raw.len()).map_err(|e| e.to_string())?);
                let mut offset = 0;
                for line in raw.split_inclusive('\n') {
                    let ts = tokens(line);
                    let words = ts
                        .iter()
                        .map(|t| {
                            if t.numeric {
                                "#".to_string()
                            } else {
                                line[t.span.clone()].to_lowercase()
                            }
                        })
                        .collect::<Vec<_>>();
                    let mut line_features = BTreeSet::new();
                    for n in 1..=3 {
                        for window in words.windows(n) {
                            line_features.insert(window.join(" "));
                        }
                    }
                    context.extend(line_features.iter().cloned());
                    for (i, t) in ts.iter().enumerate().filter(|(_, t)| t.numeric) {
                        let Some(mut value) = quantity(&line[t.span.clone()]) else {
                            continue;
                        };
                        let mut range = t.span.clone();
                        let unit = if words.get(i + 1).is_some_and(|s| s == "%") {
                            value = value.over(
                                Sign::Pos,
                                &exact::num::PosQ::whole(
                                    PosMag::from_u64(100).expect("positive scale"),
                                ),
                            );
                            range.end = ts[i + 1].span.end;
                            "%"
                        } else if i > 0 && words[i - 1] == "$" {
                            range.start = ts[i - 1].span.start;
                            "$"
                        } else {
                            ""
                        };
                        let f = fields
                            .entry((unit, Num(value.clone())))
                            .or_insert_with(|| Field {
                                unit: unit.into(),
                                value,
                                sites: vec![],
                                context: BTreeSet::new(),
                            });
                        f.sites.push(
                            source
                                .cite(page, offset + range.start..offset + range.end)
                                .map_err(|e| e.to_string())?,
                        );
                        f.context.extend(line_features.iter().cloned());
                        for (j, word) in words.iter().enumerate() {
                            if j != i {
                                f.context.insert(format!(
                                    "{}:{}:{}",
                                    if j < i { "L" } else { "R" },
                                    i.abs_diff(j),
                                    word
                                ));
                            }
                        }
                    }
                    offset += line.len();
                }
            }
        }
        if evidence.is_empty() {
            return Err("no cited source".into());
        }
        Ok(Self {
            fields: fields.into_values().collect(),
            context,
            evidence,
            identity: identities.into_iter().collect(),
        })
    }
    pub fn layer_digests(&self) -> &[Vec<u8>] {
        &self.identity
    }
    pub fn field_count(&self) -> usize {
        self.fields.len()
    }
}

/// No column of an award panel is a marginal vote. Absent means that
/// obligation is inactive; an active zero is a separate label.
#[derive(Clone, PartialEq, Eq)]
pub struct Trial {
    pub history: Bindings,
    pub awards: Awards,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Term(String, Vec<Term>);
impl Term {
    fn atom(name: &str) -> Self {
        Self(name.into(), vec![])
    }
    fn literal(i: usize) -> Self {
        Self::atom(&format!("arg:{i}"))
    }
    fn input(name: &str) -> Self {
        Self::atom(&format!("input:{name}"))
    }
    fn unary(op: &str, a: &Self) -> Self {
        Self(op.into(), vec![a.clone()])
    }
    fn binary(op: &str, a: &Self, b: &Self) -> Self {
        Self(op.into(), vec![a.clone(), b.clone()])
    }
    fn nodes(&self) -> usize {
        1 + self.1.iter().map(Self::nodes).sum::<usize>()
    }
    fn emit(&self, ops: &mut Vec<String>, slots: &mut Vec<usize>) {
        for c in &self.1 {
            c.emit(ops, slots)
        }
        if let Some(("arg", raw)) = self.0.split_once(':') {
            let i = raw.parse::<usize>().expect("generated operand");
            if !slots.contains(&i) {
                slots.push(i);
            }
            ops.push(format!(
                "arg:{}",
                slots.iter().position(|x| *x == i).expect("registered")
            ));
        } else {
            ops.push(self.0.clone())
        }
    }
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Recipe {
    // Each class is one joint law over a specific semantic output
    // inventory. Position or arity alone cannot transfer a payment.
    ports: Vec<String>,
    ops: Vec<Vec<String>>,
    units: Vec<String>,
}
fn port_types(keys: &[FlowKey]) -> Vec<String> {
    let clock = |x: &super::Clock| match x {
        super::Clock::Scheduled(_) => serde_json::json!(["scheduled"]),
        super::Clock::Event(name) => serde_json::json!(["event", name]),
    };
    keys.iter()
        .map(|k| {
            serde_json::json!([k.obligation, k.asset, clock(&k.observation), clock(&k.due)])
                .to_string()
        })
        .collect()
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Bound {
    recipe: Recipe,
    slots: Vec<usize>,
}
impl Bound {
    fn compile(source: &Source, terms: &[Term], keys: &[FlowKey]) -> Self {
        let mut slots = vec![];
        let ops = terms
            .iter()
            .map(|t| {
                let mut row = vec![];
                t.emit(&mut row, &mut slots);
                row
            })
            .collect();
        let units = slots
            .iter()
            .map(|&i| source.fields[i].unit.clone())
            .collect();
        Self {
            recipe: Recipe {
                ports: port_types(keys),
                ops,
                units,
            },
            slots,
        }
    }
    fn lower(&self, source: &Source, keys: &[FlowKey]) -> Result<Graph, String> {
        if keys.len() != self.recipe.ops.len() || self.slots.len() != self.recipe.units.len() {
            return Err("misaligned output or field inventory".into());
        }
        let mut g = Graph {
            requirements: vec![],
            flows: vec![],
        };
        for (key, row) in keys.iter().zip(&self.recipe.ops) {
            let mut args = vec![];
            let mut code = vec![];
            let mut evidence = vec![];
            for op in row {
                if let Some(("arg", raw)) = op.split_once(':') {
                    let j = raw.parse::<usize>().map_err(|_| "invalid argument")?;
                    let i = *self.slots.get(j).ok_or("unknown slot")?;
                    let f = source.fields.get(i).ok_or("foreign field")?;
                    if f.unit != self.recipe.units[j] {
                        return Err("wrong field dimension".into());
                    }
                    code.push(format!("arg:{}", args.len()));
                    args.push(Statement::Value(constant(f.value.clone())));
                    for site in &f.sites {
                        if !evidence.contains(site) {
                            evidence.push(site.clone())
                        }
                    }
                } else {
                    code.push(op.clone())
                }
            }
            let Statement::Award { when, amount } = apply(&code, &args)? else {
                return Err("non-award result".into());
            };
            if evidence.is_empty() {
                evidence.clone_from(&source.evidence)
            }
            g.requirements.push(Requirement {
                obligation: key.obligation.clone(),
                when: when.clone(),
                evidence: source.evidence.clone(),
            });
            g.flows.push(Flow {
                key: key.clone(),
                when,
                amount,
                evidence,
            });
        }
        g.check_shape()?;
        Ok(g)
    }
}
/// The teacher's minimum-cost version space. A unique description under a
/// search language is not a proof of uniqueness under the contract.
pub struct Solutions {
    programs: Vec<Bound>,
    pub graphs: Vec<Graph>,
}
impl Solutions {
    pub fn synthesize(source: &Source, keys: &[FlowKey], trials: &[Trial]) -> Result<Self, String> {
        if trials.is_empty()
            || keys.is_empty()
            || trials
                .iter()
                .any(|t| t.awards.keys().any(|k| !keys.contains(k)))
        {
            return Err("missing or foreign execution labels".into());
        }
        let mut keys = keys.to_vec();
        keys.sort();
        let keys = keys.as_slice();
        let choices = search::solve(source, keys, trials)?;
        let programs = choices
            .iter()
            .map(|v| Bound::compile(source, v, keys))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let graphs = programs
            .iter()
            .map(|p| p.lower(source, keys))
            .collect::<Result<Vec<_>, _>>()?;
        for g in &graphs {
            for t in trials {
                if g.evaluate(&t.history)? != t.awards {
                    return Err("synthesis failed exact joint replay".into());
                }
            }
        }
        Ok(Self { programs, graphs })
    }
    pub fn challenge(
        &self,
        support: &[ValueExpr],
        fixed: &Bindings,
        utility: impl Fn(&Awards, &Awards) -> Q,
    ) -> Result<Option<Challenge>, String> {
        challenge(&self.graphs, support, fixed, utility)
    }
}

/// An inquiry, not a training target. The caller values each difference
/// on the very same history. No cash or eligibility enters the student.
pub struct Challenge {
    pub history: Bindings,
    pub effects: Vec<Awards>,
    pub value: Q,
    /// Distinct observable vectors, not a count of syntactic derivations.
    pub separated: usize,
}
pub fn challenge(
    graphs: &[Graph],
    support: &[ValueExpr],
    fixed: &Bindings,
    utility: impl Fn(&Awards, &Awards) -> Q,
) -> Result<Option<Challenge>, String> {
    rank_questions(graphs, support, fixed, |_, effects| {
        let mut unique: Vec<&Awards> = Vec::new();
        let mut value = Q::zero();
        for a in effects {
            if unique.contains(&a) {
                continue;
            }
            for &b in &unique {
                value = value.max(&utility(a, b)).max(&utility(b, a));
            }
            unique.push(a);
        }
        Ok(value)
    })
}
/// Rank feasible distinguishing histories by the consuming caller's value
/// of the whole experiment (including acquisition and delayed execution),
/// not by a product of independent semantic probabilities. Each alternative
/// remains in caller order for correspondence with its external joint law.
/// This compares the witnesses generated; it is not a supremum over prices.
pub fn rank_questions(
    graphs: &[Graph],
    support: &[ValueExpr],
    fixed: &Bindings,
    mut score: impl FnMut(&Bindings, &[Awards]) -> Result<Q, String>,
) -> Result<Option<Challenge>, String> {
    if graphs.is_empty() {
        return Err("empty query population".into());
    }
    if !support.is_empty() && super::separate::witness(support, fixed)?.is_none() {
        return Err("infeasible question domain".into());
    }
    let mut best: Option<Challenge> = None;
    let mut consider = |mut history: Bindings| -> Result<(), String> {
        for x in graphs {
            x.fill(&mut history)
        }
        let effects = graphs
            .iter()
            .map(|g| g.evaluate(&history))
            .collect::<Result<Vec<_>, _>>()?;
        let mut groups = vec![];
        for a in &effects {
            if !groups.contains(&a) {
                groups.push(a)
            }
        }
        if groups.len() < 2 {
            return Ok(());
        }
        let separated = groups.len();
        let value = score(&history, &effects)?;
        if best.as_ref().is_none_or(|old| {
            value.compare(&old.value) == Cmp::Greater
                || value == old.value && separated > old.separated
        }) {
            best = Some(Challenge {
                history,
                effects,
                value,
                separated,
            })
        }
        Ok(())
    };
    // One common refinement of all affine breakpoints including singleton
    // ties. Do not solve the same inequalities once per pair of parses.
    let mut probes = support
        .iter()
        .cloned()
        .map(Statement::Predicate)
        .collect::<Vec<_>>();
    for g in graphs {
        for f in &g.flows {
            probes.push(Statement::Award {
                when: f.when.clone(),
                amount: f.amount.clone(),
            });
        }
        for r in &g.requirements {
            probes.push(Statement::Predicate(r.when.clone()));
        }
    }
    let ports = probes
        .iter()
        .flat_map(Statement::inputs)
        .filter(|k| !fixed.contains_key(*k))
        .collect::<BTreeSet<_>>();
    if ports.len() == 1 {
        let port = *ports.first().expect("one port");
        for cell in super::cells::distinguish(&probes, port, fixed)? {
            if cell.outcomes[..support.len()]
                .iter()
                .all(|v| v.as_ref() == Some(&Q::one()))
            {
                let mut h = fixed.clone();
                h.insert(port.to_owned(), cell.input);
                consider(h)?;
            }
        }
    } else {
        for (i, g) in graphs.iter().enumerate() {
            for h in &graphs[..i] {
                if let Some(w) = g.separate(h, support, fixed)? {
                    consider(w.history)?;
                }
            }
        }
    }
    Ok(best)
}
