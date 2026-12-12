//! Induce a synchronous grammar from pairs (addressed spans, gold term DAG).
//! A fragment is the set of outgoing edges aligned to one semantic role, not
//! a contract or a whole-document label. Shared names are ports. An unseen
//! combination of fragments need never have shared a training document.
//! Learn the separating context only where a role has multiple expansions.
//! The linker below implements the typed operator language, not root cases.
use super::{
    circuit::Sort,
    terms::{Clause, Clock, Count, Effect, Id, Op, Plan, Population, Temporal, Term, Timing},
};
use crate::{quantity::numeral, source_text::PassageText};
use exact::{
    amount::{LegCombine as Fold, Rounding},
    num::{PosQ, Q},
    schema::SourceVersion,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

type Sites = BTreeMap<&'static str, Vec<PassageText>>;
type Fragment = BTreeSet<Vec<String>>;
type Context = BTreeSet<String>;
// Exclude metadata and literals from port adjacency. E.g. a word 'product'
// naming the fold kind is not a variable consumed by that fold.
fn ports(edge: &[String]) -> impl Iterator<Item = &str> {
    let inputs = match edge[1].as_str() {
        "amount" | "flag" | "count" | "keep" | "scalar" | "selected_at" | "domain" => &[][..],
        "fold" | "combine" => &edge[3..],
        "index" | "priority" | "upon" | "practicable" => &edge[2..3],
        _ => &edge[2..],
    };
    std::iter::once(&edge[0])
        .chain(inputs)
        .filter(|s| s.as_str() != "!")
        .map(String::as_str)
}
struct Expansion {
    edges: Fragment,
    // Features shared by all positive examples and absent from every
    // contrasting example (and vice versa). Never score product names.
    positive: Context,
    negative: Context,
}
pub(super) struct Grammar(BTreeMap<String, Vec<Expansion>>);
pub(super) const SCOPES: &str = include_str!("../../training/combination-scopes.jsonl");
pub(super) const GRAPHS: &str = include_str!("../../training/combination-graphs.jsonl");
impl Grammar {
    pub fn fit(mut labeled: BTreeMap<String, Context>) -> Result<Self, String> {
        let mut observations = BTreeMap::<String, BTreeMap<Fragment, Vec<Context>>>::new();
        let mut adjacent = BTreeMap::<String, Context>::new();
        for line in GRAPHS.lines().chain(SCOPES.lines()) {
            let row: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
            let context = labeled
                .remove(
                    row["sha256"]
                        .as_str()
                        .or_else(|| row["file"].as_str())
                        .ok_or("missing graph origin")?,
                )
                .ok_or("unsigned or repeated graph")?;
            let edges: Vec<Vec<String>> =
                serde_json::from_value(row["edges"].clone()).map_err(|e| e.to_string())?;
            let mut parts = BTreeMap::<String, Fragment>::new();
            for edge in edges {
                let [role, _, _, ..] = edge.as_slice() else {
                    return Err("missing graph binding".into());
                };
                if edge.len() < 4
                    && matches!(
                        edge[2].as_str(),
                        "fold" | "combine" | "index" | "priority" | "upon" | "practicable"
                    )
                {
                    return Err("missing annotated operand".into());
                }
                if !context.contains(role)
                    || !parts
                        .entry(role.clone())
                        .or_default()
                        .insert(edge[1..].to_vec())
                {
                    return Err(format!("unanchored or duplicate edge {edge:?}"));
                }
            }
            // Learn attachment only from the incident subgraph. A declared
            // precision, deadline, etc. that happens to identify one training
            // document cannot become a selector for an unrelated operand.
            let mut incidence = BTreeMap::<&str, Context>::new();
            for (role, fragment) in &parts {
                for e in fragment {
                    for name in ports(e) {
                        incidence.entry(name).or_default().insert(role.clone());
                    }
                }
            }
            for (role, fragment) in &parts {
                adjacent.entry(role.clone()).or_default().extend(
                    fragment
                        .iter()
                        .flat_map(|e| ports(e))
                        .flat_map(|n| &incidence[n])
                        .cloned(),
                );
                observations
                    .entry(role.clone())
                    .or_default()
                    .entry(fragment.clone())
                    .or_default()
                    .push(context.clone());
            }
        }
        if !labeled.is_empty() {
            return Err("training layer without graph".into());
        }
        let mut rules = BTreeMap::new();
        for (role, variants) in observations {
            let mut expansions = vec![];
            for (fragment, rows) in &variants {
                let others = variants
                    .iter()
                    .filter(|(e, _)| *e != fragment)
                    .flat_map(|(_, xs)| xs)
                    .collect::<Vec<_>>();
                let mut positive = Context::new();
                let mut negative = Context::new();
                if !others.is_empty() {
                    for key in &adjacent[&role] {
                        if rows.iter().all(|x| x.contains(key))
                            && others.iter().all(|x| !x.contains(key))
                        {
                            positive.insert(key.clone());
                        }
                        if rows.iter().all(|x| !x.contains(key))
                            && others.iter().all(|x| x.contains(key))
                        {
                            negative.insert(key.clone());
                        }
                    }
                    if positive.is_empty() && negative.is_empty() {
                        return Err(format!("nonseparable attachment at {role}"));
                    }
                }
                expansions.push(Expansion {
                    edges: fragment.clone(),
                    positive,
                    negative,
                });
            }
            rules.insert(role, expansions);
        }
        Ok(Self(rules))
    }
    fn instantiate<'a>(&'a self, sites: &Sites) -> Result<Vec<Binding<'a>>, String> {
        let mut edges = Vec::new();
        for (role, variants) in &self.0 {
            if !sites.contains_key(role.as_str()) {
                continue;
            }
            let mut compatible = variants.iter().filter(|v| {
                v.positive.iter().all(|s| sites.contains_key(s.as_str()))
                    && !v.negative.iter().any(|s| sites.contains_key(s.as_str()))
            });
            let Some(expansion) = compatible.next() else {
                return Err(format!("incomplete structural context for {role}"));
            };
            if compatible.next().is_some() {
                return Err(format!("competing expansions of {role}"));
            }
            for e in &expansion.edges {
                edges.push(Binding {
                    role,
                    name: &e[0],
                    op: &e[1],
                    args: e[2..].iter().map(String::as_str).collect(),
                });
            }
        }
        Ok(edges)
    }
}
struct Binding<'a> {
    role: &'a str,
    name: &'a str,
    op: &'a str,
    args: Vec<&'a str>,
}
#[derive(Clone, Copy)]
enum Operand {
    Value(Id),
    Count(Count, Id),
    Direction(bool),
    Rank(Id, bool, Count),
}
impl Operand {
    fn value(self) -> Result<Id, String> {
        match self {
            Self::Value(x) | Self::Count(_, x) => Ok(x),
            Self::Direction(_) | Self::Rank(..) => Err("expected expression".into()),
        }
    }
}
struct Linker<'a> {
    sites: &'a Sites,
    quantum: Option<&'a PosQ>,
    plan: Plan,
    nodes: BTreeMap<&'a str, &'a Binding<'a>>,
    values: BTreeMap<&'a str, Operand>,
    active: BTreeSet<&'a str>,
}
fn kind(name: &str) -> Result<Fold, String> {
    match name {
        "sum" => Ok(Fold::Sum),
        "product" => Ok(Fold::Product),
        "greatest" => Ok(Fold::Greatest),
        "least" => Ok(Fold::Least),
        _ => Err(format!("unknown reduction {name}")),
    }
}
fn count(name: &str) -> Result<Count, String> {
    match name {
        "arity" => Ok(Count::Arity),
        "misses" => Ok(Count::Misses),
        "retained" => Ok(Count::Retained),
        n => Ok(Count::Exact(n.parse().map_err(|_| "invalid cardinality")?)),
    }
}
impl<'a> Linker<'a> {
    fn cite(&self, role: &str) -> Result<PassageText, String> {
        self.sites
            .get(role)
            .and_then(|v| v.first())
            .cloned()
            .ok_or_else(|| format!("unbound role {role}"))
    }
    fn term(&mut self, role: &str, op: Op) -> Result<Id, String> {
        let id = self.plan.terms.len();
        self.plan.terms.push(Term {
            op,
            site: self.cite(role)?,
        });
        Ok(id)
    }
    fn get(&mut self, name: &'a str) -> Result<Id, String> {
        self.resolve(name)?.value()
    }
    fn resolve(&mut self, name: &'a str) -> Result<Operand, String> {
        if let Some(x) = self.values.get(name) {
            return Ok(*x);
        }
        if !self.active.insert(name) {
            return Err("cyclic induced operand graph".into());
        }
        let b = *self
            .nodes
            .get(name)
            .ok_or_else(|| format!("missing binding for {name}"))?;
        let role = b.role;
        let op = match (b.op, b.args.as_slice()) {
            ("identity", [x]) => {
                let v = self.resolve(x)?;
                return Ok(self.save(name, v));
            }
            ("selected", []) => Op::Selected,
            ("selected_at", [n]) => Op::SelectedAt(n.parse().map_err(|_| "invalid index")?),
            ("determined", []) => Op::Determined,
            ("index", [x, n]) => Op::Index(self.get(x)?, n.parse().map_err(|_| "invalid index")?),
            ("scalar", [s]) => Op::Scalar(numeral(s.as_bytes()).ok_or("invalid scalar")?),
            ("flag" | "amount", [fact]) => {
                self.plan
                    .facts
                    .insert(self.plan.terms.len(), fact.to_string());
                Op::External(if b.op == "flag" {
                    Sort::Flag
                } else {
                    Sort::Scalar
                })
            }
            ("count" | "keep", [c]) => {
                let n = count(c)?;
                let id = self.term(role, Op::Count(n))?;
                return Ok(self.save(name, Operand::Count(n, id)));
            }
            ("descending" | "ascending", []) => {
                return Ok(self.save(name, Operand::Direction(b.op == "descending")))
            }
            ("rank", [x, d, k]) => {
                let v = self.get(x)?;
                let (Operand::Direction(desc), Operand::Count(n, _)) =
                    (self.resolve(d)?, self.resolve(k)?)
                else {
                    return Err("untyped rank operands".into());
                };
                return Ok(self.save(name, Operand::Rank(v, desc, n)));
            }
            ("fold", [f, x]) => match self.resolve(x)? {
                Operand::Rank(input, descending, keep) => Op::RankFold {
                    kind: kind(f)?,
                    input,
                    descending,
                    keep,
                },
                v @ (Operand::Value(_) | Operand::Count(..) | Operand::Direction(_)) => {
                    Op::Fold(kind(f)?, v.value()?)
                }
            },
            ("every", [x]) => Op::Fold(Fold::Least, self.get(x)?),
            ("not", [x]) => Op::Not(self.get(x)?),
            ("le", [x, y]) => Op::Le(self.get(x)?, self.get(y)?),
            ("combine", [f, x, y]) => Op::Combine(kind(f)?, self.get(x)?, self.get(y)?),
            ("choose", [x, y, z]) => Op::Choose(self.get(x)?, self.get(y)?, self.get(z)?),
            ("div_or", [x, y, z]) => Op::DivOr(self.get(x)?, self.get(y)?, self.get(z)?),
            ("and" | "or" | "count_where", [x, y]) => {
                let (left, right) = (self.get(x)?, self.get(y)?);
                let constant = self.term(role, Op::Flag(b.op == "or"))?;
                let expr = if b.op == "or" {
                    Op::Choose(left, constant, right)
                } else {
                    Op::Choose(left, right, constant)
                };
                if b.op == "count_where" {
                    let occurred = self.term(role, expr)?;
                    let flag = self.term(role, Op::Indicator(occurred))?;
                    Op::Fold(Fold::Sum, flag)
                } else {
                    expr
                }
            }
            ("floor" | "ceil", [x]) => Op::Round(
                self.get(x)?,
                if b.op == "floor" {
                    Rounding::Down
                } else {
                    Rounding::Up
                },
                self.quantum.ok_or("missing precision")?.clone(),
            ),
            ("nearest", [x, y]) => {
                let (input, up) = (self.get(x)?, self.get(y)?);
                let q = self.quantum.ok_or("missing precision")?;
                let low = self.term(role, Op::Round(input, Rounding::Down, q.clone()))?;
                let high = self.term(role, Op::Round(input, Rounding::Up, q.clone()))?;
                let twice = self.term(role, Op::Combine(Fold::Sum, input, input))?;
                let sum = self.term(role, Op::Combine(Fold::Sum, low, high))?;
                let below = self.term(role, Op::Le(twice, sum))?;
                let above = self.term(role, Op::Le(sum, twice))?;
                let tie = self.term(role, Op::Choose(up, high, low))?;
                let lower = self.term(role, Op::Choose(above, tie, low))?;
                Op::Choose(below, lower, high)
            }
            _ => return Err(format!("invalid term {} at {role}", b.op)),
        };
        let i = self.term(role, op)?;
        Ok(self.save(name, Operand::Value(i)))
    }
    fn save(&mut self, name: &'a str, x: Operand) -> Operand {
        self.active.remove(name);
        self.values.insert(name, x);
        x
    }
}

impl Grammar {
    pub fn compose(
        &self,
        root: &SourceVersion,
        sites: &Sites,
        deadlines: &[Timing],
        dates: &[super::authority::Dated],
        quantum: Option<&PosQ>,
    ) -> Result<Plan, String> {
        let edges = self.instantiate(sites)?;
        let mut g = Linker {
            sites,
            quantum,
            nodes: BTreeMap::new(),
            values: BTreeMap::new(),
            active: BTreeSet::new(),
            plan: Plan {
                dates: dates.to_vec(),
                root: root.clone(),
                correction_cut: None,
                population: Population::General,
                terms: vec![],
                clauses: vec![],
                facts: BTreeMap::new(),
                eligibility: BTreeMap::new(),
                evidence: sites.values().flatten().cloned().collect(),
            },
        };
        let mut actions = BTreeMap::new();
        let mut names = BTreeSet::new();
        let mut annotations = Vec::new();
        let mut priority = BTreeMap::new();
        let mut times = BTreeMap::<&str, Vec<Timing>>::new();
        let mut balance = None;
        let mut domain = None;
        for b in &edges {
            if b.name == "!" {
                annotations.push(b);
                continue;
            }
            if !names.insert(b.name) {
                return Err(format!("competing definitions of {}", b.name));
            }
            if matches!(b.op, "pay" | "return" | "pending" | "review" | "void") {
                actions.insert(b.name, b);
                times.insert(b.name, Vec::new());
            } else {
                g.nodes.insert(b.name, b);
            }
        }
        for b in &annotations {
            let site = g.cite(b.role)?;
            match (b.op, b.args.as_slice()) {
                ("domain", [d]) if domain.is_none() => {
                    domain = Some(match *d {
                        "rank" => Population::ProperRank,
                        "pair" => Population::OrderedPair,
                        "vector" => Population::Every,
                        "general" => Population::General,
                        _ => return Err("invalid population".into()),
                    })
                }
                ("correct", [end]) => g.plan.correction_cut = Some((site, g.cite(end)?)),
                ("complement", []) if balance.is_none() => balance = Some(b.role),
                ("eligible", [key]) => {
                    let id = g.get(key)?;
                    if g.plan
                        .eligibility
                        .insert(super::terms::Qualification::Required(key.to_string()), id)
                        .is_some()
                    {
                        return Err("repeated qualification".into());
                    }
                }
                ("expose", [label, key]) => {
                    let id = g.get(key)?;
                    if g.plan
                        .eligibility
                        .insert(
                            super::terms::Qualification::Activation(label.to_string()),
                            id,
                        )
                        .is_some()
                    {
                        return Err("repeated activation".into());
                    }
                }
                ("cites", [anchor]) => {
                    g.cite(anchor)?;
                }
                ("requires", [key]) => {
                    g.get(key)?;
                }
                ("priority", [key, level]) if actions.contains_key(key) => {
                    if priority
                        .insert(
                            *key,
                            level.parse::<usize>().map_err(|_| "invalid priority")?,
                        )
                        .is_some()
                    {
                        return Err("competing priority levels".into());
                    }
                }
                ("overrides", [a, z]) if actions.contains_key(a) && actions.contains_key(z) => (),
                ("upon" | "practicable", [key, clock]) if actions.contains_key(key) => {
                    let to = match *clock {
                        "settlement" => Clock::Settlement,
                        "publication" => Clock::Publication,
                        "release" => Clock::Release,
                        _ => return Err("unknown effect clock".into()),
                    };
                    let relation = if b.op == "upon" {
                        Temporal::Upon
                    } else {
                        Temporal::AsPracticable
                    };
                    times
                        .get_mut(key)
                        .ok_or("missing timing target")?
                        .push(Timing {
                            site,
                            from: Clock::Determination,
                            to,
                            relation,
                        });
                }
                _ => return Err(format!("unbound {} at {}", b.op, b.role)),
            }
        }
        g.plan.population = domain.ok_or("no population binding")?;
        let mut pending = false;
        let mut payment = false;
        for (&key, b) in &actions {
            let role = b.role;
            let Some((guard, args)) = b.args.split_first() else {
                return Err("unguarded consequence".into());
            };
            let mut when = g.get(guard)?;
            let mut timing = times.remove(key).ok_or("missing timing scope")?;
            let effect = match (b.op, args) {
                ("pay", [x] | [x, _]) => {
                    let yes = g.get(x)?;
                    payment = true;
                    let no = if let Some(y) = args.get(1) {
                        Some(g.get(y)?)
                    } else if let Some(k) = balance {
                        let unit = g.term(k, Op::Scalar(Q::one()))?;
                        let neg = g.term(k, Op::Neg(yes))?;
                        Some(g.term(k, Op::Combine(Fold::Sum, unit, neg))?)
                    } else {
                        None
                    };
                    Effect::Pay { yes, no }
                }
                ("pending", []) => {
                    when = g.term(role, Op::Not(when))?;
                    pending = true;
                    Effect::RemainOpen
                }
                ("review", []) => Effect::Review,
                ("void", []) => Effect::Void,
                ("return", [x]) => Effect::Return {
                    consideration: g.get(x)?,
                },
                _ => return Err(format!("invalid consequence at {role}")),
            };
            let level = |name: &str| priority.get(name).copied();
            if matches!(effect, Effect::Pay { .. } | Effect::Return { .. })
                && level(key).is_none()
                && !timing.iter().any(|t| t.relation == Temporal::Upon)
            {
                timing.extend_from_slice(deadlines);
            }
            let mut overrides = Vec::new();
            for (i, &other) in actions.keys().enumerate() {
                if level(key) > level(other)
                    || annotations
                        .iter()
                        .any(|a| a.op == "overrides" && a.args == [key, other])
                {
                    overrides.push(i);
                }
            }
            g.plan.clauses.push(Clause {
                site: g.cite(role)?,
                when,
                effect,
                timing,
                overrides,
            });
        }
        if !pending || !payment || g.nodes.len() != g.values.len() {
            let unused = g
                .nodes
                .keys()
                .filter(|k| !g.values.contains_key(**k))
                .collect::<Vec<_>>();
            return Err(format!("incomplete graph: pending={pending} payment={payment} unused={unused:?} roles={:?}",sites.keys()));
        }
        Ok(g.plan)
    }
}
