//! Clause-local, conditional programs. A resolution guarded by a condition is an implication,
//! not its converse. The false branch does not say which alternative the venue must pay.
//! The evidence chart remains the reader output; a graph decoded against the learned null is
//! a testable hypothesis, never a constraint on the venue's admissible worlds.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use exact::amount::{Expr as Aggregate, Inputs, LegCombine, Rounding, ScalarExpr, Scoped};
use exact::decimal::{self, Exponents};
use exact::num::{Cmp, PosMag, PosQ, Q};

use crate::clause::Order;
use crate::induction::{Chart, Parser, Role};
use crate::source_text::{PassageText, SourceText};

pub mod forest;
pub mod ordering;
pub(crate) mod terminal;
#[cfg(test)]
mod tests;

/// An address is scoped to its clause's version and layer. Indexes are local references, not
/// invented coordinate names. Repeated references to the same anchor share a single input.
#[derive(PartialEq, Eq)]
pub struct Operand {
    pub cite: PassageText,
    pub kind: Kind,
}

#[derive(PartialEq, Eq)]
pub enum Kind {
    Measurement,
    /// A declaration-supplied quantity (such as a strike), never a realized observation.
    Parameter,
    /// One measured series per observation, even when two observations share a methodology.
    Samples {
        count: usize,
        source: usize,
        window: usize,
    },
    /// A nearest-quantum instruction alone leaves the exact midpoint unresolved. This is a
    /// semantic input at the rounding operation, not a choice made from a settlement.
    Midpoint {
        operator: usize,
        observation: usize,
    },
    Proposition,
    /// Inclusion at a boundary is a property of the comparison, not of the realized outcome.
    Boundary {
        operator: usize,
        bound: Q,
        lower: bool,
    },
}

#[derive(Clone)]
pub enum Binding {
    Measurement(Q),
    Parameter(Q),
    Samples(Vec<Q>),
    MidpointUp(bool),
    Proposition(bool),
    Included(bool),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Fault {
    Citation(String),
    Empty,
    Tie(usize, usize),
    UnboundAnchor(usize),
    Signature(usize, String),
    OperandType(usize),
    Cycle(usize),
    Detached(usize),
    Literal(usize),
    Bounds(usize),
    SplitQualifier(usize),
    Bindings,
    RepeatedBinding(usize),
    ForeignBinding,
    MissingBinding(usize),
}

#[derive(Clone)]
pub struct Node {
    pub kind: String,
    pub span: PassageText,
    pub arguments: BTreeMap<String, usize>,
}

type Expr = ScalarExpr<usize>;

struct Rule {
    consequent: usize,
    when: Expr,
}

/// A source-linked graph and its exact conditional effects. All rules are retained, including
/// overlapping conditions. Their relative priority belongs to normative composition.
pub struct Program {
    clause: PassageText,
    nodes: BTreeMap<usize, Node>,
    inputs: Vec<Operand>,
    rules: Vec<Rule>,
}

/// The complete chart lives beside, not inside, any individual executable hypothesis.
/// Competing structures remain addressable; typing failures remain inspectable. In particular
/// the list of type-correct candidates is not a certified world set or a likelihood vector.
pub struct CompiledClause<'a> {
    pub version: [u8; 32],
    pub chart: Chart<'a>,
    pub programs: Vec<Program>,
    pub rejected: Vec<Fault>,
}

impl Parser {
    pub fn compile<'a>(
        &'a self,
        source: &'a SourceText<'a>,
        clause: &'a PassageText,
    ) -> Result<CompiledClause<'a>, String> {
        self.with_roster(source, clause, &BTreeSet::new())
    }

    /// An issuer's roster is part of the declaration. Only verbatim names enter the
    /// chart; scores, directions and settlement labels cannot be supplied here.
    pub fn with_roster<'a>(
        &'a self,
        source: &'a SourceText<'a>,
        clause: &'a PassageText,
        roster: &BTreeSet<&str>,
    ) -> Result<CompiledClause<'a>, String> {
        let chart = self.read(source, clause)?;
        let mut programs = Vec::new();
        let mut rejected = Vec::new();
        if let Err(fault) = chart.grounded(roster, |candidate| match candidate {
            Ok(program) => programs.push(program),
            Err(reason) => rejected.push(reason),
        }) {
            rejected.push(fault);
        }
        if programs.is_empty() {
            return Err(format!("no type-correct interpretation: {rejected:?}"));
        }
        Ok(CompiledClause {
            version: *self.digest(),
            chart,
            programs,
            rejected,
        })
    }
}

struct Sample<'a>(&'a Q);

impl Inputs<()> for Sample<'_> {
    fn value(&self, _: &()) -> Q {
        self.0.clone()
    }
}

fn mean(samples: &[Q], count: usize) -> Result<Q, Fault> {
    if samples.len() != count {
        return Err(Fault::Bindings);
    }
    let divisor = PosMag::from_u64(u64::try_from(count).map_err(|_| Fault::Bindings)?)
        .ok_or(Fault::Bindings)?;
    let expression: Aggregate<usize, ()> = Aggregate::Mul {
        a: Box::new(Aggregate::OverLegs {
            combine: LegCombine::Sum,
            empty_value: Q::zero(),
            body: ScalarExpr::Input {
                name: Scoped::Leg { input: () },
            },
        }),
        b: Box::new(Aggregate::Const {
            value: PosQ::unit_fraction(divisor).to_q(),
        }),
    };
    let values: Vec<_> = samples.iter().map(Sample).collect();
    Ok(expression.eval(&World(Vec::new()), &values))
}

struct World(Vec<Q>);
impl Inputs<usize> for World {
    fn value(&self, index: &usize) -> Q {
        self.0[*index].clone()
    }
}

fn boolean(value: bool) -> Q {
    if value {
        Q::one()
    } else {
        Q::zero()
    }
}

fn bit(value: bool) -> Expr {
    Expr::Const {
        value: boolean(value),
    }
}

impl Program {
    pub fn inputs(&self) -> &[Operand] {
        &self.inputs
    }
    pub fn proposition(&self) -> Option<&Node> {
        let [rule] = self.rules.as_slice() else {
            return None;
        };
        let node = &self.nodes[&rule.consequent];
        if node.kind == "question" || signature(&node.kind)?.0 == Sort::Truth {
            Some(node)
        } else {
            None
        }
    }
    pub fn nodes(&self) -> &BTreeMap<usize, Node> {
        &self.nodes
    }
    pub fn clause(&self) -> &PassageText {
        &self.clause
    }

    /// Specialize the very same graph at the outputs of its measurement methods. This is
    /// the observable comparison for archives that publish final values rather than the raw
    /// samples. It never fabricates a historical sample path or rounds a final price twice.
    pub fn at_published_values(&self, source: &SourceText<'_>) -> Result<Program, Fault> {
        source
            .text_at(&self.clause)
            .map_err(|error| Fault::Citation(error.to_string()))?;
        compile_at(
            source,
            self.clause.clone(),
            self.nodes.clone(),
            MeasurementLayer::Published,
        )
    }

    /// Bind by source occurrence, not by caller order. A binding from a different source
    /// version cannot silently supply another clause's observation. The program's own slot
    /// order is internal to exact evaluation.
    pub fn evaluate<'a>(
        &self,
        supplied: impl IntoIterator<Item = (&'a Operand, Binding)>,
    ) -> Result<Vec<(&Node, bool)>, Fault> {
        let mut slots = vec![None; self.inputs.len()];
        for (operand, binding) in supplied {
            let at = self
                .inputs
                .iter()
                .position(|expected| expected == operand)
                .ok_or(Fault::ForeignBinding)?;
            if slots[at].replace(binding).is_some() {
                return Err(Fault::RepeatedBinding(at));
            }
        }
        let bindings = slots
            .into_iter()
            .enumerate()
            .map(|(at, b)| b.ok_or(Fault::MissingBinding(at)))
            .collect::<Result<Vec<_>, _>>()?;
        self.evaluate_slots(&bindings)
    }

    /// An unfired rule is not a negative outcome. Both missing and surplus bindings are errors.
    fn evaluate_slots(&self, bindings: &[Binding]) -> Result<Vec<(&Node, bool)>, Fault> {
        if self.inputs.len() != bindings.len() {
            return Err(Fault::Bindings);
        }
        let mut values = Vec::with_capacity(bindings.len());
        for (operand, binding) in self.inputs.iter().zip(bindings) {
            let value = match (&operand.kind, binding) {
                (Kind::Measurement, Binding::Measurement(value))
                | (Kind::Parameter, Binding::Parameter(value)) => value.clone(),
                (Kind::Samples { count, .. }, Binding::Samples(samples)) => mean(samples, *count)?,
                (Kind::Midpoint { .. }, Binding::MidpointUp(value))
                | (Kind::Proposition, Binding::Proposition(value))
                | (Kind::Boundary { .. }, Binding::Included(value)) => boolean(*value),
                (
                    Kind::Measurement
                    | Kind::Parameter
                    | Kind::Proposition
                    | Kind::Boundary { .. }
                    | Kind::Midpoint { .. }
                    | Kind::Samples { .. },
                    _,
                ) => return Err(Fault::Bindings),
            };
            values.push(value);
        }
        let world = World(values);
        Ok(self
            .rules
            .iter()
            .map(|rule| {
                (
                    &self.nodes[&rule.consequent],
                    rule.when.eval(&world) == Q::one(),
                )
            })
            .collect())
    }
}

impl Chart<'_> {
    /// Evaluate the head's learned null decision as a structural diagnostic. Keep the dense
    /// chart as the evidence. If multiple labels or targets beat the null at an anchor, visit
    /// every interpretation. Validate the whole graph, never an edge in isolation. This is
    /// not a probability distribution and does not license a restriction of admissible worlds.
    pub fn visit_programs(&self, visit: impl FnMut(Result<Program, Fault>)) -> Result<(), Fault> {
        self.grounded(&BTreeSet::new(), visit)
    }

    fn grounded(
        &self,
        roster: &BTreeSet<&str>,
        mut visit: impl FnMut(Result<Program, Fault>),
    ) -> Result<(), Fault> {
        if roster.is_empty() {
            if let Some(orders) = self.order_questions()? {
                let mut ranked = orders.into_iter().filter(|o| o.terminal_agrees).peekable();
                let best = ranked.peek().ok_or(Fault::Empty)?.score;
                if best <= 0.0 {
                    return Err(Fault::Empty);
                }
                for order in ranked.take_while(|o| o.score == best) {
                    visit(Ok(order.program));
                }
                return Ok(());
            }
        }
        let mut kinds = BTreeMap::<usize, Vec<Node>>::new();
        let mut arcs = BTreeMap::<(usize, &str), Vec<usize>>::new();
        let mut ends = BTreeMap::<(usize, &str), Vec<usize>>::new();
        let mut spans = BTreeMap::<usize, BTreeSet<usize>>::new();
        for factor in self.factors() {
            if factor.logit == 0.0 {
                return Err(Fault::Tie(factor.first, factor.second));
            }
            if factor.logit < 0.0 {
                continue;
            }
            match factor.role {
                Role::Span(kind) => {
                    spans.entry(factor.second).or_default().insert(factor.first);
                    let span = self
                        .quote(factor.first..factor.second + 1)
                        .map_err(Fault::Citation)?;
                    kinds.entry(factor.first).or_default().push(Node {
                        kind: kind.clone(),
                        span,
                        arguments: BTreeMap::new(),
                    });
                }
                Role::End(role) => ends
                    .entry((factor.first, role))
                    .or_default()
                    .push(factor.second),
                Role::Arc(role) => arcs
                    .entry((factor.first, role))
                    .or_default()
                    .push(factor.second),
            }
        }
        if !roster.is_empty() {
            self.bind_names(roster, &mut kinds, &mut arcs, &mut ends)?;
        }
        self.complete_mentions(&mut kinds, &arcs, &ends)?;
        // Three independently addressed factors form a triangle: mention (i,j),
        // argument start (h,i), argument end (h,j). Two sides locate the third.
        // Several compatible triangles coexist; we do not multiply their scores.
        for (&(parent, role), lasts) in &ends {
            if let std::collections::btree_map::Entry::Vacant(entry) = arcs.entry((parent, role)) {
                let mut starts = BTreeSet::new();
                for last in lasts {
                    if let Some(first) = spans.get(last) {
                        starts.extend(first.iter().copied());
                    }
                }
                starts.remove(&parent);
                if !starts.is_empty() {
                    entry.insert(starts.into_iter().collect());
                }
            }
            let Some(starts) = arcs.get(&(parent, role)) else {
                continue;
            };
            for &start in starts {
                if kinds.contains_key(&start) {
                    continue;
                }
                let mut candidates = Vec::new();
                let Some(parents) = kinds.get(&parent) else {
                    continue;
                };
                for label in self.roles() {
                    let Role::Span(kind) = label else {
                        continue;
                    };
                    let Some((sort, _)) = signature(kind) else {
                        continue;
                    };
                    // When the entire argument is a decimal, the grammar supplies
                    // its literal below. Do not invent an observation of that token.
                    if kind == "literal"
                        || (matches!(kind.as_str(), "observation" | "parameter")
                            && self.numeral_at(start)?.is_some())
                        || !ports(
                            kind,
                            arcs.keys().filter(|(a, _)| *a == start).map(|(_, r)| *r),
                        )
                    {
                        continue;
                    }
                    if !parents.iter().any(|p| {
                        signature(&p.kind).is_some_and(|(_, args)| args.contains(&(role, sort)))
                    }) {
                        continue;
                    }
                    for &last in lasts {
                        if last >= start {
                            let span = self.quote(start..last + 1).map_err(Fault::Citation)?;
                            candidates.push(Node {
                                kind: kind.clone(),
                                span,
                                arguments: BTreeMap::new(),
                            });
                        }
                    }
                }
                if !candidates.is_empty() {
                    kinds.insert(start, candidates);
                }
            }
        }
        self.scope_mentions(&mut kinds, &arcs)?;
        // A directed attachment licenses an operand site even when the span and arc heads
        // disagree. The decimal grammar independently supplies *all complete literal tokens*
        // at argument sites. Dates, periods and identifiers are not searched for substrings.
        // A typed parent still has to accept the resulting operand. Never read a partial
        // decimal from the integer prefix of a fractional value.
        let targets: BTreeSet<_> = arcs.values().flatten().copied().collect();
        for at in targets {
            if let Some(span) = self.numeral_at(at)? {
                let candidates = kinds.entry(at).or_default();
                if !candidates
                    .iter()
                    .any(|node| node.kind == "literal" && node.span == span)
                {
                    candidates.push(Node {
                        kind: "literal".to_owned(),
                        span,
                        arguments: BTreeMap::new(),
                    });
                }
            }
        }
        for (&(anchor, _), targets) in &arcs {
            if !kinds.contains_key(&anchor) {
                return Err(Fault::UnboundAnchor(anchor));
            }
            for &target in targets {
                if !kinds.contains_key(&target) {
                    return Err(Fault::UnboundAnchor(target));
                }
            }
        }
        // A missing attachment is not a proof of absence. When the spans agree on
        // a required argument, include the entire compatible typed domain for it.
        // This diagnostic conditions on the proposed spans. attachments() separately
        // keeps the full joint support even for ports with a positive local proposal.
        for (&at, choices) in &kinds {
            let mut signatures = choices
                .iter()
                .filter_map(|n| signature(&n.kind).map(|(_, args)| args));
            if let Some(args) = signatures.next() {
                if signatures.all(|other| args == other) {
                    for &(role, sort) in args {
                        arcs.entry((at, role)).or_insert_with(|| {
                            kinds
                                .iter()
                                .filter_map(|(&other, nodes)| {
                                    (other != at
                                        && nodes.iter().any(|n| {
                                            signature(&n.kind).is_some_and(|(s, _)| s == sort)
                                        }))
                                    .then_some(other)
                                })
                                .collect()
                        });
                    }
                }
            }
        }
        propagate(&mut kinds, &mut arcs)?;
        // The shared choice at each anchor applies throughout the graph, including all its
        // incoming edges. Stream the alternatives, without allocating the cross product.
        let sizes: Vec<usize> = kinds
            .values()
            .map(Vec::len)
            .chain(arcs.values().map(Vec::len))
            .collect();
        let mut positions = vec![0; sizes.len()];
        loop {
            let mut nodes = BTreeMap::new();
            for ((&anchor, values), &at) in kinds.iter().zip(&positions) {
                nodes.insert(anchor, values[at].clone());
            }
            for ((&(anchor, role), targets), &at) in arcs.iter().zip(&positions[kinds.len()..]) {
                nodes
                    .get_mut(&anchor)
                    .ok_or(Fault::UnboundAnchor(anchor))?
                    .arguments
                    .insert(role.to_owned(), targets[at]);
            }
            visit(compile(self.source(), self.clause().clone(), nodes));
            let mut next = false;
            for (at, size) in positions.iter_mut().zip(&sizes).rev() {
                *at += 1;
                if *at < *size {
                    next = true;
                    break;
                }
                *at = 0;
            }
            if !next {
                return Ok(());
            }
        }
    }
}

/// Return the exclusive end of a balanced qualifier immediately adjoining a
/// cited head. A competing attachment in the qualifier blocks the contraction.
/// The intervening connector must itself be licensed by the learned frame.
fn qualifier_end(
    body: &str,
    end: usize,
    connectors: &[(usize, &str)],
    attached: &BTreeSet<usize>,
) -> Option<usize> {
    let tail = body.get(end..)?.trim_start();
    let start = body.len() - tail.len();
    let mut iter = tail.char_indices();
    let (0, '(') = iter.next()? else {
        return None;
    };
    let mut depth = 1usize;
    for (at, c) in iter {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            let stop = start + at + 1;
            if attached.range(start..stop).next().is_some() {
                return None;
            }
            return connectors
                .iter()
                .any(|&(next, gap)| {
                    body.get(stop..next)
                        .is_some_and(|text| text.split_whitespace().eq(gap.split_whitespace()))
                })
                .then_some(stop);
        }
    }
    None
}

impl Chart<'_> {
    /// A noun inside a longer operand is a mention, not another required
    /// argument. Preserve the score in the chart. Only subsume a proper subspan
    /// if it has no incoming or outgoing attachment of its own. A parenthesized
    /// qualifier between a named operand and its learned connector belongs to the
    /// occurrence: otherwise a publisher or a qualifier can vanish on transport.
    fn scope_mentions(
        &self,
        kinds: &mut BTreeMap<usize, Vec<Node>>,
        arcs: &BTreeMap<(usize, &str), Vec<usize>>,
    ) -> Result<(), Fault> {
        let body = self
            .source()
            .text_at(self.clause())
            .map_err(|e| Fault::Citation(e.to_string()))?;
        let addressed: BTreeSet<_> = arcs
            .values()
            .flatten()
            .copied()
            .chain(arcs.keys().map(|x| x.0))
            .collect();
        let attached = addressed
            .iter()
            .map(|&i| self.words()[i].bytes.start)
            .collect();
        let mut containers = Vec::new();
        let mut connectors = BTreeMap::<usize, Vec<(usize, &str)>>::new();
        for (&(parent, role), children) in arcs {
            let Some(heads) = kinds.get(&parent) else {
                continue;
            };
            for &child in children {
                if child >= parent {
                    continue;
                }
                for (op, port, kind, neighbor, gap) in self.adjacencies {
                    if role == port
                        && kind == "observation"
                        && op == neighbor
                        && heads.iter().any(|h| &h.kind == op)
                    {
                        connectors
                            .entry(child)
                            .or_default()
                            .push((self.words()[parent].bytes.start, gap));
                    }
                }
            }
        }
        for (&anchor, choices) in kinds.iter_mut() {
            if !addressed.contains(&anchor) {
                continue;
            }
            for node in choices.iter_mut().filter(|n| n.kind == "observation") {
                let mut range = self
                    .source()
                    .relative_range(self.clause(), &node.span)
                    .map_err(|e| Fault::Citation(e.to_string()))?;
                if let Some(stop) = connectors
                    .get(&anchor)
                    .and_then(|c| qualifier_end(body, range.end, c, &attached))
                {
                    range.end = stop;
                    node.span = self
                        .source()
                        .subpassage(self.clause(), range.clone())
                        .map_err(|e| Fault::Citation(e.to_string()))?;
                }
                containers.push(range);
            }
            let mut unique = Vec::new();
            for node in choices.drain(..) {
                if !unique
                    .iter()
                    .any(|other: &Node| other.kind == node.kind && other.span == node.span)
                {
                    unique.push(node);
                }
            }
            *choices = unique;
        }
        let mut subsumed = Vec::new();
        for (&anchor, choices) in kinds.iter() {
            if addressed.contains(&anchor) || !choices.iter().all(|n| n.kind == "observation") {
                continue;
            }
            let mut contained = true;
            for node in choices {
                let r = self
                    .source()
                    .relative_range(self.clause(), &node.span)
                    .map_err(|e| Fault::Citation(e.to_string()))?;
                contained &= containers
                    .iter()
                    .any(|outer| outer.start < r.start && r.end <= outer.end);
            }
            if contained {
                subsumed.push(anchor);
            }
        }
        for at in subsumed {
            kinds.remove(&at);
        }
        Ok(())
    }

    /// Complete a missing endpoint only at a directed argument site, by aligning
    /// the learned gap to its next anchored neighbor. An empty separator is an
    /// alternative only where there is no lexical separator at all. Competing
    /// separators join on the directed dependent endpoint when it is present.
    fn complete_mentions(
        &self,
        kinds: &mut BTreeMap<usize, Vec<Node>>,
        arcs: &BTreeMap<(usize, &str), Vec<usize>>,
        ends: &BTreeMap<(usize, &str), Vec<usize>>,
    ) -> Result<(), Fault> {
        let body = self
            .source()
            .text_at(self.clause())
            .map_err(|e| Fault::Citation(e.to_string()))?;
        let words = self.words();
        let anchors: BTreeSet<_> = kinds
            .keys()
            .chain(arcs.values().flatten())
            .copied()
            .collect();
        let mut proposals = BTreeMap::<usize, BTreeSet<(&str, usize)>>::new();
        for (&(parent, role), targets) in arcs {
            let Some(heads) = kinds.get(&parent) else {
                continue;
            };
            for &start in targets {
                if kinds.contains_key(&start) || self.numeral_at(start)?.is_some() {
                    continue;
                }
                let Some(&next) = anchors.range(start + 1..).next() else {
                    continue;
                };
                let Some(neighbors) = kinds.get(&next) else {
                    continue;
                };
                let mut empty = BTreeSet::new();
                let mut marked = BTreeSet::new();
                for (operator, port, kind, neighbor, gap) in self.adjacencies {
                    if port != role
                        || !heads.iter().any(|n| &n.kind == operator)
                        || !neighbors.iter().any(|n| &n.kind == neighbor)
                        || !ports(
                            kind,
                            arcs.keys()
                                .filter(|(a, _)| *a == start)
                                .map(|(_, role)| *role),
                        )
                    {
                        continue;
                    }
                    if gap.is_empty() {
                        empty.insert((kind.as_str(), next));
                        continue;
                    }
                    for end in start + 1..next {
                        let separator = &body[words[end].bytes.start..words[next].bytes.start];
                        if separator.split_whitespace().eq(gap.split_whitespace()) {
                            marked.insert((kind.as_str(), end));
                        }
                    }
                }
                let mut sites = if marked.is_empty() { empty } else { marked };
                // A connector may have another connector as a suffix. When the
                // dependent-end channel locates the boundary, join on that
                // endpoint instead of assigning a separator to the operand.
                if let Some(terminals) = ends.get(&(parent, role)) {
                    let shared = sites
                        .iter()
                        .filter(|(_, end)| terminals.contains(&(end - 1)))
                        .copied()
                        .collect::<BTreeSet<_>>();
                    if !shared.is_empty() {
                        sites = shared;
                    }
                }
                if !sites.is_empty() {
                    proposals.entry(start).or_default().extend(sites);
                }
            }
        }
        for (start, sites) in proposals {
            for (kind, end) in sites {
                let span = self.quote(start..end).map_err(Fault::Citation)?;
                kinds.entry(start).or_default().push(Node {
                    kind: kind.to_owned(),
                    span,
                    arguments: BTreeMap::new(),
                });
            }
        }
        Ok(())
    }

    /// Resolve relation endpoints against whole, source-declared names. A name appearing
    /// both in a scope and as the subject denotes one quantity, not two independent inputs.
    /// Use a single segmentation only if every token belonging to a name has a unique
    /// covering mention. An overlapping ambiguity fails rather than picking by length.
    fn bind_names<'r>(
        &self,
        roster: &BTreeSet<&str>,
        kinds: &mut BTreeMap<usize, Vec<Node>>,
        arcs: &mut BTreeMap<(usize, &'r str), Vec<usize>>,
        ends: &mut BTreeMap<(usize, &'r str), Vec<usize>>,
    ) -> Result<(), Fault> {
        let mut ports = Vec::new();
        for (&at, choices) in kinds.iter() {
            for node in choices {
                if let Some((_, args)) = signature(&node.kind) {
                    for &(role, sort) in args {
                        if sort == Sort::Participant {
                            ports.push((at, role));
                        }
                    }
                }
            }
        }
        if ports.is_empty() {
            return Ok(());
        }
        let text = self
            .source()
            .text_at(self.clause())
            .map_err(|e| Fault::Citation(e.to_string()))?;
        let mut occurrences = Vec::new();
        for (i, word) in self.words().iter().enumerate() {
            if word.bytes.is_empty() {
                continue;
            }
            for name in roster {
                let start = word.bytes.start;
                let stop = start + name.len();
                if text.get(start..stop) != Some(*name) {
                    continue;
                }
                if let Some(j) = self.words().iter().position(|w| w.bytes.end == stop) {
                    occurrences.push((i, j, *name));
                }
            }
        }
        // Cover each lexical component exactly, refusing two different segmentations.
        let mut tokens = BTreeSet::new();
        for &(i, j, _) in &occurrences {
            tokens.extend(i..=j);
        }
        let mut covers = vec![BTreeMap::new()];
        for token in tokens {
            let mut next = Vec::new();
            for cover in covers {
                if cover.keys().next_back().is_some_and(|j| *j >= token) {
                    next.push(cover);
                    continue;
                }
                for &(i, j, name) in &occurrences {
                    if i == token {
                        let mut c = cover.clone();
                        c.insert(j, (i, name));
                        next.push(c);
                    }
                }
            }
            covers = next;
        }
        let [cover] = covers.as_slice() else {
            return Err(Fault::Citation("ambiguous named mentions".to_owned()));
        };
        let mut canonical = BTreeMap::new();
        let mut names = BTreeMap::new();
        for (&last, &(first, name)) in cover {
            let anchor = *canonical.entry(name).or_insert(first);
            for i in first..=last {
                names.insert(i, anchor);
            }
        }
        if canonical.len() != roster.len() {
            return Err(Fault::Citation("incomplete roster in clause".to_owned()));
        }
        kinds.retain(|_, choices| {
            choices.retain(|n| n.kind != "participant");
            !choices.is_empty()
        });
        for (&last, &(first, name)) in cover {
            if canonical[name] == first {
                kinds.entry(first).or_default().push(Node {
                    kind: "participant".to_owned(),
                    span: self.quote(first..last + 1).map_err(Fault::Citation)?,
                    arguments: BTreeMap::new(),
                });
            }
        }
        for port in ports {
            let mut candidates = BTreeSet::new();
            for word in arcs
                .remove(&port)
                .into_iter()
                .flatten()
                .chain(ends.remove(&port).into_iter().flatten())
            {
                if let Some(&anchor) = names.get(&word) {
                    candidates.insert(anchor);
                }
            }
            if candidates.is_empty() {
                candidates.extend(canonical.values().copied());
            }
            arcs.insert(port, candidates.into_iter().collect());
        }
        Ok(())
    }
}

/// Static sorts are the input/output types of the operator algebra, not a taxonomy of
/// products. A tag with no typing rule fails rather than behaving like a scalar.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Result,
    Truth,
    Amount,
    Interval,
    Source,
    Window,
    Count,
    Places,
    Method,
    Series,
    Instant,
    Clock,
    Unit,
    Participant,
    Scope,
}

fn signature(name: &str) -> Option<(Sort, &'static [(&'static str, Sort)])> {
    use Sort::{
        Amount, Clock, Count, Instant, Interval, Method, Participant, Places, Scope, Series,
        Source, Truth, Unit, Window,
    };
    let sig: (Sort, &'static [(&'static str, Sort)]) = match name {
        "resolution" | "allocation" | "suspend" | "question" => (Sort::Result, &[("when", Truth)]),
        "observed_at" => (Amount, &[("clock", Clock)]),
        "observation" | "parameter" | "literal" => (Amount, &[]),
        "condition" => (Truth, &[]),
        "series" => (Series, &[]),
        "instant" => (Instant, &[]),
        "clock" => (Clock, &[]),
        "statistic" => (
            Amount,
            &[("subject", Participant), ("unit", Unit), ("scope", Scope)],
        ),
        "mean_before" => (
            Amount,
            &[
                ("series", Series),
                ("window", Window),
                ("source", Source),
                ("clock", Clock),
                ("instant", Instant),
            ],
        ),
        "unit" => (Unit, &[]),
        "participant" => (Participant, &[]),
        "scope" => (Scope, &[]),
        "predicate" => (Truth, &[("subject", Participant), ("scope", Scope)]),
        "difference" => (
            Amount,
            &[
                ("left", Participant),
                ("right", Participant),
                ("unit", Unit),
                ("scope", Scope),
            ],
        ),
        "mean_at" => (
            Amount,
            &[
                ("series", Series),
                ("instant", Instant),
                ("window", Window),
                ("source", Source),
            ],
        ),
        "close_at" => (
            Amount,
            &[
                ("series", Series),
                ("instant", Instant),
                ("window", Window),
                ("unit", Unit),
            ],
        ),
        "published_close" => (
            Amount,
            &[
                ("series", Series),
                ("instant", Instant),
                ("window", Window),
                ("unit", Unit),
                ("source", Source),
            ],
        ),
        "bounds" => (Interval, &[]),
        "source" => (Source, &[]),
        "window" => (Window, &[]),
        "count" => (Count, &[]),
        "places" => (Places, &[]),
        "derived" => (Amount, &[("method", Method)]),
        "mean" => (
            Method,
            &[("source", Source), ("window", Window), ("count", Count)],
        ),
        "nearest" => (Method, &[("argument", Method), ("precision", Places)]),
        "not" => (Truth, &[("argument", Truth)]),
        "neg" => (Amount, &[("argument", Amount)]),
        "and" | "or" => (Truth, &[("left", Truth), ("right", Truth)]),
        "add" | "mul" | "min" | "max" => (Amount, &[("left", Amount), ("right", Amount)]),
        "lt" | "le" | "gt" | "ge" | "eq" => (Truth, &[("left", Amount), ("right", Amount)]),
        "interval" => (Truth, &[("left", Amount), ("right", Interval)]),
        _ => return None,
    };
    Some(sig)
}

fn ports<'a>(kind: &str, names: impl Iterator<Item = &'a str>) -> bool {
    let Some((_, expected)) = signature(kind) else {
        return false;
    };
    let actual: BTreeSet<_> = names.collect();
    actual.len() == expected.len() && expected.iter().all(|(role, _)| actual.contains(role))
}

/// Propagate typing constraints on the packed chart before instantiation. Every deletion
/// has a local proof of impossibility. No alternative is chosen on confidence.
fn propagate(
    kinds: &mut BTreeMap<usize, Vec<Node>>,
    arcs: &mut BTreeMap<(usize, &str), Vec<usize>>,
) -> Result<(), Fault> {
    for (&at, choices) in kinds.iter_mut() {
        let roles = arcs
            .keys()
            .filter(|(parent, _)| *parent == at)
            .map(|(_, role)| *role);
        let names = roles.collect::<Vec<_>>();
        let witness = || Fault::Signature(at, names.join(","));
        choices.retain(|node| ports(&node.kind, names.iter().copied()));
        if choices.is_empty() {
            return Err(witness());
        }
    }
    loop {
        let mut changed = false;
        for (&(parent, role), targets) in arcs.iter_mut() {
            let admits = |node: &Node, child: &Node| {
                let Some((_, inputs)) = signature(&node.kind) else {
                    return false;
                };
                let Some((output, _)) = signature(&child.kind) else {
                    return false;
                };
                inputs
                    .iter()
                    .any(|&(name, sort)| name == role && sort == output)
            };
            let before = targets.len();
            targets.retain(|target| {
                *target != parent
                    && kinds[&parent]
                        .iter()
                        .any(|p| kinds[target].iter().any(|c| admits(p, c)))
            });
            if targets.is_empty() {
                return Err(Fault::OperandType(parent));
            }
            changed |= targets.len() != before;
            let mut parents = kinds.remove(&parent).ok_or(Fault::UnboundAnchor(parent))?;
            let before = parents.len();
            parents.retain(|p| {
                targets
                    .iter()
                    .any(|t| kinds[t].iter().any(|c| admits(p, c)))
            });
            changed |= parents.len() != before;
            if let [only] = targets.as_slice() {
                let children = kinds.get_mut(only).ok_or(Fault::UnboundAnchor(*only))?;
                let before = children.len();
                children.retain(|c| parents.iter().any(|p| admits(p, c)));
                changed |= children.len() != before;
            }
            kinds.insert(parent, parents);
        }
        if !changed {
            return Ok(());
        }
    }
}

#[derive(Clone)]
enum Value {
    Numeric(Expr),
    Truth(Expr),
    Bounds(Box<[(Q, PassageText); 2]>),
    Count(usize),
    Places(usize),
    Source,
    Window,
    Referent,
    Method(Method),
}

impl Value {
    fn number(self, at: usize) -> Result<Expr, Fault> {
        match self {
            Self::Numeric(value) => Ok(value),
            Self::Truth(_)
            | Self::Referent
            | Self::Bounds(..)
            | Self::Count(_)
            | Self::Places(_)
            | Self::Source
            | Self::Window
            | Self::Method(_) => Err(Fault::OperandType(at)),
        }
    }
    fn truth(self, at: usize) -> Result<Expr, Fault> {
        match self {
            Self::Truth(value) => Ok(value),
            Self::Numeric(_)
            | Self::Referent
            | Self::Bounds(..)
            | Self::Count(_)
            | Self::Places(_)
            | Self::Source
            | Self::Window
            | Self::Method(_) => Err(Fault::OperandType(at)),
        }
    }
}

#[derive(Clone)]
enum Method {
    Mean {
        source: usize,
        window: usize,
        count: usize,
    },
    Nearest {
        argument: Box<Method>,
        quantum: PosQ,
        operator: usize,
    },
}

#[derive(Clone, Copy)]
enum MeasurementLayer {
    Source,
    Published,
}

struct Builder<'a> {
    layer: MeasurementLayer,
    text: &'a SourceText<'a>,
    nodes: &'a BTreeMap<usize, Node>,
    inputs: Vec<Operand>,
    active: BTreeSet<usize>,
    compiled: BTreeMap<usize, Value>,
}

pub(crate) fn compile(
    text: &SourceText<'_>,
    clause: PassageText,
    nodes: BTreeMap<usize, Node>,
) -> Result<Program, Fault> {
    compile_at(text, clause, nodes, MeasurementLayer::Source)
}

/// A local fixing is a syntactic constituent, not a reference to a method stated
/// elsewhere (that is a derived observation). Units may scope a whole comparison.
fn local_argument(kind: &str, role: &str) -> bool {
    (matches!(kind, "mean_at" | "close_at" | "published_close")
        && matches!(role, "source" | "series" | "instant" | "window"))
        || (kind == "mean_before" && matches!(role, "source" | "series" | "clock" | "window"))
}

fn compile_at(
    text: &SourceText<'_>,
    clause: PassageText,
    nodes: BTreeMap<usize, Node>,
    layer: MeasurementLayer,
) -> Result<Program, Fault> {
    for (&at, node) in &nodes {
        if !ports(&node.kind, node.arguments.keys().map(String::as_str)) {
            return Err(Fault::Signature(at, node.kind.clone()));
        }
        text.relative_range(&clause, &node.span)
            .map_err(|e| Fault::Citation(e.to_string()))?;
        let (_, args) = signature(&node.kind).ok_or(Fault::OperandType(at))?;
        for &(role, sort) in args {
            let target = node.arguments[role];
            let child = nodes.get(&target).ok_or(Fault::UnboundAnchor(target))?;
            if (local_argument(&node.kind, role)
                && text.relative_range(&node.span, &child.span).is_err())
                || signature(&child.kind).map(|s| s.0) != Some(sort)
            {
                return Err(Fault::OperandType(target));
            }
        }
    }
    let mut builder = Builder {
        layer,
        text,
        nodes: &nodes,
        inputs: Vec::new(),
        active: BTreeSet::new(),
        compiled: BTreeMap::new(),
    };
    let mut rules = Vec::new();
    for (&at, node) in &nodes {
        if matches!(
            node.kind.as_str(),
            "resolution" | "allocation" | "suspend" | "question"
        ) {
            let guard = node.arguments["when"];
            let when = builder.term(guard)?.truth(guard)?;
            rules.push(Rule {
                consequent: at,
                when,
            });
        }
    }
    // A table can publish a proposition without a consequent. A single rooted
    // Boolean graph denotes its own truth function. It cannot supply a resolution
    // label or payout. Consumers must bind side and cash conventions separately.
    if rules.is_empty() {
        let targets: BTreeSet<_> = nodes
            .values()
            .flat_map(|n| n.arguments.values().copied())
            .collect();
        let mut roots = nodes.keys().filter(|n| !targets.contains(*n));
        let root = *roots.next().ok_or(Fault::Empty)?;
        if roots.next().is_some() {
            return Err(Fault::Detached(root));
        }
        let when = builder.term(root)?.truth(root)?;
        rules.push(Rule {
            consequent: root,
            when,
        });
    }
    for &at in nodes.keys() {
        if !builder.compiled.contains_key(&at) && !rules.iter().any(|rule| rule.consequent == at) {
            return Err(Fault::Detached(at));
        }
    }
    let inputs = builder.inputs;
    Ok(Program {
        clause,
        nodes,
        inputs,
        rules,
    })
}

impl Builder<'_> {
    fn input(&mut self, cite: &PassageText, kind: Kind) -> Expr {
        let name = self.inputs.len();
        self.inputs.push(Operand {
            cite: cite.clone(),
            kind,
        });
        Expr::Input { name }
    }

    fn apply_method(&mut self, observation: usize, method: Method) -> Expr {
        let span = &self.nodes[&observation].span;
        match method {
            Method::Mean {
                source,
                window,
                count,
            } => self.input(
                span,
                Kind::Samples {
                    source,
                    window,
                    count,
                },
            ),
            Method::Nearest {
                argument,
                quantum,
                operator,
            } => {
                let value = self.apply_method(observation, *argument);
                let tie = self.input(
                    &self.nodes[&operator].span,
                    Kind::Midpoint {
                        operator,
                        observation,
                    },
                );
                let rounded = |mode| Expr::Round {
                    mode,
                    quantum: quantum.clone(),
                    a: Box::new(value.clone()),
                };
                let low = rounded(Rounding::Down);
                let high = rounded(Rounding::Up);
                let twice = Expr::Mul {
                    a: Box::new(Expr::Const {
                        value: Q::from_u64(2),
                    }),
                    b: Box::new(value),
                };
                let sum = Expr::Add {
                    a: Box::new(low.clone()),
                    b: Box::new(high.clone()),
                };
                let midpoint = Order::AtMost.select(tie, bit(false), low.clone(), high.clone());
                let right = Order::AtMost.select(twice.clone(), sum.clone(), midpoint, high);
                Order::Less.select(twice, sum, low, right)
            }
        }
    }

    fn term(&mut self, at: usize) -> Result<Value, Fault> {
        if let Some(value) = self.compiled.get(&at) {
            return Ok(value.clone());
        }
        if !self.active.insert(at) {
            return Err(Fault::Cycle(at));
        }
        let node = self.nodes.get(&at).ok_or(Fault::UnboundAnchor(at))?;
        let op = node.kind.as_str();
        let value = match op {
            "parameter" => Value::Numeric(self.input(&node.span, Kind::Parameter)),
            "observed_at" => {
                let label = self
                    .text
                    .text_at(&node.span)
                    .map_err(|e| Fault::Citation(e.to_string()))?;
                if !crate::notation::whole_subject(label) {
                    return Err(Fault::SplitQualifier(at));
                }
                self.term(node.arguments["clock"])?;
                Value::Numeric(self.input(&node.span, Kind::Measurement))
            }
            "series" | "instant" | "clock" | "unit" | "participant" | "scope" => Value::Referent,
            "mean_before" | "mean_at" | "close_at" | "published_close" | "predicate"
            | "difference" | "statistic" => {
                for &child in node.arguments.values() {
                    self.term(child)?;
                }
                match op {
                    "predicate" => Value::Truth(self.input(&node.span, Kind::Proposition)),
                    "difference" => {
                        let left = &self.nodes[&node.arguments["left"]].span;
                        let right = &self.nodes[&node.arguments["right"]].span;
                        let quote = |span| {
                            self.text
                                .text_at(span)
                                .map_err(|e| Fault::Citation(e.to_string()))
                        };
                        if quote(left)? == quote(right)? {
                            return Err(Fault::OperandType(at));
                        }
                        // No unsigned margin can supply either operand. The exact expression
                        // reads the two participant observations in the same scope and unit.
                        let a = self.input(left, Kind::Measurement);
                        let b = self.input(right, Kind::Measurement);
                        Value::Numeric(Expr::Add {
                            a: Box::new(a),
                            b: Box::new(Expr::Neg { a: Box::new(b) }),
                        })
                    }
                    "mean_before" | "mean_at" | "close_at" | "published_close" | "statistic" => {
                        // The publication of a statistic is distinct from its input series.
                        // Without a cited sample grid we can bind only the published value.
                        Value::Numeric(self.input(&node.span, Kind::Measurement))
                    }
                    _ => return Err(Fault::Signature(at, node.kind.clone())),
                }
            }
            "derived" => {
                let method = node.arguments["method"];
                let Value::Method(recipe) = self.term(method)? else {
                    return Err(Fault::OperandType(method));
                };
                Value::Numeric(match self.layer {
                    MeasurementLayer::Source => self.apply_method(at, recipe),
                    MeasurementLayer::Published => self.input(&node.span, Kind::Measurement),
                })
            }
            "window" | "source" => {
                if op == "source" {
                    Value::Source
                } else {
                    Value::Window
                }
            }
            "count" | "places" => {
                let n = self
                    .text
                    .text_at(&node.span)
                    .map_err(|e| Fault::Citation(e.to_string()))?
                    .parse::<usize>()
                    .map_err(|_| Fault::Literal(at))?;
                if op == "places" {
                    Value::Places(n)
                } else if n == 0 {
                    return Err(Fault::Literal(at));
                } else {
                    Value::Count(n)
                }
            }
            "mean" => {
                let [source, window, n] = [
                    node.arguments["source"],
                    node.arguments["window"],
                    node.arguments["count"],
                ];
                if !matches!(self.term(source)?, Value::Source) {
                    return Err(Fault::OperandType(source));
                }
                if !matches!(self.term(window)?, Value::Window) {
                    return Err(Fault::OperandType(window));
                }
                let Value::Count(count) = self.term(n)? else {
                    return Err(Fault::OperandType(n));
                };
                Value::Method(Method::Mean {
                    source,
                    window,
                    count,
                })
            }
            "nearest" => {
                let [inner, precision] = [node.arguments["argument"], node.arguments["precision"]];
                let Value::Method(argument) = self.term(inner)? else {
                    return Err(Fault::OperandType(inner));
                };
                let Value::Places(places) = self.term(precision)? else {
                    return Err(Fault::OperandType(precision));
                };
                let ten = PosMag::from_u64(10).expect("positive radix");
                let divisor = (0..places).fold(PosMag::one(), |n, _| n.mul(&ten));
                Value::Method(Method::Nearest {
                    argument: Box::new(argument),
                    quantum: PosQ::unit_fraction(divisor),
                    operator: at,
                })
            }
            "observation" | "condition" | "literal" | "bounds" => match op {
                "observation" => Value::Numeric(self.input(&node.span, Kind::Measurement)),
                "condition" => Value::Truth(self.input(&node.span, Kind::Proposition)),
                "literal" => {
                    let bytes = self
                        .text
                        .text_at(&node.span)
                        .map_err(|e| Fault::Citation(e.to_string()))?
                        .as_bytes();
                    let value = numeral(bytes).ok_or(Fault::Literal(at))?;
                    Value::Numeric(Expr::Const { value })
                }
                "bounds" => bounds(self.text, &node.span, at)?,
                _ => return Err(Fault::Signature(at, node.kind.clone())),
            },
            "not" | "neg" => {
                let arg = node.arguments["argument"];
                let inner = self.term(arg)?;
                if op == "not" {
                    Value::Truth(Order::AtMost.select(
                        inner.truth(arg)?,
                        bit(false),
                        bit(true),
                        bit(false),
                    ))
                } else {
                    Value::Numeric(Expr::Neg {
                        a: Box::new(inner.number(arg)?),
                    })
                }
            }
            "and" | "or" => {
                let [left, right] = [node.arguments["left"], node.arguments["right"]];
                let a = Box::new(self.term(left)?.truth(left)?);
                let b = Box::new(self.term(right)?.truth(right)?);
                Value::Truth(if op == "and" {
                    Expr::Least { a, b }
                } else {
                    Expr::Greatest { a, b }
                })
            }
            "add" | "mul" | "min" | "max" => {
                let [left, right] = [node.arguments["left"], node.arguments["right"]];
                let a = Box::new(self.term(left)?.number(left)?);
                let b = Box::new(self.term(right)?.number(right)?);
                Value::Numeric(match op {
                    "add" => Expr::Add { a, b },
                    "mul" => Expr::Mul { a, b },
                    "min" => Expr::Least { a, b },
                    "max" => Expr::Greatest { a, b },
                    _ => return Err(Fault::Signature(at, node.kind.clone())),
                })
            }
            "lt" | "le" | "gt" | "ge" | "eq" => {
                let [left, right] = [node.arguments["left"], node.arguments["right"]];
                let a = self.term(left)?.number(left)?;
                let b = self.term(right)?.number(right)?;
                let (a, b) = if matches!(op, "gt" | "ge") {
                    (b, a)
                } else {
                    (a, b)
                };
                let test = if op == "eq" {
                    let reverse = Order::AtMost.select(b.clone(), a.clone(), bit(true), bit(false));
                    Order::AtMost.select(a, b, reverse, bit(false))
                } else {
                    let order = if matches!(op, "lt" | "gt") {
                        Order::Less
                    } else {
                        Order::AtMost
                    };
                    order.select(a, b, bit(true), bit(false))
                };
                Value::Truth(test)
            }
            "interval" => {
                let [left, right] = [node.arguments["left"], node.arguments["right"]];
                let x = self.term(left)?.number(left)?;
                let Value::Bounds(limits) = self.term(right)? else {
                    return Err(Fault::OperandType(right));
                };
                let [lo, hi] = *limits;
                let mut edge = |(bound, cite): (Q, PassageText), lower| {
                    let included = self.input(
                        &cite,
                        Kind::Boundary {
                            operator: at,
                            bound: bound.clone(),
                            lower,
                        },
                    );
                    let b = Expr::Const { value: bound };
                    let (a, b) = if lower {
                        (b, x.clone())
                    } else {
                        (x.clone(), b)
                    };
                    let tied_or_outside =
                        Order::AtMost.select(a.clone(), b.clone(), included, bit(false));
                    Order::Less.select(a, b, bit(true), tied_or_outside)
                };
                Value::Truth(Expr::Least {
                    a: Box::new(edge(lo, true)),
                    b: Box::new(edge(hi, false)),
                })
            }
            _ => return Err(Fault::Signature(at, node.kind.clone())),
        };
        self.active.remove(&at);
        self.compiled.insert(at, value.clone());
        Ok(value)
    }
}

// The numeric syntax here is a decimal point and optional comma-separated groups of three.
// Group separators are syntax, never rounding or an inferred change of scale.
pub fn numeral(bytes: &[u8]) -> Option<Q> {
    if !bytes.contains(&b',') {
        return decimal::read(bytes, Exponents::None);
    }
    let unsigned = match bytes {
        [b'+' | b'-', rest @ ..] => rest,
        _ => bytes,
    };
    let mut parts = unsigned.split(|b| *b == b'.');
    let mut groups = parts.next()?.split(|b| *b == b',');
    let first = groups.next()?;
    if !(1..=3).contains(&first.len())
        || !first.iter().all(u8::is_ascii_digit)
        || groups.any(|digits| digits.len() != 3 || !digits.iter().all(u8::is_ascii_digit))
        || parts
            .next()
            .is_some_and(|digits| digits.is_empty() || !digits.iter().all(u8::is_ascii_digit))
        || parts.next().is_some()
    {
        return None;
    }
    let number = bytes
        .iter()
        .copied()
        .filter(|b| *b != b',')
        .collect::<Vec<_>>();
    decimal::read(&number, Exponents::None)
}

impl Chart<'_> {
    fn numeral_at(&self, anchor: usize) -> Result<Option<PassageText>, Fault> {
        let text = self
            .source()
            .text_at(self.clause())
            .map_err(|e| Fault::Citation(e.to_string()))?;
        let words = self.words();
        let start = words[anchor].bytes.start;
        let mut end = anchor + 1;
        let mut last = words[anchor].bytes.end;
        if matches!(&text.as_bytes()[start..last], b"-" | b"+" | b".")
            && end < words.len()
            && words[end].bytes.start == last
        {
            last = words[end].bytes.end;
            end += 1;
        }
        while end + 1 < words.len() {
            let punctuation = &words[end].bytes;
            let digits = &words[end + 1].bytes;
            if last != punctuation.start
                || punctuation.end != digits.start
                || !matches!(&text.as_bytes()[punctuation.clone()], b"." | b",")
                || !text.as_bytes()[digits.clone()]
                    .first()
                    .is_some_and(u8::is_ascii_digit)
            {
                break;
            }
            last = digits.end;
            end += 2;
        }
        if numeral(&text.as_bytes()[start..last]).is_none() {
            return Ok(None);
        }
        self.quote(anchor..end).map(Some).map_err(Fault::Citation)
    }
}

// Parse only a region the model bound as an ordered pair of literals. The separator is retained
// in the parent span. No English word or ticker selects the interval operator or its inclusivity.
fn bounds(source: &SourceText<'_>, cite: &PassageText, at: usize) -> Result<Value, Fault> {
    let text = source
        .text_at(cite)
        .map_err(|e| Fault::Citation(e.to_string()))?;
    let bytes = text.as_bytes();
    let mut start = 0;
    let mut values = Vec::new();
    while start < bytes.len() {
        let sign = matches!(bytes[start], b'+' | b'-')
            && (start == 0 || !bytes[start - 1].is_ascii_digit());
        let mut end = start + usize::from(sign);
        while end < bytes.len()
            && (bytes[end].is_ascii_digit() || matches!(bytes[end], b'.' | b','))
        {
            end += 1;
        }
        if end == start + usize::from(sign) {
            start += 1;
            continue;
        }
        let value = numeral(&bytes[start..end]).ok_or(Fault::Bounds(at))?;
        let range: Range<usize> = start..end;
        let literal = source
            .subpassage(cite, range)
            .map_err(|e| Fault::Citation(e.to_string()))?;
        values.push((value, literal));
        start = end;
    }
    let [lo, hi]: [(Q, PassageText); 2] = values.try_into().map_err(|_| Fault::Bounds(at))?;
    if lo.0.compare(&hi.0) == Cmp::Greater {
        return Err(Fault::Bounds(at));
    }
    Ok(Value::Bounds(Box::new([lo, hi])))
}
