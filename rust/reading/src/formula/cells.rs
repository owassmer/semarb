//! Exact separating worlds for a one-dimensional slice of a joint reading.
//! After specializing the other coordinates, propagate affine pieces, split
//! at crossings, then ask the kernel on *each tie* and two interior points
//! per open interval. Two distinct points determine an affine function. The
//! construction therefore distinguishes even different slopes agreeing at
//! an interval midpoint. There is no strike grid or finite tail assumption.
use super::{Bindings, Statement, ValueExpr};
use exact::{
    amount::ScalarExpr,
    num::{Cmp, PosMag, Sign, Q},
};
use std::cmp::Ordering;

#[derive(Clone, PartialEq, Eq)]
struct Line {
    gradient: Q,
    intercept: Q,
}
impl Line {
    fn fixed(v: Q) -> Self {
        Self {
            gradient: Q::zero(),
            intercept: v,
        }
    }
    fn scale(&self, c: &Q) -> Self {
        Self {
            gradient: self.gradient.mul(c),
            intercept: self.intercept.mul(c),
        }
    }
    fn value(&self, x: &Q) -> Q {
        self.gradient.mul(x).add(&self.intercept)
    }
    fn crossing(&self, b: &Self) -> Option<Q> {
        match self.gradient.sub(&b.gradient) {
            Q::Zero => None,
            Q::Of { sign, size } => Some(b.intercept.sub(&self.intercept).over(sign, &size)),
        }
    }
}
struct Pieces {
    knots: Vec<Q>,
    lines: Vec<Line>,
}
fn order(a: &Q, b: &Q) -> Ordering {
    match a.compare(b) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}
fn probes(low: Option<&Q>, high: Option<&Q>) -> [Q; 2] {
    match (low, high) {
        (None, None) => [Q::zero(), Q::one()],
        (None, Some(h)) => [h.sub(&Q::from_u64(2)), h.sub(&Q::one())],
        (Some(l), None) => [l.add(&Q::one()), l.add(&Q::from_u64(2))],
        (Some(l), Some(h)) => {
            let third =
                Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(3).expect("positive divisor"));
            let delta = h.sub(l).mul(&third);
            [l.add(&delta), h.sub(&delta)]
        }
    }
}
fn intervals(knots: &[Q]) -> impl Iterator<Item = (Option<&Q>, Option<&Q>)> {
    std::iter::once(None)
        .chain(knots.iter().map(Some))
        .zip(knots.iter().map(Some).chain(std::iter::once(None)))
}
fn merge(parts: &[Pieces]) -> Vec<Q> {
    let mut xs: Vec<_> = parts.iter().flat_map(|p| p.knots.iter().cloned()).collect();
    xs.sort_by(order);
    xs.dedup();
    xs
}
impl Pieces {
    fn single(line: Line) -> Self {
        Self {
            knots: vec![],
            lines: vec![line],
        }
    }
    fn at(&self, x: &Q) -> &Line {
        &self.lines[self.knots.partition_point(|k| order(k, x).is_lt())]
    }
}
fn analyze(e: &ValueExpr, free: &str, bound: &Bindings) -> Result<Pieces, String> {
    use ScalarExpr::*;
    let part = |a: &ValueExpr| analyze(a, free, bound);
    let parts = match e {
        Const { value } => return Ok(Pieces::single(Line::fixed(value.clone()))),
        Input { name } if name == free => {
            return Ok(Pieces::single(Line {
                gradient: Q::one(),
                intercept: Q::zero(),
            }))
        }
        Input { name } => {
            return Ok(Pieces::single(Line::fixed(
                bound
                    .get(name)
                    .ok_or_else(|| format!("unbound {name}"))?
                    .clone(),
            )))
        }
        Neg { a } | Round { a, .. } => vec![part(a)?],
        Add { a, b } | Mul { a, b } | Least { a, b } | Greatest { a, b } => {
            vec![part(a)?, part(b)?]
        }
        DivOr { a, b, otherwise } => vec![part(a)?, part(b)?, part(otherwise)?],
        IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => vec![part(a)?, part(b)?, part(when_le)?, part(otherwise)?],
    };
    let mut knots = merge(&parts);
    if matches!(e, IfLe { .. } | Least { .. } | Greatest { .. }) {
        let mut new = Vec::new();
        for (l, h) in intervals(&knots) {
            let [x, _] = probes(l, h);
            if let Some(k) = parts[0].at(&x).crossing(parts[1].at(&x)) {
                if l.is_none_or(|a| order(a, &k).is_lt()) && h.is_none_or(|b| order(&k, b).is_lt())
                {
                    new.push(k);
                }
            }
        }
        knots.extend(new);
        knots.sort_by(order);
    }
    let mut lines = Vec::new();
    for (l, h) in intervals(&knots) {
        let [x, _] = probes(l, h);
        let v = |i: usize| parts[i].at(&x);
        let le = || !order(&v(0).value(&x), &v(1).value(&x)).is_gt();
        let result = match e {
            Const { .. } | Input { .. } => unreachable!(),
            Add { .. } => Line {
                gradient: v(0).gradient.add(&v(1).gradient),
                intercept: v(0).intercept.add(&v(1).intercept),
            },
            Neg { .. } => v(0).scale(&Q::one().neg()),
            Mul { .. } if v(0).gradient.is_zero() => v(1).scale(&v(0).intercept),
            Mul { .. } if v(1).gradient.is_zero() => v(0).scale(&v(1).intercept),
            Mul { .. } => return Err("non-affine product".into()),
            Round { mode, quantum, .. } if v(0).gradient.is_zero() => {
                Line::fixed(mode.apply(quantum, &v(0).intercept))
            }
            Round { .. } => return Err("rounding varies inside a cell".into()),
            DivOr { .. } if v(1).gradient.is_zero() => match &v(1).intercept {
                Q::Zero => v(2).clone(),
                Q::Of { sign, size } => v(0).scale(&Q::one().over(*sign, size)),
            },
            DivOr { .. } => return Err("non-constant denominator".into()),
            Least { .. } => v(if le() { 0 } else { 1 }).clone(),
            Greatest { .. } => v(if le() { 1 } else { 0 }).clone(),
            IfLe { .. } => v(if le() { 2 } else { 3 }).clone(),
        };
        lines.push(result);
    }
    Ok(Pieces { knots, lines })
}

/// Where an input lies among a set of expressions' knots: on knot `i`, or inside the interval
/// below knot `i` (the last interval is above every knot).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Place {
    Knot(usize),
    Inside(usize),
}

/// Several expressions of one input, split into the intervals between their knots, with whether
/// every one of them is constant inside each interval. Inside such an interval each expression
/// takes one value, so anything computed from them alone at one input there holds at every input
/// there; at a knot nothing is assumed.
pub struct Cells {
    knots: Vec<Q>,
    constant: Vec<bool>,
}

impl Cells {
    /// The cells of these expressions; where one of them does not split into affine pieces, one
    /// cell that is never constant, so everything is computed at every input.
    pub fn of(expressions: &[&ValueExpr], free: &str) -> Self {
        let bound = Bindings::new();
        let parts = match expressions
            .iter()
            .map(|e| analyze(e, free, &bound))
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(parts) => parts,
            Err(_) => {
                return Self {
                    knots: Vec::new(),
                    constant: vec![false],
                }
            }
        };
        let knots = merge(&parts);
        let constant = intervals(&knots)
            .map(|(l, h)| {
                let [x, _] = probes(l, h);
                parts.iter().all(|p| p.at(&x).gradient.is_zero())
            })
            .collect();
        Self { knots, constant }
    }

    pub fn place(&self, x: &Q) -> Place {
        match self.knots.binary_search_by(|k| order(k, x)) {
            Ok(i) => Place::Knot(i),
            Err(i) => Place::Inside(i),
        }
    }

    /// Whether every expression is constant inside interval `i`.
    pub fn constant(&self, i: usize) -> bool {
        self.constant.get(i).is_some_and(|c| *c)
    }

    pub fn intervals(&self) -> usize {
        self.constant.len()
    }

    /// The ordered knots where any expression's affine piece can change.
    pub fn knots(&self) -> &[Q] {
        &self.knots
    }

    /// Whether every expression is constant on every open interval between knots.
    pub fn all_constant(&self) -> bool {
        self.constant.iter().all(|&c| c)
    }
}

/// The inputs a finite distinguishing set visits, without evaluating anything at them: each
/// knot of the expressions (`true`) and two interior points of every interval between them.
pub fn worlds(expressions: &[Statement], free: &str, bound: &Bindings) -> Result<Vec<(Q, bool)>, String> {
    if expressions.is_empty() || free.is_empty() || bound.contains_key(free) {
        return Err("empty test or fixed axis".into());
    }
    let mut parts = vec![];
    for s in expressions {
        match s {
            Statement::Value(e) | Statement::Predicate(e) | Statement::Definition(_, e) => {
                parts.push(analyze(e, free, bound)?)
            }
            Statement::Award { when, amount } => {
                parts.push(analyze(when, free, bound)?);
                parts.push(analyze(amount, free, bound)?);
            }
        }
    }
    let knots = merge(&parts);
    let mut out = Vec::new();
    for (l, h) in intervals(&knots) {
        for x in probes(l, h) {
            out.push((x, false));
        }
        if let Some(k) = h {
            out.push((k.clone(), true));
        }
    }
    Ok(out)
}

pub struct Witness {
    pub input: Q,
    pub boundary: bool,
    pub outcomes: Vec<Option<Q>>,
}
/// A finite distinguishing set, not a distribution and not a feasibility claim
/// for the worlds. Every other input is held fixed to the supplied binding.
pub fn distinguish(
    expressions: &[Statement],
    free: &str,
    bound: &Bindings,
) -> Result<Vec<Witness>, String> {
    if expressions.is_empty() || free.is_empty() || bound.contains_key(free) {
        return Err("empty test or fixed axis".into());
    }
    let mut parts = vec![];
    for s in expressions {
        match s {
            Statement::Value(e) | Statement::Predicate(e) | Statement::Definition(_, e) => {
                parts.push(analyze(e, free, bound)?)
            }
            Statement::Award { when, amount } => {
                parts.push(analyze(when, free, bound)?);
                parts.push(analyze(amount, free, bound)?);
            }
        }
    }
    let knots = merge(&parts);
    let mut facts = bound.clone();
    let mut rows = Vec::new();
    let mut visit = |input: Q, boundary: bool| -> Result<(), String> {
        facts.insert(free.to_owned(), input.clone());
        let outcomes = expressions
            .iter()
            .map(|s| s.evaluate(&facts))
            .collect::<Result<_, _>>()?;
        rows.push(Witness {
            input,
            boundary,
            outcomes,
        });
        Ok(())
    };
    for (l, h) in intervals(&knots) {
        for x in probes(l, h) {
            visit(x, false)?;
        }
        if let Some(k) = h {
            visit(k.clone(), true)?;
        }
    }
    Ok(rows)
}
