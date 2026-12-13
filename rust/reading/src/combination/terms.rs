//! Cited combinator language. Values can be scalars or vectors over components.
//! Arithmetic broadcasts a scalar, zips two vectors of equal length, and never
//! forms a Cartesian product. References are local to this DAG. A separate
//! precedence DAG relates clauses; input order is not normative priority.
use super::circuit::{Builder, Circuit, Field, Slot, Sort};
use crate::source_text::PassageText;
use exact::amount::{LegCombine, Rounding};
use exact::num::{PosQ, Q};
use std::collections::{BTreeMap, BTreeSet};

pub type Id = usize;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Count {
    Exact(usize),
    Arity,
    Misses,
    Retained,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Parameters {
    pub arity: usize,
    pub misses: Option<usize>,
}
impl Parameters {
    pub fn count(self, c: Count) -> Result<usize, String> {
        match c {
            Count::Exact(n) => Ok(n),
            Count::Arity => Ok(self.arity),
            Count::Misses => self.misses.ok_or_else(|| "missing allowance".into()),
            Count::Retained => self
                .arity
                .checked_sub(self.count(Count::Misses)?)
                .filter(|n| *n > 0)
                .ok_or_else(|| "no retained observations".into()),
        }
    }
}

#[derive(Clone)]
pub enum Op {
    Selected,
    SelectedAt(usize),
    Determined,
    /// Qualified scalar or proposition at an independently cited dependency.
    External(Sort),
    Scalar(Q),
    Flag(bool),
    Count(Count),
    Indicator(Id),
    Not(Id),
    Neg(Id),
    Le(Id, Id),
    Combine(LegCombine, Id, Id),
    Choose(Id, Id, Id),
    DivOr(Id, Id, Id),
    Round(Id, Rounding, PosQ),
    Index(Id, usize),
    /// Keep a slice in order-statistic space. Endpoints are cardinalities,
    /// e.g. [0,n-m) on descending values for the highest n-m.
    Rank {
        input: Id,
        descending: bool,
        start: Count,
        end: Count,
    },
    Fold(LegCombine, Id),
    RankFold {
        kind: LegCombine,
        input: Id,
        descending: bool,
        keep: Count,
    },
}

#[derive(Clone)]
pub struct Term {
    pub op: Op,
    pub site: PassageText,
}

/// Activation, cash and time remain separate outputs. A review is not a zero
/// payment. A termination can return the holder's consideration, not the fee.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Effect {
    RemainOpen,
    Review,
    Void,
    Pay { yes: Id, no: Option<Id> },
    Return { consideration: Id },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Clock {
    Determination,
    Expiration,
    LastComponentSettlement,
    LatestComponentExpiration,
    LatestPossibleResolution,
    Publication,
    Settlement,
    Release,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Timing {
    pub site: PassageText,
    pub from: Clock,
    pub to: Clock,
    pub relation: Temporal,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Temporal {
    Upon,
    NotBefore,
    Deadline { days: u64, business: bool },
    AsPracticable,
    StrictlyBefore,
}

#[derive(Clone)]
pub struct Clause {
    pub site: PassageText,
    pub when: Id,
    pub effect: Effect,
    pub timing: Vec<Timing>,
    /// Clause indices, not positions in a presorted list of priorities.
    pub overrides: Vec<usize>,
}

/// Binding requirements of the learned population operator. Zero is an
/// explicit count, never an interpretation of an absent declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Population {
    OrderedPair,
    Every,
    ProperRank,
    General,
}

/// An activation names an applicable provision, not a permission to trade.
/// For example, a netting bar is active while a prerequisite is pending.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Qualification {
    Required(String),
    Activation(String),
}

/// A cited calendar date on a governing document with optional semantic role (e.g. `not_before`).
#[derive(Clone)]
pub struct Dated {
    pub site: PassageText,
    pub date: PassageText,
    pub day: crate::calendar::Day,
    pub role: Option<String>,
}

#[derive(Clone)]
pub struct Plan {
    pub dates: Vec<Dated>,
    pub root: exact::schema::SourceVersion,
    /// Two independent anchors: acceptance of pre-expiration corrections
    /// and exclusion of post-expiration ones. Neither settles exact equality.
    pub correction_cut: Option<(PassageText, PassageText)>,
    pub terms: Vec<Term>,
    pub population: Population,
    pub clauses: Vec<Clause>,
    /// Inputs naming world facts required by the source, with their meanings.
    /// E.g. the decision to review and the value awarded are distinct slots.
    pub facts: BTreeMap<Id, String>,
    pub eligibility: BTreeMap<Qualification, Id>,
    pub evidence: Vec<PassageText>,
}

pub struct Program {
    pub dates: Vec<Dated>,
    pub root: exact::schema::SourceVersion,
    pub correction_cut: Option<(PassageText, PassageText)>,
    pub circuit: Circuit,
    pub parameters: Parameters,
    pub(super) eligibility: BTreeMap<Qualification, Slot>,
    pub(super) branches: Vec<Clause>,
    pub(super) projection: Vec<exact::circuit::Output>,
    pub facts: BTreeMap<Id, String>,
    /// Public reverse incidence of every term, including sorting wires which
    /// were not retained. Dropping a low value does not drop a legal dependency.
    pub provenance: Vec<(PassageText, std::ops::Range<usize>)>,
    pub evidence: Vec<PassageText>,
}

impl Program {
    /// Negative test only: a stated lower bound disqualifies earlier issue
    /// dates. Passing cannot establish a mandate. Compare on the stated
    /// calendar, not the date of an arbitrary UTC rendering of the receipt.
    pub fn excludes_issue_on(&self, day: crate::calendar::Day) -> Result<bool, String> {
        let mut excluded = false;
        for event in &self.dates {
            // classified(wire_fact): canonical calendar lower-bound role label
            excluded |= event.role.as_deref() == Some("not_before") && day < event.day;
        }
        Ok(excluded)
    }
}

#[derive(Clone)]
enum Values {
    One(Slot),
    Many(Vec<Slot>),
}
impl Values {
    fn scalar(&self) -> Result<Slot, String> {
        match self {
            Self::One(i) => Ok(*i),
            Self::Many(_) => Err("unreduced vector".into()),
        }
    }
    fn vector(&self) -> Result<&[Slot], String> {
        match self {
            Self::Many(xs) => Ok(xs),
            Self::One(_) => Err("expected a vector".into()),
        }
    }
}
fn lift<const N: usize>(
    args: [&Values; N],
    mut f: impl FnMut([Slot; N]) -> Result<Slot, String>,
) -> Result<Values, String> {
    let mut width = None;
    for v in args {
        if let Values::Many(xs) = v {
            if width.replace(xs.len()).is_some_and(|n| n != xs.len()) {
                return Err("unaligned operands".into());
            }
        }
    }
    let mut at = |i| {
        f(args.map(|v| match v {
            Values::One(x) => *x,
            Values::Many(xs) => xs[i],
        }))
    };
    match width {
        None => Ok(Values::One(at(0)?)),
        Some(n) => Ok(Values::Many((0..n).map(at).collect::<Result<_, _>>()?)),
    }
}
fn get(values: &[Values], i: Id) -> Result<&Values, String> {
    values
        .get(i)
        .ok_or_else(|| format!("forward or foreign reference {i}"))
}
fn scalar(values: &[Values], i: Id) -> Result<Slot, String> {
    get(values, i)?.scalar()
}

fn external(id: Id, sort: Sort) -> Field {
    match sort {
        Sort::Flag => Field::Fact(id),
        Sort::Scalar => Field::Amount(id),
    }
}

fn lower(
    index: Id,
    op: &Op,
    p: Parameters,
    values: &[Values],
    b: &mut Builder,
    outputs: &mut Vec<(Slot, Sort)>,
) -> Result<Values, String> {
    let at = |i| get(values, i);
    let col = |field: fn(usize) -> Field| {
        (0..p.arity)
            .map(|i| b.port(field(i)))
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(match op {
        Op::Selected => Values::Many(col(Field::Selected)?),
        Op::SelectedAt(i) => Values::One(b.port(Field::Selected(*i))?),
        Op::Determined => Values::Many(col(Field::Determined)?),
        Op::External(sort) => Values::One(b.port(external(index, *sort))?),
        Op::Count(c) => Values::One(b.count(p.count(*c)?)?),
        Op::Scalar(x) => Values::One(b.scalar(x.clone())?),
        Op::Flag(x) => Values::One(b.flag(*x)?),
        Op::Index(i, j) => Values::One(
            *at(*i)?
                .vector()?
                .get(*j)
                .ok_or("member outside population")?,
        ),
        Op::Indicator(i) => lift([at(*i)?], |[x]| b.indicator(x))?,
        Op::Neg(i) => lift([at(*i)?], |[x]| b.neg(x))?,
        Op::Not(i) => lift([at(*i)?], |[x]| b.not(x))?,
        Op::Le(i, j) => lift([at(*i)?, at(*j)?], |[x, y]| b.le(x, y))?,
        Op::Combine(op, i, j) => lift([at(*i)?, at(*j)?], |[x, y]| b.combine(*op, x, y))?,
        Op::Choose(i, j, k) => lift([at(*i)?, at(*j)?, at(*k)?], |[x, y, z]| b.choose(x, y, z))?,
        Op::DivOr(i, j, k) => lift([at(*i)?, at(*j)?, at(*k)?], |[x, y, z]| b.divide(x, y, z))?,
        Op::Round(i, mode, q) => lift([at(*i)?], |[x]| b.round(x, *mode, q.clone()))?,
        Op::Rank {
            input,
            descending,
            start,
            end,
        } => {
            let mut xs = at(*input)?.vector()?.to_vec();
            let lo = p.count(*start)?;
            let hi = p.count(*end)?;
            if lo >= hi || hi > xs.len() {
                return Err("invalid rank interval".into());
            }
            b.order(&mut xs, *descending)?;
            outputs.extend(xs.iter().map(|&x| (x, Sort::Scalar)));
            Values::Many(xs[lo..hi].to_vec())
        }
        Op::Fold(kind, i) => Values::One(b.fold(*kind, at(*i)?.vector()?)?),
        Op::RankFold {
            kind,
            input,
            descending,
            keep,
        } => Values::One(b.rank_fold(
            *kind,
            at(*input)?.vector()?,
            *descending,
            p.count(*keep)?,
            outputs,
        )?),
    })
}

impl Plan {
    pub fn compile(&self, p: Parameters) -> Result<Program, String> {
        if p.arity == 0 || p.misses.is_some_and(|n| n >= p.arity) || self.clauses.is_empty() {
            return Err("empty criterion or population".into());
        }
        let allowed = match self.population {
            Population::OrderedPair => p.arity == 2 && p.misses.is_none(),
            // classified(wire_fact): multi-leg combination requires at least two legs
            Population::Every => p.arity >= 2 && p.misses.is_none_or(|m| m == 0),
            Population::ProperRank => p.misses.is_some_and(|m| m > 0),
            Population::General => true,
        };
        if !allowed {
            return Err("declared arity or allowance contradicts governing population".into());
        }
        let mut fields = BTreeSet::new();
        let mut fact_names = BTreeSet::new();
        for (i, t) in self.terms.iter().enumerate() {
            match t.op {
                Op::Selected => fields.extend((0..p.arity).map(Field::Selected)),
                Op::SelectedAt(k) => {
                    if k >= p.arity {
                        return Err("foreign settlement member".into());
                    }
                    fields.insert(Field::Selected(k));
                }
                Op::Determined => fields.extend((0..p.arity).map(Field::Determined)),
                Op::External(sort) => {
                    let name = self.facts.get(&i).ok_or("unnamed external fact")?;
                    if name.is_empty() || !fact_names.insert(name) {
                        return Err("empty or duplicate external name".into());
                    }
                    fields.insert(external(i, sort));
                }
                Op::Scalar(_)
                | Op::Flag(_)
                | Op::Count(_)
                | Op::Indicator(_)
                | Op::Not(_)
                | Op::Neg(_)
                | Op::Le(..)
                | Op::Combine(..)
                | Op::Choose(..)
                | Op::DivOr(..)
                | Op::Round(..)
                | Op::Index(..)
                | Op::Rank { .. }
                | Op::Fold(..)
                | Op::RankFold { .. } => {}
            }
        }
        if fact_names.len() != self.facts.len() {
            return Err("foreign input name".into());
        }
        let mut b = Builder::new(fields)?;
        let mut v = Vec::new();
        let mut outputs = Vec::new();
        let mut provenance = Vec::new();
        for (i, t) in self.terms.iter().enumerate() {
            let start = b.slots();
            v.push(lower(i, &t.op, p, &v, &mut b, &mut outputs)?);
            provenance.push((t.site.clone(), start..b.slots()));
        }
        let eligibility = self
            .eligibility
            .iter()
            .map(|(key, &i)| scalar(&v, i).map(|slot| (key.clone(), slot)))
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        outputs.extend(eligibility.values().map(|&x| (x, Sort::Flag)));
        let mut prior = vec![Vec::new(); self.clauses.len()];
        for (i, c) in self.clauses.iter().enumerate() {
            for &j in &c.overrides {
                prior.get_mut(j).ok_or("foreign priority edge")?.push(i);
            }
        }
        let mut branches = Vec::new();
        for (i, c) in self.clauses.iter().enumerate() {
            let start = b.slots();
            let mut guard = scalar(&v, c.when)?;
            let mut stack = prior[i].clone();
            let mut seen = BTreeSet::new();
            while let Some(j) = stack.pop() {
                if j == i {
                    return Err("cyclic precedence".into());
                }
                if seen.insert(j) {
                    let superior = scalar(&v, self.clauses[j].when)?;
                    let no = b.flag(false)?;
                    guard = b.choose(superior, no, guard)?;
                    stack.extend(&prior[j]);
                }
            }
            outputs.push((guard, Sort::Flag));
            let mut payment = |id| -> Result<Slot, String> {
                let slot = scalar(&v, id)?;
                outputs.push((slot, Sort::Scalar));
                Ok(slot)
            };
            let effect = match c.effect {
                Effect::Pay { yes, no } => Effect::Pay {
                    yes: payment(yes)?,
                    no: no.map(payment).transpose()?,
                },
                Effect::Return { consideration } => Effect::Return {
                    consideration: payment(consideration)?,
                },
                Effect::Void | Effect::Review | Effect::RemainOpen => c.effect.clone(),
            };
            branches.push(Clause {
                when: guard,
                effect,
                ..c.clone()
            });
            provenance.push((c.site.clone(), start..b.slots()));
        }
        let projection = super::projection::outputs(&eligibility, &branches);
        let program = Program {
            projection,
            dates: self.dates.clone(),
            root: self.root.clone(),
            correction_cut: self.correction_cut.clone(),
            circuit: b.finish(&outputs)?,
            parameters: p,
            eligibility,
            branches,
            facts: self.facts.clone(),
            provenance,
            evidence: self.evidence.clone(),
        };
        if !matches!(
            program.validate(),
            exact::certificate::Verdict::Established { .. }
        ) {
            return Err("kernel refused compiled projection".into());
        }
        Ok(program)
    }
}
