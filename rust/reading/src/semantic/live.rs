//! System One on the tape: the fold the decider calls once per receipt (`ACCEPTANCE.md` D2–D4).
//! It reads every listing from what its venue declares and the governing texts its declaration
//! carries, compiles each construction's payout program from the determinations the tape
//! records, and states all of it in the [`CredalEGraph`] as clause deltas. The graph at a cut is
//! a function of the tape up to that cut, so replay rebuilds it exactly.
//!
//! - A listing's **family** is its issuer (the source constituting it) and the categorical terms
//!   it declares (each parameter whose value is a named quantity or a flag, by name and value).
//!   A declared number is a **coordinate** of the family once two of its listings declare it
//!   differently: a strike is, a notional value every listing shares is not, and a number the
//!   text happens to write that equals a constant (a "1" in "Dec 1") is no coordinate. A
//!   listing's **construction** is its family and which of the family's coordinates its governing
//!   text writes as a numeral. Its listings differ in those numbers and in nothing their
//!   declarations tell apart.
//! - A construction's **programs** are the version space its determinations leave
//!   ([`VersionSpace`]). Each determination is a trial: its history is the value the venue states
//!   the determination rests on, each declared number the construction's texts write, and their
//!   differences; its award is what one contract paid. A construction no determination has
//!   reached has no program, and a listing of it is counted as such, never read as another's.
//!   Every listing of one construction pays by the same one of its programs.
//! - A listing's **governing text** is its declared texts in parameter order, as one layer named
//!   by its digest; its **observation** is that layer. Listings of one construction, declared
//!   under the same agreements, whose texts are the same bytes outside the numbers every program
//!   of their construction reads, read one observation by their texts: certified. Listings under
//!   one agreement of a kind under which, for their issuer, every pair both determined stated one
//!   value, read one observation by that history: credal, with its counts. One pair stating two
//!   values refutes the kind, and its unifications are withdrawn.
//! - A listing is **read** at tick zero, before anything about it settles: as the program its
//!   declared terms compile where they compile one (certified); otherwise as its construction's
//!   programs where its construction's determinations have left any; otherwise as every program
//!   its issuer already pays by that reads only what its texts write. Where two or more programs
//!   remain, the reader ([`Weigh`]) weighs them from the listing's governing text: its declared
//!   texts and every page of each governing document it names that the view holds. A tick-zero
//!   reading among its issuer's programs is credal, counted on the listings of that issuer it
//!   was made for that have since settled: a settlement none of its programs pays is a
//!   disagreement.
//! - Every settlement teaches ([`Lesson`]): a determination that narrows or revises its
//!   construction's programs is a choice among them over the listing's texts, and every
//!   determination is a choice among the programs its issuer pays by, read over the listing's
//!   texts, those paying what was paid against those that would have paid otherwise.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use exact::amount::ScalarExpr as E;
use exact::num::{Cmp, Mag, PosMag, Q, Sign};
use exact::schema::ParamValue;
use exact::unit::{Denominator, Dimension};
use sha2::{Digest, Sha256};
use view::{Event, Listing, PayoutFix, SourceResolution, View};

use crate::align::tokens;
use crate::corpus::Document;
use crate::formula::synthesis::{Narrowing, Source, Trial, VersionSpace};
use crate::formula::{Awards, Bindings, Clock, Flow, FlowKey, Graph, Requirement, ValueExpr};
use crate::outcome::{Compiler, Settlement};
use crate::quantity::quantity;
use crate::safetensors::hex;
use crate::semantic::determination::{
    number_text, port_name, ports, program_edges, Port, READING_TASK, TASK,
};
use crate::semantic::egraph::{
    exact_credal_weights, Allowed, ClaimKey, ClauseId, CoordSpan, CredalAlternative, CredalEGraph,
    HyperEdge, HyperEdgeKind, LoweredJointRelation, Stratum, WallAuthority,
};
use crate::semantic::execution::{derive_supervision, CandidateInterpretation, ObservedHistory};
use crate::semantic::graph::{ByteSpan, GraphChoice, TypedEdge};
use crate::semantic::observed::{Observed, ObservedCensus};
use crate::source_text::{PassageText, SourceText};

/// An agreement a listing is declared under, by registry and code.
type Parent = (String, String);

/// What a listing's declaration says that the fold reads.
#[derive(Clone, PartialEq, Eq)]
struct Read {
    claim: ClaimKey,
    pool: String,
    /// The categorical terms it declares: (parameter, value), sorted.
    terms: Vec<(String, String)>,
    /// The agreements it is declared under, sorted.
    parents: Vec<Parent>,
    /// Its governing text: its declared texts in parameter order, as one layer.
    text: String,
    /// Every number it declares, by parameter.
    scalars: Vec<(String, Q)>,
    /// Every numeral its governing text writes, and where.
    numerals: Vec<(Q, Range<usize>)>,
    /// The governing documents it names, by registry and code.
    sources: Vec<(String, String)>,
    /// The legs it declares it is a combination of, in the venue's order: each leg's listing,
    /// and whether the combination takes its paying side.
    legs: Vec<(ClaimKey, bool)>,
}

/// A declared number the governing text writes: the parameter, its value, and the first span
/// that writes it.
type Written = (String, Q, Range<usize>);

impl Read {
    fn layer(&self) -> String {
        digest(self.text.as_bytes())
    }

    fn family(&self) -> (String, Vec<(String, String)>) {
        (self.pool.clone(), self.terms.clone())
    }

    /// The family's coordinates this listing's governing text writes, in parameter order.
    fn written(&self, coordinates: &BTreeSet<String>) -> Vec<Written> {
        let mut out: Vec<Written> = Vec::new();
        for (name, value) in &self.scalars {
            if !coordinates.contains(name) || out.iter().any(|(n, _, _)| n == name) {
                continue;
            }
            if let Some((_, span)) = self.numerals.iter().find(|(q, _)| q == value) {
                out.push((name.clone(), value.clone(), span.clone()));
            }
        }
        out
    }

    fn construction(&self, written: &[Written]) -> String {
        let terms: Vec<String> = self.terms.iter().map(|(k, v)| format!("{k}={v}")).collect();
        let names: Vec<&str> = written.iter().map(|(k, _, _)| k.as_str()).collect();
        format!(
            "{} | {} | writes {}",
            self.pool,
            terms.join(", "),
            names.join(", ")
        )
    }

    /// The listing's coordinates: its observation, and the span writing each number.
    fn coords(&self, written: &[Written]) -> Result<Vec<CoordSpan>, String> {
        let layer = self.layer();
        let mut out = vec![CoordSpan::new(
            layer.clone(),
            ByteSpan::new(0, self.text.len())?,
        )?];
        for (_, _, span) in written {
            out.push(CoordSpan::new(
                layer.clone(),
                ByteSpan::new(span.start, span.end)?,
            )?);
        }
        Ok(out)
    }

    fn clause(&self) -> Result<ClauseId, String> {
        ClauseId::new(self.layer(), ByteSpan::new(0, self.text.len())?)
    }
}

/// A listing's construction, its agreements and its governing text with every numeral taken out.
fn skeleton_of(construction: &str, read: &Read) -> String {
    let mut text = String::new();
    let mut at = 0;
    for (_, span) in &read.numerals {
        if span.start < at {
            continue;
        }
        text.push_str(&read.text[at..span.start]);
        text.push('\u{0}');
        at = span.end;
    }
    text.push_str(&read.text[at..]);
    let parents: Vec<String> = read.parents.iter().map(|(r, c)| format!("{r} {c}")).collect();
    digest(format!("{construction}\u{0}{}\u{0}{text}", parents.join("\u{1}")).as_bytes())
}

/// Why a listing is not read.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Unread {
    /// A name or a text that is not UTF-8.
    NotUtf8,
    /// The declaration carries no governing text.
    NoText,
}

/// Why a determination is not a trial.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Untried {
    Disputed,
    /// The payout is not stated in an asset per contract.
    Unit,
    /// The venue states no value the determination rests on.
    Unstated,
    /// The value it states is a word, not a number.
    Word,
}

fn utf8(bytes: &[u8]) -> Result<String, Unread> {
    match String::from_utf8(bytes.to_vec()) {
        Ok(s) => Ok(s),
        Err(_) => Err(Unread::NotUtf8),
    }
}

fn scoped(id: &exact::name::Scoped) -> Result<(String, String), Unread> {
    Ok((utf8(id.registry())?, utf8(id.code())?))
}

/// Read a listing's declaration.
fn read(listing: &Listing) -> Result<Read, Unread> {
    let (registry, code) = scoped(listing.agreement.id())?;
    let (source_registry, source_code) = scoped(listing.constituting_source.id())?;
    let mut terms = Vec::new();
    let mut parents = Vec::new();
    let mut texts = Vec::new();
    let mut scalars = Vec::new();
    let mut sources = Vec::new();
    for p in &listing.params {
        let name = utf8(p.quantity.id().code())?;
        match &p.value {
            ParamValue::Quantity { quantity } => {
                let (r, c) = scoped(quantity.id())?;
                terms.push((name, format!("{r} {c}")));
            }
            ParamValue::Flag { value } => terms.push((name, value.to_string())),
            ParamValue::Agreement { agreement } => parents.push(scoped(agreement.id())?),
            ParamValue::Inline { text, .. } => texts.push((name, utf8(text.bytes())?)),
            ParamValue::Scalar { value } => scalars.push((name, value.clone())),
            ParamValue::Source { source } => sources.push(scoped(source.id())?),
            ParamValue::Instant { .. } | ParamValue::Asset { .. } | ParamValue::Legs { .. } => {}
        }
    }
    sources.sort();
    sources.dedup();
    let mut legs = Vec::with_capacity(listing.legs.len());
    for leg in &listing.legs {
        let (leg_registry, leg_code) = scoped(leg.instrument.id())?;
        legs.push((
            ClaimKey {
                registry: leg_registry,
                code: leg_code,
            },
            leg.sign == Sign::Pos,
        ));
    }
    terms.sort();
    terms.dedup();
    parents.sort();
    parents.dedup();
    texts.sort();
    texts.dedup();
    scalars.sort_by(|a, b| a.0.cmp(&b.0));
    if texts.is_empty() {
        return Err(Unread::NoText);
    }
    // One layer: each text under its parameter's name, in parameter order.
    let mut text = String::new();
    for (name, body) in &texts {
        text.push_str(name);
        text.push('\n');
        text.push_str(body);
        text.push('\n');
    }
    // The numerals the layer writes, in order.
    let mut numerals: Vec<(Q, Range<usize>)> = Vec::new();
    for t in tokens(&text) {
        if !t.numeric {
            continue;
        }
        if let Some(q) = text.get(t.span.clone()).and_then(quantity) {
            numerals.push((q, t.span));
        }
    }
    Ok(Read {
        claim: ClaimKey { registry, code },
        pool: format!("{source_registry} {source_code}"),
        terms,
        parents,
        text,
        scalars,
        numerals,
        sources,
        legs,
    })
}

/// The parameter a venue states a combination's allowed leg misses under.
const ALLOWED_LEG_MISSES: &str = "allowed_leg_misses";

/// What a combination pays as a function of its legs, where each leg pays a share of one: the
/// product over its legs of the leg's payout where it takes the paying side and one less it
/// where it takes the other, or, where the venue allows `misses` legs to miss, one when at most
/// that many legs miss. The program reads `leg{i}`, the payout of leg `i`. Every one of 101,299
/// settled Kalshi combinations with all legs settled paid by this law (14 December 2026), the
/// 491 with a fractionally settled leg included.
fn combination_program(legs: &[(ClaimKey, bool)], misses: &Q, key: FlowKey, evidence: Vec<PassageText>) -> Result<Graph, String> {
    let c = |q: Q| E::Const { value: q };
    let hit = |i: usize, yes: bool| -> ValueExpr {
        let leg = E::Input {
            name: format!("leg{i}"),
        };
        if yes {
            leg
        } else {
            E::Add {
                a: Box::new(c(Q::one())),
                b: Box::new(E::Neg { a: Box::new(leg) }),
            }
        }
    };
    let mut hits = legs.iter().enumerate().map(|(i, (_, yes))| hit(i, *yes));
    let first = hits.next().ok_or("a combination of no leg")?;
    let amount = if misses.is_zero() {
        hits.fold(first, |acc, h| E::Mul {
            a: Box::new(acc),
            b: Box::new(h),
        })
    } else {
        let total = hits.fold(first, |acc, h| E::Add {
            a: Box::new(acc),
            b: Box::new(h),
        });
        let count = u64::try_from(legs.len()).map_err(|_| "a leg count")?;
        let needed = Q::from_u64(count).sub(misses);
        E::IfLe {
            a: Box::new(c(needed)),
            b: Box::new(total),
            when_le: Box::new(c(Q::one())),
            otherwise: Box::new(c(Q::zero())),
        }
    };
    Ok(Graph {
        requirements: vec![Requirement {
            obligation: key.obligation.clone(),
            when: c(Q::one()),
            evidence: evidence.clone(),
        }],
        flows: vec![Flow {
            key,
            when: c(Q::one()),
            amount,
            evidence,
        }],
    })
}

/// The output port a determination's payout fills: one contract's settlement, in its asset.
fn payout_key(asset: &exact::name::Asset) -> Result<FlowKey, Unread> {
    let (r, c) = scoped(asset.id())?;
    Ok(FlowKey {
        obligation: "settlement".into(),
        asset: (r.into_bytes(), c.into_bytes()),
        observation: Clock::Event("determination".into()),
        due: Clock::Event("payment".into()),
    })
}

/// A determination as a trial of its listing's construction, with the value it rests on.
fn trial(written: &[Written], fix: &PayoutFix) -> Result<Result<(Trial, String), Untried>, String> {
    if fix.disputed {
        return Ok(Err(Untried::Disputed));
    }
    let asset = match (fix.unit.numerator(), fix.unit.denominator()) {
        (
            Dimension::Asset { asset },
            Denominator::Of {
                dimension: Dimension::Count,
            },
        ) => asset,
        (
            Dimension::Asset { .. }
            | Dimension::Nanoseconds
            | Dimension::Ratio
            | Dimension::Probability
            | Dimension::Count,
            Denominator::One | Denominator::Of { .. },
        ) => return Ok(Err(Untried::Unit)),
    };
    let Some(stated) = &fix.stated_underlying else {
        return Ok(Err(Untried::Unstated));
    };
    let Some(value) = &stated.value else {
        return Ok(Err(Untried::Word));
    };
    let mut history = Bindings::new();
    history.insert(port_name(Port::Stated), value.clone());
    for (k, (_, number, _)) in written.iter().enumerate() {
        history.insert(port_name(Port::Slot(k)), number.clone());
        history.insert(port_name(Port::LessSlot(k)), value.sub(number));
    }
    let key = match payout_key(asset) {
        Ok(k) => k,
        Err(_) => return Ok(Err(Untried::Unit)),
    };
    let awards: Awards = BTreeMap::from([(key, fix.unit.quantity(&fix.value))]);
    Ok(Ok((Trial { history, awards }, stated.text.clone())))
}

/// The literals a construction's programs may use: its first determined listing's governing text,
/// every declared number it writes taken out (those are coordinates of each trial), and every
/// numeral some other listing of the construction does not also write.
fn source_of(
    read: &Read,
    written: &[Written],
    literals: Option<&BTreeSet<String>>,
) -> Result<Source, String> {
    let document = Document::field(
        b"listing governing text",
        read.layer().as_bytes(),
        Arc::from(read.text.as_bytes()),
    )
    .map_err(|e| format!("{e:?}"))?;
    let text = SourceText::read(&document).map_err(|e| format!("{e:?}"))?;
    let mut varying: Vec<PassageText> = Vec::new();
    for (_, _, span) in written {
        varying.push(text.cite(1, span.clone()).map_err(|e| format!("{e:?}"))?);
    }
    for (q, span) in &read.numerals {
        if literals.is_some_and(|shared| !shared.contains(&number_text(q))) {
            varying.push(text.cite(1, span.clone()).map_err(|e| format!("{e:?}"))?);
        }
    }
    Source::read_outside(&[&text], &varying)
}

/// The program a listing's declared terms compile, where they compile one over the value it pays
/// on: one contract's award as the declared measured shape pays it at each value, cited to the
/// term's passages, with the term as its authority. An award the venue may substitute within its
/// limits, or that a rescheduling past its last date replaces, is not a function of that value
/// alone, so it compiles no program here.
fn declared_program(settlement: &Settlement) -> Result<Result<(Graph, WallAuthority), String>, String> {
    let Some(m) = settlement.measurement() else {
        return Ok(Err("its terms declare no measured award".into()));
    };
    if m.determination.is_some() || m.delayed.is_some() {
        return Ok(Err("the venue may substitute or reschedule its award".into()));
    }
    let Some(witness) = settlement.witnesses.first() else {
        return Ok(Err("its terms cite no passage".into()));
    };
    let evidence: Vec<PassageText> = witness.passages.to_vec();
    let key = match payout_key(&settlement.asset) {
        Ok(k) => k,
        Err(_) => return Ok(Err("its payout asset is not named in UTF-8".into())),
    };
    let x = || E::Input {
        name: port_name(Port::Stated),
    };
    let c = |q: &Q| E::Const { value: q.clone() };
    let n = &m.normal;
    let knot = &n.piece.start_knot;
    let from_knot = || E::Add {
        a: Box::new(x()),
        b: Box::new(c(&knot.neg())),
    };
    let left: ValueExpr = E::Add {
        a: Box::new(c(&n.left_limit)),
        b: Box::new(E::Mul {
            a: Box::new(c(&n.left_slope)),
            b: Box::new(from_knot()),
        }),
    };
    let right: ValueExpr = E::Add {
        a: Box::new(c(&n.piece.right_limit)),
        b: Box::new(E::Mul {
            a: Box::new(c(&n.piece.slope)),
            b: Box::new(from_knot()),
        }),
    };
    // At most the knot: at it, or to its left; above it, to its right.
    let amount: ValueExpr = E::IfLe {
        a: Box::new(x()),
        b: Box::new(c(knot)),
        when_le: Box::new(E::IfLe {
            a: Box::new(c(knot)),
            b: Box::new(x()),
            when_le: Box::new(c(&n.piece.at_knot)),
            otherwise: Box::new(left),
        }),
        otherwise: Box::new(right),
    };
    let program = Graph {
        requirements: vec![Requirement {
            obligation: key.obligation.clone(),
            when: E::Const { value: Q::one() },
            evidence: evidence.clone(),
        }],
        flows: vec![Flow {
            key,
            when: E::Const { value: Q::one() },
            amount,
            evidence,
        }],
    };
    Ok(Ok((
        program,
        WallAuthority::VenueEnforced {
            source: format!("{} {}", settlement.origin, settlement.term_id),
        },
    )))
}

/// One construction as its determinations met it.
struct Construction {
    /// The issuer whose programs it adds to.
    pool: String,
    space: Option<VersionSpace>,
    unexplained: Option<String>,
    members: BTreeSet<ClaimKey>,
    /// The numerals every listing of it writes: the only literals its programs may use. A
    /// number that differs from one listing to the next (a date, a strike) is never a literal.
    literals: Option<BTreeSet<String>>,
    /// Its determinations, by record, for a rebuild when one is revised.
    trials: BTreeMap<(Record, ClaimKey), Trial>,
    /// Its listings whose declared program a recorded settlement contradicted: while any is, no
    /// listing of it is read as its declared program (D4).
    contradicted: BTreeSet<ClaimKey>,
    /// How many of its family's coordinates its text writes, and which of them any of its
    /// programs reads: its strikes, kept as its programs change.
    slots: usize,
    strikes: BTreeSet<usize>,
}

/// The numbers any of these programs reads, among `slots`: the payout's parameters. Programs a
/// construction's determinations leave can read different ones (a bucket whose cap is always one
/// above its floor is paid by a program of either), so each counts.
fn strikes_of(programs: &[Graph], slots: usize) -> BTreeSet<usize> {
    let table = ports(slots);
    let mut strikes = BTreeSet::new();
    for g in programs {
        for name in g.ports() {
            match table.get(name) {
                Some(Port::Slot(k) | Port::LessSlot(k) | Port::IsSlot(k)) => {
                    strikes.insert(*k);
                }
                Some(Port::Stated) | None => {}
            }
        }
    }
    strikes
}

/// Whether the numerals of one position restate a strike: across the listings, each given as
/// what it writes there and its strike values, the numeral is one affine image `a·s + b` of one
/// of the strikes, with the same nonzero `a` and the same `b` for every listing (a subtitle
/// writing "$38,600 or above" of a strike of 38599.99). Established only over three distinct
/// strike values at least: two points fit any line. Such a position moves only as the strike
/// moves, so it names nothing the strike does not.
fn follows_a_strike(column: &[(&Q, &[Q])]) -> bool {
    let strikes = match column.iter().map(|(_, s)| s.len()).min() {
        Some(n) => n,
        None => return false,
    };
    for j in 0..strikes {
        let Some((v1, s1)) = column.first().map(|(v, s)| (*v, &s[j])) else {
            return false;
        };
        let Some((v2, s2)) = column.iter().map(|(v, s)| (*v, &s[j])).find(|(_, s)| *s != s1) else {
            continue;
        };
        let (sign, size) = match s2.sub(s1) {
            Q::Of { sign, size } => (sign, size),
            Q::Zero => continue,
        };
        let a = v2.sub(v1).over(sign, &size);
        if a.is_zero() {
            continue;
        }
        let b = v1.sub(&a.mul(s1));
        let distinct: BTreeSet<String> = column.iter().map(|(_, s)| number_text(&s[j])).collect();
        // classified(wire_fact): two points fit any line; a third establishes one
        if distinct.len() >= 3 && column.iter().all(|(v, s)| **v == a.mul(&s[j]).add(&b)) {
            return true;
        }
    }
    false
}

/// The listings of one skeleton, and which numeral positions name what they observe.
#[derive(Default)]
struct Skeleton {
    members: BTreeSet<ClaimKey>,
    observed: Vec<bool>,
}

impl Construction {
    fn programs(&self) -> &[Graph] {
        match (&self.space, &self.unexplained) {
            (Some(space), None) => space.graphs(),
            (Some(_) | None, Some(_)) | (None, None) => &[],
        }
    }
}

/// One listing as the fold holds it.
struct Listed {
    read: Read,
    /// The family's coordinates its text writes.
    written: Vec<Written>,
    construction: String,
    /// Its construction, its agreements and its governing text with every numeral taken out: the
    /// listings sharing it are the same words, numeral for numeral in the same places.
    skeleton: String,
    /// Its determination: the record it came in, its trial, and the stated value's text.
    determined: Option<(Mag, Trial, String)>,
    /// The program its declared terms compile, with the term as its authority.
    declared: Option<(Graph, WallAuthority)>,
    /// Every page of each governing document it names that the view holds: layer and text.
    governing: Vec<(String, String)>,
    /// The latest record its declaration and governing documents were stated at.
    evidence: Mag,
    /// What it pays as a function of the legs it declares, where it declares any and its terms
    /// compile its payout asset.
    combination: Option<Graph>,
}

impl Listed {
    /// The text layers it is read over, by name and length: its declared texts, then its
    /// governing pages.
    fn layers(&self) -> Vec<(String, usize)> {
        let mut out = vec![(self.read.layer(), self.read.text.len())];
        for (layer, text) in &self.governing {
            out.push((layer.clone(), text.len()));
        }
        out
    }

    /// Its text layers by name, for a reader.
    fn bodies(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        out.insert(self.read.layer(), self.read.text.clone());
        for (layer, text) in &self.governing {
            out.insert(layer.clone(), text.clone());
        }
        out
    }

    /// Each number its texts write, in order, as the span that writes it.
    fn slots(&self) -> Result<Vec<(String, ByteSpan)>, String> {
        let layer = self.read.layer();
        self.written
            .iter()
            .map(|(_, _, span)| Ok((layer.clone(), ByteSpan::new(span.start, span.end)?)))
            .collect()
    }

    /// A program's edges over its texts, where the program reads only what its texts write.
    fn edges(&self, program: &Graph) -> Result<Vec<TypedEdge>, String> {
        let layers = self.layers();
        let named: Vec<(&str, usize)> = layers.iter().map(|(l, n)| (l.as_str(), *n)).collect();
        program_edges(program, &named, &self.slots()?)
    }
}

/// The kind of inferred reading a tick-zero reading among an issuer's programs is.
fn tick_zero_kind(pool: &str) -> String {
    format!("tick-zero reading among the programs of {pool}")
}

/// Whether a program pays what a trial's determination paid.
fn pays(program: &Graph, trial: &Trial) -> bool {
    match program.evaluate(&trial.history) {
        Ok(awards) => awards == trial.awards,
        Err(_) => false,
    }
}

/// What weighs a listing's candidate readings: a versioned reader over its governing text.
pub trait Weigh {
    /// The reader's version, stated by every reading it weighs.
    fn version(&self) -> String;
    /// The reader's probability of each alternative, each a set of edges over `bodies` (text
    /// layers by name), in the alternatives' order.
    fn weigh(
        &self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String>;
}

/// What one settlement teaches the reader: a choice among readings of a listing's governing
/// text, the record its texts were last declared at (`evidence`), the record of the
/// determination that settled which readings hold (`record`), and every text layer the choice
/// reads.
#[derive(Clone)]
pub struct Lesson {
    pub evidence: Mag,
    pub record: Mag,
    pub choice: GraphChoice,
    pub bodies: BTreeMap<String, String>,
}

/// What the fold has read, by why: nothing is dropped silently.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LiveCensus {
    pub listings: usize,
    pub unread: BTreeMap<String, usize>,
    pub determinations: usize,
    pub trials: usize,
    pub untried: BTreeMap<String, usize>,
    pub revised_determinations: usize,
    pub constructions: usize,
    pub explained_constructions: usize,
    pub unexplained_constructions: BTreeMap<String, usize>,
    /// Listings read: as their declared program, or as their construction's induced programs.
    pub readings: usize,
    /// Listings read as the program their declared terms compile (certified).
    pub declared_readings: usize,
    /// Listings whose declared program a recorded settlement contradicted.
    pub contradicted: usize,
    /// Listings whose declared terms compile no program, by why.
    pub undeclared: BTreeMap<String, usize>,
    /// Listings read at tick zero among the programs their issuer pays by.
    pub tick_zero_readings: usize,
    /// Listings whose construction no determination has reached and none of whose issuer's
    /// programs reads their texts.
    pub without_candidates: usize,
    /// Readings between two or more programs the reader weighed.
    pub weighed_readings: usize,
    /// Readings between two or more programs with no reader to weigh them: each program at
    /// one equal weight.
    pub unweighed_readings: usize,
    /// Pages of governing documents the listings read beside their declared texts.
    pub governing_pages: usize,
    /// Governing documents the view holds whose bytes yield no text, by why.
    pub unreadable_governing: BTreeMap<String, usize>,
    /// For each issuer, the settled listings once read at tick zero among its programs, and
    /// how many settled on an award none of those programs pays.
    pub tick_zero_settled: BTreeMap<String, (u64, u64)>,
    /// Lessons taught, by task.
    pub lessons: BTreeMap<String, usize>,
    /// Listings that declare legs, and those of them stated as a function of their legs.
    pub combinations: usize,
    pub combination_factors: usize,
    /// Listings whose construction no determination has reached yet.
    pub without_program: usize,
    /// Listings whose construction's determinations no program of the search language explains.
    pub unexplained: usize,
    /// Kinds of agreement (per issuer) refuted by a settled pair stating two values.
    pub refuted_kinds: usize,
    /// The search for each listing's fixing: the series tracked and what its groups' trials left.
    pub observed: ObservedCensus,
}

/// System One's fold: the hypergraph of every listing's reading, kept current per receipt.
pub struct SystemOne {
    version: String,
    graph: CredalEGraph,
    listings: BTreeMap<ClaimKey, Listed>,
    unread: BTreeMap<ClaimKey, Unread>,
    constructions: BTreeMap<String, Construction>,
    /// The listings whose governing text is each clause.
    by_clause: BTreeMap<ClauseId, BTreeSet<ClaimKey>>,
    /// The listings of each skeleton, and the positions that name their observation.
    skeletons: BTreeMap<String, Skeleton>,
    /// The listings under each agreement.
    under: BTreeMap<Parent, BTreeSet<ClaimKey>>,
    /// The first listing read of each verbatim observation and under each (issuer, agreement).
    verbatim: BTreeMap<String, ClaimKey>,
    anchors: BTreeMap<(String, Parent), ClaimKey>,
    /// For each issuer and kind of agreement: settled pairs under one agreement, and how many
    /// stated two values.
    counts: BTreeMap<(String, String), (u64, u64)>,
    /// Under each (issuer, agreement): how many of its listings are settled, and how many stated
    /// each value.
    stated_under: BTreeMap<(String, Parent), (u64, BTreeMap<String, u64>)>,
    /// The listings of each issuer and kind of agreement, so a kind refuted or newly supported
    /// restates its unifications.
    kinds: BTreeMap<(String, String), BTreeSet<ClaimKey>>,
    untried: BTreeMap<ClaimKey, Untried>,
    /// Each family: the first value each declared number took, and the numbers its listings
    /// declare differently, which are its coordinates.
    families: BTreeMap<(String, Vec<(String, String)>), Family>,
    /// The declared path's compiler: each listing's terms as the desk compiles them.
    compiler: Compiler,
    /// Why a listing's declared terms compile it no program.
    undeclared: BTreeMap<ClaimKey, String>,
    /// The reader that weighs readings between two or more programs, where there is one.
    reader: Option<Box<dyn Weigh + Send>>,
    /// The reader's weights, by the layers read and the alternatives weighed.
    weighed: BTreeMap<String, Vec<Q>>,
    /// The constructions of each issuer.
    pools: BTreeMap<String, BTreeSet<String>>,
    /// Every distinct program each issuer pays by, with how many of its constructions hold it:
    /// kept as constructions' programs change, never recounted from them.
    pool_programs: BTreeMap<String, Vec<(Graph, usize)>>,
    /// The pages of each governing document version the view holds, by digest: each page's
    /// layer name and text.
    pages: BTreeMap<String, Vec<(String, String)>>,
    unreadable_governing: BTreeMap<String, usize>,
    /// The listings that name each governing document.
    naming: BTreeMap<(String, String), BTreeSet<ClaimKey>>,
    /// The programs each listing was read as at tick zero, among its issuer's, before anything
    /// settled it.
    at_tick_zero: BTreeMap<ClaimKey, Vec<Graph>>,
    /// For each issuer: settled listings once read at tick zero, and how many settled on an
    /// award none of the programs they were read as pays.
    tick_zero: BTreeMap<String, (u64, u64)>,
    /// How each listing is read now: at tick zero among its issuer's programs, and whether a
    /// reader weighed it.
    reading_kind: BTreeMap<ClaimKey, (bool, Option<bool>)>,
    /// Listings read at tick zero none of whose issuer's programs reads their texts.
    without_candidates: BTreeSet<ClaimKey>,
    /// Lessons not yet taken, how many each task has taught, and the determinations taught.
    lessons: Vec<Lesson>,
    taught: BTreeMap<String, usize>,
    taught_records: BTreeSet<(ClaimKey, Record)>,
    /// While a transition's events fold together: the clauses to restate once at its end.
    deferred: Option<BTreeSet<ClauseId>>,
    /// The published series the tape carries, and the fixing each listing's recorded values
    /// reproduce.
    observed: Observed,
}

/// What a family's listings declare: each number's first value, and which numbers differ.
#[derive(Default)]
struct Family {
    first: BTreeMap<String, Q>,
    coordinates: BTreeSet<String>,
    members: BTreeSet<ClaimKey>,
}

impl SystemOne {
    /// A fold whose statements name `version`: the compiler and reader that state them.
    pub fn new(version: &str) -> Result<Self, String> {
        if version.is_empty() {
            return Err("System One stated by no version".into());
        }
        Ok(Self {
            version: version.to_owned(),
            graph: CredalEGraph::default(),
            listings: BTreeMap::new(),
            unread: BTreeMap::new(),
            constructions: BTreeMap::new(),
            by_clause: BTreeMap::new(),
            skeletons: BTreeMap::new(),
            under: BTreeMap::new(),
            verbatim: BTreeMap::new(),
            anchors: BTreeMap::new(),
            counts: BTreeMap::new(),
            stated_under: BTreeMap::new(),
            kinds: BTreeMap::new(),
            untried: BTreeMap::new(),
            families: BTreeMap::new(),
            compiler: Compiler::default(),
            undeclared: BTreeMap::new(),
            reader: None,
            weighed: BTreeMap::new(),
            pools: BTreeMap::new(),
            pool_programs: BTreeMap::new(),
            pages: BTreeMap::new(),
            unreadable_governing: BTreeMap::new(),
            naming: BTreeMap::new(),
            at_tick_zero: BTreeMap::new(),
            tick_zero: BTreeMap::new(),
            reading_kind: BTreeMap::new(),
            without_candidates: BTreeSet::new(),
            lessons: Vec::new(),
            taught: BTreeMap::new(),
            taught_records: BTreeSet::new(),
            deferred: None,
            observed: Observed::default(),
        })
    }

    /// The same fold, with `reader` weighing every reading between two or more programs.
    pub fn with_reader(mut self, reader: Box<dyn Weigh + Send>) -> Self {
        self.reader = Some(reader);
        self.weighed.clear();
        self
    }

    /// Each construction and how many listings it has: what the listings' declarations group
    /// them into.
    pub fn constructions(&self) -> impl Iterator<Item = (&str, usize)> {
        self.constructions
            .iter()
            .map(|(name, c)| (name.as_str(), c.members.len()))
    }

    /// Every lesson taught since the last take, in the order the settlements came.
    pub fn take_lessons(&mut self) -> Vec<Lesson> {
        std::mem::take(&mut self.lessons)
    }

    pub fn graph(&self) -> &CredalEGraph {
        &self.graph
    }

    /// The hypergraph lowered into the exact-core seam.
    pub fn lowered(&self) -> Result<LoweredJointRelation, String> {
        let mut lowered = self.graph.lower_joint_relation(&[], &Bindings::new())?;
        // A tick-zero kind's counts move with every settlement of a listing read under it. Each
        // reading carries the counts it was last stated with; the relation states the current.
        let current = |authority: &mut WallAuthority| {
            if let WallAuthority::Inferred {
                kind,
                pairs,
                disagreements,
                ..
            } = authority
            {
                for (pool, counts) in &self.tick_zero {
                    if *kind == tick_zero_kind(pool) {
                        *pairs = counts.0;
                        *disagreements = counts.1;
                    }
                }
            }
        };
        for claim in &mut lowered.claims {
            if let Some(basis) = &mut claim.basis {
                current(basis);
            }
        }
        for factor in lowered.factors.iter_mut().chain(lowered.credal_factors.iter_mut()) {
            for authority in &mut factor.authorities {
                current(authority);
            }
        }
        for claim in &mut lowered.claims {
            claim.observation_term = self.observed.term(&claim.claim, &self.version);
        }
        Ok(lowered)
    }

    /// The fixing a listing pays on, where the fold reads one, whether or not it is read as a
    /// program: what [`Self::lowered`] states on its claim.
    pub fn observation_term(&self, claim: &ClaimKey) -> Option<crate::semantic::observed::ReadFixing> {
        self.observed.term(claim, &self.version)
    }

    /// Fold every event of one transition, already applied to `view`, and restate each clause
    /// they touch once, at the end. A venue serves an hour's ladder and its determinations in
    /// one frame; restating every listing of it after each event costs the square of its size.
    pub fn apply_transition<'a>(
        &mut self,
        view: &View,
        events: impl IntoIterator<Item = &'a Event>,
    ) -> Result<(), String> {
        if self.deferred.is_some() {
            return Err("a transition folded inside another".into());
        }
        self.deferred = Some(BTreeSet::new());
        let mut outcome = Ok(());
        for event in events {
            outcome = self.apply(view, event);
            if outcome.is_err() {
                break;
            }
        }
        let touched = self.deferred.take().ok_or("a transition's clauses")?;
        outcome?;
        self.restate(&touched)
    }

    /// Fold one receipt's event, already applied to `view`.
    pub fn apply(&mut self, view: &View, event: &Event) -> Result<(), String> {
        if let Event::StreamTick { .. } = event {
            self.observed.tick(event);
            return Ok(());
        }
        if let Event::ListingDeclared { listing, .. } = event {
            return self.declared(view, listing);
        }
        if let Event::AgreementTerms { agreement, .. } = event {
            let parent = match scoped(agreement.id()) {
                Ok(p) => p,
                Err(_) => return Ok(()),
            };
            let under: Vec<ClaimKey> = self
                .under
                .get(&parent)
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            for claim in under {
                if let Some(agreement) = self.agreement_of(view, &claim) {
                    self.declared(view, &agreement)?;
                }
            }
            return Ok(());
        }
        if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = event {
            return self.determined(view, listing);
        }
        if let Event::SourceServed { source, .. } = event {
            // A governing document's bytes arrived: every listing naming it is read again, with
            // its pages, and compiled again, since a listing it completes may now bind its
            // declared program.
            let key = match scoped(source.id()) {
                Ok(k) => k,
                Err(_) => return Ok(()),
            };
            let naming: Vec<ClaimKey> = self.naming.get(&key).into_iter().flatten().cloned().collect();
            for claim in naming {
                let Some(agreement) = self.agreement_of(view, &claim) else {
                    continue;
                };
                let fresh = self
                    .listings
                    .get(&claim)
                    .map(|l| (l.read.clone(), l.written.clone()));
                self.restate_listing(view, &agreement, &claim, fresh)?;
            }
        }
        Ok(())
    }

    /// The text pages of every governing document a listing names whose bytes the view holds,
    /// each a layer named by its text's digest. A document whose bytes yield no text is counted
    /// by why.
    fn governing_pages(&mut self, view: &View, read: &Read) -> Vec<(String, String)> {
        let mut out: Vec<(String, String)> = Vec::new();
        for (registry, code) in &read.sources {
            let source = exact::name::Source::of(exact::name::Scoped::of(
                registry.as_bytes(),
                code.as_bytes(),
            ));
            let version = match view.source_resolution(&source) {
                SourceResolution::Active {
                    version,
                    has_body: true,
                    ..
                } => version,
                SourceResolution::Active { .. }
                | SourceResolution::NormativeConflict { .. }
                | SourceResolution::Unavailable { .. }
                | SourceResolution::Unacquired => continue,
            };
            let Ok(bytes) = <[u8; 32]>::try_from(version.digest.bytes()) else {
                continue;
            };
            let key = hex(&bytes);
            if !self.pages.contains_key(&key) {
                let Some(retained) = view.retained_governing_document(&version) else {
                    continue;
                };
                let document = Document::from_retained(retained);
                let pages = match SourceText::read(&document) {
                    Ok(text) => (1..=text.page_count())
                        .filter_map(|n| text.page(n))
                        .filter(|page| !page.trim().is_empty())
                        .map(|page| (digest(page.as_bytes()), page.to_owned()))
                        .collect(),
                    Err(why) => {
                        *self
                            .unreadable_governing
                            .entry(format!("{why}"))
                            .or_default() += 1;
                        Vec::new()
                    }
                };
                self.pages.insert(key.clone(), pages);
            }
            for page in self.pages.get(&key).into_iter().flatten() {
                if !out.iter().any(|(layer, _)| *layer == page.0) {
                    out.push(page.clone());
                }
            }
        }
        out
    }

    /// Every program its issuer pays by, each once.
    fn pool_programs(&self, pool: &str) -> Vec<Graph> {
        self.pool_programs
            .get(pool)
            .into_iter()
            .flatten()
            .map(|(g, _)| g.clone())
            .collect()
    }

    /// A construction's programs went from `before` to `after`: keep its issuer's distinct
    /// programs, and say whether that set changed (a program no construction of it held, or one
    /// none holds any more).
    fn pool_shift(&mut self, pool: &str, before: &[Graph], after: &[Graph]) -> bool {
        let held = self.pool_programs.entry(pool.to_owned()).or_default();
        let mut changed = false;
        for g in before {
            if let Some(i) = held.iter().position(|(h, _)| h == g) {
                if held[i].1 > 1 {
                    held[i].1 -= 1;
                } else {
                    held.remove(i);
                    changed = true;
                }
            }
        }
        for g in after {
            match held.iter().position(|(h, _)| h == g) {
                Some(i) => held[i].1 += 1,
                None => {
                    held.push((g.clone(), 1));
                    changed = true;
                }
            }
        }
        changed
    }

    /// The clauses of every listing of an issuer read at tick zero: those of its constructions
    /// no determination has given a program, to restate when its programs or its counts change.
    fn tick_zero_clauses(&self, pool: &str) -> Result<BTreeSet<ClauseId>, String> {
        let mut out = BTreeSet::new();
        for name in self.pools.get(pool).into_iter().flatten() {
            let Some(c) = self.constructions.get(name) else {
                continue;
            };
            if !c.programs().is_empty() {
                continue;
            }
            for m in &c.members {
                if let Some(l) = self.listings.get(m) {
                    out.insert(l.read.clause()?);
                }
            }
        }
        Ok(out)
    }

    /// The weight of each alternative a listing is read as: one for one alternative, else the
    /// reader's, else each one equal where no reader weighs. With the version stating them, and
    /// whether a reader weighed them.
    fn weights(
        &mut self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<(Vec<Q>, String, Option<bool>), String> {
        let n = alternatives.len();
        if n == 1 {
            return Ok((vec![Q::one()], self.version.clone(), None));
        }
        match &self.reader {
            Some(reader) => {
                let version = reader.version();
                let layers: Vec<&String> = bodies.keys().collect();
                let key = digest(format!("{version}\u{0}{layers:?}\u{0}{alternatives:?}").as_bytes());
                if let Some(w) = self.weighed.get(&key) {
                    return Ok((w.clone(), version, Some(true)));
                }
                let probs = reader.weigh(bodies, alternatives)?;
                let w = exact_credal_weights(&probs)?;
                self.weighed.insert(key, w.clone());
                Ok((w, version, Some(true)))
            }
            None => {
                let count = u64::try_from(n).map_err(|_| "an alternative count")?;
                let each = Q::from_u64_ratio(
                    Sign::Pos,
                    1,
                    PosMag::from_u64(count).ok_or("no alternative")?,
                );
                Ok((vec![each; n], self.version.clone(), Some(false)))
            }
        }
    }

    /// Fold a whole view: every listing and every determination in the order of the records that
    /// established them, through the same steps a receipt takes.
    pub fn read_view(&mut self, view: &View) -> Result<(), String> {
        let mut order: Vec<(Mag, u8, exact::name::Agreement)> = Vec::new();
        for l in view.resolved_listings() {
            let Some(first) = l.records.iter().min_by(|a, b| by_mag(a, b)).cloned() else {
                return Err("a listing the view holds by no record".into());
            };
            order.push((first, 0, l.agreement));
        }
        for fix in view.payout_fixes().values() {
            order.push((fix.record.clone(), 1, fix.listing.clone()));
        }
        order.sort_by(|a, b| {
            by_mag(&a.0, &b.0)
                .then(a.1.cmp(&b.1))
                .then_with(|| a.2.id().registry().cmp(b.2.id().registry()))
                .then_with(|| a.2.id().code().cmp(b.2.id().code()))
        });
        for (_, kind, agreement) in order {
            if kind == 0 {
                self.declared(view, &agreement)?;
            } else {
                self.determined(view, &agreement)?;
            }
        }
        Ok(())
    }

    fn agreement_of(&self, view: &View, claim: &ClaimKey) -> Option<exact::name::Agreement> {
        let agreement = exact::name::Agreement::of(exact::name::Scoped::of(
            claim.registry.as_bytes(),
            claim.code.as_bytes(),
        ));
        view.listing(&agreement).map(|l| l.agreement)
    }

    /// A listing declared, amended or withdrawn: read it again and restate what changed. A number
    /// its family's listings now declare differently becomes a coordinate of the family, and every
    /// listing of it is read again under its new construction.
    fn declared(&mut self, view: &View, agreement: &exact::name::Agreement) -> Result<(), String> {
        let claim = match scoped(agreement.id()) {
            Ok((registry, code)) => ClaimKey { registry, code },
            Err(why) => {
                return Err(format!("a listing whose name is not UTF-8: {why:?}"));
            }
        };
        let fresh = match view.listing(agreement) {
            Some(listing) => match read(&listing) {
                Ok(r) => Some(r),
                Err(why) => {
                    self.unread.insert(claim.clone(), why);
                    None
                }
            },
            None => None,
        };
        // The family learns what this listing declares.
        let mut newly: Vec<ClaimKey> = Vec::new();
        if let Some(read) = &fresh {
            let family = self.families.entry(read.family()).or_default();
            family.members.insert(claim.clone());
            let mut grew = false;
            for (name, value) in &read.scalars {
                match family.first.get(name) {
                    None => {
                        family.first.insert(name.clone(), value.clone());
                    }
                    Some(first) => {
                        if first != value && family.coordinates.insert(name.clone()) {
                            grew = true;
                        }
                    }
                }
            }
            if grew {
                newly = family.members.iter().filter(|m| **m != claim).cloned().collect();
            }
        }
        let fresh = match fresh {
            Some(read) => {
                let coordinates = match self.families.get(&read.family()) {
                    Some(f) => f.coordinates.clone(),
                    None => BTreeSet::new(),
                };
                let written = read.written(&coordinates);
                Some((read, written))
            }
            None => None,
        };
        let old = self
            .listings
            .get(&claim)
            .map(|l| (l.read.clone(), l.written.clone()));
        if old != fresh {
            self.restate_listing(view, agreement, &claim, fresh)?;
        }
        // Every other listing of a family that gained a coordinate, read again.
        for member in newly {
            let Some(agreement) = self.agreement_of(view, &member) else {
                continue;
            };
            self.declared(view, &agreement)?;
        }
        Ok(())
    }

    /// Replace what the fold holds of one listing with `fresh` (or withdraw it), and restate it.
    fn restate_listing(
        &mut self,
        view: &View,
        agreement: &exact::name::Agreement,
        claim: &ClaimKey,
        fresh: Option<(Read, Vec<Written>)>,
    ) -> Result<(), String> {
        let mut touched: BTreeSet<ClauseId> = BTreeSet::new();
        let mut rebuild: BTreeSet<String> = BTreeSet::new();
        if let Some(previous) = self.listings.remove(claim) {
            let clause = previous.read.clause()?;
            if let Some(set) = self.by_clause.get_mut(&clause) {
                set.remove(claim);
            }
            touched.insert(clause);
            if let Some(group) = self.skeletons.get_mut(&previous.skeleton) {
                group.members.remove(claim);
            }
            touched.extend(self.reclassify(&previous.skeleton)?);
            for p in &previous.read.parents {
                if let Some(set) = self.under.get_mut(p) {
                    set.remove(claim);
                }
                if let Some(set) = self.kinds.get_mut(&(previous.read.pool.clone(), p.0.clone())) {
                    set.remove(claim);
                }
            }
            for source in &previous.read.sources {
                if let Some(set) = self.naming.get_mut(source) {
                    set.remove(claim);
                }
            }
            if let Some(c) = self.constructions.get_mut(&previous.construction) {
                c.members.remove(claim);
                if c.contradicted.remove(claim) {
                    for m in &c.members {
                        if let Some(l) = self.listings.get(m) {
                            touched.insert(l.read.clause()?);
                        }
                    }
                }
                let before = c.trials.len();
                c.trials.retain(|(_, k), _| k != claim);
                if c.members.is_empty() {
                    let gone: Vec<Graph> = c.programs().to_vec();
                    self.constructions.remove(&previous.construction);
                    if let Some(set) = self.pools.get_mut(&previous.read.pool) {
                        set.remove(&previous.construction);
                    }
                    if self.pool_shift(&previous.read.pool, &gone, &[]) {
                        touched.extend(self.tick_zero_clauses(&previous.read.pool)?);
                    }
                } else if c.trials.len() != before {
                    rebuild.insert(previous.construction.clone());
                }
            }
        }
        if fresh.is_none() {
            self.observed.withdrawn(claim);
            self.reading_kind.remove(claim);
            self.without_candidates.remove(claim);
            self.at_tick_zero.remove(claim);
        }
        if let Some((read, written)) = fresh {
            self.unread.remove(claim);
            let construction = read.construction(&written);
            if let Some(listing) = view.listing(agreement) {
                self.observed.listed(
                    claim,
                    &read.pool,
                    &construction,
                    &read.text,
                    &read.numerals,
                    &listing,
                );
            }
            self.pools
                .entry(read.pool.clone())
                .or_default()
                .insert(construction.clone());
            for source in &read.sources {
                self.naming.entry(source.clone()).or_default().insert(claim.clone());
            }
            let governing = self.governing_pages(view, &read);
            let evidence = match view.listing(agreement) {
                Some(listing) => match listing.records.iter().max_by(|a, b| by_mag(a, b)) {
                    Some(r) => r.clone(),
                    None => return Err("a listing the view holds by no record".into()),
                },
                None => return Err("a listing read that the view does not hold".into()),
            };
            let clause = read.clause()?;
            self.by_clause.entry(clause.clone()).or_default().insert(claim.clone());
            touched.insert(clause);
            for p in &read.parents {
                self.under.entry(p.clone()).or_default().insert(claim.clone());
                self.kinds
                    .entry((read.pool.clone(), p.0.clone()))
                    .or_default()
                    .insert(claim.clone());
                self.anchors
                    .entry((read.pool.clone(), p.clone()))
                    .or_insert_with(|| claim.clone());
            }
            self.constructions
                .entry(construction.clone())
                .or_insert_with(|| Construction {
                    pool: read.pool.clone(),
                    space: None,
                    unexplained: None,
                    members: BTreeSet::new(),
                    literals: None,
                    trials: BTreeMap::new(),
                    contradicted: BTreeSet::new(),
                    slots: written.len(),
                    strikes: BTreeSet::new(),
                });
            let numerals: BTreeSet<String> =
                read.numerals.iter().map(|(q, _)| number_text(q)).collect();
            let c = self
                .constructions
                .get_mut(&construction)
                .ok_or("a construction just made")?;
            c.members.insert(claim.clone());
            let shared = match &c.literals {
                Some(prev) => prev.intersection(&numerals).cloned().collect(),
                None => numerals,
            };
            if c.literals.as_ref() != Some(&shared) {
                if c.space.is_some() {
                    rebuild.insert(construction.clone());
                }
                c.literals = Some(shared);
            }
            let skeleton = skeleton_of(&construction, &read);
            self.skeletons
                .entry(skeleton.clone())
                .or_default()
                .members
                .insert(claim.clone());
            let compiled = match view.listing(agreement) {
                Some(listing) => match self.compiler.compile(view, &listing) {
                    Ok(settlement) => declared_program(&settlement)?,
                    Err(why) => Err(format!("its terms do not compile: {why}")),
                },
                None => Err("retired".into()),
            };
            let combination = if read.legs.is_empty() {
                None
            } else {
                let misses = match read.scalars.iter().find(|(name, _)| name == ALLOWED_LEG_MISSES) {
                    Some((_, m)) => m.clone(),
                    None => Q::zero(),
                };
                match view.listing(agreement).map(|l| self.compiler.compile(view, &l)) {
                    Some(Ok(settlement)) => match (payout_key(&settlement.asset), settlement.witnesses.first()) {
                        (Ok(key), Some(witness)) => Some(combination_program(
                            &read.legs,
                            &misses,
                            key,
                            witness.passages.to_vec(),
                        )?),
                        (Ok(_), None) | (Err(_), Some(_) | None) => None,
                    },
                    Some(Err(_)) | None => None,
                }
            };
            let declared = match compiled {
                Ok(program) => {
                    self.undeclared.remove(claim);
                    Some(program)
                }
                Err(why) => {
                    self.undeclared.insert(claim.clone(), why);
                    None
                }
            };
            if let Some(c) = self.constructions.get_mut(&construction) {
                c.contradicted.remove(claim);
            }
            self.listings.insert(
                claim.clone(),
                Listed {
                    read,
                    written,
                    construction,
                    skeleton: skeleton.clone(),
                    determined: None,
                    declared,
                    governing,
                    evidence,
                    combination,
                },
            );
            touched.extend(self.reclassify(&skeleton)?);
            // A determination already folded for it is tried again under what it now declares.
            if view.payout_fix(agreement).is_some() {
                self.untried.remove(claim);
                return self.determined_then(view, agreement, touched, rebuild);
            }
        }
        for c in rebuild {
            touched.extend(self.rebuild(&c)?);
        }
        self.restate(&touched)
    }

    fn determined(&mut self, view: &View, agreement: &exact::name::Agreement) -> Result<(), String> {
        let claim = match scoped(agreement.id()) {
            Ok((registry, code)) => ClaimKey { registry, code },
            Err(why) => return Err(format!("a listing whose name is not UTF-8: {why:?}")),
        };
        if !self.listings.contains_key(&claim) {
            // Declared before this fold began, or never: read what the view holds now.
            if view.listing(agreement).is_some() && !self.unread.contains_key(&claim) {
                return self.declared(view, agreement);
            }
            return Ok(());
        }
        self.determined_then(view, agreement, BTreeSet::new(), BTreeSet::new())
    }

    /// Fold a listing's determination into its construction and its agreements' counts, then
    /// restate every clause that changed.
    fn determined_then(
        &mut self,
        view: &View,
        agreement: &exact::name::Agreement,
        mut touched: BTreeSet<ClauseId>,
        mut rebuild: BTreeSet<String>,
    ) -> Result<(), String> {
        let claim = match scoped(agreement.id()) {
            Ok((registry, code)) => ClaimKey { registry, code },
            Err(why) => return Err(format!("a listing whose name is not UTF-8: {why:?}")),
        };
        let Some(fix) = view.payout_fix(agreement) else {
            for c in rebuild {
                touched.extend(self.rebuild(&c)?);
            }
            return self.restate(&touched);
        };
        let listed = self.listings.get(&claim).ok_or("a determined listing not read")?;
        let made = trial(&listed.written, fix)?;
        let construction = listed.construction.clone();
        let read = listed.read.clone();
        let written = listed.written.clone();
        let previous = listed.determined.clone();
        let (new_trial, stated) = match made {
            Ok(t) => t,
            Err(why) => {
                self.untried.insert(claim.clone(), why);
                if previous.is_some() {
                    if let Some(l) = self.listings.get_mut(&claim) {
                        l.determined = None;
                    }
                    if let Some(c) = self.constructions.get_mut(&construction) {
                        c.trials.retain(|(_, k), _| *k != claim);
                    }
                    rebuild.insert(construction);
                }
                for c in rebuild {
                    touched.extend(self.rebuild(&c)?);
                }
                return self.restate(&touched);
            }
        };
        self.untried.remove(&claim);
        if let Some((_, old, old_stated)) = &previous {
            if *old == new_trial && *old_stated == stated {
                for c in rebuild {
                    touched.extend(self.rebuild(&c)?);
                }
                return self.restate(&touched);
            }
        }
        if let Some(l) = self.listings.get_mut(&claim) {
            l.determined = Some((fix.record.clone(), new_trial.clone(), stated.clone()));
        }
        // Its determination is a trial of every observation term of its group: the value the
        // venue states, and the decimal places it writes it with.
        if let Some(value) = fix.stated_underlying.as_ref().and_then(|s| s.value.as_ref()) {
            let places = match stated.rsplit_once('.') {
                Some((_, fraction)) => fraction.len(),
                None => 0,
            };
            if let Ok(places) = u32::try_from(places) {
                self.observed.determined(&claim, value, places);
            }
        }
        // D4 on the declared path: the listing's declared program must pay what the venue paid.
        // One that does not is contradicted, and its construction is read by no declared program
        // until no listing of it is.
        let declared_holds = match self.listings.get(&claim).and_then(|l| l.declared.as_ref()) {
            Some((program, _)) => Some(program.evaluate(&new_trial.history)? == new_trial.awards),
            None => None,
        };
        if let Some(holds) = declared_holds {
            let c = self
                .constructions
                .get_mut(&construction)
                .ok_or("a listing's construction not held")?;
            let changed = if holds {
                c.contradicted.remove(&claim)
            } else {
                c.contradicted.insert(claim.clone())
            };
            if changed {
                for member in c.members.clone() {
                    if let Some(l) = self.listings.get(&member) {
                        touched.insert(l.read.clause()?);
                    }
                }
            }
        }
        let c = self
            .constructions
            .get_mut(&construction)
            .ok_or("a listing's construction not held")?;
        c.trials.retain(|(_, k), _| *k != claim);
        c.trials
            .insert((Record(fix.record.clone()), claim.clone()), new_trial.clone());
        let mut narrowed: Option<(Vec<Graph>, Vec<bool>)> = None;
        if previous.is_some() || rebuild.contains(&construction) {
            rebuild.insert(construction.clone());
        } else {
            let before: Vec<Graph> = c.programs().to_vec();
            let narrowing = match &mut c.space {
                Some(space) => {
                    if c.unexplained.is_none() {
                        Some(space.observe(new_trial.clone())?)
                    } else {
                        None
                    }
                }
                None => {
                    let keys: Vec<FlowKey> = new_trial.awards.keys().cloned().collect();
                    match source_of(&read, &written, c.literals.as_ref()) {
                        Ok(source) => {
                            let mut space = VersionSpace::new(source, keys)?;
                            let first = space.observe(new_trial.clone())?;
                            c.space = Some(space);
                            Some(first)
                        }
                        Err(why) => {
                            c.unexplained = Some(format!("source: {why}"));
                            None
                        }
                    }
                }
            };
            match narrowing {
                Some(Narrowing::Unexplained(why)) => c.unexplained = Some(why),
                Some(Narrowing::Narrowed { before, admitted }) => narrowed = Some((before, admitted)),
                Some(Narrowing::Revised { before }) => {
                    let mut alternatives = before;
                    let mut admitted = vec![false; alternatives.len()];
                    for g in c.programs() {
                        alternatives.push(g.clone());
                        admitted.push(true);
                    }
                    narrowed = Some((alternatives, admitted));
                }
                Some(Narrowing::Seeded | Narrowing::Confirmed) | None => {}
            }
            if c.programs() != before.as_slice() {
                c.strikes = strikes_of(c.programs(), c.slots);
                let pool = c.pool.clone();
                let mut skeletons = BTreeSet::new();
                for member in c.members.clone() {
                    if let Some(l) = self.listings.get(&member) {
                        touched.insert(l.read.clause()?);
                        skeletons.insert(l.skeleton.clone());
                    }
                }
                for skeleton in skeletons {
                    touched.extend(self.reclassify(&skeleton)?);
                }
                // Its issuer's tick-zero readings are among its programs: restated where this
                // changed which programs those are.
                let now: Vec<Graph> = match self.constructions.get(&construction) {
                    Some(c) => c.programs().to_vec(),
                    None => Vec::new(),
                };
                if self.pool_shift(&pool, &before, &now) {
                    touched.extend(self.tick_zero_clauses(&pool)?);
                }
            }
        }
        // What the settlement teaches, once per determination: within its construction, the
        // programs it left against the ones it refuted; and among its issuer's programs, which
        // ones its texts mean. A listing read at tick zero is counted against what it settled on.
        if self
            .taught_records
            .insert((claim.clone(), Record(fix.record.clone())))
        {
            if let Some((alternatives, admitted)) = narrowed {
                self.teach_narrowing(&claim, &fix.record, &new_trial, alternatives, &admitted)?;
            }
            self.teach_reading(&claim, &fix.record, &new_trial)?;
            if let Some(read_as) = self.at_tick_zero.remove(&claim) {
                let paid = read_as.iter().any(|g| pays(g, &new_trial));
                let entry = self.tick_zero.entry(read.pool.clone()).or_insert((0, 0));
                let first = entry.0 == 0;
                entry.0 += 1;
                if !paid {
                    entry.1 += 1;
                }
                // The kind's first settled listing gives its readings a measure: they are
                // restated with it. Later counts are stated at lowering ([`Self::lowered`]).
                if first {
                    touched.extend(self.tick_zero_clauses(&read.pool)?);
                }
            }
        }
        for c in rebuild {
            touched.extend(self.rebuild(&c)?);
        }
        // Every agreement it is under: its stated value against each sibling's already settled,
        // as the tally of what the settled siblings under it stated.
        for p in &read.parents {
            if previous.is_some() {
                continue;
            }
            let kind = (read.pool.clone(), p.0.clone());
            let tally = self
                .stated_under
                .entry((read.pool.clone(), p.clone()))
                .or_default();
            let siblings = tally.0;
            let same: u64 = tally.1.get(&stated).into_iter().copied().sum();
            tally.0 += 1;
            *tally.1.entry(stated.clone()).or_default() += 1;
            if siblings == 0 {
                continue;
            }
            let entry = self.counts.entry(kind.clone()).or_insert((0, 0));
            let was = *entry;
            entry.0 += siblings;
            entry.1 += siblings - same;
            let now = *entry;
            let supported = |c: (u64, u64)| c.0 > 0 && c.1 == 0;
            if supported(was) != supported(now) {
                // The kind is newly supported or newly refuted: restate every listing of it.
                for member in self.kinds.get(&kind).cloned().into_iter().flatten() {
                    if let Some(l) = self.listings.get(&member) {
                        touched.insert(l.read.clause()?);
                    }
                }
            }
        }
        if let Some(l) = self.listings.get(&claim) {
            touched.insert(l.read.clause()?);
        }
        self.restate(&touched)
    }

    /// Search a construction's programs again from all its determinations, in record order, after
    /// one was revised or withdrawn; the clauses of its listings to restate.
    fn rebuild(&mut self, construction: &str) -> Result<BTreeSet<ClauseId>, String> {
        let mut touched = BTreeSet::new();
        let Some(c) = self.constructions.get_mut(construction) else {
            return Ok(touched);
        };
        let before: Vec<Graph> = c.programs().to_vec();
        c.space = None;
        c.unexplained = None;
        let mut first = true;
        for ((_, claim), t) in &c.trials {
            if first {
                let listed = self
                    .listings
                    .get(claim)
                    .ok_or("a trial of a listing not read")?;
                let keys: Vec<FlowKey> = t.awards.keys().cloned().collect();
                match source_of(&listed.read, &listed.written, c.literals.as_ref()) {
                    Ok(source) => c.space = Some(VersionSpace::new(source, keys)?),
                    Err(why) => {
                        c.unexplained = Some(format!("source: {why}"));
                        break;
                    }
                }
                first = false;
            }
            if let Some(space) = &mut c.space {
                if let Narrowing::Unexplained(why) = space.observe(t.clone())? {
                    c.unexplained = Some(why);
                    break;
                }
            }
        }
        c.strikes = strikes_of(c.programs(), c.slots);
        let pool = c.pool.clone();
        let mut skeletons = BTreeSet::new();
        for member in &c.members {
            if let Some(l) = self.listings.get(member) {
                touched.insert(l.read.clause()?);
                skeletons.insert(l.skeleton.clone());
            }
        }
        for skeleton in skeletons {
            touched.extend(self.reclassify(&skeleton)?);
        }
        let now: Vec<Graph> = match self.constructions.get(construction) {
            Some(c) => c.programs().to_vec(),
            None => Vec::new(),
        };
        if self.pool_shift(&pool, &before, &now) {
            touched.extend(self.tick_zero_clauses(&pool)?);
        }
        Ok(touched)
    }

    /// The lesson of a determination that narrowed or revised its construction's programs:
    /// those the space held, over the listing's texts, the ones paying what was paid against the
    /// ones that would have paid otherwise. Programs reading alike over its texts are one.
    fn teach_narrowing(
        &mut self,
        claim: &ClaimKey,
        record: &Mag,
        trial: &Trial,
        alternatives: Vec<Graph>,
        admitted: &[bool],
    ) -> Result<(), String> {
        let Some(listed) = self.listings.get(claim) else {
            return Ok(());
        };
        if alternatives.len() != admitted.len() {
            return Err("a narrowing whose programs and verdicts differ in number".into());
        }
        let mut candidates: Vec<CandidateInterpretation> = Vec::new();
        for g in alternatives {
            let edges = listed.edges(&g)?;
            if candidates.iter().any(|c| c.edges == edges) {
                continue;
            }
            candidates.push(CandidateInterpretation { edges, program: g });
        }
        // classified(wire_fact): a choice is between two alternatives at least
        if candidates.len() < 2 {
            return Ok(());
        }
        let supervision = derive_supervision(
            format!("{TASK}:{} {}", claim.registry, claim.code),
            TASK.into(),
            &candidates,
            &[ObservedHistory {
                facts: trial.history.clone(),
                expected: trial.awards.clone(),
            }],
            &[],
            &Bindings::new(),
        )?;
        if let Some(choice) = supervision.choice {
            let bodies = listed.bodies();
            let evidence = listed.evidence.clone();
            self.teach(evidence, record, choice, bodies);
        }
        Ok(())
    }

    /// The reading lesson of a determination: every program its issuer pays by that reads only
    /// what the listing's texts write, over them, the ones paying what was paid against the ones
    /// that would have paid otherwise. Where they all pay alike, or none does, it teaches
    /// nothing.
    fn teach_reading(&mut self, claim: &ClaimKey, record: &Mag, trial: &Trial) -> Result<(), String> {
        let Some(listed) = self.listings.get(claim) else {
            return Ok(());
        };
        let mut alternatives: Vec<Vec<TypedEdge>> = Vec::new();
        let mut compatible: Vec<bool> = Vec::new();
        for g in self.pool_programs(&listed.read.pool) {
            let Ok(edges) = listed.edges(&g) else {
                continue;
            };
            if alternatives.contains(&edges) {
                continue;
            }
            alternatives.push(edges);
            compatible.push(pays(&g, trial));
        }
        // classified(wire_fact): a choice is between two alternatives at least
        if alternatives.len() < 2 || !compatible.contains(&true) || !compatible.contains(&false) {
            return Ok(());
        }
        let choice = GraphChoice {
            id: format!("{READING_TASK}:{} {}", claim.registry, claim.code),
            task: READING_TASK.into(),
            alternatives,
            compatible,
        }
        .distinguishing()?;
        let bodies = listed.bodies();
        let evidence = listed.evidence.clone();
        self.teach(evidence, record, choice, bodies);
        Ok(())
    }

    fn teach(
        &mut self,
        evidence: Mag,
        record: &Mag,
        choice: GraphChoice,
        bodies: BTreeMap<String, String>,
    ) {
        *self.taught.entry(choice.task.clone()).or_default() += 1;
        self.lessons.push(Lesson {
            evidence,
            record: record.clone(),
            choice,
            bodies,
        });
    }

    /// The strike values a listing's text writes: the declared numbers any program of its
    /// construction reads.
    fn strike_values(&self, l: &Listed) -> Vec<Q> {
        let Some(c) = self.constructions.get(&l.construction) else {
            return Vec::new();
        };
        l.written
            .iter()
            .enumerate()
            .filter(|(k, _)| c.strikes.contains(k))
            .map(|(_, (_, v, _))| v.clone())
            .collect()
    }

    /// Which numeral positions of a skeleton name what its listings observe. Listings of one
    /// skeleton are the same words with numerals in the same places. A place where every one of
    /// them writes the same numeral says nothing apart, and neither does a place where each writes
    /// one of its own strikes. A place whose numeral differs between them otherwise names what is
    /// observed (a date, a time, a place).
    fn classify(&self, skeleton: &str) -> Vec<bool> {
        let members: Vec<(&Listed, Vec<Q>)> = self
            .skeletons
            .get(skeleton)
            .into_iter()
            .flat_map(|g| g.members.iter())
            .filter_map(|c| self.listings.get(c))
            .map(|l| (l, self.strike_values(l)))
            .collect();
        let Some((first, _)) = members.first() else {
            return Vec::new();
        };
        let mut observed = Vec::with_capacity(first.read.numerals.len());
        for (i, (value, _)) in first.read.numerals.iter().enumerate() {
            let varies = members
                .iter()
                .any(|(m, _)| m.read.numerals.get(i).map(|(q, _)| q) != Some(value));
            let every_strike = members.iter().all(|(m, values)| {
                m.read
                    .numerals
                    .get(i)
                    .is_some_and(|(q, _)| values.contains(q))
            });
            let column: Vec<(&Q, &[Q])> = members
                .iter()
                .filter_map(|(m, values)| {
                    m.read.numerals.get(i).map(|(q, _)| (q, values.as_slice()))
                })
                .collect();
            let restated = column.len() == members.len() && follows_a_strike(&column);
            observed.push(varies && !every_strike && !restated);
        }
        observed
    }

    /// Classify a skeleton again; where what names its observation changed, the clauses of every
    /// listing of it to restate.
    fn reclassify(&mut self, skeleton: &str) -> Result<BTreeSet<ClauseId>, String> {
        let observed = self.classify(skeleton);
        let mut touched = BTreeSet::new();
        let Some(group) = self.skeletons.get_mut(skeleton) else {
            return Ok(touched);
        };
        if group.members.is_empty() {
            self.skeletons.remove(skeleton);
            return Ok(touched);
        }
        if group.observed == observed {
            return Ok(touched);
        }
        group.observed = observed;
        for m in &group.members {
            if let Some(l) = self.listings.get(m) {
                touched.insert(l.read.clause()?);
            }
        }
        Ok(touched)
    }

    /// A listing's observation, from its texts alone: its skeleton, and what it writes at each
    /// position that names what is observed.
    fn verbatim_key(&self, listed: &Listed) -> String {
        let observed = match self.skeletons.get(&listed.skeleton) {
            Some(g) => g.observed.as_slice(),
            None => &[],
        };
        let mut names: Vec<String> = Vec::new();
        for (i, (value, _)) in listed.read.numerals.iter().enumerate() {
            if observed.get(i).is_some_and(|&o| o) {
                names.push(format!("{i}={}", number_text(value)));
            }
        }
        digest(format!("{}\u{0}{}", listed.skeleton, names.join(" ")).as_bytes())
    }

    /// State again every listing of each clause: its reading, the numbers its text writes, and
    /// its unifications.
    fn restate(&mut self, clauses: &BTreeSet<ClauseId>) -> Result<(), String> {
        if let Some(later) = &mut self.deferred {
            later.extend(clauses.iter().cloned());
            return Ok(());
        }
        // Every clause's edges, then one delta: the graph walks each component they touch once.
        let mut deltas = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let members: Vec<ClaimKey> = self
                .by_clause
                .get(clause)
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            let mut edges: Vec<HyperEdge> = Vec::new();
            for claim in members {
                self.edges_of(&claim, &mut edges)?;
            }
            deltas.push((clause.clone(), edges));
        }
        self.graph.apply_clause_deltas(deltas)
    }

    fn edges_of(&mut self, claim: &ClaimKey, edges: &mut Vec<HyperEdge>) -> Result<(), String> {
        self.reading_kind.remove(claim);
        self.without_candidates.remove(claim);
        let Some(listed) = self.listings.get(claim) else {
            return Ok(());
        };
        // A combination: what it pays is a function of the legs it declares, by the venue's own
        // declaration, whatever its texts are read as.
        if let Some(program) = &listed.combination {
            let mut claims: Vec<ClaimKey> = listed.read.legs.iter().map(|(leg, _)| leg.clone()).collect();
            claims.push(claim.clone());
            let distinct: BTreeSet<&ClaimKey> = claims.iter().collect();
            if distinct.len() == claims.len() {
                edges.push(HyperEdge {
                    id: format!("combination {} {}", claim.registry, claim.code),
                    stratum: Stratum::CorpusDeclaration,
                    kind: HyperEdgeKind::ResolutionFactor {
                        claims,
                        allowed: Allowed::Function {
                            program: program.clone(),
                        },
                        authority: WallAuthority::VenueEnforced {
                            source: format!("{} declared legs", listed.read.pool),
                        },
                    },
                });
            }
        }
        let construction = self.constructions.get(&listed.construction);
        let uncontradicted = construction.is_some_and(|c| c.contradicted.is_empty());
        // Its declared program where its terms compile one no settlement of its construction has
        // contradicted: certified, its own, shared with no other listing. Otherwise its
        // construction's programs induced from settlements: credal, one choice for all of them.
        // Otherwise, at tick zero, every program its issuer pays by that reads only what its
        // texts write: credal, one choice for its construction, counted on its issuer's settled
        // tick-zero readings.
        let (candidates, shared, basis, tick_zero): (
            Vec<Graph>,
            Option<String>,
            Option<WallAuthority>,
            bool,
        ) = match (&listed.declared, uncontradicted) {
            (Some((program, authority)), true) => {
                (vec![program.clone()], None, Some(authority.clone()), false)
            }
            (Some(_), false) | (None, true | false) => match construction {
                Some(c) if !c.programs().is_empty() => (
                    c.programs().to_vec(),
                    Some(listed.construction.clone()),
                    Some(WallAuthority::Inferred {
                        reader_version: self.version.clone(),
                        kind: format!(
                            "programs induced from the settled determinations of {}",
                            listed.construction
                        ),
                        pairs: u64::try_from(c.trials.len()).map_err(|_| "a trial count")?,
                        disagreements: 0,
                    }),
                    false,
                ),
                // Its construction's own determinations refute every program of the search
                // language, its issuer's included: it is read as none of them.
                Some(c) if c.unexplained.is_some() => return Ok(()),
                Some(_) | None => {
                    let reader_version = match &self.reader {
                        Some(r) => r.version(),
                        None => self.version.clone(),
                    };
                    let basis = match self.tick_zero.get(&listed.read.pool) {
                        Some(&(pairs, disagreements)) if pairs > 0 => {
                            Some(WallAuthority::Inferred {
                                reader_version,
                                kind: tick_zero_kind(&listed.read.pool),
                                pairs,
                                disagreements,
                            })
                        }
                        Some(_) | None => None,
                    };
                    (
                        self.pool_programs(&listed.read.pool),
                        Some(listed.construction.clone()),
                        basis,
                        true,
                    )
                }
            },
        };
        if basis.as_ref().is_some_and(|b| b.validate().is_err()) {
            return Ok(());
        }
        // Each candidate over the listing's texts. At tick zero a program reading what its texts
        // do not write is no reading of it, and programs reading alike over them are one.
        let mut programs: Vec<Graph> = Vec::new();
        let mut alternatives: Vec<Vec<TypedEdge>> = Vec::new();
        for g in candidates {
            let read_over = match listed.edges(&g) {
                Ok(e) => e,
                Err(why) => {
                    if tick_zero {
                        continue;
                    }
                    return Err(format!(
                        "a program of `{} {}` that its own texts do not bind: {why}",
                        claim.registry, claim.code
                    ));
                }
            };
            if tick_zero && alternatives.contains(&read_over) {
                continue;
            }
            alternatives.push(read_over);
            programs.push(g);
        }
        if programs.is_empty() {
            if tick_zero {
                self.without_candidates.insert(claim.clone());
            }
            return Ok(());
        }
        let bodies = listed.bodies();
        let coords = listed.read.coords(&listed.written)?;
        let undetermined = listed.determined.is_none();
        let (weights, weigher, weighed) = self.weights(&bodies, &alternatives)?;
        self.reading_kind.insert(claim.clone(), (tick_zero, weighed));
        if tick_zero && undetermined {
            self.at_tick_zero.insert(claim.clone(), programs.clone());
        }
        let id = |what: &str| format!("{what} {} {}", claim.registry, claim.code);
        edges.push(HyperEdge {
            id: id("reading"),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: claim.clone(),
                construction: shared,
                basis,
                coords: coords.clone(),
                alternatives: programs
                    .into_iter()
                    .zip(weights)
                    .enumerate()
                    .map(|(i, (program, weight))| CredalAlternative {
                        label: format!("{weigher} reading {i}"),
                        weight,
                        program,
                    })
                    .collect(),
            },
        });
        let Some(listed) = self.listings.get(claim) else {
            return Ok(());
        };
        for (k, (_, value, _)) in listed.written.iter().enumerate() {
            let span = coords.get(k + 1).ok_or("a written number with no span")?;
            let edge_id = format!("writes {} {} {}", span.layer, span.bytes.start, span.bytes.end);
            if edges.iter().any(|e| e.id == edge_id) {
                continue;
            }
            edges.push(HyperEdge {
                id: edge_id,
                stratum: Stratum::FactualRecord,
                kind: HyperEdgeKind::FactualObservation {
                    coord: span.clone(),
                    value: value.clone(),
                },
            });
        }
        let observation = coords.first().ok_or("a listing with no observation")?.clone();
        // By its texts: the first listing read with the same verbatim observation.
        let key = self.verbatim_key(listed);
        let anchor = self.verbatim.entry(key).or_insert_with(|| claim.clone()).clone();
        if anchor != *claim {
            if let Some(a) = self.listings.get(&anchor) {
                let left = a.read.coords(&a.written)?.first().ok_or("an anchor with no observation")?.clone();
                if left != observation {
                    edges.push(HyperEdge {
                        id: id("verbatim observation"),
                        stratum: Stratum::DefinitionalEquality,
                        kind: HyperEdgeKind::CoordinateUnify {
                            left,
                            right: observation.clone(),
                            authority: WallAuthority::Compiled {
                                compiler: self.version.clone(),
                                evidence: vec![a.read.layer(), listed.read.layer()],
                            },
                        },
                    });
                }
            }
        }
        // By its issuer's settled history: the first listing read under each agreement of a kind
        // no settled pair has refuted.
        let listed = self.listings.get(claim).ok_or("a listing just read")?;
        for p in &listed.read.parents {
            let Some(&(pairs, disagreements)) = self.counts.get(&(listed.read.pool.clone(), p.0.clone())) else {
                continue;
            };
            if pairs == 0 || disagreements > 0 {
                continue;
            }
            let Some(anchor) = self.anchors.get(&(listed.read.pool.clone(), p.clone())) else {
                continue;
            };
            if anchor == claim {
                continue;
            }
            let Some(a) = self.listings.get(anchor) else {
                continue;
            };
            let left = a.read.coords(&a.written)?.first().ok_or("an anchor with no observation")?.clone();
            if left == observation {
                continue;
            }
            edges.push(HyperEdge {
                id: format!("observation under {} {} of {} {}", p.0, p.1, claim.registry, claim.code),
                stratum: Stratum::NormativeConsequence,
                kind: HyperEdgeKind::CoordinateUnify {
                    left,
                    right: observation.clone(),
                    authority: WallAuthority::Inferred {
                        reader_version: self.version.clone(),
                        kind: format!("listings of {} under one {} read one observation", listed.read.pool, p.0),
                        pairs,
                        disagreements,
                    },
                },
            });
        }
        Ok(())
    }

    /// What the fold has read, by why.
    pub fn census(&self) -> LiveCensus {
        let mut c = LiveCensus {
            listings: self.listings.len(),
            ..LiveCensus::default()
        };
        for why in self.unread.values() {
            *c.unread.entry(format!("{why:?}")).or_default() += 1;
        }
        for why in self.untried.values() {
            *c.untried.entry(format!("{why:?}")).or_default() += 1;
        }
        c.determinations = self.untried.len();
        for l in self.listings.values() {
            let k = self.constructions.get(&l.construction);
            if l.declared.is_some() && k.is_some_and(|k| k.contradicted.is_empty()) {
                c.declared_readings += 1;
            }
            c.governing_pages += l.governing.len();
            if !l.read.legs.is_empty() {
                c.combinations += 1;
            }
            if l.combination.is_some() {
                c.combination_factors += 1;
            }
        }
        c.readings = self.reading_kind.len();
        for (tick_zero, weighed) in self.reading_kind.values() {
            if *tick_zero {
                c.tick_zero_readings += 1;
            }
            match weighed {
                Some(true) => c.weighed_readings += 1,
                Some(false) => c.unweighed_readings += 1,
                None => {}
            }
        }
        c.without_candidates = self.without_candidates.len();
        c.unreadable_governing = self.unreadable_governing.clone();
        c.tick_zero_settled = self.tick_zero.clone();
        c.lessons = self.taught.clone();
        for k in self.constructions.values() {
            c.constructions += 1;
            c.trials += k.trials.len();
            c.determinations += k.trials.len();
            c.contradicted += k.contradicted.len();
            match (&k.space, &k.unexplained) {
                (Some(_), None) => {
                    c.explained_constructions += 1;
                }
                (Some(_) | None, Some(why)) => {
                    *c.unexplained_constructions.entry(why.clone()).or_default() += 1;
                    c.unexplained += k.members.len();
                }
                (None, None) => c.without_program += k.members.len(),
            }
        }
        c.refuted_kinds = self.counts.values().filter(|(_, d)| *d > 0).count();
        for why in self.undeclared.values() {
            *c.undeclared.entry(why.clone()).or_default() += 1;
        }
        c.observed = self.observed.census();
        c
    }
}

/// The SHA-256 of these bytes, as lowercase hex.
fn digest(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    hex(&d)
}

/// A record's place on the tape, ordered as the tape orders it.
#[derive(Clone, PartialEq, Eq)]
struct Record(Mag);

impl Ord for Record {
    fn cmp(&self, other: &Self) -> Ordering {
        by_mag(&self.0, &other.0)
    }
}

impl PartialOrd for Record {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn by_mag(a: &Mag, b: &Mag) -> Ordering {
    match a.compare(b) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}
