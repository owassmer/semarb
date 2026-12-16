//! Determinations as lessons: every public determination is a worked example its issuer
//! published, and together the determinations of one construction teach what its text means.
//!
//! A construction is the shape its listings' texts share: the same templates filled in the same
//! places, so that sibling listings differ only in what their slots write. Each determination of
//! a listing of the construction is a trial of the construction's payout program: its history is
//! what the slots write, the value the issuer states the determination rests on, and the
//! differences between the two (and, for a slot that writes a word, whether it writes what the
//! issuer stated); its award is what the issuer determined one contract pays. The trials of a
//! construction run through counterexample-guided synthesis in the order they became known
//! ([`VersionSpace`]), over a source whose literals are the construction's own (the template's
//! words and numbers, never a slot's value, which is a coordinate of the history instead).
//!
//! A trial that leaves the version space as it was teaches nothing. A trial that sends some
//! programs out of it is a lesson: given what the listing's texts say, the programs the issuer's
//! determination admits against the ones it refutes, as one [`GraphChoice`] whose alternatives
//! are whole programs. Each alternative's target is the program composed over the texts it
//! reads: an operator over role-labelled parts, with a slot's coordinate bound to the very bytes
//! the slot writes in the listing's text and the stated value named as what it is. The reader
//! learns to score the program a text means, which is the payout compiled from text.
//!
//! What cannot teach is counted by why, never dropped silently: a determination with no stated
//! value (nothing in the texts explains its award), a payout stated in no asset, a case whose
//! texts are not in the view, a construction whose determinations no program of the search
//! language explains.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use exact::amount::{Rounding, ScalarExpr as E};
use exact::decimal::{self, Exponents};
use exact::num::{Mag, PosMag, PosQ, Q, Sign};

use crate::corpus::Document;
use crate::formula::synthesis::{Narrowing, Source, Trial, VersionSpace};
use crate::formula::{Awards, Bindings, Clock, FlowKey, Graph, Program, ValueExpr};
use crate::quantity::quantity;
use crate::semantic::execution::{derive_supervision, CandidateInterpretation, ObservedHistory};
use crate::semantic::graph::{BindingTarget, ByteSpan, GraphChoice, TypedEdge};
use crate::semantic::index::{HierarchicalIndex, RouteQuery};
use crate::semantic::shard::{
    BodyRecord, CaseRecord, DocumentRecord, Name, SlotSite, TextRecord, Window,
};
use crate::source_text::{PassageText, SourceText};

/// The task a lesson within a construction carries: what a determination did to its version
/// space.
pub const TASK: &str = "determination";

/// The task a reading lesson carries: which of its issuer's programs a listing's text means.
pub const READING_TASK: &str = "determination reading";

/// The relation a listing's text bears to its payout program.
pub const RELATION: &str = "what one contract of this listing pays at its determination";

/// The value the issuer states a determination rests on, named for the reader.
const STATED: &str = "the value the issuer states the determination rests on";

/// What one coordinate of a listing's history is: the value the issuer states its determination
/// rests on, what slot `k` writes, the stated value less what slot `k` writes, or whether the
/// stated value is the word slot `k` writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Port {
    Stated,
    Slot(usize),
    LessSlot(usize),
    IsSlot(usize),
}

/// The name a program reads a coordinate of a listing's history by.
pub fn port_name(port: Port) -> String {
    match port {
        Port::Stated => "underlying".to_owned(),
        Port::Slot(k) => format!("slot{k}"),
        Port::LessSlot(k) => format!("underlying-slot{k}"),
        Port::IsSlot(k) => format!("underlying=slot{k}"),
    }
}

/// Every coordinate of the history of a listing whose texts fill `slots` slots, by its name.
pub fn ports(slots: usize) -> BTreeMap<String, Port> {
    let mut out = BTreeMap::new();
    out.insert(port_name(Port::Stated), Port::Stated);
    for k in 0..slots {
        for port in [Port::Slot(k), Port::LessSlot(k), Port::IsSlot(k)] {
            out.insert(port_name(port), port);
        }
    }
    out
}

/// What the determinations of a view taught, and every case that could not teach, by why.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeterminationCensus {
    pub cases: usize,
    pub without_stated_value: usize,
    pub without_asset_unit: usize,
    pub without_text: usize,
    pub unreadable_payout: usize,
    pub constructions: usize,
    pub explained_constructions: usize,
    /// Constructions no program of the search language explains, by why.
    pub unexplained_constructions: BTreeMap<String, usize>,
    /// Cases of explained constructions: every program left in the space pays what each paid.
    pub reproduced_cases: usize,
    pub seeded: usize,
    pub confirmed: usize,
    pub narrowed: usize,
    pub revised: usize,
    /// Trials met after their construction became unexplained.
    pub after_unexplained: usize,
    /// Lessons within constructions in the view's target window.
    pub choices: usize,
    /// Reading lessons in the window: a determination's listing read against its issuer's
    /// programs.
    pub readings: usize,
    /// Determinations of explained constructions whose issuer's programs all paid alike on it,
    /// so no reading could be taught.
    pub readings_without_contrast: usize,
    /// Programs that read a coordinate a listing's texts do not write: no reading of it.
    pub inapplicable_programs: usize,
    /// Cases that read governing pages beside their own texts.
    pub with_governing_pages: usize,
    /// Lessons outside the window: history for the view, not a target of it.
    pub outside_window: usize,
    /// Narrowings whose alternatives read the same over the texts (two programs that differ
    /// only in which equal literal they cite), so no choice can be posed.
    pub indistinct: usize,
    /// Lessons after which two or more programs still disagree on some world: the separating
    /// world is the question the next determination or an inquiry answers.
    pub open_questions: usize,
}

/// A construction's payout programs: the version space every one of its determinations left,
/// each program paying what every determination paid. A construction no program explains has
/// none, and says why.
#[derive(Clone)]
pub struct ConstructionPrograms {
    pub construction: String,
    /// The shape its listings' texts share: their parameters, each page's templates and slot
    /// kinds. A listing of this shape is read as this construction's programs.
    pub shape: String,
    /// The issuer sources whose constructions read each other's listings ([`pool_of_sources`]).
    pub pool: String,
    pub cases: usize,
    pub programs: Vec<Program>,
    pub unexplained: Option<String>,
}

impl std::fmt::Debug for ConstructionPrograms {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ConstructionPrograms")
            .field("construction", &self.construction)
            .field("cases", &self.cases)
            .field("programs", &self.programs.len())
            .field("unexplained", &self.unexplained)
            .finish()
    }
}

/// The lessons of a view, the census, every construction's programs, and every body layer the
/// lessons read.
pub struct DeterminationLessons {
    pub choices: Vec<GraphChoice>,
    pub census: DeterminationCensus,
    pub constructions: Vec<ConstructionPrograms>,
    pub layers: BTreeSet<String>,
}

/// One slot filled in one of a listing's pages, in the order the construction fixes.
struct PlacedSite<'a> {
    site: &'a SlotSite,
    numeric: Option<Q>,
}

/// The governing corpus a view holds: its documents in force by source, and every page of
/// them indexed.
pub struct Governing<'a> {
    pub documents: &'a BTreeMap<Name, DocumentRecord>,
    pub index: &'a HierarchicalIndex,
}

impl Governing<'_> {
    /// The governing pages a listing reads: every page of each document it is constituted
    /// under, then every page the index routes to by the codes of the sources and agreements it
    /// is declared under (its series, its event), in corpus order, each once.
    pub fn pages_for(&self, sources: &[&Name], parents: &[&Name]) -> Result<Vec<String>, String> {
        let mut out: Vec<String> = Vec::new();
        for source in sources {
            if let Some(d) = self.documents.get(*source) {
                for page in &d.pages {
                    if !out.contains(&page.layer) {
                        out.push(page.layer.clone());
                    }
                }
            }
        }
        for name in sources.iter().chain(parents) {
            if name.code.is_empty() {
                continue;
            }
            for clause in self.index.route(&RouteQuery::text(&name.code))?.matches {
                let layer = String::from(clause.layer);
                if !out.contains(&layer) {
                    out.push(layer);
                }
            }
        }
        Ok(out)
    }
}

/// A listing's texts as a program reads them: its pages, the slots they fill in order, and the
/// governing pages it reads beside them.
pub struct Layout<'a> {
    pages: Vec<&'a str>,
    sites: Vec<PlacedSite<'a>>,
    governing: Vec<String>,
}

impl Layout<'_> {
    /// The pages, by layer.
    pub fn pages(&self) -> &[&str] {
        &self.pages
    }

    /// The governing pages read beside the listing's own, by layer.
    pub fn governing(&self) -> &[String] {
        &self.governing
    }

    /// Read these governing pages beside the listing's own.
    pub fn with_governing(mut self, governing: Vec<String>) -> Self {
        self.governing = governing;
        self
    }

    /// Each slot's layer and bytes, in the construction's order.
    pub fn slot_spans(&self) -> Vec<(&str, std::ops::Range<usize>)> {
        self.sites
            .iter()
            .map(|p| (p.site.layer.as_str(), p.site.bytes.clone()))
            .collect()
    }
}

/// A case ready to be a trial: its construction, its layout and its trial.
struct Prepared<'a> {
    case: &'a CaseRecord,
    construction: String,
    shape: String,
    layout: Layout<'a>,
    trial: Trial,
    /// When everything the case's lesson reads had become usable.
    usable_cut_ns: u64,
}

/// An exact rational written `n`, `-n`, `n/d` or as a decimal numeral.
fn exact_rational(text: &str) -> Option<Q> {
    match text.split_once('/') {
        Some((n, d)) => {
            let numer = decimal::read(n.as_bytes(), Exponents::None)?;
            let denom = decimal::read(d.as_bytes(), Exponents::None)?;
            match denom {
                Q::Zero => None,
                Q::Of { sign, size } => Some(numer.over(sign, &size)),
            }
        }
        None => quantity(text),
    }
}

/// The decimal digits of a magnitude.
fn mag_text(m: &Mag) -> String {
    match m {
        Mag::Small { value } => value.to_string(),
        Mag::Wide { .. } => {
            // classified(wire_fact): the decimal radix the digits are written in
            let ten = PosMag::from_mag(Mag::from_u64(10)).expect("ten is positive");
            let mut digits = Vec::new();
            let mut rest = m.clone();
            while !rest.is_zero() {
                let step = rest.div_rem(&ten);
                let digit = step.rem.limb_at(0);
                digits.push(char::from_digit(
                    u32::try_from(digit).expect("a decimal digit"),
                    // classified(wire_fact): the decimal radix the digits are written in
                    10,
                )
                .expect("a decimal digit"));
                rest = step.quot;
            }
            digits.iter().rev().collect()
        }
    }
}

/// An exact rational written whole: `n` or `-n/d`.
pub fn number_text(q: &Q) -> String {
    match q {
        Q::Zero => "0".into(),
        Q::Of { sign, size } => {
            let sign = match sign {
                Sign::Neg => "-",
                Sign::Pos => "",
            };
            pos_text(sign, size)
        }
    }
}

fn pos_text(sign: &str, size: &PosQ) -> String {
    let numer = mag_text(size.numer().as_mag());
    if size.denom().is_one() {
        format!("{sign}{numer}")
    } else {
        format!("{sign}{numer}/{}", mag_text(size.denom().as_mag()))
    }
}

fn rounding_words(mode: Rounding) -> &'static str {
    match mode {
        Rounding::Down => "down",
        Rounding::Up => "up",
        Rounding::HalfUp => "to the nearest, a half up",
        Rounding::HalfEven => "to the nearest, a half to even",
    }
}

fn composed(head: impl Into<String>, parts: Vec<(&str, BindingTarget)>) -> BindingTarget {
    BindingTarget::Composed {
        head: head.into(),
        parts: parts
            .into_iter()
            .map(|(role, part)| (role.to_owned(), part))
            .collect(),
    }
}

/// The target an expression is: an operator over its role-labelled operands, with each input
/// bound to what the history coordinate of that name is in the texts.
fn expr_target(
    e: &ValueExpr,
    leaves: &BTreeMap<String, BindingTarget>,
) -> Result<BindingTarget, String> {
    let t = |x: &ValueExpr| expr_target(x, leaves);
    Ok(match e {
        E::Const { value } => BindingTarget::Descriptor(number_text(value)),
        E::Input { name } => leaves
            .get(name)
            .cloned()
            .ok_or_else(|| format!("a program reads `{name}`, which the texts do not bind"))?,
        E::Add { a, b } => composed("sum", vec![("addend", t(a)?), ("addend", t(b)?)]),
        E::Mul { a, b } => composed("product", vec![("factor", t(a)?), ("factor", t(b)?)]),
        E::Neg { a } => composed("negation", vec![("operand", t(a)?)]),
        E::DivOr { a, b, otherwise } => composed(
            "quotient",
            vec![
                ("dividend", t(a)?),
                ("divisor", t(b)?),
                ("where the divisor is zero", t(otherwise)?),
            ],
        ),
        E::Least { a, b } => composed("least", vec![("of", t(a)?), ("of", t(b)?)]),
        E::Greatest { a, b } => composed("greatest", vec![("of", t(a)?), ("of", t(b)?)]),
        E::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => composed(
            "if at most",
            vec![
                ("left", t(a)?),
                ("right", t(b)?),
                ("then", t(when_le)?),
                ("otherwise", t(otherwise)?),
            ],
        ),
        E::Round { mode, quantum, a } => composed(
            format!(
                "rounded {} to a multiple of {}",
                rounding_words(*mode),
                pos_text("", quantum)
            ),
            vec![("operand", t(a)?)],
        ),
    })
}

/// A whole program as a target: each award with the condition it pays under and its amount,
/// and each obligation with the condition it applies under.
pub(super) fn program_target(
    g: &Graph,
    leaves: &BTreeMap<String, BindingTarget>,
) -> Result<BindingTarget, String> {
    let mut parts = Vec::new();
    for r in &g.requirements {
        parts.push(("obligation", composed(
            "obligation",
            vec![("applies when", expr_target(&r.when, leaves)?)],
        )));
    }
    for f in &g.flows {
        parts.push((
            "award",
            composed(
                "award",
                vec![
                    ("when", expr_target(&f.when, leaves)?),
                    ("amount", expr_target(&f.amount, leaves)?),
                    (
                        "asset",
                        BindingTarget::Descriptor(format!(
                            "{} {}",
                            String::from_utf8_lossy(&f.key.asset.0),
                            String::from_utf8_lossy(&f.key.asset.1)
                        )),
                    ),
                ],
            ),
        ));
    }
    Ok(composed("settlement program", parts))
}

/// What each history coordinate of a listing is in its texts: the stated value named as what it
/// is, and each slot bound to the bytes that write it, in the construction's order.
pub(super) fn leaves_over(slots: &[(String, ByteSpan)]) -> BTreeMap<String, BindingTarget> {
    let mut leaves = BTreeMap::new();
    let stated = BindingTarget::Descriptor(STATED.into());
    leaves.insert(port_name(Port::Stated), stated.clone());
    for (k, (layer, bytes)) in slots.iter().enumerate() {
        let span = BindingTarget::Span {
            layer: layer.clone(),
            bytes: *bytes,
        };
        leaves.insert(port_name(Port::Slot(k)), span.clone());
        leaves.insert(
            port_name(Port::LessSlot(k)),
            composed(
                "difference",
                vec![("minuend", stated.clone()), ("subtrahend", span.clone())],
            ),
        );
        leaves.insert(
            port_name(Port::IsSlot(k)),
            composed("equals", vec![("left", stated.clone()), ("right", span)]),
        );
    }
    leaves
}

/// The edges one program is over a listing's text layers, each given by its name and length:
/// every non-empty layer bears the relation to the composed program, whose leaves are the
/// listing's own slots; and every operator of the program that reads a slot bears, from the bytes
/// that write the slot, the operator in that slot's role to the operator's own part of the
/// program. Two programs that read a slot through different operators so differ by those edges,
/// each scored whole, and not only deep inside one composed program. A program that reads a slot
/// the listing does not fill is no reading of it.
pub fn program_edges(
    g: &Graph,
    layers: &[(&str, usize)],
    slots: &[(String, ByteSpan)],
) -> Result<Vec<TypedEdge>, String> {
    let target = program_target(g, &leaves_over(slots))?;
    let mut edges = Vec::with_capacity(layers.len());
    for (layer, len) in layers {
        if *len == 0 {
            continue;
        }
        edges.push(TypedEdge {
            source_layer: (*layer).to_owned(),
            source_bytes: ByteSpan::new(0, *len)?,
            relation: RELATION.into(),
            target: target.clone(),
        });
    }
    if edges.is_empty() {
        return Err("a case whose texts are all empty".into());
    }
    operator_edges(&target, &mut edges);
    Ok(edges)
}

/// Bind each operand's slots to its role at this operator, including slots read through
/// another expression. For example, two thresholds can share exactly the same difference
/// and put it on opposite sides of a comparison. The comparison must see the strike's span.
fn operator_edges(node: &BindingTarget, edges: &mut Vec<TypedEdge>) {
    let BindingTarget::Composed { head, parts } = node else {
        return;
    };
    for (role, part) in parts {
        let mut spans = Vec::new();
        part.spans(&mut spans);
        spans.sort_unstable();
        spans.dedup();
        for (layer, bytes) in spans {
            edges.push(TypedEdge {
                source_layer: layer.to_owned(),
                source_bytes: bytes,
                relation: format!("{head}: {role}"),
                target: node.clone(),
            });
        }
        operator_edges(part, edges);
    }
}

/// The edges one program is over a listing's texts: each page bears the relation to the
/// composed program, whose leaves are that listing's own slots.
pub fn edges_of(
    g: &Graph,
    layout: &Layout<'_>,
    bodies: &BTreeMap<String, BodyRecord>,
) -> Result<Vec<TypedEdge>, String> {
    let mut layers = Vec::with_capacity(layout.pages.len() + layout.governing.len());
    for layer in layout
        .pages
        .iter()
        .copied()
        .chain(layout.governing.iter().map(String::as_str))
    {
        let body = bodies
            .get(layer)
            .ok_or_else(|| format!("a listing's page `{layer}` has no body"))?;
        layers.push((layer, body.text.len()));
    }
    let mut slots = Vec::with_capacity(layout.sites.len());
    for placed in &layout.sites {
        slots.push((
            placed.site.layer.clone(),
            ByteSpan::new(placed.site.bytes.start, placed.site.bytes.end)?,
        ));
    }
    program_edges(g, &layers, &slots)
}

/// The source of a construction's literals: its first case's pages, every slot written out of
/// them, since what a slot writes is a coordinate of each trial and never a literal.
fn construction_source(
    prepared: &Prepared<'_>,
    bodies: &BTreeMap<String, BodyRecord>,
) -> Result<Source, String> {
    let mut documents = Vec::with_capacity(prepared.layout.pages.len());
    for layer in &prepared.layout.pages {
        let body = bodies
            .get(*layer)
            .ok_or_else(|| format!("a case's page `{layer}` has no body"))?;
        let document = Document::field(
            b"corpus layer",
            layer.as_bytes(),
            Arc::from(body.text.as_bytes()),
        )
        .map_err(|e| format!("{layer}: {e:?}"))?;
        documents.push((*layer, document));
    }
    let mut texts = Vec::with_capacity(documents.len());
    for (layer, document) in &documents {
        texts.push((*layer, SourceText::read(document).map_err(|e| format!("{layer}: {e:?}"))?));
    }
    let mut varying: Vec<PassageText> = Vec::new();
    for placed in &prepared.layout.sites {
        let Some((_, text)) = texts.iter().find(|(l, _)| *l == placed.site.layer.as_str()) else {
            return Err("a slot site on a page the case does not read".into());
        };
        varying.push(
            text.cite(1, placed.site.bytes.clone())
                .map_err(|e| format!("slot site: {e:?}"))?,
        );
    }
    let layers: Vec<&SourceText<'_>> = texts.iter().map(|(_, t)| t).collect();
    Source::read_outside(&layers, &varying)
}

fn payout_key(asset: &Name) -> FlowKey {
    FlowKey {
        obligation: "settlement".into(),
        asset: (asset.registry.as_bytes().to_vec(), asset.code.as_bytes().to_vec()),
        observation: Clock::Event("determination".into()),
        due: Clock::Event("payment".into()),
    }
}

/// A listing's layout from its texts: every page, the slots each fills in order, the shape that
/// names its construction (the texts' parameters, each page's templates and slot kinds, and
/// the exact text of a page no template fills), and when the last of them became usable.
/// `None` when the texts hold no page.
pub fn layout_of<'a>(
    texts: &[&'a TextRecord],
    slot_sites: &'a BTreeMap<String, Vec<SlotSite>>,
) -> Option<(Layout<'a>, Vec<String>, u64)> {
    let mut pages: Vec<&str> = Vec::new();
    let mut sites: Vec<PlacedSite<'a>> = Vec::new();
    let mut shape = Vec::new();
    let mut usable_cut_ns = 0;
    for text in texts {
        shape.push(format!(
            "{}:{}",
            text.subject_parameter.registry, text.subject_parameter.code
        ));
        usable_cut_ns = usable_cut_ns.max(text.usable_from.cut_ns);
        for page in &text.pages {
            pages.push(page.layer.as_str());
            match slot_sites.get(&page.layer) {
                Some(placed) if !placed.is_empty() => {
                    for site in placed {
                        let numeric = quantity(&site.quote);
                        shape.push(format!(
                            "p{}:{}#{}:{}",
                            page.number,
                            site.template,
                            site.slot,
                            if numeric.is_some() { "number" } else { "word" }
                        ));
                        usable_cut_ns = usable_cut_ns.max(site.usable_cut_ns);
                        sites.push(PlacedSite { site, numeric });
                    }
                }
                Some(_) | None => shape.push(format!("p{}:{}", page.number, page.layer)),
            }
        }
    }
    if pages.is_empty() {
        return None;
    }
    Some((
        Layout {
            pages,
            sites,
            governing: Vec::new(),
        },
        shape,
        usable_cut_ns,
    ))
}

/// Why a case cannot be a trial.
enum Unready {
    /// The issuer stated no value the determination rests on, so nothing in the texts explains
    /// what it paid.
    StatedValue,
    /// The payout is stated in a unit whose numerator is no asset.
    AssetUnit,
    /// The payout, its scale or the stated value is not an exact rational.
    Payout,
    /// A text of the case is not in the view.
    Text,
    /// Routing its governing pages failed, and why.
    Governing(String),
}

/// Make a case a trial, or say why it cannot be one.
fn prepare<'a>(
    case: &'a CaseRecord,
    texts: &'a BTreeMap<String, TextRecord>,
    slot_sites: &'a BTreeMap<String, Vec<SlotSite>>,
    governing: &Governing<'_>,
) -> Result<Prepared<'a>, Unready> {
    let Some(stated_text) = case.stated_underlying_text.as_ref() else {
        return Err(Unready::StatedValue);
    };
    let Some(asset) = case.unit_asset.as_ref() else {
        return Err(Unready::AssetUnit);
    };
    let (Some(payout), Some(scale)) = (exact_rational(&case.payout), exact_rational(&case.unit_scale))
    else {
        return Err(Unready::Payout);
    };
    let stated_number = match &case.stated_underlying_exact {
        Some(exact) => Some(exact_rational(exact).ok_or(Unready::Payout)?),
        None => None,
    };
    let mut chosen = Vec::with_capacity(case.texts.len());
    for id in &case.texts {
        chosen.push(texts.get(id).ok_or(Unready::Text)?);
    }
    let (layout, shape, usable) = layout_of(&chosen, slot_sites).ok_or(Unready::Text)?;
    let sources: Vec<&Name> = case.families.sources.iter().collect();
    let parents: Vec<&Name> = case.families.parents.iter().collect();
    let layout = layout.with_governing(
        governing
            .pages_for(&sources, &parents)
            .map_err(Unready::Governing)?,
    );
    let usable_cut_ns = case.usable_from.cut_ns.max(usable);
    let sites = &layout.sites;
    let mut history = Bindings::new();
    if let Some(u) = &stated_number {
        history.insert(port_name(Port::Stated), u.clone());
    }
    for (k, placed) in sites.iter().enumerate() {
        match (&placed.numeric, &stated_number) {
            (Some(v), Some(u)) => {
                history.insert(port_name(Port::Slot(k)), v.clone());
                history.insert(port_name(Port::LessSlot(k)), u.sub(v));
            }
            (Some(v), None) => {
                history.insert(port_name(Port::Slot(k)), v.clone());
            }
            (None, Some(_) | None) => {
                let same = if *stated_text == placed.site.quote {
                    Q::one()
                } else {
                    Q::zero()
                };
                history.insert(port_name(Port::IsSlot(k)), same);
            }
        }
    }
    let construction = format!(
        "{} {}|{}|{}",
        asset.registry,
        asset.code,
        if stated_number.is_some() { "number" } else { "word" },
        shape.join("|")
    );
    let awards: Awards = BTreeMap::from([(payout_key(asset), payout.mul(&scale))]);
    Ok(Prepared {
        case,
        construction,
        shape: shape.join("|"),
        layout,
        trial: Trial { history, awards },
        usable_cut_ns,
    })
}

/// The issuer sources whose constructions are each other's alternative readings, named by the
/// constituting sources: `None` where there is none.
pub fn pool_of_sources<'a>(sources: impl IntoIterator<Item = &'a Name>) -> Option<String> {
    let mut names: Vec<String> = sources
        .into_iter()
        .map(|s| format!("{} {}", s.registry, s.code))
        .collect();
    names.sort();
    names.dedup();
    if names.is_empty() {
        return None;
    }
    Some(names.join("|"))
}

/// A case's pool: its constituting sources, or its own construction where it names none.
fn pool_of(prepared: &Prepared<'_>) -> String {
    match pool_of_sources(&prepared.case.families.sources) {
        Some(pool) => pool,
        None => format!("construction {}", prepared.construction),
    }
}

/// One construction's version space as the determinations met it.
struct Construction {
    space: Option<VersionSpace>,
    source_error: Option<String>,
    pool: String,
    shape: String,
    cases: usize,
}

/// The candidates a set of programs is over one case's texts, and whether each pays what the
/// case's determination paid. Programs that read alike over the texts are one candidate; a
/// program that reads a coordinate the case does not have is no reading of this case.
fn candidates_for(
    programs: &[&Program],
    member: &Prepared<'_>,
    bodies: &BTreeMap<String, BodyRecord>,
    census: &mut DeterminationCensus,
) -> Result<(Vec<CandidateInterpretation>, Vec<bool>), String> {
    let mut candidates: Vec<CandidateInterpretation> = Vec::new();
    let mut admitted: Vec<bool> = Vec::new();
    for g in programs {
        let Ok(paid) = g.evaluate(&member.trial.history) else {
            census.inapplicable_programs += 1;
            continue;
        };
        let edges = match edges_of(g, &member.layout, bodies) {
            Ok(e) => e,
            Err(_) => {
                census.inapplicable_programs += 1;
                continue;
            }
        };
        let ok = paid == member.trial.awards;
        match candidates.iter().position(|c| c.edges == edges) {
            Some(i) => {
                if admitted[i] != ok {
                    return Err(
                        "two programs read alike over one case's texts but pay differently".into(),
                    );
                }
            }
            None => {
                candidates.push(CandidateInterpretation {
                    edges,
                    program: (*g).clone(),
                });
                admitted.push(ok);
            }
        }
    }
    Ok((candidates, admitted))
}

/// Every lesson the determinations of a view teach, in the order they became known.
///
/// `cases` are the latest non-superseded cases of the view (any usable before its cut); the
/// version spaces see them all, in the order they became usable, and a lesson is a target of
/// the view only when it became usable inside `window`. Each determination teaches twice:
/// - within its construction, when it narrows or revises the version space (`TASK`): the
///   programs the space held against the ones the determination admits;
/// - as a reading (`READING_TASK`): the programs of every construction its issuer sources
///   govern, as they stood when it became known, each read over this listing's own texts, the
///   ones that pay what was paid against the ones that would have paid otherwise. A program
///   that reads a coordinate this listing's texts do not write is no reading of it.
pub fn lessons(
    cases: &[CaseRecord],
    texts: &BTreeMap<String, TextRecord>,
    bodies: &BTreeMap<String, BodyRecord>,
    slot_sites: &BTreeMap<String, Vec<SlotSite>>,
    governing: &Governing<'_>,
    window: Window,
) -> Result<DeterminationLessons, String> {
    let mut census = DeterminationCensus::default();
    let mut prepared: Vec<Prepared<'_>> = Vec::new();
    // One determination is scored once: of its cases (one per source in force), the first.
    let mut determinations = BTreeSet::new();
    for case in cases {
        if !determinations.insert(case.determination.as_str()) {
            continue;
        }
        census.cases += 1;
        match prepare(case, texts, slot_sites, governing) {
            Ok(p) => {
                if !p.layout.governing.is_empty() {
                    census.with_governing_pages += 1;
                }
                prepared.push(p);
            }
            Err(Unready::StatedValue) => census.without_stated_value += 1,
            Err(Unready::AssetUnit) => census.without_asset_unit += 1,
            Err(Unready::Payout) => census.unreadable_payout += 1,
            Err(Unready::Text) => census.without_text += 1,
            Err(Unready::Governing(why)) => return Err(why),
        }
    }
    prepared.sort_by(|a, b| {
        (
            a.case.usable_from.cut_ns,
            &a.case.usable_from.tape,
            a.case.usable_from.seq,
            &a.case.id,
        )
            .cmp(&(
                b.case.usable_from.cut_ns,
                &b.case.usable_from.tape,
                b.case.usable_from.seq,
                &b.case.id,
            ))
    });
    let mut constructions: BTreeMap<String, Construction> = BTreeMap::new();
    let mut pools: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut choices = Vec::new();
    let mut layers = BTreeSet::new();
    for member in &prepared {
        let pool = pool_of(member);
        pools
            .entry(pool.clone())
            .or_default()
            .insert(member.construction.clone());
        if !constructions.contains_key(&member.construction) {
            let fresh = match construction_source(member, bodies) {
                Ok(source) => Construction {
                    space: Some(VersionSpace::new(
                        source,
                        member.trial.awards.keys().cloned().collect(),
                    )?),
                    source_error: None,
                    pool: pool.clone(),
                    shape: member.shape.clone(),
                    cases: 0,
                },
                Err(why) => Construction {
                    space: None,
                    source_error: Some(format!("source: {why}")),
                    pool: pool.clone(),
                    shape: member.shape.clone(),
                    cases: 0,
                },
            };
            constructions.insert(member.construction.clone(), fresh);
        }
        let own = constructions
            .get_mut(&member.construction)
            .ok_or("a construction just made")?;
        own.cases += 1;
        let Some(space) = own.space.as_mut() else {
            census.after_unexplained += 1;
            continue;
        };
        let narrowing = match space.observe(member.trial.clone())? {
            Narrowing::Seeded => {
                census.seeded += 1;
                None
            }
            Narrowing::Confirmed => {
                census.confirmed += 1;
                None
            }
            Narrowing::Unexplained(_) => {
                census.after_unexplained += 1;
                None
            }
            Narrowing::Narrowed { before, admitted } => {
                census.narrowed += 1;
                Some((before, admitted))
            }
            Narrowing::Revised { before } => {
                census.revised += 1;
                let mut alternatives = before;
                let mut admitted = vec![false; alternatives.len()];
                for g in space.graphs() {
                    alternatives.push(g.clone());
                    admitted.push(true);
                }
                Some((alternatives, admitted))
            }
        };
        let explained = !space.graphs().is_empty();
        if !window.holds_target(member.usable_cut_ns) {
            if narrowing.is_some() {
                census.outside_window += 1;
            }
            if explained {
                census.outside_window += 1;
            }
            continue;
        }
        let mut taught = false;
        // 1. Within the construction: what this determination did to its version space.
        if let Some((alternatives, admitted)) = narrowing {
            let mut candidates: Vec<CandidateInterpretation> = Vec::new();
            for (g, &ok) in alternatives.iter().zip(&admitted) {
                let edges = edges_of(g, &member.layout, bodies)?;
                match candidates.iter().position(|c| c.edges == edges) {
                    Some(i) => {
                        let same = candidates[i].program.evaluate(&member.trial.history)?
                            == member.trial.awards;
                        if same != ok {
                            return Err(format!(
                                "two programs read alike in construction `{}` but one pays what \
                                 a determination paid and the other does not",
                                member.construction
                            ));
                        }
                    }
                    None => candidates.push(CandidateInterpretation {
                        edges,
                        program: g.clone(),
                    }),
                }
            }
            // classified(wire_fact): a choice is between two alternatives at least
            if candidates.len() < 2 {
                census.indistinct += 1;
            } else {
                let supervision = derive_supervision(
                    format!("{TASK}:{}", member.case.id),
                    TASK.into(),
                    &candidates,
                    &[ObservedHistory {
                        facts: member.trial.history.clone(),
                        expected: member.trial.awards.clone(),
                    }],
                    &[],
                    &Bindings::new(),
                )?;
                match supervision.choice {
                    Some(choice) => {
                        if supervision.next_distinguishing_world.is_some() {
                            census.open_questions += 1;
                        }
                        census.choices += 1;
                        taught = true;
                        choices.push(choice);
                    }
                    None => census.indistinct += 1,
                }
            }
        }
        // 2. As a reading: every program its issuer sources' constructions hold, over this
        //    listing's own texts. Only a listing whose own construction is explained has a
        //    meaning among them.
        if explained {
            let pooled: Vec<&Program> = pools
                .get(&pool)
                .ok_or("a pool just made")?
                .iter()
                .filter_map(|k| constructions.get(k))
                .filter_map(|c| c.space.as_ref())
                .flat_map(|s| s.graphs().iter())
                .collect();
            let (candidates, admitted) = candidates_for(&pooled, member, bodies, &mut census)?;
            // classified(wire_fact): a choice is between two alternatives at least
            if candidates.len() >= 2
                && admitted.iter().any(|&a| a)
                && admitted.iter().any(|&a| !a)
            {
                let choice = GraphChoice {
                    id: format!("{READING_TASK}:{}", member.case.id),
                    task: READING_TASK.into(),
                    alternatives: candidates.into_iter().map(|c| c.edges).collect(),
                    compatible: admitted,
                }
                .distinguishing()?;
                census.readings += 1;
                taught = true;
                choices.push(choice);
            } else {
                census.readings_without_contrast += 1;
            }
        }
        if taught {
            for layer in &member.layout.pages {
                layers.insert((*layer).to_owned());
            }
            for layer in &member.layout.governing {
                layers.insert(layer.clone());
            }
        }
    }
    let mut compiled = Vec::with_capacity(constructions.len());
    for (construction, c) in constructions {
        census.constructions += 1;
        let (programs, unexplained) = match (&c.space, c.source_error) {
            (Some(space), _) => (
                space.graphs().to_vec(),
                space.unexplained().map(str::to_owned),
            ),
            (None, why) => (vec![], why),
        };
        match &unexplained {
            Some(why) => {
                *census
                    .unexplained_constructions
                    .entry(why.clone())
                    .or_default() += 1;
            }
            None => {
                census.explained_constructions += 1;
                census.reproduced_cases += c.cases;
            }
        }
        compiled.push(ConstructionPrograms {
            construction,
            shape: c.shape,
            pool: c.pool,
            cases: c.cases,
            programs,
            unexplained,
        });
    }
    Ok(DeterminationLessons {
        choices,
        census,
        constructions: compiled,
        layers,
    })
}
