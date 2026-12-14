//! Provenance-stratified, gauge-free Credal E-Graph for System One (`ACCEPTANCE.md` D3,
//! `docs/SYSTEM_ONE.md` §3.5, aligned with `S1/CredalEGraph.lean`).
//!
//! Realizes the five structural invariants natively in pure exact-rational Rust (zero
//! autoregressive text generation, zero invented symbols, zero closed enumerations):
//! 1. **Verbatim-span coordinate unification:** vertices are content-addressed verbatim spans
//!    `(layer_sha256, ByteSpan)` grouped by canonical union-find (`CoordClasses`) whose root is
//!    strictly the lexicographically least span — guaranteeing exact arrival-order and
//!    renaming invariance.
//! 2. **5-stratum upward-only provenance non-interference:**
//!    `FactualRecord < CorpusDeclaration < DefinitionalEquality < NormativeConsequence < QueryHypothesis`.
//!    What an assertion depends on is computed by the graph, never stated by its producer: an
//!    edge that reads coordinates depends on every unification that formed their classes. Any
//!    delta after which an edge depends on a stratum above its own fails closed and leaves the
//!    graph as it was; query hypotheses fork without mutating any lower stratum.
//! 3. **Exact DBSP incremental clause maintenance (`O(|ΔD|)`):** adding, amending, or
//!    retracting one clause updates only its own signed hyperedge contribution, commutes
//!    bit-for-bit with full reconstruction, and leaves disjoint dependency cones untouched.
//! 4. **Strict separation of factual accumulation (`⊕_ev`) vs normative override (`⊕_norm`):**
//!    positive-MECE open-world aggregation (`Exhaustive`, `PartialOpen`, `Omitted`) obeys exact
//!    Galois monotonicity (never silently defaulting unmentioned events to zero), while
//!    three-valued Catala overrides (`Active`, `Inapplicable`, `Undefined`) block undefined-guard
//!    fallthrough and keep `Void`/`Review`/`Undefined` strictly apart from `0`.
//! 5. **Factorized credal hyperedges, lossless local collapse, and strict `Γ` vs `K` lowering:**
//!    competing interpretations coexist intact with exact rational weights (`Q`), collapse
//!    losslessly (`TV = 0`) iff `formula::Graph::separate` proves agreement on every admissible
//!    world, and route `VenueEnforced` walls to hard `Γ` while keeping `Inferred` walls strictly
//!    inside calibrated credal `K` priced with their measured empirical wall-failure mass.

use std::collections::{BTreeMap, BTreeSet};

use exact::amount::{Rounding, ScalarExpr as E};
use exact::num::{Cmp, Mag, PosMag, Q, Sign};
use sha2::{Digest, Sha256};

use crate::formula::{Bindings, Difference, Graph, ValueExpr};
use crate::semantic::graph::ByteSpan;
use crate::source_text::address;

/// Content-addressed verbatim span identifying a world coordinate with zero invented symbols.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CoordSpan {
    pub layer: String,
    pub bytes: ByteSpan,
}

impl CoordSpan {
    pub fn new(layer: String, bytes: ByteSpan) -> Result<Self, String> {
        if layer.is_empty() {
            return Err("empty layer digest in CoordSpan".into());
        }
        Ok(Self { layer, bytes })
    }
}

/// Content-addressed identity of one governing or factual clause (`O(|ΔD|)` DBSP unit).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClauseId {
    pub layer: String,
    pub bytes: ByteSpan,
}

impl ClauseId {
    pub fn new(layer: String, bytes: ByteSpan) -> Result<Self, String> {
        if layer.is_empty() {
            return Err("empty layer digest in ClauseId".into());
        }
        Ok(Self { layer, bytes })
    }
}

/// Five strictly ordered provenance strata enforcing upward-only non-interference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stratum {
    FactualRecord,
    CorpusDeclaration,
    DefinitionalEquality,
    NormativeConsequence,
    QueryHypothesis,
}

impl Stratum {
    fn tag(self) -> u8 {
        match self {
            Self::FactualRecord => 1,
            Self::CorpusDeclaration => 2,
            Self::DefinitionalEquality => 3,
            Self::NormativeConsequence => 4,
            Self::QueryHypothesis => 5,
        }
    }
}

/// Strict boundary between venue-enforced hard admissibility (`Γ`) and calibrated inferred
/// semantic walls (`K`). An inferred wall NEVER silently enters `Γ`.
#[derive(Clone, PartialEq, Eq)]
pub enum WallAuthority {
    /// Enforced directly by the venue/clearinghouse declaration or protocol.
    VenueEnforced { source: String },
    /// Inferred by a versioned reader; enters `K` priced explicitly with measured failure mass.
    Inferred {
        reader_version: String,
        empirical_failure_rate: Q,
    },
}

impl WallAuthority {
    pub fn validate(&self) -> Result<(), String> {
        match self {
            Self::VenueEnforced { source } => {
                if source.is_empty() {
                    return Err("empty venue-enforced authority source".into());
                }
                Ok(())
            }
            Self::Inferred {
                reader_version,
                empirical_failure_rate,
            } => {
                if reader_version.is_empty() {
                    return Err("empty reader version on inferred wall".into());
                }
                if empirical_failure_rate.is_negative()
                    || empirical_failure_rate.compare(&Q::one()) == Cmp::Greater
                {
                    return Err("empirical wall failure rate must lie in [0, 1]".into());
                }
                Ok(())
            }
        }
    }
}

/// Three-valued guard state for Catala normative override semantics (`catalaEdgeOverride`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GuardState {
    Active,
    Inapplicable,
    Undefined,
}

/// Three-valued / graded normative outcome keeping `Void`, `Review`, and `Undefined`
/// strictly separate from a numeric payout of zero.
#[derive(Clone, PartialEq, Eq)]
pub enum NormativeOutcome {
    Cash(Q),
    Void,
    Review,
    Undefined,
}

/// Exact three-valued Catala guarded override (`S1/CredalEGraph.lean:catalaEdgeOverride`):
/// - `Active` overrides the base rule with `override_effect`;
/// - `Inapplicable` falls through to `base_effect`;
/// - `Undefined` blocks fallback to `base_effect` and stays `NormativeOutcome::Undefined`.
pub fn catala_override(
    guard: GuardState,
    override_effect: NormativeOutcome,
    base_effect: NormativeOutcome,
) -> NormativeOutcome {
    match guard {
        GuardState::Active => override_effect,
        GuardState::Inapplicable => base_effect,
        GuardState::Undefined => NormativeOutcome::Undefined,
    }
}

/// Positive-MECE exhaustiveness effect for open-world nonnegative multiset aggregations
/// (`S1/CredalEGraph.lean:Exhaustiveness`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Exhaustiveness {
    Exhaustive,
    PartialOpen,
    Omitted,
}

/// Exact compliance status of an open-world aggregate against a cap (`total <= cap`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapVerdict {
    /// Every admissible total satisfies `total <= cap`.
    Complies,
    /// Every admissible total satisfies `total > cap` (settles breach even on `PartialOpen`).
    Breached,
    /// Compatible worlds exist on both sides of `cap` (never silently defaulted to `0`).
    Unsettled,
}

/// Exact open-world nonnegative multiset aggregate obeying Galois monotonicity:
/// `{obs_sum} ⊆ [obs_sum, ∞) ⊆ [0, ∞)`.
#[derive(Clone, PartialEq, Eq)]
pub struct OpenWorldAggregate {
    pub exhaustiveness: Exhaustiveness,
    pub observed: Vec<Q>,
}

impl OpenWorldAggregate {
    pub fn new(exhaustiveness: Exhaustiveness, observed: Vec<Q>) -> Result<Self, String> {
        if observed.iter().any(Q::is_negative) {
            return Err("open-world nonnegative aggregate received negative observation".into());
        }
        Ok(Self {
            exhaustiveness,
            observed,
        })
    }

    /// Exact sum of observed nonnegative values.
    pub fn observed_sum(&self) -> Q {
        let mut total = Q::zero();
        for x in &self.observed {
            total = total.add(x);
        }
        total
    }

    /// Exact admissible lower and optional upper bound `(lower, upper)` over `ℚ`.
    pub fn bounds(&self) -> (Q, Option<Q>) {
        match self.exhaustiveness {
            Exhaustiveness::Exhaustive => {
                let s = self.observed_sum();
                (s.clone(), Some(s))
            }
            Exhaustiveness::PartialOpen => (self.observed_sum(), None),
            Exhaustiveness::Omitted => (Q::zero(), None),
        }
    }

    /// Check `total <= cap` faithfully without silent-zero defaulting.
    pub fn check_cap(&self, cap: &Q) -> CapVerdict {
        let (lo, hi) = self.bounds();
        if lo.compare(cap) == Cmp::Greater {
            return CapVerdict::Breached;
        }
        match hi {
            Some(upper) if upper.compare(cap) != Cmp::Greater => CapVerdict::Complies,
            Some(_) => CapVerdict::Breached,
            None => CapVerdict::Unsettled,
        }
    }
}

/// One typed hyperedge payload asserted by a clause inside the Credal E-Graph.
#[derive(Clone, PartialEq, Eq)]
pub enum HyperEdgeKind {
    /// Unify two verbatim spans into one shared underlying world coordinate.
    CoordinateUnify {
        left: CoordSpan,
        right: CoordSpan,
        authority: WallAuthority,
    },
    /// Factual positive observation attached to a verbatim coordinate span (`⊕_ev`).
    FactualObservation {
        coord: CoordSpan,
        value: Q,
    },
    /// Structural semantic wall (`ValueExpr` predicate holding on admissible worlds),
    /// explicitly tagged with `VenueEnforced` (`Γ`) vs `Inferred` (`K`).
    SemanticWall {
        coords: Vec<CoordSpan>,
        predicate: ValueExpr,
        authority: WallAuthority,
    },
    /// Normative payoff program branch (`⊕_norm`), with optional precedence over another clause.
    NormativeBranch {
        coords: Vec<CoordSpan>,
        overrides: Vec<ClauseId>,
        program: Graph,
    },
    /// A reading of one listing: the programs its texts can mean, each with the reader's exact
    /// weight, kept whole (never convexified into one program) until every admissible world
    /// shows them equal.
    NormativeReading {
        coords: Vec<CoordSpan>,
        alternatives: Vec<CredalAlternative>,
    },
}

/// One provenance-tagged hyperedge stored in the E-Graph. What it depends on is the graph's to
/// compute ([`CredalEGraph::dependencies`]), not its producer's to state.
#[derive(Clone, PartialEq, Eq)]
pub struct HyperEdge {
    pub id: String,
    pub stratum: Stratum,
    pub kind: HyperEdgeKind,
}

impl HyperEdge {
    /// Enforce the stratum each kind of assertion belongs to and its authority invariants.
    pub fn validate(&self) -> Result<(), String> {
        if self.id.is_empty() {
            return Err("empty hyperedge id".into());
        }
        match &self.kind {
            HyperEdgeKind::CoordinateUnify { authority, .. } => {
                if self.stratum < Stratum::DefinitionalEquality {
                    return Err("coordinate unification requires stratum >= DefinitionalEquality".into());
                }
                authority.validate()?;
            }
            HyperEdgeKind::FactualObservation { .. } => {
                if self.stratum != Stratum::FactualRecord
                    && self.stratum != Stratum::QueryHypothesis
                {
                    return Err(
                        "factual observation must sit at FactualRecord or QueryHypothesis".into(),
                    );
                }
            }
            HyperEdgeKind::SemanticWall { authority, .. } => {
                authority.validate()?;
            }
            HyperEdgeKind::NormativeBranch { .. } => {
                if self.stratum < Stratum::NormativeConsequence {
                    return Err("normative branch requires stratum >= NormativeConsequence".into());
                }
            }
            HyperEdgeKind::NormativeReading { alternatives, .. } => {
                if self.stratum < Stratum::NormativeConsequence {
                    return Err("normative reading requires stratum >= NormativeConsequence".into());
                }
                if alternatives.is_empty() {
                    return Err("a reading with no alternative program".into());
                }
                let mut total = Q::zero();
                for alt in alternatives {
                    if alt.weight.is_negative() {
                        return Err(format!("negative credal weight on `{}`", alt.label));
                    }
                    total = total.add(&alt.weight);
                }
                if total != Q::one() {
                    return Err("a reading's weights must sum exactly to 1".into());
                }
            }
        }
        Ok(())
    }

    fn touched_coords(&self) -> Vec<&CoordSpan> {
        match &self.kind {
            HyperEdgeKind::CoordinateUnify { left, right, .. } => vec![left, right],
            HyperEdgeKind::FactualObservation { coord, .. } => vec![coord],
            HyperEdgeKind::SemanticWall { coords, .. }
            | HyperEdgeKind::NormativeBranch { coords, .. }
            | HyperEdgeKind::NormativeReading { coords, .. } => coords.iter().collect(),
        }
    }

    /// Whether the edge reads its coordinates' classes (so depends on how they were formed).
    /// A factual observation is about its own span and reads no class.
    fn reads_classes(&self) -> bool {
        match &self.kind {
            HyperEdgeKind::FactualObservation { .. } => false,
            HyperEdgeKind::CoordinateUnify { .. }
            | HyperEdgeKind::SemanticWall { .. }
            | HyperEdgeKind::NormativeBranch { .. }
            | HyperEdgeKind::NormativeReading { .. } => true,
        }
    }
}

/// One weighted alternative inside an uncertain credal hyperedge (`EffectMECE`, zero collapse).
#[derive(Clone, PartialEq, Eq)]
pub struct CredalAlternative {
    pub label: String,
    pub weight: Q,
    pub program: Graph,
}

/// Result of attempting exact lossless single-hyperedge collapse (`localHyperedgeLosslessCollapse`).
pub enum CollapseVerdict {
    /// Every positive-weight alternative agrees on EVERY admissible world in `Γ` (`TV = 0`).
    LosslessCollapsed { consensus: Graph },
    /// Competing positive-weight alternatives disagree on admissible world `witness.history`;
    /// all competing interpretations remain intact (zero mode collapse).
    RetainedCompeting {
        alternatives: Vec<CredalAlternative>,
        witness: Box<Difference>,
    },
}

/// `2^n` exactly.
fn power_of_two(n: u32) -> Mag {
    // classified(wire_fact): a limb of `Mag` holds 64 bits
    let limb = 64u32;
    let mut limbs = vec![0u64; usize::try_from(n / limb).expect("a limb count")];
    limbs.push(1u64 << (n % limb));
    Mag::from_limbs(limbs)
}

/// The exact rational a finite `f32` is. Every finite binary32 value is a dyadic rational:
/// its significand times a power of two (IEEE 754 binary32: 1 sign bit, 8 exponent bits biased by
/// 127, 23 fraction bits; a zero exponent field is subnormal, with no implicit bit).
pub fn exact_f32(p: f32) -> Result<Q, String> {
    if !p.is_finite() {
        return Err("not a finite number".into());
    }
    let bits = p.to_bits();
    // classified(wire_fact): IEEE 754 binary32 field positions and widths
    let (sign_bit, exponent_shift, exponent_mask, fraction_mask) = (31u32, 23u32, 0xffu32, 0x7f_ffffu32);
    // classified(wire_fact): IEEE 754 binary32 exponent bias (127) plus fraction bits (23)
    let shift = 150u32;
    let sign = if bits >> sign_bit == 1 { Sign::Neg } else { Sign::Pos };
    let exponent = (bits >> exponent_shift) & exponent_mask;
    let fraction = bits & fraction_mask;
    let (significand, scale_up, scale_down) = if exponent == 0 {
        // Subnormal: fraction · 2^-149.
        (fraction, 0u32, shift - 1)
    } else {
        let significand = fraction | (1u32 << exponent_shift);
        if exponent >= shift {
            (significand, exponent - shift, 0u32)
        } else {
            (significand, 0u32, shift - exponent)
        }
    };
    if significand == 0 {
        return Ok(Q::zero());
    }
    let numer = Mag::from_u64(u64::from(significand)).mul(&power_of_two(scale_up));
    let denom = PosMag::from_mag(power_of_two(scale_down)).ok_or("a power of two is positive")?;
    Ok(Q::from_ratio(sign, numer, denom))
}

/// Calibrated probabilities (a softmax read back as `f32`) as exact rational weights that sum to
/// exactly one: each `f32` is the dyadic rational it is, divided by their exact sum. No rounding
/// rule enters.
pub fn exact_credal_weights(probs: &[f32]) -> Result<Vec<Q>, String> {
    if probs.is_empty() {
        return Err("empty probability distribution".into());
    }
    let mut raw = Vec::with_capacity(probs.len());
    let mut total = Q::zero();
    for &p in probs {
        let q = exact_f32(p)?;
        if q.is_negative() {
            return Err("invalid probability weight".into());
        }
        total = total.add(&q);
        raw.push(q);
    }
    let Q::Of { sign, size } = total else {
        return Err("zero-mass probability distribution".into());
    };
    Ok(raw.into_iter().map(|q| q.over(sign, &size)).collect())
}

/// Attempt exact lossless local collapse on one uncertain hyperedge without touching any
/// other hyperedge (`S1/CredalEGraph.lean:localHyperedgeLosslessCollapse`).
pub fn collapse_if_lossless(
    alternatives: &[CredalAlternative],
    domain: &[ValueExpr],
    fixed: &Bindings,
) -> Result<CollapseVerdict, String> {
    if alternatives.is_empty() {
        return Err("credal hyperedge requires at least one alternative".into());
    }
    let mut weight_sum = Q::zero();
    let mut active = Vec::new();
    for alt in alternatives {
        if alt.weight.is_negative() {
            return Err(format!("negative credal weight on `{}`", alt.label));
        }
        weight_sum = weight_sum.add(&alt.weight);
        if alt.weight.is_positive() {
            active.push(alt);
        }
    }
    if weight_sum != Q::one() {
        return Err("credal hyperedge weights must sum exactly to 1".into());
    }
    let first = active
        .first()
        .ok_or("credal hyperedge has zero positive-weight alternatives")?;
    for other in active.iter().skip(1) {
        if let Some(diff) = first.program.separate(&other.program, domain, fixed)? {
            return Ok(CollapseVerdict::RetainedCompeting {
                alternatives: alternatives.to_vec(),
                witness: Box::new(diff),
            });
        }
    }
    Ok(CollapseVerdict::LosslessCollapsed {
        consensus: first.program.clone(),
    })
}

/// Gauge-free canonical union-find over verbatim `CoordSpan`s.
/// Representative of every equivalence class is strictly the lexicographically smallest span,
/// guaranteeing exact arrival-order invariance.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoordClasses {
    parent: BTreeMap<CoordSpan, CoordSpan>,
}

impl CoordClasses {
    pub fn register(&mut self, span: &CoordSpan) {
        self.parent
            .entry(span.clone())
            .or_insert_with(|| span.clone());
    }

    pub fn find(&self, span: &CoordSpan) -> CoordSpan {
        let mut cur = span.clone();
        while let Some(p) = self.parent.get(&cur) {
            if p == &cur {
                break;
            }
            cur = p.clone();
        }
        cur
    }

    pub fn unify(&mut self, a: &CoordSpan, b: &CoordSpan) -> CoordSpan {
        self.register(a);
        self.register(b);
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return ra;
        }
        let (root, child) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parent.insert(child, root.clone());
        root
    }

    /// Return every canonical coordinate class sorted deterministically.
    pub fn classes(&self) -> BTreeMap<CoordSpan, BTreeSet<CoordSpan>> {
        let mut out = BTreeMap::<CoordSpan, BTreeSet<CoordSpan>>::new();
        for span in self.parent.keys() {
            let root = self.find(span);
            out.entry(root).or_default().insert(span.clone());
        }
        out
    }
}

/// Calibrated inferred wall carried strictly in `K` (never promoted into venue-enforced `Γ`).
#[derive(Clone, PartialEq, Eq)]
pub struct CredalWall {
    pub edge_id: String,
    pub reader_version: String,
    pub empirical_failure_rate: Q,
    pub predicate: ValueExpr,
}

/// One listing's reading as lowered: collapsed to one program where every admissible world shows
/// its alternatives equal, or kept whole with the world that separates two of them.
pub enum LoweredReading {
    Collapsed {
        clause: ClauseId,
        edge: String,
        program: Graph,
    },
    Competing {
        clause: ClauseId,
        edge: String,
        alternatives: Vec<CredalAlternative>,
        witness: Box<Difference>,
    },
}

/// Lowered exact-core seam separating hard venue-enforced `Γ` from calibrated credal `K`.
pub struct LoweredJointRelation {
    pub coordinate_classes: BTreeMap<CoordSpan, BTreeSet<CoordSpan>>,
    /// Venue-enforced hard constraints entering `Γ`.
    pub gamma_constraints: Vec<ValueExpr>,
    /// Inferred semantic walls entering `K` with explicit empirical failure mass.
    pub credal_walls: Vec<CredalWall>,
    /// Intact non-convexified normative payoff branches.
    pub normative_programs: Vec<(ClauseId, String, Graph)>,
    /// Every listing's reading, collapsed or competing.
    pub readings: Vec<LoweredReading>,
}

/// Where an edge lives: its clause and its id.
type EdgeKey = (ClauseId, String);

/// Provenance-stratified, incrementally maintained Credal E-Graph (`O(|ΔD|)`).
///
/// Beside the clauses it keeps, for every coordinate span, the edges that touch it, and the
/// venue-enforced coordinate classes. A delta touches only the components of the spans its
/// edges touch: their classes are rebuilt from the unifications inside them, and every edge in
/// them is checked for what it depends on. Nothing outside those components is read.
#[derive(Clone, Default)]
pub struct CredalEGraph {
    clauses: BTreeMap<ClauseId, Vec<HyperEdge>>,
    touching: BTreeMap<CoordSpan, BTreeSet<EdgeKey>>,
    venue: CoordClasses,
}

fn hash_mag(h: &mut Sha256, m: &Mag) {
    let n = m.limb_len();
    h.update(u64::try_from(n).expect("a limb count").to_le_bytes());
    for i in 0..n {
        h.update(m.limb_at(i).to_le_bytes());
    }
}

fn hash_q(h: &mut Sha256, q: &Q) {
    match q {
        Q::Zero => h.update(b"q0"),
        Q::Of { sign, size } => {
            h.update(match sign {
                Sign::Pos => b"q+",
                Sign::Neg => b"q-",
            });
            hash_mag(h, size.numer().as_mag());
            hash_mag(h, size.denom().as_mag());
        }
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    h.update(u64::try_from(s.len()).expect("a length").to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_expr(h: &mut Sha256, e: &ValueExpr) {
    match e {
        E::Const { value } => {
            h.update(b"c");
            hash_q(h, value);
        }
        E::Input { name } => {
            h.update(b"i");
            hash_str(h, name);
        }
        E::Add { a, b } => {
            h.update(b"+");
            hash_expr(h, a);
            hash_expr(h, b);
        }
        E::Mul { a, b } => {
            h.update(b"*");
            hash_expr(h, a);
            hash_expr(h, b);
        }
        E::Neg { a } => {
            h.update(b"-");
            hash_expr(h, a);
        }
        E::DivOr { a, b, otherwise } => {
            h.update(b"/");
            hash_expr(h, a);
            hash_expr(h, b);
            hash_expr(h, otherwise);
        }
        E::Least { a, b } => {
            h.update(b"m");
            hash_expr(h, a);
            hash_expr(h, b);
        }
        E::Greatest { a, b } => {
            h.update(b"M");
            hash_expr(h, a);
            hash_expr(h, b);
        }
        E::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            h.update(b"?");
            hash_expr(h, a);
            hash_expr(h, b);
            hash_expr(h, when_le);
            hash_expr(h, otherwise);
        }
        E::Round { mode, quantum, a } => {
            h.update(match mode {
                Rounding::Down => b"rD",
                Rounding::Up => b"rU",
                Rounding::HalfUp => b"rH",
                Rounding::HalfEven => b"rE",
            });
            hash_mag(h, quantum.numer().as_mag());
            hash_mag(h, quantum.denom().as_mag());
            hash_expr(h, a);
        }
    }
}

fn hash_evidence(h: &mut Sha256, evidence: &[crate::source_text::PassageText]) -> Result<(), String> {
    h.update(u64::try_from(evidence.len()).expect("a count").to_le_bytes());
    for passage in evidence {
        hash_str(h, &address(passage)?.to_string());
    }
    Ok(())
}

fn hash_graph(h: &mut Sha256, g: &Graph) -> Result<(), String> {
    h.update(b"R");
    for r in &g.requirements {
        hash_str(h, &r.obligation);
        hash_expr(h, &r.when);
        hash_evidence(h, &r.evidence)?;
    }
    h.update(b"F");
    for f in &g.flows {
        hash_str(h, &f.key.obligation);
        hash_str(h, &String::from_utf8_lossy(&f.key.asset.0));
        hash_str(h, &String::from_utf8_lossy(&f.key.asset.1));
        hash_str(h, &format!("{:?}", f.key.observation));
        hash_str(h, &format!("{:?}", f.key.due));
        hash_expr(h, &f.when);
        hash_expr(h, &f.amount);
        hash_evidence(h, &f.evidence)?;
    }
    Ok(())
}

fn hash_authority(h: &mut Sha256, a: &WallAuthority) {
    match a {
        WallAuthority::VenueEnforced { source } => {
            h.update(b"V");
            hash_str(h, source);
        }
        WallAuthority::Inferred {
            reader_version,
            empirical_failure_rate,
        } => {
            h.update(b"I");
            hash_str(h, reader_version);
            hash_q(h, empirical_failure_rate);
        }
    }
}

/// Every byte an edge says, so two graphs with one digest say the same thing.
fn hash_edge(h: &mut Sha256, edge: &HyperEdge) -> Result<(), String> {
    h.update(b"E");
    hash_str(h, &edge.id);
    h.update([edge.stratum.tag()]);
    match &edge.kind {
        HyperEdgeKind::CoordinateUnify {
            left,
            right,
            authority,
        } => {
            h.update(b"u");
            update_span_hash(h, left);
            update_span_hash(h, right);
            hash_authority(h, authority);
        }
        HyperEdgeKind::FactualObservation { coord, value } => {
            h.update(b"o");
            update_span_hash(h, coord);
            hash_q(h, value);
        }
        HyperEdgeKind::SemanticWall {
            coords,
            predicate,
            authority,
        } => {
            h.update(b"w");
            for c in coords {
                update_span_hash(h, c);
            }
            hash_expr(h, predicate);
            hash_authority(h, authority);
        }
        HyperEdgeKind::NormativeBranch {
            coords,
            overrides,
            program,
        } => {
            h.update(b"n");
            for c in coords {
                update_span_hash(h, c);
            }
            for o in overrides {
                hash_str(h, &o.layer);
                h.update(o.bytes.start.to_le_bytes());
                h.update(o.bytes.end.to_le_bytes());
            }
            hash_graph(h, program)?;
        }
        HyperEdgeKind::NormativeReading {
            coords,
            alternatives,
        } => {
            h.update(b"r");
            for c in coords {
                update_span_hash(h, c);
            }
            for alt in alternatives {
                hash_str(h, &alt.label);
                hash_q(h, &alt.weight);
                hash_graph(h, &alt.program)?;
            }
        }
    }
    Ok(())
}

fn update_span_hash(h: &mut Sha256, span: &CoordSpan) {
    h.update(span.layer.as_bytes());
    h.update(b"\0");
    h.update(span.bytes.start.to_le_bytes());
    h.update(span.bytes.end.to_le_bytes());
}

impl CredalEGraph {
    fn edge(&self, key: &EdgeKey) -> Option<&HyperEdge> {
        self.clauses
            .get(&key.0)?
            .iter()
            .find(|e| e.id == key.1)
    }

    /// The spans connected to `seeds` through unifications of any authority, and the
    /// unification edges that connect them.
    fn component(&self, seeds: &BTreeSet<CoordSpan>) -> (BTreeSet<CoordSpan>, BTreeSet<EdgeKey>) {
        let mut spans = BTreeSet::new();
        let mut unifications = BTreeSet::new();
        let mut frontier: Vec<CoordSpan> = seeds.iter().cloned().collect();
        while let Some(span) = frontier.pop() {
            if !spans.insert(span.clone()) {
                continue;
            }
            let Some(keys) = self.touching.get(&span) else {
                continue;
            };
            for key in keys {
                let Some(edge) = self.edge(key) else {
                    continue;
                };
                if let HyperEdgeKind::CoordinateUnify { left, right, .. } = &edge.kind {
                    unifications.insert(key.clone());
                    for next in [left, right] {
                        if !spans.contains(next) {
                            frontier.push(next.clone());
                        }
                    }
                }
            }
        }
        (spans, unifications)
    }

    /// Every stratum an edge depends on: the strata of the unifications that formed the
    /// classes of the coordinates it reads. A factual observation reads no class.
    pub fn dependencies(&self, edge: &HyperEdge) -> BTreeSet<Stratum> {
        if !edge.reads_classes() {
            return BTreeSet::new();
        }
        let seeds: BTreeSet<CoordSpan> = edge.touched_coords().into_iter().cloned().collect();
        let (_, unifications) = self.component(&seeds);
        unifications
            .iter()
            .filter(|key| !(key.1 == edge.id && self.edge(key).is_some_and(|e| e == edge)))
            .filter_map(|key| self.edge(key))
            .map(|e| e.stratum)
            .collect()
    }

    fn index(&mut self, clause: &ClauseId, edges: &[HyperEdge]) {
        for edge in edges {
            for c in edge.touched_coords() {
                self.touching
                    .entry(c.clone())
                    .or_default()
                    .insert((clause.clone(), edge.id.clone()));
            }
        }
    }

    fn unindex(&mut self, clause: &ClauseId, edges: &[HyperEdge]) {
        for edge in edges {
            for c in edge.touched_coords() {
                if let Some(keys) = self.touching.get_mut(c) {
                    keys.remove(&(clause.clone(), edge.id.clone()));
                    if keys.is_empty() {
                        self.touching.remove(c);
                    }
                }
            }
        }
    }

    /// Rebuild the venue classes of one component from the unifications inside it.
    fn reclass(&mut self, spans: &BTreeSet<CoordSpan>, unifications: &BTreeSet<EdgeKey>) {
        for span in spans {
            self.venue.parent.remove(span);
        }
        for span in spans {
            if self.touching.contains_key(span) {
                self.venue.register(span);
            }
        }
        let venue_pairs: Vec<(CoordSpan, CoordSpan)> = unifications
            .iter()
            .filter_map(|key| self.edge(key))
            .filter_map(|edge| match &edge.kind {
                HyperEdgeKind::CoordinateUnify {
                    left,
                    right,
                    authority: WallAuthority::VenueEnforced { .. },
                } => Some((left.clone(), right.clone())),
                HyperEdgeKind::CoordinateUnify { .. }
                | HyperEdgeKind::FactualObservation { .. }
                | HyperEdgeKind::SemanticWall { .. }
                | HyperEdgeKind::NormativeBranch { .. }
                | HyperEdgeKind::NormativeReading { .. } => None,
            })
            .collect();
        for (left, right) in venue_pairs {
            self.venue.unify(&left, &right);
        }
    }

    /// Apply an exact DBSP clause delta: retract any previous hyperedges emitted by `clause`
    /// and insert `edges` (empty `edges` cleanly retracts the clause). Only the components of
    /// the spans the old and new edges touch are read and rebuilt. Fails closed, leaving the
    /// graph exactly as it was, on any edge that is malformed or that would depend on a stratum
    /// above its own.
    pub fn apply_clause_delta(
        &mut self,
        clause: ClauseId,
        mut edges: Vec<HyperEdge>,
    ) -> Result<(), String> {
        let mut seen_ids = BTreeSet::new();
        for edge in &edges {
            edge.validate()?;
            if !seen_ids.insert(edge.id.as_str()) {
                return Err(format!("duplicate hyperedge id `{}` in clause", edge.id));
            }
        }
        // Canonical order by edge id for strict arrival-order invariance.
        edges.sort_by(|a, b| a.id.cmp(&b.id));
        let previous = self.clauses.get(&clause).cloned();
        let mut seeds = BTreeSet::new();
        for edge in previous.iter().flatten().chain(&edges) {
            for c in edge.touched_coords() {
                seeds.insert(c.clone());
            }
        }
        // The component before the delta, so the spans it leaves are reclassed too.
        let (spans_before, _) = self.component(&seeds);
        if let Some(old) = &previous {
            self.unindex(&clause, old);
        }
        if edges.is_empty() {
            self.clauses.remove(&clause);
        } else {
            self.index(&clause, &edges);
            self.clauses.insert(clause.clone(), edges);
        }
        let (spans_after, unifications) = self.component(&seeds);
        // Every edge of the affected component must depend on no stratum above its own.
        let mut affected: BTreeSet<EdgeKey> = BTreeSet::new();
        for span in &spans_after {
            if let Some(keys) = self.touching.get(span) {
                affected.extend(keys.iter().cloned());
            }
        }
        let mut violation = None;
        for key in &affected {
            let Some(edge) = self.edge(key) else {
                continue;
            };
            if let Some(dep) = self.dependencies(edge).into_iter().find(|d| *d > edge.stratum) {
                violation = Some(format!(
                    "provenance non-interference violation on `{}`: stratum {:?} would depend on higher stratum {:?}",
                    edge.id, edge.stratum, dep
                ));
                break;
            }
        }
        if let Some(why) = violation {
            // Restore the clause as it was, and the classes with it.
            let current = self.clauses.get(&clause).cloned();
            if let Some(cur) = &current {
                self.unindex(&clause, cur);
            }
            match previous {
                Some(old) => {
                    self.index(&clause, &old);
                    self.clauses.insert(clause, old);
                }
                None => {
                    self.clauses.remove(&clause);
                }
            }
            let (spans, unifications) = self.component(&seeds);
            let all: BTreeSet<CoordSpan> = spans.union(&spans_before).cloned().collect();
            self.reclass(&all, &unifications);
            return Err(why);
        }
        let all: BTreeSet<CoordSpan> = spans_after.union(&spans_before).cloned().collect();
        self.reclass(&all, &unifications);
        Ok(())
    }

    /// Fork the hypergraph for a read-time query hypothesis strictly at `Stratum::QueryHypothesis`,
    /// leaving `self` completely unchanged (non-disturbing forked read).
    pub fn fork_with_hypothesis(
        &self,
        clause: ClauseId,
        edges: Vec<HyperEdge>,
    ) -> Result<Self, String> {
        for edge in &edges {
            if edge.stratum != Stratum::QueryHypothesis {
                return Err("fork_with_hypothesis only accepts Stratum::QueryHypothesis edges".into());
            }
        }
        let mut forked = self.clone();
        forked.apply_clause_delta(clause, edges)?;
        Ok(forked)
    }

    /// The venue-enforced coordinate classes, as maintained. Inferred unifications never merge
    /// them, so `Γ` is never shrunk by a reading.
    pub fn venue_coordinate_classes(&self) -> &CoordClasses {
        &self.venue
    }

    /// Exact arrival-order-invariant SHA-256 digest of everything the hypergraph says: its
    /// venue classes and every byte of every edge.
    pub fn canonical_digest(&self) -> Result<[u8; 32], String> {
        let mut h = Sha256::new();
        for (root, members) in self.venue.classes() {
            h.update(b"C");
            update_span_hash(&mut h, &root);
            for m in members {
                h.update(b"M");
                update_span_hash(&mut h, &m);
            }
        }
        for (clause, edges) in &self.clauses {
            h.update(b"L");
            h.update(clause.layer.as_bytes());
            h.update(clause.bytes.start.to_le_bytes());
            h.update(clause.bytes.end.to_le_bytes());
            for edge in edges {
                hash_edge(&mut h, edge)?;
            }
        }
        Ok(h.finalize().into())
    }

    /// Digest of everything said about the coordinate dependency cone `cone`
    /// (`dbspConeIsolationZeroShift`: deltas outside `cone` leave `cone_digest` identically equal).
    pub fn cone_digest(&self, cone: &BTreeSet<CoordSpan>) -> Result<[u8; 32], String> {
        let (spans, _) = self.component(cone);
        let mut keys = BTreeSet::new();
        for span in &spans {
            if let Some(k) = self.touching.get(span) {
                keys.extend(k.iter().cloned());
            }
        }
        let mut h = Sha256::new();
        for key in &keys {
            let Some(edge) = self.edge(key) else {
                continue;
            };
            h.update(b"K");
            h.update(key.0.layer.as_bytes());
            h.update(key.0.bytes.start.to_le_bytes());
            h.update(key.0.bytes.end.to_le_bytes());
            hash_edge(&mut h, edge)?;
        }
        Ok(h.finalize().into())
    }

    /// Lower the active Credal E-Graph into the exact-core seam: hard `VenueEnforced` `Γ`
    /// constraints, calibrated `Inferred` `K` walls, intact normative payoff graphs, and every
    /// listing's reading collapsed where its alternatives agree on every admissible world of
    /// `domain` (given `fixed`) and kept whole with a separating world where they do not.
    pub fn lower_joint_relation(
        &self,
        domain: &[ValueExpr],
        fixed: &Bindings,
    ) -> Result<LoweredJointRelation, String> {
        let mut gamma_constraints = Vec::new();
        let mut credal_walls = Vec::new();
        let mut normative_programs = Vec::new();
        let mut readings = Vec::new();

        for (clause, edges) in &self.clauses {
            for edge in edges {
                match &edge.kind {
                    HyperEdgeKind::SemanticWall {
                        predicate,
                        authority: WallAuthority::VenueEnforced { .. },
                        ..
                    } => {
                        gamma_constraints.push(predicate.clone());
                    }
                    HyperEdgeKind::SemanticWall {
                        predicate,
                        authority:
                            WallAuthority::Inferred {
                                reader_version,
                                empirical_failure_rate,
                            },
                        ..
                    } => {
                        credal_walls.push(CredalWall {
                            edge_id: edge.id.clone(),
                            reader_version: reader_version.clone(),
                            empirical_failure_rate: empirical_failure_rate.clone(),
                            predicate: predicate.clone(),
                        });
                    }
                    HyperEdgeKind::NormativeBranch { program, .. } => {
                        normative_programs.push((clause.clone(), edge.id.clone(), program.clone()));
                    }
                    HyperEdgeKind::NormativeReading { alternatives, .. } => {
                        readings.push(match collapse_if_lossless(alternatives, domain, fixed)? {
                            CollapseVerdict::LosslessCollapsed { consensus } => {
                                LoweredReading::Collapsed {
                                    clause: clause.clone(),
                                    edge: edge.id.clone(),
                                    program: consensus,
                                }
                            }
                            CollapseVerdict::RetainedCompeting {
                                alternatives,
                                witness,
                            } => LoweredReading::Competing {
                                clause: clause.clone(),
                                edge: edge.id.clone(),
                                alternatives,
                                witness,
                            },
                        });
                    }
                    HyperEdgeKind::CoordinateUnify { .. }
                    | HyperEdgeKind::FactualObservation { .. } => {}
                }
            }
        }

        Ok(LoweredJointRelation {
            coordinate_classes: self.venue.classes(),
            gamma_constraints,
            credal_walls,
            normative_programs,
            readings,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Document;
    use crate::formula::{Clock, Flow, FlowKey, Requirement};
    use crate::quantity::quantity;
    use exact::amount::ScalarExpr as E;
    use std::sync::Arc;

    fn q(s: &str) -> Q {
        quantity(s).expect("rational")
    }

    fn span(layer: &str, start: usize, end: usize) -> CoordSpan {
        CoordSpan::new(layer.into(), ByteSpan::new(start, end).unwrap()).unwrap()
    }

    fn clause(layer: &str, start: usize, end: usize) -> ClauseId {
        ClauseId::new(layer.into(), ByteSpan::new(start, end).unwrap()).unwrap()
    }

    fn simple_graph(amount_str: &str) -> Graph {
        let doc = Document::field(b"layer", b"terms", Arc::from(b"payoff".as_slice())).unwrap();
        let ev = vec![doc.passage(0..6).unwrap().into()];
        let key = FlowKey {
            obligation: "maturity".into(),
            asset: (b"asset".to_vec(), b"USD".to_vec()),
            observation: Clock::Event("determination".into()),
            due: Clock::Event("settlement".into()),
        };
        Graph {
            requirements: vec![Requirement {
                obligation: "maturity".into(),
                when: E::Const { value: Q::one() },
                evidence: ev.clone(),
            }],
            flows: vec![Flow {
                key,
                when: E::Const { value: Q::one() },
                amount: E::Const {
                    value: q(amount_str),
                },
                evidence: ev,
            }],
        }
    }

    #[test]
    fn strata_noninterference_dbsp_order_invariance_and_cone_isolation_hold() {
        let s_kalshi = span("sha-kalshi", 0, 12);
        let s_fex = span("sha-fex", 4, 16);
        let s_unrelated = span("sha-other", 0, 8);

        let c1 = clause("sha-kalshi", 0, 50);
        let c2 = clause("sha-other", 0, 30);

        let e_unify = HyperEdge {
            id: "unify-cpi".into(),
            stratum: Stratum::DefinitionalEquality,
            kind: HyperEdgeKind::CoordinateUnify {
                left: s_kalshi.clone(),
                right: s_fex.clone(),
                authority: WallAuthority::VenueEnforced {
                    source: "bls:CUUR0000SA0".into(),
                },
            },
        };
        let e_other = HyperEdge {
            id: "obs-other".into(),
            stratum: Stratum::FactualRecord,
            kind: HyperEdgeKind::FactualObservation {
                coord: s_unrelated.clone(),
                value: q("42"),
            },
        };

        // Arrival-order invariance: c1 then c2 == c2 then c1.
        let mut g_ab = CredalEGraph::default();
        g_ab.apply_clause_delta(c1.clone(), vec![e_unify.clone()])
            .unwrap();
        let cpi_cone = BTreeSet::from([s_kalshi.clone()]);
        let cone_before = g_ab.cone_digest(&cpi_cone).unwrap();
        g_ab.apply_clause_delta(c2.clone(), vec![e_other.clone()])
            .unwrap();
        // Disjoint cone isolation (`dbspConeIsolationZeroShift`): adding unrelated clause
        // leaves CPI cone digest identically unchanged!
        assert_eq!(cone_before, g_ab.cone_digest(&cpi_cone).unwrap());

        let mut g_ba = CredalEGraph::default();
        g_ba.apply_clause_delta(c2.clone(), vec![e_other]).unwrap();
        g_ba.apply_clause_delta(c1.clone(), vec![e_unify]).unwrap();
        assert_eq!(g_ab.canonical_digest().unwrap(), g_ba.canonical_digest().unwrap());

        // Retracting c2 incrementally agrees bit-for-bit with never adding c2.
        let mut g_only_c1 = CredalEGraph::default();
        g_only_c1
            .apply_clause_delta(
                c1.clone(),
                vec![HyperEdge {
                    id: "unify-cpi".into(),
                    stratum: Stratum::DefinitionalEquality,
                    kind: HyperEdgeKind::CoordinateUnify {
                        left: s_kalshi.clone(),
                        right: s_fex.clone(),
                        authority: WallAuthority::VenueEnforced {
                            source: "bls:CUUR0000SA0".into(),
                        },
                    },
                }],
            )
            .unwrap();
        g_ab.apply_clause_delta(c2, vec![]).unwrap();
        assert_eq!(g_ab.canonical_digest().unwrap(), g_only_c1.canonical_digest().unwrap());

        // Non-disturbing forked query hypothesis leaves base digest untouched.
        let base_digest = g_ab.canonical_digest().unwrap();
        let forked = g_ab
            .fork_with_hypothesis(
                clause("query", 0, 4),
                vec![HyperEdge {
                    id: "hyp-1".into(),
                    stratum: Stratum::QueryHypothesis,
                    kind: HyperEdgeKind::FactualObservation {
                        coord: s_kalshi.clone(),
                        value: q("3.7"),
                    },
                }],
            )
            .unwrap();
        assert_eq!(g_ab.canonical_digest().unwrap(), base_digest);
        assert_ne!(forked.canonical_digest().unwrap(), base_digest);

        // Adversarial provenance controls. What an edge depends on is computed, never stated:
        // a corpus-declaration wall over the CPI coordinate reads a class formed by a
        // definitional unification, a stratum above its own, so it fails closed and the graph
        // is left exactly as it was.
        let illegal = HyperEdge {
            id: "bad-downward".into(),
            stratum: Stratum::CorpusDeclaration,
            kind: HyperEdgeKind::SemanticWall {
                coords: vec![s_kalshi.clone()],
                predicate: E::Const { value: Q::one() },
                authority: WallAuthority::VenueEnforced {
                    source: "venue".into(),
                },
            },
        };
        let before = g_ab.canonical_digest().unwrap();
        assert!(g_ab
            .apply_clause_delta(clause("sha-wall", 0, 9), vec![illegal.clone()])
            .is_err());
        assert_eq!(g_ab.canonical_digest().unwrap(), before);
        // And the other order: the wall first, then a unification that would change the
        // classes the wall reads, is refused the same way.
        let mut walled = CredalEGraph::default();
        walled
            .apply_clause_delta(clause("sha-wall", 0, 9), vec![illegal])
            .unwrap();
        let walled_digest = walled.canonical_digest().unwrap();
        assert!(walled
            .apply_clause_delta(
                c1,
                vec![HyperEdge {
                    id: "unify-cpi".into(),
                    stratum: Stratum::DefinitionalEquality,
                    kind: HyperEdgeKind::CoordinateUnify {
                        left: s_kalshi.clone(),
                        right: s_fex.clone(),
                        authority: WallAuthority::VenueEnforced {
                            source: "bls:CUUR0000SA0".into(),
                        },
                    },
                }],
            )
            .is_err());
        assert_eq!(walled.canonical_digest().unwrap(), walled_digest);
        assert_eq!(walled.venue_coordinate_classes().find(&s_fex), s_fex);

        // The digest says everything an edge says: two observations of one span with
        // different values differ.
        let observed = |value: &str| {
            let mut g = CredalEGraph::default();
            g.apply_clause_delta(
                clause("sha-obs", 0, 4),
                vec![HyperEdge {
                    id: "obs".into(),
                    stratum: Stratum::FactualRecord,
                    kind: HyperEdgeKind::FactualObservation {
                        coord: s_kalshi.clone(),
                        value: q(value),
                    },
                }],
            )
            .unwrap();
            g.canonical_digest().unwrap()
        };
        assert_ne!(observed("3.7"), observed("3.8"));
    }

    #[test]
    fn catala_override_and_open_world_aggregate_prevent_silent_zero_reversal() {
        // Exact three-valued Catala override (`catalaOverrideHyperedgeExact`).
        let base = NormativeOutcome::Cash(q("1"));
        let amend = NormativeOutcome::Void;
        assert!(catala_override(GuardState::Active, amend.clone(), base.clone()) == amend);
        assert!(catala_override(GuardState::Inapplicable, amend.clone(), base.clone()) == base);
        assert!(
            catala_override(GuardState::Undefined, amend, base) == NormativeOutcome::Undefined
        );

        // Open-world multiset aggregation (`silentZeroBreaksNoReversal` & `partialListSettledWhenCapBreached`).
        let cap = q("500");
        let partial_1 = OpenWorldAggregate::new(Exhaustiveness::PartialOpen, vec![q("400")]).unwrap();
        assert_eq!(partial_1.check_cap(&cap), CapVerdict::Unsettled);

        let partial_2 =
            OpenWorldAggregate::new(Exhaustiveness::PartialOpen, vec![q("400"), q("200")]).unwrap();
        assert_eq!(partial_2.check_cap(&cap), CapVerdict::Breached);

        let exact_1 = OpenWorldAggregate::new(Exhaustiveness::Exhaustive, vec![q("400")]).unwrap();
        assert_eq!(exact_1.check_cap(&cap), CapVerdict::Complies);

        // Adversarial control: negative observation rejected.
        assert!(OpenWorldAggregate::new(Exhaustiveness::PartialOpen, vec![q("-1")]).is_err());
    }

    #[test]
    fn lossless_local_collapse_and_strict_gamma_vs_k_lowering() {
        let g1 = simple_graph("1");
        let g1_same = simple_graph("1");
        let g0 = simple_graph("0");

        // Identical interpretations collapse losslessly (TV = 0).
        let agreeing = vec![
            CredalAlternative {
                label: "reading-a".into(),
                weight: q("3/5"),
                program: g1.clone(),
            },
            CredalAlternative {
                label: "reading-b".into(),
                weight: q("2/5"),
                program: g1_same,
            },
        ];
        assert!(matches!(
            collapse_if_lossless(&agreeing, &[], &Bindings::new()).unwrap(),
            CollapseVerdict::LosslessCollapsed { .. }
        ));

        // Disjoint 60/40 active interpretations refuse collapse and return witness (`pointEdgeCollapseUnsoundWitness`).
        let competing = vec![
            CredalAlternative {
                label: "overrides".into(),
                weight: q("3/5"),
                program: g1,
            },
            CredalAlternative {
                label: "supplements".into(),
                weight: q("2/5"),
                program: g0,
            },
        ];
        match collapse_if_lossless(&competing, &[], &Bindings::new()).unwrap() {
            CollapseVerdict::RetainedCompeting {
                alternatives,
                witness,
            } => {
                assert_eq!(alternatives.len(), 2);
                assert!(witness.left != witness.right);
            }
            CollapseVerdict::LosslessCollapsed { .. } => {
                panic!("active competing interpretations must never collapse")
            }
        }

        // Strict Γ vs K lowering: venue-enforced -> gamma_constraints; inferred -> credal_walls ONLY.
        let s = span("sha-doc", 0, 10);
        let mut eg = CredalEGraph::default();
        eg.apply_clause_delta(
            clause("sha-doc", 0, 40),
            vec![
                HyperEdge {
                    id: "venue-excl".into(),
                    stratum: Stratum::CorpusDeclaration,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![s.clone()],
                        predicate: E::Const { value: Q::one() },
                        authority: WallAuthority::VenueEnforced {
                            source: "kalshi:mutually_exclusive".into(),
                        },
                    },
                },
                HyperEdge {
                    id: "inferred-imp".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![s],
                        predicate: E::Const { value: Q::one() },
                        authority: WallAuthority::Inferred {
                            reader_version: "system-one-v1".into(),
                            empirical_failure_rate: q("1/100"),
                        },
                    },
                },
            ],
        )
        .unwrap();
        let lowered = eg.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(lowered.gamma_constraints.len(), 1);
        assert_eq!(lowered.credal_walls.len(), 1);
        assert!(lowered.credal_walls[0].empirical_failure_rate == q("1/100"));

        // Adversarial control: invalid empirical failure rate > 1 or weights not summing to 1 fail closed.
        assert!(WallAuthority::Inferred {
            reader_version: "v1".into(),
            empirical_failure_rate: q("2"),
        }
        .validate()
        .is_err());
        let bad_weights = vec![CredalAlternative {
            label: "unnormalized".into(),
            weight: q("1/2"),
            program: simple_graph("1"),
        }];
        assert!(collapse_if_lossless(&bad_weights, &[], &Bindings::new()).is_err());

        // Softmax floats become the exact dyadic rationals they are, normalized to sum to one.
        assert!(exact_f32(0.5).unwrap() == q("1/2"));
        assert!(exact_f32(0.1).unwrap() == q("13421773/134217728"));
        assert!(exact_f32(-2.0).unwrap() == q("-2"));
        assert!(exact_f32(f32::MIN_POSITIVE / 4.0).unwrap().is_positive());
        let weights = exact_credal_weights(&[0.600_001f32, 0.399_999f32]).unwrap();
        assert!(weights[0].add(&weights[1]) == Q::one());
        assert!(exact_credal_weights(&[]).is_err());
        assert!(exact_credal_weights(&[-0.1, 1.1]).is_err());
        assert!(exact_credal_weights(&[0.0, 0.0]).is_err());
    }
}
