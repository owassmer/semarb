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

use crate::formula::{cells, Bindings, Difference, Graph, Program, Statement, ValueExpr};
use crate::semantic::determination::{port_name, ports, Port};
use crate::semantic::graph::ByteSpan;
use crate::source_text::address;

/// The digest of the text a span or clause lies in, held once: every layer with the same text is
/// one shared allocation. Two keys of one text compare equal by pointer before any byte is read,
/// and a key clones without allocating. Order, equality, hashing, formatting and encoding are the
/// text's, exactly as a `String`'s, so every map keyed by it iterates as it did by the text.
#[derive(Clone)]
pub struct Layer(std::sync::Arc<str>);

impl Layer {
    /// The one shared copy of `text`.
    pub fn new(text: &str) -> Layer {
        static HELD: std::sync::OnceLock<std::sync::Mutex<std::collections::HashSet<std::sync::Arc<str>>>> =
            std::sync::OnceLock::new();
        let mut held = HELD.get_or_init(Default::default).lock().expect("the layer table: nothing panics while holding it");
        if let Some(found) = held.get(text) {
            return Layer(std::sync::Arc::clone(found));
        }
        let fresh: std::sync::Arc<str> = std::sync::Arc::from(text);
        held.insert(std::sync::Arc::clone(&fresh));
        Layer(fresh)
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl PartialEq for Layer {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0) || *self.0 == *other.0
    }
}

impl Eq for Layer {}

impl PartialOrd for Layer {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Layer {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if std::sync::Arc::ptr_eq(&self.0, &other.0) {
            return std::cmp::Ordering::Equal;
        }
        self.0.cmp(&other.0)
    }
}

impl std::hash::Hash for Layer {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl std::fmt::Debug for Layer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&*self.0, f)
    }
}

impl std::fmt::Display for Layer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&*self.0, f)
    }
}

impl std::ops::Deref for Layer {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl std::borrow::Borrow<str> for Layer {
    fn borrow(&self) -> &str {
        &self.0
    }
}

impl AsRef<str> for Layer {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl From<&str> for Layer {
    fn from(text: &str) -> Layer {
        Layer::new(text)
    }
}

impl From<String> for Layer {
    fn from(text: String) -> Layer {
        Layer::new(&text)
    }
}

impl From<&String> for Layer {
    fn from(text: &String) -> Layer {
        Layer::new(text)
    }
}

impl From<&Layer> for String {
    fn from(layer: &Layer) -> String {
        layer.as_str().to_owned()
    }
}

impl From<Layer> for String {
    fn from(layer: Layer) -> String {
        layer.as_str().to_owned()
    }
}

impl PartialEq<str> for Layer {
    fn eq(&self, other: &str) -> bool {
        *self.0 == *other
    }
}

impl PartialEq<&str> for Layer {
    fn eq(&self, other: &&str) -> bool {
        *self.0 == **other
    }
}

impl PartialEq<String> for Layer {
    fn eq(&self, other: &String) -> bool {
        *self.0 == **other
    }
}

impl PartialEq<Layer> for String {
    fn eq(&self, other: &Layer) -> bool {
        **self == *other.0
    }
}

impl PartialEq<Layer> for str {
    fn eq(&self, other: &Layer) -> bool {
        *self == *other.0
    }
}

/// Content-addressed verbatim span identifying a world coordinate with zero invented symbols.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CoordSpan {
    pub layer: Layer,
    pub bytes: ByteSpan,
}

impl CoordSpan {
    pub fn new(layer: impl Into<Layer>, bytes: ByteSpan) -> Result<Self, String> {
        let layer = layer.into();
        if layer.is_empty() {
            return Err("empty layer digest in CoordSpan".into());
        }
        Ok(Self { layer, bytes })
    }
}

/// Content-addressed identity of one governing or factual clause (`O(|ΔD|)` DBSP unit).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClauseId {
    pub layer: Layer,
    pub bytes: ByteSpan,
}

impl ClauseId {
    pub fn new(layer: impl Into<Layer>, bytes: ByteSpan) -> Result<Self, String> {
        let layer = layer.into();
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

/// One claim: a listing as its venue identifies it, by the registry and code of its agreement.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClaimKey {
    pub registry: String,
    pub code: String,
}

/// What establishes a wall or a unification, and so whether it is certified (`Γ`) or credal (`K`).
/// A structure compiled from the declarations and the governing corpus is certified at any arity
/// (`ACCEPTANCE.md` D4); only a reader's inference that no declaration or passage states is
/// credal, and it never silently enters `Γ`.
#[derive(Clone, PartialEq, Eq)]
pub enum WallAuthority {
    /// Enforced directly by the venue's or clearinghouse's declaration or protocol.
    VenueEnforced { source: String },
    /// Compiled from the declarations and the governing corpus: the compiler that compiled it, and
    /// the digests of the declarations and passages it compiled from, so a recorded settlement
    /// that contradicts it names the version to blame.
    Compiled {
        compiler: String,
        evidence: Vec<String>,
    },
    /// Inferred by a versioned reader: its kind, and on how many settled pairs of that kind it
    /// was checked and how many disagreed. `K` states its bound from these counts. A kind with no
    /// settled pair has no measure and is no wall.
    Inferred {
        reader_version: String,
        kind: String,
        pairs: u64,
        disagreements: u64,
    },
}

impl WallAuthority {
    /// Whether the authority certifies (`Γ`) rather than weighs (`K`).
    pub fn certified(&self) -> bool {
        match self {
            Self::VenueEnforced { .. } | Self::Compiled { .. } => true,
            Self::Inferred { .. } => false,
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        match self {
            Self::VenueEnforced { source } => {
                if source.is_empty() {
                    return Err("empty venue-enforced authority source".into());
                }
                Ok(())
            }
            Self::Compiled { compiler, evidence } => {
                if compiler.is_empty() {
                    return Err("a compiled structure names no compiler".into());
                }
                if evidence.is_empty() || evidence.iter().any(String::is_empty) {
                    return Err("a compiled structure cites no declaration or passage".into());
                }
                Ok(())
            }
            Self::Inferred {
                reader_version,
                kind,
                pairs,
                disagreements,
            } => {
                if reader_version.is_empty() || kind.is_empty() {
                    return Err("an inferred wall names no reader version or kind".into());
                }
                if *pairs == 0 {
                    return Err("an inferred wall kind with no settled pair has no measure".into());
                }
                if disagreements > pairs {
                    return Err("more disagreements than settled pairs".into());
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

/// The joint resolutions a set of claims admits, stated over the claims' own resolutions.
#[derive(Clone, PartialEq, Eq)]
pub enum Allowed {
    /// Every admissible row: one completion per claim, in the claims' order.
    Rows(Vec<Vec<NormativeOutcome>>),
    /// The last claim's payout as a program of the others' (a combination over its legs): the
    /// program reads `leg{i}`, the payout of the claim at position `i`. A functional relation
    /// stays a program, so a scope's worst world is found in time linear in its legs.
    Function { program: Program },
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
        program: Program,
    },
    /// A reading of one claim: the programs its texts can mean, each with the reader's exact
    /// weight, kept whole (never convexified into one program) until every admissible world
    /// shows them equal. `coords[0]` is the observation the claim pays on (the program's
    /// `underlying`) and `coords[1 + k]` the span its texts write slot `k` in. A claim of a
    /// `construction` whose determinations compiled its programs reads that construction's
    /// version space, and every claim of one construction pays by the same one of them.
    NormativeReading {
        claim: ClaimKey,
        construction: Option<String>,
        /// What establishes its programs: compiled from the declarations and the governing corpus
        /// (certified), or induced from its construction's settled determinations (credal, with
        /// how many they reproduce). A reading with no basis (a tick-zero reading between other
        /// constructions' programs) enters no factor.
        basis: Option<WallAuthority>,
        coords: Vec<CoordSpan>,
        alternatives: Vec<CredalAlternative>,
    },
    /// A wall over claims' own resolutions (an event's exclusivity, a combination over its legs),
    /// as a declaration or a compiled structure states it.
    ResolutionFactor {
        claims: Vec<ClaimKey>,
        allowed: Allowed,
        authority: WallAuthority,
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
            HyperEdgeKind::ResolutionFactor {
                claims,
                allowed,
                authority,
            } => {
                authority.validate()?;
                let distinct: BTreeSet<&ClaimKey> = claims.iter().collect();
                if claims.is_empty() || distinct.len() != claims.len() {
                    return Err("a resolution factor over no claim or a repeated claim".into());
                }
                match allowed {
                    Allowed::Rows(rows) => {
                        if rows.is_empty() || rows.iter().any(|r| r.len() != claims.len()) {
                            return Err("a resolution factor's rows must each resolve every claim".into());
                        }
                    }
                    Allowed::Function { .. } => {
                        // classified(wire_fact): a function relates a claim to one leg at least
                        if claims.len() < 2 {
                            return Err("a functional factor needs a claim and its legs".into());
                        }
                    }
                }
            }
            HyperEdgeKind::NormativeReading {
                claim,
                construction,
                basis,
                coords,
                alternatives,
            } => {
                if construction.as_ref().is_some_and(String::is_empty) {
                    return Err("a reading of an unnamed construction".into());
                }
                if let Some(b) = basis {
                    b.validate()?;
                }
                if self.stratum < Stratum::NormativeConsequence {
                    return Err("normative reading requires stratum >= NormativeConsequence".into());
                }
                if claim.registry.is_empty() || claim.code.is_empty() {
                    return Err("a reading of no claim".into());
                }
                if coords.is_empty() {
                    return Err("a reading with no observation coordinate".into());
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
            HyperEdgeKind::ResolutionFactor { .. } => Vec::new(),
        }
    }

    /// Whether the edge reads its coordinates' classes (so depends on how they were formed).
    /// A factual observation is about its own span and reads no class, and a resolution factor
    /// is about claims, not coordinates.
    fn reads_classes(&self) -> bool {
        match &self.kind {
            HyperEdgeKind::FactualObservation { .. } | HyperEdgeKind::ResolutionFactor { .. } => {
                false
            }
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
    pub program: Program,
}

/// Result of attempting exact lossless single-hyperedge collapse (`localHyperedgeLosslessCollapse`).
pub enum CollapseVerdict {
    /// Every positive-weight alternative agrees on EVERY admissible world in `Γ` (`TV = 0`).
    LosslessCollapsed { consensus: Program },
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

/// A wall stated as a predicate over coordinates, lowered: the certified class of each coordinate
/// it reads (its inputs are `x{i}`, the class at position `i`), and what establishes it.
#[derive(Clone, PartialEq, Eq)]
pub struct LoweredWall {
    pub clause: ClauseId,
    pub edge: String,
    pub coords: Vec<CoordSpan>,
    pub predicate: ValueExpr,
    pub authority: WallAuthority,
}

/// One claim's reading as lowered: collapsed to one program where every admissible world shows
/// its alternatives equal, or kept whole with the world that separates two of them.
#[derive(Clone)]
pub enum LoweredReading {
    Collapsed {
        program: Program,
    },
    Competing {
        alternatives: Vec<CredalAlternative>,
        witness: Box<Difference>,
    },
}

/// One claim as the desk reads it: its reading, the certified class of the observation it pays
/// on (its programs' `underlying`), and what its own texts write in each slot (`slot{k}`).
#[derive(Clone)]
pub struct LoweredClaim {
    pub claim: ClaimKey,
    pub clause: ClauseId,
    pub edge: String,
    /// The construction whose version space it reads, shared with every claim of it.
    pub construction: Option<String>,
    /// What establishes its programs.
    pub basis: Option<WallAuthority>,
    pub observation: CoordSpan,
    pub fixed: Bindings,
    /// How many slots its texts fill.
    pub slots: usize,
    /// Every program it can be read as.
    pub programs: Vec<Program>,
    pub reading: LoweredReading,
    /// The fixing it pays on, where the fold reads one: the published series and the operators
    /// its venue's recorded values reproduce (`observed`). Stated by the fold at lowering.
    pub observation_term: Option<crate::semantic::observed::ReadFixing>,
}

/// The joint resolutions a set of claims admits, and what establishes it. Certified authorities
/// put it in `Γ`; a factor resting on an inferred unification or wall is in `K`, with the counts
/// its bound is stated from.
#[derive(Clone)]
pub struct JointFactor {
    /// The clause that declares it, for a factor a declaration states over claims; none for a
    /// factor the claims on one observation yield, which their own clauses state together.
    pub declared_by: Option<ClauseId>,
    pub claims: Vec<ClaimKey>,
    /// The certified class the claims' programs read, where the factor rests on one observation.
    pub observation: Option<CoordSpan>,
    pub allowed: Allowed,
    pub authorities: Vec<WallAuthority>,
}

/// Why claims on one observation yield no factor of rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unlowered {
    /// A program reads a word the issuer states (which value it names), not a number.
    WordObservation,
    /// A program reads a coordinate other than the observation and its own slots.
    ForeignInput(String),
    /// A slot a program reads has no value its texts write.
    UnwrittenSlot(String),
    /// The programs are not piecewise affine in the observation, or pay in more than one asset.
    NotPiecewise(String),
    /// A program of its construction reads no observation: every determination it was induced
    /// from paid alike, so nothing shows what it pays where the observation differs.
    OneOutcome,
}

/// The exact-core seam: the certified coordinate classes, every claim's reading, the joint
/// factors over claims in `Γ` and in `K`, and the walls stated over coordinates.
#[derive(Clone, Default)]
pub struct LoweredJointRelation {
    /// Coordinate classes the venue's declarations and the compiled corpus establish.
    pub coordinate_classes: BTreeMap<CoordSpan, BTreeSet<CoordSpan>>,
    pub claims: Vec<LoweredClaim>,
    /// `Γ`: the joint resolutions declarations and compiled programs over one observation allow.
    pub factors: Vec<JointFactor>,
    /// `K`: joint resolutions that rest on an inferred unification or an inferred wall.
    pub credal_factors: Vec<JointFactor>,
    /// Certified walls stated over coordinates.
    pub walls: Vec<LoweredWall>,
    /// Inferred walls stated over coordinates, with their counts.
    pub credal_walls: Vec<LoweredWall>,
    /// Intact non-convexified normative payoff branches.
    pub normative_programs: Vec<(ClauseId, String, Program)>,
    /// Observations whose claims yield no factor, by why: none is dropped silently.
    pub unlowered: Vec<(CoordSpan, Unlowered)>,
}

impl LoweredJointRelation {
    /// Every program the lowering names, once, by its digest: its claims' programs and
    /// readings, its factors' functions and its normative branches.
    pub fn programs(&self) -> BTreeMap<[u8; 32], Program> {
        let mut out = BTreeMap::new();
        let mut name = |p: &Program| {
            out.entry(*p.id()).or_insert_with(|| p.clone());
        };
        for c in &self.claims {
            c.programs.iter().for_each(&mut name);
            match &c.reading {
                LoweredReading::Collapsed { program } => name(program),
                LoweredReading::Competing { alternatives, .. } => {
                    alternatives.iter().for_each(|a| name(&a.program));
                }
            }
        }
        for f in self.factors.iter().chain(&self.credal_factors) {
            match &f.allowed {
                Allowed::Function { program } => name(program),
                Allowed::Rows(_) => {}
            }
        }
        for (_, _, program) in &self.normative_programs {
            name(program);
        }
        out
    }

    /// Bring a whole lowering up to date with the lowering of the clauses that changed since it
    /// was made ([`CredalEGraph::take_changed`], [`CredalEGraph::lower_changed`]): everything it
    /// held of those clauses goes, and what they state now takes its place. The order of its
    /// lists is not kept.
    pub fn replace(&mut self, scope: &BTreeSet<ClauseId>, changed: LoweredJointRelation) {
        let layers: BTreeSet<&str> = scope.iter().map(|c| c.layer.as_str()).collect();
        let gone: BTreeSet<ClaimKey> = self
            .claims
            .iter()
            .filter(|c| scope.contains(&c.clause))
            .map(|c| c.claim.clone())
            .collect();
        let now: BTreeSet<&ClaimKey> = changed.claims.iter().map(|c| &c.claim).collect();
        // A declared factor is its declaring clause's; any other is stated by its claims' clauses,
        // which change together.
        let touches = |f: &JointFactor| match &f.declared_by {
            Some(clause) => scope.contains(clause),
            None => f.claims.iter().any(|c| gone.contains(c) || now.contains(c)),
        };
        self.factors.retain(|f| !touches(f));
        self.credal_factors.retain(|f| !touches(f));
        self.claims.retain(|c| !scope.contains(&c.clause));
        self.walls.retain(|w| !scope.contains(&w.clause));
        self.credal_walls.retain(|w| !scope.contains(&w.clause));
        self.normative_programs.retain(|(clause, _, _)| !scope.contains(clause));
        self.unlowered.retain(|(span, _)| !layers.contains(span.layer.as_str()));
        self.coordinate_classes
            .retain(|_, members| !members.iter().any(|m| layers.contains(m.layer.as_str())));
        self.claims.extend(changed.claims);
        self.factors.extend(changed.factors);
        self.credal_factors.extend(changed.credal_factors);
        self.walls.extend(changed.walls);
        self.credal_walls.extend(changed.credal_walls);
        self.normative_programs.extend(changed.normative_programs);
        self.unlowered.extend(changed.unlowered);
        self.coordinate_classes.extend(changed.coordinate_classes);
    }

    /// Each claim and the port it pays on: the certified class of its observation, named by the
    /// span that represents it. Claims named by one port read one observation.
    pub fn ports(&self) -> Vec<(ClaimKey, String)> {
        self.claims
            .iter()
            .map(|c| {
                (
                    c.claim.clone(),
                    format!(
                        "{} {}..{}",
                        c.observation.layer, c.observation.bytes.start, c.observation.bytes.end
                    ),
                )
            })
            .collect()
    }
}

/// What one claim's programs read: the slot values its texts write, by slot.
fn written_slots(fixed: &Bindings, slots: usize) -> Vec<Option<Q>> {
    (0..slots)
        .map(|k| fixed.get(&port_name(Port::Slot(k))).cloned())
        .collect()
}

/// A program's expression over the observation alone: each slot it reads replaced by what its
/// texts write there, and each difference from a slot by the observation less that value.
fn over_observation(
    e: &ValueExpr,
    table: &BTreeMap<String, Port>,
    written: &[Option<Q>],
) -> Result<ValueExpr, Unlowered> {
    let t = |x: &ValueExpr| over_observation(x, table, written).map(Box::new);
    let slot = |k: usize| {
        written
            .get(k)
            .cloned()
            .flatten()
            .ok_or_else(|| Unlowered::UnwrittenSlot(port_name(Port::Slot(k))))
    };
    Ok(match e {
        E::Const { value } => E::Const {
            value: value.clone(),
        },
        E::Input { name } => match table.get(name) {
            Some(Port::Stated) => E::Input { name: name.clone() },
            Some(Port::Slot(k)) => E::Const { value: slot(*k)? },
            Some(Port::LessSlot(k)) => E::Add {
                a: Box::new(E::Input {
                    name: port_name(Port::Stated),
                }),
                b: Box::new(E::Const {
                    value: slot(*k)?.neg(),
                }),
            },
            Some(Port::IsSlot(_)) => return Err(Unlowered::WordObservation),
            None => return Err(Unlowered::ForeignInput(name.clone())),
        },
        E::Add { a, b } => E::Add { a: t(a)?, b: t(b)? },
        E::Mul { a, b } => E::Mul { a: t(a)?, b: t(b)? },
        E::Neg { a } => E::Neg { a: t(a)? },
        E::DivOr { a, b, otherwise } => E::DivOr {
            a: t(a)?,
            b: t(b)?,
            otherwise: t(otherwise)?,
        },
        E::Least { a, b } => E::Least { a: t(a)?, b: t(b)? },
        E::Greatest { a, b } => E::Greatest { a: t(a)?, b: t(b)? },
        E::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => E::IfLe {
            a: t(a)?,
            b: t(b)?,
            when_le: t(when_le)?,
            otherwise: t(otherwise)?,
        },
        E::Round { mode, quantum, a } => E::Round {
            mode: *mode,
            quantum: quantum.clone(),
            a: t(a)?,
        },
    })
}

/// One claim on an observation: the slot values its texts write, and how many slots they fill.
pub struct Member<'a> {
    pub fixed: &'a Bindings,
    pub slots: usize,
}

/// Claims that pay by one program together: a construction's claims and the programs its
/// determinations left, or one settled claim and its one program.
pub struct Group<'a> {
    pub programs: Vec<&'a Graph>,
    pub members: Vec<Member<'a>>,
}

/// What one port of a program is for one member: the observation, a number its texts write, or
/// the observation less that number.
enum Fact {
    Stated,
    Written(Q),
    Less(Q),
}

/// A member's program with each port it reads bound for that member, once: at each world only
/// the observation changes.
struct Bound<'a> {
    program: &'a Graph,
    facts: Result<Vec<(String, Fact)>, Unlowered>,
}

fn bind<'a>(program: &'a Graph, member: &Member<'_>) -> Bound<'a> {
    let table = ports(member.slots);
    let written = written_slots(member.fixed, member.slots);
    let mut facts = Vec::new();
    for name in program.ports() {
        let fact = match table.get(name) {
            Some(Port::Stated) => Ok(Fact::Stated),
            Some(Port::Slot(k)) => match written.get(*k).cloned().flatten() {
                Some(v) => Ok(Fact::Written(v)),
                None => Err(Unlowered::UnwrittenSlot(port_name(Port::Slot(*k)))),
            },
            Some(Port::LessSlot(k)) => match written.get(*k).cloned().flatten() {
                Some(v) => Ok(Fact::Less(v)),
                None => Err(Unlowered::UnwrittenSlot(port_name(Port::Slot(*k)))),
            },
            Some(Port::IsSlot(_)) => Err(Unlowered::WordObservation),
            None => Err(Unlowered::ForeignInput(name.to_owned())),
        };
        match fact {
            Ok(fact) => facts.push((name.to_owned(), fact)),
            Err(why) => {
                return Bound {
                    program,
                    facts: Err(why),
                }
            }
        }
    }
    Bound {
        program,
        facts: Ok(facts),
    }
}

/// What a member's program pays one contract at the observation `x`.
fn pay(bound: &Bound<'_>, x: &Q) -> Result<Result<NormativeOutcome, Unlowered>, String> {
    let named = match &bound.facts {
        Ok(named) => named,
        Err(why) => return Ok(Err(why.clone())),
    };
    let mut facts = Bindings::new();
    for (name, fact) in named {
        let value = match fact {
            Fact::Stated => x.clone(),
            Fact::Written(v) => v.clone(),
            Fact::Less(v) => x.sub(v),
        };
        facts.insert(name.clone(), value);
    }
    let paid = bound.program.evaluate(&facts)?;
    let mut amounts = paid.values();
    Ok(match (amounts.next(), amounts.next()) {
        (None, None) => Ok(NormativeOutcome::Cash(Q::zero())),
        (Some(a), None) => Ok(NormativeOutcome::Cash(a.clone())),
        (Some(_) | None, Some(_)) => Err(Unlowered::NotPiecewise(
            "a program that pays in more than one asset".into(),
        )),
    })
}

/// A row of a factor before it is put in its claims' order: for each group, its members' payouts.
pub type GroupRow = Vec<Vec<NormativeOutcome>>;

/// Every joint resolution claims on one observation admit. Every world that distinguishes any
/// program of any group is visited (each knot, and two points inside every interval between knots
/// and in each tail); at each, a group's members pay by whichever one of its programs holds, the
/// same one for all of them, and groups choose independently. No strike grid and no finite tail is
/// assumed, so the rows are exactly those some value of the observation and some choice of
/// programs realize.
/// One group's programs, each bound for each of its members, with the cells of what it reads.
type GroupBound<'a> = Vec<Vec<(Bound<'a>, cells::Cells)>>;

pub fn joint_rows(groups: &[Group<'_>]) -> Result<Result<Vec<GroupRow>, Unlowered>, String> {
    let stated = port_name(Port::Stated);
    let mut statements = Vec::new();
    // Each group's programs, for each of its members: the program bound for the member, and the
    // cells of its expressions over the observation.
    let mut bound: Vec<GroupBound<'_>> = Vec::with_capacity(groups.len());
    for g in groups {
        let mut programs: GroupBound<'_> = Vec::with_capacity(g.programs.len());
        for p in &g.programs {
            let mut members = Vec::with_capacity(g.members.len());
            for m in &g.members {
                let table = ports(m.slots);
                let written = written_slots(m.fixed, m.slots);
                let mut own: Vec<ValueExpr> = Vec::new();
                for f in &p.flows {
                    let when = match over_observation(&f.when, &table, &written) {
                        Ok(e) => e,
                        Err(why) => return Ok(Err(why)),
                    };
                    let amount = match over_observation(&f.amount, &table, &written) {
                        Ok(e) => e,
                        Err(why) => return Ok(Err(why)),
                    };
                    own.push(when.clone());
                    own.push(amount.clone());
                    statements.push(Statement::Award { when, amount });
                }
                for r in &p.requirements {
                    match over_observation(&r.when, &table, &written) {
                        Ok(e) => own.push(e),
                        Err(why) => return Ok(Err(why)),
                    }
                }
                let refs: Vec<&ValueExpr> = own.iter().collect();
                let pieces = cells::Cells::of(&refs, &stated);
                members.push((bind(p, m), pieces));
            }
            programs.push(members);
        }
        bound.push(programs);
    }
    if statements.is_empty() {
        return Ok(Err(Unlowered::NotPiecewise("no award".into())));
    }
    let worlds = match cells::worlds(&statements, &stated, &Bindings::new()) {
        Ok(w) => w,
        Err(why) => return Ok(Err(Unlowered::NotPiecewise(why))),
    };
    // Each distinct outcome once, and each row as its outcomes' places among them: rows are then
    // ordered, so one already found is known in the time of a lookup, not of a scan of them all.
    let mut outcomes: Vec<NormativeOutcome> = Vec::new();
    fn place(outcomes: &mut Vec<NormativeOutcome>, o: NormativeOutcome) -> usize {
        match outcomes.iter().position(|held| *held == o) {
            Some(i) => i,
            None => {
                outcomes.push(o);
                outcomes.len() - 1
            }
        }
    }
    // What a member's program paid inside each interval of its own cells where every expression
    // it reads is constant: found once, and the same at every world inside that interval.
    let mut paid_inside: Vec<Vec<Vec<Vec<Option<usize>>>>> = bound
        .iter()
        .map(|programs| {
            programs
                .iter()
                .map(|members| {
                    members
                        .iter()
                        .map(|(_, pieces)| vec![None; pieces.intervals()])
                        .collect()
                })
                .collect()
        })
        .collect();
    let width = groups.iter().map(|group| group.members.len()).sum();
    let mut found = BTreeSet::new();
    let mut rows = Vec::new();
    let mut row = Vec::with_capacity(width);
    'world: for (x, _) in worlds {
        row.clear();
        let mut choices = Vec::new();
        for (g, programs) in bound.iter().enumerate() {
            let mut options: Vec<Vec<usize>> = Vec::new();
            let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
            let start = row.len();
            for (p, members) in programs.iter().enumerate() {
                for (m, (b, pieces)) in members.iter().enumerate() {
                    let inside = match pieces.place(&x) {
                        cells::Place::Inside(i) if pieces.constant(i) => Some(i),
                        cells::Place::Inside(_) | cells::Place::Knot(_) => None,
                    };
                    let known = inside.and_then(|i| paid_inside[g][p][m].get(i).copied().flatten());
                    let at = match known {
                        Some(at) => at,
                        None => {
                            let at = match pay(b, &x)? {
                                Ok(o) => place(&mut outcomes, o),
                                Err(why) => return Ok(Err(why)),
                            };
                            if let Some(i) = inside {
                                if let Some(slot) = paid_inside[g][p][m].get_mut(i) {
                                    *slot = Some(at);
                                }
                            }
                            at
                        }
                    };
                    row.push(at);
                }
                if programs.len() > 1 {
                    let paid = row.split_off(start);
                    if seen.insert(paid.clone()) {
                        options.push(paid);
                    }
                }
            }
            if programs.len() != 1 {
                let Some(first) = options.first() else { continue 'world };
                row.extend_from_slice(first);
                if options.len() > 1 {
                    choices.push((start..row.len(), options, 0));
                }
            }
        }
        // Enumerate the same Cartesian product in declaration order, last
        // group fastest. Only a group with distinct payouts needs a cursor.
        // A deterministic ladder writes each payout once per world.
        'product: loop {
            if !found.contains(&row) {
                found.insert(row.clone());
                let mut offset = 0;
                let mut realized = Vec::with_capacity(groups.len());
                for group in groups {
                    let end = offset + group.members.len();
                    realized.push(row[offset..end].iter().map(|&i| outcomes[i].clone()).collect());
                    offset = end;
                }
                rows.push(realized);
            }
            for (span, options, index) in choices.iter_mut().rev() {
                *index += 1;
                if *index == options.len() {
                    *index = 0;
                }
                row[span.clone()].copy_from_slice(&options[*index]);
                if *index != 0 {
                    continue 'product;
                }
            }
            break;
        }
    }
    Ok(Ok(rows))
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
    /// Each clause's place in the order its edges last changed: no part of what the graph
    /// states, only what a lowering already made of a clause may be kept by.
    revisions: BTreeMap<ClauseId, u64>,
    revision: u64,
    /// The rows the last lowering found for each set of claims, by the clauses that state them
    /// as they stood: a set whose clauses have not changed since is not searched again.
    lowered_rows: std::cell::RefCell<BTreeMap<ClauseId, FactorRows>>,
    /// Since the last [`Self::take_changed`]: the clauses whose edges changed, and every span of
    /// the components those changes touched, before and after.
    changed_clauses: BTreeSet<ClauseId>,
    changed_spans: BTreeSet<CoordSpan>,
    /// Whether anyone takes the changes: recorded only from the first take on, so a graph whose
    /// changes nobody takes keeps no second copy of what they touched.
    tracking: bool,
}

/// The claims of one factor, in order, each with its clause and that clause's revision.
type RowsKey = Vec<(ClauseId, u64, ClaimKey)>;

/// A closed component contains every member of each of its factors, including
/// the first. Use that clause to locate a bucket, and the entire ordered key
/// to decide whether the rows are reusable.
type FactorRows = BTreeMap<RowsKey, std::sync::Arc<Result<Allowed, Unlowered>>>;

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
        WallAuthority::Compiled { compiler, evidence } => {
            h.update(b"C");
            hash_str(h, compiler);
            h.update(u64::try_from(evidence.len()).expect("a count").to_le_bytes());
            for e in evidence {
                hash_str(h, e);
            }
        }
        WallAuthority::Inferred {
            reader_version,
            kind,
            pairs,
            disagreements,
        } => {
            h.update(b"I");
            hash_str(h, reader_version);
            hash_str(h, kind);
            h.update(pairs.to_le_bytes());
            h.update(disagreements.to_le_bytes());
        }
    }
}

fn hash_claim(h: &mut Sha256, c: &ClaimKey) {
    hash_str(h, &c.registry);
    hash_str(h, &c.code);
}

fn hash_outcome(h: &mut Sha256, o: &NormativeOutcome) {
    match o {
        NormativeOutcome::Cash(q) => {
            h.update(b"$");
            hash_q(h, q);
        }
        NormativeOutcome::Void => h.update(b"v"),
        NormativeOutcome::Review => h.update(b"r"),
        NormativeOutcome::Undefined => h.update(b"u"),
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
            claim,
            construction,
            basis,
            coords,
            alternatives,
        } => {
            h.update(b"r");
            hash_claim(h, claim);
            match construction {
                Some(c) => {
                    h.update(b"c");
                    hash_str(h, c);
                }
                None => h.update(b"-"),
            }
            match basis {
                Some(b) => {
                    h.update(b"b");
                    hash_authority(h, b);
                }
                None => h.update(b"-"),
            }
            for c in coords {
                update_span_hash(h, c);
            }
            for alt in alternatives {
                hash_str(h, &alt.label);
                hash_q(h, &alt.weight);
                hash_graph(h, &alt.program)?;
            }
        }
        HyperEdgeKind::ResolutionFactor {
            claims,
            allowed,
            authority,
        } => {
            h.update(b"f");
            h.update(u64::try_from(claims.len()).expect("a count").to_le_bytes());
            for c in claims {
                hash_claim(h, c);
            }
            match allowed {
                Allowed::Rows(rows) => {
                    h.update(b"R");
                    h.update(u64::try_from(rows.len()).expect("a count").to_le_bytes());
                    for row in rows {
                        for o in row {
                            hash_outcome(h, o);
                        }
                    }
                }
                Allowed::Function { program } => {
                    h.update(b"P");
                    hash_graph(h, program)?;
                }
            }
            hash_authority(h, authority);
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

/// One component's spans partitioned by its unifications (all of them, or the certified ones
/// alone), each part with how many of its unifications are stated at each stratum.
struct Parts {
    certified_only: bool,
    part: BTreeMap<CoordSpan, usize>,
    /// By part: the count of its unifications at each stratum, lowest first.
    strata: Vec<[usize; STRATA]>,
}

// classified(wire_fact): the five strata of `Stratum`
/// How many strata there are.
const STRATA: usize = 5;

const BY_RANK: [Stratum; STRATA] = [
    Stratum::FactualRecord,
    Stratum::CorpusDeclaration,
    Stratum::DefinitionalEquality,
    Stratum::NormativeConsequence,
    Stratum::QueryHypothesis,
];

fn rank(stratum: Stratum) -> usize {
    match stratum {
        Stratum::FactualRecord => 0,
        Stratum::CorpusDeclaration => 1,
        // classified(wire_fact): a stratum's rank among the five
        Stratum::DefinitionalEquality => 2,
        // classified(wire_fact): a stratum's rank among the five
        Stratum::NormativeConsequence => 3,
        // classified(wire_fact): a stratum's rank among the five
        Stratum::QueryHypothesis => 4,
    }
}

impl Parts {
    fn of(
        graph: &CredalEGraph,
        spans: &BTreeSet<CoordSpan>,
        unifications: &BTreeSet<EdgeKey>,
        certified_only: bool,
    ) -> Self {
        let index: BTreeMap<&CoordSpan, usize> = spans.iter().enumerate().map(|(i, s)| (s, i)).collect();
        let mut parent: Vec<usize> = (0..spans.len()).collect();
        fn root(parent: &mut [usize], mut i: usize) -> usize {
            while parent[i] != i {
                parent[i] = parent[parent[i]];
                i = parent[i];
            }
            i
        }
        let mut joins: Vec<(usize, Stratum)> = Vec::new();
        for key in unifications {
            let Some(edge) = graph.edge(key) else {
                continue;
            };
            let HyperEdgeKind::CoordinateUnify {
                left,
                right,
                authority,
            } = &edge.kind
            else {
                continue;
            };
            if certified_only && !authority.certified() {
                continue;
            }
            let (Some(&a), Some(&b)) = (index.get(left), index.get(right)) else {
                continue;
            };
            let (ra, rb) = (root(&mut parent, a), root(&mut parent, b));
            parent[ra] = rb;
            joins.push((a, edge.stratum));
        }
        let mut strata = vec![[0usize; STRATA]; spans.len()];
        for (at, stratum) in joins {
            let r = root(&mut parent, at);
            strata[r][rank(stratum)] += 1;
        }
        let part = spans
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), root(&mut parent, i)))
            .collect();
        Self {
            certified_only,
            part,
            strata,
        }
    }

    /// A stratum above the edge's own among the unifications of the parts its coordinates lie
    /// in, the edge itself left out where `counted` says it is one of them.
    fn above(&self, edge: &HyperEdge, counted: bool) -> Option<Stratum> {
        let roots: BTreeSet<usize> = edge
            .touched_coords()
            .into_iter()
            .filter_map(|c| self.part.get(c).copied())
            .collect();
        let mut total = [0usize; STRATA];
        for r in roots {
            for (sum, n) in total.iter_mut().zip(&self.strata[r]) {
                *sum += n;
            }
        }
        if counted && total[rank(edge.stratum)] > 0 {
            total[rank(edge.stratum)] -= 1;
        }
        BY_RANK
            .into_iter()
            .zip(total)
            .find(|(stratum, n)| *n > 0 && *stratum > edge.stratum)
            .map(|(stratum, _)| stratum)
    }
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
        self.component_through(seeds, false)
    }

    /// The spans connected to `seeds` through unifications, only certified ones where
    /// `certified`, and the unification edges that connect them.
    fn component_through(
        &self,
        seeds: &BTreeSet<CoordSpan>,
        certified: bool,
    ) -> (BTreeSet<CoordSpan>, BTreeSet<EdgeKey>) {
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
                if let HyperEdgeKind::CoordinateUnify {
                    left,
                    right,
                    authority,
                } = &edge.kind
                {
                    if certified && !authority.certified() {
                        continue;
                    }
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
    /// classes of the coordinates it reads. A factual observation reads no class. A certified
    /// unification or wall reads the certified classes, which only certified unifications form,
    /// so an inferred unification in its component is none of its dependencies.
    pub fn dependencies(&self, edge: &HyperEdge) -> BTreeSet<Stratum> {
        if !edge.reads_classes() {
            return BTreeSet::new();
        }
        let certified = match &edge.kind {
            HyperEdgeKind::CoordinateUnify { authority, .. }
            | HyperEdgeKind::SemanticWall { authority, .. } => authority.certified(),
            HyperEdgeKind::FactualObservation { .. }
            | HyperEdgeKind::NormativeBranch { .. }
            | HyperEdgeKind::NormativeReading { .. }
            | HyperEdgeKind::ResolutionFactor { .. } => false,
        };
        let seeds: BTreeSet<CoordSpan> = edge.touched_coords().into_iter().cloned().collect();
        let (_, unifications) = self.component_through(&seeds, certified);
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
                    authority,
                } => authority.certified().then(|| (left.clone(), right.clone())),
                HyperEdgeKind::FactualObservation { .. }
                | HyperEdgeKind::SemanticWall { .. }
                | HyperEdgeKind::NormativeBranch { .. }
                | HyperEdgeKind::NormativeReading { .. }
                | HyperEdgeKind::ResolutionFactor { .. } => None,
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
        edges: Vec<HyperEdge>,
    ) -> Result<(), String> {
        self.apply_clause_deltas(vec![(clause, edges)])
    }

    /// Replace the edges of several clauses at once: the graph after is the graph each delta
    /// applied in turn would leave, and the components they touch are walked, checked and
    /// classed once for all of them. A clause stated twice, or any violation, refuses them all
    /// and leaves the graph as it was. A clause restated with the edges it has is no delta.
    pub fn apply_clause_deltas(
        &mut self,
        deltas: Vec<(ClauseId, Vec<HyperEdge>)>,
    ) -> Result<(), String> {
        // The clauses whose edges change, each with its new edges: compared where they stand, not
        // copied out to compare.
        let mut changed: Vec<(ClauseId, Vec<HyperEdge>)> = Vec::new();
        let mut stated = BTreeSet::new();
        for (clause, mut edges) in deltas {
            if !stated.insert(clause.clone()) {
                return Err("a clause stated twice in one delta".into());
            }
            let mut seen_ids = BTreeSet::new();
            for edge in &edges {
                edge.validate()?;
                if !seen_ids.insert(edge.id.as_str()) {
                    return Err(format!("duplicate hyperedge id `{}` in clause", edge.id));
                }
            }
            // Canonical order by edge id for strict arrival-order invariance.
            edges.sort_by(|a, b| a.id.cmp(&b.id));
            let same = match self.clauses.get(&clause) {
                Some(old) => *old == edges,
                None => edges.is_empty(),
            };
            if !same {
                changed.push((clause, edges));
            }
        }
        if changed.is_empty() {
            return Ok(());
        }
        let mut seeds = BTreeSet::new();
        for (clause, edges) in &changed {
            for edge in self.clauses.get(clause).into_iter().flatten().chain(edges) {
                for c in edge.touched_coords() {
                    seeds.insert(c.clone());
                }
            }
        }
        // The components before the delta, so the spans it leaves are reclassed too.
        let (spans_before, _) = self.component(&seeds);
        // Each clause's previous edges are moved out, kept only to restore them on a violation.
        let mut changed: Vec<(ClauseId, Option<Vec<HyperEdge>>)> = changed
            .into_iter()
            .map(|(clause, edges)| {
                let previous = self.clauses.remove(&clause);
                if let Some(old) = &previous {
                    self.unindex(&clause, old);
                }
                self.revision += 1;
                if edges.is_empty() {
                    self.revisions.remove(&clause);
                } else {
                    self.index(&clause, &edges);
                    self.clauses.insert(clause.clone(), edges);
                    self.revisions.insert(clause.clone(), self.revision);
                }
                (clause, previous)
            })
            .collect();
        let (spans_after, unifications) = self.component(&seeds);
        // Every edge of the affected components must depend on no stratum above its own. The
        // components are partitioned once, by every unification and by the certified ones alone,
        // with the highest stratum among each part's unifications and how many hold it; an
        // edge's dependencies are then read from the parts its coordinates lie in, less itself.
        let mut affected: BTreeSet<EdgeKey> = BTreeSet::new();
        for span in &spans_after {
            if let Some(keys) = self.touching.get(span) {
                affected.extend(keys.iter().cloned());
            }
        }
        let any = Parts::of(self, &spans_after, &unifications, false);
        let certified_parts = Parts::of(self, &spans_after, &unifications, true);
        let mut violation = None;
        for key in &affected {
            let Some(edge) = self.edge(key) else {
                continue;
            };
            if !edge.reads_classes() {
                continue;
            }
            let (certified, own) = match &edge.kind {
                HyperEdgeKind::CoordinateUnify { authority, .. } => (authority.certified(), true),
                HyperEdgeKind::SemanticWall { authority, .. } => (authority.certified(), false),
                HyperEdgeKind::FactualObservation { .. }
                | HyperEdgeKind::NormativeBranch { .. }
                | HyperEdgeKind::NormativeReading { .. }
                | HyperEdgeKind::ResolutionFactor { .. } => (false, false),
            };
            let parts = if certified { &certified_parts } else { &any };
            // Its own unification counts among its part's only where the partition took it.
            let counted = own && (certified || !parts.certified_only);
            if let Some(dep) = parts.above(edge, counted) {
                violation = Some(format!(
                    "provenance non-interference violation on `{}`: stratum {:?} would depend on higher stratum {:?}",
                    edge.id, edge.stratum, dep
                ));
                break;
            }
        }
        if let Some(why) = violation {
            // Restore every clause as it was, and the classes with them.
            for (clause, previous) in changed.drain(..) {
                if let Some(current) = self.clauses.remove(&clause) {
                    self.unindex(&clause, &current);
                }
                self.revision += 1;
                match previous {
                    Some(old) => {
                        self.index(&clause, &old);
                        self.clauses.insert(clause.clone(), old);
                        self.revisions.insert(clause, self.revision);
                    }
                    None => {
                        self.revisions.remove(&clause);
                    }
                }
            }
            let (spans, unifications) = self.component(&seeds);
            let all: BTreeSet<CoordSpan> = spans.union(&spans_before).cloned().collect();
            self.reclass(&all, &unifications);
            return Err(why);
        }
        let all: BTreeSet<CoordSpan> = spans_after.union(&spans_before).cloned().collect();
        self.reclass(&all, &unifications);
        if self.tracking {
            for (clause, _) in &changed {
                self.changed_clauses.insert(clause.clone());
            }
            self.changed_spans.extend(all);
        }
        Ok(())
    }

    /// Every program a claim's reading keeps whole, one per alternative of each reading: what a
    /// census weighs the graph's memory by.
    pub fn reading_programs(&self) -> impl Iterator<Item = &Program> {
        self.clauses.values().flatten().flat_map(|edge| match &edge.kind {
            HyperEdgeKind::NormativeReading { alternatives, .. } => {
                alternatives.iter().map(|a| &a.program).collect::<Vec<_>>()
            }
            HyperEdgeKind::CoordinateUnify { .. }
            | HyperEdgeKind::FactualObservation { .. }
            | HyperEdgeKind::SemanticWall { .. }
            | HyperEdgeKind::NormativeBranch { .. }
            | HyperEdgeKind::ResolutionFactor { .. } => Vec::new(),
        })
    }

    /// How many clauses the graph holds, and how many hyperedges they assert.
    pub fn size(&self) -> (usize, usize) {
        (self.clauses.len(), self.clauses.values().map(Vec::len).sum())
    }

    /// Record every change from now on, for a consumer that takes them from the first delta.
    pub fn track_changes(&mut self) {
        self.tracking = true;
    }

    /// Every clause whose lowering may differ from what it was at the last take: those whose
    /// edges changed, and those with an edge on any span of a component a change touched. A
    /// factor lies inside one component, so every factor that changed is among these clauses'
    /// and no factor of theirs reaches a clause outside them. A clause among them that the graph
    /// no longer holds was withdrawn.
    ///
    /// Changes are recorded from the first take on (or from [`Self::track_changes`]): a consumer
    /// lowers the whole relation, takes once, and from then on every take names what changed
    /// since the one before.
    pub fn take_changed(&mut self) -> BTreeSet<ClauseId> {
        self.tracking = true;
        let mut clauses = std::mem::take(&mut self.changed_clauses);
        for span in std::mem::take(&mut self.changed_spans) {
            for (clause, _) in self.touching.get(&span).into_iter().flatten() {
                clauses.insert(clause.clone());
            }
        }
        clauses
    }

    pub(super) fn restore_changed(&mut self, scope: BTreeSet<ClauseId>) {
        self.changed_clauses.extend(scope);
    }

    /// Clauses incident on the same coordinates, including inferred joins.
    /// Reaching another clause also reaches each coordinate its program needs.
    pub(super) fn connected(&self, scope: &mut BTreeSet<ClauseId>) {
        let mut pending: Vec<_> = scope.iter().cloned().collect();
        let mut seen = BTreeSet::new();
        while let Some(clause) = pending.pop() {
            for edge in self.clauses.get(&clause).into_iter().flatten() {
                for coord in edge.touched_coords() {
                    if !seen.insert(coord) {
                        continue;
                    }
                    for (other, _) in self.touching.get(coord).into_iter().flatten() {
                        if scope.insert(other.clone()) {
                            pending.push(other.clone());
                        }
                    }
                }
            }
        }
    }

    /// The lowering of `scope`'s clauses alone, as [`Self::lower_joint_relation`] states them
    /// with no outer domain or binding: for a scope [`Self::take_changed`] gave, exactly the
    /// part of the whole lowering those clauses state.
    pub fn lower_changed(&self, scope: &BTreeSet<ClauseId>) -> Result<LoweredJointRelation, String> {
        self.lower(&[], &Bindings::new(), Some(scope))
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

    /// The certified coordinate classes, as maintained: unified by the venue's declarations and by
    /// the compiled corpus. Inferred unifications never merge them, so `Γ` is never shrunk by a
    /// reading.
    pub fn certified_coordinate_classes(&self) -> &CoordClasses {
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

    /// Lower the active Credal E-Graph into the exact-core seam. Every claim's reading is
    /// collapsed where its alternatives agree on every admissible world of `domain` (given `fixed`
    /// and the slot values its texts write) and kept whole with a separating world where they do
    /// not. The collapsed claims on one certified observation yield the joint resolutions their
    /// programs allow, in `Γ`; observations an inferred unification joins yield theirs in `K`,
    /// with the unification's counts. Declared factors over claims and walls over coordinates go
    /// to `Γ` or `K` by their authority.
    pub fn lower_joint_relation(
        &self,
        domain: &[ValueExpr],
        fixed: &Bindings,
    ) -> Result<LoweredJointRelation, String> {
        self.lower(domain, fixed, None)
    }

    fn lower(
        &self,
        domain: &[ValueExpr],
        fixed: &Bindings,
        scope: Option<&BTreeSet<ClauseId>>,
    ) -> Result<LoweredJointRelation, String> {
        let classes = &self.venue;
        // The clauses lowered: all of them, or a scope's.
        let stated: Vec<(&ClauseId, &Vec<HyperEdge>)> = match scope {
            None => self.clauses.iter().collect(),
            Some(scope) => scope
                .iter()
                .filter_map(|c| self.clauses.get_key_value(c))
                .collect(),
        };
        // What the factual record says each span writes, and how each class was formed.
        let mut written: BTreeMap<&CoordSpan, &Q> = BTreeMap::new();
        let mut formed: BTreeMap<CoordSpan, Vec<WallAuthority>> = BTreeMap::new();
        let mut inferred: Vec<(CoordSpan, CoordSpan, WallAuthority)> = Vec::new();
        for (_, edges) in &stated {
            for edge in edges.iter() {
                match &edge.kind {
                    HyperEdgeKind::FactualObservation { coord, value } => {
                        if edge.stratum != Stratum::FactualRecord {
                            continue;
                        }
                        if written.insert(coord, value).is_some_and(|prev| prev != value) {
                            return Err(format!(
                                "the record states two values for one span of `{}`",
                                coord.layer
                            ));
                        }
                    }
                    HyperEdgeKind::CoordinateUnify {
                        left,
                        right,
                        authority,
                    } => {
                        if authority.certified() {
                            let list = formed.entry(classes.find(left)).or_default();
                            if !list.contains(authority) {
                                list.push(authority.clone());
                            }
                        } else {
                            inferred.push((classes.find(left), classes.find(right), authority.clone()));
                        }
                    }
                    HyperEdgeKind::SemanticWall { .. }
                    | HyperEdgeKind::NormativeBranch { .. }
                    | HyperEdgeKind::NormativeReading { .. }
                    | HyperEdgeKind::ResolutionFactor { .. } => {}
                }
            }
        }
        let mut out = LoweredJointRelation {
            coordinate_classes: match scope {
                None => classes.classes(),
                // The classes of the spans the scope's clauses touch.
                Some(_) => {
                    let mut within = BTreeMap::<CoordSpan, BTreeSet<CoordSpan>>::new();
                    for (_, edges) in &stated {
                        for edge in edges.iter() {
                            for span in edge.touched_coords() {
                                within.entry(classes.find(span)).or_default().insert(span.clone());
                            }
                        }
                    }
                    within
                }
            },
            claims: Vec::new(),
            factors: Vec::new(),
            credal_factors: Vec::new(),
            walls: Vec::new(),
            credal_walls: Vec::new(),
            normative_programs: Vec::new(),
            unlowered: Vec::new(),
        };
        for (clause, edges) in &stated {
            let clause = *clause;
            for edge in edges.iter() {
                match &edge.kind {
                    HyperEdgeKind::SemanticWall {
                        coords,
                        predicate,
                        authority,
                    } => {
                        let wall = LoweredWall {
                            clause: clause.clone(),
                            edge: edge.id.clone(),
                            coords: coords.iter().map(|c| classes.find(c)).collect(),
                            predicate: predicate.clone(),
                            authority: authority.clone(),
                        };
                        if authority.certified() {
                            out.walls.push(wall);
                        } else {
                            out.credal_walls.push(wall);
                        }
                    }
                    HyperEdgeKind::NormativeBranch { program, .. } => {
                        out.normative_programs
                            .push((clause.clone(), edge.id.clone(), program.clone()));
                    }
                    HyperEdgeKind::NormativeReading {
                        claim,
                        construction,
                        basis,
                        coords,
                        alternatives,
                    } => {
                        let mut own = fixed.clone();
                        for (k, span) in coords.iter().skip(1).enumerate() {
                            if let Some(v) = written.get(span) {
                                own.insert(port_name(Port::Slot(k)), (*v).clone());
                            }
                        }
                        let reading = match collapse_if_lossless(alternatives, domain, &own)? {
                            CollapseVerdict::LosslessCollapsed { consensus } => {
                                LoweredReading::Collapsed { program: consensus }
                            }
                            CollapseVerdict::RetainedCompeting {
                                alternatives,
                                witness,
                            } => LoweredReading::Competing {
                                alternatives,
                                witness,
                            },
                        };
                        let observation = coords.first().ok_or("a reading with no observation")?;
                        out.claims.push(LoweredClaim {
                            claim: claim.clone(),
                            clause: clause.clone(),
                            edge: edge.id.clone(),
                            construction: construction.clone(),
                            basis: basis.clone(),
                            observation: classes.find(observation),
                            fixed: own,
                            slots: coords.len() - 1,
                            programs: alternatives.iter().map(|a| a.program.clone()).collect(),
                            reading,
                            observation_term: None,
                        });
                    }
                    HyperEdgeKind::ResolutionFactor {
                        claims,
                        allowed,
                        authority,
                    } => {
                        let factor = JointFactor {
                            declared_by: Some(clause.clone()),
                            claims: claims.clone(),
                            observation: None,
                            allowed: allowed.clone(),
                            authorities: vec![authority.clone()],
                        };
                        if authority.certified() {
                            out.factors.push(factor);
                        } else {
                            out.credal_factors.push(factor);
                        }
                    }
                    HyperEdgeKind::CoordinateUnify { .. } | HyperEdgeKind::FactualObservation { .. } => {}
                }
            }
        }
        // `Γ`: the claims on each certified observation whose programs are settled: collapsed, or
        // read as their construction's version space, every claim of which pays by one program.
        // A tick-zero reading between programs of other constructions stays out.
        let stated = port_name(Port::Stated);
        let mut on: BTreeMap<CoordSpan, Vec<usize>> = BTreeMap::new();
        for (i, c) in out.claims.iter().enumerate() {
            let settled = match c.reading {
                LoweredReading::Collapsed { .. } => true,
                LoweredReading::Competing { .. } => c.construction.is_some(),
            };
            if !settled || c.basis.is_none() {
                continue;
            }
            let table = ports(c.slots);
            let reads_observation = |g: &Program| {
                g.ports().into_iter().any(|name| {
                    name == stated
                        || matches!(table.get(name), Some(Port::LessSlot(_) | Port::IsSlot(_)))
                })
            };
            if !c.programs.iter().all(reads_observation) {
                out.unlowered.push((c.observation.clone(), Unlowered::OneOutcome));
                continue;
            }
            on.entry(c.observation.clone()).or_default().push(i);
        }
        // What establishes each factor: how its observation's class was formed, and the basis of
        // every claim's programs. Certified only where every one of them is.
        let bases = |members: &[usize], mut authorities: Vec<WallAuthority>| {
            for &i in members {
                if let Some(b) = &out.claims[i].basis {
                    if !authorities.contains(b) {
                        authorities.push(b.clone());
                    }
                }
            }
            authorities
        };
        // The rows of a set of claims are a function of the clauses that state them. Where no
        // domain or binding is given from outside, a set whose clauses stand as they did at the
        // last lowering keeps the rows found then; the rest are searched, and only this
        // lowering's sets are kept.
        let keep = domain.is_empty() && fixed.is_empty();
        let mut kept: BTreeMap<ClauseId, FactorRows> = BTreeMap::new();
        let mut rows_of = |claims: &[LoweredClaim], members: &[usize]| -> Result<Result<Allowed, Unlowered>, String> {
            if !keep {
                return factor_over(claims, members);
            }
            let mut key: RowsKey = Vec::with_capacity(members.len());
            for &i in members {
                let c = claims.get(i).ok_or("a claim index past the claims")?;
                let revision = self.revisions.get(&c.clause).copied().ok_or("a claim of no clause")?;
                key.push((c.clause.clone(), revision, c.claim.clone()));
            }
            let (owner, _, _) = key.first().ok_or("a factor without claims")?;
            let rows = kept.entry(owner.clone()).or_default();
            if let Some(found) = rows.get(&key) {
                return Ok(found.as_ref().clone());
            }
            let cached = self.lowered_rows.borrow().get(owner)
                .and_then(|bucket| bucket.get(&key)).cloned();
            let found = match cached {
                Some(found) => found,
                None => std::sync::Arc::new(factor_over(claims, members)?),
            };
            let result = found.as_ref().clone();
            rows.insert(key, found);
            Ok(result)
        };
        let mut certified_factors = Vec::new();
        let mut credal_factors = Vec::new();
        for (root, members) in &on {
            // classified(wire_fact): a joint factor couples two claims at least
            if members.len() < 2 {
                continue;
            }
            let formed_by = match formed.get(root) {
                Some(a) => a.clone(),
                // Claims whose texts are one verbatim span read one observation by that text.
                None => vec![WallAuthority::Compiled {
                    compiler: VERBATIM.into(),
                    evidence: vec![String::from(&root.layer)],
                }],
            };
            let authorities = bases(members, formed_by);
            match rows_of(&out.claims, members)? {
                Ok(allowed) => {
                    let factor = JointFactor {
                        declared_by: None,
                        claims: members.iter().map(|&i| out.claims[i].claim.clone()).collect(),
                        observation: Some(root.clone()),
                        allowed,
                        authorities,
                    };
                    if factor.authorities.iter().all(WallAuthority::certified) {
                        certified_factors.push(factor);
                    } else {
                        credal_factors.push(factor);
                    }
                }
                Err(why) => out.unlowered.push((root.clone(), why)),
            }
        }
        out.factors.extend(certified_factors);
        out.credal_factors.extend(credal_factors);
        // `K`: certified observations an inferred unification joins, read as one.
        let mut joined = CoordClasses::default();
        for (a, b, _) in &inferred {
            joined.unify(a, b);
        }
        for (root, members) in joined.classes() {
            let idx: Vec<usize> = members
                .iter()
                .flat_map(|m| on.get(m).into_iter().flatten().copied())
                .collect();
            // classified(wire_fact): a joint factor couples two claims at least
            if members.len() < 2 || idx.len() < 2 {
                continue;
            }
            let mut joined_by: Vec<WallAuthority> = Vec::new();
            for (a, _, authority) in &inferred {
                if joined.find(a) == root && !joined_by.contains(authority) {
                    joined_by.push(authority.clone());
                }
            }
            let authorities = bases(&idx, joined_by);
            match rows_of(&out.claims, &idx)? {
                Ok(allowed) => out.credal_factors.push(JointFactor {
                    declared_by: None,
                    claims: idx.iter().map(|&i| out.claims[i].claim.clone()).collect(),
                    observation: None,
                    allowed,
                    authorities,
                }),
                Err(why) => out.unlowered.push((root, why)),
            }
        }
        if keep {
            // Commit only after every factor lowered. A withdrawn final member
            // leaves an empty bucket, so remove its old rows even without a replacement.
            let mut cache = self.lowered_rows.borrow_mut();
            if let Some(scope) = scope {
                for clause in scope {
                    cache.remove(clause);
                }
                for (owner, rows) in kept {
                    cache.insert(owner, rows);
                }
            } else {
                *cache = kept;
            }
        }
        Ok(out)
    }
}

/// The compiler of a class no unification formed: claims whose texts are one verbatim span.
const VERBATIM: &str = "one verbatim text";

/// The rows the claims at `members` admit, or why they admit none as rows: a collapsed claim
/// pays by its one program, and the claims of one construction by whichever one of its programs
/// they all pay by.
fn factor_over(
    claims: &[LoweredClaim],
    members: &[usize],
) -> Result<Result<Allowed, Unlowered>, String> {
    let mut groups: Vec<Group<'_>> = Vec::new();
    let mut by_construction: BTreeMap<&str, usize> = BTreeMap::new();
    let mut positions: Vec<(usize, usize)> = Vec::with_capacity(members.len());
    for &i in members {
        let c = claims.get(i).ok_or("a claim index past the claims")?;
        let member = Member {
            fixed: &c.fixed,
            slots: c.slots,
        };
        match (&c.reading, &c.construction) {
            (LoweredReading::Collapsed { program }, None) => {
                positions.push((groups.len(), 0));
                groups.push(Group {
                    programs: vec![program],
                    members: vec![member],
                });
            }
            (LoweredReading::Collapsed { .. } | LoweredReading::Competing { .. }, Some(k)) => {
                match by_construction.get(k.as_str()) {
                    Some(&g) => {
                        positions.push((g, groups[g].members.len()));
                        groups[g].members.push(member);
                    }
                    None => {
                        by_construction.insert(k.as_str(), groups.len());
                        positions.push((groups.len(), 0));
                        groups.push(Group {
                            programs: c.programs.iter().map(Program::graph).collect(),
                            members: vec![member],
                        });
                    }
                }
            }
            (LoweredReading::Competing { .. }, None) => {
                return Err("an unsettled reading in a factor".into())
            }
        }
    }
    Ok(joint_rows(&groups)?.map(|rows| {
        Allowed::Rows(
            rows.into_iter()
                .map(|r| positions.iter().map(|&(g, m)| r[g][m].clone()).collect())
                .collect(),
        )
    }))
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
        CoordSpan::new(layer, ByteSpan::new(start, end).unwrap()).unwrap()
    }

    fn clause(layer: &str, start: usize, end: usize) -> ClauseId {
        ClauseId::new(layer, ByteSpan::new(start, end).unwrap()).unwrap()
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
        assert_eq!(walled.certified_coordinate_classes().find(&s_fex), s_fex);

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
                program: Program::new(g1.clone()),
            },
            CredalAlternative {
                label: "reading-b".into(),
                weight: q("2/5"),
                program: Program::new(g1_same),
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
                program: Program::new(g1),
            },
            CredalAlternative {
                label: "supplements".into(),
                weight: q("2/5"),
                program: Program::new(g0),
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

        // Strict Γ vs K lowering: a venue-enforced wall is certified; an inferred one is credal
        // and carries the counts its bound is stated from.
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
                            kind: "equivalence".into(),
                            pairs: 100,
                            disagreements: 1,
                        },
                    },
                },
            ],
        )
        .unwrap();
        let lowered = eg.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(lowered.walls.len(), 1);
        assert_eq!(lowered.credal_walls.len(), 1);
        assert!(matches!(
            lowered.credal_walls[0].authority,
            WallAuthority::Inferred { pairs: 100, disagreements: 1, .. }
        ));

        // Adversarial controls: a kind never checked on a settled pair has no measure, more
        // disagreements than pairs is no count, and a compiled structure must cite its sources.
        for bad in [
            WallAuthority::Inferred {
                reader_version: "v1".into(),
                kind: "equivalence".into(),
                pairs: 0,
                disagreements: 0,
            },
            WallAuthority::Inferred {
                reader_version: "v1".into(),
                kind: "equivalence".into(),
                pairs: 2,
                disagreements: 3,
            },
            WallAuthority::Compiled {
                compiler: "v1".into(),
                evidence: vec![],
            },
        ] {
            assert!(bad.validate().is_err());
        }
        let bad_weights = vec![CredalAlternative {
            label: "unnormalized".into(),
            weight: q("1/2"),
            program: Program::new(simple_graph("1")),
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

    /// A program that pays 1 when the observation exceeds the strike its text writes in slot 0,
    /// and 0 otherwise.
    fn above_strike() -> Graph {
        let doc = Document::field(b"layer", b"terms", Arc::from(b"payoff".as_slice())).unwrap();
        let ev = vec![doc.passage(0..6).unwrap().into()];
        let key = FlowKey {
            obligation: "settlement".into(),
            asset: (b"currency".to_vec(), b"USD".to_vec()),
            observation: Clock::Event("determination".into()),
            due: Clock::Event("payment".into()),
        };
        let above = |yes: bool| E::IfLe {
            a: Box::new(E::Input {
                name: "underlying".into(),
            }),
            b: Box::new(E::Input {
                name: "slot0".into(),
            }),
            when_le: Box::new(E::Const {
                value: if yes { Q::zero() } else { Q::one() },
            }),
            otherwise: Box::new(E::Const {
                value: if yes { Q::one() } else { Q::zero() },
            }),
        };
        Graph {
            requirements: vec![Requirement {
                obligation: "settlement".into(),
                when: E::Const { value: Q::one() },
                evidence: ev.clone(),
            }],
            flows: vec![
                Flow {
                    key: key.clone(),
                    when: above(true),
                    amount: E::Const { value: Q::one() },
                    evidence: ev.clone(),
                },
                Flow {
                    key,
                    when: above(false),
                    amount: E::Const { value: Q::zero() },
                    evidence: ev,
                },
            ],
        }
    }

    fn reading(code: &str, observation: &CoordSpan, slot: &CoordSpan) -> HyperEdge {
        HyperEdge {
            id: format!("reading {code}"),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: ClaimKey {
                    registry: "kalshi market".into(),
                    code: code.into(),
                },
                construction: None,
                basis: Some(WallAuthority::Compiled {
                    compiler: "test".into(),
                    evidence: vec!["payoff".into()],
                }),
                coords: vec![observation.clone(), slot.clone()],
                alternatives: vec![CredalAlternative {
                    label: "only".into(),
                    weight: Q::one(),
                    program: Program::new(above_strike()),
                }],
            },
        }
    }

    fn writes(id: &str, slot: &CoordSpan, value: &str) -> HyperEdge {
        HyperEdge {
            id: id.into(),
            stratum: Stratum::FactualRecord,
            kind: HyperEdgeKind::FactualObservation {
                coord: slot.clone(),
                value: q(value),
            },
        }
    }

    fn rows_of(allowed: &Allowed) -> &[Vec<NormativeOutcome>] {
        match allowed {
            Allowed::Rows(rows) => rows,
            Allowed::Function { .. } => panic!("rows"),
        }
    }

    fn cash(rows: &[[&str; 2]]) -> Vec<Vec<NormativeOutcome>> {
        rows.iter()
            .map(|r| r.iter().map(|v| NormativeOutcome::Cash(q(v))).collect())
            .collect()
    }

    #[test]
    fn joint_choices_preserve_program_coupling_and_world_order() {
        let zero = simple_graph("0");
        let one = simple_graph("1");
        let fixed = Bindings::new();
        let member = || Member { fixed: &fixed, slots: 0 };
        let groups = [
            Group { members: vec![member(), member()], programs: vec![&zero, &one, &zero] },
            Group { members: vec![member()], programs: vec![&one] },
            Group { members: vec![member()], programs: vec![&one, &zero] },
        ];
        let Ok(rows) = joint_rows(&groups).unwrap() else { panic!("cash awards") };
        let cash = |v| NormativeOutcome::Cash(Q::from_u64(v));
        let expected: Vec<GroupRow> = [(0, 1), (0, 0), (1, 1), (1, 0)].into_iter()
            .map(|(a, b)| vec![vec![cash(a), cash(a)], vec![cash(1)], vec![cash(b)]])
            .collect();
        assert!(rows == expected);
    }

    #[test]
    fn scoped_rows_survive_an_unrelated_revision_and_leave_on_withdrawal() {
        let mut graph = CredalEGraph::default();
        let strike = |graph: &mut CredalEGraph, layer: &str, series: &str, value: &str| {
            let slot = span(layer, 10, 12);
            let observation = span(series, 0, 9);
            graph.apply_clause_delta(clause(layer, 0, 60), vec![
                reading(layer, &observation, &slot),
                writes(layer, &slot, value),
            ]).unwrap();
        };
        strike(&mut graph, "a", "first", "52");
        strike(&mut graph, "b", "first", "53");
        strike(&mut graph, "c", "second", "52");
        strike(&mut graph, "d", "second", "53");
        let first = graph.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(first.factors.len(), 2);
        let cached = |graph: &CredalEGraph, layer: &str| {
            graph.lowered_rows.borrow()[&clause(layer, 0, 60)].values().next().unwrap().clone()
        };
        let unchanged = cached(&graph, "c");
        graph.track_changes();
        strike(&mut graph, "b", "first", "52");
        let mut scope = graph.take_changed();
        graph.connected(&mut scope);
        let revised = graph.lower_changed(&scope).unwrap();
        assert_eq!(revised.factors.len(), 1);
        assert_eq!(rows_of(&revised.factors[0].allowed).len(), 2);
        assert!(Arc::ptr_eq(&unchanged, &cached(&graph, "c")));
        graph.apply_clause_delta(clause("b", 0, 60), Vec::new()).unwrap();
        let mut scope = graph.take_changed();
        graph.connected(&mut scope);
        assert!(graph.lower_changed(&scope).unwrap().factors.is_empty());
        assert_eq!(graph.lowered_rows.borrow().len(), 1);
        assert!(Arc::ptr_eq(&unchanged, &cached(&graph, "c")));
    }

    /// Two strikes on one observation admit exactly the rows of an implication: the higher
    /// strike pays only where the lower one does. The same two claims on observations only an
    /// inferred unification joins put that factor in `K`, with the unification's counts; on
    /// observations nothing joins, there is no factor at all.
    #[test]
    fn claims_on_one_observation_admit_exactly_the_rows_their_programs_realize() {
        let shared = span("sha-rules", 0, 40);
        let (s53, s52) = (span("sha-a", 10, 12), span("sha-b", 10, 12));
        let mut eg = CredalEGraph::default();
        eg.apply_clause_delta(clause("sha-a", 0, 60), vec![reading("T53", &shared, &s53), writes("w53", &s53, "53")])
            .unwrap();
        eg.apply_clause_delta(clause("sha-b", 0, 60), vec![reading("T52", &shared, &s52), writes("w52", &s52, "52")])
            .unwrap();
        let lowered = eg.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(lowered.claims.len(), 2);
        assert!(lowered.unlowered.is_empty());
        assert_eq!(lowered.factors.len(), 1);
        let f = &lowered.factors[0];
        let order: Vec<&str> = f.claims.iter().map(|c| c.code.as_str()).collect();
        let Allowed::Rows(rows) = &f.allowed else {
            panic!("rows")
        };
        let expected = match order.as_slice() {
            ["T53", "T52"] => cash(&[["0", "0"], ["0", "1"], ["1", "1"]]),
            ["T52", "T53"] => cash(&[["0", "0"], ["1", "0"], ["1", "1"]]),
            other => panic!("{other:?}"),
        };
        assert_eq!(rows.len(), expected.len());
        assert!(expected.iter().all(|r| rows.contains(r)));
        assert!(f.authorities.iter().all(WallAuthority::certified));

        // The same two claims with programs induced from settlements rather than compiled: the
        // factor stands, but in `K`, with the count its programs reproduce.
        let induced = |code: &str, slot: &CoordSpan| {
            let mut r = reading(code, &shared, slot);
            if let HyperEdgeKind::NormativeReading { basis, .. } = &mut r.kind {
                *basis = Some(WallAuthority::Inferred {
                    reader_version: "v1".into(),
                    kind: "programs induced from settlements".into(),
                    pairs: 68,
                    disagreements: 0,
                });
            }
            r
        };
        let mut learned = CredalEGraph::default();
        learned
            .apply_clause_delta(clause("sha-a", 0, 60), vec![induced("T53", &s53), writes("w53", &s53, "53")])
            .unwrap();
        learned
            .apply_clause_delta(clause("sha-b", 0, 60), vec![induced("T52", &s52), writes("w52", &s52, "52")])
            .unwrap();
        let lowered = learned.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(lowered.factors.is_empty());
        assert_eq!(lowered.credal_factors.len(), 1);
        assert_eq!(rows_of(&lowered.credal_factors[0].allowed).len(), 3);

        // The same claims on two observations, joined only by an inferred unification.
        let (o1, o2) = (span("sha-a", 0, 9), span("sha-b", 0, 9));
        let mut split = CredalEGraph::default();
        split
            .apply_clause_delta(clause("sha-a", 0, 60), vec![reading("T53", &o1, &s53), writes("w53", &s53, "53")])
            .unwrap();
        split
            .apply_clause_delta(clause("sha-b", 0, 60), vec![reading("T52", &o2, &s52), writes("w52", &s52, "52")])
            .unwrap();
        let apart = split.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(apart.factors.is_empty() && apart.credal_factors.is_empty());
        split
            .apply_clause_delta(
                clause("sha-event", 0, 9),
                vec![HyperEdge {
                    id: "one event, one value".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::CoordinateUnify {
                        left: o1,
                        right: o2,
                        authority: WallAuthority::Inferred {
                            reader_version: "v1".into(),
                            kind: "event observation".into(),
                            pairs: 1020,
                            disagreements: 0,
                        },
                    },
                }],
            )
            .unwrap();
        let joined = split.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(joined.factors.is_empty());
        assert_eq!(joined.credal_factors.len(), 1);
        let authorities = &joined.credal_factors[0].authorities;
        assert!(authorities
            .iter()
            .any(|a| matches!(a, WallAuthority::Inferred { pairs: 1020, .. })));
        assert!(!authorities.iter().all(WallAuthority::certified));
        let Allowed::Rows(rows) = &joined.credal_factors[0].allowed else {
            panic!("rows")
        };
        assert_eq!(rows.len(), 3);

        // Adversarial: a slot the record never writes leaves the claims unlowered, by name.
        let mut unwritten = CredalEGraph::default();
        unwritten
            .apply_clause_delta(clause("sha-a", 0, 60), vec![reading("T53", &shared, &s53)])
            .unwrap();
        unwritten
            .apply_clause_delta(clause("sha-b", 0, 60), vec![reading("T52", &shared, &s52), writes("w52", &s52, "52")])
            .unwrap();
        let lowered = unwritten.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(lowered.factors.is_empty());
        assert!(matches!(
            lowered.unlowered.as_slice(),
            [(_, Unlowered::UnwrittenSlot(_))]
        ));
    }
}
