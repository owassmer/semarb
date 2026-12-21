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
    /// Factual verbatim word slot attached to a coordinate span (`⊕_ev`, e.g. categorical
    /// winner/candidate/team name compared byte-for-byte against `stated.text` by `Port::IsSlot`).
    FactualWord {
        coord: CoordSpan,
        word: std::sync::Arc<str>,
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
        alternatives: std::sync::Arc<[CredalAlternative]>,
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
            HyperEdgeKind::FactualObservation { .. } | HyperEdgeKind::FactualWord { .. } => {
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
                for alt in alternatives.iter() {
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
            HyperEdgeKind::FactualObservation { coord, .. }
            | HyperEdgeKind::FactualWord { coord, .. } => vec![coord],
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
            HyperEdgeKind::FactualObservation { .. }
            | HyperEdgeKind::FactualWord { .. }
            | HyperEdgeKind::ResolutionFactor { .. } => false,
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
/// guaranteeing exact arrival-order invariance: two class sets are equal when they partition the
/// same spans the same way, however their unions arrived.
///
/// Classes join by size, so a span is a few steps from its class's root and a join costs the
/// same whatever the size of the classes it joins. Each class lists its members (a ring through
/// them) and counts, by stratum, the unifications that formed it and the edges reading it: the
/// non-interference of a class is read from its two counts, never by walking it. A class is split
/// only by resetting its members and joining them again by the unifications that remain.
#[derive(Clone, Default)]
pub struct CoordClasses {
    node: std::collections::HashMap<CoordSpan, usize>,
    /// By node: its span, while the span is registered.
    span: Vec<CoordSpan>,
    parent: Vec<usize>,
    /// By root: how many members its class has.
    size: Vec<usize>,
    /// By root: the node of its class's least span, the class's canonical name.
    least: Vec<usize>,
    /// The ring through a class's members.
    next: Vec<usize>,
    /// By root: the unifications inside its class, by stratum rank.
    unified: Vec<[usize; STRATA]>,
    /// By root: each edge reading its class's coordinates, once per coordinate, by stratum rank.
    readers: Vec<[usize; STRATA]>,
    /// Nodes of spans no longer registered, to be reused.
    free: Vec<usize>,
}

impl PartialEq for CoordClasses {
    fn eq(&self, other: &Self) -> bool {
        self.classes() == other.classes()
    }
}

impl Eq for CoordClasses {}

impl std::fmt::Debug for CoordClasses {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.classes()).finish()
    }
}

impl CoordClasses {
    fn root(&self, mut at: usize) -> usize {
        while self.parent[at] != at {
            at = self.parent[at];
        }
        at
    }

    fn root_mut(&mut self, mut at: usize) -> usize {
        while self.parent[at] != at {
            self.parent[at] = self.parent[self.parent[at]];
            at = self.parent[at];
        }
        at
    }

    /// A node to stand alone in a class of its own, counting nothing.
    fn reset(&mut self, at: usize) {
        self.parent[at] = at;
        self.size[at] = 1;
        self.least[at] = at;
        self.next[at] = at;
        self.unified[at] = [0; STRATA];
        self.readers[at] = [0; STRATA];
    }

    /// The node of `span`, registered alone in a class of its own where it was not registered.
    fn node_of(&mut self, span: &CoordSpan) -> usize {
        if let Some(&at) = self.node.get(span) {
            return at;
        }
        let at = match self.free.pop() {
            Some(at) => {
                self.span[at] = span.clone();
                at
            }
            None => {
                self.span.push(span.clone());
                self.parent.push(0);
                self.size.push(0);
                self.least.push(0);
                self.next.push(0);
                self.unified.push([0; STRATA]);
                self.readers.push([0; STRATA]);
                self.span.len() - 1
            }
        };
        self.reset(at);
        self.node.insert(span.clone(), at);
        at
    }

    /// The root of a registered span's class.
    fn root_of(&mut self, span: &CoordSpan) -> Option<usize> {
        let at = *self.node.get(span)?;
        Some(self.root_mut(at))
    }

    /// Join the classes of two nodes: their members, their counts and the lesser of their names.
    fn join(&mut self, a: usize, b: usize) -> usize {
        let (ra, rb) = (self.root_mut(a), self.root_mut(b));
        if ra == rb {
            return ra;
        }
        let (big, small) = if self.size[ra] >= self.size[rb] { (ra, rb) } else { (rb, ra) };
        self.parent[small] = big;
        self.size[big] += self.size[small];
        if self.span[self.least[small]] < self.span[self.least[big]] {
            self.least[big] = self.least[small];
        }
        // Two rings become one by exchanging the successors of one member of each.
        self.next.swap(big, small);
        for rank in 0..STRATA {
            self.unified[big][rank] += self.unified[small][rank];
            self.readers[big][rank] += self.readers[small][rank];
        }
        big
    }

    /// Every member of a root's class.
    fn members(&self, root: usize) -> Vec<usize> {
        let mut out = vec![root];
        let mut at = self.next[root];
        while at != root {
            out.push(at);
            at = self.next[at];
        }
        out
    }

    /// Unregister a span standing alone in a class of its own that counts nothing.
    fn forget(&mut self, span: &CoordSpan) {
        let Some(&at) = self.node.get(span) else {
            return;
        };
        if self.parent[at] != at || self.size[at] != 1 {
            return;
        }
        self.node.remove(span);
        self.free.push(at);
    }

    /// Whether some unification forming a root's class lies at a stratum above some edge reading
    /// it: the edge would depend on a stratum above its own.
    fn violated(&self, root: usize) -> bool {
        let unified = &self.unified[root];
        let readers = &self.readers[root];
        (0..STRATA).any(|u| unified[u] > 0 && (0..STRATA).any(|r| readers[r] > 0 && BY_RANK[u] > BY_RANK[r]))
    }

    pub fn register(&mut self, span: &CoordSpan) {
        self.node_of(span);
    }

    pub fn find(&self, span: &CoordSpan) -> CoordSpan {
        match self.node.get(span) {
            Some(&at) => self.span[self.least[self.root(at)]].clone(),
            None => span.clone(),
        }
    }

    pub fn unify(&mut self, a: &CoordSpan, b: &CoordSpan) -> CoordSpan {
        let (a, b) = (self.node_of(a), self.node_of(b));
        let root = self.join(a, b);
        self.span[self.least[root]].clone()
    }

    /// Return every canonical coordinate class sorted deterministically.
    pub fn classes(&self) -> BTreeMap<CoordSpan, BTreeSet<CoordSpan>> {
        let mut out = BTreeMap::<CoordSpan, BTreeSet<CoordSpan>>::new();
        for (span, &at) in &self.node {
            let root = self.span[self.least[self.root(at)]].clone();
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
#[derive(Clone, PartialEq, Eq)]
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
#[derive(Clone, PartialEq, Eq)]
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
    /// Governing ancestors and external sources bound into this reading (`SemanticGuard` provenance).
    pub depends: crate::semantic::depends::Depends,
}

/// The joint resolutions a set of claims admits, and what establishes it. Certified authorities
/// put it in `Γ`; a factor resting on an inferred unification or wall is in `K`, with the counts
/// its bound is stated from.
#[derive(Clone, PartialEq, Eq)]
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

fn eval_program_outcome(
    program: &Graph,
    facts: &Bindings,
) -> Result<Result<NormativeOutcome, Unlowered>, String> {
    let paid = program.evaluate(facts)?;
    let mut amounts = paid.values();
    Ok(match (amounts.next(), amounts.next()) {
        (None, None) => Ok(NormativeOutcome::Cash(Q::zero())),
        (Some(a), None) => Ok(NormativeOutcome::Cash(a.clone())),
        (Some(_) | None, Some(_)) => Err(Unlowered::NotPiecewise(
            "a program that pays in more than one asset".into(),
        )),
    })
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
    eval_program_outcome(bound.program, &facts)
}

// classified(measured_machine): bound flat Cartesian row explosion across independent uncollapsed constructions so CredalEGraph::lower cannot OOM
const MAX_CARTESIAN_ROWS: usize = 65_536;

/// Exact categorical lowering for observations whose claims read byte-exact word equality
/// (`Port::IsSlot(k)`, i.e. `stated.text == word_k`).
///
/// Over a single realized string `stated.text`, at most one distinct byte string `w ∈ W` can
/// match `stated.text == w` simultaneously (exact mathematical tautology with zero entity-aliasing
/// assumptions). Including the sentinel `None` world (`stated.text ∉ W`) strictly preserves
/// positive-MECE non-exhaustiveness so mutually exclusive baskets never falsely assume exhaustion.
fn factor_over_words(
    claims: &[LoweredClaim],
    claim_words: &[BTreeMap<usize, std::sync::Arc<str>>],
    members: &[usize],
) -> Result<Result<Allowed, Unlowered>, String> {
    let (groups, positions, _) = build_factor_groups(claims, members)?;
    // Map each `(g, m)` back to its claim index to look up written slot words.
    let mut member_claim: Vec<Vec<usize>> = groups
        .iter()
        .map(|g| vec![0usize; g.members.len()])
        .collect();
    for (&claim_idx, &(g, m)) in members.iter().zip(&positions) {
        member_claim[g][m] = claim_idx;
    }

    // Collect every distinct word read by any `Port::IsSlot(k)` across all members and verify
    // every port referenced by any program is either `IsSlot(k)` (with a written word) or numeric
    // `Slot(k)` (with a written number).
    let mut universe: BTreeSet<&str> = BTreeSet::new();
    let mut member_ports: Vec<Vec<Vec<(String, Port)>>> = Vec::with_capacity(groups.len());
    for (g_idx, group) in groups.iter().enumerate() {
        let mut g_ports: Vec<Vec<(String, Port)>> = Vec::with_capacity(group.members.len());
        for (m_idx, member) in group.members.iter().enumerate() {
            let table = ports(member.slots);
            let words = &claim_words[member_claim[g_idx][m_idx]];
            let written_nums = written_slots(member.fixed, member.slots);
            let mut used: BTreeMap<String, Port> = BTreeMap::new();
            for prog in &group.programs {
                for name in prog.ports() {
                    match table.get(name) {
                        Some(&Port::IsSlot(k)) => {
                            let Some(word) = words.get(&k) else {
                                return Ok(Err(Unlowered::UnwrittenSlot(port_name(Port::IsSlot(k)))));
                            };
                            universe.insert(word.as_ref());
                            used.insert(name.to_owned(), Port::IsSlot(k));
                        }
                        Some(&Port::Slot(k)) => {
                            if written_nums.get(k).and_then(|v| v.as_ref()).is_none() {
                                return Ok(Err(Unlowered::UnwrittenSlot(port_name(Port::Slot(k)))));
                            }
                            used.insert(name.to_owned(), Port::Slot(k));
                        }
                        Some(Port::Stated | Port::LessSlot(_)) => {
                            return Ok(Err(Unlowered::WordObservation));
                        }
                        None => return Ok(Err(Unlowered::ForeignInput(name.to_owned()))),
                    }
                }
            }
            g_ports.push(used.into_iter().collect());
        }
        member_ports.push(g_ports);
    }

    let mut worlds: Vec<Option<&str>> = Vec::with_capacity(universe.len() + 1);
    for w in universe {
        worlds.push(Some(w));
    }
    // Always include the sentinel "other string not in W" world so non-exhaustive categorical
    // markets never fabricate exhaustiveness (`ACCEPTANCE.md` Meta-Law #4).
    worlds.push(None);

    let mut outcomes: Vec<NormativeOutcome> = Vec::new();
    fn place_word(outcomes: &mut Vec<NormativeOutcome>, o: NormativeOutcome) -> usize {
        match outcomes.iter().position(|held| *held == o) {
            Some(i) => i,
            None => {
                outcomes.push(o);
                outcomes.len() - 1
            }
        }
    }
    let width: usize = groups.iter().map(|g| g.members.len()).sum();
    let mut found: BTreeSet<Vec<usize>> = BTreeSet::new();
    let mut rows: Vec<GroupRow> = Vec::new();
    let mut row: Vec<usize> = Vec::with_capacity(width);

    for world in worlds {
        row.clear();
        let mut choices: Vec<(std::ops::Range<usize>, Vec<Vec<usize>>, usize)> = Vec::new();
        for (g_idx, group) in groups.iter().enumerate() {
            let start = row.len();
            let mut options: Vec<Vec<usize>> = Vec::new();
            let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
            for prog in &group.programs {
                for (m_idx, member) in group.members.iter().enumerate() {
                    let words = &claim_words[member_claim[g_idx][m_idx]];
                    let written_nums = written_slots(member.fixed, member.slots);
                    let mut facts = Bindings::new();
                    for (name, port) in &member_ports[g_idx][m_idx] {
                        let val = match *port {
                            Port::IsSlot(k) => {
                                let matches = match (world, words.get(&k)) {
                                    (Some(w), Some(slot_w)) => w == slot_w.as_ref(),
                                    _ => false,
                                };
                                if matches { Q::one() } else { Q::zero() }
                            }
                            Port::Slot(k) => written_nums[k]
                                .clone()
                                .ok_or("verified numeric slot missing")?,
                            Port::Stated | Port::LessSlot(_) => {
                                return Ok(Err(Unlowered::WordObservation));
                            }
                        };
                        facts.insert(name.clone(), val);
                    }
                    let outcome = match eval_program_outcome(prog, &facts)? {
                        Ok(o) => place_word(&mut outcomes, o),
                        Err(why) => return Ok(Err(why)),
                    };
                    row.push(outcome);
                }
                if group.programs.len() > 1 {
                    let paid = row.split_off(start);
                    if seen.insert(paid.clone()) {
                        options.push(paid);
                    }
                }
            }
            if group.programs.len() != 1 {
                let Some(first) = options.first() else {
                    continue;
                };
                row.extend_from_slice(first);
                if options.len() > 1 {
                    choices.push((start..row.len(), options, 0));
                }
            }
        }
        'product: loop {
            if !found.contains(&row) {
                if found.len() >= MAX_CARTESIAN_ROWS {
                    return Ok(Err(Unlowered::NotPiecewise(
                        "cartesian product of uncollapsed constructions".into(),
                    )));
                }
                found.insert(row.clone());
                let mut offset = 0;
                let mut realized = Vec::with_capacity(groups.len());
                for group in &groups {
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

    Ok(Ok(Allowed::Rows(
        rows.into_iter()
            .map(|r| positions.iter().map(|&(g, m)| r[g][m].clone()).collect())
            .collect(),
    )))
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

fn wall_input_index(key: &str) -> Option<usize> {
    let bytes = key.as_bytes();
    let (first, tail) = bytes.split_first()?;
    if *first != b'x' || tail.is_empty() {
        return None;
    }
    // classified(wire_fact): base-10 positional radix for coordinate index `x{i}`
    const RADIX: usize = 10;
    let mut idx: usize = 0;
    for &b in tail {
        if !b.is_ascii_digit() {
            return None;
        }
        idx = idx.checked_mul(RADIX)?.checked_add(usize::from(b - b'0'))?;
    }
    Some(idx)
}

struct WallInputs<'a>(&'a [&'a Q]);

impl exact::amount::Inputs<String> for WallInputs<'_> {
    fn value(&self, key: &String) -> Q {
        if let Some(idx) = wall_input_index(key) {
            if let Some(q) = self.0.get(idx) {
                return (*q).clone();
            }
        }
        Q::zero()
    }
}

/// Evaluate a [`LoweredWall`] coordinate predicate (`x0`, `x1`, ...) in exact rational arithmetic.
/// A wall admits the point iff its predicate evaluates strictly positive (`> 0`).
pub fn eval_wall_predicate(predicate: &ValueExpr, values: &[&Q]) -> bool {
    let env = WallInputs(values);
    predicate.eval(&env).is_positive()
}

fn wall_unary_knots(predicates: &[ValueExpr]) -> Vec<Q> {
    let mut knots = Vec::new();
    for pred in predicates {
        let pieces = cells::Cells::of(&[pred], "x0");
        knots.extend(pieces.knots().iter().cloned());
    }
    knots
}

pub fn joint_rows(groups: &[Group<'_>]) -> Result<Result<Vec<GroupRow>, Unlowered>, String> {
    joint_rows_on(groups, None, &[])
}

/// Per-member rounding on a class sharing one certified pre-rounding underlying statistic:
/// every member's fixing must carry a certified basis and share the exact same series and
/// pre-rounding operators, and at least one member must declare a rounding operator.
type MemberRounding = (String, Option<view::terms::FixingRounding>);
type SharedRoundings = Vec<MemberRounding>;
type RoundedChoice = (Q, Option<(usize, Q)>);

fn shared_roundings(claims: &[LoweredClaim], members: &[usize]) -> Option<SharedRoundings> {
    let mut base: Option<(&view::terms::PublishedSeries, Vec<view::terms::Operator>)> = None;
    let mut out = Vec::with_capacity(members.len());
    let mut any_rounded = false;
    for &i in members {
        let claim = claims.get(i)?;
        let term = claim
            .observation_term
            .as_ref()
            .filter(|t| t.basis.as_ref().is_some_and(WallAuthority::certified))?;
        let Ok((raw_ops, rounding)) = view::terms::FixingRounding::split_fixing(&term.fixing) else {
            return None;
        };
        match &base {
            None => base = Some((&term.fixing.series, raw_ops)),
            Some((series, ops)) => {
                if *series != &term.fixing.series || *ops != raw_ops {
                    return None;
                }
            }
        }
        if rounding.is_some() {
            any_rounded = true;
        }
        out.push((claim.claim.registry.clone(), rounding));
    }
    any_rounded.then_some(out)
}

fn order_q(a: &Q, b: &Q) -> std::cmp::Ordering {
    match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

fn raw_worlds_for(raw_knots: &[Q], all_flat: bool) -> Vec<Q> {
    let mut out = Vec::new();
    if raw_knots.is_empty() {
        out.push(Q::zero());
        if !all_flat {
            out.push(Q::one());
        }
        return out;
    }
    // classified(wire_fact): two distinct points determine any affine segment on a tail.
    let two = Q::from_u64(2);
    // classified(wire_fact): exact midpoint and trisection divisors for interior probes.
    let half = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).expect("2 != 0"));
    // classified(wire_fact): trisection divisor for non-constant interval probes.
    let third = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(3).expect("3 != 0"));
    if !all_flat {
        out.push(raw_knots[0].sub(&two));
    }
    out.push(raw_knots[0].sub(&Q::one()));
    for (i, k) in raw_knots.iter().enumerate() {
        out.push(k.clone());
        match raw_knots.get(i + 1) {
            Some(next) => {
                if all_flat {
                    out.push(k.add(next).mul(&half));
                } else {
                    let delta = next.sub(k).mul(&third);
                    out.push(k.add(&delta));
                    out.push(next.sub(&delta));
                }
            }
            None => {
                out.push(k.add(&Q::one()));
                if !all_flat {
                    out.push(k.add(&two));
                }
            }
        }
    }
    out
}

fn joint_rows_on(
    groups: &[Group<'_>],
    roundings: Option<&[Vec<MemberRounding>]>,
    unary_walls: &[ValueExpr],
) -> Result<Result<Vec<GroupRow>, Unlowered>, String> {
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
    let width = groups.iter().map(|group| group.members.len()).sum();
    let mut found = BTreeSet::new();
    let mut rows = Vec::new();
    let mut row = Vec::with_capacity(width);
    // Fast exact path for piecewise-constant (step/binary/bracket) programs: evaluate each
    // `(group, program, member)` once on its own cells, simplify redundant knots, and deduplicate
    // functionally identical candidate programs per group before sweeping the sorted world axis.
    let all_step = !stated.is_empty()
        && bound
            .iter()
            .all(|programs| programs.iter().all(|members| members.iter().all(|(_, pieces)| pieces.all_constant())));
    if all_step {
        use std::cmp::Ordering;
        #[derive(Clone, PartialEq, Eq)]
        struct StepFunc {
            knots: Vec<Q>,
            knot_out: Vec<usize>,
            int_out: Vec<usize>,
        }
        impl PartialOrd for StepFunc {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for StepFunc {
            fn cmp(&self, other: &Self) -> Ordering {
                self.knot_out
                    .cmp(&other.knot_out)
                    .then_with(|| self.int_out.cmp(&other.int_out))
                    .then_with(|| self.knots.len().cmp(&other.knots.len()))
                    .then_with(|| {
                        for (a, b) in self.knots.iter().zip(other.knots.iter()) {
                            let c = order_q(a, b);
                            if c != Ordering::Equal {
                                return c;
                            }
                        }
                        Ordering::Equal
                    })
            }
        }
        impl StepFunc {
            fn eval_at(&self, x: &Q) -> usize {
                match self.knots.binary_search_by(|k| order_q(k, x)) {
                    Ok(i) => self.knot_out[i],
                    Err(i) => self.int_out[i],
                }
            }
            fn eval_monotone(&self, x: &Q, cursor: &mut usize) -> usize {
                while *cursor < self.knots.len() {
                    match order_q(&self.knots[*cursor], x) {
                        Ordering::Less => *cursor += 1,
                        Ordering::Equal => return self.knot_out[*cursor],
                        Ordering::Greater => return self.int_out[*cursor],
                    }
                }
                self.int_out[self.knots.len()]
            }
        }
        // classified(wire_fact): midpoint arithmetic divisor 2
        const TWO: u64 = 2;
        let two_pos = exact::num::PosQ::whole(
            exact::num::PosMag::from_u64(TWO).expect("two is positive"),
        );
        let mut deduped: Vec<Vec<Vec<StepFunc>>> = Vec::with_capacity(bound.len());
        for programs in &bound {
            let mut unique_programs: Vec<Vec<StepFunc>> = Vec::new();
            let mut seen_funcs: BTreeSet<Vec<StepFunc>> = BTreeSet::new();
            for members in programs {
                let mut funcs = Vec::with_capacity(members.len());
                for (b, pieces) in members {
                    let ks = pieces.knots();
                    let mut knot_out = Vec::with_capacity(ks.len());
                    for k in ks {
                        match pay(b, k)? {
                            Ok(o) => knot_out.push(place(&mut outcomes, o)),
                            Err(why) => return Ok(Err(why)),
                        }
                    }
                    let mut int_out = Vec::with_capacity(ks.len() + 1);
                    if ks.is_empty() {
                        match pay(b, &Q::zero())? {
                            Ok(o) => int_out.push(place(&mut outcomes, o)),
                            Err(why) => return Ok(Err(why)),
                        }
                    } else {
                        let lo = ks[0].sub(&Q::one());
                        match pay(b, &lo)? {
                            Ok(o) => int_out.push(place(&mut outcomes, o)),
                            Err(why) => return Ok(Err(why)),
                        }
                        for pair in ks.windows(2) {
                            let mid = pair[0].add(&pair[1]).over(
                                exact::num::Sign::Pos,
                                &two_pos,
                            );
                            match pay(b, &mid)? {
                                Ok(o) => int_out.push(place(&mut outcomes, o)),
                                Err(why) => return Ok(Err(why)),
                            }
                        }
                        let hi = ks[ks.len() - 1].add(&Q::one());
                        match pay(b, &hi)? {
                            Ok(o) => int_out.push(place(&mut outcomes, o)),
                            Err(why) => return Ok(Err(why)),
                        }
                    }
                    // Drop knots where left interval, knot, and right interval all pay identically.
                    let mut clean_knots = Vec::with_capacity(ks.len());
                    let mut clean_kout = Vec::with_capacity(ks.len());
                    let mut clean_iout = Vec::with_capacity(ks.len() + 1);
                    clean_iout.push(int_out[0]);
                    for i in 0..ks.len() {
                        let left = clean_iout[clean_iout.len() - 1];
                        if left == knot_out[i] && knot_out[i] == int_out[i + 1] {
                            continue;
                        }
                        clean_knots.push(ks[i].clone());
                        clean_kout.push(knot_out[i]);
                        clean_iout.push(int_out[i + 1]);
                    }
                    funcs.push(StepFunc {
                        knots: clean_knots,
                        knot_out: clean_kout,
                        int_out: clean_iout,
                    });
                }
                if seen_funcs.insert(funcs.clone()) {
                    unique_programs.push(funcs);
                }
            }
            deduped.push(unique_programs);
        }

        let mut push_step_world = |eval_member: &mut dyn FnMut(usize, usize, usize, &StepFunc) -> usize| -> Option<Unlowered> {
            row.clear();
            let mut choices = Vec::new();
            for (g, programs) in deduped.iter().enumerate() {
                if programs.is_empty() {
                    return None;
                }
                let start = row.len();
                if programs.len() == 1 {
                    for (m, func) in programs[0].iter().enumerate() {
                        row.push(eval_member(g, 0, m, func));
                    }
                    continue;
                }
                let mut options: Vec<Vec<usize>> = Vec::new();
                let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
                for (p, members) in programs.iter().enumerate() {
                    for (m, func) in members.iter().enumerate() {
                        row.push(eval_member(g, p, m, func));
                    }
                    let paid = row.split_off(start);
                    if seen.insert(paid.clone()) {
                        options.push(paid);
                    }
                }
                let first = options.first()?;
                row.extend_from_slice(first);
                if options.len() > 1 {
                    choices.push((start..row.len(), options, 0));
                }
            }
            'product: loop {
                if !found.contains(&row) {
                    if found.len() >= MAX_CARTESIAN_ROWS {
                        return Some(Unlowered::NotPiecewise(
                            "cartesian product of uncollapsed constructions".into(),
                        ));
                    }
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
            None
        };

        let extra_wall_knots = wall_unary_knots(unary_walls);
        let wall_allows = |x: &Q| unary_walls.iter().all(|w| eval_wall_predicate(w, &[x]));

        match roundings {
            None => {
                let mut all_knots: Vec<Q> = extra_wall_knots;
                for programs in &deduped {
                    for members in programs {
                        for func in members {
                            all_knots.extend(func.knots.iter().cloned());
                        }
                    }
                }
                all_knots.sort_by(order_q);
                all_knots.dedup();
                let sweep_worlds = raw_worlds_for(&all_knots, true);
                let mut cursors: Vec<Vec<Vec<usize>>> = deduped
                    .iter()
                    .map(|ps| ps.iter().map(|ms| vec![0usize; ms.len()]).collect())
                    .collect();
                for x in &sweep_worlds {
                    if !wall_allows(x) {
                        continue;
                    }
                    if let Some(why) = push_step_world(&mut |g, p, m, func| {
                        func.eval_monotone(x, &mut cursors[g][p][m])
                    }) {
                        return Ok(Err(why));
                    }
                }
            }
            Some(per_group) => {
                let mut raw_knots = extra_wall_knots;
                for (g, programs) in deduped.iter().enumerate() {
                    for members in programs {
                        for (m, func) in members.iter().enumerate() {
                            let round = per_group[g][m].1;
                            for k in &func.knots {
                                match round {
                                    Some(r) => {
                                        let (first, second) = r.pullback_knots(k);
                                        raw_knots.push(first);
                                        if let Some(s) = second {
                                            raw_knots.push(s);
                                        }
                                    }
                                    None => raw_knots.push(k.clone()),
                                }
                            }
                        }
                    }
                }
                raw_knots.sort_by(order_q);
                raw_knots.dedup();
                let raw_worlds = raw_worlds_for(&raw_knots, true);
                for x in &raw_worlds {
                    if !wall_allows(x) {
                        continue;
                    }
                    let mut ties: Vec<(&str, u32)> = Vec::new();
                    let applied: Vec<Vec<RoundedChoice>> = per_group
                        .iter()
                        .map(|gm| {
                            gm.iter()
                                .map(|(origin, round)| match round {
                                    None => (x.clone(), None),
                                    Some(r) => {
                                        let (low, high) = r.apply(x);
                                        match high {
                                            None => (low, None),
                                            Some(hi) => {
                                                let key = (origin.as_str(), r.places);
                                                let bit = match ties.iter().position(|t| *t == key) {
                                                    Some(idx) => idx,
                                                    None => {
                                                        ties.push(key);
                                                        ties.len() - 1
                                                    }
                                                };
                                                (low, Some((bit, hi)))
                                            }
                                        }
                                    }
                                })
                                .collect()
                        })
                        .collect();
                    // classified(measured_machine): bound simultaneous distinct Nearest tie keys.
                    if ties.len() > 16 {
                        return Err("too many simultaneous rounding ties at one raw world".into());
                    }
                    let masks = 1usize << ties.len();
                    for mask in 0..masks {
                        if let Some(why) = push_step_world(&mut |g, _p, m, func| {
                            let val = match &applied[g][m] {
                                (low, None) => low,
                                (low, Some((bit, high))) => {
                                    if (mask & (1usize << bit)) != 0 { high } else { low }
                                }
                            };
                            func.eval_at(val)
                        }) {
                            return Ok(Err(why));
                        }
                    }
                }
            }
        }
        return Ok(Ok(rows));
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

    enum WorldValues<'w> {
        Shared(&'w Q),
        PerMember(&'w [Vec<RoundedChoice>], usize),
    }

    let mut eval_world = |values: WorldValues<'_>| -> Result<Option<Unlowered>, String> {
        row.clear();
        let mut choices = Vec::new();
        for (g, programs) in bound.iter().enumerate() {
            let mut options: Vec<Vec<usize>> = Vec::new();
            let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
            let start = row.len();
            for (p, members) in programs.iter().enumerate() {
                for (m, (b, pieces)) in members.iter().enumerate() {
                    let x = match values {
                        WorldValues::Shared(x) => x,
                        WorldValues::PerMember(applied, mask) => match &applied[g][m] {
                            (low, None) => low,
                            (low, Some((bit, high))) => {
                                if (mask & (1usize << bit)) != 0 { high } else { low }
                            }
                        },
                    };
                    let inside = match pieces.place(x) {
                        cells::Place::Inside(i) if pieces.constant(i) => Some(i),
                        cells::Place::Inside(_) | cells::Place::Knot(_) => None,
                    };
                    let known = inside.and_then(|i| paid_inside[g][p][m].get(i).copied().flatten());
                    let at = match known {
                        Some(at) => at,
                        None => {
                            let at = match pay(b, x)? {
                                Ok(o) => place(&mut outcomes, o),
                                Err(why) => return Ok(Some(why)),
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
                let Some(first) = options.first() else { return Ok(None) };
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
                if found.len() >= MAX_CARTESIAN_ROWS {
                    return Ok(Some(Unlowered::NotPiecewise(
                        "cartesian product of uncollapsed constructions".into(),
                    )));
                }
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
        Ok(None)
    };

    let extra_wall_knots = wall_unary_knots(unary_walls);
    let wall_allows = |x: &Q| unary_walls.iter().all(|w| eval_wall_predicate(w, &[x]));

    match roundings {
        None => {
            let worlds = match cells::worlds(&statements, &stated, &Bindings::new()) {
                Ok(w) => w,
                Err(why) => return Ok(Err(Unlowered::NotPiecewise(why))),
            };
            if unary_walls.is_empty() {
                for (x, _) in &worlds {
                    if let Some(why) = eval_world(WorldValues::Shared(x))? {
                        return Ok(Err(why));
                    }
                }
            } else {
                let mut merged_knots: Vec<Q> = extra_wall_knots;
                for programs in &bound {
                    for members in programs {
                        for (_, pieces) in members {
                            merged_knots.extend(pieces.knots().iter().cloned());
                        }
                    }
                }
                merged_knots.sort_by(order_q);
                merged_knots.dedup();
                let mut all_points: Vec<Q> = worlds.into_iter().map(|(x, _)| x).collect();
                all_points.extend(raw_worlds_for(&merged_knots, false));
                all_points.sort_by(order_q);
                all_points.dedup();
                for x in &all_points {
                    if !wall_allows(x) {
                        continue;
                    }
                    if let Some(why) = eval_world(WorldValues::Shared(x))? {
                        return Ok(Err(why));
                    }
                }
            }
        }
        Some(per_group) => {
            // Pull every member's knots back through its own rounding rule onto the shared raw
            // underlying axis, then evaluate each raw knot and interval under every admissible
            // tie assignment of any unspecified-tie (`Nearest`) venue.
            let mut raw_knots = extra_wall_knots;
            let mut all_flat = true;
            for (g, programs) in bound.iter().enumerate() {
                for members in programs {
                    for (m, (_, pieces)) in members.iter().enumerate() {
                        if !pieces.all_constant() {
                            all_flat = false;
                        }
                        let round = per_group[g][m].1;
                        for k in pieces.knots() {
                            match round {
                                Some(r) => {
                                    let (first, second) = r.pullback_knots(k);
                                    raw_knots.push(first);
                                    if let Some(s) = second {
                                        raw_knots.push(s);
                                    }
                                }
                                None => raw_knots.push(k.clone()),
                            }
                        }
                    }
                }
            }
            raw_knots.sort_by(order_q);
            raw_knots.dedup();
            let raw_worlds = raw_worlds_for(&raw_knots, all_flat);
            for x in &raw_worlds {
                if !wall_allows(x) {
                    continue;
                }
                let mut ties: Vec<(&str, u32)> = Vec::new();
                let applied: Vec<Vec<RoundedChoice>> = per_group
                    .iter()
                    .map(|gm| {
                        gm.iter()
                            .map(|(origin, round)| match round {
                                None => (x.clone(), None),
                                Some(r) => {
                                    let (low, high) = r.apply(x);
                                    match high {
                                        None => (low, None),
                                        Some(hi) => {
                                            let key = (origin.as_str(), r.places);
                                            let bit = match ties.iter().position(|t| *t == key) {
                                                Some(idx) => idx,
                                                None => {
                                                    ties.push(key);
                                                    ties.len() - 1
                                                }
                                            };
                                            (low, Some((bit, hi)))
                                        }
                                    }
                                }
                            })
                            .collect()
                    })
                    .collect();
                // classified(measured_machine): bound simultaneous distinct Nearest tie keys.
                if ties.len() > 16 {
                    return Err("too many simultaneous rounding ties at one raw world".into());
                }
                let masks = 1usize << ties.len();
                for mask in 0..masks {
                    if let Some(why) = eval_world(WorldValues::PerMember(&applied, mask))? {
                        return Ok(Err(why));
                    }
                }
            }
        }
    }
    Ok(Ok(rows))
}

/// Where an edge lives: its clause and its id.
type EdgeKey = (ClauseId, String);
type ClauseBatch = Vec<(ClauseId, Vec<HyperEdge>)>;

/// Cumulative counts by kind of object. New objects require computation but
/// invalidate no predecessor. Unchanged includes both reuse and equal results.
#[derive(Clone, Copy, Default)]
pub(super) struct Work {
    pub visited: usize,
    pub invalidated: usize,
    pub recomputed: usize,
    pub unchanged: usize,
    pub reused: usize,
}

impl Work {
    pub fn report(self) -> serde_json::Value {
        serde_json::json!({
            "visited": self.visited, "invalidated": self.invalidated,
            "recomputed": self.recomputed, "unchanged": self.unchanged, "reused": self.reused,
        })
    }
}

/// Provenance-stratified, incrementally maintained Credal E-Graph (`O(|ΔD|)`).
///
/// Beside the clauses it keeps, for every coordinate span, the edges that touch it, and the
/// certified and complete coordinate partitions. Joins maintain provenance counts at each root.
/// Only removing a unification requires rebuilding the class that may have split.
#[derive(Clone, Default)]
pub struct CredalEGraph {
    pub(super) clause_work: Work,
    pub(super) factor_work: std::cell::Cell<Work>,
    clauses: BTreeMap<ClauseId, Vec<HyperEdge>>,
    touching: BTreeMap<CoordSpan, BTreeSet<EdgeKey>>,
    /// The classes certified unifications form, each counting the certified unifications inside
    /// it and the certified edges reading it.
    venue: CoordClasses,
    /// The components every unification forms, each counting every unification inside it and
    /// the uncertified edges reading it.
    joined: CoordClasses,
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
    /// Since the last take: the spans the changed edges touch, each standing for its whole
    /// component as it stands at the take. A component only grows by a change touching it, and
    /// what a split leaves is in `changed_spans`, so these name exactly the spans of every
    /// component a change touched, before and after.
    changed_seeds: BTreeSet<CoordSpan>,
    /// Whether anyone takes the changes: recorded only from the first take on, so a graph whose
    /// changes nobody takes keeps no second copy of what they touched.
    pub(super) tracking: bool,
}

/// Factor membership and order determine where to look. A different
/// authority or clause revision alone does not change the feasible rows.
type RowsKey = Vec<(ClauseId, ClaimKey, String)>;
type FactorRows = BTreeMap<RowsKey, std::sync::Arc<CertifiedRows>>;

struct CertifiedRows {
    inputs: Vec<RowInput>,
    /// Each member's rounding rule on the shared certified pre-rounding statistic, if any.
    roundings: Option<SharedRoundings>,
    /// Unary `SemanticWall` predicates applied to this coordinate class when lowering `result`.
    unary_walls: Vec<ValueExpr>,
    result: Result<Allowed, Unlowered>,
}

// Exactly the dependencies of factor_over. Recheck bindings even when
// the reading clause is unchanged: a separate clause can state a slot.
struct RowInput {
    revision: u64,
    fixed: Bindings,
    words: BTreeMap<usize, std::sync::Arc<str>>,
    slots: usize,
    construction: Option<String>,
    programs: Vec<Program>,
}

fn row_programs(claim: &LoweredClaim) -> &[Program] {
    match (&claim.construction, &claim.reading) {
        (None, LoweredReading::Collapsed { program }) => std::slice::from_ref(program),
        _ => &claim.programs,
    }
}

impl RowInput {
    fn matches(
        &self,
        claim: &LoweredClaim,
        words: &BTreeMap<usize, std::sync::Arc<str>>,
        revision: u64,
    ) -> bool {
        self.fixed == claim.fixed
            && self.words == *words
            && (self.revision == revision
                || (self.slots == claim.slots
                    && self.construction == claim.construction
                    && self.programs == row_programs(claim)))
    }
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
        HyperEdgeKind::FactualWord { coord, word } => {
            h.update(b"s");
            update_span_hash(h, coord);
            hash_str(h, word);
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
            for alt in alternatives.iter() {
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

/// Whether an edge's authority is certified: a certified unification forms the venue classes as
/// well as the components, and a certified unification or wall reads the venue classes. Every
/// other edge that reads classes reads the components every unification forms.
fn certified_authority(edge: &HyperEdge) -> bool {
    match &edge.kind {
        HyperEdgeKind::CoordinateUnify { authority, .. }
        | HyperEdgeKind::SemanticWall { authority, .. } => authority.certified(),
        HyperEdgeKind::FactualObservation { .. }
        | HyperEdgeKind::FactualWord { .. }
        | HyperEdgeKind::NormativeBranch { .. }
        | HyperEdgeKind::NormativeReading { .. }
        | HyperEdgeKind::ResolutionFactor { .. } => false,
    }
}

/// Whether `edges`, ordered by id, hold `edge` exactly.
fn holds(edges: &[HyperEdge], edge: &HyperEdge) -> bool {
    match edges.binary_search_by(|e| e.id.cmp(&edge.id)) {
        Ok(at) => edges[at] == *edge,
        Err(_) => false,
    }
}

/// The edge a key names, among `clauses`.
fn edge_in<'a>(clauses: &'a BTreeMap<ClauseId, Vec<HyperEdge>>, key: &EdgeKey) -> Option<&'a HyperEdge> {
    let edges = clauses.get(&key.0)?;
    match edges.binary_search_by(|edge| edge.id.cmp(&key.1)) {
        Ok(at) => edges.get(at),
        Err(_) => None,
    }
}

/// Count an edge into the classes (`add`) or out of them. A unification is counted in the
/// component it forms and, certified, in the venue class it forms; an edge reading classes is
/// counted once per coordinate in the classes it reads. A unification counted out may have
/// disconnected its class: a span of it is named in `split`, with whether the class is the
/// venue's.
fn count(
    joined: &mut CoordClasses,
    venue: &mut CoordClasses,
    edge: &HyperEdge,
    add: bool,
    split: &mut Vec<(bool, CoordSpan)>,
) {
    let certified = certified_authority(edge);
    let rank = rank(edge.stratum);
    let mut coords = edge.touched_coords();
    coords.sort();
    coords.dedup();
    if add {
        for c in &coords {
            joined.node_of(c);
            venue.node_of(c);
        }
    }
    if let HyperEdgeKind::CoordinateUnify { left, right, .. } = &edge.kind {
        for (of, classes) in [(false, &mut *joined), (true, &mut *venue)] {
            if of && !certified {
                continue;
            }
            if add {
                let (a, b) = (classes.node_of(left), classes.node_of(right));
                let root = classes.join(a, b);
                classes.unified[root][rank] += 1;
            } else if let Some(root) = classes.root_of(left) {
                classes.unified[root][rank] -= 1;
                split.push((of, left.clone()));
            }
        }
    }
    if edge.reads_classes() {
        let classes = if certified { venue } else { joined };
        for c in coords {
            if let Some(root) = classes.root_of(c) {
                if add {
                    classes.readers[root][rank] += 1;
                } else {
                    classes.readers[root][rank] -= 1;
                }
            }
        }
    }
}

impl CredalEGraph {
    fn edge(&self, key: &EdgeKey) -> Option<&HyperEdge> {
        edge_in(&self.clauses, key)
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
            | HyperEdgeKind::FactualWord { .. }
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

    /// Number of active clauses currently held in the hypergraph.
    pub fn clause_count(&self) -> usize {
        self.clauses.len()
    }

    /// Apply an exact DBSP clause delta: retract any previous hyperedges emitted by `clause`
    /// and insert `edges` (empty `edges` cleanly retracts the clause). Only the classes of the
    /// spans the old and new edges touch are read and changed. Fails closed, leaving the graph
    /// exactly as it was, on any edge that is malformed or that would depend on a stratum above
    /// its own.
    pub fn apply_clause_delta(
        &mut self,
        clause: ClauseId,
        edges: Vec<HyperEdge>,
    ) -> Result<(), String> {
        self.apply_clause_deltas(vec![(clause, edges)])
    }

    /// Replace the edges of several clauses at once: the graph after is the graph each delta
    /// applied in turn would leave. A clause stated twice, or any violation, refuses them all
    /// and leaves the graph as it was. A clause restated with the edges it has is no delta.
    ///
    /// What it costs is the size of the delta: an edge that enters joins and counts the classes
    /// it touches, one that leaves counts out of them, and one kept as it was retains its index entries. Only
    /// a unification that leaves reads the class it formed, to split it. Whether any edge now
    /// depends on a stratum above its own is read from the counts of the classes the delta
    /// touched: those are the only classes it changed, and every other class was clean before.
    pub fn apply_clause_deltas(
        &mut self,
        deltas: Vec<(ClauseId, Vec<HyperEdge>)>,
    ) -> Result<(), String> {
        // The clauses whose edges change, each with its new edges: compared where they stand, not
        // copied out to compare.
        let mut changed: Vec<(ClauseId, Vec<HyperEdge>)> = Vec::new();
        let mut stated = BTreeSet::new();
        let mut work = self.clause_work;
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
            work.visited += 1;
            work.recomputed += 1;
            if same {
                work.unchanged += 1;
            } else {
                work.invalidated += usize::from(self.clauses.contains_key(&clause));
                changed.push((clause, edges));
            }
        }
        if changed.is_empty() {
            self.clause_work = work;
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
        let (previous, split) = self.exchange(changed);
        let violated = seeds.iter().any(|span| {
            [&self.joined, &self.venue]
                .into_iter()
                .any(|classes| classes.node.get(span).is_some_and(|&at| classes.violated(classes.root(at))))
        });
        if violated {
            // Describe the violation before restoring the old clauses.
            let why = match self.first_violation(&seeds) {
                Some(why) => why,
                None => "provenance non-interference violation: a class's counts hold a unification above a stratum reading it, but no offending reader was indexed".into(),
            };
            self.exchange(previous);
            return Err(why);
        }
        self.clause_work = work;
        // Publish revision keys only after the entire batch passes. A rejected
        // replacement must leave existing cached factor rows addressable.
        for (clause, _) in previous {
            self.revision += 1;
            if self.clauses.contains_key(&clause) {
                self.revisions.insert(clause.clone(), self.revision);
            } else {
                self.revisions.remove(&clause);
            }
            if self.tracking {
                self.changed_clauses.insert(clause);
            }
        }
        if self.tracking {
            self.changed_seeds.extend(seeds);
            self.changed_spans.extend(split);
        }
        Ok(())
    }

    /// Replace each clause's edges with the ones given, counting the edges that leave out of the
    /// classes and those that enter into them; an edge kept as it was is not counted again.
    /// Returns each clause's previous edges, and every span of each class a leaving unification
    /// split.
    fn exchange(&mut self, changes: ClauseBatch) -> (ClauseBatch, Vec<CoordSpan>) {
        let mut split = Vec::new();
        let mut fresh = BTreeSet::new();
        let mut left = BTreeSet::new();
        let mut previous = Vec::with_capacity(changes.len());
        for (clause, edges) in changes {
            let current = self.clauses.entry(clause.clone()).or_default();
            let old = std::mem::replace(current, edges);
            for edge in &old {
                if holds(current, edge) {
                    continue;
                }
                let key = (clause.clone(), edge.id.clone());
                for span in edge.touched_coords() {
                    left.insert(span.clone());
                    if let Some(keys) = self.touching.get_mut(span) {
                        keys.remove(&key);
                        if keys.is_empty() {
                            self.touching.remove(span);
                        }
                    }
                }
                count(&mut self.joined, &mut self.venue, edge, false, &mut split);
            }
            for edge in current.iter() {
                if holds(&old, edge) {
                    continue;
                }
                let key = (clause.clone(), edge.id.clone());
                for span in edge.touched_coords() {
                    self.touching.entry(span.clone()).or_default().insert(key.clone());
                }
                fresh.insert(key);
            }
            if current.is_empty() {
                self.clauses.remove(&clause);
            }
            previous.push((clause, old));
        }
        let held = self.split(&split, &fresh);
        let CredalEGraph {
            clauses,
            touching,
            joined,
            venue,
            ..
        } = self;
        for key in &fresh {
            if let Some(edge) = edge_in(clauses, key) {
                count(joined, venue, edge, true, &mut split);
            }
        }
        // A span whose every edge left stands alone, counting nothing: it is no longer a span of
        // the graph.
        for span in &left {
            if !touching.contains_key(span) {
                joined.forget(span);
                venue.forget(span);
            }
        }
        (previous, held)
    }

    /// Split each class a leaving unification may have disconnected: every member stands alone
    /// again, a member no edge touches any more is no longer registered, and the rest are joined
    /// and counted again by the edges that touch them now, less the `fresh` ones, counted after.
    /// Returns every span the split classes held.
    fn split(&mut self, split: &[(bool, CoordSpan)], fresh: &BTreeSet<EdgeKey>) -> Vec<CoordSpan> {
        let mut held = Vec::new();
        let CredalEGraph {
            clauses,
            touching,
            joined,
            venue,
            ..
        } = self;
        for (certified, classes) in [(false, joined), (true, venue)] {
            let mut roots = BTreeSet::new();
            for (of, span) in split {
                if *of == certified {
                    if let Some(root) = classes.root_of(span) {
                        roots.insert(root);
                    }
                }
            }
            if roots.is_empty() {
                continue;
            }
            let mut members = Vec::new();
            for root in roots {
                members.extend(classes.members(root));
            }
            for &at in &members {
                classes.reset(at);
            }
            let spans: Vec<CoordSpan> = members.iter().map(|&at| classes.span[at].clone()).collect();
            for span in &spans {
                let Some(keys) = touching.get(span) else {
                    classes.forget(span);
                    continue;
                };
                for key in keys {
                    if fresh.contains(key) {
                        continue;
                    }
                    let Some(edge) = edge_in(clauses, key) else {
                        continue;
                    };
                    let of_venue = certified_authority(edge);
                    let rank = rank(edge.stratum);
                    if let HyperEdgeKind::CoordinateUnify { left, right, .. } = &edge.kind {
                        // Counted once, from its left span; both lay in the class it is split from.
                        if (!certified || of_venue) && left == span {
                            let (a, b) = (classes.node_of(left), classes.node_of(right));
                            let root = classes.join(a, b);
                            classes.unified[root][rank] += 1;
                        }
                    }
                    if edge.reads_classes() && of_venue == certified {
                        if let Some(root) = classes.root_of(span) {
                            classes.readers[root][rank] += 1;
                        }
                    }
                }
            }
            held.extend(spans);
        }
        held
    }

    /// Name the first offending reader in key order. Only a strict increase
    /// matters, so a unification cannot witness its own violation.
    fn first_violation(&self, seeds: &BTreeSet<CoordSpan>) -> Option<String> {
        let mut affected: BTreeSet<&EdgeKey> = BTreeSet::new();
        for classes in [&self.joined, &self.venue] {
            let roots: BTreeSet<_> = seeds.iter()
                .filter_map(|s| classes.node.get(s).map(|&at| classes.root(at)))
                .filter(|&root| classes.violated(root))
                .collect();
            for root in roots {
                for at in classes.members(root) {
                    if let Some(keys) = self.touching.get(&classes.span[at]) {
                        affected.extend(keys);
                    }
                }
            }
        }
        for key in affected {
            let edge = self.edge(key)?;
            if !edge.reads_classes() {
                continue;
            }
            let classes = if certified_authority(edge) { &self.venue } else { &self.joined };
            let coords = edge.touched_coords();
            if let Some(dep) = BY_RANK.into_iter().find(|&stratum| {
                stratum > edge.stratum && coords.iter().any(|coord| {
                    classes.node.get(*coord).is_some_and(|&at| {
                        classes.unified[classes.root(at)][rank(stratum)] > 0
                    })
                })
            }) {
                return Some(format!(
                    "provenance non-interference violation on `{}`: stratum {:?} would depend on higher stratum {:?}",
                    edge.id, edge.stratum, dep
                ));
            }
        }
        None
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
            | HyperEdgeKind::FactualWord { .. }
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
        let mut spans = std::mem::take(&mut self.changed_spans);
        let mut roots = BTreeSet::new();
        for seed in std::mem::take(&mut self.changed_seeds) {
            match self.joined.root_of(&seed) {
                Some(root) => {
                    if roots.insert(root) {
                        for at in self.joined.members(root) {
                            spans.insert(self.joined.span[at].clone());
                        }
                    }
                }
                None => {
                    spans.insert(seed);
                }
            }
        }
        for span in spans {
            for (clause, _) in self.touching.get(&span).into_iter().flatten() {
                clauses.insert(clause.clone());
            }
        }
        self.connected(&mut clauses);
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
        self.lower(&[], &Bindings::new(), Some(scope), &|_| None)
    }

    /// [`Self::lower_changed`], each claim stating the fixing `terms` reads for it before its
    /// factors are formed: a class whose claims all pay on one certified rounded fixing admits
    /// only the values that fixing takes.
    pub fn lower_changed_with(
        &self,
        scope: &BTreeSet<ClauseId>,
        terms: &dyn Fn(&ClaimKey) -> Option<crate::semantic::observed::ReadFixing>,
    ) -> Result<LoweredJointRelation, String> {
        self.lower(&[], &Bindings::new(), Some(scope), terms)
    }

    /// [`Self::lower_joint_relation`] with each claim's fixing, as [`Self::lower_changed_with`].
    pub fn lower_joint_relation_with(
        &self,
        terms: &dyn Fn(&ClaimKey) -> Option<crate::semantic::observed::ReadFixing>,
    ) -> Result<LoweredJointRelation, String> {
        self.lower(&[], &Bindings::new(), None, terms)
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
        self.lower(domain, fixed, None, &|_| None)
    }

    fn lower(
        &self,
        domain: &[ValueExpr],
        fixed: &Bindings,
        scope: Option<&BTreeSet<ClauseId>>,
        terms: &dyn Fn(&ClaimKey) -> Option<crate::semantic::observed::ReadFixing>,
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
        let mut written_words: BTreeMap<&CoordSpan, std::sync::Arc<str>> = BTreeMap::new();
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
                    HyperEdgeKind::FactualWord { coord, word } => {
                        if edge.stratum != Stratum::FactualRecord {
                            continue;
                        }
                        if written_words
                            .insert(coord, std::sync::Arc::clone(word))
                            .is_some_and(|prev| prev != *word)
                        {
                            return Err(format!(
                                "the record states two words for one span of `{}`",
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
        let mut claim_words: Vec<BTreeMap<usize, std::sync::Arc<str>>> = Vec::new();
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
                        let mut own_words: BTreeMap<usize, std::sync::Arc<str>> = BTreeMap::new();
                        for (k, span) in coords.iter().skip(1).enumerate() {
                            if let Some(v) = written.get(span) {
                                own.insert(port_name(Port::Slot(k)), (*v).clone());
                            }
                            if let Some(w) = written_words.get(span) {
                                own_words.insert(k, std::sync::Arc::clone(w));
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
                        claim_words.push(own_words);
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
                            depends: Default::default(),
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
                    HyperEdgeKind::CoordinateUnify { .. }
                    | HyperEdgeKind::FactualObservation { .. }
                    | HyperEdgeKind::FactualWord { .. } => {}
                }
            }
        }
        // `Γ`: the claims on each certified observation whose programs are settled: collapsed, or
        // read as their construction's version space, every claim of which pays by one program.
        // A tick-zero reading between programs of other constructions stays out.
        for claim in &mut out.claims {
            claim.observation_term = terms(&claim.claim);
        }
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
        // Collect unary `SemanticWall` predicates per coordinate class (`Γ` vs `K` kept strictly apart).
        let mut certified_unary: BTreeMap<CoordSpan, (Vec<ValueExpr>, Vec<WallAuthority>)> =
            BTreeMap::new();
        for wall in &out.walls {
            if wall.coords.len() == 1 {
                let entry = certified_unary.entry(wall.coords[0].clone()).or_default();
                if !entry.0.contains(&wall.predicate) {
                    entry.0.push(wall.predicate.clone());
                }
                if !entry.1.contains(&wall.authority) {
                    entry.1.push(wall.authority.clone());
                }
            }
        }
        let mut credal_unary: BTreeMap<CoordSpan, (Vec<ValueExpr>, Vec<WallAuthority>)> =
            BTreeMap::new();
        for wall in &out.credal_walls {
            if wall.coords.len() == 1 {
                let entry = credal_unary.entry(wall.coords[0].clone()).or_default();
                if !entry.0.contains(&wall.predicate) {
                    entry.0.push(wall.predicate.clone());
                }
                if !entry.1.contains(&wall.authority) {
                    entry.1.push(wall.authority.clone());
                }
            }
        }
        // Outer domains and bindings are one-off queries, never published.
        let keep = domain.is_empty() && fixed.is_empty();
        let mut kept: BTreeMap<ClauseId, FactorRows> = BTreeMap::new();
        let mut work = self.factor_work.get();
        let mut rows_of = |claims: &[LoweredClaim],
                           members: &[usize],
                           unary_walls: &[ValueExpr]|
         -> Result<Result<Allowed, Unlowered>, String> {
            if !keep {
                return factor_over_with_walls_and_words(claims, &claim_words, members, unary_walls);
            }
            work.visited += 1;
            let mut key = RowsKey::with_capacity(members.len());
            for &i in members {
                let c = claims.get(i).ok_or("a claim index past the claims")?;
                key.push((c.clause.clone(), c.claim.clone(), c.edge.clone()));
            }
            let (owner, _, _) = key.first().ok_or("a factor without claims")?;
            let rows = kept.entry(owner.clone()).or_default();
            let cached = rows.get(&key).cloned().or_else(|| {
                self.lowered_rows.borrow().get(owner).and_then(|bucket| bucket.get(&key)).cloned()
            });
            let roundings = shared_roundings(claims, members);
            if let Some(found) = &cached {
                if found.roundings == roundings
                    && found.unary_walls == unary_walls
                    && found.inputs.iter().zip(members).all(|(input, &i)| {
                        let c = &claims[i];
                        input.matches(c, &claim_words[i], self.revisions[&c.clause])
                    })
                {
                    work.reused += 1;
                    work.unchanged += 1;
                    rows.insert(key, found.clone());
                    return Ok(found.result.clone());
                }
                work.invalidated += 1;
            }
            let result =
                factor_over_with_walls_and_words(claims, &claim_words, members, unary_walls)?;
            work.recomputed += 1;
            work.unchanged += usize::from(cached.is_some_and(|old| old.result == result));
            let inputs = members.iter().map(|&i| {
                let c = &claims[i];
                RowInput {
                    revision: self.revisions[&c.clause],
                    fixed: c.fixed.clone(),
                    words: claim_words[i].clone(),
                    slots: c.slots,
                    construction: c.construction.clone(),
                    programs: row_programs(c).to_vec(),
                }
            }).collect();
            rows.insert(
                key,
                std::sync::Arc::new(CertifiedRows {
                    inputs,
                    roundings,
                    unary_walls: unary_walls.to_vec(),
                    result: result.clone(),
                }),
            );
            Ok(result)
        };
        let mut certified_factors = Vec::new();
        let mut credal_factors = Vec::new();
        for (root, members) in &on {
            if members.len() == 1 {
                // Single-claim certified unary `SemanticWall`s (e.g. venue-declared non-negative
                // underlying domain) lower directly into `out.factors` (`Γ`) whenever they
                // strictly eliminate at least one impossible payout outcome, flowing straight into
                // `WorldDomain::compile` through the single canonical factor path.
                let Some((preds, auths)) = certified_unary.get(root) else {
                    continue;
                };
                let idx = members[0];
                if !out.claims[idx]
                    .basis
                    .as_ref()
                    .is_some_and(WallAuthority::certified)
                {
                    continue;
                }
                let mut wall_auths = bases(members, Vec::new());
                for a in auths {
                    if !wall_auths.contains(a) {
                        wall_auths.push(a.clone());
                    }
                }
                if !wall_auths.iter().all(WallAuthority::certified) {
                    continue;
                }
                if let (Ok(unwalled), Ok(walled)) = (
                    single_claim_wall_outcomes(&out.claims[idx], &[])?,
                    single_claim_wall_outcomes(&out.claims[idx], preds)?,
                ) {
                    if !walled.is_empty() && walled.len() < unwalled.len() {
                        certified_factors.push(JointFactor {
                            declared_by: None,
                            claims: vec![out.claims[idx].claim.clone()],
                            observation: None,
                            allowed: Allowed::Rows(walled.into_iter().map(|o| vec![o]).collect()),
                            authorities: wall_auths,
                        });
                    }
                }
                continue;
            }
            // classified(wire_fact): a joint factor couples two claims at least
            if members.len() < 2 {
                continue;
            }
            let mut formed_by = match formed.get(root) {
                Some(a) => a.clone(),
                // Claims whose texts are one verbatim span read one observation by that text.
                None => vec![WallAuthority::Compiled {
                    compiler: VERBATIM.into(),
                    evidence: vec![String::from(&root.layer)],
                }],
            };
            let cert_preds: &[ValueExpr] = match certified_unary.get(root) {
                Some((preds, auths)) => {
                    for a in auths {
                        if !formed_by.contains(a) {
                            formed_by.push(a.clone());
                        }
                    }
                    preds.as_slice()
                }
                None => &[],
            };
            // The members whose own programs are certified: on a class certified unifications
            // formed, they admit their rows in `Γ` whatever the others' programs rest on.
            let certain: Vec<usize> = members.iter().copied()
                .filter(|&i| out.claims[i].basis.as_ref().is_some_and(WallAuthority::certified))
                .collect();
            // classified(wire_fact): a joint factor couples at least two claims.
            let has_pair = certain.len() >= 2;
            let sub = formed_by.iter().all(WallAuthority::certified)
                && has_pair
                && certain.len() < members.len();
            let authorities = bases(members, formed_by.clone());
            let mut base_allowed: Option<Allowed> = None;
            match rows_of(&out.claims, members, cert_preds)? {
                Ok(allowed) => {
                    base_allowed = Some(allowed.clone());
                    let factor = JointFactor {
                        declared_by: None,
                        claims: members.iter().map(|&i| out.claims[i].claim.clone()).collect(),
                        observation: Some(root.clone()),
                        allowed,
                        authorities: authorities.clone(),
                    };
                    if factor.authorities.iter().all(WallAuthority::certified) {
                        certified_factors.push(factor);
                    } else {
                        credal_factors.push(factor);
                    }
                }
                Err(why) => {
                    let is_overflow = matches!(&why, Unlowered::NotPiecewise(_));
                    out.unlowered.push((root.clone(), why));
                    if is_overflow {
                        // Uncollapsed competing constructions can trigger a flat Cartesian
                        // explosion without obstructing already-collapsed claims on the same
                        // observation (`programs.len() == 1`, zero Cartesian branching).
                        let collapsed: Vec<usize> = members
                            .iter()
                            .copied()
                            .filter(|&i| {
                                matches!(out.claims[i].reading, LoweredReading::Collapsed { .. })
                                    && row_programs(&out.claims[i]).len() == 1
                            })
                            .collect();
                        // classified(wire_fact): a joint factor couples at least two claims
                        if collapsed.len() >= 2 && collapsed.len() < members.len() {
                            if let Ok(allowed) = rows_of(&out.claims, &collapsed, cert_preds)? {
                                let factor = JointFactor {
                                    declared_by: None,
                                    claims: collapsed
                                        .iter()
                                        .map(|&i| out.claims[i].claim.clone())
                                        .collect(),
                                    observation: Some(root.clone()),
                                    allowed,
                                    authorities: bases(&collapsed, formed_by.clone()),
                                };
                                if factor.authorities.iter().all(WallAuthority::certified) {
                                    certified_factors.push(factor);
                                } else {
                                    credal_factors.push(factor);
                                }
                            }
                        }
                    }
                }
            }
            if sub {
                match rows_of(&out.claims, &certain, cert_preds)? {
                    Ok(allowed) => certified_factors.push(JointFactor {
                        declared_by: None,
                        claims: certain.iter().map(|&i| out.claims[i].claim.clone()).collect(),
                        observation: Some(root.clone()),
                        allowed,
                        authorities: bases(&certain, formed_by.clone()),
                    }),
                    Err(why) => out.unlowered.push((root.clone(), why)),
                }
            }
            // Inferred unary walls NEVER shrink `Γ`: when they strictly narrow the admissible
            // rows on `root`, emit the narrowed restriction into `K` with calibrated authorities.
            if let Some((inferred_preds, inferred_auths)) = credal_unary.get(root) {
                let mut combined_preds = cert_preds.to_vec();
                for p in inferred_preds {
                    if !combined_preds.contains(p) {
                        combined_preds.push(p.clone());
                    }
                }
                if let Ok(allowed) = factor_over_with_walls(&out.claims, members, &combined_preds)? {
                    let nonempty = match &allowed {
                        Allowed::Rows(r) => !r.is_empty(),
                        Allowed::Function { .. } => true,
                    };
                    let narrows = match &base_allowed {
                        Some(base) => base != &allowed,
                        None => true,
                    };
                    if nonempty && narrows {
                        let mut wall_auths = authorities;
                        for a in inferred_auths {
                            if !wall_auths.contains(a) {
                                wall_auths.push(a.clone());
                            }
                        }
                        credal_factors.push(JointFactor {
                            declared_by: None,
                            claims: members.iter().map(|&i| out.claims[i].claim.clone()).collect(),
                            observation: Some(root.clone()),
                            allowed,
                            authorities: wall_auths,
                        });
                    }
                }
            }
        }
        out.factors.extend(certified_factors);
        out.credal_factors.extend(credal_factors);
        // Binary coordinate-relation `SemanticWall`s (e.g. running extremum `x0 >= x1` across
        // distinct observation classes): certified walls enter `Γ` (with `K` fallback for mixed
        // inferred-basis claims), while inferred walls enter `K` only and never shrink `Γ`.
        // classified(wire_fact): binary wall connects exactly 2 coordinate classes
        const BINARY_ARITY: usize = 2;
        type BinaryWallEntry = (CoordSpan, CoordSpan, ValueExpr, bool, Vec<WallAuthority>);
        let mut binary_walls: Vec<BinaryWallEntry> = Vec::new();
        for (wall_certified, list) in [(true, &out.walls), (false, &out.credal_walls)] {
            for wall in list {
                if wall.coords.len() != BINARY_ARITY || wall.coords[0] == wall.coords[1] {
                    continue;
                }
                let c0 = &wall.coords[0];
                let c1 = &wall.coords[1];
                if let Some(existing) = binary_walls.iter_mut().find(|(a, b, p, cert, _)| {
                    a == c0 && b == c1 && p == &wall.predicate && *cert == wall_certified
                }) {
                    if !existing.4.contains(&wall.authority) {
                        existing.4.push(wall.authority.clone());
                    }
                } else {
                    binary_walls.push((
                        c0.clone(),
                        c1.clone(),
                        wall.predicate.clone(),
                        wall_certified,
                        vec![wall.authority.clone()],
                    ));
                }
            }
        }
        for (c0, c1, predicate, wall_certified, wall_auths) in binary_walls {
            let (Some(left_members), Some(right_members)) = (on.get(&c0), on.get(&c1)) else {
                continue;
            };
            if left_members.is_empty() || right_members.is_empty() {
                continue;
            }
            let (left_unary, left_uauth): (&[ValueExpr], &[WallAuthority]) =
                match certified_unary.get(&c0) {
                    Some((p, a)) => (p.as_slice(), a.as_slice()),
                    None => (&[], &[]),
                };
            let (right_unary, right_uauth): (&[ValueExpr], &[WallAuthority]) =
                match certified_unary.get(&c1) {
                    Some((p, a)) => (p.as_slice(), a.as_slice()),
                    None => (&[], &[]),
                };
            let mut base_auths = wall_auths;
            for src in [
                formed.get(&c0).map(Vec::as_slice),
                formed.get(&c1).map(Vec::as_slice),
                Some(left_uauth),
                Some(right_uauth),
            ]
            .into_iter()
            .flatten()
            {
                for a in src {
                    if !base_auths.contains(a) {
                        base_auths.push(a.clone());
                    }
                }
            }
            let combined: Vec<usize> = left_members
                .iter()
                .chain(right_members.iter())
                .copied()
                .collect();
            let full_authorities = bases(&combined, base_auths.clone());
            match binary_wall_rows(
                &out.claims,
                left_members,
                right_members,
                &predicate,
                left_unary,
                right_unary,
            )? {
                Ok(allowed) => {
                    let nonempty = match &allowed {
                        Allowed::Rows(r) => !r.is_empty(),
                        Allowed::Function { .. } => true,
                    };
                    if nonempty {
                        let factor = JointFactor {
                            declared_by: None,
                            claims: combined
                                .iter()
                                .map(|&i| out.claims[i].claim.clone())
                                .collect(),
                            observation: None,
                            allowed,
                            authorities: full_authorities,
                        };
                        if wall_certified && factor.authorities.iter().all(WallAuthority::certified) {
                            out.factors.push(factor);
                        } else {
                            out.credal_factors.push(factor);
                        }
                    }
                }
                Err(why) => out.unlowered.push((c0.clone(), why)),
            }
            if wall_certified && base_auths.iter().all(WallAuthority::certified) {
                let cert_l: Vec<usize> = left_members
                    .iter()
                    .copied()
                    .filter(|&i| out.claims[i].basis.as_ref().is_some_and(WallAuthority::certified))
                    .collect();
                let cert_r: Vec<usize> = right_members
                    .iter()
                    .copied()
                    .filter(|&i| out.claims[i].basis.as_ref().is_some_and(WallAuthority::certified))
                    .collect();
                if !cert_l.is_empty()
                    && !cert_r.is_empty()
                    && (cert_l.len() < left_members.len() || cert_r.len() < right_members.len())
                {
                    let cert_combined: Vec<usize> =
                        cert_l.iter().chain(cert_r.iter()).copied().collect();
                    if let Ok(allowed) = binary_wall_rows(
                        &out.claims,
                        &cert_l,
                        &cert_r,
                        &predicate,
                        left_unary,
                        right_unary,
                    )? {
                        let nonempty = match &allowed {
                            Allowed::Rows(r) => !r.is_empty(),
                            Allowed::Function { .. } => true,
                        };
                        if nonempty {
                            out.factors.push(JointFactor {
                                declared_by: None,
                                claims: cert_combined
                                    .iter()
                                    .map(|&i| out.claims[i].claim.clone())
                                    .collect(),
                                observation: None,
                                allowed,
                                authorities: bases(&cert_combined, base_auths),
                            });
                        }
                    }
                }
            }
        }
        // `K`: certified observations an inferred unification joins, read as one.
        let mut joined = CoordClasses::default();
        for (a, b, _) in &inferred {
            joined.unify(a, b);
        }
        // File authorities once by the completed partition, preserving their
        // exact first-appearance order within each connected component.
        let mut authorities_by_root = BTreeMap::<CoordSpan, Vec<WallAuthority>>::new();
        for (left, _, authority) in inferred {
            let list = authorities_by_root.entry(joined.find(&left)).or_default();
            if !list.contains(&authority) {
                list.push(authority);
            }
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
            let joined_by = authorities_by_root.remove(&root).ok_or("a joined class without authority")?;
            let authorities = bases(&idx, joined_by);
            match rows_of(&out.claims, &idx, &[])? {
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
            self.factor_work.set(work);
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

#[allow(clippy::type_complexity)]
fn build_factor_groups<'a>(
    claims: &'a [LoweredClaim],
    members: &[usize],
) -> Result<(Vec<Group<'a>>, Vec<(usize, usize)>, Option<Vec<Vec<MemberRounding>>>), String> {
    let mut groups: Vec<Group<'a>> = Vec::new();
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
    let per_group = shared_roundings(claims, members).map(|flat| {
        let mut grouped: Vec<Vec<(String, Option<view::terms::FixingRounding>)>> = groups
            .iter()
            .map(|g| vec![(String::new(), None); g.members.len()])
            .collect();
        for (&(g, m), entry) in positions.iter().zip(flat) {
            grouped[g][m] = entry;
        }
        grouped
    });
    Ok((groups, positions, per_group))
}

/// The rows the claims at `members` admit under optional unary `SemanticWall` predicates,
/// routing pure categorical byte-word observations (`Port::IsSlot`) to exact finite-world
/// categorical lowering and numeric observations to piecewise-affine cell sweeping.
fn factor_over_with_walls_and_words(
    claims: &[LoweredClaim],
    claim_words: &[BTreeMap<usize, std::sync::Arc<str>>],
    members: &[usize],
    unary_walls: &[ValueExpr],
) -> Result<Result<Allowed, Unlowered>, String> {
    let mut any_word_port = false;
    let mut any_numeric_obs_port = false;
    for &i in members {
        let c = claims.get(i).ok_or("a claim index past the claims")?;
        let table = ports(c.slots);
        for prog in row_programs(c) {
            for name in prog.graph().ports() {
                match table.get(name) {
                    Some(Port::IsSlot(_)) => any_word_port = true,
                    Some(Port::Stated | Port::LessSlot(_)) => any_numeric_obs_port = true,
                    Some(Port::Slot(_)) | None => {}
                }
            }
        }
    }
    if any_word_port && !any_numeric_obs_port && unary_walls.is_empty() {
        return factor_over_words(claims, claim_words, members);
    }
    factor_over_with_walls(claims, members, unary_walls)
}

/// The rows the claims at `members` admit under optional unary `SemanticWall` predicates, or why
/// they admit none as rows.
fn factor_over_with_walls(
    claims: &[LoweredClaim],
    members: &[usize],
    unary_walls: &[ValueExpr],
) -> Result<Result<Allowed, Unlowered>, String> {
    let (groups, positions, per_group) = build_factor_groups(claims, members)?;
    Ok(joint_rows_on(&groups, per_group.as_deref(), unary_walls)?.map(|rows| {
        Allowed::Rows(
            rows.into_iter()
                .map(|r| positions.iter().map(|&(g, m)| r[g][m].clone()).collect())
                .collect(),
        )
    }))
}

/// Admissible outcomes of one settled [`LoweredClaim`] under unary `SemanticWall` predicates over
/// its observation coordinate `x0`. Reuses the exact same piecewise-affine cell engine as
/// multi-claim factor lowering.
pub fn single_claim_wall_outcomes(
    claim: &LoweredClaim,
    unary_walls: &[ValueExpr],
) -> Result<Result<Vec<NormativeOutcome>, Unlowered>, String> {
    match factor_over_with_walls(std::slice::from_ref(claim), &[0], unary_walls)? {
        Ok(Allowed::Rows(rows)) => Ok(Ok(rows
            .into_iter()
            .filter_map(|mut r| r.pop())
            .collect())),
        Ok(Allowed::Function { .. }) => Err("single-claim wall lowering produced a function".into()),
        Err(why) => Ok(Err(why)),
    }
}

struct PreparedSide<'a> {
    positions: Vec<(usize, usize)>,
    bound: Vec<GroupBound<'a>>,
    roundings: Option<Vec<Vec<MemberRounding>>>,
    knots: Vec<Q>,
}

fn prepare_side<'a>(
    claims: &'a [LoweredClaim],
    members: &[usize],
    unary_walls: &[ValueExpr],
) -> Result<Result<PreparedSide<'a>, Unlowered>, String> {
    let (groups, positions, roundings) = build_factor_groups(claims, members)?;
    let stated = port_name(Port::Stated);
    let mut bound: Vec<GroupBound<'a>> = Vec::with_capacity(groups.len());
    let mut knots = wall_unary_knots(unary_walls);
    for (g_idx, g) in groups.iter().enumerate() {
        let mut programs: GroupBound<'a> = Vec::with_capacity(g.programs.len());
        for p in &g.programs {
            let mut bound_members = Vec::with_capacity(g.members.len());
            for (m_idx, m) in g.members.iter().enumerate() {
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
                    own.push(when);
                    own.push(amount);
                }
                for r in &p.requirements {
                    match over_observation(&r.when, &table, &written) {
                        Ok(e) => own.push(e),
                        Err(why) => return Ok(Err(why)),
                    }
                }
                let refs: Vec<&ValueExpr> = own.iter().collect();
                let pieces = cells::Cells::of(&refs, &stated);
                let round = roundings
                    .as_ref()
                    .and_then(|rg| rg[g_idx][m_idx].1);
                for k in pieces.knots() {
                    match round {
                        Some(r) => {
                            let (first, second) = r.pullback_knots(k);
                            knots.push(first);
                            if let Some(s) = second {
                                knots.push(s);
                            }
                        }
                        None => knots.push(k.clone()),
                    }
                }
                bound_members.push((bind(p, m), pieces));
            }
            programs.push(bound_members);
        }
        bound.push(programs);
    }
    Ok(Ok(PreparedSide {
        positions,
        bound,
        roundings,
        knots,
    }))
}

#[allow(clippy::type_complexity)]
fn evaluate_side_on_axis(
    side: &PreparedSide<'_>,
    unary_walls: &[ValueExpr],
    axis_worlds: &[Q],
) -> Result<Result<(Vec<Vec<NormativeOutcome>>, Vec<(usize, Vec<usize>)>), Unlowered>, String> {
    let mut unique_rows: Vec<Vec<NormativeOutcome>> = Vec::new();
    let mut row_ids: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    let mut by_world: Vec<(usize, Vec<usize>)> = Vec::new();
    let mut outcomes: Vec<NormativeOutcome> = Vec::new();
    let place = |outcomes: &mut Vec<NormativeOutcome>, o: NormativeOutcome| -> usize {
        match outcomes.iter().position(|held| *held == o) {
            Some(i) => i,
            None => {
                outcomes.push(o);
                outcomes.len() - 1
            }
        }
    };
    let n_groups = side.bound.len();
    for (wi, x) in axis_worlds.iter().enumerate() {
        if !unary_walls.iter().all(|w| eval_wall_predicate(w, &[x])) {
            continue;
        }
        let mut world_ids: Vec<usize> = Vec::new();
        let mut eval_one = |values_for: &dyn Fn(usize, usize) -> Q| -> Result<Option<Unlowered>, String> {
            let mut per_group_options: Vec<Vec<Vec<usize>>> = Vec::with_capacity(n_groups);
            for (g, programs) in side.bound.iter().enumerate() {
                let mut options: Vec<Vec<usize>> = Vec::new();
                let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
                for members in programs {
                    let mut paid = Vec::with_capacity(members.len());
                    for (m, (b, _)) in members.iter().enumerate() {
                        let v = values_for(g, m);
                        let at = match pay(b, &v)? {
                            Ok(o) => place(&mut outcomes, o),
                            Err(why) => return Ok(Some(why)),
                        };
                        paid.push(at);
                    }
                    if seen.insert(paid.clone()) {
                        options.push(paid);
                    }
                }
                if options.is_empty() {
                    return Ok(None);
                }
                per_group_options.push(options);
            }
            let mut indices = vec![0usize; n_groups];
            loop {
                let flat_idx: Vec<usize> = side
                    .positions
                    .iter()
                    .map(|&(g, m)| per_group_options[g][indices[g]][m])
                    .collect();
                let id = match row_ids.get(&flat_idx) {
                    Some(&id) => id,
                    None => {
                        let id = unique_rows.len();
                        let flat: Vec<NormativeOutcome> =
                            flat_idx.iter().map(|&i| outcomes[i].clone()).collect();
                        unique_rows.push(flat);
                        row_ids.insert(flat_idx, id);
                        id
                    }
                };
                if !world_ids.contains(&id) {
                    world_ids.push(id);
                }
                let mut advanced = false;
                for g in (0..n_groups).rev() {
                    indices[g] += 1;
                    if indices[g] < per_group_options[g].len() {
                        advanced = true;
                        break;
                    }
                    indices[g] = 0;
                }
                if !advanced {
                    break;
                }
            }
            Ok(None)
        };
        match &side.roundings {
            None => {
                if let Some(why) = eval_one(&|_, _| x.clone())? {
                    return Ok(Err(why));
                }
            }
            Some(per_group) => {
                let mut ties: Vec<(&str, u32)> = Vec::new();
                let applied: Vec<Vec<RoundedChoice>> = per_group
                    .iter()
                    .map(|gm| {
                        gm.iter()
                            .map(|(origin, round)| match round {
                                None => (x.clone(), None),
                                Some(r) => {
                                    let (low, high) = r.apply(x);
                                    match high {
                                        None => (low, None),
                                        Some(hi) => {
                                            let key = (origin.as_str(), r.places);
                                            let bit = match ties.iter().position(|t| *t == key) {
                                                Some(idx) => idx,
                                                None => {
                                                    ties.push(key);
                                                    ties.len() - 1
                                                }
                                            };
                                            (low, Some((bit, hi)))
                                        }
                                    }
                                }
                            })
                            .collect()
                    })
                    .collect();
                // classified(measured_machine): bound simultaneous distinct Nearest tie keys.
                if ties.len() > 16 {
                    return Err("too many simultaneous rounding ties at one raw world".into());
                }
                let masks = 1usize << ties.len();
                for mask in 0..masks {
                    if let Some(why) = eval_one(&|g, m| match &applied[g][m] {
                        (low, None) => low.clone(),
                        (low, Some((bit, high))) => {
                            if (mask & (1usize << bit)) != 0 {
                                high.clone()
                            } else {
                                low.clone()
                            }
                        }
                    })? {
                        return Ok(Err(why));
                    }
                }
            }
        }
        if !world_ids.is_empty() {
            by_world.push((wi, world_ids));
        }
    }
    Ok(Ok((unique_rows, by_world)))
}

/// Exact joint resolution rows over two distinct coordinate classes coupled by a binary
/// `SemanticWall` predicate `predicate(x0, x1) > 0` (such as `running_max >= point_fixing`).
fn wall_binary_offsets(expr: &ValueExpr, out: &mut Vec<Q>) {
    fn collect_term_consts(expr: &ValueExpr, out: &mut Vec<Q>) {
        match expr {
            ValueExpr::Const { value } => {
                if !value.is_zero() {
                    out.push(value.clone());
                }
            }
            ValueExpr::Input { .. } => {}
            ValueExpr::Neg { a } | ValueExpr::Round { a, .. } => collect_term_consts(a, out),
            ValueExpr::Add { a, b }
            | ValueExpr::Mul { a, b }
            | ValueExpr::Least { a, b }
            | ValueExpr::Greatest { a, b } => {
                collect_term_consts(a, out);
                collect_term_consts(b, out);
            }
            ValueExpr::DivOr { a, b, otherwise } => {
                collect_term_consts(a, out);
                collect_term_consts(b, out);
                collect_term_consts(otherwise, out);
            }
            ValueExpr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => {
                collect_term_consts(a, out);
                collect_term_consts(b, out);
                collect_term_consts(when_le, out);
                collect_term_consts(otherwise, out);
            }
        }
    }
    match expr {
        ValueExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            collect_term_consts(a, out);
            collect_term_consts(b, out);
            wall_binary_offsets(when_le, out);
            wall_binary_offsets(otherwise, out);
        }
        ValueExpr::Const { .. }
        | ValueExpr::Input { .. }
        | ValueExpr::Neg { .. }
        | ValueExpr::Add { .. }
        | ValueExpr::Mul { .. }
        | ValueExpr::DivOr { .. }
        | ValueExpr::Least { .. }
        | ValueExpr::Greatest { .. }
        | ValueExpr::Round { .. } => {}
    }
}

fn binary_wall_rows(
    claims: &[LoweredClaim],
    left_members: &[usize],
    right_members: &[usize],
    predicate: &ValueExpr,
    left_unary: &[ValueExpr],
    right_unary: &[ValueExpr],
) -> Result<Result<Allowed, Unlowered>, String> {
    let left_side = match prepare_side(claims, left_members, left_unary)? {
        Ok(s) => s,
        Err(why) => return Ok(Err(why)),
    };
    let right_side = match prepare_side(claims, right_members, right_unary)? {
        Ok(s) => s,
        Err(why) => return Ok(Err(why)),
    };
    let mut offsets = Vec::new();
    wall_binary_offsets(predicate, &mut offsets);
    offsets.sort_by(order_q);
    offsets.dedup();
    let mut axis_knots = Vec::with_capacity(
        (left_side.knots.len() + right_side.knots.len()) * (1 + offsets.len() * 2) + 1,
    );
    axis_knots.extend(left_side.knots.iter().cloned());
    axis_knots.extend(right_side.knots.iter().cloned());
    for offset in &offsets {
        for k in &left_side.knots {
            axis_knots.push(k.add(offset));
            axis_knots.push(k.sub(offset));
        }
        for k in &right_side.knots {
            axis_knots.push(k.add(offset));
            axis_knots.push(k.sub(offset));
        }
    }
    axis_knots.push(Q::zero());
    axis_knots.sort_by(order_q);
    axis_knots.dedup();
    // Two distinct ordered interior probes per interval + all knots + both tails guarantee
    // exact coverage of both strict (`>`, `<`) and non-strict (`>=`, `<=`) coordinate order walls.
    let axis_worlds = raw_worlds_for(&axis_knots, false);
    let (left_unique, left_eval) = match evaluate_side_on_axis(&left_side, left_unary, &axis_worlds)? {
        Ok(pair) => pair,
        Err(why) => return Ok(Err(why)),
    };
    let (right_unique, right_eval) = match evaluate_side_on_axis(&right_side, right_unary, &axis_worlds)? {
        Ok(pair) => pair,
        Err(why) => return Ok(Err(why)),
    };
    let mut seen_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut rows: Vec<Vec<NormativeOutcome>> = Vec::new();
    for (w0, l_ids) in &left_eval {
        let x0 = &axis_worlds[*w0];
        for (w1, r_ids) in &right_eval {
            let x1 = &axis_worlds[*w1];
            if !eval_wall_predicate(predicate, &[x0, x1]) {
                continue;
            }
            for &li in l_ids {
                for &ri in r_ids {
                    if seen_pairs.insert((li, ri)) {
                        let mut combined =
                            Vec::with_capacity(left_unique[li].len() + right_unique[ri].len());
                        combined.extend(left_unique[li].iter().cloned());
                        combined.extend(right_unique[ri].iter().cloned());
                        rows.push(combined);
                    }
                }
            }
        }
    }
    Ok(Ok(Allowed::Rows(rows)))
}

#[path = "root/egraph.rs"]
mod root;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Document;
    use crate::formula::{Clock, Flow, FlowKey, Requirement};
    use crate::quantity::quantity;
    use exact::amount::ScalarExpr as E;
    use std::sync::Arc;

    /// The classes every span the clauses touch falls into, by a plain union over every
    /// unification they state (the certified ones alone where `certified`), read from nothing
    /// the graph maintains.
    fn oracle_classes(
        clauses: &BTreeMap<ClauseId, Vec<HyperEdge>>,
        certified: bool,
    ) -> BTreeMap<CoordSpan, BTreeSet<CoordSpan>> {
        let mut parent: BTreeMap<CoordSpan, CoordSpan> = BTreeMap::new();
        fn find(parent: &BTreeMap<CoordSpan, CoordSpan>, span: &CoordSpan) -> CoordSpan {
            let mut at = span.clone();
            while parent[&at] != at {
                at = parent[&at].clone();
            }
            at
        }
        for edge in clauses.values().flatten() {
            for c in edge.touched_coords() {
                parent.entry(c.clone()).or_insert_with(|| c.clone());
            }
        }
        for edge in clauses.values().flatten() {
            if let HyperEdgeKind::CoordinateUnify { left, right, authority } = &edge.kind {
                if certified && !authority.certified() {
                    continue;
                }
                let (a, b) = (find(&parent, left), find(&parent, right));
                if a != b {
                    let (root, child) = if a < b { (a, b) } else { (b, a) };
                    parent.insert(child, root);
                }
            }
        }
        let mut out = BTreeMap::<CoordSpan, BTreeSet<CoordSpan>>::new();
        for span in parent.keys() {
            out.entry(find(&parent, span)).or_default().insert(span.clone());
        }
        out
    }

    /// By class name: the unifications inside each class and each edge reading it once per
    /// coordinate, by stratum rank, counted afresh from the clauses.
    fn oracle_counts(
        clauses: &BTreeMap<ClauseId, Vec<HyperEdge>>,
        certified: bool,
    ) -> BTreeMap<CoordSpan, ([usize; STRATA], [usize; STRATA])> {
        let classes = oracle_classes(clauses, certified);
        let name: BTreeMap<&CoordSpan, &CoordSpan> = classes
            .iter()
            .flat_map(|(root, members)| members.iter().map(move |m| (m, root)))
            .collect();
        let mut out: BTreeMap<CoordSpan, ([usize; STRATA], [usize; STRATA])> = classes
            .keys()
            .map(|root| (root.clone(), ([0; STRATA], [0; STRATA])))
            .collect();
        for edge in clauses.values().flatten() {
            if let HyperEdgeKind::CoordinateUnify { left, authority, .. } = &edge.kind {
                if !certified || authority.certified() {
                    out.get_mut(name[left]).unwrap().0[rank(edge.stratum)] += 1;
                }
            }
            if edge.reads_classes() && certified_authority(edge) == certified {
                let distinct: BTreeSet<&CoordSpan> = edge.touched_coords().into_iter().collect();
                for c in distinct {
                    out.get_mut(name[c]).unwrap().1[rank(edge.stratum)] += 1;
                }
            }
        }
        out
    }

    /// Whether any edge the clauses state reads a class some unification above its stratum
    /// formed, read afresh from the clauses alone.
    fn oracle_violates(clauses: &BTreeMap<ClauseId, Vec<HyperEdge>>) -> bool {
        [false, true].into_iter().any(|certified| {
            oracle_counts(clauses, certified).values().any(|(unified, readers)| {
                (0..STRATA).any(|u| unified[u] > 0 && (0..STRATA).any(|r| readers[r] > 0 && BY_RANK[u] > BY_RANK[r]))
            })
        })
    }

    /// The counts the graph maintains, by class name.
    fn maintained_counts(classes: &CoordClasses) -> BTreeMap<CoordSpan, ([usize; STRATA], [usize; STRATA])> {
        let mut out = BTreeMap::new();
        for &at in classes.node.values() {
            let root = classes.root(at);
            out.insert(
                classes.span[classes.least[root]].clone(),
                (classes.unified[root], classes.readers[root]),
            );
        }
        out
    }

    /// Random deltas, of every kind a reader states: unifications certified and inferred at
    /// every stratum they may hold, walls at every stratum, observations; clauses replaced,
    /// partly kept, withdrawn and restated as they are; deltas refused for reading a class a
    /// higher unification formed. After every one, the maintained classes and their counts
    /// equal those counted afresh from the clauses, the verdict equals the one read afresh, a
    /// refusal leaves the graph exactly as it was, and what a take names equals the clauses of
    /// every component walked before and after each delta. At the end the graph equals one
    /// built cold from its clauses, in either order.
    #[test]
    fn maintained_classes_equal_classes_counted_afresh_under_every_delta() {
        let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = move |n: usize| -> usize {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            usize::try_from(seed % u64::try_from(n).unwrap()).unwrap()
        };
        let spans: Vec<CoordSpan> = (0..14)
            .map(|i| span(["sha-a", "sha-b", "sha-c"][i % 3], i, i + 3))
            .collect();
        let clauses: Vec<ClauseId> = (0..9).map(|i| clause("sha-clauses", i, i + 1)).collect();
        let certified = |yes: bool| {
            if yes {
                WallAuthority::VenueEnforced { source: "venue".into() }
            } else {
                WallAuthority::Inferred {
                    reader_version: "r".into(),
                    kind: "k".into(),
                    pairs: 3,
                    disagreements: 0,
                }
            }
        };
        let mut g = CredalEGraph::default();
        g.track_changes();
        let mut taken_spans: BTreeSet<CoordSpan> = BTreeSet::new();
        let mut taken_clauses: BTreeSet<ClauseId> = BTreeSet::new();
        let (mut accepted, mut refused, mut splits) = (0, 0, 0);
        for step in 0..4000 {
            let mut delta = Vec::new();
            let mut chosen = BTreeSet::new();
            for _ in 0..1 + next(3) {
                let c = clauses[next(clauses.len())].clone();
                if !chosen.insert(c.clone()) {
                    continue;
                }
                let mut edges = Vec::new();
                match next(5) {
                    // Restated exactly as it stands.
                    0 => edges = g.clauses.get(&c).cloned().into_iter().flatten().collect(),
                    // Withdrawn.
                    1 => {}
                    // Kept but for one edge, or with one more.
                    2 => {
                        edges = g.clauses.get(&c).cloned().into_iter().flatten().collect();
                        if !edges.is_empty() && next(2) == 0 {
                            edges.remove(next(edges.len()));
                        }
                    }
                    _ => {}
                }
                for i in 0..next(4) {
                    let a = spans[next(spans.len())].clone();
                    let b = spans[next(spans.len())].clone();
                    let edge = match next(4) {
                        0 | 1 if a != b => HyperEdge {
                            id: format!("u{step}-{i}"),
                            stratum: [Stratum::DefinitionalEquality, Stratum::NormativeConsequence, Stratum::QueryHypothesis][next(3)],
                            kind: HyperEdgeKind::CoordinateUnify { left: a, right: b, authority: certified(next(2) == 0) },
                        },
                        2 => HyperEdge {
                            id: format!("w{step}-{i}"),
                            stratum: BY_RANK[next(STRATA)],
                            kind: HyperEdgeKind::SemanticWall {
                                coords: vec![a, b],
                                predicate: E::Const { value: Q::one() },
                                authority: certified(next(2) == 0),
                            },
                        },
                        _ => HyperEdge {
                            id: format!("o{step}-{i}"),
                            stratum: Stratum::FactualRecord,
                            kind: HyperEdgeKind::FactualObservation { coord: a, value: q("1") },
                        },
                    };
                    if !edges.iter().any(|e: &HyperEdge| e.id == edge.id) {
                        edges.push(edge);
                    }
                }
                delta.push((c, edges));
            }
            // What the delta asks, applied to the clauses alone.
            let mut hypothetical = g.clauses.clone();
            let mut changed = BTreeSet::new();
            let mut seeds = BTreeSet::new();
            for (c, edges) in &delta {
                let mut sorted = edges.clone();
                sorted.sort_by(|a, b| a.id.cmp(&b.id));
                let same = match g.clauses.get(c) {
                    Some(old) => *old == sorted,
                    None => sorted.is_empty(),
                };
                if same {
                    continue;
                }
                changed.insert(c.clone());
                for e in g.clauses.get(c).into_iter().flatten().chain(&sorted) {
                    seeds.extend(e.touched_coords().into_iter().cloned());
                }
                if sorted.is_empty() {
                    hypothetical.remove(c);
                } else {
                    hypothetical.insert(c.clone(), sorted);
                }
            }
            let violates = oracle_violates(&hypothetical);
            let before = g.canonical_digest().unwrap();
            let revisions = (g.revision, g.revisions.clone());
            let walked_before = g.component(&seeds).0;
            let removes_unification = delta.iter().any(|(c, edges)| {
                g.clauses.get(c).into_iter().flatten().any(|e| {
                    matches!(e.kind, HyperEdgeKind::CoordinateUnify { .. }) && !edges.contains(e)
                })
            });
            match g.apply_clause_deltas(delta) {
                Ok(()) => {
                    assert!(!violates, "step {step}: accepted what reads a class above its stratum");
                    assert!(g.clauses == hypothetical, "step {step}");
                    accepted += 1;
                    if removes_unification {
                        splits += 1;
                    }
                    taken_spans.extend(walked_before);
                    taken_spans.extend(g.component(&seeds).0);
                    taken_clauses.extend(changed);
                }
                Err(why) => {
                    assert!(violates, "step {step}: refused what reads no class above its stratum: {why}");
                    let (reason, detail) = why.split_once('`').expect("a named violation");
                    assert_eq!(reason, "provenance non-interference violation on ");
                    let (id, _) = detail.split_once('`').expect("the offending reader");
                    assert!(hypothetical.values().flatten().any(|e| e.id == id && e.reads_classes()));
                    assert_eq!(g.canonical_digest().unwrap(), before, "step {step}: a refusal changed the graph");
                    assert_eq!(g.revision, revisions.0);
                    assert_eq!(g.revisions, revisions.1);
                    refused += 1;
                }
            }
            assert_eq!(g.venue.classes(), oracle_classes(&g.clauses, true), "step {step}");
            assert_eq!(g.joined.classes(), oracle_classes(&g.clauses, false), "step {step}");
            assert_eq!(maintained_counts(&g.venue), oracle_counts(&g.clauses, true), "step {step}");
            assert_eq!(maintained_counts(&g.joined), oracle_counts(&g.clauses, false), "step {step}");
            let registered: BTreeSet<&CoordSpan> = g.venue.node.keys().collect();
            assert_eq!(registered, g.touching.keys().collect::<BTreeSet<_>>(), "step {step}");
            if step % 37 == 36 {
                let mut expected = std::mem::take(&mut taken_clauses);
                for span in std::mem::take(&mut taken_spans) {
                    for (c, _) in g.touching.get(&span).into_iter().flatten() {
                        expected.insert(c.clone());
                    }
                }
                assert_eq!(g.take_changed(), expected, "step {step}");
            }
        }
        assert!(accepted > 1000 && refused > 200 && splits > 200, "{accepted} {refused} {splits}");
        let mut cold = CredalEGraph::default();
        cold.apply_clause_deltas(g.clauses.clone().into_iter().collect()).unwrap();
        assert_eq!(cold.canonical_digest().unwrap(), g.canonical_digest().unwrap());
        let mut reversed = CredalEGraph::default();
        for (c, edges) in g.clauses.clone().into_iter().rev() {
            reversed.apply_clause_delta(c, edges).unwrap();
        }
        assert_eq!(reversed.canonical_digest().unwrap(), g.canonical_digest().unwrap());
        assert_eq!(reversed.certified_coordinate_classes(), g.certified_coordinate_classes());
    }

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
                alternatives: std::sync::Arc::from([CredalAlternative {
                    label: "only".into(),
                    weight: Q::one(),
                    program: Program::new(above_strike()),
                }]),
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

    #[test]
    fn factor_proof_survives_new_authority_but_checks_other_clauses_bindings() {
        let mut graph = CredalEGraph::default();
        let shared = span("series", 0, 9);
        let a = span("a", 10, 12);
        let b = span("b", 10, 12);
        let mut first = reading("a", &shared, &a);
        let second = reading("b", &shared, &b);
        let values = |value| vec![writes("a", &a, "52"), writes("b", &b, value)];
        let state = |first: &HyperEdge, value| vec![
            (clause("a", 0, 60), vec![first.clone()]),
            (clause("b", 0, 60), vec![second.clone()]),
            (clause("writer", 0, 60), values(value)),
        ];
        let cached = |g: &CredalEGraph| {
            g.lowered_rows.borrow()[&clause("a", 0, 60)].values().next().unwrap().clone()
        };
        let update = |g: &mut CredalEGraph| {
            let mut scope = g.take_changed();
            g.connected(&mut scope);
            g.lower_changed(&scope).unwrap()
        };
        graph.apply_clause_deltas(state(&first, "53")).unwrap();
        let original = graph.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(rows_of(&original.factors[0].allowed).len(), 3);
        let proof = cached(&graph);
        graph.track_changes();
        if let HyperEdgeKind::NormativeReading { basis, .. } = &mut first.kind {
            *basis = Some(WallAuthority::Inferred {
                reader_version: "revised".into(),
                kind: "induced".into(),
                pairs: 68,
                disagreements: 0,
            });
        }
        graph.apply_clause_delta(clause("a", 0, 60), vec![first.clone()]).unwrap();
        let reclassified = update(&mut graph);
        assert!(reclassified.factors.is_empty());
        assert!(original.factors[0].allowed == reclassified.credal_factors[0].allowed);
        assert!(Arc::ptr_eq(&proof, &cached(&graph)));
        assert_eq!(graph.factor_work.get().reused, 1);
        assert_eq!(graph.factor_work.get().recomputed, 1);
        graph.apply_clause_delta(clause("writer", 0, 60), values("52")).unwrap();
        let revised = update(&mut graph);
        assert_eq!(rows_of(&revised.credal_factors[0].allowed).len(), 2);
        assert!(!Arc::ptr_eq(&proof, &cached(&graph)));
        assert_eq!(graph.factor_work.get().invalidated, 1);
        assert_eq!(graph.factor_work.get().recomputed, 2);
        let mut cold = CredalEGraph::default();
        cold.apply_clause_deltas(state(&first, "52")).unwrap();
        let rebuilt = cold.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(revised.credal_factors == rebuilt.credal_factors);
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

    #[test]
    fn semantic_walls_enforce_unary_domain_and_binary_order_preserving_strict_gamma_vs_k_and_incremental_parity() {
        let gt_slot = || {
            let doc = Document::field(b"layer", b"terms", Arc::from(b"payoff".as_slice())).unwrap();
            let ev = vec![doc.passage(0..6).unwrap().into()];
            let stated = E::Input { name: port_name(Port::Stated) };
            let slot0 = E::Input { name: port_name(Port::Slot(0)) };
            // Pays 1 iff stated >= slot0 (IfLe(slot0, stated, 1, 0)).
            let cond = E::IfLe {
                a: Box::new(slot0),
                b: Box::new(stated),
                when_le: Box::new(E::Const { value: Q::one() }),
                otherwise: Box::new(E::Const { value: Q::zero() }),
            };
            let asset = (b"currency".to_vec(), b"USD".to_vec());
            let graph = Graph {
                requirements: vec![Requirement {
                    obligation: "pay".into(),
                    when: cond.clone(),
                    evidence: ev.clone(),
                }],
                flows: vec![Flow {
                    key: FlowKey {
                        obligation: "pay".into(),
                        asset,
                        observation: Clock::Event("settle".into()),
                        due: Clock::Event("settle".into()),
                    },
                    when: cond,
                    amount: E::Const { value: Q::one() },
                    evidence: ev,
                }],
            };
            Program::new(graph)
        };
        let prog = gt_slot();
        let make_reading = |code: &str, obs: &CoordSpan, slot: &CoordSpan, cert: bool| HyperEdge {
            id: format!("read-{code}"),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: ClaimKey { registry: "market".into(), code: code.into() },
                construction: None,
                basis: Some(if cert {
                    WallAuthority::Compiled { compiler: "test".into(), evidence: vec!["ev".into()] }
                } else {
                    WallAuthority::Inferred {
                        reader_version: "v1".into(),
                        kind: "k".into(),
                        pairs: 100,
                        disagreements: 0,
                    }
                }),
                coords: vec![obs.clone(), slot.clone()],
                alternatives: Arc::from([CredalAlternative {
                    label: "ge".into(),
                    weight: Q::one(),
                    program: prog.clone(),
                }]),
            },
        };
        let write_val = |id: &str, slot: &CoordSpan, val: &str| HyperEdge {
            id: id.into(),
            stratum: Stratum::FactualRecord,
            kind: HyperEdgeKind::FactualObservation {
                coord: slot.clone(),
                value: quantity(val).expect("q"),
            },
        };
        let non_neg_pred = E::IfLe {
            a: Box::new(E::Const { value: Q::zero() }),
            b: Box::new(E::Input { name: "x0".into() }),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };
        let ge_pred = E::IfLe {
            a: Box::new(E::Input { name: "x1".into() }),
            b: Box::new(E::Input { name: "x0".into() }),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };
        let cash = |n: u64| NormativeOutcome::Cash(Q::from_u64(n));

        // 1. Unary wall: claims `x >= -5` and `x >= 10` on one observation.
        // Without a wall, x = -6 produces (0, 0), x = 0 produces (1, 0), x = 15 produces (1, 1) -> 3 rows.
        // With a certified `x0 >= 0` wall, x < 0 is eliminated -> strictly 2 rows: {(1,0), (1,1)}.
        let obs = span("sha-u", 0, 8);
        let s_neg5 = span("sha-u", 10, 14);
        let s_pos10 = span("sha-u", 20, 24);
        let mut eg_unary = CredalEGraph::default();
        eg_unary
            .apply_clause_delta(
                clause("sha-u", 0, 50),
                vec![
                    make_reading("GE-NEG5", &obs, &s_neg5, true),
                    write_val("w-neg5", &s_neg5, "-5"),
                    make_reading("GE-POS10", &obs, &s_pos10, true),
                    write_val("w-pos10", &s_pos10, "10"),
                ],
            )
            .unwrap();
        let unrestricted = eg_unary.lower_joint_relation(&[], &Bindings::new()).unwrap();
        let Allowed::Rows(r_unr) = &unrestricted.factors[0].allowed else { panic!("rows") };
        assert_eq!(r_unr.len(), 3, "unrestricted real line admits (0,0), (1,0), (1,1)");

        // Add INFERRED unary `x0 >= 0`: must NEVER shrink Γ (still 3 rows), enters K with 2 rows!
        eg_unary
            .apply_clause_delta(
                clause("sha-u-inf", 0, 10),
                vec![HyperEdge {
                    id: "inferred-nonneg".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![obs.clone()],
                        predicate: non_neg_pred.clone(),
                        authority: WallAuthority::Inferred {
                            reader_version: "v1".into(),
                            kind: "nonneg".into(),
                            pairs: 200,
                            disagreements: 0,
                        },
                    },
                }],
            )
            .unwrap();
        let with_inf = eg_unary.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(with_inf.walls.len(), 0);
        assert_eq!(with_inf.credal_walls.len(), 1);
        let Allowed::Rows(r_gamma) = &with_inf.factors[0].allowed else { panic!("rows") };
        assert_eq!(r_gamma.len(), 3, "inferred SemanticWall must NEVER shrink Γ");
        assert_eq!(with_inf.credal_factors.len(), 1);
        let Allowed::Rows(r_k) = &with_inf.credal_factors[0].allowed else { panic!("rows") };
        assert_eq!(r_k.len(), 2, "inferred unary wall narrows K to {{(1,0), (1,1)}}");
        assert!(!r_k.contains(&vec![cash(0), cash(0)]));

        // Replace with CERTIFIED VenueEnforced `x0 >= 0`: now Γ itself drops (0, 0)!
        eg_unary
            .apply_clause_delta(
                clause("sha-u-inf", 0, 10),
                vec![HyperEdge {
                    id: "venue-nonneg".into(),
                    stratum: Stratum::DefinitionalEquality,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![obs.clone()],
                        predicate: non_neg_pred,
                        authority: WallAuthority::VenueEnforced { source: "venue:non_negative".into() },
                    },
                }],
            )
            .unwrap();
        let with_cert = eg_unary.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(with_cert.walls.len(), 1);
        assert_eq!(with_cert.credal_walls.len(), 0);
        let Allowed::Rows(r_cert) = &with_cert.factors[0].allowed else { panic!("rows") };
        assert_eq!(r_cert.len(), 2, "certified non_negative wall eliminates (0,0) from Γ");
        assert!(!r_cert.contains(&vec![cash(0), cash(0)]));

        // 2. Binary ordering wall `x0 >= x1` across two distinct coordinates (running_max >= point).
        let c_max = span("sha-max", 0, 8);
        let s_max100 = span("sha-max", 10, 15);
        let c_day = span("sha-day", 0, 8);
        let s_day100 = span("sha-day", 10, 15);
        let s_day90 = span("sha-day", 20, 25);
        let mut eg_bin = CredalEGraph::default();
        eg_bin
            .apply_clause_delta(
                clause("sha-max", 0, 40),
                vec![
                    make_reading("MAX-100", &c_max, &s_max100, true),
                    write_val("w-m100", &s_max100, "100"),
                ],
            )
            .unwrap();
        eg_bin
            .apply_clause_delta(
                clause("sha-day", 0, 40),
                vec![
                    make_reading("DAY-100", &c_day, &s_day100, true),
                    write_val("w-d100", &s_day100, "100"),
                    make_reading("DAY-90", &c_day, &s_day90, true),
                    write_val("w-d90", &s_day90, "90"),
                ],
            )
            .unwrap();
        let mut incremental = eg_bin.lower_joint_relation(&[], &Bindings::new()).unwrap();
        let _ = eg_bin.take_changed();

        // Add certified `c_max >= c_day` wall -> must couple MAX-100 with DAY-100 and DAY-90 in Γ.
        eg_bin
            .apply_clause_delta(
                clause("sha-order", 0, 10),
                vec![HyperEdge {
                    id: "max-ge-day".into(),
                    stratum: Stratum::DefinitionalEquality,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![c_max.clone(), c_day.clone()],
                        predicate: ge_pred.clone(),
                        authority: WallAuthority::Compiled {
                            compiler: "fixing-order".into(),
                            evidence: vec!["max".into(), "day".into()],
                        },
                    },
                }],
            )
            .unwrap();
        let delta_scope = eg_bin.take_changed();
        let delta_rel = eg_bin.lower_changed(&delta_scope).unwrap();
        incremental.replace(&delta_scope, delta_rel);
        let cold = eg_bin.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(incremental.factors.len(), cold.factors.len());
        assert_eq!(incremental.walls.len(), 1);

        let bin_factor = cold
            .factors
            .iter()
            .find(|f| f.claims.len() == 3)
            .expect("binary SemanticWall must lower into a 3-claim certified JointFactor in Γ");
        let Allowed::Rows(brows) = &bin_factor.allowed else { panic!("rows") };
        let i_max = bin_factor.claims.iter().position(|c| c.code == "MAX-100").unwrap();
        let i_d100 = bin_factor.claims.iter().position(|c| c.code == "DAY-100").unwrap();
        let i_d90 = bin_factor.claims.iter().position(|c| c.code == "DAY-90").unwrap();
        // Positive: DAY-100=1 implies MAX-100=1 (so (MAX=0, DAY100=1) is strictly excluded).
        assert!(
            brows.iter().all(|r| !(r[i_max] == cash(0) && r[i_d100] == cash(1))),
            "x0 >= x1 must forbid MAX-100=0 when DAY-100=1"
        );
        // Adversarial: DAY-90=1 does NOT imply MAX-100=1 (90 <= x1 <= x0 < 100 is feasible!).
        assert!(
            brows.iter().any(|r| r[i_max] == cash(0) && r[i_d90] == cash(1) && r[i_d100] == cash(0)),
            "x0 >= x1 must STILL admit MAX-100=0, DAY-90=1, DAY-100=0"
        );
        // Incremental retraction parity: removing the binary wall removes the 3-claim factor identically.
        eg_bin.apply_clause_delta(clause("sha-order", 0, 10), vec![]).unwrap();
        let del_scope = eg_bin.take_changed();
        let del_rel = eg_bin.lower_changed(&del_scope).unwrap();
        incremental.replace(&del_scope, del_rel);
        let after_del = eg_bin.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(incremental.factors.len(), after_del.factors.len());
        assert!(!after_del.factors.iter().any(|f| f.claims.len() == 3));

        // 3. Inferred binary ordering wall enters K ONLY, NEVER Γ.
        eg_bin
            .apply_clause_delta(
                clause("sha-order", 0, 10),
                vec![HyperEdge {
                    id: "inferred-max-ge-day".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![c_max, c_day],
                        predicate: ge_pred,
                        authority: WallAuthority::Inferred {
                            reader_version: "v1".into(),
                            kind: "inferred fixing order".into(),
                            pairs: 50,
                            disagreements: 0,
                        },
                    },
                }],
            )
            .unwrap();
        let inf_bin = eg_bin.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(!inf_bin.factors.iter().any(|f| f.claims.len() == 3), "inferred binary wall must never enter Γ");
        assert!(
            inf_bin.credal_factors.iter().any(|f| {
                f.claims.len() == 3
                    && f.authorities.iter().any(|a| matches!(a, WallAuthority::Inferred { pairs: 50, .. }))
            }),
            "inferred binary wall must enter K with calibrated authority"
        );
    }

    #[test]
    fn word_observation_lowers_categorical_mutual_exclusivity_and_preserves_non_exhaustiveness() {
        let cash = |n: u64| NormativeOutcome::Cash(Q::from_u64(n));
        // Program: pays 1 iff `underlying=slot0 >= 1` (i.e. stated.text == slot0 word).
        let is_slot0 = {
            let doc = Document::field(b"layer", b"terms", Arc::from(b"payoff".as_slice())).unwrap();
            let ev = vec![doc.passage(0..6).unwrap().into()];
            let asset = (b"currency".to_vec(), b"USD".to_vec());
            let cond = ValueExpr::IfLe {
                a: Box::new(ValueExpr::Const { value: Q::one() }),
                b: Box::new(ValueExpr::Input {
                    name: port_name(Port::IsSlot(0)),
                }),
                when_le: Box::new(ValueExpr::Const { value: Q::one() }),
                otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
            };
            Program::new(Graph {
                requirements: vec![Requirement {
                    obligation: "pay".into(),
                    when: cond.clone(),
                    evidence: ev.clone(),
                }],
                flows: vec![Flow {
                    key: FlowKey {
                        obligation: "pay".into(),
                        asset,
                        observation: Clock::Event("settle".into()),
                        due: Clock::Event("settle".into()),
                    },
                    when: cond,
                    amount: ValueExpr::Const { value: Q::one() },
                    evidence: ev,
                }],
            })
        };

        let obs = span("sha-game", 0, 12);
        let s_nyk_1 = span("sha-game", 20, 23);
        let s_nop = span("sha-game", 30, 33);
        let s_nyk_2 = span("sha-game", 40, 43);

        let make_word_reading = |code: &str, slot: &CoordSpan| HyperEdge {
            id: format!("read-{code}"),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: ClaimKey {
                    registry: "market".into(),
                    code: code.into(),
                },
                construction: None,
                basis: Some(WallAuthority::Compiled {
                    compiler: "test-word".into(),
                    evidence: vec![code.into()],
                }),
                coords: vec![obs.clone(), slot.clone()],
                alternatives: std::sync::Arc::from([CredalAlternative {
                    label: "word-match".into(),
                    weight: Q::one(),
                    program: is_slot0.clone(),
                }]),
            },
        };
        let write_word = |id: &str, coord: &CoordSpan, word: &str| HyperEdge {
            id: id.into(),
            stratum: Stratum::FactualRecord,
            kind: HyperEdgeKind::FactualWord {
                coord: coord.clone(),
                word: std::sync::Arc::from(word),
            },
        };

        let mut eg = CredalEGraph::default();
        eg.apply_clause_delta(
            clause("sha-game", 0, 60),
            vec![
                make_word_reading("GAME-A-NYK", &s_nyk_1),
                write_word("w-nyk-1", &s_nyk_1, "NYK"),
                make_word_reading("GAME-B-NOP", &s_nop),
                write_word("w-nop", &s_nop, "NOP"),
                make_word_reading("GAME-C-NYK", &s_nyk_2),
                write_word("w-nyk-2", &s_nyk_2, "NYK"),
            ],
        )
        .unwrap();

        let lowered = eg.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(
            lowered.unlowered.is_empty(),
            "categorical word observation must lower cleanly, got {:?}",
            lowered.unlowered
        );
        assert_eq!(lowered.factors.len(), 1);
        assert_eq!(
            lowered.factors[0]
                .claims
                .iter()
                .map(|c| c.code.as_str())
                .collect::<Vec<_>>(),
            vec!["GAME-A-NYK", "GAME-B-NOP", "GAME-C-NYK"]
        );
        let Allowed::Rows(rows) = &lowered.factors[0].allowed else {
            panic!("expected Allowed::Rows for categorical word factor");
        };
        // Exact 3 worlds: NOP -> (0,1,0), NYK -> (1,0,1), other -> (0,0,0).
        assert_eq!(rows.len(), 3, "expected exactly 3 worlds (NOP, NYK, other)");
        assert!(rows.contains(&vec![cash(0), cash(1), cash(0)]));
        assert!(rows.contains(&vec![cash(1), cash(0), cash(1)]));
        assert!(rows.contains(&vec![cash(0), cash(0), cash(0)]));
        // Mutual exclusivity: (1, 1, *) is proved impossible!
        assert!(!rows.iter().any(|r| r[0] == cash(1) && r[1] == cash(1)));

        // Adversarial control: missing FactualWord reports explicit UnwrittenSlot (never silently drops).
        let mut eg_missing = CredalEGraph::default();
        eg_missing
            .apply_clause_delta(
                clause("sha-game", 0, 60),
                vec![
                    make_word_reading("GAME-A-NYK", &s_nyk_1),
                    write_word("w-nyk-1", &s_nyk_1, "NYK"),
                    make_word_reading("GAME-B-NOP", &s_nop),
                ],
            )
            .unwrap();
        let missing = eg_missing.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert_eq!(
            missing.unlowered.as_slice(),
            &[(obs, Unlowered::UnwrittenSlot(port_name(Port::IsSlot(0))))]
        );
    }

    #[test]
    fn binary_shifted_basis_wall_lowers_cross_oracle_strikes_into_credal_factor() {
        let obs_cfb = span("cfb-btc", 0, 10);
        let obs_cl = span("chainlink-btc", 0, 12);
        let s_cfb = span("cfb-btc", 11, 16);
        let s_cl = span("chainlink-btc", 13, 18);

        let claim_kalshi = ClaimKey {
            registry: "kalshi/market".into(),
            code: "KXBTC-95000".into(),
        };
        let claim_pmus = ClaimKey {
            registry: "polymarket-us/market".into(),
            code: "pmus-btc-95010".into(),
        };
        let min_diff = Q::from_u64(5).neg(); // x0 >= x1 - 5
        let max_diff = Q::from_u64(5); // x0 <= x1 + 5
        let predicate = ValueExpr::IfLe {
            a: Box::new(ValueExpr::Add {
                a: Box::new(ValueExpr::Input { name: "x1".into() }),
                b: Box::new(ValueExpr::Const { value: min_diff }),
            }),
            b: Box::new(ValueExpr::Input { name: "x0".into() }),
            when_le: Box::new(ValueExpr::IfLe {
                a: Box::new(ValueExpr::Input { name: "x0".into() }),
                b: Box::new(ValueExpr::Add {
                    a: Box::new(ValueExpr::Input { name: "x1".into() }),
                    b: Box::new(ValueExpr::Const { value: max_diff }),
                }),
                when_le: Box::new(ValueExpr::Const { value: Q::one() }),
                otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
            }),
            otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
        };

        let prog = Program::new(above_strike());
        let mut eg = CredalEGraph::default();
        eg.apply_clause_delta(
            clause("cfb-btc", 0, 20),
            vec![
                HyperEdge {
                    id: "r-kalshi".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::NormativeReading {
                        claim: claim_kalshi.clone(),
                        construction: None,
                        basis: Some(WallAuthority::Compiled {
                            compiler: "test".into(),
                            evidence: vec!["cfb".into()],
                        }),
                        coords: vec![obs_cfb.clone(), s_cfb.clone()],
                        alternatives: std::sync::Arc::from([CredalAlternative {
                            label: "ge".into(),
                            weight: Q::one(),
                            program: prog.clone(),
                        }]),
                    },
                },
                writes("w-kalshi", &s_cfb, "95000"),
                HyperEdge {
                    id: "basis-wall".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::SemanticWall {
                        coords: vec![obs_cfb, obs_cl.clone()],
                        predicate,
                        authority: WallAuthority::Inferred {
                            reader_version: "semarb".into(),
                            kind: "empirical cross-oracle basis".into(),
                            pairs: 64,
                            disagreements: 0,
                        },
                    },
                },
            ],
        )
        .unwrap();
        eg.apply_clause_delta(
            clause("chainlink-btc", 0, 20),
            vec![
                HyperEdge {
                    id: "r-pmus".into(),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::NormativeReading {
                        claim: claim_pmus.clone(),
                        construction: None,
                        basis: Some(WallAuthority::Compiled {
                            compiler: "test".into(),
                            evidence: vec!["chainlink".into()],
                        }),
                        coords: vec![obs_cl, s_cl.clone()],
                        alternatives: std::sync::Arc::from([CredalAlternative {
                            label: "ge".into(),
                            weight: Q::one(),
                            program: prog,
                        }]),
                    },
                },
                writes("w-pmus", &s_cl, "95010"),
            ],
        )
        .unwrap();

        let lowered = eg.lower_joint_relation(&[], &Bindings::new()).unwrap();
        assert!(lowered.unlowered.is_empty(), "got {:?}", lowered.unlowered);
        assert_eq!(
            lowered.credal_factors.len(),
            1,
            "shifted cross-oracle basis wall must emit one cross-registry credal factor"
        );
        let factor = &lowered.credal_factors[0];
        assert_eq!(factor.claims, vec![claim_kalshi, claim_pmus]);
        let rows = rows_of(&factor.allowed);
        let expected = cash(&[["0", "0"], ["1", "0"], ["1", "1"]]);
        // x1 >= 95010 and x0 >= x1 - 5 => x0 >= 95005 > 95000, so (kalshi=0, pmus=1) is IMPOSSIBLE!
        assert_eq!(rows.len(), expected.len(), "expected 3 feasible worlds excluding (0, 1)");
        for row in &expected {
            assert!(rows.contains(row), "missing feasible row");
        }
        let impossible = cash(&[["0", "1"]]);
        assert!(
            !rows.contains(&impossible[0]),
            "basis band [-5, +5] proves (kalshi=NO, pmus=YES) impossible when strikes differ by 10"
        );
    }
}
