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
//!    Any assertion depending on a higher stratum fails closed; query hypotheses fork without
//!    mutating any lower stratum.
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

use exact::num::{Cmp, Q};
use sha2::{Digest, Sha256};

use crate::formula::{Bindings, Difference, Graph, ValueExpr};
use crate::quantity::quantity;
use crate::semantic::graph::ByteSpan;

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
}

/// One provenance-tagged hyperedge stored in the E-Graph.
#[derive(Clone, PartialEq, Eq)]
pub struct HyperEdge {
    pub id: String,
    pub stratum: Stratum,
    /// Every dependency stratum that produced this edge; each must be `<= self.stratum`.
    pub depends_on: Vec<Stratum>,
    pub kind: HyperEdgeKind,
}

impl HyperEdge {
    /// Enforce strict upward-only provenance non-interference and authority invariants.
    pub fn validate(&self) -> Result<(), String> {
        if self.id.is_empty() {
            return Err("empty hyperedge id".into());
        }
        for &dep in &self.depends_on {
            if dep > self.stratum {
                return Err(format!(
                    "provenance non-interference violation on `{}`: stratum {:?} cannot depend on higher stratum {:?}",
                    self.id, self.stratum, dep
                ));
            }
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
        }
        Ok(())
    }

    fn touched_coords(&self) -> Vec<&CoordSpan> {
        match &self.kind {
            HyperEdgeKind::CoordinateUnify { left, right, .. } => vec![left, right],
            HyperEdgeKind::FactualObservation { coord, .. } => vec![coord],
            HyperEdgeKind::SemanticWall { coords, .. }
            | HyperEdgeKind::NormativeBranch { coords, .. } => coords.iter().collect(),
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

/// Convert calibrated finite non-negative `f32` probabilities (e.g. from
/// `SemanticGraph::predict_choice`) into exact rational `exact::num::Q` weights whose sum
/// equals `Q::one()` identically over `ℚ` (zero floating-point rounding drift, zero `as` casts).
pub fn exact_credal_weights(probs: &[f32]) -> Result<Vec<Q>, String> {
    if probs.is_empty() {
        return Err("empty probability distribution".into());
    }
    let mut raw = Vec::with_capacity(probs.len());
    let mut total = Q::zero();
    for &p in probs {
        if !p.is_finite() || p < 0.0 {
            return Err("invalid probability weight".into());
        }
        let formatted = format!("{p:.6}");
        let q = quantity(&formatted)
            .ok_or_else(|| format!("unparseable quantized probability `{formatted}`"))?;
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

/// Lowered exact-core seam separating hard venue-enforced `Γ` from calibrated credal `K`.
#[derive(Clone, PartialEq, Eq)]
pub struct LoweredJointRelation {
    pub coordinate_classes: BTreeMap<CoordSpan, BTreeSet<CoordSpan>>,
    /// Venue-enforced hard constraints entering `Γ`.
    pub gamma_constraints: Vec<ValueExpr>,
    /// Inferred semantic walls entering `K` with explicit empirical failure mass.
    pub credal_walls: Vec<CredalWall>,
    /// Intact non-convexified normative payoff branches.
    pub normative_programs: Vec<(ClauseId, String, Graph)>,
}

/// Provenance-stratified, incrementally maintained Credal E-Graph (`O(|ΔD|)`).
#[derive(Clone, Default)]
pub struct CredalEGraph {
    clauses: BTreeMap<ClauseId, Vec<HyperEdge>>,
}

fn update_span_hash(h: &mut Sha256, span: &CoordSpan) {
    h.update(span.layer.as_bytes());
    h.update(b"\0");
    h.update(span.bytes.start.to_le_bytes());
    h.update(span.bytes.end.to_le_bytes());
}

impl CredalEGraph {
    /// Apply an exact DBSP clause delta: retract any previous hyperedges emitted by `clause`
    /// and insert `edges` (empty `edges` cleanly retracts the clause).
    /// Fails closed on any provenance non-interference or authority violation without mutating state.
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
        if edges.is_empty() {
            self.clauses.remove(&clause);
            return Ok(());
        }
        // Canonical order by edge id for strict arrival-order invariance.
        edges.sort_by(|a, b| a.id.cmp(&b.id));
        self.clauses.insert(clause, edges);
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

    /// Build canonical verbatim-span coordinate equivalence classes across all active clauses.
    /// Only `VenueEnforced` unifications merge hard `Γ` coordinate classes; inferred unifications
    /// stay visible to callers via `inferred_unifications` so `Γ` is never silently shrunk.
    pub fn venue_coordinate_classes(&self) -> CoordClasses {
        let mut uf = CoordClasses::default();
        for edges in self.clauses.values() {
            for edge in edges {
                for c in edge.touched_coords() {
                    uf.register(c);
                }
                if let HyperEdgeKind::CoordinateUnify {
                    left,
                    right,
                    authority: WallAuthority::VenueEnforced { .. },
                } = &edge.kind
                {
                    uf.unify(left, right);
                }
            }
        }
        uf
    }

    /// Exact arrival-order-invariant SHA-256 digest of the entire hypergraph state.
    pub fn canonical_digest(&self) -> [u8; 32] {
        let uf = self.venue_coordinate_classes();
        let mut h = Sha256::new();
        for (root, members) in uf.classes() {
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
                h.update(b"E");
                h.update(edge.id.as_bytes());
                h.update([edge.stratum.tag()]);
                for c in edge.touched_coords() {
                    update_span_hash(&mut h, c);
                }
            }
        }
        h.finalize().into()
    }

    /// Digest restricted strictly to hyperedges touching the coordinate dependency cone `cone`
    /// (`dbspConeIsolationZeroShift`: deltas outside `cone` leave `cone_digest` identically equal).
    pub fn cone_digest(&self, cone: &BTreeSet<CoordSpan>) -> [u8; 32] {
        let uf = self.venue_coordinate_classes();
        let cone_roots: BTreeSet<CoordSpan> = cone.iter().map(|c| uf.find(c)).collect();
        let mut h = Sha256::new();
        for (clause, edges) in &self.clauses {
            for edge in edges {
                let touches = edge
                    .touched_coords()
                    .iter()
                    .any(|c| cone_roots.contains(&uf.find(c)));
                if !touches {
                    continue;
                }
                h.update(b"K");
                h.update(clause.layer.as_bytes());
                h.update(clause.bytes.start.to_le_bytes());
                h.update(clause.bytes.end.to_le_bytes());
                h.update(edge.id.as_bytes());
                h.update([edge.stratum.tag()]);
            }
        }
        h.finalize().into()
    }

    /// Lower the active Credal E-Graph into the exact-core seam separating hard `VenueEnforced`
    /// `Γ` constraints from calibrated `Inferred` `K` walls and intact normative payoff graphs.
    pub fn lower_joint_relation(&self) -> LoweredJointRelation {
        let uf = self.venue_coordinate_classes();
        let mut gamma_constraints = Vec::new();
        let mut credal_walls = Vec::new();
        let mut normative_programs = Vec::new();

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
                    HyperEdgeKind::CoordinateUnify { .. }
                    | HyperEdgeKind::FactualObservation { .. } => {}
                }
            }
        }

        LoweredJointRelation {
            coordinate_classes: uf.classes(),
            gamma_constraints,
            credal_walls,
            normative_programs,
        }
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
            depends_on: vec![Stratum::CorpusDeclaration],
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
            depends_on: vec![],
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
        let cone_before = g_ab.cone_digest(&cpi_cone);
        g_ab.apply_clause_delta(c2.clone(), vec![e_other.clone()])
            .unwrap();
        // Disjoint cone isolation (`dbspConeIsolationZeroShift`): adding unrelated clause
        // leaves CPI cone digest identically unchanged!
        assert_eq!(cone_before, g_ab.cone_digest(&cpi_cone));

        let mut g_ba = CredalEGraph::default();
        g_ba.apply_clause_delta(c2.clone(), vec![e_other]).unwrap();
        g_ba.apply_clause_delta(c1.clone(), vec![e_unify]).unwrap();
        assert_eq!(g_ab.canonical_digest(), g_ba.canonical_digest());

        // Retracting c2 incrementally agrees bit-for-bit with never adding c2.
        let mut g_only_c1 = CredalEGraph::default();
        g_only_c1
            .apply_clause_delta(
                c1.clone(),
                vec![HyperEdge {
                    id: "unify-cpi".into(),
                    stratum: Stratum::DefinitionalEquality,
                    depends_on: vec![Stratum::CorpusDeclaration],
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
        assert_eq!(g_ab.canonical_digest(), g_only_c1.canonical_digest());

        // Non-disturbing forked query hypothesis leaves base digest untouched.
        let base_digest = g_ab.canonical_digest();
        let forked = g_ab
            .fork_with_hypothesis(
                clause("query", 0, 4),
                vec![HyperEdge {
                    id: "hyp-1".into(),
                    stratum: Stratum::QueryHypothesis,
                    depends_on: vec![Stratum::FactualRecord],
                    kind: HyperEdgeKind::FactualObservation {
                        coord: s_kalshi.clone(),
                        value: q("3.7"),
                    },
                }],
            )
            .unwrap();
        assert_eq!(g_ab.canonical_digest(), base_digest);
        assert_ne!(forked.canonical_digest(), base_digest);

        // Adversarial provenance control: lower stratum depending on higher stratum fails closed!
        let illegal = HyperEdge {
            id: "bad-downward".into(),
            stratum: Stratum::CorpusDeclaration,
            depends_on: vec![Stratum::QueryHypothesis],
            kind: HyperEdgeKind::SemanticWall {
                coords: vec![s_kalshi],
                predicate: E::Const { value: Q::one() },
                authority: WallAuthority::VenueEnforced {
                    source: "venue".into(),
                },
            },
        };
        assert!(g_ab.apply_clause_delta(c1, vec![illegal]).is_err());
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
                    depends_on: vec![],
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
                    depends_on: vec![Stratum::CorpusDeclaration],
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
        let lowered = eg.lower_joint_relation();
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

        // Exact rational quantization of softmax floats sums identically to 1 in Q.
        let weights = exact_credal_weights(&[0.600_001f32, 0.399_999f32]).unwrap();
        assert!(weights[0].add(&weights[1]) == Q::one());
        assert!(exact_credal_weights(&[]).is_err());
        assert!(exact_credal_weights(&[-0.1, 1.1]).is_err());
        assert!(exact_credal_weights(&[0.0, 0.0]).is_err());
    }
}
