//! Bidirectional pull–push closure, incoming-dependency coverage traces, Viterbi semiring
//! convergence, and DBSP incremental amendment recomputation (`lean/S1/CorpusClosure.lean`,
//! `reviews/sierra-centre-3a26ad9c.md` §4).
//!
//! Enforces two foundational distinctions:
//! 1. **Pull-only is unsound under external `Push` amendments** (`pullOnlyUnsoundUnderPush`):
//!    `bi_closure` computes the exact least fixed point over both `Pull(u -> v)` and incoming
//!    `Push(w -> u)` edges on arbitrary cyclic graphs (zero hop caps!).
//! 2. **Graph closure ≠ coverage of incoming `Push` edges (`sierra-centre-3a26ad9c.md` §4):**
//!    Computing closure on the held graph does NOT establish that no uncaptured external amendment
//!    lies outside the held graph. Every closure read records its incoming-edge lookups AND its
//!    [`IncomingPushCoverage`] evidence; where coverage is absent, an explicit [`OpenPremise`] is
//!    surfaced alongside the held-graph closure!

use std::collections::{BTreeMap, BTreeSet};

use dataset::coverage::CoverageClaimId;
use dataset::num_util::{q_gt, q_lt, q_to_ratio_string};
use dataset::objects::OpenPremise;
use exact::num::Q;

use crate::passage::WriterScopedSourceId;
use crate::ReadingError;

/// Directed corpus dependency graph with orthogonal `Pull` (`u` cites `v`) and `Push` (`w`
/// externally amends/overrides `u`) relations.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DependencyGraph {
    nodes: BTreeSet<WriterScopedSourceId>,
    /// `pull[u]` = set of nodes `v` cited/pulled by `u`.
    pull: BTreeMap<WriterScopedSourceId, BTreeSet<WriterScopedSourceId>>,
    /// `incoming_push[u]` = set of nodes `w` that externally amend/override `u` (`Push(w -> u)`).
    incoming_push: BTreeMap<WriterScopedSourceId, BTreeSet<WriterScopedSourceId>>,
}

impl DependencyGraph {
    pub fn new() -> Self {
        DependencyGraph::default()
    }

    pub fn add_node(&mut self, node: WriterScopedSourceId) {
        self.nodes.insert(node);
    }

    /// Record a `Pull` edge: `from` references definition/clause `target`.
    pub fn add_pull(&mut self, from: WriterScopedSourceId, target: WriterScopedSourceId) {
        self.nodes.insert(from.clone());
        self.nodes.insert(target.clone());
        self.pull.entry(from).or_default().insert(target);
    }

    /// Record a `Push` edge: `amender` externally amends/overrides/governs `target`.
    pub fn add_push(&mut self, amender: WriterScopedSourceId, target: WriterScopedSourceId) {
        self.nodes.insert(amender.clone());
        self.nodes.insert(target.clone());
        self.incoming_push
            .entry(target)
            .or_default()
            .insert(amender);
    }

    /// Remove a previously recorded `Pull` edge (`from -> target`).
    pub fn remove_pull(&mut self, from: &WriterScopedSourceId, target: &WriterScopedSourceId) {
        if let Some(set) = self.pull.get_mut(from) {
            set.remove(target);
        }
    }

    /// Remove a previously recorded `Push` edge (`amender -> target`).
    pub fn remove_push(&mut self, amender: &WriterScopedSourceId, target: &WriterScopedSourceId) {
        if let Some(set) = self.incoming_push.get_mut(target) {
            set.remove(amender);
        }
    }

    pub fn nodes(&self) -> &BTreeSet<WriterScopedSourceId> {
        &self.nodes
    }

    pub fn contains_node(&self, node: &WriterScopedSourceId) -> bool {
        self.nodes.contains(node)
    }

    pub fn pulls_of(&self, node: &WriterScopedSourceId) -> Option<&BTreeSet<WriterScopedSourceId>> {
        self.pull.get(node)
    }

    pub fn incoming_pushes_of(
        &self,
        node: &WriterScopedSourceId,
    ) -> Option<&BTreeSet<WriterScopedSourceId>> {
        self.incoming_push.get(node)
    }
}

/// Positive MECE coverage evidence establishing whether the held [`DependencyGraph`] includes all
/// eligible incoming governing sources (`Push` authorities) for a question at the current cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IncomingPushCoverage {
    /// At `permitted_step`, coverage claims certify that all eligible sources from every governing
    /// authority that can push onto the question's authorities are present in the held graph.
    Covered {
        governing_authorities: BTreeSet<String>,
        coverage_claim_ids: Vec<CoverageClaimId>,
        permitted_step: u64,
    },
    /// Coverage is missing for one or more governing authorities: an uncaptured external amendment
    /// outside the held graph cannot be excluded!
    Uncovered {
        missing_authorities: Vec<String>,
        acquisition_job: String,
    },
}

/// Complete trace of one bidirectional closure computation, recording every read edge and
/// incoming-push coverage evidence so DBSP incremental updates know every affected question.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureResult {
    pub roots: BTreeSet<WriterScopedSourceId>,
    /// Exact least fixed point over `Pull ∪ incoming_push` on the held graph.
    pub closed_nodes: BTreeSet<WriterScopedSourceId>,
    /// Nodes whose incoming `Push` edge sets were read during closure (used by DBSP invalidation!).
    pub incoming_push_reads: BTreeSet<WriterScopedSourceId>,
    /// Pull edges traversed during closure.
    pub pull_edges_traversed: BTreeSet<(WriterScopedSourceId, WriterScopedSourceId)>,
    /// Incoming push edges traversed during closure (`(amender, target)`).
    pub push_edges_traversed: BTreeSet<(WriterScopedSourceId, WriterScopedSourceId)>,
    pub incoming_coverage: IncomingPushCoverage,
    /// Open premises surfaced when `incoming_coverage` is `Uncovered` (or omits an authority in `closed_nodes`).
    pub open_premises: Vec<OpenPremise>,
}

impl ClosureResult {
    /// True ONLY when every governing authority touched by `closed_nodes` is covered by attested
    /// `IncomingPushCoverage` (zero uncaptured incoming-amendment open premises!).
    pub fn licenses_full_corpus_closure(&self) -> bool {
        self.open_premises.is_empty()
    }
}

/// Compute exact least fixed point bidirectional pull–push closure (`bidirectionalClosureExact`).
///
/// Terminates in at most `|V|` iterations on arbitrary cyclic graphs with zero hop caps.
pub fn bi_closure(
    graph: &DependencyGraph,
    roots: &[WriterScopedSourceId],
    incoming_coverage: IncomingPushCoverage,
) -> ClosureResult {
    let root_set: BTreeSet<WriterScopedSourceId> = roots.iter().cloned().collect();
    let mut closed = root_set.clone();
    let mut frontier: Vec<WriterScopedSourceId> = root_set.iter().cloned().collect();
    let mut incoming_push_reads: BTreeSet<WriterScopedSourceId> = BTreeSet::new();
    let mut pull_edges_traversed = BTreeSet::new();
    let mut push_edges_traversed = BTreeSet::new();

    while let Some(u) = frontier.pop() {
        // Record that we inspected incoming push edges for `u` (even if empty — empty lookup!).
        incoming_push_reads.insert(u.clone());
        if let Some(pulled) = graph.pulls_of(&u) {
            for v in pulled {
                pull_edges_traversed.insert((u.clone(), v.clone()));
                if closed.insert(v.clone()) {
                    frontier.push(v.clone());
                }
            }
        }
        if let Some(pushers) = graph.incoming_pushes_of(&u) {
            for w in pushers {
                push_edges_traversed.insert((w.clone(), u.clone()));
                if closed.insert(w.clone()) {
                    frontier.push(w.clone());
                }
            }
        }
    }

    let mut open_premises = Vec::new();
    // Sierra c1ddd7d §2: An empty held graph or an unadmitted root CANNOT license full-corpus closure!
    let missing_roots: Vec<String> = root_set
        .iter()
        .filter(|r| !graph.contains_node(r))
        .map(|r| format!("{}/{}/{}", r.authority, r.source_key, r.version_id))
        .collect();
    if !missing_roots.is_empty() {
        open_premises.push(OpenPremise {
            premise: format!(
                "closure roots absent from admitted dependency graph: {:?}",
                missing_roots
            ),
            job: format!("admit missing root source versions: {:?}", missing_roots),
        });
    }
    match &incoming_coverage {
        IncomingPushCoverage::Covered {
            governing_authorities,
            coverage_claim_ids,
            ..
        } => {
            if coverage_claim_ids.is_empty() {
                open_premises.push(OpenPremise {
                    premise: "incoming push coverage cites zero coverage claims".to_owned(),
                    job: "attach attested coverage claim for governing authorities".to_owned(),
                });
            }
            let uncovered_authorities: Vec<String> = closed
                .iter()
                .map(|n| n.authority.clone())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .filter(|auth| !governing_authorities.contains(auth))
                .collect();
            if !uncovered_authorities.is_empty() {
                open_premises.push(OpenPremise {
                    premise: format!(
                        "incoming push coverage does not cover authorities: {:?}",
                        uncovered_authorities
                    ),
                    job: format!(
                        "acquire governing amendment coverage for authorities {:?}",
                        uncovered_authorities
                    ),
                });
            }
        }
        IncomingPushCoverage::Uncovered {
            missing_authorities,
            acquisition_job,
        } => {
            open_premises.push(OpenPremise {
                premise: format!(
                    "uncovered incoming push dependencies for authorities: {:?}",
                    missing_authorities
                ),
                job: acquisition_job.clone(),
            });
        }
    }

    ClosureResult {
        roots: root_set,
        closed_nodes: closed,
        incoming_push_reads,
        pull_edges_traversed,
        push_edges_traversed,
        incoming_coverage,
        open_premises,
    }
}

/// Pull-only closure (exposed STRICTLY for the `pullOnlyUnsoundUnderPush` failing control!).
pub fn pull_only_closure(
    graph: &DependencyGraph,
    roots: &[WriterScopedSourceId],
) -> BTreeSet<WriterScopedSourceId> {
    let mut closed: BTreeSet<WriterScopedSourceId> = roots.iter().cloned().collect();
    let mut frontier: Vec<WriterScopedSourceId> = closed.iter().cloned().collect();
    while let Some(u) = frontier.pop() {
        if let Some(pulled) = graph.pulls_of(&u) {
            for v in pulled {
                if closed.insert(v.clone()) {
                    frontier.push(v.clone());
                }
            }
        }
    }
    closed
}

/// Exact rational Viterbi max-product semiring reachability converging in `<= |V|` rounds on
/// arbitrary cyclic dependency graphs (`viterbiSemiringFixpointConvergence`).
pub fn viterbi_reachability(
    graph: &DependencyGraph,
    roots: &[WriterScopedSourceId],
    edge_weights: &BTreeMap<(WriterScopedSourceId, WriterScopedSourceId), Q>,
) -> Result<BTreeMap<WriterScopedSourceId, Q>, ReadingError> {
    let q0 = Q::zero();
    let q1 = Q::one();
    for ((u, v), w) in edge_weights {
        if q_lt(w, &q0) || q_gt(w, &q1) {
            return Err(ReadingError::InvalidProbability {
                detail: format!(
                    "Viterbi edge weight ({}/{} -> {}/{}) = {} outside [0, 1]",
                    u.authority,
                    u.source_key,
                    v.authority,
                    v.source_key,
                    q_to_ratio_string(w)
                ),
            });
        }
    }

    let mut scores: BTreeMap<WriterScopedSourceId, Q> = BTreeMap::new();
    for r in roots {
        scores.insert(r.clone(), Q::one());
    }

    let max_rounds = graph.nodes().len() + 1;
    for _ in 0..max_rounds {
        let mut changed = false;
        let current: Vec<(WriterScopedSourceId, Q)> =
            scores.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        for (u, su) in current {
            if let Some(pulled) = graph.pulls_of(&u) {
                for v in pulled {
                    if let Some(w) = edge_weights.get(&(u.clone(), v.clone())) {
                        let cand = su.mul(w);
                        let prev = scores.get(v);
                        if prev.is_none_or(|p| q_gt(&cand, p)) {
                            scores.insert(v.clone(), cand);
                            changed = true;
                        }
                    }
                }
            }
            if let Some(pushers) = graph.incoming_pushes_of(&u) {
                for w_node in pushers {
                    if let Some(w) = edge_weights.get(&(w_node.clone(), u.clone())) {
                        let cand = su.mul(w);
                        let prev = scores.get(w_node);
                        if prev.is_none_or(|p| q_gt(&cand, p)) {
                            scores.insert(w_node.clone(), cand);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(scores)
}

/// Summary of one DBSP incremental amendment step (`dbspBilinearJoinIncremental`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DbspDeltaReport {
    pub recomputed_questions: Vec<String>,
    pub preserved_zero_work_questions: Vec<String>,
}

/// Incremental DBSP closure & answer index: when a delta changes a set of nodes or incoming push
/// edges, recomputes ONLY questions whose closure or incoming-push read trace intersects the delta,
/// matching independent from-scratch evaluation bit-for-bit!
#[derive(Debug, Clone)]
pub struct DbspClosureIndex<V> {
    entries: BTreeMap<String, (Vec<WriterScopedSourceId>, ClosureResult, V)>,
}

impl<V> Default for DbspClosureIndex<V> {
    fn default() -> Self {
        DbspClosureIndex {
            entries: BTreeMap::new(),
        }
    }
}

impl<V: Clone + PartialEq> DbspClosureIndex<V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert_question(
        &mut self,
        question_id: impl Into<String>,
        roots: Vec<WriterScopedSourceId>,
        graph: &DependencyGraph,
        coverage: IncomingPushCoverage,
        eval: impl FnOnce(&ClosureResult) -> V,
    ) {
        let closure = bi_closure(graph, &roots, coverage);
        let value = eval(&closure);
        self.entries
            .insert(question_id.into(), (roots, closure, value));
    }

    pub fn get(&self, question_id: &str) -> Option<(&ClosureResult, &V)> {
        self.entries.get(question_id).map(|(_, c, v)| (c, v))
    }

    /// Incrementally update affected questions when `changed_nodes` (modified payloads, revised
    /// pull edges, or targets receiving a new incoming `Push` edge!) or `coverage_changed` fires.
    pub fn apply_delta(
        &mut self,
        changed_nodes: &BTreeSet<WriterScopedSourceId>,
        new_graph: &DependencyGraph,
        new_coverage: &IncomingPushCoverage,
        coverage_changed: bool,
        mut eval: impl FnMut(&ClosureResult) -> V,
    ) -> DbspDeltaReport {
        let mut recomputed_questions = Vec::new();
        let mut preserved_zero_work_questions = Vec::new();

        for (qid, (roots, closure, val)) in &mut self.entries {
            let touches_closure = closure
                .closed_nodes
                .iter()
                .any(|n| changed_nodes.contains(n));
            let touches_incoming_read = closure
                .incoming_push_reads
                .iter()
                .any(|n| changed_nodes.contains(n));
            if coverage_changed || touches_closure || touches_incoming_read {
                let fresh = bi_closure(new_graph, roots, new_coverage.clone());
                *val = eval(&fresh);
                *closure = fresh;
                recomputed_questions.push(qid.clone());
            } else {
                preserved_zero_work_questions.push(qid.clone());
            }
        }

        DbspDeltaReport {
            recomputed_questions,
            preserved_zero_work_questions,
        }
    }

    /// Incrementally invalidate and recompute affected cyclic closures from explicit graph edge
    /// additions/removals (`added_pulls`, `removed_pulls`, `added_pushes`, `removed_pushes`) plus
    /// modified node payloads, matching cold `bi_closure` recomputation bit-for-bit!
    #[allow(clippy::too_many_arguments)]
    pub fn apply_edge_delta(
        &mut self,
        modified_nodes: &BTreeSet<WriterScopedSourceId>,
        added_pulls: &[(WriterScopedSourceId, WriterScopedSourceId)],
        removed_pulls: &[(WriterScopedSourceId, WriterScopedSourceId)],
        added_pushes: &[(WriterScopedSourceId, WriterScopedSourceId)],
        removed_pushes: &[(WriterScopedSourceId, WriterScopedSourceId)],
        new_graph: &DependencyGraph,
        new_coverage: &IncomingPushCoverage,
        coverage_changed: bool,
        eval: impl FnMut(&ClosureResult) -> V,
    ) -> DbspDeltaReport {
        let mut changed = modified_nodes.clone();
        for (from, target) in added_pulls.iter().chain(removed_pulls.iter()) {
            changed.insert(from.clone());
            changed.insert(target.clone());
        }
        for (amender, target) in added_pushes.iter().chain(removed_pushes.iter()) {
            changed.insert(amender.clone());
            changed.insert(target.clone());
        }
        self.apply_delta(&changed, new_graph, new_coverage, coverage_changed, eval)
    }
}
