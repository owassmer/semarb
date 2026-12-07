//! Versioned dependency graph, signed DBSP delta integration & snapshot reconciliation,
//! bidirectional pull+push reachability closure, Rule 5.3(n)(vii)-clean chosen-leg-set tracking,
//! and bounded without-replacement slot rotation (`2026-12-07-capture.md` §§1, 3.4, 3.5).
//!
//! Theorems directly realized here:
//! - `dbspInverseLaw` / `dbspLinearOperatorInvariance`: signed multiplicity state + exact diff
//!   against independent snapshots (never masking a withheld insert/remove or negative imbalance).
//! - `bidirectionalClosureExact` / `pullOnlyUnsoundUnderPush` / `closureFormsGrothendieckOperator`:
//!   exact fixed-point reachability following both outgoing pull references and incoming push
//!   dependencies, plus explicit missing-edge and open-push-scope frontiers (`unreadMassCredalWidening`).
//! - `worZeroHitDepletion`: deterministic permutation without replacement over a frozen versioned
//!   finite population, emitting [`RotationStatement`] per turn.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use sha2::{Digest as _, Sha256};
use tape::record::{Digest, Seq, StreamId};

use crate::capture::plan::ChosenSetSignal;
use crate::capture::statements::{
    EncodedGraphDelta, FrontierStatement, MissingDependency, RotationStatement,
};

/// Canonical root hash predicate on the tape (`2026-12-07-capture.md` §3.4):
/// first 8 bytes of `SHA-256(key)` interpreted big-endian.
pub fn hash_key_u64(key: &str) -> u64 {
    let digest = Sha256::digest(key.as_bytes());
    let mut head = [0u8; 8];
    head.copy_from_slice(&digest[..8]);
    u64::from_be_bytes(head)
}

/// Whether `key` belongs to the reproducible hash class `H(key) mod modulus == remainder`.
pub fn in_hash_class(key: &str, modulus: u64, remainder: u64) -> bool {
    if modulus == 0 || remainder >= modulus {
        return false;
    }
    hash_key_u64(key) % modulus == remainder
}

/// Canonical digest over a sorted set of subject identifiers.
pub fn subjects_digest(subjects: &BTreeSet<String>) -> Digest {
    let mut hasher = Sha256::new();
    let count = u64::try_from(subjects.len()).expect("subject count fits u64");
    hasher.update(count.to_le_bytes());
    for subject in subjects {
        let len = u64::try_from(subject.len()).expect("subject len fits u64");
        hasher.update(len.to_le_bytes());
        hasher.update(subject.as_bytes());
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&hasher.finalize());
    Digest(out)
}

// --- Signed DBSP graph & independent snapshot reconciliation -------------------------------------

/// An edge key `(from, relation, to)` in the versioned dependency graph.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EdgeKey {
    pub from: String,
    pub relation: String,
    pub to: String,
}

/// A signed DBSP change against [`VersionedGraph`].
///
/// Multiplicity changes obey `I(D(s)) = s` exactly: an insertion (`+1`) followed by its removal
/// (`-1`) cancels back to 0, while a missing change leaves an observable multiplicity discrepancy
/// on reconciliation against an independent snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphDelta {
    Node {
        id: String,
        weight: i64,
    },
    /// Outgoing pull reference: `from` depends on `to` via `relation` (e.g. combo -> leg, market -> event).
    PullEdge {
        from: String,
        relation: String,
        to: String,
        weight: i64,
    },
    /// Incoming push dependency: `authority` governs `target` via `relation` (e.g. override notice -> market).
    PushDependency {
        authority: String,
        relation: String,
        target: String,
        weight: i64,
    },
    /// Mark a scope as having open (unestablished) incoming push coverage.
    MarkPushScopeOpen {
        scope: String,
        reason: String,
    },
    /// Discharge open push coverage on `scope` once a complete authoritative projection is established.
    ClosePushScope {
        scope: String,
    },
}

impl GraphDelta {
    pub fn insert_node(id: impl Into<String>) -> Self {
        Self::Node {
            id: id.into(),
            weight: 1,
        }
    }

    pub fn remove_node(id: impl Into<String>) -> Self {
        Self::Node {
            id: id.into(),
            weight: -1,
        }
    }

    pub fn insert_pull_edge(
        from: impl Into<String>,
        relation: impl Into<String>,
        to: impl Into<String>,
    ) -> Self {
        Self::PullEdge {
            from: from.into(),
            relation: relation.into(),
            to: to.into(),
            weight: 1,
        }
    }

    pub fn remove_pull_edge(
        from: impl Into<String>,
        relation: impl Into<String>,
        to: impl Into<String>,
    ) -> Self {
        Self::PullEdge {
            from: from.into(),
            relation: relation.into(),
            to: to.into(),
            weight: -1,
        }
    }

    pub fn insert_push_dep(
        authority: impl Into<String>,
        relation: impl Into<String>,
        target: impl Into<String>,
    ) -> Self {
        Self::PushDependency {
            authority: authority.into(),
            relation: relation.into(),
            target: target.into(),
            weight: 1,
        }
    }

    pub fn remove_push_dep(
        authority: impl Into<String>,
        relation: impl Into<String>,
        target: impl Into<String>,
    ) -> Self {
        Self::PushDependency {
            authority: authority.into(),
            relation: relation.into(),
            target: target.into(),
            weight: -1,
        }
    }

    pub fn to_encoded(&self) -> EncodedGraphDelta {
        match self {
            GraphDelta::Node { id, weight } => EncodedGraphDelta::Node {
                id: id.clone(),
                weight: *weight,
            },
            GraphDelta::PullEdge {
                from,
                relation,
                to,
                weight,
            } => EncodedGraphDelta::PullEdge {
                from: from.clone(),
                relation: relation.clone(),
                to: to.clone(),
                weight: *weight,
            },
            GraphDelta::PushDependency {
                authority,
                relation,
                target,
                weight,
            } => EncodedGraphDelta::PushDependency {
                authority: authority.clone(),
                relation: relation.clone(),
                target: target.clone(),
                weight: *weight,
            },
            GraphDelta::MarkPushScopeOpen { scope, reason } => {
                EncodedGraphDelta::MarkPushScopeOpen {
                    scope: scope.clone(),
                    reason: reason.clone(),
                }
            }
            GraphDelta::ClosePushScope { scope } => EncodedGraphDelta::ClosePushScope {
                scope: scope.clone(),
            },
        }
    }

    pub fn from_encoded(encoded: &EncodedGraphDelta) -> Self {
        match encoded {
            EncodedGraphDelta::Node { id, weight } => GraphDelta::Node {
                id: id.clone(),
                weight: *weight,
            },
            EncodedGraphDelta::PullEdge {
                from,
                relation,
                to,
                weight,
            } => GraphDelta::PullEdge {
                from: from.clone(),
                relation: relation.clone(),
                to: to.clone(),
                weight: *weight,
            },
            EncodedGraphDelta::PushDependency {
                authority,
                relation,
                target,
                weight,
            } => GraphDelta::PushDependency {
                authority: authority.clone(),
                relation: relation.clone(),
                target: target.clone(),
                weight: *weight,
            },
            EncodedGraphDelta::MarkPushScopeOpen { scope, reason } => {
                GraphDelta::MarkPushScopeOpen {
                    scope: scope.clone(),
                    reason: reason.clone(),
                }
            }
            EncodedGraphDelta::ClosePushScope { scope } => GraphDelta::ClosePushScope {
                scope: scope.clone(),
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphError(pub String);

impl fmt::Display for GraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "graph error: {}", self.0)
    }
}

impl std::error::Error for GraphError {}

/// An independent full snapshot of a catalog/dependency graph at a covered checkpoint cut.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GraphSnapshot {
    pub nodes: BTreeSet<String>,
    pub pull_edges: BTreeSet<EdgeKey>,
    pub push_deps: BTreeSet<EdgeKey>,
}

/// First-class discrepancy surfaced when reconciling integrated signed deltas against a snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphDiscrepancy {
    NodeMultiplicity {
        id: String,
        integrated: i64,
        snapshot: i64,
    },
    PullEdgeMultiplicity {
        edge: EdgeKey,
        integrated: i64,
        snapshot: i64,
    },
    PushDepMultiplicity {
        edge: EdgeKey,
        integrated: i64,
        snapshot: i64,
    },
}

/// Output of exact bidirectional pull+push reachability closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureResult {
    pub roots: BTreeSet<String>,
    /// Exact bidirectional closure under outgoing pull edges AND incoming push dependencies.
    pub reached: BTreeSet<String>,
    /// Pull-only closure (kept explicitly to witness `pullOnlyUnsoundUnderPush` gaps).
    pub pull_only_reached: BTreeSet<String>,
    /// Known missing dependencies referenced by roots or edges whose targets are absent.
    pub frontier_missing: Vec<MissingDependency>,
    /// Open push-coverage scopes intersecting `reached`.
    pub open_push_scopes: Vec<String>,
    /// Canonical digest of `reached`.
    pub desired_scope_digest: Digest,
}

impl ClosureResult {
    pub fn to_frontier_statement(
        &self,
        applied_cut: Seq,
        active_subjects: &BTreeSet<String>,
    ) -> FrontierStatement {
        FrontierStatement {
            applied_cut,
            desired_scope_digest: self.desired_scope_digest,
            active_scope_digest: subjects_digest(active_subjects),
            known_missing: self.frontier_missing.clone(),
            open_push_scopes: self.open_push_scopes.clone(),
        }
    }
}

/// Versioned signed-relation graph maintained by the single supervisor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VersionedGraph {
    version: u64,
    applied_cut: Seq,
    nodes: BTreeMap<String, i64>,
    pull_edges: BTreeMap<EdgeKey, i64>,
    push_deps: BTreeMap<EdgeKey, i64>,
    open_push_scopes: BTreeMap<String, String>,
}

impl Default for VersionedGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl VersionedGraph {
    pub fn new() -> Self {
        Self {
            version: 0,
            applied_cut: Seq(0),
            nodes: BTreeMap::new(),
            pull_edges: BTreeMap::new(),
            push_deps: BTreeMap::new(),
            open_push_scopes: BTreeMap::new(),
        }
    }

    pub fn version(&self) -> u64 {
        self.version
    }

    pub fn applied_cut(&self) -> Seq {
        self.applied_cut
    }

    /// Pre-validate a batch of signed deltas in `O(|deltas| log |graph|)` touching ONLY affected
    /// keys with ZERO full-graph clone. Returns `Err` iff version or any touched multiplicity
    /// would overflow.
    pub fn validate_batch(&self, deltas: &[GraphDelta]) -> Result<(), GraphError> {
        let _ = self
            .version
            .checked_add(1)
            .ok_or_else(|| GraphError("graph version overflowed u64".to_owned()))?;
        let mut staged_nodes: BTreeMap<String, i64> = BTreeMap::new();
        let mut staged_pulls: BTreeMap<EdgeKey, i64> = BTreeMap::new();
        let mut staged_pushes: BTreeMap<EdgeKey, i64> = BTreeMap::new();
        for delta in deltas {
            match delta {
                GraphDelta::Node { id, weight } => {
                    stage_signed(&self.nodes, &mut staged_nodes, id.clone(), *weight)?;
                }
                GraphDelta::PullEdge {
                    from,
                    relation,
                    to,
                    weight,
                } => {
                    stage_signed(
                        &self.pull_edges,
                        &mut staged_pulls,
                        EdgeKey {
                            from: from.clone(),
                            relation: relation.clone(),
                            to: to.clone(),
                        },
                        *weight,
                    )?;
                }
                GraphDelta::PushDependency {
                    authority,
                    relation,
                    target,
                    weight,
                } => {
                    stage_signed(
                        &self.push_deps,
                        &mut staged_pushes,
                        EdgeKey {
                            from: authority.clone(),
                            relation: relation.clone(),
                            to: target.clone(),
                        },
                        *weight,
                    )?;
                }
                GraphDelta::MarkPushScopeOpen { .. } | GraphDelta::ClosePushScope { .. } => {}
            }
        }
        Ok(())
    }

    /// Integrate one batch of signed changes at `cut` **atomically**, advancing the graph version.
    ///
    /// If ANY delta in the batch overflows `i64` (or `version` overflows `u64`), `Err` is
    /// returned with ZERO mutations applied to nodes, edges, open push scopes, version, or cut.
    pub fn apply_batch(&mut self, cut: Seq, deltas: &[GraphDelta]) -> Result<(), GraphError> {
        let next_version = self
            .version
            .checked_add(1)
            .ok_or_else(|| GraphError("graph version overflowed u64".to_owned()))?;

        // Stage ONLY keys touched by `deltas` in O(|deltas| log |graph|) so failure leaves `self`
        // bit-for-bit untouched.
        let mut staged_nodes: BTreeMap<String, i64> = BTreeMap::new();
        let mut staged_pulls: BTreeMap<EdgeKey, i64> = BTreeMap::new();
        let mut staged_pushes: BTreeMap<EdgeKey, i64> = BTreeMap::new();
        let mut staged_scopes: BTreeMap<String, Option<String>> = BTreeMap::new();

        for delta in deltas {
            match delta {
                GraphDelta::Node { id, weight } => {
                    stage_signed(&self.nodes, &mut staged_nodes, id.clone(), *weight)?;
                }
                GraphDelta::PullEdge {
                    from,
                    relation,
                    to,
                    weight,
                } => {
                    stage_signed(
                        &self.pull_edges,
                        &mut staged_pulls,
                        EdgeKey {
                            from: from.clone(),
                            relation: relation.clone(),
                            to: to.clone(),
                        },
                        *weight,
                    )?;
                }
                GraphDelta::PushDependency {
                    authority,
                    relation,
                    target,
                    weight,
                } => {
                    stage_signed(
                        &self.push_deps,
                        &mut staged_pushes,
                        EdgeKey {
                            from: authority.clone(),
                            relation: relation.clone(),
                            to: target.clone(),
                        },
                        *weight,
                    )?;
                }
                GraphDelta::MarkPushScopeOpen { scope, reason } => {
                    staged_scopes.insert(scope.clone(), Some(reason.clone()));
                }
                GraphDelta::ClosePushScope { scope } => {
                    staged_scopes.insert(scope.clone(), None);
                }
            }
        }

        // All checks succeeded: commit atomically!
        commit_staged(&mut self.nodes, staged_nodes);
        commit_staged(&mut self.pull_edges, staged_pulls);
        commit_staged(&mut self.push_deps, staged_pushes);
        for (scope, update) in staged_scopes {
            match update {
                Some(reason) => {
                    self.open_push_scopes.insert(scope, reason);
                }
                None => {
                    self.open_push_scopes.remove(&scope);
                }
            }
        }
        self.version = next_version;
        self.applied_cut = cut;
        Ok(())
    }

    /// Integrate a single signed delta using checked integer arithmetic (`I(D(s)) = s`).
    pub fn apply_delta(&mut self, delta: &GraphDelta) -> Result<(), GraphError> {
        match delta {
            GraphDelta::Node { id, weight } => add_signed(&mut self.nodes, id.clone(), *weight),
            GraphDelta::PullEdge {
                from,
                relation,
                to,
                weight,
            } => add_signed(
                &mut self.pull_edges,
                EdgeKey {
                    from: from.clone(),
                    relation: relation.clone(),
                    to: to.clone(),
                },
                *weight,
            ),
            GraphDelta::PushDependency {
                authority,
                relation,
                target,
                weight,
            } => add_signed(
                &mut self.push_deps,
                EdgeKey {
                    from: authority.clone(),
                    relation: relation.clone(),
                    to: target.clone(),
                },
                *weight,
            ),
            GraphDelta::MarkPushScopeOpen { scope, reason } => {
                self.open_push_scopes.insert(scope.clone(), reason.clone());
                Ok(())
            }
            GraphDelta::ClosePushScope { scope } => {
                self.open_push_scopes.remove(scope);
                Ok(())
            }
        }
    }

    /// Compute the exact signed deltas `D = target - self` so `self.apply_batch(_, D)` reproduces
    /// `target` exactly (`dbspInverseLaw`).
    pub fn deltas_to_match(&self, target: &GraphSnapshot) -> Vec<GraphDelta> {
        let mut out = Vec::new();
        let all_nodes: BTreeSet<&String> = self.nodes.keys().chain(target.nodes.iter()).collect();
        for id in all_nodes {
            let cur = match self.nodes.get(id) {
                Some(&v) => v,
                None => 0,
            };
            let want = if target.nodes.contains(id) { 1 } else { 0 };
            let diff = want - cur;
            if diff != 0 {
                out.push(GraphDelta::Node {
                    id: id.clone(),
                    weight: diff,
                });
            }
        }
        let all_pulls: BTreeSet<&EdgeKey> = self
            .pull_edges
            .keys()
            .chain(target.pull_edges.iter())
            .collect();
        for edge in all_pulls {
            let cur = match self.pull_edges.get(edge) {
                Some(&v) => v,
                None => 0,
            };
            let want = if target.pull_edges.contains(edge) {
                1
            } else {
                0
            };
            let diff = want - cur;
            if diff != 0 {
                out.push(GraphDelta::PullEdge {
                    from: edge.from.clone(),
                    relation: edge.relation.clone(),
                    to: edge.to.clone(),
                    weight: diff,
                });
            }
        }
        let all_pushes: BTreeSet<&EdgeKey> = self
            .push_deps
            .keys()
            .chain(target.push_deps.iter())
            .collect();
        for edge in all_pushes {
            let cur = match self.push_deps.get(edge) {
                Some(&v) => v,
                None => 0,
            };
            let want = if target.push_deps.contains(edge) {
                1
            } else {
                0
            };
            let diff = want - cur;
            if diff != 0 {
                out.push(GraphDelta::PushDependency {
                    authority: edge.from.clone(),
                    relation: edge.relation.clone(),
                    target: edge.to.clone(),
                    weight: diff,
                });
            }
        }
        out
    }

    /// Reconcile the integrated state against an independent snapshot at a covered cut.
    /// Returns every discrepancy in deterministic lexical order (empty iff exact agreement).
    pub fn reconcile_snapshot(&self, snapshot: &GraphSnapshot) -> Vec<GraphDiscrepancy> {
        let mut diffs = Vec::new();
        let all_nodes: BTreeSet<&String> = self.nodes.keys().chain(snapshot.nodes.iter()).collect();
        for id in all_nodes {
            let integrated = match self.nodes.get(id) {
                Some(&v) => v,
                None => 0,
            };
            let expected = if snapshot.nodes.contains(id) { 1 } else { 0 };
            if integrated != expected {
                diffs.push(GraphDiscrepancy::NodeMultiplicity {
                    id: id.clone(),
                    integrated,
                    snapshot: expected,
                });
            }
        }
        let all_pulls: BTreeSet<&EdgeKey> = self
            .pull_edges
            .keys()
            .chain(snapshot.pull_edges.iter())
            .collect();
        for edge in all_pulls {
            let integrated = match self.pull_edges.get(edge) {
                Some(&v) => v,
                None => 0,
            };
            let expected = if snapshot.pull_edges.contains(edge) {
                1
            } else {
                0
            };
            if integrated != expected {
                diffs.push(GraphDiscrepancy::PullEdgeMultiplicity {
                    edge: edge.clone(),
                    integrated,
                    snapshot: expected,
                });
            }
        }
        let all_pushes: BTreeSet<&EdgeKey> = self
            .push_deps
            .keys()
            .chain(snapshot.push_deps.iter())
            .collect();
        for edge in all_pushes {
            let integrated = match self.push_deps.get(edge) {
                Some(&v) => v,
                None => 0,
            };
            let expected = if snapshot.push_deps.contains(edge) {
                1
            } else {
                0
            };
            if integrated != expected {
                diffs.push(GraphDiscrepancy::PushDepMultiplicity {
                    edge: edge.clone(),
                    integrated,
                    snapshot: expected,
                });
            }
        }
        diffs
    }

    pub fn has_node(&self, id: &str) -> bool {
        match self.nodes.get(id) {
            Some(&v) => v > 0,
            None => false,
        }
    }

    pub fn positive_nodes(&self) -> BTreeSet<String> {
        self.nodes
            .iter()
            .filter_map(|(k, &v)| if v > 0 { Some(k.clone()) } else { None })
            .collect()
    }

    /// Compute the exact least fixed point of `roots` under outgoing pull references AND incoming
    /// push dependencies (`bidirectionalClosureExact`, `closureFormsGrothendieckOperator`),
    /// alongside the pull-only reachability set and the open missing-dependency frontier.
    pub fn closure_of(&self, roots: &BTreeSet<String>) -> ClosureResult {
        let pull_only_reached = self.reach_pull_only(roots);

        let mut reached: BTreeSet<String> = BTreeSet::new();
        let mut queue: VecDeque<String> = VecDeque::new();
        let mut missing: BTreeSet<MissingDependency> = BTreeSet::new();

        for root in roots {
            if reached.insert(root.clone()) {
                queue.push_back(root.clone());
            }
            if !self.has_node(root) {
                missing.insert(MissingDependency {
                    subject: root.clone(),
                    relation: "root".to_owned(),
                    why_open: "root subject absent from versioned graph".to_owned(),
                });
            }
        }

        while let Some(current) = queue.pop_front() {
            // Outgoing pull edges: current -> to.
            for (edge, &weight) in &self.pull_edges {
                if weight > 0 && edge.from == current {
                    if reached.insert(edge.to.clone()) {
                        queue.push_back(edge.to.clone());
                    }
                    if !self.has_node(&edge.to) {
                        missing.insert(MissingDependency {
                            subject: edge.to.clone(),
                            relation: edge.relation.clone(),
                            why_open: format!(
                                "pull reference from {:?} absent from versioned graph",
                                current
                            ),
                        });
                    }
                }
            }
            // Incoming push dependencies: authority -> current (authority governs current).
            for (edge, &weight) in &self.push_deps {
                if weight > 0 && edge.to == current {
                    if reached.insert(edge.from.clone()) {
                        queue.push_back(edge.from.clone());
                    }
                    if !self.has_node(&edge.from) {
                        missing.insert(MissingDependency {
                            subject: edge.from.clone(),
                            relation: edge.relation.clone(),
                            why_open: format!(
                                "push authority governing {:?} absent from versioned graph",
                                current
                            ),
                        });
                    }
                }
            }
        }

        // Collect any open push scopes that apply to reached subjects (or global "*" scope).
        let mut open_push_scopes = Vec::new();
        for (scope, reason) in &self.open_push_scopes {
            if scope == "*" || reached.contains(scope) {
                open_push_scopes.push(format!("{scope}: {reason}"));
            }
        }

        let desired_scope_digest = subjects_digest(&reached);
        ClosureResult {
            roots: roots.clone(),
            reached,
            pull_only_reached,
            frontier_missing: missing.into_iter().collect(),
            open_push_scopes,
            desired_scope_digest,
        }
    }

    fn reach_pull_only(&self, roots: &BTreeSet<String>) -> BTreeSet<String> {
        let mut reached: BTreeSet<String> = BTreeSet::new();
        let mut queue: VecDeque<String> = VecDeque::new();
        for root in roots {
            if reached.insert(root.clone()) {
                queue.push_back(root.clone());
            }
        }
        while let Some(current) = queue.pop_front() {
            for (edge, &weight) in &self.pull_edges {
                if weight > 0 && edge.from == current && reached.insert(edge.to.clone()) {
                    queue.push_back(edge.to.clone());
                }
            }
        }
        reached
    }
}

fn add_signed<K: Ord>(map: &mut BTreeMap<K, i64>, key: K, delta: i64) -> Result<(), GraphError> {
    if delta == 0 {
        return Ok(());
    }
    let current = match map.get(&key) {
        Some(&v) => v,
        None => 0,
    };
    let next = current
        .checked_add(delta)
        .ok_or_else(|| GraphError("signed graph multiplicity overflowed i64".to_owned()))?;
    if next == 0 {
        map.remove(&key);
    } else {
        map.insert(key, next);
    }
    Ok(())
}

fn stage_signed<K: Ord + Clone>(
    base: &BTreeMap<K, i64>,
    staged: &mut BTreeMap<K, i64>,
    key: K,
    delta: i64,
) -> Result<(), GraphError> {
    if delta == 0 {
        return Ok(());
    }
    let current = match staged.get(&key) {
        Some(&v) => v,
        None => match base.get(&key) {
            Some(&v) => v,
            None => 0,
        },
    };
    let next = current
        .checked_add(delta)
        .ok_or_else(|| GraphError("signed graph multiplicity overflowed i64".to_owned()))?;
    staged.insert(key, next);
    Ok(())
}

fn commit_staged<K: Ord>(base: &mut BTreeMap<K, i64>, staged: BTreeMap<K, i64>) {
    for (k, v) in staged {
        if v == 0 {
            base.remove(&k);
        } else {
            base.insert(k, v);
        }
    }
}

// --- Rule 5.3(n)(vii)-clean Chosen Leg Set Tracker -----------------------------------------------

/// An observation strictly released by the information term (`2026-12-07-capture.md` §3.4).
///
/// Open live requests (`rfqCreated`) are excluded by construction: they have no variant here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReleasedObservation {
    /// A closed request whose `comboLegs` are released on the wire (`rfqClosed`).
    ClosedRequest {
        legs: Vec<String>,
        observed_at_secs: u64,
    },
    /// An executed combo trade print (`rfqTrade`) whose legs were resolved from prior released data.
    ExecutedPrint {
        combo_symbol: String,
        legs: Vec<String>,
        observed_at_secs: u64,
    },
}

impl ReleasedObservation {
    fn observed_at_secs(&self) -> u64 {
        match self {
            ReleasedObservation::ClosedRequest {
                observed_at_secs, ..
            }
            | ReleasedObservation::ExecutedPrint {
                observed_at_secs, ..
            } => *observed_at_secs,
        }
    }
}

/// Subscription diff emitted when the chosen leg set $L_K$ updates at cadence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegSetUpdate {
    pub updated_at_secs: u64,
    pub chosen_legs: BTreeSet<String>,
    pub added: Vec<String>,
    pub removed: Vec<String>,
}

/// Maintains the rolling Rule 5.3(n)(vii)-clean chosen leg set $L_K$ and exact whole-closure
/// root admission $R(L_K) = \{c : \emptyset \neq \operatorname{legs}(c) \subseteq L_K\}$.
#[derive(Debug, Clone)]
pub struct ChosenLegSetTracker {
    size_k: usize,
    lookback_secs: u64,
    cadence_secs: u64,
    signal: ChosenSetSignal,
    history: VecDeque<ReleasedObservation>,
    current_legs: BTreeSet<String>,
    last_update_secs: Option<u64>,
}

impl ChosenLegSetTracker {
    pub fn new(
        size_k: usize,
        lookback_secs: u64,
        cadence_secs: u64,
        signal: ChosenSetSignal,
    ) -> Self {
        Self {
            size_k,
            lookback_secs,
            cadence_secs,
            signal,
            history: VecDeque::new(),
            current_legs: BTreeSet::new(),
            last_update_secs: None,
        }
    }

    /// Record one released observation (`rfqClosed` or `rfqTrade` — never open `rfqCreated`).
    pub fn observe(&mut self, obs: ReleasedObservation) {
        self.history.push_back(obs);
    }

    pub fn current_legs(&self) -> &BTreeSet<String> {
        &self.current_legs
    }

    /// Whole-closure root predicate $c \in R(L_K)$: every leg of `combo_legs` lies in $L_K$.
    pub fn admits_combo(&self, combo_legs: &[String]) -> bool {
        !combo_legs.is_empty() && combo_legs.iter().all(|leg| self.current_legs.contains(leg))
    }

    /// Recompute $L_K$ if cadence has elapsed (or `force` is true), pruning observations older
    /// than `now_secs - lookback_secs` and returning the exact `(added, removed)` diff.
    pub fn maybe_update(&mut self, now_secs: u64, force: bool) -> Option<LegSetUpdate> {
        if !force {
            if let Some(last) = self.last_update_secs {
                if now_secs < last || (now_secs - last) < self.cadence_secs {
                    return None;
                }
            }
        }
        self.prune_before(now_secs);

        let mut scores: BTreeMap<String, u64> = BTreeMap::new();
        for obs in &self.history {
            let (legs, weight) = match (obs, self.signal) {
                (ReleasedObservation::ClosedRequest { legs, .. }, ChosenSetSignal::PrintsOnly) => {
                    (legs, 0u64)
                }
                (
                    ReleasedObservation::ClosedRequest { legs, .. },
                    ChosenSetSignal::PrintsAndClosed | ChosenSetSignal::Prints10xPlusClosed,
                ) => (legs, 1u64),
                (
                    ReleasedObservation::ExecutedPrint { legs, .. },
                    ChosenSetSignal::PrintsOnly | ChosenSetSignal::PrintsAndClosed,
                ) => (legs, 1u64),
                (
                    ReleasedObservation::ExecutedPrint { legs, .. },
                    ChosenSetSignal::Prints10xPlusClosed,
                ) => (legs, 10u64),
            };
            if weight == 0 {
                continue;
            }
            for leg in legs {
                let entry = scores.entry(leg.clone()).or_insert(0);
                *entry = entry.checked_add(weight).expect("leg score fits u64");
            }
        }

        let mut ranked: Vec<(u64, String)> = scores
            .into_iter()
            .filter(|(_, score)| *score > 0)
            .map(|(leg, score)| (score, leg))
            .collect();
        // Deterministic ordering: highest score first, then lexical leg identifier ascending.
        ranked.sort_by(|(sa, la), (sb, lb)| sb.cmp(sa).then_with(|| la.cmp(lb)));

        let next_legs: BTreeSet<String> = ranked
            .into_iter()
            .take(self.size_k)
            .map(|(_, leg)| leg)
            .collect();

        let added: Vec<String> = next_legs.difference(&self.current_legs).cloned().collect();
        let removed: Vec<String> = self.current_legs.difference(&next_legs).cloned().collect();
        self.current_legs = next_legs.clone();
        self.last_update_secs = Some(now_secs);

        Some(LegSetUpdate {
            updated_at_secs: now_secs,
            chosen_legs: next_legs,
            added,
            removed,
        })
    }

    fn prune_before(&mut self, now_secs: u64) {
        let Some(cutoff) = now_secs.checked_sub(self.lookback_secs) else {
            return;
        };
        while let Some(front) = self.history.front() {
            if front.observed_at_secs() < cutoff {
                self.history.pop_front();
            } else {
                break;
            }
        }
    }
}

// --- Bounded-Slot Permutation Without Replacement (`worZeroHitDepletion`) ------------------------

/// Verified source observation evidence tying a tape `What::Received` occurrence strictly within
/// the applied prefix (`0 < evidence_seq < applied_cut`) to a specific stream, plan entry, slot,
/// epoch, and decoded subject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationEvidence {
    evidence_seq: Seq,
    stream: StreamId,
    entry_id: String,
    slot_index: usize,
    epoch: u64,
    subject: String,
    applied_cut: Seq,
}

impl ObservationEvidence {
    /// Construct verified observation evidence, refusing record 0 (`Began`), future/absent
    /// references (`evidence_seq >= applied_cut`), or empty identifiers.
    pub fn new(
        evidence_seq: Seq,
        stream: StreamId,
        entry_id: impl Into<String>,
        slot_index: usize,
        epoch: u64,
        subject: impl Into<String>,
        applied_cut: Seq,
    ) -> Result<Self, GraphError> {
        let entry_id = entry_id.into();
        let subject = subject.into();
        if evidence_seq.0 == 0 {
            return Err(GraphError(
                "observation evidence cannot refer to seq 0 (Began)".to_owned(),
            ));
        }
        if evidence_seq >= applied_cut {
            return Err(GraphError(format!(
                "observation evidence seq {} is outside applied prefix < {}",
                evidence_seq.0, applied_cut.0
            )));
        }
        if entry_id.trim().is_empty() {
            return Err(GraphError(
                "observation evidence requires non-empty entry_id".to_owned(),
            ));
        }
        if subject.trim().is_empty() {
            return Err(GraphError(
                "observation evidence requires non-empty subject".to_owned(),
            ));
        }
        Ok(Self {
            evidence_seq,
            stream,
            entry_id,
            slot_index,
            epoch,
            subject,
            applied_cut,
        })
    }

    pub fn evidence_seq(&self) -> Seq {
        self.evidence_seq
    }

    pub fn stream(&self) -> StreamId {
        self.stream
    }

    pub fn entry_id(&self) -> &str {
        &self.entry_id
    }

    pub fn slot_index(&self) -> usize {
        self.slot_index
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn subject(&self) -> &str {
        &self.subject
    }

    pub fn applied_cut(&self) -> Seq {
        self.applied_cut
    }
}

/// Deterministic without-replacement rotator over a frozen versioned finite population.
///
/// Designed for allowance-capped depth streams (e.g. IBKR's 3 concurrent `reqMktDepth` lines):
/// completing one epoch visits every distinct member of the frozen population exactly once,
/// realizing `worZeroHitDepletion`: keeps **issued requests** (`requested_in_epoch`) strictly
/// separate from **source-established observations** (`observed_in_epoch`), so `epoch_complete()`
/// holds ONLY once every distinct member of the frozen population has verified
/// [`ObservationEvidence`] tied to its requested slot, subject, and epoch.
#[derive(Debug, Clone)]
pub struct SlotRotator {
    entry_id: String,
    max_slots: usize,
    population_version: Digest,
    order: Vec<String>,
    epoch: u64,
    cursor: usize,
    active_slots: Vec<Option<String>>,
    requested_in_epoch: BTreeSet<String>,
    requested_slot_by_subject: BTreeMap<String, usize>,
    observed_in_epoch: BTreeMap<String, Seq>,
    completed_epochs: u64,
}

/// One slot rotation request step returned by [`SlotRotator::rotate_slot`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotTurn {
    pub slot_index: usize,
    pub cancel_subject: Option<String>,
    pub request_subject: String,
    pub statement: RotationStatement,
}

impl SlotRotator {
    /// Freeze a finite population and initialize epoch 0 with a deterministic permutation without
    /// replacement keyed by `(population_version, epoch)`.
    pub fn new(
        entry_id: impl Into<String>,
        max_slots: usize,
        population: &BTreeSet<String>,
    ) -> Self {
        let population_version = subjects_digest(population);
        let order = permuted_order(population, population_version, 0);
        Self {
            entry_id: entry_id.into(),
            max_slots,
            population_version,
            order,
            epoch: 0,
            cursor: 0,
            active_slots: vec![None; max_slots],
            requested_in_epoch: BTreeSet::new(),
            requested_slot_by_subject: BTreeMap::new(),
            observed_in_epoch: BTreeMap::new(),
            completed_epochs: 0,
        }
    }

    pub fn entry_id(&self) -> &str {
        &self.entry_id
    }

    pub fn population_version(&self) -> Digest {
        self.population_version
    }

    pub fn population_size(&self) -> usize {
        self.order.len()
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn completed_epochs(&self) -> u64 {
        self.completed_epochs
    }

    pub fn active_slots(&self) -> &[Option<String>] {
        &self.active_slots
    }

    pub fn requested_in_epoch(&self) -> &BTreeSet<String> {
        &self.requested_in_epoch
    }

    pub fn observed_in_epoch(&self) -> &BTreeMap<String, Seq> {
        &self.observed_in_epoch
    }

    /// True once every distinct member of the frozen population has been requested in this epoch
    /// (does NOT establish observation!).
    pub fn all_requested_in_epoch(&self) -> bool {
        !self.order.is_empty() && self.requested_in_epoch.len() == self.order.len()
    }

    /// True ONLY once every distinct member of the frozen population has a source-evidenced
    /// observation recorded via [`SlotRotator::record_observation`] in this epoch
    /// (`worZeroHitDepletion`).
    pub fn epoch_complete(&self) -> bool {
        !self.order.is_empty() && self.observed_in_epoch.len() == self.order.len()
    }

    /// Record verified source reply evidence establishing that the requested subject was actually
    /// observed on its requested slot in the current epoch, returning the [`RotationStatement`]
    /// to state on tape.
    pub fn record_observation(
        &mut self,
        evidence: &ObservationEvidence,
        detail: &str,
    ) -> Result<RotationStatement, GraphError> {
        if evidence.entry_id != self.entry_id {
            return Err(GraphError(format!(
                "observation evidence entry_id {:?} does not match rotator entry {:?}",
                evidence.entry_id, self.entry_id
            )));
        }
        if evidence.epoch != self.epoch {
            return Err(GraphError(format!(
                "observation evidence epoch {} does not match current epoch {}",
                evidence.epoch, self.epoch
            )));
        }
        if evidence.slot_index >= self.max_slots {
            return Err(GraphError(format!(
                "slot_index {} out of bounds for max_slots {}",
                evidence.slot_index, self.max_slots
            )));
        }
        if evidence.evidence_seq.0 == 0 || evidence.evidence_seq >= evidence.applied_cut {
            return Err(GraphError(format!(
                "observation evidence seq {} is outside applied prefix < {}",
                evidence.evidence_seq.0, evidence.applied_cut.0
            )));
        }
        let subject = evidence.subject.as_str();
        if !self.requested_in_epoch.contains(subject) {
            return Err(GraphError(format!(
                "subject {subject:?} was not requested in epoch {}",
                self.epoch
            )));
        }
        if self.requested_slot_by_subject.get(subject) != Some(&evidence.slot_index) {
            return Err(GraphError(format!(
                "subject {subject:?} was not requested on slot {} in epoch {}",
                evidence.slot_index, self.epoch
            )));
        }
        let step_in_epoch = match self.order.iter().position(|s| s == subject) {
            Some(idx) => u64::try_from(idx).expect("idx fits u64"),
            None => {
                return Err(GraphError(format!(
                    "subject {subject:?} is not in frozen population"
                )));
            }
        };
        let was_complete = self.epoch_complete();
        self.observed_in_epoch
            .insert(subject.to_owned(), evidence.evidence_seq);
        if !was_complete && self.epoch_complete() {
            self.completed_epochs = self
                .completed_epochs
                .checked_add(1)
                .ok_or_else(|| GraphError("completed_epochs overflowed u64".to_owned()))?;
        }
        Ok(RotationStatement {
            entry_id: self.entry_id.clone(),
            population_version: self.population_version,
            population_size: u64::try_from(self.order.len()).expect("pop size fits u64"),
            draw_law: format!("sha256_wor_permutation_epoch_{}", self.epoch),
            slot_index: u64::try_from(evidence.slot_index).expect("slot fits u64"),
            step_in_epoch,
            subject: subject.to_owned(),
            observation_status: format!(
                "observed_at_seq_{} (stream {}): {detail}",
                evidence.evidence_seq.0, evidence.stream.0 .0
            ),
            evidence_seq: Some(evidence.evidence_seq),
        })
    }

    /// Advance `slot_index` to request the next unvisited subject in the current epoch (rolling to
    /// the next deterministically permuted epoch once all members have been requested).
    ///
    /// Requesting a turn marks the subject in `requested_in_epoch` ONLY; `epoch_complete()` stays
    /// false until source evidence confirms observations via [`SlotRotator::record_observation`].
    pub fn rotate_slot(
        &mut self,
        slot_index: usize,
        request_status: impl Into<String>,
    ) -> Result<SlotTurn, GraphError> {
        if slot_index >= self.max_slots {
            return Err(GraphError(format!(
                "slot_index {slot_index} out of bounds for max_slots {}",
                self.max_slots
            )));
        }
        if self.order.is_empty() {
            return Err(GraphError(
                "cannot rotate slots over an empty frozen population".to_owned(),
            ));
        }

        if self.cursor >= self.order.len() {
            let pop_set: BTreeSet<String> = self.order.iter().cloned().collect();
            self.epoch = self
                .epoch
                .checked_add(1)
                .ok_or_else(|| GraphError("rotation epoch overflowed u64".to_owned()))?;
            self.order = permuted_order(&pop_set, self.population_version, self.epoch);
            self.cursor = 0;
            self.requested_in_epoch.clear();
            self.requested_slot_by_subject.clear();
            self.observed_in_epoch.clear();
        }

        let step_in_epoch = u64::try_from(self.cursor).expect("cursor fits u64");
        let next_subject = self.order[self.cursor].clone();
        self.cursor += 1;
        let cancel_subject = self.active_slots[slot_index].replace(next_subject.clone());
        self.requested_in_epoch.insert(next_subject.clone());
        self.requested_slot_by_subject
            .insert(next_subject.clone(), slot_index);

        let statement = RotationStatement {
            entry_id: self.entry_id.clone(),
            population_version: self.population_version,
            population_size: u64::try_from(self.order.len()).expect("pop size fits u64"),
            draw_law: format!("sha256_wor_permutation_epoch_{}", self.epoch),
            slot_index: u64::try_from(slot_index).expect("slot fits u64"),
            step_in_epoch,
            subject: next_subject.clone(),
            observation_status: format!("requested: {}", request_status.into()),
            evidence_seq: None,
        };

        Ok(SlotTurn {
            slot_index,
            cancel_subject,
            request_subject: next_subject,
            statement,
        })
    }
}

fn permuted_order(population: &BTreeSet<String>, version: Digest, epoch: u64) -> Vec<String> {
    let mut keyed: Vec<([u8; 32], String)> = population
        .iter()
        .map(|subject| {
            let mut h = Sha256::new();
            h.update(version.0);
            h.update(epoch.to_le_bytes());
            h.update(subject.as_bytes());
            let mut key = [0u8; 32];
            key.copy_from_slice(&h.finalize());
            (key, subject.clone())
        })
        .collect();
    keyed.sort_by(|(ka, sa), (kb, sb)| ka.cmp(kb).then_with(|| sa.cmp(sb)));
    keyed.into_iter().map(|(_, s)| s).collect()
}
