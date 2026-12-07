//! Unified I/O-free **`reading` → `latent` DBSP Push/Pull Closure Bridge** (`CorpusClosureBridge`).
//!
//! Connects `reading::closure::DbspClosureIndex`, `reading::tail::OmittedInfluenceCertificate`,
//! and `reading::client::RecordedModelReply` directly to [`LatentEngine`] and [`LatentState`]
//! so any rulebook admission, cyclic `Pull`/`Push` amendment, `SourceWithdrawal`, or taped
//! `SystemOneReply` invalidates **strictly the exact transitively dependent subjects** in
//! `O(|Δ|)` time, records verified tail-bound provenance into `ProvenanceWorkspace` (`A_t`),
//! and leaves every unrelated subject untouched!

use std::collections::{BTreeMap, BTreeSet};

use dataset::evaluator::{PermittedAssertion, ProvenanceStratum};
use dataset::objects::{OpenPremise, SubjectId};
use dataset::rat::ExactRat;
use reading::client::RecordedModelReply;
use reading::closure::{
    ClosureResult, DbspClosureIndex, DbspDeltaReport, DependencyGraph, IncomingPushCoverage,
};
use reading::passage::{SourceVersionBinding, WriterScopedSourceId};
use reading::tail::OmittedInfluenceCertificate;
use tape::record::Digest;

use crate::engine::{BoundSemanticBlocks, LatentEngine};
use crate::state::{LatentState, WorkspaceFact};
use crate::LatentError;

/// Canonical subject-level invalidation report emitted by [`CorpusClosureBridge`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureInvalidationReport {
    /// Exact set of subjects whose governing rulebook closure changed and must be repriced /
    /// have resting orders re-verified immediately.
    pub invalidated_subjects: BTreeSet<SubjectId>,
    /// Subjects whose closure did NOT intersect the amendment delta (zero recomputation needed!).
    pub preserved_subjects: BTreeSet<SubjectId>,
    /// Underlying exact DBSP delta report across registered subject roots.
    pub dbsp_report: DbspDeltaReport,
    /// Open incoming-push coverage premises across invalidated subjects (empty iff every governing
    /// authority in their closures is attested covered).
    pub open_premises: Vec<OpenPremise>,
}

/// Stateful, pure I/O-free bridge linking `reading`'s cyclic DBSP rulebook closure and
/// `Dataset`-sealed tail bounds directly to `latent`'s [`LatentState`] (`S_t`, `A_t`, and
/// `InducedUniverseBank`).
#[derive(Debug, Clone)]
pub struct CorpusClosureBridge {
    graph: DependencyGraph,
    coverage: IncomingPushCoverage,
    index: DbspClosureIndex<Digest>,
    subject_roots: BTreeMap<SubjectId, Vec<WriterScopedSourceId>>,
    subject_by_qid: BTreeMap<String, SubjectId>,
}

impl CorpusClosureBridge {
    pub fn new(initial_coverage: IncomingPushCoverage) -> Self {
        CorpusClosureBridge {
            graph: DependencyGraph::new(),
            coverage: initial_coverage,
            index: DbspClosureIndex::new(),
            subject_roots: BTreeMap::new(),
            subject_by_qid: BTreeMap::new(),
        }
    }

    pub fn graph(&self) -> &DependencyGraph {
        &self.graph
    }

    pub fn coverage(&self) -> &IncomingPushCoverage {
        &self.coverage
    }

    /// Register a subject with its root governing source versions in the DBSP closure index.
    pub fn register_subject_roots(
        &mut self,
        subject: SubjectId,
        roots: Vec<WriterScopedSourceId>,
    ) -> ClosureResult {
        for r in &roots {
            self.graph.add_node(r.clone());
        }
        let qid = subject_qid(&subject);
        self.subject_roots.insert(subject.clone(), roots.clone());
        self.subject_by_qid.insert(qid.clone(), subject);
        self.index.insert_question(
            qid.clone(),
            roots,
            &self.graph,
            self.coverage.clone(),
            closure_digest,
        );
        self.index
            .get(&qid)
            .map(|(c, _)| c.clone())
            .expect("registered question present")
    }

    /// Inspect the current cyclic bidirectional closure for a registered subject.
    pub fn subject_closure(&self, subject: &SubjectId) -> Option<&ClosureResult> {
        let qid = subject_qid(subject);
        self.index.get(&qid).map(|(c, _)| c)
    }

    /// Apply cyclic `Pull`/`Push` rulebook dependency deltas and return the **exact**
    /// invalidated vs. zero-work preserved subject sets!
    #[allow(clippy::too_many_arguments)]
    pub fn apply_dependency_delta(
        &mut self,
        modified_nodes: &BTreeSet<WriterScopedSourceId>,
        added_pulls: &[(WriterScopedSourceId, WriterScopedSourceId)],
        removed_pulls: &[(WriterScopedSourceId, WriterScopedSourceId)],
        added_pushes: &[(WriterScopedSourceId, WriterScopedSourceId)],
        removed_pushes: &[(WriterScopedSourceId, WriterScopedSourceId)],
        new_coverage: Option<IncomingPushCoverage>,
    ) -> ClosureInvalidationReport {
        for (u, v) in added_pulls {
            self.graph.add_pull(u.clone(), v.clone());
        }
        for (u, v) in removed_pulls {
            self.graph.remove_pull(u, v);
        }
        for (w, u) in added_pushes {
            self.graph.add_push(w.clone(), u.clone());
        }
        for (w, u) in removed_pushes {
            self.graph.remove_push(w, u);
        }
        let coverage_changed = if let Some(cov) = new_coverage {
            let changed = cov != self.coverage;
            self.coverage = cov;
            changed
        } else {
            false
        };

        let dbsp_report = self.index.apply_edge_delta(
            modified_nodes,
            added_pulls,
            removed_pulls,
            added_pushes,
            removed_pushes,
            &self.graph,
            &self.coverage,
            coverage_changed,
            closure_digest,
        );

        let mut invalidated_subjects = BTreeSet::new();
        let mut open_premises = Vec::new();
        for qid in &dbsp_report.recomputed_questions {
            if let Some(subj) = self.subject_by_qid.get(qid) {
                invalidated_subjects.insert(subj.clone());
            }
            if let Some((closure, _)) = self.index.get(qid) {
                open_premises.extend(closure.open_premises.iter().cloned());
            }
        }
        let mut preserved_subjects = BTreeSet::new();
        for qid in &dbsp_report.preserved_zero_work_questions {
            if let Some(subj) = self.subject_by_qid.get(qid) {
                preserved_subjects.insert(subj.clone());
            }
        }
        ClosureInvalidationReport {
            invalidated_subjects,
            preserved_subjects,
            dbsp_report,
            open_premises,
        }
    }

    /// Admit a sealed governing source into [`LatentState`] (updating `S_t` and `InducedUniverseBank`
    /// in `O(M * d_z)`) AND propagate any `Pull`/`Push` amendment edges through DBSP closure to
    /// identify every affected subject instantaneously!
    #[allow(clippy::too_many_arguments)]
    pub fn propagate_source_admission(
        &mut self,
        engine: &LatentEngine,
        state: &mut LatentState,
        binding: SourceVersionBinding,
        raw_bytes: Vec<u8>,
        bound_blocks: BoundSemanticBlocks,
        added_pulls: &[(WriterScopedSourceId, WriterScopedSourceId)],
        added_pushes: &[(WriterScopedSourceId, WriterScopedSourceId)],
    ) -> Result<(Digest, ClosureInvalidationReport), LatentError> {
        let sid = binding.id.clone();
        let digest = engine.admit_source_bound(state, binding, raw_bytes, bound_blocks)?;
        self.graph.add_node(sid.clone());
        let mut modified = BTreeSet::new();
        modified.insert(sid);
        let report =
            self.apply_dependency_delta(&modified, added_pulls, &[], added_pushes, &[], None);
        Ok((digest, report))
    }

    /// Withdraw a governing source from `CorpusState` + `InducedUniverseBank` (`O(M * d_z)`) AND
    /// immediately surface every subject transitively invalidated via cyclic DBSP push/pull closure!
    pub fn propagate_source_withdrawal(
        &mut self,
        state: &mut LatentState,
        source_id: &WriterScopedSourceId,
        permitted_step: u64,
        reason: &str,
    ) -> Result<ClosureInvalidationReport, LatentError> {
        if state.corpus.bindings.get(source_id).is_some() {
            state
                .corpus
                .bindings
                .withdraw(source_id, permitted_step, reason)?;
        }
        state.induced_bank.remove_source(source_id)?;
        let mut modified = BTreeSet::new();
        modified.insert(source_id.clone());
        let report = self.apply_dependency_delta(&modified, &[], &[], &[], &[], None);
        state.workspace.insert_checked(WorkspaceFact {
            fact_id: format!(
                "closure:withdraw:{}/{}/{}:step{}",
                source_id.authority, source_id.source_key, source_id.version_id, permitted_step
            ),
            stratum: ProvenanceStratum::CorpusDecl,
            payload_digest: Digest::of(reason.as_bytes()),
            source_strata: vec![ProvenanceStratum::CorpusDecl],
        })?;
        Ok(report)
    }

    /// Record a `Dataset`-sealed [`OmittedInfluenceCertificate`] tail bound and verified taped
    /// `SystemOneReply` directly into `state.workspace` (`ProvenanceStratum::NormConseq`),
    /// returning the certified constructive tail probability upper bound (`<= 1`).
    pub fn record_taped_reading_with_tail_certificate(
        &self,
        state: &mut LatentState,
        system_one_assertion: &PermittedAssertion,
        tail_cert: &OmittedInfluenceCertificate,
    ) -> Result<(RecordedModelReply, ExactRat), LatentError> {
        let (question_digest, reply) =
            RecordedModelReply::from_system_one_assertion(system_one_assertion)?;
        let tail_bound = tail_cert.omitted_mass_bound();
        state.workspace.insert_checked(WorkspaceFact {
            fact_id: format!(
                "reading:s1_tail:{}:{}",
                system_one_assertion.row_id(),
                system_one_assertion.projected_index()
            ),
            stratum: ProvenanceStratum::NormConseq,
            payload_digest: question_digest,
            source_strata: vec![ProvenanceStratum::CorpusDecl, ProvenanceStratum::NormConseq],
        })?;
        Ok((reply, tail_bound))
    }
}

fn subject_qid(subject: &SubjectId) -> String {
    format!("{}:{}", subject.namespace, subject.key)
}

fn closure_digest(c: &ClosureResult) -> Digest {
    let mut bytes = Vec::new();
    for node in &c.closed_nodes {
        bytes.extend_from_slice(node.authority.as_bytes());
        bytes.push(b'/');
        bytes.extend_from_slice(node.source_key.as_bytes());
        bytes.push(b'/');
        bytes.extend_from_slice(node.version_id.as_bytes());
        bytes.push(0);
    }
    bytes.push(u8::from(c.licenses_full_corpus_closure()));
    Digest::of(&bytes)
}
