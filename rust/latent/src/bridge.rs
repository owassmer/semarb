//! Unified I/O-free **`reading` -> `latent` DBSP Push/Pull Closure Bridge** (`CorpusClosureBridge`)
//! on opaque [`EntityKey`] identities and arbitrary-precision `exact::num::Q`.

use std::collections::{BTreeMap, BTreeSet};

use dataset::evaluator::{PermittedAssertion, ProvenanceStratum};
use dataset::objects::{EntityKey, OpenPremise};
use exact::num::Q;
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureInvalidationReport {
    pub invalidated_subjects: BTreeSet<EntityKey>,
    pub preserved_subjects: BTreeSet<EntityKey>,
    pub dbsp_report: DbspDeltaReport,
    pub open_premises: Vec<OpenPremise>,
}

#[derive(Debug, Clone)]
pub struct CorpusClosureBridge {
    graph: DependencyGraph,
    coverage: IncomingPushCoverage,
    index: DbspClosureIndex<Digest>,
    subject_roots: BTreeMap<EntityKey, Vec<WriterScopedSourceId>>,
    subject_by_qid: BTreeMap<String, EntityKey>,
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

    pub fn register_subject_roots(
        &mut self,
        subject: EntityKey,
        roots: Vec<WriterScopedSourceId>,
    ) -> ClosureResult {
        for r in &roots {
            self.graph.add_node(r.clone());
        }
        let qid = entity_qid(&subject);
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

    pub fn subject_closure(&self, subject: &EntityKey) -> Option<&ClosureResult> {
        let qid = entity_qid(subject);
        self.index.get(&qid).map(|(c, _)| c)
    }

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

    pub fn record_taped_reading_with_tail_certificate(
        &self,
        state: &mut LatentState,
        system_one_assertion: &PermittedAssertion,
        tail_cert: &OmittedInfluenceCertificate,
    ) -> Result<(RecordedModelReply, Q), LatentError> {
        let (question_digest, reply) =
            RecordedModelReply::from_system_one_assertion(system_one_assertion)?;
        let tail_bound = tail_cert.omitted_mass_bound().clone();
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

pub(crate) fn entity_qid(entity: &EntityKey) -> String {
    let mut out = String::new();
    out.push_str(entity.kind().as_str());
    out.push(':');
    for &b in entity.primary().registry() {
        out.push_str(&format!("{b:02x}"));
    }
    out.push('/');
    for &b in entity.primary().code() {
        out.push_str(&format!("{b:02x}"));
    }
    if let Some(sec) = entity.secondary() {
        out.push(':');
        for &b in sec.registry() {
            out.push_str(&format!("{b:02x}"));
        }
        out.push('/');
        for &b in sec.code() {
            out.push_str(&format!("{b:02x}"));
        }
    }
    out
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
