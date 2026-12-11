//! Durable economic decisions and independent reconstruction at the same exclusive tape cut.
//!
//! Recording a derived decision conveys no order authority. The source identity is committed by
//! SHA-256; replay reconstructs it from original records and runs the production compiler and
//! exact verifier again. Recorded witnesses are compared with that reconstruction, never trusted
//! as replacement market, account, or governing evidence.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Read, Write};
use std::path::Path;

use exact::num::Mag;
use exact::instant::UtcInstant;
use reading::corpus::Corpus;
use serde::Deserialize;
use serde_json::{json, Value};
use tape::blob::BlobStore;
use tape::record::{EconomicBlobRef, Record, Seq, ECONOMIC_BLOB_SCHEMA, ECONOMIC_INLINE_SCHEMA};
use tape::sha256::Sha256;
use tape::store::TapeReader;
use tape::submission::Submitter;
use view::View;

use crate::economic::{
    EconomicDecision, NativeTermQuery, compile_view_query, decide_input_owned, restore_policy_entropy,
};
use crate::policy_entropy::PolicyEntropyReceipt;
use crate::Desk;

pub const ECONOMIC_SCHEMA: u16 = ECONOMIC_INLINE_SCHEMA;

/// Private capability minted only after original tape reconstruction, durable economic
/// recording and a matching native-plan custody record. Public JSON cannot construct it.
pub(crate) struct CommittedPolicyPlan {
    cut: u64,
    decision_sha256: [u8; 32],
    native_bodies_sha256: [u8; 32],
}

fn native_bodies_digest(bodies: &[Vec<u8>]) -> Result<[u8; 32], String> {
    let mut writer = InputDigest(Sha256::new());
    serde_json::to_writer(&mut writer, bodies).map_err(|error| error.to_string())?;
    Ok(writer.0.finalize())
}

impl CommittedPolicyPlan {
    pub(crate) fn verify(&self, cut: u64, decision_digest: &[u8; 32], native_bodies: &[Vec<u8>]) -> Result<(), String> {
        if self.cut != cut || &self.decision_sha256 != decision_digest ||
            self.native_bodies_sha256 != native_bodies_digest(native_bodies)? {
            return Err("the source decision or exact native wire bodies differ from their durable commitment".to_owned());
        }
        Ok(())
    }
}

struct InputDigest(Sha256);

impl std::io::Write for InputDigest {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.update(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The complete deterministic output, with its potentially repeated native input committed once.
/// The inputs themselves remain on tape and are independently reconstructed during replay.
pub fn canonical_payload(decision: &EconomicDecision) -> Result<Value, String> {
    let mut bytes = Vec::new();
    write_canonical_payload(decision, &mut bytes)?;
    serde_json::from_slice(&bytes).map_err(|e| e.to_string())
}

/// Stream the complete canonical outcome, committing its input without copying either graph.
pub fn write_canonical_payload<W: Write>(
    decision: &EconomicDecision,
    writer: &mut W,
) -> Result<(), String> {
    let mut hasher = InputDigest(Sha256::new());
    serde_json::to_writer(&mut hasher, &decision.input_identity).map_err(|e| e.to_string())?;
    let fields = BTreeMap::from([
        ("input_sha256", json!(hasher.0.finalize())),
        (
            "input_encoding",
            json!("canonical serde_json ordered-map UTF-8, schema 1"),
        ),
    ]);
    decision.write_outcome_json_with_fields(writer, &fields)
}

/// Rebuild at the last original native observation point when present, otherwise at the
/// recorded effective-time query. No current parameter snapshot is carried to a later cut.
pub fn recompute(view: &View) -> Result<EconomicDecision, String> {
    recompute_with_entropy(view, None)
}

fn recompute_with_entropy(
    view: &View,
    entropy: Option<PolicyEntropyReceipt>,
) -> Result<EconomicDecision, String> {
    let (query, query_reason) = match view.current_parameter_observation() {
        Ok((cut, at)) => (NativeTermQuery::Observed { at, cut }, None),
        Err(reason) => (
            NativeTermQuery::Effective(
                view.current_utc()
                    .ok_or("evidence cut has no recorded UTC time")?,
            ),
            Some(reason),
        ),
    };
    let mut input = {
        let corpus = Corpus::from_view(view);
        compile_view_query(view, &corpus, query.query())
    };
    if let Some(reason) = query_reason {
        input.record_parameter_query_reason(reason);
    }
    if let Some(receipt) = entropy {
        restore_policy_entropy(&mut input, receipt)?;
    }
    Ok(decide_input_owned(input))
}

fn include_record(out: &mut BTreeSet<u64>, record: &Mag, cut: u64) -> Result<(), String> {
    let seq = match record {
        Mag::Small { value } => *value,
        Mag::Wide { .. } => return Err("evidence sequence exceeds tape sequence width".to_owned()),
    };
    if seq >= cut {
        return Err(format!(
            "evidence record {seq} is outside exclusive cut {cut}"
        ));
    }
    out.insert(seq);
    Ok(())
}

/// Pin the source records needed by current native listings, books, and governing amendments.
/// Account/custody records already live in the permanent ledger. Full historical replay also
/// uses the tape's verified rolling archive; a missing prefix is a refusal, never a replay pass.
pub fn evidence_dependencies(view: &View) -> Result<Vec<Seq>, String> {
    let cut = view.cut_u64();
    let mut records = BTreeSet::new();
    for listing in view.listings() {
        for record in &listing.records {
            include_record(&mut records, record, cut)?;
        }
    }
    for book in view.books().values() {
        for record in &book.records {
            include_record(&mut records, record, cut)?;
        }
    }
    for fix in view.payout_fixes().values() {
        for record in &fix.records {
            include_record(&mut records, record, cut)?;
        }
    }
    for term in view.venue_terms().values() {
        for record in view.venue_term_records(&term.origin, &term.id) {
            include_record(&mut records, record, cut)?;
        }
    }
    for lineage in view.source_lineages().values() {
        for revision in &lineage.revisions {
            include_record(&mut records, &revision.record, cut)?;
        }
        for conflict in &lineage.conflicts {
            for revision in &conflict.competing {
                include_record(&mut records, &revision.record, cut)?;
            }
        }
    }
    if cut > 0 {
        records.insert(cut - 1);
    }
    Ok(records.into_iter().map(Seq).collect())
}

/// A reviewable, exact-cut record and the evidence it retains. This object has no order route.
pub struct PreparedDecision {
    pub record: Record,
    pub dependencies: Vec<Seq>,
}

impl PreparedDecision {
    /// Persist the complete canonical outcome before replacing its inline storage with an
    /// immutable digest/length reference. This changes storage only, never the decision claim.
    pub fn archive_payload(mut self, store: &BlobStore) -> Result<Self, String> {
        let Record::EconomicDecision {
            schema, payload, ..
        } = &mut self.record
        else {
            return Err("prepared record is not an economic decision".to_owned());
        };
        if *schema != ECONOMIC_INLINE_SCHEMA {
            return Err(format!("cannot archive economic schema {schema}"));
        }
        let bytes = u64::try_from(payload.len()).map_err(|_| "economic payload exceeds u64")?;
        let sha256 = store
            .put(payload)
            .map_err(|e| format!("archive economic payload: {e}"))?;
        *payload = EconomicBlobRef { sha256, bytes }.encode();
        *schema = ECONOMIC_BLOB_SCHEMA;
        Ok(self)
    }

    pub fn submission_bytes(&self) -> Result<Vec<u8>, String> {
        let Record::EconomicDecision {
            cut,
            schema,
            payload,
        } = &self.record
        else {
            return Err("prepared record is not an economic decision".to_owned());
        };
        let mut output = Vec::new();
        write!(&mut output, "{{\"cut\":{},", cut.0).map_err(|e| e.to_string())?;
        match *schema {
            ECONOMIC_INLINE_SCHEMA => {
                // Validate without constructing a second copy of every witness and obligation.
                serde_json::from_slice::<serde::de::IgnoredAny>(payload)
                    .map_err(|e| e.to_string())?;
                output.extend_from_slice(b"\"decision\":");
                output.extend_from_slice(payload);
            }
            ECONOMIC_BLOB_SCHEMA => {
                let reference = EconomicBlobRef::decode(payload).map_err(|e| e.to_string())?;
                output.extend_from_slice(b"\"decision_blob\":");
                serde_json::to_writer(
                    &mut output,
                    &json!({"sha256":reference.sha256,"bytes":reference.bytes}),
                )
                .map_err(|e| e.to_string())?;
            }
            unknown => return Err(format!("unsupported economic schema {unknown}")),
        }
        output.extend_from_slice(b",\"evidence_seqs\":[");
        for (index, seq) in self.dependencies.iter().enumerate() {
            if index != 0 {
                output.push(b',');
            }
            write!(&mut output, "{}", seq.0).map_err(|e| e.to_string())?;
        }
        write!(
            &mut output,
            "],\"kind\":\"economic_decision\",\"schema\":{schema}}}"
        )
        .map_err(|e| e.to_string())?;
        Ok(output)
    }
}

pub fn prepare(view: &View, decision: &EconomicDecision) -> Result<PreparedDecision, String> {
    if decision.cut != view.cut_u64() {
        return Err("decision and evidence view have different cuts".to_owned());
    }
    let mut payload = Vec::new();
    write_canonical_payload(decision, &mut payload)?;
    Ok(PreparedDecision {
        record: Record::EconomicDecision {
            cut: Seq(decision.cut),
            schema: ECONOMIC_SCHEMA,
            payload,
        },
        dependencies: evidence_dependencies(view)?,
    })
}

/// Submit to the capture process's dedicated read-only lane and require its durable receipt.
pub fn persist_live(
    tape_dir: &Path,
    view: &View,
    decision: &EconomicDecision,
) -> Result<Seq, String> {
    persist_live_with_blob_store(tape_dir, &BlobStore::for_tape_dir(tape_dir), view, decision)
}

/// Use the same explicitly configured archive as the evidence fold and recorder.
pub fn persist_live_with_blob_store(
    tape_dir: &Path,
    store: &BlobStore,
    view: &View,
    decision: &EconomicDecision,
) -> Result<Seq, String> {
    let prepared = prepare(view, decision)?.archive_payload(store)?;
    let receipt = Submitter::decisions(tape_dir)
        .send(&prepared.submission_bytes()?)
        .map_err(|e| format!("persist economic decision: {e}"))?;
    let (kind, sequence) = receipt
        .split_once(':')
        .ok_or_else(|| format!("invalid durable decision receipt: {receipt}"))?;
    if kind != "recorded" {
        return Err(format!("invalid durable decision receipt kind: {kind}"));
    }
    let seq = sequence
        .parse::<u64>()
        .map_err(|e| format!("invalid durable decision sequence: {e}"))?;
    if seq < decision.cut {
        return Err("decision receipt precedes its evidence cut".to_owned());
    }
    Ok(Seq(seq))
}

fn recorded_at(tape_dir: &Path, sequence: Seq) -> Result<Record, String> {
    let mut reader = TapeReader::open_with_rolling_limit(tape_dir, 0).map_err(|error| error.to_string())?;
    while let Some(envelope) = reader.read_next().map_err(|error| error.to_string())? {
        if envelope.seq == sequence {
            return Ok(envelope.record);
        }
        if envelope.seq > sequence {
            break;
        }
    }
    Err(format!("durable custody receipt {} has no original permanent record", sequence.0))
}

/// Record the chosen plan before exposing any native submission. This is read-only custody:
/// order dispatch and the operator's current authorization remain separate requirements.
pub fn commit_policy_plan(
    tape_dir: &Path,
    store: &BlobStore,
    view: &View,
    decision: &mut EconomicDecision,
    at: &UtcInstant,
    deadline_monotonic_ns: u64,
    id_prefix: &str,
) -> Result<Seq, String> {
    decision.check_production_admission()?;
    decision.policy_entropy.as_ref()
        .ok_or("the source policy has no complete selection receipt")?
        .verify_journal(tape_dir)?;
    let bodies = crate::decide::encode_economic_order_submissions(
        decision, view, at, deadline_monotonic_ns, id_prefix)?;
    let decision_sha256 = decision.decision_digest()?;
    let native_bodies_sha256 = native_bodies_digest(&bodies)?;
    let prepared = prepare(view, decision)?.archive_payload(store)?;
    compare_record_with_blob_store(&prepared.record, view, store)?;
    let decision_seq = persist_live_with_blob_store(tape_dir, store, view, decision)?;
    if recorded_at(tape_dir, decision_seq)? != prepared.record {
        return Err("economic custody receipt does not identify the original complete decision".to_owned());
    }
    let request = serde_json::to_vec(&json!({
        "kind":"policy_commitment", "cut":decision.cut, "decision_seq":decision_seq.0,
        "decision_sha256":decision_sha256, "native_bodies_sha256":native_bodies_sha256
    })).map_err(|error| error.to_string())?;
    let receipt = Submitter::decisions(tape_dir).send(&request)
        .map_err(|error| format!("commit native policy plan: {error}"))?;
    let mut fields = receipt.split(':');
    let (Some("committed"), Some(sequence_field), None) =
        (fields.next(), fields.next(), fields.next()) else {
            return Err("invalid policy commitment receipt".to_owned());
        };
    let sequence = sequence_field.parse::<u64>().map_err(|error| error.to_string())?;
    if sequence_field != sequence.to_string() {
        return Err("noncanonical policy commitment sequence".to_owned());
    }
    let Record::PolicyCommitment { cut, decision_seq: original_seq,
        decision_sha256: original_decision, native_bodies_sha256: original_bodies } =
        recorded_at(tape_dir, Seq(sequence))? else {
            return Err("native-plan receipt does not identify a policy commitment".to_owned());
        };
    if cut.0 != decision.cut || original_decision != decision_sha256 || original_bodies != native_bodies_sha256 {
        return Err("native-plan custody receipt changed the source cut, complete decision or wire bodies".to_owned());
    }
    // An idempotent request may return the earlier identical commitment and decision record.
    let original = recorded_at(tape_dir, original_seq)?;
    compare_record_with_blob_store(&original, view, store)?;
    decision.attach_commitment(CommittedPolicyPlan {
        cut: decision.cut, decision_sha256, native_bodies_sha256,
    });
    Ok(Seq(sequence))
}

/// Compare generated canonical bytes with the retained payload using constant extra space.
/// Equality also establishes valid canonical JSON: the expected bytes come from the serializer.
struct PayloadComparison<R: Read> {
    recorded: R,
    buffer: [u8; 8192],
    position: usize,
    first_mismatch: Option<usize>,
}

impl<R: Read> PayloadComparison<R> {
    fn new(recorded: R) -> Self {
        Self {
            recorded,
            buffer: [0u8; 8192],
            position: 0,
            first_mismatch: None,
        }
    }

    fn finish(mut self) -> Result<R, String> {
        let mut trailing = [0u8; 1];
        let extra = self
            .recorded
            .read(&mut trailing)
            .map_err(|e| e.to_string())?;
        let mismatch = self
            .first_mismatch
            .or_else(|| (extra != 0).then_some(self.position));
        match mismatch {
            Some(position) => Err(format!("economic replay mismatch at byte {position}")),
            None => Ok(self.recorded),
        }
    }
}

impl<R: Read> Write for PayloadComparison<R> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        for expected in bytes.chunks(self.buffer.len()) {
            let mut filled = 0;
            while filled < expected.len() {
                match self.recorded.read(&mut self.buffer[filled..expected.len()]) {
                    Ok(0) => break,
                    Ok(count) => filled += count,
                    Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(error) => return Err(error),
                }
            }
            if self.first_mismatch.is_none() {
                self.first_mismatch = expected
                    .iter()
                    .zip(&self.buffer[..filled])
                    .position(|(want, actual)| want != actual)
                    .map(|offset| self.position + offset)
                    .or_else(|| (filled != expected.len()).then_some(self.position + filled));
            }
            self.position = self
                .position
                .checked_add(expected.len())
                .ok_or_else(|| std::io::Error::other("canonical payload length overflow"))?;
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

#[derive(Deserialize)]
struct RecordedEntropy {
    policy_entropy: Option<PolicyEntropyReceipt>,
}

/// Read just the independent draw receipt; all other payload fields are skipped, not used as
/// compiler inputs. The complete output is subsequently compared against fresh reconstruction.
fn recorded_entropy<R: Read>(reader: R) -> Result<Option<PolicyEntropyReceipt>, String> {
    let envelope: RecordedEntropy = serde_json::from_reader(reader)
        .map_err(|error| format!("economic entropy receipt: {error}"))?;
    Ok(envelope.policy_entropy)
}

fn compare_payload<R: Read>(
    view: &View,
    recorded: R,
    entropy: Option<PolicyEntropyReceipt>,
) -> Result<R, String> {
    let decision = recompute_with_entropy(view, entropy)?;
    let mut comparison = PayloadComparison::new(recorded);
    write_canonical_payload(&decision, &mut comparison)?;
    comparison.finish()
}

/// Compare a legacy inline claim with a newly reconstructed production result.
pub fn compare_record(record: &Record, view: &View) -> Result<(), String> {
    compare_record_inner(record, view, None)
}

/// Verify archived bytes and compare every canonical output byte with the production result.
pub fn compare_record_with_blob_store(
    record: &Record,
    view: &View,
    store: &BlobStore,
) -> Result<(), String> {
    compare_record_inner(record, view, Some(store))
}

fn compare_record_inner(
    record: &Record,
    view: &View,
    store: Option<&BlobStore>,
) -> Result<(), String> {
    let Record::EconomicDecision {
        cut,
        schema,
        payload,
    } = record
    else {
        return Err("record is not an economic decision".to_owned());
    };
    if cut.0 != view.cut_u64() {
        return Err(format!(
            "cut mismatch: record {}, replay {}",
            cut.0,
            view.cut_u64()
        ));
    }
    match *schema {
        ECONOMIC_INLINE_SCHEMA => {
            let entropy = recorded_entropy(payload.as_slice())?;
            compare_payload(view, payload.as_slice(), entropy).map(|_| ())
        }
        ECONOMIC_BLOB_SCHEMA => {
            let reference = EconomicBlobRef::decode(payload).map_err(|e| e.to_string())?;
            let store = store.ok_or("economic payload archive is not attached")?;
            let unavailable = |error: std::io::Error| {
                format!(
                    "economic payload unavailable: sha256={} expected_bytes={} reason={:?}",
                    tape::blob::digest_hex(&reference.sha256),
                    reference.bytes,
                    error.kind()
                )
            };
            store
                .verify_blob(&reference.sha256, Some(reference.bytes))
                .map_err(unavailable)?;
            let entropy_reader = store
                .reader(reference.sha256, reference.bytes)
                .map_err(unavailable)?;
            let mut entropy_reader = BufReader::with_capacity(64 * 1024, entropy_reader);
            let entropy = recorded_entropy(&mut entropy_reader)?;
            entropy_reader.into_inner().finish().map_err(unavailable)?;
            let reader = store
                .reader(reference.sha256, reference.bytes)
                .map_err(unavailable)?;
            let compared =
                compare_payload(view, BufReader::with_capacity(64 * 1024, reader), entropy)?;
            compared.into_inner().finish().map_err(unavailable)
        }
        unknown => Err(format!("unsupported economic schema {unknown}")),
    }
}

#[derive(Debug, Default)]
pub struct ReplayReport {
    pub decisions: u64,
    pub matched: u64,
    pub last_evidence_cut: Option<u64>,
    pub last_decision_seq: Option<u64>,
}

impl ReplayReport {
    pub fn to_json(&self) -> Value {
        json!({"decisions":self.decisions,"matched":self.matched,
            "last_evidence_cut":self.last_evidence_cut,"last_decision_seq":self.last_decision_seq,
            "complete":self.decisions > 0 && self.decisions == self.matched})
    }
}

fn open_desk(
    tape_dir: &Path,
    archive: Option<&Path>,
    blob_dir: Option<&Path>,
) -> Result<Desk, String> {
    let mut desk = match archive {
        Some(path) => Desk::open_view_only_with_archive(tape_dir, path),
        None => Desk::open_view_only(tape_dir),
    }
    .map_err(|e| e.to_string())?;
    if let Some(path) = blob_dir {
        desk.set_blob_dir(path.to_path_buf());
    }
    Ok(desk)
}

/// Verify every decision from original records. The scan and reconstruction have independent
/// readers. Older-cut decisions arriving later are reconstructed by a fresh fold. We require
/// the entire exact prefix and zero decode errors, including when a retention receipt permits
/// a reader to jump a missing rolling range for ordinary monitoring.
pub fn verify_tape(tape_dir: &Path, archive: Option<&Path>) -> Result<ReplayReport, String> {
    verify_tape_with_blob_dir(tape_dir, archive, None)
}

/// Replay with a separately restored content-addressed body archive. Relocation changes only
/// the reader's I/O source; original publisher identities, digests and cuts remain unchanged.
pub fn verify_tape_with_blob_dir(
    tape_dir: &Path,
    archive: Option<&Path>,
    blob_dir: Option<&Path>,
) -> Result<ReplayReport, String> {
    let mut records = match archive {
        Some(path) => TapeReader::open_with_archive(tape_dir, path),
        None => TapeReader::open(tape_dir),
    }
    .map_err(|e| e.to_string())?;
    let mut desk = open_desk(tape_dir, archive, blob_dir)?;
    // Only sequences actually read establish prefix continuity. Neither the compiler nor this
    // reader imports local declarations or source documents outside the recorded prefix.
    let mut replayed_cut = 0;
    let mut report = ReplayReport::default();
    while let Some(envelope) = records.read_next().map_err(|e| e.to_string())? {
        let Record::EconomicDecision { cut, .. } = &envelope.record else {
            continue;
        };
        report.decisions += 1;
        if replayed_cut > cut.0 {
            desk = open_desk(tape_dir, archive, blob_dir)?;
            replayed_cut = 0;
        }
        while replayed_cut < cut.0 {
            let expected = replayed_cut;
            let seq = desk
                .step_one()
                .map_err(|e| e.to_string())?
                .ok_or_else(|| format!("evidence ends before decision cut {}", cut.0))?;
            if seq != expected {
                return Err(format!(
                    "replay evidence is missing at {expected}; next retained record is {seq}; provide the verified archive"
                ));
            }
            replayed_cut = seq.checked_add(1).ok_or("replay sequence overflow")?;
        }
        if desk.counts().decode_errors != 0 {
            return Err(format!(
                "evidence prefix has {} decode errors",
                desk.counts().decode_errors
            ));
        }
        desk.fold_mut()
            .prepare_source_texts()
            .map_err(|error| format!("replay cut {} source text: {error}", cut.0))?;
        compare_record_with_blob_store(&envelope.record, desk.view(), &desk.blob_store())
            .map_err(|e| format!("decision {}: {e}", envelope.seq.0))?;
        report.matched += 1;
        report.last_evidence_cut = Some(cut.0);
        report.last_decision_seq = Some(envelope.seq.0);
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compare_values(expected: &Value, recorded: &Value) -> Result<(), String> {
        let bytes = serde_json::to_vec(recorded).expect("record JSON");
        let mut comparison = PayloadComparison::new(bytes.as_slice());
        serde_json::to_writer(&mut comparison, expected).expect("stream expected JSON");
        comparison.finish().map(|_| ())
    }

    #[test]
    fn exact_payload_comparison_refuses_numeric_source_and_shape_mutations() {
        let expected = json!({"cut":9,"input_sha256":[1,2,3],"growth":{"lower":"1/3","upper":"2/3","candidate":["4/5"]}});
        assert!(compare_values(&expected, &expected).is_ok());
        for (pointer, forged) in [
            ("/cut", json!(10)),
            ("/input_sha256/1", json!(7)),
            ("/growth/lower", json!("0.3333333333333333")),
            ("/growth/candidate", json!([])),
        ] {
            let mut changed = expected.clone();
            *changed.pointer_mut(pointer).expect("field") = forged;
            assert!(compare_values(&expected, &changed).is_err(), "{pointer}");
        }
        let mut extra = expected.clone();
        extra["extra"] = json!(true);
        assert!(compare_values(&expected, &extra).is_err());

        let bytes = serde_json::to_vec(&expected).expect("canonical JSON");
        for recorded in [&bytes[..], &bytes[..bytes.len() - 1], b"{}"] {
            let mut comparison = PayloadComparison::new(recorded);
            for chunk in bytes.chunks(3) {
                comparison.write_all(chunk).expect("compare chunk");
            }
            assert_eq!(comparison.finish().is_ok(), recorded == bytes);
        }
        let mut longer = bytes.clone();
        longer.push(b' ');
        let mut comparison = PayloadComparison::new(longer.as_slice());
        comparison.write_all(&bytes).expect("compare prefix");
        assert!(comparison.finish().is_err());
    }

    #[test]
    fn decision_submission_preserves_raw_json_and_refuses_invalid_payload() {
        let payload = json!({"admitted":false,"quantity":"1/3","name":"a\\b\"c"});
        let mut prepared = PreparedDecision {
            record: Record::EconomicDecision {
                cut: Seq(9),
                schema: ECONOMIC_SCHEMA,
                payload: serde_json::to_vec(&payload).expect("record JSON"),
            },
            dependencies: vec![Seq(2), Seq(8)],
        };
        let bytes = prepared.submission_bytes().expect("submission bytes");
        let decoded: Value = serde_json::from_slice(&bytes).expect("independent JSON reader");
        assert_eq!(
            decoded,
            json!({"cut":9,"schema":1,"kind":"economic_decision","evidence_seqs":[2,8],"decision":payload})
        );
        let Record::EconomicDecision { payload, .. } = &mut prepared.record else {
            unreachable!();
        };
        *payload = b"{".to_vec();
        assert!(prepared.submission_bytes().is_err());
    }
}
