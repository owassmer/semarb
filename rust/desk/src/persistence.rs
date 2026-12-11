//! Durable economic decisions and independent reconstruction at the same exclusive tape cut.
//!
//! Recording a derived decision conveys no order authority. The source identity is committed by
//! SHA-256; replay reconstructs it from original records and runs the production compiler and
//! exact verifier again. Recorded witnesses are compared with that reconstruction, never trusted
//! as replacement market, account, or governing evidence.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::Path;

use exact::num::Mag;
use reading::corpus::Corpus;
use serde_json::{json, Value};
use tape::record::{Record, Seq};
use tape::sha256::Sha256;
use tape::store::TapeReader;
use tape::submission::Submitter;
use view::View;

use crate::economic::{compile_view, decide_input_owned, EconomicDecision};
use crate::Desk;

pub const ECONOMIC_SCHEMA: u16 = 1;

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

/// Rebuild the native problem at the View's own recorded time, without a wall-clock override.
pub fn recompute(view: &View) -> Result<EconomicDecision, String> {
    let at = view
        .current_utc()
        .ok_or("evidence cut has no recorded UTC time")?;
    let input = {
        let corpus = Corpus::from_view(view);
        compile_view(view, &corpus, &at)
    };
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
    pub fn submission_bytes(&self) -> Result<Vec<u8>, String> {
        let Record::EconomicDecision {
            cut,
            schema,
            payload,
        } = &self.record
        else {
            return Err("prepared record is not an economic decision".to_owned());
        };
        // Validate the embedded JSON without constructing a second copy of every witness and
        // acquisition object. The receiver independently validates the submission boundary.
        serde_json::from_slice::<serde::de::IgnoredAny>(payload).map_err(|e| e.to_string())?;
        let mut output = Vec::new();
        write!(&mut output, "{{\"cut\":{},\"decision\":", cut.0).map_err(|e| e.to_string())?;
        output.extend_from_slice(payload);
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
    let prepared = prepare(view, decision)?;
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

/// Compare generated canonical bytes with the retained payload using constant extra space.
/// Equality also establishes valid canonical JSON: the expected bytes come from the serializer.
struct PayloadComparison<'a> {
    recorded: &'a [u8],
    position: usize,
    first_mismatch: Option<usize>,
}

impl<'a> PayloadComparison<'a> {
    fn new(recorded: &'a [u8]) -> Self {
        Self {
            recorded,
            position: 0,
            first_mismatch: None,
        }
    }

    fn finish(self) -> Result<(), String> {
        let mismatch = self.first_mismatch.or_else(|| {
            (self.position != self.recorded.len()).then_some(self.position.min(self.recorded.len()))
        });
        match mismatch {
            Some(position) => Err(format!("economic replay mismatch at byte {position}")),
            None => Ok(()),
        }
    }
}

impl Write for PayloadComparison<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let end = self
            .position
            .checked_add(bytes.len())
            .ok_or_else(|| std::io::Error::other("canonical payload length overflow"))?;
        if self.first_mismatch.is_none() {
            let retained = &self.recorded
                [self.position.min(self.recorded.len())..end.min(self.recorded.len())];
            self.first_mismatch = bytes
                .iter()
                .zip(retained)
                .position(|(expected, actual)| expected != actual)
                .map(|offset| self.position + offset)
                .or_else(|| {
                    (bytes.len() > retained.len()).then_some(self.position + retained.len())
                });
        }
        self.position = end;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Compare the complete recorded claim with a newly reconstructed production result.
pub fn compare_record(record: &Record, view: &View) -> Result<(), String> {
    let Record::EconomicDecision {
        cut,
        schema,
        payload,
    } = record
    else {
        return Err("record is not an economic decision".to_owned());
    };
    if *schema != ECONOMIC_SCHEMA {
        return Err(format!("unsupported economic schema {schema}"));
    }
    if cut.0 != view.cut_u64() {
        return Err(format!(
            "cut mismatch: record {}, replay {}",
            cut.0,
            view.cut_u64()
        ));
    }
    let decision = recompute(view)?;
    let mut comparison = PayloadComparison::new(payload);
    write_canonical_payload(&decision, &mut comparison)?;
    comparison.finish()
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
        compare_record(&envelope.record, desk.view())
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
        let mut comparison = PayloadComparison::new(&bytes);
        serde_json::to_writer(&mut comparison, expected).expect("stream expected JSON");
        comparison.finish()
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
        let mut comparison = PayloadComparison::new(&longer);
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
