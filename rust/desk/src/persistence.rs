//! Durable economic decisions and independent reconstruction at the same exclusive tape cut.
//!
//! Recording a derived decision conveys no order authority. The source identity is committed by
//! SHA-256; replay reconstructs it from original records and runs the production compiler and
//! exact verifier again. Recorded witnesses are compared with that reconstruction, never trusted
//! as replacement market, account, or governing evidence.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Read, Write};
use std::path::Path;

use crate::execution::Feedback;
use exact::num::Mag;
use reading::corpus::Corpus;
use serde_json::{json, Value};
use tape::blob::BlobStore;
use tape::record::{EconomicBlobRef, Record, Seq, ECONOMIC_BLOB_SCHEMA, ECONOMIC_INLINE_SCHEMA};
use tape::sha256::Sha256;
use tape::submission::Submitter;
use view::View;

use crate::economic::{compile_view, decide_input_owned, EconomicDecision};
use crate::Desk;
#[path="policy_interests.rs"]
mod interests;

pub const ECONOMIC_SCHEMA: u16 = ECONOMIC_INLINE_SCHEMA;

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

pub(crate) fn input_identity_digest(identity: &Value) -> Result<[u8; 32], String> {
    let mut hasher = InputDigest(Sha256::new());
    serde_json::to_writer(&mut hasher, identity).map_err(|e| e.to_string())?;
    Ok(hasher.0.finalize())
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
    let fields = BTreeMap::from([
        (
            "input_sha256",
            json!(input_identity_digest(&decision.input_identity)?),
        ),
        (
            "input_encoding",
            json!("canonical serde_json ordered-map UTF-8, schema 1"),
        ),
    ]);
    decision.write_outcome_json_with_fields(writer, &fields)
}

/// A paired inspection artifact. The exact-only member keeps its existing
/// canonical encoding; the separately identified shadow is never submitted as
/// an exact EconomicDecision record or accepted by that record's replay schema.
pub fn write_assessed_payload<W: Write>(
    assessment: &crate::decide::ShadowAssessment,
    summary: &crate::decide::DecisionSummary,
    writer: &mut W,
) -> Result<(), String> {
    let exact = summary
        .economic
        .as_ref()
        .ok_or("assessed output has no exact-only decision")?;
    let shadow = summary
        .shadow
        .as_ref()
        .ok_or("assessed output has no shadow outcome")?;
    let issue = assessment.issue();
    if summary.cut != assessment.view().cut_u64()
        || exact.cut != summary.cut
        || issue.manifest.cut != summary.cut
        || match shadow {
            Ok(decision) => decision.cut != summary.cut,
            Err(_) => false,
        }
    {
        return Err("assessed output and issued evidence have different cuts".into());
    }
    let family = issue
        .manifest
        .calibration
        .as_ref()
        .ok_or("assessed output has no calibration protocol")?;
    let receipt = json!({
        "tape": issue.tape,
        "issue_seq": issue.seq,
        "issued_law_sha256": issue.manifest_sha256,
        "evidence_cut": issue.manifest.cut,
        "protocol": family.protocol,
        "risk": family.risk,
        "survivors": crate::economic::shadow::survivor_evidence(assessment.survivors()),
    });
    writer
        .write_all(b"{\"schema\":1,\"kind\":\"assessed_economic_decision\",\"assessment\":")
        .map_err(|e| e.to_string())?;
    serde_json::to_writer(&mut *writer, &receipt).map_err(|e| e.to_string())?;
    writer
        .write_all(b",\"exact\":")
        .map_err(|e| e.to_string())?;
    write_canonical_payload(exact, writer)?;
    writer
        .write_all(b",\"shadow\":")
        .map_err(|e| e.to_string())?;
    match shadow {
        Ok(decision) => {
            writer
                .write_all(b"{\"decision\":")
                .map_err(|e| e.to_string())?;
            write_canonical_payload(decision, writer)?;
            writer.write_all(b"}").map_err(|e| e.to_string())?;
        }
        Err(reason) => {
            serde_json::to_writer(&mut *writer, &json!({"error": reason}))
                .map_err(|e| e.to_string())?;
        }
    }
    writer.write_all(b"}").map_err(|e| e.to_string())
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
    // Include inherited parent evidence too, but keep only its sequence numbers.
    for listing in view.resolved_listings() {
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

/// A paired study lives outside the authoritative tape. Publish only a complete synced
/// file, never replace an existing claim, and independently reproduce every byte on replay.
pub(crate) fn comparison_file(
    path: &Path,
    verify: bool,
    write: impl Fn(&mut dyn Write) -> Result<(), String>,
) -> Result<(), String> {
    use std::fs::{self, File, OpenOptions};
    use std::io::{BufWriter, ErrorKind};
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let io = |e: std::io::Error| format!("assessment {}: {e}", path.display());
    let compare = |file| {
        let mut cmp = PayloadComparison::new(BufReader::new(file));
        write(&mut cmp)?;
        cmp.finish().map(|_| ())
    };
    match File::open(path) {
        Ok(file) => return compare(file),
        Err(e) if !verify && e.kind() == ErrorKind::NotFound => {}
        Err(e) => return Err(io(e)),
    }
    let dir = path.parent().ok_or("assessment file has no directory")?;
    fs::create_dir_all(dir).map_err(io)?;
    let (tmp, file) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = dir.join(format!(".assessment-{}-{id}.tmp", std::process::id()));
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        match options.open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(io(e)),
        }
    };
    let publish = (|| {
        let mut writer = BufWriter::new(file);
        write(&mut writer)?;
        writer.flush().map_err(io)?;
        writer.get_ref().sync_all().map_err(io)?;
        match fs::hard_link(&tmp, path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {
                compare(File::open(path).map_err(io)?)
            }
            Err(e) => Err(io(e)),
        }
    })();
    let removed = fs::remove_file(tmp);
    publish?;
    removed.map_err(io)?;
    File::open(dir).and_then(|f| f.sync_all()).map_err(io)
}

fn compare_payload<R: Read>(
    decision: EconomicDecision,
    recorded: R,
) -> Result<(R, EconomicDecision), String> {
    let mut comparison = PayloadComparison::new(recorded);
    write_canonical_payload(&decision, &mut comparison)?;
    Ok((comparison.finish()?, decision))
}

/// Compare a legacy inline claim with a newly reconstructed production result.
pub fn compare_record(record: &Record, view: &View) -> Result<(), String> {
    compare_record_inner(record, view, None, None).map(drop)
}

/// Verify archived bytes and compare every canonical output byte with the production result.
pub fn compare_record_with_blob_store(
    record: &Record,
    view: &View,
    store: &BlobStore,
) -> Result<(), String> {
    compare_record_inner(record, view, Some(store), None).map(drop)
}

fn compare_record_inner(
    record: &Record,
    view: &View,
    store: Option<&BlobStore>,
    issued: Option<EconomicDecision>,
) -> Result<EconomicDecision, String> {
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
    let decision = match issued {
        Some(d) => d,
        None => recompute(view)?,
    };
    match *schema {
        ECONOMIC_INLINE_SCHEMA => {
            compare_payload(decision, payload.as_slice()).map(|(_, decision)| decision)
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
            let reader = store
                .reader(reference.sha256, reference.bytes)
                .map_err(unavailable)?;
            let (compared, decision) =
                compare_payload(decision, BufReader::with_capacity(64 * 1024, reader))?;
            compared.into_inner().finish().map_err(unavailable)?;
            Ok(decision)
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

pub(crate) fn open_desk(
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

/// Physical context kept next to the canonical fold. A bare View cannot invent
/// original issuance, the host run, a word, or an independent verifier.
#[derive(Default)]
pub(crate) struct PolicyContext {
    interests: interests::Interests,
    receipts: crate::receipts::Receipts,
    panel: crate::settlement::response::transport::Panel,
    pub(crate) publications: crate::economic::policy::Publications,
    cursor: crate::settlement::journal::EconomicCursor,
    prefix: crate::settlement::journal::Prefix,
    run: Option<(u64, u64)>,
    word: Option<u64>,
    verifier: Option<(u64, intake::execution::Verifier)>,
    clock: Option<tape::clock::Stamp>,
    issued: bool,
    next: u64,
    journal: Option<Box<crate::settlement::journal::Journal>>,
}

impl PolicyContext {
    pub(crate) fn before(
        &mut self,
        env: &tape::record::Envelope,
    ) -> Result<bool, crate::DeskError> {
        let mut ended = false;
        let bytes = tape::record::encode_envelope(env).map_err(crate::DeskError::Tape)?;
        self.prefix.commit(&bytes);
        self.receipts
            .push(env.seq.0, bytes)
            .map_err(crate::DeskError::Tape)?;
        match &env.record {
            Record::Began { run_id, .. } => {
                ended = true;
                self.run = Some((env.seq.0, *run_id));
                self.word = None;
                self.verifier = None;
                self.clock = None;
            }
            Record::Word { .. } => {
                self.word = Some(env.seq.0);
                self.verifier = None;
            }
            Record::Stopped { .. } => {
                ended = true;
                self.run = None;
                self.word = None;
                self.verifier = None;
            }
            Record::Frame {
                origin, channel, ..
            } if origin == "capture" && channel == intake::execution::VERIFIER_CHANNEL => {
                let pin = intake::execution::Verifier::decode(env)
                    .map_err(|e| crate::DeskError::Tape(std::io::Error::other(e)))?;
                if self.verifier.replace((env.seq.0, pin)).is_some() {
                    return Err(crate::DeskError::Tape(std::io::Error::other(
                        "repeated verifier",
                    )));
                }
            }
            Record::Forecast { .. }
            | Record::Frame { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::EconomicDecision { .. } => {}
        }
        let mut now = env.stamp;
        if let Some(prev) = self.clock {
            now.wall_ns = now.wall_ns.max(prev.wall_ns);
            now.monotonic_ns = now.monotonic_ns.max(prev.monotonic_ns);
        }
        self.clock = Some(now);
        Ok(ended)
    }
    pub(crate) fn after(
        &mut self,
        desk: &Desk,
        out: &intake::FoldOutcome,
        ended: bool,
    ) -> Result<(), String> {
        if out.cut != self.next || out.decode_error.is_some() {
            return Err(format!("incomplete physical evidence at {}", self.next));
        }
        self.next = self.next.checked_add(1).ok_or("policy sequence overflow")?;
        self.publications.observe(desk.view(), &out.events)?;
        self.issued |= out.forecast_receipt.is_some();
        if ended {
            self.panel.interrupt(self.next)?;
        }
        let clock = self.clock.ok_or("no physical clock")?;
        self.interests.observe(desk,out,clock,ended)?;
        self.panel.step(
            desk,
            self.run.map(|x| x.0),
            clock.monotonic_ns,
            clock.wall_ns,
            out,
        )?;
        Ok(())
    }
    fn step(&mut self, desk: &mut Desk) -> Result<Option<u64>, String> {
        let mut ended = false;
        let Some(out) = desk
            .step_observed(|env| {
                ended = self.before(env)?;
                Ok(())
            })
            .map_err(|e| e.to_string())?
        else {
            return Ok(None);
        };
        self.after(desk, &out, ended)?;
        Ok(Some(out.cut))
    }

    pub(crate) fn pending_blocks(&mut self,view:&View,through:tape::clock::Stamp,blocks:impl Fn(&view::Key)->bool)->bool {
        let (Some(now),Some(uncertainty))=(self.clock,view.clock_uncertainty_ns()) else{return true};
        self.interests.pending_blocks(view,through,blocks) || self.interests.active_issues().any(|seq| self.panel.crosses_lease(seq,now,through,uncertainty))
    }
    pub(crate) fn trigger(&self)->Option<u64>{self.interests.trigger}
    pub(crate) fn issue(&self)->Option<u64>{self.interests.latest()}
    pub(crate) fn last_funding(&self) -> Option<u64> {
        self.interests.last_funding
    }
    pub(crate) fn publications_ready(&mut self, view:&View)->Result<bool,String>{
        if self.issue().is_some() {
            self.interests.refresh(view, &view.current_utc().ok_or("missing dependency time")?);
        }
        Ok(self.publications.advance(view,false)? || self.interests.ready(view,&self.publications)?)
    }

    /// Advance the independent forecast audit before attaching a live
    /// subscription. The first comparison must not replay the entire archive
    /// while the bounded live queue fills behind it.
    pub(crate) fn warm(&mut self, desk: &Desk, tape: &Path, archive: Option<&Path>) -> Result<(), String> {
        self.publications.advance(desk.view(), true)?;
        if self.issued {
            let indices = self.advance_audit(desk, tape, archive)?;
            let journal = self.journal.as_ref().ok_or("missing physical audit")?;
            for index in indices {
                if journal.binding(index)?.manifest.observation.is_some() {
                    self.cursor.with_issue(journal, index, |_| ())?;
                }
            }
        }
        Ok(())
    }

    fn advance_audit(&mut self, desk: &Desk, tape: &Path, archive: Option<&Path>) -> Result<Vec<usize>, String> {
        if self.journal.is_none() {
            self.journal = Some(Box::new(
                crate::settlement::journal::Journal::receipt_audit(
                    tape,
                    desk.blob_store(),
                    archive,
                    self.receipts.clone(),
                )?,
            ));
        }
        self.journal.as_mut().ok_or("missing physical audit")?
            .advance_comparisons(self.next, self.prefix)
    }
    fn epoch(&self) -> Option<crate::economic::policy::Epoch> {
        let (run_seq, run_id) = self.run?;
        let word_seq = self.word?;
        self.clock?;
        (self
            .verifier
            .as_ref()
            .is_some_and(|(seq, v)| v.run_id == run_id && *seq > word_seq)
            && run_seq < word_seq)
            .then_some(crate::economic::policy::Epoch {
                run_seq,
                run_id,
                word_seq,
            })
    }

    pub(crate) fn select(
        &mut self,
        desk: &Desk,
        tape: &Path,
        archive: Option<&Path>,
        feedback: &Feedback,
    ) -> Result<(Option<EconomicDecision>, Vec<Value>), String> {
        if self.next != desk.view().cut_u64() || desk.counts().decode_errors != 0 {
            return Err("policy context differs from economic cut".into());
        }
        let continuation = feedback.continuation(desk.view())?;
        if !self.issued {
            let rows = if self.last_funding().is_some() || continuation.is_some() {
                vec![json!({"decision":"hold", "cut":self.next, "refused":"no current forecast window",
                    "funding_seq":self.last_funding(), "continuation":continuation})]
            } else {
                vec![]
            };
            return Ok((None, rows));
        }
        if !self.publications_ready(desk.view())? {
            self.publications.advance(desk.view(), true)?;
        }
        let epoch = self.epoch();
        self.advance_audit(desk, tape, archive)?;
        let journal = self.journal.as_mut().ok_or("missing physical audit")?;
        // An expired action is no longer available, but its issue and the
        // evidence it used still belong to this prefix. Never skip that audit
        // just because no new order or balance change woke the reader.
        if self.interests.latest().is_none() && self.interests.trigger.is_none() {
            let rows = vec![json!({"decision":"hold", "cut":self.next,
                "refused":"no current forecast window", "funding_seq":self.interests.last_funding,
                "continuation":continuation, "audited_issues":journal.entries().len(),
                "duplicate_receipts":journal.duplicates(),
                "last_audited_issue":journal.entries().last().map(|entry| entry.issue.seq)})];
            return Ok((None, rows));
        }
        let pins = match self
            .verifier
            .as_ref()
            .and_then(|(_, v)| v.execution_plans.as_deref())
        {
            Some(plans) => plans,
            None => &[],
        };
        let evidence = crate::economic::policy::Evidence {
            run: self.run.map(|x| x.0),
            epoch,
            clock:self.clock,
            pins,
            pinned_at: self.verifier.as_ref().map(|x| x.0),
            panel: &self.panel,
            publications: &self.publications,
            feedback,
        };
        let (mut choice, mut rows) =
            crate::economic::policy::select(desk.view(), journal, &mut self.cursor, evidence)?;
        if let Some(path) = continuation {
            // The current view already supplies cash and all outstanding
            // commitments. Bind provenance only; never add proceeds again.
            if let Some(d) = &mut choice {
                d.input_identity["continuation_sha256"] = json!(input_identity_digest(&path)?);
            }
            let verdict = rows.last_mut().ok_or("missing successor verdict")?;
            verdict["continuation"] = path;
            verdict["funding_seq"] = json!(self.last_funding());
        }
        Ok((choice, rows))
    }
}

/// Per-tape, independent evidence cursor. Never use the live tail in place of
/// the decision's own exclusive prefix, even for delayed decision receipts.
pub(crate) struct DecisionCursor {
    tape: std::path::PathBuf,
    archive: Option<std::path::PathBuf>,
    blobs: Option<std::path::PathBuf>,
    desk: Option<Desk>,
    context: PolicyContext,
}

impl DecisionCursor {
    pub(crate) fn new(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Self {
        Self {
            tape: tape.to_owned(),
            archive: archive.map(Path::to_owned),
            blobs: blobs.map(Path::to_owned),
            desk: None,
            context: PolicyContext::default(),
        }
    }

    /// Advance the economic and forecast readers between decisions. Never
    /// select, reserve or construct an approval on a progress message.
    pub(crate) fn warm(&mut self, cut: u64) -> Result<(), String> {
        self.at(cut)?;
        self.context.warm(
            self.desk.as_ref().ok_or("no verified desk")?,
            &self.tape,
            self.archive.as_deref(),
        )
    }
    pub(crate) fn reuse_publications(&mut self, source: &PolicyContext) {
        self.context.publications.reuse(&source.publications);
    }
    pub(crate) fn verified_view(&self, cut: u64) -> Result<&View, String> {
        self.desk
            .as_ref()
            .map(Desk::view)
            .filter(|v| v.cut_u64() == cut)
            .ok_or_else(|| "wrong replay view".to_owned())
    }

    pub(crate) fn verified_clock(&self, cut: u64) -> Result<tape::clock::Stamp, String> {
        self.verified_view(cut)?;
        self.context.clock.ok_or_else(|| "missing replay clock".to_owned())
    }

    pub(crate) fn select(
        &mut self,
        cut: u64,
        feedback: &Feedback,
    ) -> Result<(Option<EconomicDecision>, Vec<Value>), String> {
        self.at(cut)?;
        let desk = self.desk.as_ref().ok_or("no decision prefix")?;
        self.context
            .select(desk, &self.tape, self.archive.as_deref(), feedback)
    }

    pub(crate) fn at(&mut self, cut: u64) -> Result<&View, String> {
        if self.desk.as_ref().is_none_or(|d| d.counts().records > cut) {
            let previous = std::mem::take(&mut self.context);
            self.context.publications.reuse(&previous.publications);
            self.desk = Some(open_desk(
                &self.tape,
                self.archive.as_deref(),
                self.blobs.as_deref(),
            )?);
        }
        let desk = self.desk.as_mut().ok_or("missing decision cursor")?;
        for expected in desk.counts().records..cut {
            let seq = self
                .context
                .step(desk)?
                .ok_or_else(|| format!("evidence ends before decision cut {cut}"))?;
            if seq != expected {
                return Err(format!("replay evidence is missing at {expected}; next retained record is {seq}; provide the verified archive"));
            }
        }
        if desk.counts().decode_errors != 0 {
            return Err(format!(
                "evidence prefix has {} decode errors",
                desk.counts().decode_errors
            ));
        }
        if desk.view().cut_u64() != cut {
            return Err("invalid economic evidence prefix".into());
        }
        Ok(desk.view())
    }

    pub(crate) fn replay(
        &mut self,
        record: &Record,
        cut: u64,
        seq: u64,
        feedback: &Feedback,
    ) -> Result<EconomicDecision, String> {
        self.at(cut)?;
        let d = self.desk.as_ref().ok_or("missing decision cursor")?;
        let active = if self.context.epoch().is_some() {
            self.context
                .select(d, &self.tape, self.archive.as_deref(), feedback)?
                .0
        } else {
            None
        };
        compare_record_inner(record, d.view(), Some(&d.blob_store()), active)
            .map_err(|e| format!("decision {seq}: {e}"))
    }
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
    let mut journal = crate::execution::ExecutionJournal::open(tape_dir, archive, blob_dir)?;
    journal.catch_up()?;
    Ok(journal.report())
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
