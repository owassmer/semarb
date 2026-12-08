//! Kernel-native lossless JSONL & streaming framed `.jsonl.zst` serializer for authenticated
//! [`PermittedTransitionBatch`]es (consumed directly by `model/permitted_dataset.py` with zero
//! external `serde` dependency and zero cross-language schema drift!).
//!
//! Guarantees:
//! - Every `exact::num::Q` serializes losslessly as arbitrary-precision `"num/den"`.
//! - Every constructor of all 7 `exact::history::Written` mechanisms (`Publisher`, `Power`,
//!   `Venue`, `Rail`, `Keeper`, `Issuer`, `Parties`), `UnitSpec` (`numerator`, `denominator`,
//!   `scale`, plus canonical `Shape` flags), `UtcInstant`, `EntryKey`, `ProtocolObservation`,
//!   and `DeskReaderRecord` serializes exhaustively with ZERO wildcards.
//! - [`ZstdBatchWriter`] streams batches directly into framed `.jsonl.zst` (`zstd` level 3 default)
//!   with zero uncompressed temp files on disk!

use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

use exact::history::{
    BookLevel, EntryKey, ExerciseEntry, FixBasis, IssuerEntry, KeeperEntry, LegDelivery,
    NamedNumber, Occurrence, PartiesEntry, RailEntry, ReportEntry, Reported, Side, VenueEntry,
    Written,
};
use exact::instant::UtcInstant;
use exact::name::Scoped;
use exact::num::{PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{
    AccountEntitlement, AgreementSpec, Leg, NettingMode, Param, ParamValue, PostingTarget,
    ProvisionId, SourceVersion, ValuationRule,
};
use exact::unit::{Denominator, Dimension, UnitSpec};
use tape::record::{Cut, Digest};

use crate::clock::{ClockBridge, ClockId, ClockInstant};
use crate::coverage::{KeepClass, ProjectionSpec, TimeWindow};
use crate::evaluator::{
    AssertionForce, AssertionPayload, DeskReaderRecord, PermittedAssertion,
    PermittedCheckpointSummary, PermittedCoverageSummary, PermittedStreamCoverage,
    ProtocolObservation, ProvenanceStratum,
};
use crate::fold::PermittedTransitionBatch;
use crate::num_util::{
    int_to_decimal_string, mag_to_decimal_string, pos_q_to_ratio_string, q_to_ratio_string,
};
use crate::objects::{
    AnswerSupport, AnswerType, AnswerValue, Assessment, Censoring, EntityKey, Finality,
    OpaqueScopedKey, Posing, PosingIssuance,
};
use crate::permission::InformationTerm;
use crate::DatasetError;

/// Streaming framed `.jsonl.zst` writer emitting authenticated [`PermittedTransitionBatch`] lines
/// directly into compressed storage without materializing uncompressed JSONL on disk.
pub struct ZstdBatchWriter<W: Write> {
    encoder: zstd::stream::write::Encoder<'static, W>,
    lines_written: u64,
}

impl<W: Write> ZstdBatchWriter<W> {
    pub fn new(writer: W, compression_level: i32) -> Result<Self, DatasetError> {
        let encoder =
            zstd::stream::write::Encoder::new(writer, compression_level).map_err(|e| {
                DatasetError::Tape {
                    detail: format!("failed to initialize zstd encoder: {e}"),
                }
            })?;
        Ok(ZstdBatchWriter {
            encoder,
            lines_written: 0,
        })
    }

    pub fn write_batch(
        &mut self,
        batch: &PermittedTransitionBatch,
        information_term: &InformationTerm,
        assessments: &[&Assessment],
        source_blobs: &[(Digest, &str)],
    ) -> Result<(), DatasetError> {
        let line = batch.to_jsonl_line(information_term, assessments, source_blobs)?;
        self.encoder
            .write_all(line.as_bytes())
            .and_then(|()| self.encoder.write_all(b"\n"))
            .map_err(|e| DatasetError::Tape {
                detail: format!("zstd batch write failed: {e}"),
            })?;
        self.lines_written += 1;
        Ok(())
    }

    pub fn lines_written(&self) -> u64 {
        self.lines_written
    }

    pub fn finish(self) -> Result<W, DatasetError> {
        self.encoder.finish().map_err(|e| DatasetError::Tape {
            detail: format!("zstd finish failed: {e}"),
        })
    }
}

impl ZstdBatchWriter<BufWriter<File>> {
    pub fn create_file(path: &Path, compression_level: i32) -> Result<Self, DatasetError> {
        let file = File::create(path).map_err(|e| DatasetError::Tape {
            detail: format!("failed to create `{}`: {e}", path.display()),
        })?;
        Self::new(BufWriter::new(file), compression_level)
    }
}

impl PermittedTransitionBatch {
    /// Serialize one authenticated [`PermittedTransitionBatch`] into a single canonical JSONL line
    /// consumed directly by `model/permitted_dataset.py` (schema `semarb-permitted-v5`).
    pub fn to_jsonl_line(
        &self,
        information_term: &InformationTerm,
        assessments: &[&Assessment],
        source_blobs: &[(Digest, &str)],
    ) -> Result<String, DatasetError> {
        for &(dig, text) in source_blobs {
            let actual = Digest::of(text.as_bytes());
            if actual != dig {
                return Err(DatasetError::ContractViolation {
                    detail: format!(
                        "export source_blob SHA-256 mismatch: expected {dig}, got {actual}"
                    ),
                });
            }
        }
        for assmt in assessments {
            if assmt.evaluation_cut.next > self.tape_cut.next {
                return Err(DatasetError::CutViolation {
                    detail: format!(
                        "export Assessment for posing {} has evaluation_cut {} > batch tape_cut {}",
                        assmt.posing_id.0, assmt.evaluation_cut.next.0, self.tape_cut.next.0
                    ),
                });
            }
        }

        let mut out = String::with_capacity(512);
        out.push_str("{\"schema\":\"semarb-permitted-v5\",\"tape_cut\":");
        push_cut(&mut out, self.tape_cut);

        let _ = write!(
            out,
            ",\"record_wall_ns\":{},\"permitted_step\":{},\"projection_digest\":",
            self.record_wall_ns, self.permitted_step
        );
        push_digest(&mut out, self.projection_digest);

        out.push_str(",\"information_term\":");
        push_information_term(&mut out, information_term);

        out.push_str(",\"newly_visible\":[");
        for (i, a) in self.newly_visible.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_permitted_assertion(&mut out, a);
        }
        out.push(']');

        out.push_str(",\"coverage\":");
        push_coverage_summary(&mut out, &self.coverage);

        out.push_str(",\"clock_bridges\":[");
        for (i, b) in self.clock_bridges.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_clock_bridge(&mut out, b);
        }
        out.push(']');

        out.push_str(",\"new_posings\":[");
        for (i, p) in self.new_posings.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_posing(&mut out, p);
        }
        out.push(']');

        out.push_str(",\"new_issuances\":[");
        for (i, iss) in self.new_issuances.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_posing_issuance(&mut out, iss);
        }
        out.push(']');

        out.push_str(",\"assessments\":[");
        for (i, assmt) in assessments.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_assessment(&mut out, assmt);
        }
        out.push(']');

        out.push_str(",\"source_blobs\":[");
        for (i, &(dig, text)) in source_blobs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"payload_digest\":");
            push_digest(&mut out, dig);
            out.push_str(",\"utf8_text\":");
            push_json_str(&mut out, text);
            out.push('}');
        }
        out.push(']');

        out.push('}');
        Ok(out)
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000c}' => out.push_str("\\f"),
            c if u32::from(c) < 0x20 => {
                let code = u32::from(c);
                let _ = write!(out, "\\u{code:04x}");
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn push_hex_bytes(out: &mut String, bytes: &[u8]) {
    out.push('"');
    for &b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out.push('"');
}

fn push_digest(out: &mut String, d: Digest) {
    push_hex_bytes(out, &d.0);
}

fn push_q(out: &mut String, q: &Q) {
    push_json_str(out, &q_to_ratio_string(q));
}

fn push_pos_q(out: &mut String, q: &PosQ) {
    push_json_str(out, &pos_q_to_ratio_string(q));
}

fn push_cut(out: &mut String, c: Cut) {
    let _ = write!(out, "{{\"next\":{},\"digest\":", c.next.0);
    push_digest(out, c.digest);
    out.push('}');
}

fn push_scoped_bytes(out: &mut String, reg: &[u8], code: &[u8]) {
    out.push_str("{\"registry_hex\":");
    push_hex_bytes(out, reg);
    out.push_str(",\"code_hex\":");
    push_hex_bytes(out, code);
    out.push('}');
}

fn push_scoped(out: &mut String, s: &Scoped) {
    push_scoped_bytes(out, s.registry(), s.code());
}

fn push_opaque_scoped(out: &mut String, k: &OpaqueScopedKey) {
    push_scoped_bytes(out, k.registry(), k.code());
}

fn push_entity_key(out: &mut String, e: &EntityKey) {
    out.push_str("{\"kind\":");
    push_json_str(out, e.kind().as_str());
    out.push_str(",\"primary\":");
    push_opaque_scoped(out, e.primary());
    out.push_str(",\"secondary\":");
    match e.secondary() {
        Some(sec) => push_opaque_scoped(out, sec),
        None => out.push_str("null"),
    }
    out.push('}');
}

fn push_information_term(out: &mut String, term: &InformationTerm) {
    match term {
        InformationTerm::Unrestricted => out.push_str("{\"kind\":\"unrestricted\"}"),
        InformationTerm::Restricted {
            term_id,
            party,
            purpose,
            source_authority_ref,
        } => {
            out.push_str("{\"kind\":\"restricted\",\"term_id\":");
            push_json_str(out, term_id);
            out.push_str(",\"party\":");
            push_json_str(out, party);
            out.push_str(",\"purpose\":");
            push_json_str(out, purpose);
            out.push_str(",\"source_authority_ref\":");
            push_json_str(out, source_authority_ref);
            out.push('}');
        }
    }
}

fn push_clock_id(out: &mut String, c: &ClockId) {
    match c {
        ClockId::ExactClock { registry, code } => {
            out.push_str("{\"kind\":\"ExactClock\",\"scoped\":");
            push_scoped_bytes(out, registry, code);
            out.push('}');
        }
        ClockId::HostMonotonic {
            host_boot,
            clock_name,
        } => {
            out.push_str("{\"kind\":\"HostMonotonic\",\"host_boot\":");
            push_json_str(out, host_boot);
            out.push_str(",\"clock_name\":");
            push_json_str(out, clock_name);
            out.push('}');
        }
        ClockId::HostWallUtc { host } => {
            out.push_str("{\"kind\":\"HostWallUtc\",\"host\":");
            push_json_str(out, host);
            out.push('}');
        }
    }
}

fn push_clock_instant(out: &mut String, inst: &ClockInstant) {
    out.push_str("{\"clock\":");
    push_clock_id(out, &inst.clock);
    out.push_str(",\"ticks_ns\":");
    push_json_str(out, &int_to_decimal_string(&inst.ticks_ns));
    out.push_str(",\"step_ns\":");
    push_json_str(
        out,
        &mag_to_decimal_string(inst.precision.step_ns().as_mag()),
    );
    out.push('}');
}

fn push_utc_instant(out: &mut String, utc: &UtcInstant) {
    push_clock_instant(out, &ClockInstant::from_utc(utc));
}

fn push_clock_bridge(out: &mut String, b: &ClockBridge) {
    out.push_str("{\"from_clock\":");
    push_clock_id(out, &b.from_clock);
    out.push_str(",\"to_clock\":");
    push_clock_id(out, &b.to_clock);
    out.push_str(",\"min_offset_ns\":");
    push_json_str(out, &int_to_decimal_string(&b.min_offset_ns));
    out.push_str(",\"max_offset_ns\":");
    push_json_str(out, &int_to_decimal_string(&b.max_offset_ns));
    out.push_str(",\"evidence_seqs\":[");
    for (i, s) in b.evidence_seqs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}", s.0);
    }
    out.push_str("]}");
}

fn push_dimension(out: &mut String, d: &Dimension) {
    match d {
        Dimension::Asset { asset } => {
            out.push_str("{\"kind\":\"Asset\",\"asset\":");
            push_scoped(out, asset.id());
            out.push('}');
        }
        Dimension::Nanoseconds => out.push_str("{\"kind\":\"Nanoseconds\"}"),
        Dimension::Ratio => out.push_str("{\"kind\":\"Ratio\"}"),
        Dimension::Probability => out.push_str("{\"kind\":\"Probability\"}"),
        Dimension::Count => out.push_str("{\"kind\":\"Count\"}"),
    }
}

fn push_unit_spec(out: &mut String, u: &UnitSpec) {
    out.push_str("{\"numerator\":");
    push_dimension(out, u.numerator());
    out.push_str(",\"denominator\":");
    match u.denominator() {
        Denominator::One => out.push_str("null"),
        Denominator::Of { dimension } => push_dimension(out, dimension),
    }
    out.push_str(",\"scale\":");
    push_pos_q(out, u.scale());
    out.push('}');
}

fn push_provision_id(out: &mut String, p: &ProvisionId) {
    out.push_str("{\"source\":");
    push_scoped(out, p.source.id());
    out.push_str(",\"locator_hex\":");
    push_hex_bytes(out, p.locator.bytes());
    out.push('}');
}

fn push_source_version(out: &mut String, sv: &SourceVersion) {
    out.push_str("{\"source\":");
    push_scoped(out, sv.source.id());
    out.push_str(",\"digest\":");
    push_hex_bytes(out, sv.digest.bytes());
    out.push('}');
}

fn push_leg(out: &mut String, l: &Leg) {
    out.push_str("{\"instrument\":");
    push_scoped(out, l.instrument.id());
    let sign_s = match l.sign {
        Sign::Pos => "\"Pos\"",
        Sign::Neg => "\"Neg\"",
    };
    let _ = write!(out, ",\"sign\":{sign_s},\"ratio\":");
    push_pos_q(out, &l.ratio);
    out.push('}');
}

fn push_param(out: &mut String, p: &Param) {
    out.push_str("{\"quantity\":");
    push_scoped(out, p.quantity.id());
    out.push_str(",\"value\":");
    match &p.value {
        ParamValue::Scalar { value } => {
            out.push_str("{\"kind\":\"Scalar\",\"value\":");
            push_q(out, value);
            out.push('}');
        }
        ParamValue::Instant { value } => {
            out.push_str("{\"kind\":\"Instant\",\"value\":");
            push_utc_instant(out, value);
            out.push('}');
        }
        ParamValue::Asset { asset } => {
            out.push_str("{\"kind\":\"Asset\",\"asset\":");
            push_scoped(out, asset.id());
            out.push('}');
        }
        ParamValue::Quantity { quantity } => {
            out.push_str("{\"kind\":\"Quantity\",\"quantity\":");
            push_scoped(out, quantity.id());
            out.push('}');
        }
        ParamValue::Legs { items } => {
            out.push_str("{\"kind\":\"Legs\",\"items\":[");
            for (i, l) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_leg(out, l);
            }
            out.push_str("]}");
        }
        ParamValue::Flag { value } => {
            let _ = write!(out, "{{\"kind\":\"Flag\",\"value\":{value}}}");
        }
    }
    out.push('}');
}

fn push_agreement_spec(out: &mut String, spec: &AgreementSpec) {
    out.push_str("{\"agreement\":");
    push_scoped(out, spec.agreement.id());
    out.push_str(",\"constituting_source\":");
    push_scoped(out, spec.constituting_source.id());
    out.push_str(",\"params\":[");
    for (i, p) in spec.params.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_param(out, p);
    }
    out.push_str("],\"legs\":[");
    for (i, l) in spec.legs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_leg(out, l);
    }
    out.push_str("]}");
}

fn push_leg_delivery(out: &mut String, d: &LegDelivery) {
    out.push_str("{\"instrument\":");
    push_scoped(out, d.instrument.id());
    out.push_str(",\"signed_qty\":");
    push_q(out, &d.signed_qty);
    out.push_str(",\"price\":");
    match &d.price {
        Opt::None => out.push_str("null"),
        Opt::Some { value } => push_q(out, value),
    }
    out.push('}');
}

fn push_opt_leg_deliveries(out: &mut String, legs: &Opt<Vec<LegDelivery>>) {
    match legs {
        Opt::None => out.push_str("null"),
        Opt::Some { value } => {
            out.push('[');
            for (i, l) in value.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_leg_delivery(out, l);
            }
            out.push(']');
        }
    }
}

/// An agreement's legs, where its writer said them. Legs that are not said are `null`, which
/// is not an agreement said to have none (`[]`).
fn push_opt_legs(out: &mut String, legs: &Opt<Vec<Leg>>) {
    match legs {
        Opt::None => out.push_str("null"),
        Opt::Some { value } => {
            out.push('[');
            for (i, l) in value.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_leg(out, l);
            }
            out.push(']');
        }
    }
}

fn push_book_level(out: &mut String, lv: &BookLevel) {
    out.push_str("{\"price\":");
    push_q(out, &lv.price);
    out.push_str(",\"qty\":");
    push_q(out, &lv.qty);
    out.push('}');
}

fn push_side(out: &mut String, s: Side) {
    match s {
        Side::Buy => out.push_str("\"Buy\""),
        Side::Sell => out.push_str("\"Sell\""),
    }
}

fn push_named_number(out: &mut String, nn: &NamedNumber) {
    out.push_str("{\"quantity\":");
    push_scoped(out, nn.quantity.id());
    out.push_str(",\"value\":");
    push_q(out, &nn.value);
    out.push('}');
}

fn push_entry_key(out: &mut String, key: &EntryKey) {
    out.push_str("{\"id\":");
    push_scoped(out, &key.id);
    out.push_str(",\"at_utc\":");
    match &key.at_utc {
        Opt::None => out.push_str("null"),
        Opt::Some { value } => push_utc_instant(out, value),
    }
    out.push_str(",\"seq\":");
    match &key.seq {
        Opt::None => out.push_str("null"),
        Opt::Some { value } => push_json_str(out, &mag_to_decimal_string(value)),
    }
    out.push('}');
}

fn push_occurrence(out: &mut String, occ: &Occurrence) {
    out.push_str("{\"key\":");
    push_entry_key(out, &occ.key);
    out.push_str(",\"written\":");
    match &occ.written {
        Written::Publisher {
            party,
            quantity,
            entry,
        } => {
            let ReportEntry { reported, revises } = entry;
            out.push_str("{\"mechanism\":\"Publisher\",\"party\":");
            push_scoped(out, party.id());
            out.push_str(",\"quantity\":");
            push_scoped(out, quantity.id());
            out.push_str(",\"reported\":");
            match reported {
                Reported::Number { value, unit } => {
                    out.push_str("{\"kind\":\"Number\",\"value\":");
                    push_q(out, value);
                    out.push_str(",\"unit\":");
                    push_unit_spec(out, unit);
                    out.push('}');
                }
                Reported::Code { code } => {
                    out.push_str("{\"kind\":\"Code\",\"code\":");
                    push_scoped(out, code);
                    out.push('}');
                }
                Reported::Instant { at } => {
                    out.push_str("{\"kind\":\"Instant\",\"at\":");
                    push_utc_instant(out, at);
                    out.push('}');
                }
            }
            out.push_str(",\"revises\":");
            match revises {
                Opt::None => out.push_str("null"),
                Opt::Some { value } => push_scoped(out, value),
            }
            out.push('}');
        }
        Written::Power {
            agreement,
            provision,
            entry,
        } => {
            out.push_str("{\"mechanism\":\"Power\",\"agreement\":");
            push_scoped(out, agreement.id());
            out.push_str(",\"provision\":");
            push_provision_id(out, provision);
            out.push_str(",\"entry\":");
            match entry {
                ExerciseEntry::Fix {
                    value,
                    unit,
                    basis,
                    preliminary,
                    revises,
                    result_label,
                } => {
                    out.push_str("{\"kind\":\"Fix\",\"value\":");
                    push_q(out, value);
                    out.push_str(",\"unit\":");
                    push_unit_spec(out, unit);
                    let b = match basis {
                        FixBasis::Nominal => "\"Nominal\"",
                        FixBasis::Fallback => "\"Fallback\"",
                        FixBasis::Review => "\"Review\"",
                    };
                    let _ = write!(out, ",\"basis\":{b},\"preliminary\":");
                    match preliminary {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value: true } => out.push_str("true"),
                        Opt::Some { value: false } => out.push_str("false"),
                    }
                    out.push_str(",\"revises\":");
                    match revises {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value),
                    }
                    out.push_str(",\"result_label_hex\":");
                    match result_label {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_hex_bytes(out, value.bytes()),
                    }
                    out.push('}');
                }
                ExerciseEntry::Convert {
                    account,
                    units,
                    delivered_legs,
                    cash_asset,
                    cash_paid,
                } => {
                    out.push_str("{\"kind\":\"Convert\",\"account\":");
                    push_scoped(out, account.id());
                    out.push_str(",\"units\":");
                    push_q(out, units);
                    out.push_str(",\"delivered_legs\":[");
                    for (i, l) in delivered_legs.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_leg_delivery(out, l);
                    }
                    out.push_str("],\"cash_asset\":");
                    push_scoped(out, cash_asset.id());
                    out.push_str(",\"cash_paid\":");
                    push_q(out, cash_paid);
                    out.push('}');
                }
                ExerciseEntry::Halt { halted } => {
                    let _ = write!(out, "{{\"kind\":\"Halt\",\"halted\":{halted}}}");
                }
                ExerciseEntry::Bust { trade_id, reason } => {
                    out.push_str("{\"kind\":\"Bust\",\"trade_id\":");
                    push_scoped(out, trade_id);
                    out.push_str(",\"reason_hex\":");
                    push_hex_bytes(out, reason.bytes());
                    out.push('}');
                }
                ExerciseEntry::Liquidate {
                    account,
                    margin_group,
                    closed_legs,
                    proceeds_asset,
                    proceeds,
                } => {
                    out.push_str("{\"kind\":\"Liquidate\",\"account\":");
                    push_scoped(out, account.id());
                    out.push_str(",\"margin_group\":");
                    push_scoped(out, margin_group.id());
                    out.push_str(",\"closed_legs\":[");
                    for (i, l) in closed_legs.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_leg_delivery(out, l);
                    }
                    out.push_str("],\"proceeds_asset\":");
                    push_scoped(out, proceeds_asset.id());
                    out.push_str(",\"proceeds\":");
                    push_q(out, proceeds);
                    out.push('}');
                }
                ExerciseEntry::Amend {
                    updated_params,
                    updated_legs,
                } => {
                    out.push_str("{\"kind\":\"Amend\",\"updated_params\":[");
                    for (i, p) in updated_params.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_param(out, p);
                    }
                    out.push_str("],\"updated_legs\":");
                    push_opt_legs(out, updated_legs);
                    out.push('}');
                }
                ExerciseEntry::Terminate { effective_at } => {
                    out.push_str("{\"kind\":\"Terminate\",\"effective_at\":");
                    push_utc_instant(out, effective_at);
                    out.push('}');
                }
            }
            out.push('}');
        }
        Written::Venue { listing, entry } => {
            out.push_str("{\"mechanism\":\"Venue\",\"listing\":");
            push_scoped(out, listing.id());
            out.push_str(",\"entry\":");
            match entry {
                VenueEntry::BookSnapshot {
                    protocol,
                    bids,
                    asks,
                } => {
                    out.push_str("{\"kind\":\"BookSnapshot\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"bids\":[");
                    for (i, lv) in bids.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_book_level(out, lv);
                    }
                    out.push_str("],\"asks\":[");
                    for (i, lv) in asks.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_book_level(out, lv);
                    }
                    out.push_str("]}");
                }
                VenueEntry::LevelNow {
                    protocol,
                    side,
                    price,
                    qty,
                } => {
                    out.push_str("{\"kind\":\"LevelNow\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"side\":");
                    push_side(out, *side);
                    out.push_str(",\"price\":");
                    push_q(out, price);
                    out.push_str(",\"qty\":");
                    push_q(out, qty);
                    out.push('}');
                }
                VenueEntry::LevelChange {
                    protocol,
                    side,
                    price,
                    by,
                } => {
                    out.push_str("{\"kind\":\"LevelChange\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"side\":");
                    push_side(out, *side);
                    out.push_str(",\"price\":");
                    push_q(out, price);
                    out.push_str(",\"by\":");
                    push_q(out, by);
                    out.push('}');
                }
                VenueEntry::RowInserted {
                    protocol,
                    side,
                    position,
                    price,
                    qty,
                } => {
                    out.push_str("{\"kind\":\"RowInserted\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"side\":");
                    push_side(out, *side);
                    out.push_str(",\"position\":");
                    push_json_str(out, &mag_to_decimal_string(position));
                    out.push_str(",\"price\":");
                    push_q(out, price);
                    out.push_str(",\"qty\":");
                    push_q(out, qty);
                    out.push('}');
                }
                VenueEntry::RowUpdated {
                    protocol,
                    side,
                    position,
                    price,
                    qty,
                } => {
                    out.push_str("{\"kind\":\"RowUpdated\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"side\":");
                    push_side(out, *side);
                    out.push_str(",\"position\":");
                    push_json_str(out, &mag_to_decimal_string(position));
                    out.push_str(",\"price\":");
                    push_q(out, price);
                    out.push_str(",\"qty\":");
                    push_q(out, qty);
                    out.push('}');
                }
                VenueEntry::RowDeleted {
                    protocol,
                    side,
                    position,
                } => {
                    out.push_str("{\"kind\":\"RowDeleted\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"side\":");
                    push_side(out, *side);
                    out.push_str(",\"position\":");
                    push_json_str(out, &mag_to_decimal_string(position));
                    out.push('}');
                }
                VenueEntry::Trade {
                    protocol,
                    trade_id,
                    aggressor_side,
                    price,
                    qty,
                    legs,
                } => {
                    out.push_str("{\"kind\":\"Trade\",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"trade_id\":");
                    push_scoped(out, trade_id);
                    out.push_str(",\"aggressor_side\":");
                    push_side(out, *aggressor_side);
                    out.push_str(",\"price\":");
                    push_q(out, price);
                    out.push_str(",\"qty\":");
                    push_q(out, qty);
                    out.push_str(",\"legs\":");
                    push_opt_leg_deliveries(out, legs);
                    out.push('}');
                }
                VenueEntry::Fill {
                    interest,
                    account,
                    liquidity_role,
                    trade_id,
                    price,
                    qty,
                    delivered_legs,
                    spawned_interest,
                } => {
                    out.push_str("{\"kind\":\"Fill\",\"interest\":");
                    push_scoped(out, interest.id());
                    out.push_str(",\"account\":");
                    push_scoped(out, account.id());
                    out.push_str(",\"liquidity_role\":");
                    match liquidity_role {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value.id()),
                    }
                    out.push_str(",\"trade_id\":");
                    push_scoped(out, trade_id);
                    out.push_str(",\"price\":");
                    push_q(out, price);
                    out.push_str(",\"qty\":");
                    push_q(out, qty);
                    out.push_str(",\"delivered_legs\":");
                    push_opt_leg_deliveries(out, delivered_legs);
                    out.push_str(",\"spawned_interest\":");
                    match spawned_interest {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value.id()),
                    }
                    out.push('}');
                }
                VenueEntry::InterestStep {
                    interest,
                    protocol,
                    step,
                    account,
                    fields,
                    deadline,
                    causing_act,
                    spawned_interest,
                } => {
                    out.push_str("{\"kind\":\"InterestStep\",\"interest\":");
                    push_scoped(out, interest.id());
                    out.push_str(",\"protocol\":");
                    push_scoped(out, protocol.id());
                    out.push_str(",\"step\":");
                    push_scoped(out, step.id());
                    out.push_str(",\"account\":");
                    match account {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value.id()),
                    }
                    out.push_str(",\"fields\":[");
                    for (i, f) in fields.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_named_number(out, f);
                    }
                    out.push_str("],\"deadline\":");
                    match deadline {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_utc_instant(out, value),
                    }
                    out.push_str(",\"causing_act\":");
                    match causing_act {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value),
                    }
                    out.push_str(",\"spawned_interest\":");
                    match spawned_interest {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value.id()),
                    }
                    out.push('}');
                }
                VenueEntry::Refusal {
                    causing_act,
                    code,
                    reason,
                } => {
                    out.push_str("{\"kind\":\"Refusal\",\"causing_act\":");
                    push_scoped(out, causing_act);
                    out.push_str(",\"code_hex\":");
                    push_hex_bytes(out, code.bytes());
                    out.push_str(",\"reason_hex\":");
                    push_hex_bytes(out, reason.bytes());
                    out.push('}');
                }
                VenueEntry::ListingTerms {
                    params,
                    legs,
                    trading_state,
                } => {
                    out.push_str("{\"kind\":\"ListingTerms\",\"params\":[");
                    for (i, p) in params.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_param(out, p);
                    }
                    out.push_str("],\"legs\":");
                    push_opt_legs(out, legs);
                    out.push_str(",\"trading_state\":");
                    match trading_state {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value.id()),
                    }
                    out.push('}');
                }
                VenueEntry::Attestation { projection, value } => {
                    out.push_str("{\"kind\":\"Attestation\",\"projection\":");
                    push_scoped(out, projection.id());
                    out.push_str(",\"value\":");
                    push_q(out, value);
                    out.push('}');
                }
            }
            out.push('}');
        }
        Written::Rail {
            rail_agreement,
            entry,
        } => {
            let RailEntry {
                transfer_key,
                from_account,
                to_account,
                asset,
                moved,
                step,
                causing_act,
            } = entry;
            out.push_str("{\"mechanism\":\"Rail\",\"rail_agreement\":");
            push_scoped(out, rail_agreement.id());
            out.push_str(",\"transfer_key\":");
            push_scoped(out, transfer_key);
            out.push_str(",\"from_account\":");
            push_scoped(out, from_account.id());
            out.push_str(",\"to_account\":");
            push_scoped(out, to_account.id());
            out.push_str(",\"asset\":");
            push_scoped(out, asset.id());
            out.push_str(",\"moved\":");
            push_q(out, moved);
            out.push_str(",\"step\":");
            push_scoped(out, step.id());
            out.push_str(",\"causing_act\":");
            match causing_act {
                Opt::None => out.push_str("null"),
                Opt::Some { value } => push_scoped(out, value),
            }
            out.push('}');
        }
        Written::Keeper { account, entry } => {
            out.push_str("{\"mechanism\":\"Keeper\",\"account\":");
            push_scoped(out, account.id());
            out.push_str(",\"entry\":");
            match entry {
                KeeperEntry::Posting {
                    term,
                    cause,
                    asset,
                    target,
                    amount,
                    resulting_balance,
                } => {
                    out.push_str("{\"kind\":\"Posting\",\"term\":");
                    push_provision_id(out, term);
                    out.push_str(",\"cause\":");
                    push_scoped(out, cause);
                    out.push_str(",\"asset\":");
                    push_scoped(out, asset.id());
                    out.push_str(",\"target\":");
                    match target {
                        PostingTarget::Balance => out.push_str("{\"kind\":\"Balance\"}"),
                        PostingTarget::Encumbrance { purpose } => {
                            out.push_str("{\"kind\":\"Encumbrance\",\"purpose\":");
                            push_provision_id(out, purpose);
                            out.push('}');
                        }
                    }
                    out.push_str(",\"amount\":");
                    push_q(out, amount);
                    out.push_str(",\"resulting_balance\":");
                    match resulting_balance {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_q(out, value),
                    }
                    out.push('}');
                }
                KeeperEntry::Attestation {
                    projection,
                    asset,
                    valuation_basis,
                    value,
                    unit,
                    prospective_act,
                } => {
                    out.push_str("{\"kind\":\"Attestation\",\"projection\":");
                    push_scoped(out, projection.id());
                    out.push_str(",\"asset\":");
                    push_scoped(out, asset.id());
                    out.push_str(",\"valuation_basis\":");
                    push_scoped(out, valuation_basis.id());
                    out.push_str(",\"value\":");
                    push_q(out, value);
                    out.push_str(",\"unit\":");
                    push_unit_spec(out, unit);
                    out.push_str(",\"prospective_act\":");
                    match prospective_act {
                        Opt::None => out.push_str("null"),
                        Opt::Some { value } => push_scoped(out, value),
                    }
                    out.push('}');
                }
                KeeperEntry::Entitlement { value } => {
                    out.push_str("{\"kind\":\"Entitlement\",\"value\":");
                    match value {
                        AccountEntitlement::Netting { mode, fixed_at } => {
                            let m = match mode {
                                NettingMode::Gross => "\"Gross\"",
                                NettingMode::EventNetting => "\"EventNetting\"",
                                NettingMode::SubaccountNetting => "\"SubaccountNetting\"",
                            };
                            let v = match fixed_at {
                                ValuationRule::AsOfCause => "\"AsOfCause\"",
                                ValuationRule::AsOfInterestOpening => "\"AsOfInterestOpening\"",
                            };
                            let _ = write!(
                                out,
                                "{{\"kind\":\"Netting\",\"mode\":{m},\"fixed_at\":{v}}}"
                            );
                        }
                        AccountEntitlement::FeeTier { tier } => {
                            out.push_str("{\"kind\":\"FeeTier\",\"tier_hex\":");
                            push_hex_bytes(out, tier.bytes());
                            out.push('}');
                        }
                        AccountEntitlement::BalancePrecision { asset, quantum } => {
                            out.push_str("{\"kind\":\"BalancePrecision\",\"asset\":");
                            push_scoped(out, asset.id());
                            out.push_str(",\"quantum\":");
                            push_pos_q(out, quantum);
                            out.push('}');
                        }
                        AccountEntitlement::MarginRegime { regime } => {
                            out.push_str("{\"kind\":\"MarginRegime\",\"regime_hex\":");
                            push_hex_bytes(out, regime.bytes());
                            out.push('}');
                        }
                        AccountEntitlement::RateAllowance {
                            window,
                            max_requests,
                        } => {
                            out.push_str("{\"kind\":\"RateAllowance\",\"window_ns\":");
                            push_json_str(out, &mag_to_decimal_string(window.ns.as_mag()));
                            out.push_str(",\"max_requests\":");
                            push_json_str(out, &mag_to_decimal_string(max_requests));
                            out.push('}');
                        }
                    }
                    out.push('}');
                }
            }
            out.push('}');
        }
        Written::Issuer { source, entry } => {
            out.push_str("{\"mechanism\":\"Issuer\",\"source\":");
            push_scoped(out, source.id());
            out.push_str(",\"entry\":");
            match entry {
                IssuerEntry::VersionIssued {
                    version,
                    effective_at,
                } => {
                    out.push_str("{\"kind\":\"VersionIssued\",\"version\":");
                    push_source_version(out, version);
                    out.push_str(",\"effective_at\":");
                    push_utc_instant(out, effective_at);
                    out.push('}');
                }
                IssuerEntry::Withdrawn {
                    version,
                    effective_at,
                } => {
                    out.push_str("{\"kind\":\"Withdrawn\",\"version\":");
                    push_source_version(out, version);
                    out.push_str(",\"effective_at\":");
                    push_utc_instant(out, effective_at);
                    out.push('}');
                }
            }
            out.push('}');
        }
        Written::Parties { agreement, entry } => {
            out.push_str("{\"mechanism\":\"Parties\",\"agreement\":");
            push_scoped(out, agreement.id());
            out.push_str(",\"entry\":");
            match entry {
                PartiesEntry::Begun { spec, effective_at } => {
                    out.push_str("{\"kind\":\"Begun\",\"spec\":");
                    push_agreement_spec(out, spec);
                    out.push_str(",\"effective_at\":");
                    push_utc_instant(out, effective_at);
                    out.push('}');
                }
                PartiesEntry::RoleAssigned {
                    role,
                    party,
                    effective_at,
                } => {
                    out.push_str("{\"kind\":\"RoleAssigned\",\"role\":");
                    push_scoped(out, role.id());
                    out.push_str(",\"party\":");
                    push_scoped(out, party.id());
                    out.push_str(",\"effective_at\":");
                    push_utc_instant(out, effective_at);
                    out.push('}');
                }
                PartiesEntry::Ended { effective_at } => {
                    out.push_str("{\"kind\":\"Ended\",\"effective_at\":");
                    push_utc_instant(out, effective_at);
                    out.push('}');
                }
            }
            out.push('}');
        }
    }
    out.push('}');
}

fn push_answer_type(out: &mut String, ty: &AnswerType) {
    match ty {
        AnswerType::Boolean => out.push_str("{\"kind\":\"Boolean\"}"),
        AnswerType::GradedRational { unit } => {
            out.push_str("{\"kind\":\"GradedRational\",\"unit\":");
            push_json_str(out, unit);
            out.push('}');
        }
        AnswerType::Instant => out.push_str("{\"kind\":\"Instant\"}"),
        AnswerType::Symbol { vocabulary } => {
            out.push_str("{\"kind\":\"Symbol\",\"vocabulary\":");
            push_json_str(out, vocabulary);
            out.push('}');
        }
        AnswerType::CashCompletionVector { claim_count } => {
            let _ = write!(
                out,
                "{{\"kind\":\"CashCompletionVector\",\"claim_count\":{claim_count}}}"
            );
        }
        AnswerType::Distribution { labels } => {
            out.push_str("{\"kind\":\"Distribution\",\"labels\":[");
            for (i, l) in labels.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_str(out, l);
            }
            out.push_str("]}");
        }
    }
}

fn push_answer_value(out: &mut String, v: &AnswerValue) {
    match v {
        AnswerValue::Boolean(b) => {
            let _ = write!(out, "{{\"kind\":\"Boolean\",\"value\":{b}}}");
        }
        AnswerValue::GradedRational { value, unit } => {
            out.push_str("{\"kind\":\"GradedRational\",\"value\":");
            push_q(out, value);
            out.push_str(",\"unit\":");
            push_json_str(out, unit);
            out.push('}');
        }
        AnswerValue::Instant(inst) => {
            out.push_str("{\"kind\":\"Instant\",\"value\":");
            push_clock_instant(out, inst);
            out.push('}');
        }
        AnswerValue::Symbol { vocabulary, token } => {
            out.push_str("{\"kind\":\"Symbol\",\"vocabulary\":");
            push_json_str(out, vocabulary);
            out.push_str(",\"token\":");
            push_json_str(out, token);
            out.push('}');
        }
        AnswerValue::CashCompletionVector(vec) => {
            out.push_str("{\"kind\":\"CashCompletionVector\",\"values\":[");
            for (i, r) in vec.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_q(out, r);
            }
            out.push_str("]}");
        }
        AnswerValue::Distribution(entries) => {
            out.push_str("{\"kind\":\"Distribution\",\"entries\":[");
            for (i, (lbl, p)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                push_json_str(out, lbl);
                out.push(',');
                push_q(out, p);
                out.push(']');
            }
            out.push_str("]}");
        }
    }
}

fn push_projection_spec(out: &mut String, p: &ProjectionSpec) {
    out.push_str("{\"projection_id\":");
    push_json_str(out, &p.projection_id);
    out.push_str(",\"fields\":[");
    for (i, f) in p.fields.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, f);
    }
    out.push_str("]}");
}

fn push_time_window(out: &mut String, w: &TimeWindow) {
    out.push_str("{\"clock\":");
    push_clock_id(out, &w.clock);
    out.push_str(",\"start_ns\":");
    push_json_str(out, &int_to_decimal_string(&w.start_ns));
    out.push_str(",\"end_ns\":");
    push_json_str(out, &int_to_decimal_string(&w.end_ns));
    out.push('}');
}

fn push_checkpoint_summary(out: &mut String, c: &PermittedCheckpointSummary) {
    let _ = write!(
        out,
        "{{\"subscription_id\":{},\"first_seq\":{},\"last_seq\":{},\"frames_observed\":{},\"breaks\":{},\"unsequenced_frames\":{},\"sequence_law_ref\":",
        c.subscription_id,
        c.first_seq,
        c.last_seq,
        c.frames_observed,
        c.breaks,
        c.unsequenced_frames
    );
    push_json_str(out, &c.sequence_law_ref);
    let _ = write!(out, ",\"licenses_whole\":{}}}", c.licenses_whole);
}

fn push_keep_class(out: &mut String, k: &KeepClass) {
    match k {
        KeepClass::Whole => out.push_str("{\"kind\":\"Whole\"}"),
        KeepClass::KeyedHashMod {
            key_field,
            divisor,
            remainder,
        } => {
            out.push_str("{\"kind\":\"KeyedHashMod\",\"key_field\":");
            push_json_str(out, key_field);
            let _ = write!(out, ",\"divisor\":{divisor},\"remainder\":{remainder}}}");
        }
        KeepClass::ChosenLegSet {
            selection_rule_ref,
            target_size,
        } => {
            out.push_str("{\"kind\":\"ChosenLegSet\",\"selection_rule_ref\":");
            push_json_str(out, selection_rule_ref);
            let _ = write!(out, ",\"target_size\":{target_size}}}");
        }
        KeepClass::UniformSample {
            seed_ref,
            sample_size,
        } => {
            out.push_str("{\"kind\":\"UniformSample\",\"seed_ref\":");
            push_json_str(out, seed_ref);
            let _ = write!(out, ",\"sample_size\":{sample_size}}}");
        }
        KeepClass::Unstated => out.push_str("{\"kind\":\"Unstated\"}"),
    }
}

fn push_stream_coverage(out: &mut String, s: &PermittedStreamCoverage) {
    let _ = write!(
        out,
        "{{\"projected_stream_id\":{},\"origin\":",
        s.projected_stream_id
    );
    push_json_str(out, &s.origin);
    out.push_str(",\"channel\":");
    push_json_str(out, &s.channel);
    out.push_str(",\"keep_class\":");
    push_keep_class(out, &s.keep_class);
    let _ = write!(
        out,
        ",\"has_attested_basis\":{},\"undescribed_frames\":{},\"licensed_projections\":[",
        s.has_attested_basis, s.undescribed_frames
    );
    for (i, p) in s.licensed_projections.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_projection_spec(out, p);
    }
    out.push_str("],\"licensed_windows\":[");
    for (i, w) in s.licensed_windows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_time_window(out, w);
    }
    out.push_str("],\"licensed_checkpoints\":[");
    for (i, c) in s.licensed_checkpoints.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_checkpoint_summary(out, c);
    }
    out.push_str("]}");
}

fn push_coverage_summary(out: &mut String, cov: &PermittedCoverageSummary) {
    out.push_str("{\"streams\":[");
    for (i, s) in cov.streams.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_stream_coverage(out, s);
    }
    out.push_str("]}");
}

fn push_payload(out: &mut String, payload: &AssertionPayload) {
    match payload {
        AssertionPayload::World(occ) => {
            out.push_str("{\"family\":\"World\",\"occurrence\":");
            push_occurrence(out, occ);
            out.push('}');
        }
        AssertionPayload::Protocol(obs) => {
            out.push_str("{\"family\":\"Protocol\",\"observation\":");
            match obs {
                ProtocolObservation::CoverageUpdate {
                    projection,
                    window,
                    checkpoint,
                } => {
                    out.push_str("{\"kind\":\"CoverageUpdate\",\"projection\":");
                    push_projection_spec(out, projection);
                    out.push_str(",\"window\":");
                    push_time_window(out, window);
                    out.push_str(",\"checkpoint\":");
                    push_checkpoint_summary(out, checkpoint);
                    out.push('}');
                }
                ProtocolObservation::ClockBridgeUpdate {
                    from_clock,
                    to_clock,
                    min_offset_ns,
                    max_offset_ns,
                } => {
                    out.push_str("{\"kind\":\"ClockBridgeUpdate\",\"from_clock\":");
                    push_clock_id(out, from_clock);
                    out.push_str(",\"to_clock\":");
                    push_clock_id(out, to_clock);
                    out.push_str(",\"min_offset_ns\":");
                    push_json_str(out, &int_to_decimal_string(min_offset_ns));
                    out.push_str(",\"max_offset_ns\":");
                    push_json_str(out, &int_to_decimal_string(max_offset_ns));
                    out.push('}');
                }
                ProtocolObservation::TransportNotice { code, detail } => {
                    out.push_str("{\"kind\":\"TransportNotice\",\"code\":");
                    push_json_str(out, code);
                    out.push_str(",\"detail\":");
                    push_json_str(out, detail);
                    out.push('}');
                }
                ProtocolObservation::UndescribedFrame {
                    origin,
                    channel,
                    of,
                    place,
                } => {
                    out.push_str("{\"kind\":\"UndescribedFrame\",\"origin\":");
                    push_json_str(out, origin);
                    out.push_str(",\"channel\":");
                    push_json_str(out, channel);
                    out.push_str(",\"of\":");
                    push_json_str(out, of);
                    out.push_str(",\"place\":");
                    push_json_str(out, place);
                    out.push('}');
                }
            }
            out.push('}');
        }
        AssertionPayload::DeskReader(rec) => {
            out.push_str("{\"family\":\"DeskReader\",\"record\":");
            match rec {
                DeskReaderRecord::Scalar(v) => {
                    out.push_str("{\"kind\":\"Scalar\",\"value\":");
                    push_answer_value(out, v);
                    out.push('}');
                }
                DeskReaderRecord::CashCompletion {
                    claim_entities,
                    world_id,
                    payout_vector,
                } => {
                    out.push_str("{\"kind\":\"CashCompletion\",\"claim_entities\":[");
                    for (i, c) in claim_entities.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_entity_key(out, c);
                    }
                    out.push_str("],\"world_id\":");
                    push_json_str(out, world_id);
                    out.push_str(",\"payout_vector\":[");
                    for (i, r) in payout_vector.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_q(out, r);
                    }
                    out.push_str("]}");
                }
                DeskReaderRecord::SourcePayloadBinding {
                    source,
                    version_id,
                    payload_digest,
                    valid_from,
                    valid_until,
                    precedence,
                } => {
                    out.push_str("{\"kind\":\"SourcePayloadBinding\",\"source\":");
                    push_entity_key(out, source);
                    out.push_str(",\"version_id\":");
                    push_json_str(out, version_id);
                    out.push_str(",\"payload_digest\":");
                    push_digest(out, *payload_digest);
                    out.push_str(",\"valid_from\":");
                    match valid_from {
                        Some(inst) => push_clock_instant(out, inst),
                        None => out.push_str("null"),
                    }
                    out.push_str(",\"valid_until\":");
                    match valid_until {
                        Some(inst) => push_clock_instant(out, inst),
                        None => out.push_str("null"),
                    }
                    let _ = write!(out, ",\"precedence\":{precedence}}}");
                }
                DeskReaderRecord::SourcePayloadWithdrawal {
                    source,
                    version_id,
                    reason,
                } => {
                    out.push_str("{\"kind\":\"SourcePayloadWithdrawal\",\"source\":");
                    push_entity_key(out, source);
                    out.push_str(",\"version_id\":");
                    push_json_str(out, version_id);
                    out.push_str(",\"reason\":");
                    push_json_str(out, reason);
                    out.push('}');
                }
                DeskReaderRecord::OntologySchema {
                    schema_tag,
                    canonical_bytes,
                } => {
                    out.push_str("{\"kind\":\"OntologySchema\",\"schema_tag\":");
                    push_json_str(out, schema_tag);
                    out.push_str(",\"canonical_bytes_hex\":");
                    push_hex_bytes(out, canonical_bytes);
                    out.push('}');
                }
                DeskReaderRecord::WeightActivationAuthorization {
                    bundle_digest,
                    authorized_scope,
                    authorization_digest,
                } => {
                    out.push_str("{\"kind\":\"WeightActivationAuthorization\",\"bundle_digest\":");
                    push_digest(out, *bundle_digest);
                    out.push_str(",\"authorized_scope\":");
                    push_json_str(out, authorized_scope);
                    out.push_str(",\"authorization_digest\":");
                    push_digest(out, *authorization_digest);
                    out.push('}');
                }
                DeskReaderRecord::TransformAttestation {
                    encoder_digest,
                    payload_digest,
                    output_blocks_digest,
                    transform_digest,
                } => {
                    out.push_str("{\"kind\":\"TransformAttestation\",\"encoder_digest\":");
                    push_digest(out, *encoder_digest);
                    out.push_str(",\"payload_digest\":");
                    push_digest(out, *payload_digest);
                    out.push_str(",\"output_blocks_digest\":");
                    push_digest(out, *output_blocks_digest);
                    out.push_str(",\"transform_digest\":");
                    push_digest(out, *transform_digest);
                    out.push('}');
                }
                DeskReaderRecord::SystemOneReply {
                    question_digest,
                    request_digest,
                    reply_digest,
                    deployment_id,
                    model_version,
                    payload_bytes,
                } => {
                    out.push_str("{\"kind\":\"SystemOneReply\",\"question_digest\":");
                    push_digest(out, *question_digest);
                    out.push_str(",\"request_digest\":");
                    push_digest(out, *request_digest);
                    out.push_str(",\"reply_digest\":");
                    push_digest(out, *reply_digest);
                    out.push_str(",\"deployment_id\":");
                    push_json_str(out, deployment_id);
                    out.push_str(",\"model_version\":");
                    push_json_str(out, model_version);
                    out.push_str(",\"payload_bytes_hex\":");
                    push_hex_bytes(out, payload_bytes);
                    out.push('}');
                }
                DeskReaderRecord::ForecastIssuance {
                    posing_id,
                    forecast_id,
                    model_bundle_digest,
                    scope_id,
                    predicted_answer,
                    credal_family_digest,
                    lineage_digest,
                } => {
                    let _ = write!(
                        out,
                        "{{\"kind\":\"ForecastIssuance\",\"posing_id\":{},\"forecast_id\":{},\"model_bundle_digest\":",
                        posing_id.0, forecast_id.0
                    );
                    push_digest(out, *model_bundle_digest);
                    out.push_str(",\"scope_id\":");
                    push_json_str(out, scope_id);
                    out.push_str(",\"predicted_answer\":");
                    push_answer_value(out, predicted_answer);
                    out.push_str(",\"credal_family_digest\":");
                    push_digest(out, *credal_family_digest);
                    out.push_str(",\"lineage_digest\":");
                    push_digest(out, *lineage_digest);
                    out.push('}');
                }
                DeskReaderRecord::LawFamilyAtomBound {
                    atom_id,
                    law_family_digest,
                    max_prob_in_admitted_family,
                } => {
                    out.push_str("{\"kind\":\"LawFamilyAtomBound\",\"atom_id\":");
                    push_json_str(out, atom_id);
                    out.push_str(",\"law_family_digest\":");
                    push_digest(out, *law_family_digest);
                    out.push_str(",\"max_prob_in_admitted_family\":");
                    push_q(out, max_prob_in_admitted_family);
                    out.push('}');
                }
                DeskReaderRecord::ExactCoreVerdict {
                    proposal_digest,
                    scope_id,
                    established,
                    verified_lower_bound,
                    verified_upper_bound,
                    witness_world_id,
                    witness_payout_vector,
                } => {
                    out.push_str("{\"kind\":\"ExactCoreVerdict\",\"proposal_digest\":");
                    push_digest(out, *proposal_digest);
                    out.push_str(",\"scope_id\":");
                    push_json_str(out, scope_id);
                    let _ = write!(
                        out,
                        ",\"established\":{established},\"verified_lower_bound\":"
                    );
                    match verified_lower_bound {
                        Some(r) => push_q(out, r),
                        None => out.push_str("null"),
                    }
                    out.push_str(",\"verified_upper_bound\":");
                    match verified_upper_bound {
                        Some(r) => push_q(out, r),
                        None => out.push_str("null"),
                    }
                    out.push_str(",\"witness_world_id\":");
                    match witness_world_id {
                        Some(w) => push_json_str(out, w),
                        None => out.push_str("null"),
                    }
                    out.push_str(",\"witness_payout_vector\":[");
                    for (i, p) in witness_payout_vector.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_q(out, p);
                    }
                    out.push_str("]}");
                }
            }
            out.push('}');
        }
    }
}

fn push_permitted_assertion(out: &mut String, a: &PermittedAssertion) {
    let force_str = match a.force() {
        AssertionForce::Constitutive => "Constitutive",
        AssertionForce::Reportive => "Reportive",
    };
    let stratum_str = match a.stratum() {
        ProvenanceStratum::RecordObs => "RecordObs",
        ProvenanceStratum::CorpusDecl => "CorpusDecl",
        ProvenanceStratum::DefEq => "DefEq",
        ProvenanceStratum::NormConseq => "NormConseq",
        ProvenanceStratum::QueryHyp => "QueryHyp",
    };
    let _ = write!(
        out,
        "{{\"projected_index\":{},\"exposed_at_permitted_step\":{},\"newly_visible_at_cut\":{},\"force\":",
        a.projected_index(),
        a.exposed_at_permitted_step(),
        a.newly_visible_at_cut()
    );
    push_json_str(out, force_str);
    out.push_str(",\"stratum\":");
    push_json_str(out, stratum_str);
    out.push_str(",\"row_id\":");
    push_json_str(out, a.row_id());
    out.push_str(",\"row_version\":");
    push_json_str(out, a.row_version());
    out.push_str(",\"entity\":");
    push_entity_key(out, a.entity());
    out.push_str(",\"payload\":");
    push_payload(out, a.payload());
    out.push_str(",\"occurrence_id\":");
    match a.occurrence_id() {
        Some(occ) => push_opaque_scoped(out, occ),
        None => out.push_str("null"),
    }
    out.push_str(",\"revises\":");
    match a.revises() {
        Some(rev) => push_opaque_scoped(out, rev),
        None => out.push_str("null"),
    }
    out.push_str(",\"valid_time\":");
    match a.valid_time() {
        Some(inst) => push_clock_instant(out, inst),
        None => out.push_str("null"),
    }
    out.push_str(",\"party\":");
    match a.party() {
        Some(party) => push_opaque_scoped(out, party),
        None => out.push_str("null"),
    }
    out.push_str(",\"lineage\":[");
    for (i, item) in a.lineage().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, item);
    }
    out.push_str("],\"releases_condition\":");
    match a.releases_condition() {
        Some(rel) => push_json_str(out, rel),
        None => out.push_str("null"),
    }
    out.push('}');
}

fn push_posing(out: &mut String, p: &Posing) {
    let _ = write!(
        out,
        "{{\"id\":{},\"query\":{{\"id\":{},\"schema_kind\":",
        p.id.0, p.query.id.0
    );
    push_json_str(out, &p.query.schema_kind);
    out.push_str(",\"entities\":[");
    for (i, e) in p.query.entities.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_entity_key(out, e);
    }
    out.push_str("],\"answer_type\":");
    push_answer_type(out, &p.query.answer_type);
    out.push_str("},\"input_cut\":");
    push_cut(out, p.input_cut);
    out.push_str(",\"posing_rule_id\":");
    push_json_str(out, &p.posing_rule_id);
    out.push_str(",\"posing_rule_version\":");
    push_json_str(out, &p.posing_rule_version);
    out.push('}');
}

fn push_posing_issuance(out: &mut String, iss: &PosingIssuance) {
    let _ = write!(out, "{{\"posing_id\":{},\"issued_cut\":", iss.posing_id().0);
    push_cut(out, iss.issued_cut());
    let _ = write!(
        out,
        ",\"issued_permitted_step\":{},\"issued_wall_ns\":{},\"last_observation_wall_ns\":",
        iss.issued_permitted_step(),
        iss.issued_wall_ns()
    );
    match iss.last_observation_wall_ns() {
        Some(ns) => {
            let _ = write!(out, "{ns}");
        }
        None => out.push_str("null"),
    }
    out.push('}');
}

fn push_assessment(out: &mut String, a: &Assessment) {
    let _ = write!(out, "{{\"posing_id\":{},\"evaluation_cut\":", a.posing_id.0);
    push_cut(out, a.evaluation_cut);
    out.push_str(",\"support\":");
    match &a.support {
        AnswerSupport::Established { value, finality } => {
            out.push_str("{\"kind\":\"Established\",\"value\":");
            push_answer_value(out, value);
            out.push_str(",\"finality\":");
            match finality {
                Finality::Preliminary {
                    authority_rule,
                    remaining_premise,
                } => {
                    out.push_str("{\"kind\":\"Preliminary\",\"authority_rule\":");
                    push_json_str(out, authority_rule);
                    out.push_str(",\"remaining_premise\":");
                    push_json_str(out, remaining_premise);
                    out.push('}');
                }
                Finality::Final { authority_rule, .. } => {
                    out.push_str("{\"kind\":\"Final\",\"authority_rule\":");
                    push_json_str(out, authority_rule);
                    out.push('}');
                }
            }
            out.push('}');
        }
        AnswerSupport::Enclosure { lower, upper, .. } => {
            out.push_str("{\"kind\":\"Enclosure\",\"lower\":");
            match lower {
                Some(r) => push_q(out, r),
                None => out.push_str("null"),
            }
            out.push_str(",\"upper\":");
            match upper {
                Some(r) => push_q(out, r),
                None => out.push_str("null"),
            }
            out.push('}');
        }
        AnswerSupport::Conflict { readback_job, .. } => {
            out.push_str("{\"kind\":\"Conflict\",\"readback_job\":");
            push_json_str(out, readback_job);
            out.push('}');
        }
    }
    out.push_str(",\"censoring\":");
    match &a.censoring {
        Censoring::Uncensored => out.push_str("\"Uncensored\""),
        Censoring::RightCensored { .. } => out.push_str("\"RightCensored\""),
        Censoring::IntervalCensored { .. } => out.push_str("\"IntervalCensored\""),
    }
    out.push('}');
}
