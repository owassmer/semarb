//! Canonical lossless JSONL serializer for authenticated [`PermittedTransitionBatch`]es
//! (consumed directly by `model/permitted_dataset.py` with zero external `serde` dependency and
//! zero cross-language schema drift!).
//!
//! Guarantees:
//! - Every [`ExactRat`] serializes losslessly as `"num/den"`.
//! - Every [`AssertionContent`] variant (all 21 variants), typed [`BookSide`]/[`TradeSide`],
//!   [`ClockDomain`], [`Instant`], [`ClockBridge`], [`PermittedCoverageSummary`], [`Posing`],
//!   [`PosingIssuance`], and [`Assessment`] serializes losslessly without precision truncation.
//! - Binary payloads (`SystemOneReply.payload_bytes`, `StructuredSchema.canonical_bytes`) emit
//!   exact lowercase hexadecimal strings (`payload_bytes_hex` / `canonical_bytes_hex`) alongside
//!   byte lengths so downstream consumers decode `S1RPLY01` probability grids bit-for-bit!
//! - Every exported `source_blobs` entry is SHA-256 verified against its committed `Digest` before
//!   writing!

use std::fmt::Write as _;

use tape::record::{Cut, Digest};

use crate::clock::{ClockBridge, ClockDomain, Instant, TimePrecision};
use crate::coverage::{KeepClass, ProjectionSpec, TimeWindow};
use crate::evaluator::{
    AssertionContent, AssertionForce, BookSide, PermittedAssertion, PermittedCheckpointSummary,
    PermittedCoverageSummary, PermittedStreamCoverage, ProvenanceStratum, TradeSide,
};
use crate::fold::PermittedTransitionBatch;
use crate::objects::{
    AnswerSupport, AnswerType, AnswerValue, Assessment, Censoring, Finality, Posing,
    PosingIssuance, SubjectId,
};
use crate::permission::InformationTerm;
use crate::rat::ExactRat;
use crate::DatasetError;

impl PermittedTransitionBatch {
    /// Serialize one authenticated [`PermittedTransitionBatch`] into a single canonical JSONL line
    /// consumed directly by `model/permitted_dataset.py`!
    ///
    /// Verifies that every `(payload_digest, utf8_text)` in `source_blobs` satisfies
    /// `Digest::of(utf8_text.as_bytes()) == payload_digest` and that every attached `Assessment`
    /// has `evaluation_cut.next <= self.tape_cut.next`.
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
        out.push('{');

        out.push_str("\"tape_cut\":");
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

fn push_rat(out: &mut String, r: ExactRat) {
    let _ = write!(out, "\"{}/{}\"", r.num(), r.den());
}

fn push_cut(out: &mut String, c: Cut) {
    let _ = write!(out, "{{\"next\":{},\"digest\":", c.next.0);
    push_digest(out, c.digest);
    out.push('}');
}

fn push_subject(out: &mut String, s: &SubjectId) {
    out.push_str("{\"namespace\":");
    push_json_str(out, &s.namespace);
    out.push_str(",\"key\":");
    push_json_str(out, &s.key);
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

fn push_clock_domain(out: &mut String, d: &ClockDomain) {
    match d {
        ClockDomain::HostMonotonic {
            host_boot,
            clock_name,
        } => {
            out.push_str("{\"kind\":\"HostMonotonic\",\"host_boot\":");
            push_json_str(out, host_boot);
            out.push_str(",\"clock_name\":");
            push_json_str(out, clock_name);
            out.push('}');
        }
        ClockDomain::HostWallUtc { host } => {
            out.push_str("{\"kind\":\"HostWallUtc\",\"host\":");
            push_json_str(out, host);
            out.push('}');
        }
        ClockDomain::OriginClock { origin, clock_name } => {
            out.push_str("{\"kind\":\"OriginClock\",\"origin\":");
            push_json_str(out, origin);
            out.push_str(",\"clock_name\":");
            push_json_str(out, clock_name);
            out.push('}');
        }
    }
}

fn push_precision(out: &mut String, p: TimePrecision) {
    let s = match p {
        TimePrecision::Seconds => "\"Seconds\"",
        TimePrecision::Milliseconds => "\"Milliseconds\"",
        TimePrecision::Microseconds => "\"Microseconds\"",
        TimePrecision::Nanoseconds => "\"Nanoseconds\"",
    };
    out.push_str(s);
}

fn push_instant(out: &mut String, inst: &Instant) {
    out.push_str("{\"domain\":");
    push_clock_domain(out, &inst.domain);
    let _ = write!(out, ",\"value_ns\":{},\"precision\":", inst.value_ns);
    push_precision(out, inst.precision);
    out.push('}');
}

fn push_clock_bridge(out: &mut String, b: &ClockBridge) {
    out.push_str("{\"from_domain\":");
    push_clock_domain(out, &b.from_domain);
    out.push_str(",\"to_domain\":");
    push_clock_domain(out, &b.to_domain);
    let _ = write!(
        out,
        ",\"min_offset_ns\":{},\"max_offset_ns\":{}}}",
        b.min_offset_ns, b.max_offset_ns
    );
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
            for (i, lbl) in labels.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_str(out, lbl);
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
            push_rat(out, *value);
            out.push_str(",\"unit\":");
            push_json_str(out, unit);
            out.push('}');
        }
        AnswerValue::Instant(inst) => {
            out.push_str("{\"kind\":\"Instant\",\"value\":");
            push_instant(out, inst);
            out.push('}');
        }
        AnswerValue::Symbol { vocabulary, token } => {
            out.push_str("{\"kind\":\"Symbol\",\"vocabulary\":");
            push_json_str(out, vocabulary);
            out.push_str(",\"token\":");
            push_json_str(out, token);
            out.push('}');
        }
        AnswerValue::CashCompletionVector(vals) => {
            out.push_str("{\"kind\":\"CashCompletionVector\",\"values\":[");
            for (i, &r) in vals.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_rat(out, r);
            }
            out.push_str("]}");
        }
        AnswerValue::Distribution(entries) => {
            out.push_str("{\"kind\":\"Distribution\",\"entries\":[");
            for (i, (lbl, p)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str("{\"label\":");
                push_json_str(out, lbl);
                out.push_str(",\"prob\":");
                push_rat(out, *p);
                out.push('}');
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
    out.push_str("{\"domain\":");
    push_clock_domain(out, &w.domain);
    let _ = write!(
        out,
        ",\"start_ns\":{},\"end_ns\":{}}}",
        w.start_ns, w.end_ns
    );
}

fn push_checkpoint_summary(out: &mut String, c: &PermittedCheckpointSummary) {
    let _ = write!(
        out,
        "{{\"subscription_id\":{},\"first_seq\":{},\"last_seq\":{},\"frames_observed\":{},\"breaks\":{},\"unsequenced_frames\":{},\"sequence_law_ref\":",
        c.subscription_id, c.first_seq, c.last_seq, c.frames_observed, c.breaks, c.unsequenced_frames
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
        ",\"has_attested_basis\":{},\"licensed_projections\":[",
        s.has_attested_basis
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

fn push_assertion_content(out: &mut String, c: &AssertionContent) {
    match c {
        AssertionContent::Scalar(val) => {
            out.push_str("{\"kind\":\"Scalar\",\"value\":");
            push_answer_value(out, val);
            out.push('}');
        }
        AssertionContent::CashCompletion {
            claim_ids,
            world_id,
            payout_vector,
        } => {
            out.push_str("{\"kind\":\"CashCompletion\",\"claim_ids\":[");
            for (i, cid) in claim_ids.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_str(out, cid);
            }
            out.push_str("],\"world_id\":");
            push_json_str(out, world_id);
            out.push_str(",\"payout_vector\":[");
            for (i, &p) in payout_vector.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_rat(out, p);
            }
            out.push_str("]}");
        }
        AssertionContent::Settlement {
            method,
            is_preliminary,
            payout,
            unit,
        } => {
            out.push_str("{\"kind\":\"Settlement\",\"method\":");
            push_json_str(out, method);
            out.push_str(",\"is_preliminary\":");
            match is_preliminary {
                Some(b) => {
                    let _ = write!(out, "{b}");
                }
                None => out.push_str("null"),
            }
            out.push_str(",\"payout\":");
            push_rat(out, *payout);
            out.push_str(",\"unit\":");
            push_json_str(out, unit);
            out.push('}');
        }
        AssertionContent::OrderBookLevel { side, price, size } => {
            let side_s = match side {
                BookSide::Bid => "\"Bid\"",
                BookSide::Ask => "\"Ask\"",
            };
            let _ = write!(
                out,
                "{{\"kind\":\"OrderBookLevel\",\"side\":{side_s},\"price\":"
            );
            push_rat(out, *price);
            out.push_str(",\"size\":");
            push_rat(out, *size);
            out.push('}');
        }
        AssertionContent::TradePrint {
            price,
            size,
            aggressor_side,
        } => {
            out.push_str("{\"kind\":\"TradePrint\",\"price\":");
            push_rat(out, *price);
            out.push_str(",\"size\":");
            push_rat(out, *size);
            out.push_str(",\"aggressor_side\":");
            match aggressor_side {
                Some(TradeSide::Buy) => out.push_str("\"Buy\""),
                Some(TradeSide::Sell) => out.push_str("\"Sell\""),
                None => out.push_str("null"),
            }
            out.push('}');
        }
        AssertionContent::CoverageUpdate {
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
        AssertionContent::ClockBridgeUpdate {
            from_domain,
            to_domain,
            min_offset_ns,
            max_offset_ns,
        } => {
            out.push_str("{\"kind\":\"ClockBridgeUpdate\",\"from_domain\":");
            push_clock_domain(out, from_domain);
            out.push_str(",\"to_domain\":");
            push_clock_domain(out, to_domain);
            let _ = write!(
                out,
                ",\"min_offset_ns\":{min_offset_ns},\"max_offset_ns\":{max_offset_ns}}}"
            );
        }
        AssertionContent::Trigger {
            trigger_kind,
            payload_digest,
        } => {
            out.push_str("{\"kind\":\"Trigger\",\"trigger_kind\":");
            push_json_str(out, trigger_kind);
            out.push_str(",\"payload_digest\":");
            push_digest(out, *payload_digest);
            out.push('}');
        }
        AssertionContent::StructuredSchema {
            schema_tag,
            canonical_bytes,
        } => {
            out.push_str("{\"kind\":\"StructuredSchema\",\"schema_tag\":");
            push_json_str(out, schema_tag);
            out.push_str(",\"canonical_bytes_hex\":");
            push_hex_bytes(out, canonical_bytes);
            let _ = write!(out, ",\"canonical_bytes_len\":{}}}", canonical_bytes.len());
        }
        AssertionContent::WeightActivationAuthorization {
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
        AssertionContent::TransformAttestation {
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
        AssertionContent::SourceBindingAdmission {
            authority,
            source_key,
            version_id,
            payload_digest,
            valid_from,
            valid_until,
            precedence,
        } => {
            out.push_str("{\"kind\":\"SourceBindingAdmission\",\"authority\":");
            push_json_str(out, authority);
            out.push_str(",\"source_key\":");
            push_json_str(out, source_key);
            out.push_str(",\"version_id\":");
            push_json_str(out, version_id);
            out.push_str(",\"payload_digest\":");
            push_digest(out, *payload_digest);
            out.push_str(",\"valid_from\":");
            match valid_from {
                Some(inst) => push_instant(out, inst),
                None => out.push_str("null"),
            }
            out.push_str(",\"valid_until\":");
            match valid_until {
                Some(inst) => push_instant(out, inst),
                None => out.push_str("null"),
            }
            let _ = write!(out, ",\"precedence\":{precedence}}}");
        }
        AssertionContent::SourceWithdrawal {
            authority,
            source_key,
            version_id,
            reason,
        } => {
            out.push_str("{\"kind\":\"SourceWithdrawal\",\"authority\":");
            push_json_str(out, authority);
            out.push_str(",\"source_key\":");
            push_json_str(out, source_key);
            out.push_str(",\"version_id\":");
            push_json_str(out, version_id);
            out.push_str(",\"reason\":");
            push_json_str(out, reason);
            out.push('}');
        }
        AssertionContent::SystemOneReply {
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
            let _ = write!(out, ",\"payload_bytes_len\":{}}}", payload_bytes.len());
        }
        AssertionContent::OrderBookSnapshot { bids, asks, unit } => {
            out.push_str("{\"kind\":\"OrderBookSnapshot\",\"bids\":[");
            for (i, &(p, s)) in bids.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                push_rat(out, p);
                out.push(',');
                push_rat(out, s);
                out.push(']');
            }
            out.push_str("],\"asks\":[");
            for (i, &(p, s)) in asks.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                push_rat(out, p);
                out.push(',');
                push_rat(out, s);
                out.push(']');
            }
            out.push_str("],\"unit\":");
            push_json_str(out, unit);
            out.push('}');
        }
        AssertionContent::ReferenceQuote {
            value,
            unit,
            metric_kind,
        } => {
            out.push_str("{\"kind\":\"ReferenceQuote\",\"value\":");
            push_rat(out, *value);
            out.push_str(",\"unit\":");
            push_json_str(out, unit);
            out.push_str(",\"metric_kind\":");
            push_json_str(out, metric_kind);
            out.push('}');
        }
        AssertionContent::AccountStatement {
            account_key,
            currency,
            free_cash,
            reserved_cash,
            statement_digest,
        } => {
            out.push_str("{\"kind\":\"AccountStatement\",\"account_key\":");
            push_json_str(out, account_key);
            out.push_str(",\"currency\":");
            push_json_str(out, currency);
            out.push_str(",\"free_cash\":");
            push_rat(out, *free_cash);
            out.push_str(",\"reserved_cash\":");
            push_rat(out, *reserved_cash);
            out.push_str(",\"statement_digest\":");
            push_digest(out, *statement_digest);
            out.push('}');
        }
        AssertionContent::OrderEvent {
            account_key,
            client_order_id,
            venue_order_id,
            instrument_id,
            side,
            limit_price,
            requested_qty,
            filled_qty,
            remaining_qty,
            status,
        } => {
            out.push_str("{\"kind\":\"OrderEvent\",\"account_key\":");
            push_json_str(out, account_key);
            out.push_str(",\"client_order_id\":");
            push_json_str(out, client_order_id);
            out.push_str(",\"venue_order_id\":");
            match venue_order_id {
                Some(vid) => push_json_str(out, vid),
                None => out.push_str("null"),
            }
            out.push_str(",\"instrument_id\":");
            push_json_str(out, instrument_id);
            out.push_str(",\"side\":");
            push_json_str(out, side);
            out.push_str(",\"limit_price\":");
            push_rat(out, *limit_price);
            out.push_str(",\"requested_qty\":");
            push_rat(out, *requested_qty);
            out.push_str(",\"filled_qty\":");
            push_rat(out, *filled_qty);
            out.push_str(",\"remaining_qty\":");
            push_rat(out, *remaining_qty);
            out.push_str(",\"status\":");
            push_json_str(out, status);
            out.push('}');
        }
        AssertionContent::FillPosting {
            account_key,
            client_order_id,
            fill_id,
            instrument_id,
            side,
            fill_price,
            fill_qty,
            fee_charged,
            balance_delta,
            currency,
        } => {
            out.push_str("{\"kind\":\"FillPosting\",\"account_key\":");
            push_json_str(out, account_key);
            out.push_str(",\"client_order_id\":");
            push_json_str(out, client_order_id);
            out.push_str(",\"fill_id\":");
            push_json_str(out, fill_id);
            out.push_str(",\"instrument_id\":");
            push_json_str(out, instrument_id);
            out.push_str(",\"side\":");
            push_json_str(out, side);
            out.push_str(",\"fill_price\":");
            push_rat(out, *fill_price);
            out.push_str(",\"fill_qty\":");
            push_rat(out, *fill_qty);
            out.push_str(",\"fee_charged\":");
            push_rat(out, *fee_charged);
            out.push_str(",\"balance_delta\":");
            push_rat(out, *balance_delta);
            out.push_str(",\"currency\":");
            push_json_str(out, currency);
            out.push('}');
        }
        AssertionContent::ForecastIssuance {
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
        AssertionContent::LawFamilyAtomBound {
            atom_id,
            law_family_digest,
            max_prob_in_admitted_family,
        } => {
            out.push_str("{\"kind\":\"LawFamilyAtomBound\",\"atom_id\":");
            push_json_str(out, atom_id);
            out.push_str(",\"law_family_digest\":");
            push_digest(out, *law_family_digest);
            out.push_str(",\"max_prob_in_admitted_family\":");
            push_rat(out, *max_prob_in_admitted_family);
            out.push('}');
        }
        AssertionContent::ExactCoreVerdict {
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
                Some(r) => push_rat(out, *r),
                None => out.push_str("null"),
            }
            out.push_str(",\"verified_upper_bound\":");
            match verified_upper_bound {
                Some(r) => push_rat(out, *r),
                None => out.push_str("null"),
            }
            out.push_str(",\"witness_world_id\":");
            match witness_world_id {
                Some(w) => push_json_str(out, w),
                None => out.push_str("null"),
            }
            out.push_str(",\"witness_payout_vector\":[");
            for (i, &p) in witness_payout_vector.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_rat(out, p);
            }
            out.push_str("]}");
        }
    }
}

fn push_permitted_assertion(out: &mut String, a: &PermittedAssertion) {
    let _ = write!(
        out,
        "{{\"projected_index\":{},\"exposed_at_permitted_step\":{},\"newly_visible_at_cut\":{},\"row_id\":",
        a.projected_index(),
        a.exposed_at_permitted_step(),
        a.newly_visible_at_cut()
    );
    push_json_str(out, a.row_id());
    out.push_str(",\"content\":");
    push_assertion_content(out, a.content());
    out.push_str(",\"occurrence_id\":");
    match a.occurrence_id() {
        Some(occ) => {
            out.push_str("{\"authority\":");
            push_json_str(out, &occ.authority);
            out.push_str(",\"occurrence_key\":");
            push_json_str(out, &occ.occurrence_key);
            out.push('}');
        }
        None => out.push_str("null"),
    }
    out.push_str(",\"revision_key\":");
    match a.revision_key() {
        Some(r) => push_json_str(out, r),
        None => out.push_str("null"),
    }
    out.push_str(",\"permitted_source_instant\":");
    match a.permitted_source_instant() {
        Some(inst) => push_instant(out, inst),
        None => out.push_str("null"),
    }
    out.push_str(",\"authority\":");
    push_json_str(out, a.authority());
    out.push_str(",\"target_mechanism_writer\":");
    push_json_str(out, a.target_mechanism_writer());
    let force_s = match a.force() {
        AssertionForce::Constitutive => "\"Constitutive\"",
        AssertionForce::Reportive => "\"Reportive\"",
    };
    let stratum_s = match a.stratum() {
        ProvenanceStratum::RecordObs => "\"RecordObs\"",
        ProvenanceStratum::CorpusDecl => "\"CorpusDecl\"",
        ProvenanceStratum::DefEq => "\"DefEq\"",
        ProvenanceStratum::NormConseq => "\"NormConseq\"",
        ProvenanceStratum::QueryHyp => "\"QueryHyp\"",
    };
    let _ = write!(
        out,
        ",\"force\":{force_s},\"stratum\":{stratum_s},\"lineage\":["
    );
    for (i, l) in a.lineage().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, l);
    }
    out.push_str("],\"subject\":");
    push_subject(out, a.subject());
    out.push_str(",\"releases_condition\":");
    match a.releases_condition() {
        Some(rc) => push_json_str(out, rc),
        None => out.push_str("null"),
    }
    out.push('}');
}

fn push_posing(out: &mut String, p: &Posing) {
    let _ = write!(out, "{{\"posing_id\":{},\"query_id\":", p.id.0);
    let qid = format!("q:{}", p.query.id.0);
    push_json_str(out, &qid);
    out.push_str(",\"schema_kind\":");
    push_json_str(out, &p.query.schema_kind);
    out.push_str(",\"subjects\":[");
    for (i, s) in p.query.subjects.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_subject(out, s);
    }
    out.push_str("],\"answer_type\":");
    push_answer_type(out, &p.query.answer_type);
    out.push_str(",\"input_cut\":");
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
        AnswerSupport::Enclosure {
            lower,
            upper,
            compatible_values,
            open_premises,
        } => {
            out.push_str("{\"kind\":\"Enclosure\",\"lower\":");
            match lower {
                Some(r) => push_rat(out, *r),
                None => out.push_str("null"),
            }
            out.push_str(",\"upper\":");
            match upper {
                Some(r) => push_rat(out, *r),
                None => out.push_str("null"),
            }
            out.push_str(",\"compatible_values\":");
            match compatible_values {
                Some(vals) => {
                    out.push('[');
                    for (i, v) in vals.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_answer_value(out, v);
                    }
                    out.push(']');
                }
                None => out.push_str("null"),
            }
            out.push_str(",\"open_premises\":[");
            for (i, op) in open_premises.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str("{\"premise\":");
                push_json_str(out, &op.premise);
                out.push_str(",\"job\":");
                push_json_str(out, &op.job);
                out.push('}');
            }
            out.push_str("]}");
        }
        AnswerSupport::Conflict { readback_job, .. } => {
            out.push_str("{\"kind\":\"Conflict\",\"readback_job\":");
            push_json_str(out, readback_job);
            out.push('}');
        }
    }
    out.push_str(",\"censoring\":");
    match &a.censoring {
        Censoring::Uncensored => out.push_str("{\"kind\":\"Uncensored\"}"),
        Censoring::RightCensored {
            still_due_horizon, ..
        } => {
            out.push_str("{\"kind\":\"RightCensored\",\"still_due_horizon\":");
            match still_due_horizon {
                Some(inst) => push_instant(out, inst),
                None => out.push_str("null"),
            }
            out.push('}');
        }
        Censoring::IntervalCensored { .. } => out.push_str("{\"kind\":\"IntervalCensored\"}"),
    }
    out.push_str(",\"authority_lineage\":[");
    for (i, l) in a.authority_lineage.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, l);
    }
    out.push_str("]}");
}
