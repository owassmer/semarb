//! Canonical binary encodings for every statement the capture writes onto the tape
//! (`2026-12-07-capture.md` §3.7), built directly on [`tape::encoding`].
//!
//! Each channel under `capture/` is self-describing so a reader with only the tape can
//! reconstruct plans, acts with their full read-trace certificates (including empty reads),
//! transport hand-offs, outcomes, pre-filter continuity & passed-over accounting, host disk
//! readings, bounded slot rotations, and graph frontiers.

use tape::encoding::{put_string, put_varint, Fault, In};
use tape::record::{Digest, Seq, Stamp, StreamId};

pub const CHANNEL_PLAN: &str = "capture/plan";
pub const CHANNEL_ACT: &str = "capture/act";
pub const CHANNEL_HANDOFF: &str = "capture/handoff";
pub const CHANNEL_OUTCOME: &str = "capture/outcome";
pub const CHANNEL_PASSED_OVER: &str = "capture/passed_over";
pub const CHANNEL_HOST: &str = "capture/host";
pub const CHANNEL_ROTATION: &str = "capture/rotation";
pub const CHANNEL_FRONTIER: &str = "capture/frontier";
pub const CHANNEL_GOVERNANCE: &str = "capture/governance";
pub const CHANNEL_GRAPH_DELTA: &str = "capture/graph_delta";
pub const CHANNEL_CURSOR: &str = "capture/cursor";

/// The plan's exact bytes and digest, stated at start and at every revision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanStatement {
    pub plan_digest: Digest,
    pub plan_bytes: Vec<u8>,
}

impl PlanStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(40 + self.plan_bytes.len());
        out.extend_from_slice(&self.plan_digest.0);
        put_bytes(&mut out, &self.plan_bytes);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let plan_digest = input.digest()?;
        let plan_bytes = take_bytes(&mut input)?;
        input.end()?;
        Ok(Self {
            plan_digest,
            plan_bytes,
        })
    }
}

/// What triggered the supervisor to evaluate its policy and issue an act.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Trigger {
    Startup,
    Record(Seq),
    Timer { deadline_mono_ns: u64 },
    DiskCheck,
    Shutdown,
}

/// Issued authority bound to an act (`2026-12-07-capture.md` §3.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IssuedAuthority {
    pub route: String,
    pub account: String,
    pub operation: String,
    pub max_cash_effect_micros: u64,
    pub allowance_key: String,
    pub allowance_cost: u64,
    pub read_only_enforced: bool,
}

/// One reply returned by a supervisor state accessor during policy evaluation.
/// Empty replies are recorded explicitly (`readTraceCertificateSound` &
/// `emptyGovernanceReadDetectsNewRule`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceReply {
    Empty,
    Bool(bool),
    Count(u64),
    Text(String),
    Digest(Digest),
    List(Vec<String>),
}

/// One recorded state-accessor read inside an act's trace certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEntry {
    pub accessor: String,
    pub argument: String,
    pub reply: TraceReply,
}

/// The intended acquisition or control effect of a supervisor act.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActIntent {
    OpenStream {
        entry_id: String,
        origin: String,
        channel: String,
        endpoint: String,
    },
    Subscribe {
        entry_id: String,
        subjects: Vec<String>,
    },
    Unsubscribe {
        entry_id: String,
        subjects: Vec<String>,
    },
    RotateDepthSlot {
        entry_id: String,
        slot: u64,
        cancel_subject: Option<String>,
        request_subject: String,
    },
    PagedRead {
        entry_id: String,
        target: String,
        cursor: Option<String>,
    },
    FetchDocument {
        entry_id: String,
        target: String,
    },
    NtpSync {
        entry_id: String,
        peer: String,
    },
    CloseStream {
        entry_id: String,
        reason: String,
    },
    StopDesk {
        reason: String,
    },
}

/// Durable instruction stated and synced (`receipt.sync()`) BEFORE bytes touch any transport.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActStatement {
    pub attempt_id: u64,
    pub plan_digest: Digest,
    pub rows_version: String,
    pub applied_cut: Seq,
    pub clock_at_choice: Stamp,
    pub trigger: Trigger,
    pub authority: IssuedAuthority,
    pub trace: Vec<TraceEntry>,
    pub intent: ActIntent,
}

impl ActStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, self.attempt_id);
        out.extend_from_slice(&self.plan_digest.0);
        put_string(&mut out, &self.rows_version);
        put_varint(&mut out, self.applied_cut.0);
        put_stamp(&mut out, self.clock_at_choice);
        put_trigger(&mut out, &self.trigger);
        put_authority(&mut out, &self.authority);
        put_varint(
            &mut out,
            u64::try_from(self.trace.len()).expect("trace len fits u64"),
        );
        for entry in &self.trace {
            put_string(&mut out, &entry.accessor);
            put_string(&mut out, &entry.argument);
            put_trace_reply(&mut out, &entry.reply);
        }
        put_intent(&mut out, &self.intent);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let attempt_id = input.varint()?;
        let plan_digest = input.digest()?;
        let rows_version = input.string()?;
        let applied_cut = Seq(input.varint()?);
        let clock_at_choice = take_stamp(&mut input)?;
        let trigger = take_trigger(&mut input)?;
        let authority = take_authority(&mut input)?;
        let trace_len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
        let mut trace = Vec::with_capacity(trace_len.min(1024));
        for _ in 0..trace_len {
            let accessor = input.string()?;
            let argument = input.string()?;
            let reply = take_trace_reply(&mut input)?;
            trace.push(TraceEntry {
                accessor,
                argument,
                reply,
            });
        }
        let intent = take_intent(&mut input)?;
        input.end()?;
        Ok(Self {
            attempt_id,
            plan_digest,
            rows_version,
            applied_cut,
            clock_at_choice,
            trigger,
            authority,
            trace,
            intent,
        })
    }
}

/// How far the transport got when attempting an act.
///
/// Strictly separates pre-wire failures (`RefusedLocalCapability`, `FailedBeforeWire`, where zero
/// bytes touched any socket) from post-write transport outcomes (`AcceptedByTransport`, `Partial`,
/// `IndeterminateTransport`, where bytes may have reached the origin so external effects stay
/// unresolved until origin evidence settles them).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HandoffResult {
    AcceptedByTransport { sent_seq: Seq },
    Partial { bytes_written: u64, reason: String },
    RefusedLocalCapability { reason: String },
    FailedBeforeWire { reason: String },
    IndeterminateTransport { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandoffStatement {
    pub attempt_id: u64,
    pub stream: Option<StreamId>,
    pub result: HandoffResult,
}

impl HandoffStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, self.attempt_id);
        match self.stream {
            None => out.push(0),
            Some(sid) => {
                out.push(1);
                put_varint(&mut out, sid.0 .0);
            }
        }
        match &self.result {
            HandoffResult::AcceptedByTransport { sent_seq } => {
                out.push(0);
                put_varint(&mut out, sent_seq.0);
            }
            HandoffResult::Partial {
                bytes_written,
                reason,
            } => {
                out.push(1);
                put_varint(&mut out, *bytes_written);
                put_string(&mut out, reason);
            }
            HandoffResult::RefusedLocalCapability { reason } => {
                out.push(2);
                put_string(&mut out, reason);
            }
            HandoffResult::FailedBeforeWire { reason } => {
                out.push(3);
                put_string(&mut out, reason);
            }
            HandoffResult::IndeterminateTransport { reason } => {
                out.push(4);
                put_string(&mut out, reason);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let attempt_id = input.varint()?;
        let stream = match input.byte()? {
            0 => None,
            1 => Some(StreamId(Seq(input.varint()?))),
            other => return Err(Fault::Tag(other)),
        };
        let result = match input.byte()? {
            0 => HandoffResult::AcceptedByTransport {
                sent_seq: Seq(input.varint()?),
            },
            1 => HandoffResult::Partial {
                bytes_written: input.varint()?,
                reason: input.string()?,
            },
            2 => HandoffResult::RefusedLocalCapability {
                reason: input.string()?,
            },
            3 => HandoffResult::FailedBeforeWire {
                reason: input.string()?,
            },
            4 => HandoffResult::IndeterminateTransport {
                reason: input.string()?,
            },
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(Self {
            attempt_id,
            stream,
            result,
        })
    }
}

/// What no wire byte says: connection failure, timeout, desk stop, still open, or settled.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OutcomeKind {
    ConnectFailed(String),
    TimedOut { after_ms: u64 },
    StoppedByDesk { at_seq: Seq, why: String },
    StillOpen,
    SettledByOrigin { ack_seq: Seq },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutcomeStatement {
    pub attempt_id: u64,
    pub outcome: OutcomeKind,
}

impl OutcomeStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, self.attempt_id);
        match &self.outcome {
            OutcomeKind::ConnectFailed(words) => {
                out.push(0);
                put_string(&mut out, words);
            }
            OutcomeKind::TimedOut { after_ms } => {
                out.push(1);
                put_varint(&mut out, *after_ms);
            }
            OutcomeKind::StoppedByDesk { at_seq, why } => {
                out.push(2);
                put_varint(&mut out, at_seq.0);
                put_string(&mut out, why);
            }
            OutcomeKind::StillOpen => out.push(3),
            OutcomeKind::SettledByOrigin { ack_seq } => {
                out.push(4);
                put_varint(&mut out, ack_seq.0);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let attempt_id = input.varint()?;
        let outcome = match input.byte()? {
            0 => OutcomeKind::ConnectFailed(input.string()?),
            1 => OutcomeKind::TimedOut {
                after_ms: input.varint()?,
            },
            2 => OutcomeKind::StoppedByDesk {
                at_seq: Seq(input.varint()?),
                why: input.string()?,
            },
            3 => OutcomeKind::StillOpen,
            4 => OutcomeKind::SettledByOrigin {
                ack_seq: Seq(input.varint()?),
            },
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(Self {
            attempt_id,
            outcome,
        })
    }
}

/// Pre-filter continuity span per origin subscription (capture layout §3.7).
/// Tracks exact non-unit steps separately from span length so a duplicate and a drop never cancel.
/// `first_seq` and `last_seq` are `None` when every frame on this subscription had an unreadable seq.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeqSpan {
    pub subscription_id: String,
    pub first_seq: Option<u64>,
    pub last_seq: Option<u64>,
    pub frames_read: u64,
    pub non_unit_steps: u64,
    pub unreadable_seq_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassedOverStatement {
    pub stream: StreamId,
    pub spans: Vec<SeqSpan>,
    pub unsequenced_frames: u64,
    pub frames_written: u64,
    pub frames_passed_over: u64,
    pub bytes_passed_over: u64,
    pub used_field_dependencies: Vec<String>,
}

impl PassedOverStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, self.stream.0 .0);
        put_varint(
            &mut out,
            u64::try_from(self.spans.len()).expect("spans len fits u64"),
        );
        for span in &self.spans {
            put_string(&mut out, &span.subscription_id);
            put_opt_u64(&mut out, span.first_seq);
            put_opt_u64(&mut out, span.last_seq);
            put_varint(&mut out, span.frames_read);
            put_varint(&mut out, span.non_unit_steps);
            put_varint(&mut out, span.unreadable_seq_count);
        }
        put_varint(&mut out, self.unsequenced_frames);
        put_varint(&mut out, self.frames_written);
        put_varint(&mut out, self.frames_passed_over);
        put_varint(&mut out, self.bytes_passed_over);
        put_string_list(&mut out, &self.used_field_dependencies);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let stream = StreamId(Seq(input.varint()?));
        let spans_len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
        let mut spans = Vec::with_capacity(spans_len.min(256));
        for _ in 0..spans_len {
            spans.push(SeqSpan {
                subscription_id: input.string()?,
                first_seq: take_opt_u64(&mut input)?,
                last_seq: take_opt_u64(&mut input)?,
                frames_read: input.varint()?,
                non_unit_steps: input.varint()?,
                unreadable_seq_count: input.varint()?,
            });
        }
        let unsequenced_frames = input.varint()?;
        let frames_written = input.varint()?;
        let frames_passed_over = input.varint()?;
        let bytes_passed_over = input.varint()?;
        let used_field_dependencies = take_string_list(&mut input)?;
        input.end()?;
        Ok(Self {
            stream,
            spans,
            unsequenced_frames,
            frames_written,
            frames_passed_over,
            bytes_passed_over,
            used_field_dependencies,
        })
    }
}

/// Host volume free-space reading that a run/stop choice depended on (capture layout §§3.7, 3.9).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostDiskDecision {
    Continue,
    StopNearFloor,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostReadingStatement {
    pub volume_path: String,
    pub free_bytes: u64,
    pub floor_bytes: u64,
    pub margin_bytes: u64,
    pub decision: HostDiskDecision,
}

impl HostReadingStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.volume_path);
        put_varint(&mut out, self.free_bytes);
        put_varint(&mut out, self.floor_bytes);
        put_varint(&mut out, self.margin_bytes);
        match self.decision {
            HostDiskDecision::Continue => out.push(0),
            HostDiskDecision::StopNearFloor => out.push(1),
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let volume_path = input.string()?;
        let free_bytes = input.varint()?;
        let floor_bytes = input.varint()?;
        let margin_bytes = input.varint()?;
        let decision = match input.byte()? {
            0 => HostDiskDecision::Continue,
            1 => HostDiskDecision::StopNearFloor,
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(Self {
            volume_path,
            free_bytes,
            floor_bytes,
            margin_bytes,
            decision,
        })
    }
}

/// Bounded-slot rotation statement (`worZeroHitDepletion`, capture layout §3.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RotationStatement {
    pub entry_id: String,
    pub population_version: Digest,
    pub population_size: u64,
    pub draw_law: String,
    pub slot_index: u64,
    pub step_in_epoch: u64,
    pub subject: String,
    pub observation_status: String,
    /// `None` on slot request turns; `Some(seq)` on source-evidenced observation statements
    /// pointing to a verified `What::Received` occurrence strictly within the applied prefix.
    pub evidence_seq: Option<Seq>,
}

impl RotationStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.entry_id);
        out.extend_from_slice(&self.population_version.0);
        put_varint(&mut out, self.population_size);
        put_string(&mut out, &self.draw_law);
        put_varint(&mut out, self.slot_index);
        put_varint(&mut out, self.step_in_epoch);
        put_string(&mut out, &self.subject);
        put_string(&mut out, &self.observation_status);
        match self.evidence_seq {
            None => out.push(0),
            Some(seq) => {
                out.push(1);
                put_varint(&mut out, seq.0);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let entry_id = input.string()?;
        let population_version = input.digest()?;
        let population_size = input.varint()?;
        let draw_law = input.string()?;
        let slot_index = input.varint()?;
        let step_in_epoch = input.varint()?;
        let subject = input.string()?;
        let observation_status = input.string()?;
        let evidence_seq = match input.byte()? {
            0 => None,
            1 => Some(Seq(input.varint()?)),
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(Self {
            entry_id,
            population_version,
            population_size,
            draw_law,
            slot_index,
            step_in_epoch,
            subject,
            observation_status,
            evidence_seq,
        })
    }
}

/// Known missing dependency on a closure's frontier (`unreadMassCredalWidening`, §3.4).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MissingDependency {
    pub subject: String,
    pub relation: String,
    pub why_open: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrontierStatement {
    pub applied_cut: Seq,
    pub desired_scope_digest: Digest,
    pub active_scope_digest: Digest,
    pub known_missing: Vec<MissingDependency>,
    pub open_push_scopes: Vec<String>,
}

impl FrontierStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, self.applied_cut.0);
        out.extend_from_slice(&self.desired_scope_digest.0);
        out.extend_from_slice(&self.active_scope_digest.0);
        put_varint(
            &mut out,
            u64::try_from(self.known_missing.len()).expect("missing len fits u64"),
        );
        for dep in &self.known_missing {
            put_string(&mut out, &dep.subject);
            put_string(&mut out, &dep.relation);
            put_string(&mut out, &dep.why_open);
        }
        put_string_list(&mut out, &self.open_push_scopes);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let applied_cut = Seq(input.varint()?);
        let desired_scope_digest = input.digest()?;
        let active_scope_digest = input.digest()?;
        let missing_len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
        let mut known_missing = Vec::with_capacity(missing_len.min(1024));
        for _ in 0..missing_len {
            known_missing.push(MissingDependency {
                subject: input.string()?,
                relation: input.string()?,
                why_open: input.string()?,
            });
        }
        let open_push_scopes = take_string_list(&mut input)?;
        input.end()?;
        Ok(Self {
            applied_cut,
            desired_scope_digest,
            active_scope_digest,
            known_missing,
            open_push_scopes,
        })
    }
}

/// Governance rule stated on the tape (`emptyGovernanceReadDetectsNewRule`, §1 & §4).
/// Recording a governance rule for `scope_key` at a later cut flips any earlier
/// `TraceReply::Empty` read of `governance_rule(scope_key)`, invalidating cache reuse.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GovernanceRuleStatement {
    pub scope_key: String,
    pub rule_body: Option<String>,
}

impl GovernanceRuleStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.scope_key);
        put_opt_string(&mut out, &self.rule_body);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let scope_key = input.string()?;
        let rule_body = take_opt_string(&mut input)?;
        input.end()?;
        Ok(Self {
            scope_key,
            rule_body,
        })
    }
}

/// Encoded signed DBSP graph delta stored durably on `capture/graph_delta` so live capture
/// state and replay derive every graph transition from the exact same tape evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EncodedGraphDelta {
    Node {
        id: String,
        weight: i64,
    },
    PullEdge {
        from: String,
        relation: String,
        to: String,
        weight: i64,
    },
    PushDependency {
        authority: String,
        relation: String,
        target: String,
        weight: i64,
    },
    MarkPushScopeOpen {
        scope: String,
        reason: String,
    },
    ClosePushScope {
        scope: String,
    },
}

/// Evidenced batch of signed graph transitions stated on `capture/graph_delta`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphDeltaStatement {
    pub source_entry_id: String,
    pub source_seq: Option<Seq>,
    pub deltas: Vec<EncodedGraphDelta>,
}

impl GraphDeltaStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.source_entry_id);
        put_opt_u64(&mut out, self.source_seq.map(|s| s.0));
        put_varint(
            &mut out,
            u64::try_from(self.deltas.len()).expect("deltas len fits u64"),
        );
        for delta in &self.deltas {
            match delta {
                EncodedGraphDelta::Node { id, weight } => {
                    out.push(0);
                    put_string(&mut out, id);
                    out.extend_from_slice(&weight.to_le_bytes());
                }
                EncodedGraphDelta::PullEdge {
                    from,
                    relation,
                    to,
                    weight,
                } => {
                    out.push(1);
                    put_string(&mut out, from);
                    put_string(&mut out, relation);
                    put_string(&mut out, to);
                    out.extend_from_slice(&weight.to_le_bytes());
                }
                EncodedGraphDelta::PushDependency {
                    authority,
                    relation,
                    target,
                    weight,
                } => {
                    out.push(2);
                    put_string(&mut out, authority);
                    put_string(&mut out, relation);
                    put_string(&mut out, target);
                    out.extend_from_slice(&weight.to_le_bytes());
                }
                EncodedGraphDelta::MarkPushScopeOpen { scope, reason } => {
                    out.push(3);
                    put_string(&mut out, scope);
                    put_string(&mut out, reason);
                }
                EncodedGraphDelta::ClosePushScope { scope } => {
                    out.push(4);
                    put_string(&mut out, scope);
                }
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let source_entry_id = input.string()?;
        let source_seq = take_opt_u64(&mut input)?.map(Seq);
        let len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
        let mut deltas = Vec::with_capacity(len.min(1024));
        for _ in 0..len {
            let delta = match input.byte()? {
                0 => {
                    let id = input.string()?;
                    let weight = take_i64_le(&mut input)?;
                    EncodedGraphDelta::Node { id, weight }
                }
                1 => {
                    let from = input.string()?;
                    let relation = input.string()?;
                    let to = input.string()?;
                    let weight = take_i64_le(&mut input)?;
                    EncodedGraphDelta::PullEdge {
                        from,
                        relation,
                        to,
                        weight,
                    }
                }
                2 => {
                    let authority = input.string()?;
                    let relation = input.string()?;
                    let target = input.string()?;
                    let weight = take_i64_le(&mut input)?;
                    EncodedGraphDelta::PushDependency {
                        authority,
                        relation,
                        target,
                        weight,
                    }
                }
                3 => {
                    let scope = input.string()?;
                    let reason = input.string()?;
                    EncodedGraphDelta::MarkPushScopeOpen { scope, reason }
                }
                4 => {
                    let scope = input.string()?;
                    EncodedGraphDelta::ClosePushScope { scope }
                }
                other => return Err(Fault::Tag(other)),
            };
            deltas.push(delta);
        }
        input.end()?;
        Ok(Self {
            source_entry_id,
            source_seq,
            deltas,
        })
    }
}

/// Evidenced pagination continuation cursor observed from an origin reply (`source_seq`) on a
/// `PagedRead` entry. The single supervisor consumes this statement to decide, reserve allowance,
/// and durably issue the next `ActIntent::PagedRead` — workers NEVER loop autonomously!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CursorStatement {
    pub entry_id: String,
    pub source_seq: Seq,
    pub next_target: Option<String>,
}

impl CursorStatement {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.entry_id);
        put_varint(&mut out, self.source_seq.0);
        put_opt_string(&mut out, &self.next_target);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let entry_id = input.string()?;
        let source_seq = Seq(input.varint()?);
        let next_target = take_opt_string(&mut input)?;
        input.end()?;
        Ok(Self {
            entry_id,
            source_seq,
            next_target,
        })
    }
}

// --- helpers -------------------------------------------------------------------------------------

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    put_varint(out, u64::try_from(bytes.len()).expect("len fits u64"));
    out.extend_from_slice(bytes);
}

fn take_bytes(input: &mut In<'_>) -> Result<Vec<u8>, Fault> {
    let len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
    Ok(input.take(len)?.to_vec())
}

fn put_string_list(out: &mut Vec<u8>, items: &[String]) {
    put_varint(out, u64::try_from(items.len()).expect("len fits u64"));
    for item in items {
        put_string(out, item);
    }
}

fn take_string_list(input: &mut In<'_>) -> Result<Vec<String>, Fault> {
    let len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
    let mut out = Vec::with_capacity(len.min(1024));
    for _ in 0..len {
        out.push(input.string()?);
    }
    Ok(out)
}

fn put_opt_string(out: &mut Vec<u8>, value: &Option<String>) {
    match value {
        None => out.push(0),
        Some(s) => {
            out.push(1);
            put_string(out, s);
        }
    }
}

fn take_opt_string(input: &mut In<'_>) -> Result<Option<String>, Fault> {
    match input.byte()? {
        0 => Ok(None),
        1 => Ok(Some(input.string()?)),
        other => Err(Fault::Tag(other)),
    }
}

fn put_opt_u64(out: &mut Vec<u8>, value: Option<u64>) {
    match value {
        None => out.push(0),
        Some(v) => {
            out.push(1);
            put_varint(out, v);
        }
    }
}

fn take_opt_u64(input: &mut In<'_>) -> Result<Option<u64>, Fault> {
    match input.byte()? {
        0 => Ok(None),
        1 => Ok(Some(input.varint()?)),
        other => Err(Fault::Tag(other)),
    }
}

fn take_i64_le(input: &mut In<'_>) -> Result<i64, Fault> {
    let mut buf = [0u8; 8];
    buf.copy_from_slice(input.take(8)?);
    Ok(i64::from_le_bytes(buf))
}

fn put_stamp(out: &mut Vec<u8>, stamp: Stamp) {
    out.extend_from_slice(&stamp.wall_ns.to_le_bytes());
    out.extend_from_slice(&stamp.monotonic_ns.to_le_bytes());
}

fn take_stamp(input: &mut In<'_>) -> Result<Stamp, Fault> {
    let mut w = [0u8; 8];
    w.copy_from_slice(input.take(8)?);
    let mut m = [0u8; 8];
    m.copy_from_slice(input.take(8)?);
    Ok(Stamp {
        wall_ns: u64::from_le_bytes(w),
        monotonic_ns: u64::from_le_bytes(m),
    })
}

fn put_trigger(out: &mut Vec<u8>, trigger: &Trigger) {
    match trigger {
        Trigger::Startup => out.push(0),
        Trigger::Record(seq) => {
            out.push(1);
            put_varint(out, seq.0);
        }
        Trigger::Timer { deadline_mono_ns } => {
            out.push(2);
            put_varint(out, *deadline_mono_ns);
        }
        Trigger::DiskCheck => out.push(3),
        Trigger::Shutdown => out.push(4),
    }
}

fn take_trigger(input: &mut In<'_>) -> Result<Trigger, Fault> {
    match input.byte()? {
        0 => Ok(Trigger::Startup),
        1 => Ok(Trigger::Record(Seq(input.varint()?))),
        2 => Ok(Trigger::Timer {
            deadline_mono_ns: input.varint()?,
        }),
        3 => Ok(Trigger::DiskCheck),
        4 => Ok(Trigger::Shutdown),
        other => Err(Fault::Tag(other)),
    }
}

fn put_authority(out: &mut Vec<u8>, auth: &IssuedAuthority) {
    put_string(out, &auth.route);
    put_string(out, &auth.account);
    put_string(out, &auth.operation);
    put_varint(out, auth.max_cash_effect_micros);
    put_string(out, &auth.allowance_key);
    put_varint(out, auth.allowance_cost);
    out.push(if auth.read_only_enforced { 1 } else { 0 });
}

fn take_authority(input: &mut In<'_>) -> Result<IssuedAuthority, Fault> {
    let route = input.string()?;
    let account = input.string()?;
    let operation = input.string()?;
    let max_cash_effect_micros = input.varint()?;
    let allowance_key = input.string()?;
    let allowance_cost = input.varint()?;
    let read_only_enforced = match input.byte()? {
        0 => false,
        1 => true,
        other => return Err(Fault::Tag(other)),
    };
    Ok(IssuedAuthority {
        route,
        account,
        operation,
        max_cash_effect_micros,
        allowance_key,
        allowance_cost,
        read_only_enforced,
    })
}

fn put_trace_reply(out: &mut Vec<u8>, reply: &TraceReply) {
    match reply {
        TraceReply::Empty => out.push(0),
        TraceReply::Bool(b) => {
            out.push(1);
            out.push(if *b { 1 } else { 0 });
        }
        TraceReply::Count(n) => {
            out.push(2);
            put_varint(out, *n);
        }
        TraceReply::Text(s) => {
            out.push(3);
            put_string(out, s);
        }
        TraceReply::Digest(d) => {
            out.push(4);
            out.extend_from_slice(&d.0);
        }
        TraceReply::List(items) => {
            out.push(5);
            put_string_list(out, items);
        }
    }
}

fn take_trace_reply(input: &mut In<'_>) -> Result<TraceReply, Fault> {
    match input.byte()? {
        0 => Ok(TraceReply::Empty),
        1 => match input.byte()? {
            0 => Ok(TraceReply::Bool(false)),
            1 => Ok(TraceReply::Bool(true)),
            other => Err(Fault::Tag(other)),
        },
        2 => Ok(TraceReply::Count(input.varint()?)),
        3 => Ok(TraceReply::Text(input.string()?)),
        4 => Ok(TraceReply::Digest(input.digest()?)),
        5 => Ok(TraceReply::List(take_string_list(input)?)),
        other => Err(Fault::Tag(other)),
    }
}

fn put_intent(out: &mut Vec<u8>, intent: &ActIntent) {
    match intent {
        ActIntent::OpenStream {
            entry_id,
            origin,
            channel,
            endpoint,
        } => {
            out.push(0);
            put_string(out, entry_id);
            put_string(out, origin);
            put_string(out, channel);
            put_string(out, endpoint);
        }
        ActIntent::Subscribe { entry_id, subjects } => {
            out.push(1);
            put_string(out, entry_id);
            put_string_list(out, subjects);
        }
        ActIntent::Unsubscribe { entry_id, subjects } => {
            out.push(2);
            put_string(out, entry_id);
            put_string_list(out, subjects);
        }
        ActIntent::RotateDepthSlot {
            entry_id,
            slot,
            cancel_subject,
            request_subject,
        } => {
            out.push(3);
            put_string(out, entry_id);
            put_varint(out, *slot);
            put_opt_string(out, cancel_subject);
            put_string(out, request_subject);
        }
        ActIntent::PagedRead {
            entry_id,
            target,
            cursor,
        } => {
            out.push(4);
            put_string(out, entry_id);
            put_string(out, target);
            put_opt_string(out, cursor);
        }
        ActIntent::FetchDocument { entry_id, target } => {
            out.push(5);
            put_string(out, entry_id);
            put_string(out, target);
        }
        ActIntent::NtpSync { entry_id, peer } => {
            out.push(6);
            put_string(out, entry_id);
            put_string(out, peer);
        }
        ActIntent::CloseStream { entry_id, reason } => {
            out.push(7);
            put_string(out, entry_id);
            put_string(out, reason);
        }
        ActIntent::StopDesk { reason } => {
            out.push(8);
            put_string(out, reason);
        }
    }
}

fn take_intent(input: &mut In<'_>) -> Result<ActIntent, Fault> {
    match input.byte()? {
        0 => Ok(ActIntent::OpenStream {
            entry_id: input.string()?,
            origin: input.string()?,
            channel: input.string()?,
            endpoint: input.string()?,
        }),
        1 => Ok(ActIntent::Subscribe {
            entry_id: input.string()?,
            subjects: take_string_list(input)?,
        }),
        2 => Ok(ActIntent::Unsubscribe {
            entry_id: input.string()?,
            subjects: take_string_list(input)?,
        }),
        3 => Ok(ActIntent::RotateDepthSlot {
            entry_id: input.string()?,
            slot: input.varint()?,
            cancel_subject: take_opt_string(input)?,
            request_subject: input.string()?,
        }),
        4 => Ok(ActIntent::PagedRead {
            entry_id: input.string()?,
            target: input.string()?,
            cursor: take_opt_string(input)?,
        }),
        5 => Ok(ActIntent::FetchDocument {
            entry_id: input.string()?,
            target: input.string()?,
        }),
        6 => Ok(ActIntent::NtpSync {
            entry_id: input.string()?,
            peer: input.string()?,
        }),
        7 => Ok(ActIntent::CloseStream {
            entry_id: input.string()?,
            reason: input.string()?,
        }),
        8 => Ok(ActIntent::StopDesk {
            reason: input.string()?,
        }),
        other => Err(Fault::Tag(other)),
    }
}
