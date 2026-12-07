//! Canonical `rows/` loader and `dataset::evaluator::RawRecordEvaluator` implementation.
//!
//! Loads verified `rows/world.json` and `rows/establishes.json`, hashes their canonical bytes for
//! evaluator-version pinning, exposes exact sourced fee schedules (`exact::funding::FeeSchedule`)
//! without venue enums, and decodes recorded tape frames through `rust/codec` closed-domain
//! decoders into typed `dataset::evaluator::EstablishedAssertion`s with derived `AssertionForce`
//! (`authority == target_mechanism_writer`) and positive Rule 5.3(n)(vii) `pmus.rfq.live` lineage.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use codec::{coinbase_ws_advanced, kalshi_ws_v2, pmus_ws_retail};
use dataset::clock::{ClockDomain, Instant, TimePrecision};
use dataset::evaluator::{AssertionContent, EstablishedAssertion, ProvenanceStratum, RawRecordEvaluator};
use dataset::objects::{AnswerValue, OccurrenceId, SubjectId};
use dataset::rat::ExactRat;
use dataset::DatasetError;
use exact::amount::{Quantum, Rounding};
use exact::funding::FeeSchedule;
use exact::num::{PosMag, Q};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest, Opened, Record, Run, Seq, What};

use crate::engine::ledger::parse_decimal_q;

/// Loaded canonical `rows/` specification bound to its exact SHA-256 digests.
#[derive(Clone)]
pub struct CanonicalRows {
    pub establishes_sha256: Digest,
    pub world_sha256: Digest,
    pub version_digest: Digest,
    pub establishes_row_count: usize,
    pub world_provision_count: usize,
    pub world_protocol_count: usize,
    pub fee_schedules: BTreeMap<String, FeeSchedule>,
}

impl CanonicalRows {
    /// Load and cryptographically pin `rows/establishes.json` and `rows/world.json`.
    pub fn load_from_dir(rows_dir: &Path) -> Result<Self, String> {
        let est_path = rows_dir.join("establishes.json");
        let world_path = rows_dir.join("world.json");
        let est_bytes = fs::read(&est_path)
            .map_err(|err| format!("read {}: {err}", est_path.display()))?;
        let world_bytes = fs::read(&world_path)
            .map_err(|err| format!("read {}: {err}", world_path.display()))?;

        let est_sha = sha256_32(&est_bytes);
        let world_sha = sha256_32(&world_bytes);

        let est_json: Value = serde_json::from_slice(&est_bytes)
            .map_err(|err| format!("parse {}: {err}", est_path.display()))?;
        let world_json: Value = serde_json::from_slice(&world_bytes)
            .map_err(|err| format!("parse {}: {err}", world_path.display()))?;

        let establishes_row_count = est_json
            .get("rows")
            .and_then(Value::as_array)
            .map(Vec::len)
            .ok_or_else(|| "rows/establishes.json missing `rows` array".to_owned())?;
        let world_provision_count = world_json
            .get("provisions")
            .and_then(Value::as_array)
            .map(Vec::len)
            .ok_or_else(|| "rows/world.json missing `provisions` array".to_owned())?;
        let world_protocol_count = world_json
            .get("protocols")
            .and_then(Value::as_array)
            .map(Vec::len)
            .ok_or_else(|| "rows/world.json missing `protocols` array".to_owned())?;

        let mut h = Sha256::new();
        h.update(b"semarb/canonical_rows/v1\0");
        h.update(est_sha.0);
        h.update(world_sha.0);
        let mut version_digest = [0u8; 32];
        version_digest.copy_from_slice(&h.finalize());

        let fee_schedules = build_sourced_fee_schedules()?;

        Ok(Self {
            establishes_sha256: est_sha,
            world_sha256: world_sha,
            version_digest: Digest(version_digest),
            establishes_row_count,
            world_provision_count,
            world_protocol_count,
            fee_schedules,
        })
    }

    pub fn fee_schedule(&self, rule_name: &str, multiplier: &Q) -> Result<FeeSchedule, String> {
        let q_cent = Quantum::unit_fraction(PosMag::from_u64(100).expect("100 > 0"));
        let q_centicent = Quantum::unit_fraction(PosMag::from_u64(10_000).expect("10000 > 0"));
        match rule_name {
            "kalshi_taker" => Ok(FeeSchedule::QuadraticRoundUp {
                coeff: parse_decimal_q("0.07")?.mul(multiplier),
                quantum: q_centicent,
            }),
            "kalshi_maker" => {
                if multiplier.is_zero() {
                    Ok(FeeSchedule::Zero)
                } else {
                    Ok(FeeSchedule::QuadraticRoundUp {
                        coeff: parse_decimal_q("0.0175")?.mul(multiplier),
                        quantum: q_centicent,
                    })
                }
            }
            "kalshi_kxmve_rfq_quoter" => Ok(FeeSchedule::TwoPassQuadraticRoundUp {
                pass0_coeff: parse_decimal_q("0.07")?,
                pass1_coeff: parse_decimal_q("0.035")?,
                quantum: q_centicent,
            }),
            "pmus_straight_maker" => Ok(FeeSchedule::Zero),
            "pmus_straight_taker" => Ok(FeeSchedule::QuadraticCappedBankers {
                coeff: parse_decimal_q("0.0695")?,
                quantum: q_cent,
            }),
            "pmus_straight_taker_net_rebated" => Ok(FeeSchedule::QuadraticCappedBankers {
                coeff: parse_decimal_q("0.02085")?,
                quantum: q_cent,
            }),
            "pmus_combo_maker" => Ok(FeeSchedule::QuadraticCappedBankers {
                coeff: parse_decimal_q("0.03")?,
                quantum: q_cent,
            }),
            "pmus_combo_taker" => Ok(FeeSchedule::ComboTakerCappedBankers {
                linear_coeff: parse_decimal_q("0.0695")?,
                quartic_coeff: parse_decimal_q("0.06")?,
                quantum: q_cent,
            }),
            "forecastex_flat" => Ok(FeeSchedule::LinearPerContract {
                rate: parse_decimal_q("0.01")?,
                mode: Rounding::Up,
                quantum: q_cent,
            }),
            "cme_ec_flat" => Ok(FeeSchedule::LinearPerContract {
                rate: parse_decimal_q("0.02")?,
                mode: Rounding::Up,
                quantum: q_cent,
            }),
            other => self
                .fee_schedules
                .get(other)
                .cloned()
                .ok_or_else(|| format!("unknown fee schedule {other:?}")),
        }
    }
}

fn build_sourced_fee_schedules() -> Result<BTreeMap<String, FeeSchedule>, String> {
    let q_cent = Quantum::unit_fraction(PosMag::from_u64(100).expect("100 > 0"));
    let q_centicent = Quantum::unit_fraction(PosMag::from_u64(10_000).expect("10000 > 0"));
    let mut m = BTreeMap::new();
    m.insert("zero".to_owned(), FeeSchedule::Zero);
    m.insert(
        "kalshi_taker".to_owned(),
        FeeSchedule::QuadraticRoundUp {
            coeff: parse_decimal_q("0.07")?,
            quantum: q_centicent.clone(),
        },
    );
    m.insert(
        "kalshi_maker".to_owned(),
        FeeSchedule::QuadraticRoundUp {
            coeff: parse_decimal_q("0.0175")?,
            quantum: q_centicent.clone(),
        },
    );
    m.insert(
        "kalshi_kxmve_rfq_quoter".to_owned(),
        FeeSchedule::TwoPassQuadraticRoundUp {
            pass0_coeff: parse_decimal_q("0.07")?,
            pass1_coeff: parse_decimal_q("0.035")?,
            quantum: q_centicent,
        },
    );
    m.insert("pmus_straight_maker".to_owned(), FeeSchedule::Zero);
    m.insert(
        "pmus_straight_taker".to_owned(),
        FeeSchedule::QuadraticCappedBankers {
            coeff: parse_decimal_q("0.0695")?,
            quantum: q_cent.clone(),
        },
    );
    m.insert(
        "pmus_combo_maker".to_owned(),
        FeeSchedule::QuadraticCappedBankers {
            coeff: parse_decimal_q("0.03")?,
            quantum: q_cent.clone(),
        },
    );
    m.insert(
        "pmus_combo_taker".to_owned(),
        FeeSchedule::ComboTakerCappedBankers {
            linear_coeff: parse_decimal_q("0.0695")?,
            quartic_coeff: parse_decimal_q("0.06")?,
            quantum: q_cent.clone(),
        },
    );
    m.insert(
        "forecastex_flat".to_owned(),
        FeeSchedule::LinearPerContract {
            rate: parse_decimal_q("0.01")?,
            mode: Rounding::Up,
            quantum: q_cent.clone(),
        },
    );
    m.insert(
        "cme_ec_flat".to_owned(),
        FeeSchedule::LinearPerContract {
            rate: parse_decimal_q("0.02")?,
            mode: Rounding::Up,
            quantum: q_cent,
        },
    );
    Ok(m)
}

fn sha256_32(bytes: &[u8]) -> Digest {
    Digest::of(bytes)
}

/// Canonical `RawRecordEvaluator` decoding tape records via `rust/codec` closed-domain decoders
/// under the pinned `CanonicalRows` contract.
pub struct EstablishesEvaluator {
    rows: CanonicalRows,
}

impl EstablishesEvaluator {
    pub fn new(rows: CanonicalRows) -> Self {
        Self { rows }
    }

    pub fn rows(&self) -> &CanonicalRows {
        &self.rows
    }
}

pub fn parse_exact_rat_dec(s: &str) -> Option<ExactRat> {
    let t = s.trim();
    if t.is_empty() {
        return None;
    }
    let (neg, rest) = match t.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, t),
    };
    let (int_p, frac_p) = match rest.split_once('.') {
        Some((i, f)) => (i, f),
        None => (rest, ""),
    };
    if int_p.is_empty() && frac_p.is_empty() {
        return None;
    }
    let combined = format!("{int_p}{frac_p}");
    let mag: i128 = match combined.parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let frac_u32 = match u32::try_from(frac_p.len()) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let den: i128 = 10i128.checked_pow(frac_u32)?;
    let num = if neg { -mag } else { mag };
    if den <= 0 {
        return None;
    }
    Some(ExactRat::new(num, den).expect("den > 0"))
}

fn value_as_rat(v: &Value) -> Option<ExactRat> {
    match v {
        Value::String(s) => parse_exact_rat_dec(s),
        Value::Number(n) => parse_exact_rat_dec(&n.to_string()),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => None,
    }
}

fn instant_utc_ns(ns: u64) -> Instant {
    Instant {
        domain: ClockDomain::HostWallUtc {
            host: "desk".to_owned(),
        },
        value_ns: i128::from(ns),
        precision: TimePrecision::Nanoseconds,
    }
}

fn occ(authority: &str, key: String) -> OccurrenceId {
    OccurrenceId {
        authority: authority.to_owned(),
        occurrence_key: key,
    }
}

impl RawRecordEvaluator for EstablishesEvaluator {
    fn version_digest(&self) -> Digest {
        self.rows.version_digest
    }

    fn evaluate_record(
        &self,
        record: &Record,
        _run: Option<&Run>,
        stream: Option<&Opened>,
        _cut_after_record: Cut,
    ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
        let What::Received { frame, .. } = &record.what else {
            return Ok(Vec::new());
        };
        let Some(opened) = stream else {
            return Ok(Vec::new());
        };

        let ch = opened.channel.as_str();
        let bytes = frame.bytes.as_slice();
        let receipt_inst = instant_utc_ns(record.at.wall_ns);

        if ch.contains("kalshi") && ch.contains("ws") {
            let Ok(proj) = kalshi_ws_v2::decode(bytes) else {
                return Ok(Vec::new());
            };
            let Ok(val) = serde_json::from_slice::<Value>(bytes) else {
                return Ok(Vec::new());
            };
            return Ok(assertions_from_kalshi_ws(
                record.seq.0,
                receipt_inst,
                &proj,
                &val,
                &opened.origin,
            ));
        }

        if ch.contains("pmus") && ch.contains("ws") {
            let Ok(proj) = pmus_ws_retail::decode(bytes) else {
                return Ok(Vec::new());
            };
            let Ok(val) = serde_json::from_slice::<Value>(bytes) else {
                return Ok(Vec::new());
            };
            return Ok(assertions_from_pmus_ws(
                record.seq.0,
                receipt_inst,
                &proj,
                &val,
                &opened.origin,
            ));
        }

        if ch.contains("coinbase") && ch.contains("ws") {
            let Ok(proj) = coinbase_ws_advanced::decode(bytes) else {
                return Ok(Vec::new());
            };
            let Ok(val) = serde_json::from_slice::<Value>(bytes) else {
                return Ok(Vec::new());
            };
            return Ok(assertions_from_coinbase_ws(
                record.seq.0,
                receipt_inst,
                &proj,
                &val,
                &opened.origin,
            ));
        }

        Ok(Vec::new())
    }
}

fn assertions_from_kalshi_ws(
    seq: u64,
    at: Instant,
    proj: &kalshi_ws_v2::Projection,
    val: &Value,
    origin: &str,
) -> Vec<EstablishedAssertion> {
    let mut out = Vec::new();
    let msg = match val.get("msg") {
        Some(m) => m,
        None => val,
    };
    match &proj.kind {
        kalshi_ws_v2::MessageKind::Trade { trade_id } => {
            let Some(ticker) = msg.get("market_ticker").and_then(Value::as_str) else {
                return out;
            };
            let px = msg
                .get("yes_price_dollars")
                .and_then(value_as_rat)
                .or_else(|| {
                    msg.get("yes_price")
                        .and_then(Value::as_i64)
                        .map(|c| ExactRat::new(i128::from(c), 100).expect("100 > 0"))
                });
            let sz = msg
                .get("count_fp")
                .and_then(value_as_rat)
                .or_else(|| msg.get("count").and_then(value_as_rat));
            let side = msg
                .get("taker_side")
                .and_then(Value::as_str)
                .map(str::to_owned);
            let occ_key = match trade_id {
                Some(tid) => tid.clone(),
                None => format!("kalshi:trade:{seq}"),
            };
            if !ticker.is_empty() {
                if let (Some(price), Some(size)) = (px, sz) {
                    out.push(EstablishedAssertion {
                        record_seq: Seq(seq),
                        available_at: Seq(seq + 1),
                        row_id: "kalshi.ws.trade".to_owned(),
                        content: AssertionContent::TradePrint {
                            price,
                            size,
                            aggressor_side: side,
                        },
                        occurrence_id: Some(occ(origin, occ_key)),
                        revision_key: None,
                        permitted_source_instant: Some(at),
                        authority: origin.to_owned(),
                        target_mechanism_writer: origin.to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec!["public.market_data".to_owned()],
                        subject: SubjectId::new("kalshi.market", ticker),
                        arrival: None,
                        releases_condition: None,
                    });
                }
            }
        }
        kalshi_ws_v2::MessageKind::MarketLifecycleV2 { event_type } => {
            if matches!(event_type, kalshi_ws_v2::LifecycleEventType::Determined) {
                let Some(ticker) = msg.get("market_ticker").and_then(Value::as_str) else {
                    return out;
                };
                let payout = match msg.get("result").and_then(Value::as_str) {
                    Some("yes") => Some(ExactRat::from_int(1)),
                    Some("no") => Some(ExactRat::from_int(0)),
                    Some(_) | None => None,
                };
                if !ticker.is_empty() {
                    if let Some(p) = payout {
                        out.push(EstablishedAssertion {
                            record_seq: Seq(seq),
                            available_at: Seq(seq + 1),
                            row_id: "kalshi.ws.lifecycle.determined".to_owned(),
                            content: AssertionContent::Settlement {
                                method: "kalshi_lifecycle_v2".to_owned(),
                                is_preliminary: Some(false),
                                payout: p,
                                unit: "USD".to_owned(),
                            },
                            occurrence_id: Some(occ(origin, format!("kalshi:det:{seq}"))),
                            revision_key: Some(ticker.to_owned()),
                            permitted_source_instant: Some(at),
                            authority: origin.to_owned(),
                            target_mechanism_writer: origin.to_owned(),
                            stratum: ProvenanceStratum::RecordObs,
                            lineage: vec!["public.market_data".to_owned()],
                            subject: SubjectId::new("kalshi.market", ticker),
                            arrival: None,
                            releases_condition: None,
                        });
                    }
                }
            }
        }
        kalshi_ws_v2::MessageKind::CfBenchmarksValue { index_id }
        | kalshi_ws_v2::MessageKind::CfBenchmarksValue5Hz { index_id } => {
            if !index_id.is_empty() {
                if let Some(v) = msg.get("value").and_then(value_as_rat) {
                    out.push(EstablishedAssertion {
                        record_seq: Seq(seq),
                        available_at: Seq(seq + 1),
                        row_id: "kalshi.ws.cfbenchmarks_value".to_owned(),
                        content: AssertionContent::Scalar(AnswerValue::GradedRational {
                            value: v,
                            unit: "USD".to_owned(),
                        }),
                        occurrence_id: Some(occ(origin, format!("cfb:{seq}"))),
                        revision_key: None,
                        permitted_source_instant: Some(at),
                        authority: origin.to_owned(),
                        // Relayed via Kalshi WS; constitutive writer is `cfbenchmarks`, so derived
                        // `force()` is Reportive!
                        target_mechanism_writer: "cfbenchmarks".to_owned(),
                        stratum: ProvenanceStratum::RecordObs,
                        lineage: vec!["publisher.reference".to_owned()],
                        subject: SubjectId::new("cfbenchmarks.index", index_id),
                        arrival: None,
                        releases_condition: None,
                    });
                }
            }
        }
        kalshi_ws_v2::MessageKind::Subscribed { .. }
        | kalshi_ws_v2::MessageKind::Unsubscribed { .. }
        | kalshi_ws_v2::MessageKind::Ok { .. }
        | kalshi_ws_v2::MessageKind::ListSubscriptions { .. }
        | kalshi_ws_v2::MessageKind::Error { .. }
        | kalshi_ws_v2::MessageKind::OrderbookSnapshot { .. }
        | kalshi_ws_v2::MessageKind::OrderbookDelta { .. }
        | kalshi_ws_v2::MessageKind::Ticker
        | kalshi_ws_v2::MessageKind::MultivariateMarketLifecycle { .. }
        | kalshi_ws_v2::MessageKind::CoverMarketLifecycle { .. }
        | kalshi_ws_v2::MessageKind::EventLifecycle
        | kalshi_ws_v2::MessageKind::MilestoneUpdated { .. }
        | kalshi_ws_v2::MessageKind::RfqCreated { .. }
        | kalshi_ws_v2::MessageKind::RfqDeleted { .. }
        | kalshi_ws_v2::MessageKind::RfqBatchCreated { .. }
        | kalshi_ws_v2::MessageKind::RfqBatchDeleted { .. }
        | kalshi_ws_v2::MessageKind::QuoteCreated { .. }
        | kalshi_ws_v2::MessageKind::QuoteAccepted { .. }
        | kalshi_ws_v2::MessageKind::QuoteExecuted { .. }
        | kalshi_ws_v2::MessageKind::QuoteDeleted { .. }
        | kalshi_ws_v2::MessageKind::Fill { .. }
        | kalshi_ws_v2::MessageKind::UserOrder { .. }
        | kalshi_ws_v2::MessageKind::MarketPosition
        | kalshi_ws_v2::MessageKind::OrderGroupUpdates => {}
    }
    out
}

fn assertions_from_pmus_ws(
    seq: u64,
    at: Instant,
    proj: &pmus_ws_retail::Projection,
    val: &Value,
    origin: &str,
) -> Vec<EstablishedAssertion> {
    let mut out = Vec::new();
    match &proj.kind {
        pmus_ws_retail::MessageKind::Trade {
            trade_id,
            market_slug,
        } => {
            let trade = match val.get("trade") {
                Some(t) => t,
                None => val,
            };
            let px = trade
                .get("price")
                .and_then(|p| p.get("value").or(Some(p)))
                .and_then(value_as_rat);
            let sz = trade.get("quantity").and_then(value_as_rat);
            let side = trade
                .get("aggressorSide")
                .or_else(|| trade.get("side"))
                .and_then(Value::as_str)
                .map(str::to_owned);
            let occ_key = match trade_id {
                Some(tid) => tid.clone(),
                None => format!("pmus:trade:{seq}"),
            };
            if let (Some(price), Some(size)) = (px, sz) {
                out.push(EstablishedAssertion {
                    record_seq: Seq(seq),
                    available_at: Seq(seq + 1),
                    row_id: "pmus.ws.trade".to_owned(),
                    content: AssertionContent::TradePrint {
                        price,
                        size,
                        aggressor_side: side,
                    },
                    occurrence_id: Some(occ(origin, occ_key)),
                    revision_key: None,
                    permitted_source_instant: Some(at),
                    authority: origin.to_owned(),
                    target_mechanism_writer: origin.to_owned(),
                    stratum: ProvenanceStratum::RecordObs,
                    lineage: vec!["public.market_data".to_owned()],
                    subject: SubjectId::new("pmus.market", market_slug),
                    arrival: None,
                    releases_condition: None,
                });
            }
        }
        pmus_ws_retail::MessageKind::RfqEvent(rfq_ev) => match rfq_ev {
            pmus_ws_retail::RfqVariant::RfqCreated { rfq_id, .. } => {
                // Barred under Rule 5.3(n)(vii) until closed/printed/expired!
                out.push(EstablishedAssertion {
                    record_seq: Seq(seq),
                    available_at: Seq(seq + 1),
                    row_id: "pmus.ws.rfq.created".to_owned(),
                    content: AssertionContent::Trigger {
                        trigger_kind: "pmus_rfq_created".to_owned(),
                        payload_digest: Digest([0u8; 32]),
                    },
                    occurrence_id: Some(occ(origin, format!("pmus:rfq:{rfq_id}"))),
                    revision_key: Some(rfq_id.clone()),
                    permitted_source_instant: Some(at),
                    authority: origin.to_owned(),
                    target_mechanism_writer: origin.to_owned(),
                    stratum: ProvenanceStratum::RecordObs,
                    lineage: vec!["pmus.rfq.live".to_owned()],
                    subject: SubjectId::new("pmus.rfq", rfq_id),
                    arrival: None,
                    releases_condition: None,
                });
            }
            pmus_ws_retail::RfqVariant::RfqClosed { rfq_id, .. } => {
                out.push(EstablishedAssertion {
                    record_seq: Seq(seq),
                    available_at: Seq(seq + 1),
                    row_id: "pmus.ws.rfq.closed".to_owned(),
                    content: AssertionContent::Trigger {
                        trigger_kind: "pmus_rfq_closed".to_owned(),
                        payload_digest: Digest([0u8; 32]),
                    },
                    occurrence_id: Some(occ(origin, format!("pmus:rfq_closed:{rfq_id}"))),
                    revision_key: Some(rfq_id.clone()),
                    permitted_source_instant: Some(at),
                    authority: origin.to_owned(),
                    target_mechanism_writer: origin.to_owned(),
                    stratum: ProvenanceStratum::RecordObs,
                    lineage: vec!["public.market_data".to_owned()],
                    subject: SubjectId::new("pmus.rfq", rfq_id),
                    arrival: None,
                    releases_condition: Some(format!("pmus.rfq.closed:{rfq_id}")),
                });
            }
            pmus_ws_retail::RfqVariant::RfqTrade { .. }
            | pmus_ws_retail::RfqVariant::QuoteCreated { .. }
            | pmus_ws_retail::RfqVariant::QuoteDeleted { .. }
            | pmus_ws_retail::RfqVariant::QuoteAccepted { .. }
            | pmus_ws_retail::RfqVariant::QuoteConfirmed { .. }
            | pmus_ws_retail::RfqVariant::QuoteExecuted { .. } => {}
        },
        pmus_ws_retail::MessageKind::Heartbeat
        | pmus_ws_retail::MessageKind::Error { .. }
        | pmus_ws_retail::MessageKind::MarketData { .. }
        | pmus_ws_retail::MessageKind::MarketDataLite { .. }
        | pmus_ws_retail::MessageKind::OrderSnapshot { .. }
        | pmus_ws_retail::MessageKind::OrderUpdate { .. }
        | pmus_ws_retail::MessageKind::PositionUpdate { .. }
        | pmus_ws_retail::MessageKind::AccountBalancesSnapshot
        | pmus_ws_retail::MessageKind::AccountBalancesUpdate => {}
    }
    out
}

fn assertions_from_coinbase_ws(
    seq: u64,
    at: Instant,
    proj: &coinbase_ws_advanced::Projection,
    val: &Value,
    origin: &str,
) -> Vec<EstablishedAssertion> {
    let mut out = Vec::new();
    if matches!(
        proj.kind,
        coinbase_ws_advanced::MessageKind::MarketTrades { .. }
    ) {
        if let Some(events) = val.get("events").and_then(Value::as_array) {
            for (ei, ev) in events.iter().enumerate() {
                if let Some(trades) = ev.get("trades").and_then(Value::as_array) {
                    for (ti, tr) in trades.iter().enumerate() {
                        let Some(pid) = tr.get("product_id").and_then(Value::as_str) else {
                            continue;
                        };
                        let px = tr.get("price").and_then(value_as_rat);
                        let sz = tr.get("size").and_then(value_as_rat);
                        let side = tr.get("side").and_then(Value::as_str).map(str::to_owned);
                        if !pid.is_empty() {
                            if let (Some(price), Some(size)) = (px, sz) {
                                out.push(EstablishedAssertion {
                                    record_seq: Seq(seq),
                                    available_at: Seq(seq + 1),
                                    row_id: "coinbase.ws.market_trade".to_owned(),
                                    content: AssertionContent::TradePrint {
                                        price,
                                        size,
                                        aggressor_side: side,
                                    },
                                    occurrence_id: Some(occ(
                                        origin,
                                        format!("cb:trade:{seq}:{ei}:{ti}"),
                                    )),
                                    revision_key: None,
                                    permitted_source_instant: Some(at.clone()),
                                    authority: origin.to_owned(),
                                    target_mechanism_writer: origin.to_owned(),
                                    stratum: ProvenanceStratum::RecordObs,
                                    lineage: vec!["public.market_data".to_owned()],
                                    subject: SubjectId::new("coinbase.product", pid),
                                    arrival: None,
                                    releases_condition: None,
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    out
}
