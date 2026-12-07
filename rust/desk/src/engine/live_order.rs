//! Audited live dispatch boundary (`MaySend` realized in Rust over `exact::{authority,funding,
//! certificate}` + `tape::receipt::Receipt::sync()` + `wire::{http1,sign}`).
//!
//! Structural invariants enforced on EVERY live or paper order:
//! 1. **Exact-core authorization (`exact::authority::check_live_dispatch_authorized`):**
//!    enforces Owen's recorded `Authority.Mandate`, hard `$20.00` cap, whole-bucket UTC window,
//!    attempt count, per-act notional, cumulative worst-case loss, active `StopInstruction`s,
//!    and PMUS Rule 5.3(n)(vii) barred lineage (`pmus.rfq.live`).
//! 2. **Exact-core prefix funding (`exact::funding::check_prefix_funded`):**
//!    checks exact rational free cash on the exact venue/shard account against worst-prefix outlay
//!    (including two-pass KXMVE fee reserve and capped-bankers partial-fill partition reserve).
//! 3. **Exact-core certificate (`exact::certificate`):**
//!    every order MUST carry EITHER a `CertifiedEstablished` floor OR a `RiskBudgetedEstablished`
//!    KL-ball enclosure verdict from `exact::certificate`.
//! 4. **Durable output-commit BEFORE wire bytes:**
//!    records the exact serialized `desk/order_intent` frame onto `tape::receipt::Receipt` and
//!    calls `receipt.sync()` BEFORE any live HTTP `POST` hits the TLS socket.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use exact::authority::{
    check_live_dispatch_authorized, ActScope, AuthorityVerdict, ClaimBasis, Mandate,
    MandateBounds, MandateUsage, StopInstruction, StopScope, UtcBucket,
};
use exact::certificate::CheckerVerdict;
use exact::funding::{check_prefix_funded, FeeSchedule, FundingStep, PrefixFundingVerdict, Side};
use exact::num::{Cmp, Q};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use tape::directory::{Next as TapeNext, Reader as TapeReader};
use tape::receipt::{Clock, Receipt};
use tape::record::{Frame, Stamp, What, Why};
use wire::auth::Header;
use wire::http1::{Connection as Http1Conn, Request as Http1Req, Response as Http1Resp};
use wire::sign::{KalshiSigner, PolymarketUsSigner};
use wire::tls::TrustStore;

use crate::engine::ledger::{
    format_decimal_q, format_decimal_q_lossy, format_decimal_q_trimmed, parse_decimal_q,
    DeskLedger, LotStatus,
};

pub const KALSHI_HOST: &str = "api.elections.kalshi.com";
pub const PMUS_HOST: &str = "api.polymarket.us";
pub const HARD_OVERNIGHT_EXPOSURE_CAP_USD: &str = "20.00";
pub const EXPECTED_PRINCIPAL: &str = "owen.principal";
/// Conservative host wall-clock uncertainty bucket (1 second) for whole-bucket mandate window checks.
pub const CLOCK_UNCERTAINTY_NS: u64 = 1_000_000_000;

static CLIENT_ORDER_SEQ: AtomicU64 = AtomicU64::new(1);

/// Generate a globally unique client order ID across restarts (`prefix-unix_ns-pid-seq`).
pub fn next_client_order_id(prefix: &str) -> String {
    let seq = CLIENT_ORDER_SEQ.fetch_add(1, Ordering::Relaxed);
    format!("{prefix}-{}-{}-{seq}", now_unix_ns(), std::process::id())
}

/// Deterministic 64-bit domain-separated key hash for mapping string IDs into `exact::authority`
/// `u64` identifiers without strings inside `#![no_std]` `exact`.
pub fn key_id(domain: &str, value: &str) -> u64 {
    let mut h = Sha256::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(value.as_bytes());
    let d = h.finalize();
    u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]])
}

pub fn now_unix_ns() -> u64 {
    let d = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock after Unix epoch");
    u64::try_from(d.as_nanos()).expect("unix nanoseconds fit in u64 until year 2554")
}

pub fn now_unix_ms() -> u64 {
    now_unix_ns() / 1_000_000
}

/// Parse an ISO-8601 UTC timestamp (`"2026-12-07T06:00:00Z"`) into Unix nanoseconds without external
/// date crates (exact Howard Hinnant civil-from-days algorithm).
pub fn parse_rfc3339_utc_ns(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    let stripped = s
        .strip_suffix('Z')
        .or_else(|| s.strip_suffix("+00:00"))
        .ok_or_else(|| format!("UTC timestamp must end in Z or +00:00: {raw:?}"))?;
    let (date_s, time_s) = stripped
        .split_once('T')
        .ok_or_else(|| format!("missing 'T' in UTC timestamp {raw:?}"))?;
    let mut dparts = date_s.split('-');
    let year: i64 = dparts
        .next()
        .ok_or_else(|| format!("missing year in {raw:?}"))?
        .parse()
        .map_err(|e| format!("bad year in {raw:?}: {e}"))?;
    let month: u32 = dparts
        .next()
        .ok_or_else(|| format!("missing month in {raw:?}"))?
        .parse()
        .map_err(|e| format!("bad month in {raw:?}: {e}"))?;
    let day: u32 = dparts
        .next()
        .ok_or_else(|| format!("missing day in {raw:?}"))?
        .parse()
        .map_err(|e| format!("bad day in {raw:?}: {e}"))?;
    if !(1..=12).contains(&month) || !(1..=31).contains(&day) {
        return Err(format!("out-of-range calendar date in {raw:?}"));
    }

    let (hms_s, frac_s) = match time_s.split_once('.') {
        Some((a, b)) => (a, b),
        None => (time_s, ""),
    };
    let mut tparts = hms_s.split(':');
    let hour: u64 = tparts
        .next()
        .ok_or_else(|| format!("missing hour in {raw:?}"))?
        .parse()
        .map_err(|e| format!("bad hour: {e}"))?;
    let minute: u64 = tparts
        .next()
        .ok_or_else(|| format!("missing minute in {raw:?}"))?
        .parse()
        .map_err(|e| format!("bad minute: {e}"))?;
    let second: u64 = tparts
        .next()
        .ok_or_else(|| format!("missing second in {raw:?}"))?
        .parse()
        .map_err(|e| format!("bad second: {e}"))?;
    if hour >= 24 || minute >= 60 || second >= 60 {
        return Err(format!("out-of-range time in {raw:?}"));
    }

    let subsec_ns: u64 = if frac_s.is_empty() {
        0
    } else {
        let mut padded = frac_s.chars().take(9).collect::<String>();
        while padded.len() < 9 {
            padded.push('0');
        }
        padded
            .parse::<u64>()
            .map_err(|e| format!("bad fractional seconds in {raw:?}: {e}"))?
    };

    // Days since 1970-01-01 (Howard Hinnant algorithm).
    let y = if month <= 2 { year - 1 } else { year };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = u64::try_from(y - era * 400).map_err(|_| "negative yoe")?;
    let m_u64 = u64::from(month);
    let d_u64 = u64::from(day);
    let m_adj = if m_u64 > 2 { m_u64 - 3 } else { m_u64 + 9 };
    let doy = (153 * m_adj + 2) / 5 + d_u64 - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days_since_epoch = era * 146_097 + i64::try_from(doe).map_err(|_| "doe overflow")? - 719_468;
    if days_since_epoch < 0 {
        return Err(format!("timestamp precedes Unix epoch: {raw:?}"));
    }
    let days_u64 = u64::try_from(days_since_epoch).map_err(|_| "days negative")?;
    let secs = days_u64 * 86_400 + hour * 3_600 + minute * 60 + second;
    secs.checked_mul(1_000_000_000)
        .and_then(|ns| ns.checked_add(subsec_ns))
        .ok_or_else(|| format!("timestamp ns overflow: {raw:?}"))
}

/// JSON representation of Owen's issued `Authority.Mandate` (1:1 with `audit_prelive_gate.py`).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MandateJson {
    pub mandate_id: String,
    pub issuer: String,
    pub issued_at_cut: u64,
    pub covered_routes: Vec<CoveredRouteJson>,
    pub bounds: MandateBoundsJson,
    #[serde(default)]
    pub active_stops: Vec<StopJson>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CoveredRouteJson {
    pub account_key: String,
    pub route_key: String,
    pub protocol: String,
    pub step: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MandateBoundsJson {
    pub max_loss: String,
    pub max_notional_per_act: String,
    pub max_attempts: u64,
    pub valid_from_utc: String,
    pub valid_until_utc: String,
    pub admits_risk_budgeted: bool,
    pub risk_budget_limit: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StopJson {
    pub stop_id: String,
    pub issuer: String,
    pub issued_at_cut: u64,
    pub scope: String,
}

/// Compiled runtime authority state ready for `exact::authority::check_live_dispatch_authorized`.
#[derive(Clone)]
pub struct AuthorityGate {
    pub principal_id: u64,
    pub mandates: Vec<Mandate>,
    pub stops: Vec<StopInstruction>,
    pub usages: BTreeMap<u64, MandateUsage>,
    pub hard_cap_max_loss: Q,
    pub mandate_id_map: BTreeMap<u64, String>,
}

impl AuthorityGate {
    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        Self::load_from_file_for_principal(path, EXPECTED_PRINCIPAL)
    }

    pub fn load_from_file_for_principal(
        path: &Path,
        expected_principal: &str,
    ) -> Result<Self, String> {
        let raw = fs::read_to_string(path)
            .map_err(|err| format!("read mandate {}: {err}", path.display()))?;
        let parsed: MandateJson = serde_json::from_str(&raw)
            .map_err(|err| format!("parse mandate {}: {err}", path.display()))?;
        Self::from_json(expected_principal, &parsed)
    }

    /// Construct an `AuthorityGate` pinning `principal_id` independently from `expected_principal`
    /// (NEVER trusting `mj.issuer` as the expected principal!).
    pub fn from_json(expected_principal: &str, mj: &MandateJson) -> Result<Self, String> {
        let principal_id = key_id("party", expected_principal);
        let issuer_id = key_id("party", &mj.issuer);
        let mandate_num = key_id("mandate", &mj.mandate_id);
        let max_loss = parse_decimal_q(&mj.bounds.max_loss)?;
        let max_notional_per_act = parse_decimal_q(&mj.bounds.max_notional_per_act)?;
        let risk_budget_limit = parse_decimal_q(&mj.bounds.risk_budget_limit)?;
        let valid_from_ns = parse_rfc3339_utc_ns(&mj.bounds.valid_from_utc)?;
        let valid_until_ns = parse_rfc3339_utc_ns(&mj.bounds.valid_until_utc)?;

        let mut covered_acts = Vec::with_capacity(mj.covered_routes.len());
        for r in &mj.covered_routes {
            covered_acts.push(ActScope::OrderOnRoute {
                account_id: key_id("account", &r.account_key),
                route_id: key_id("route", &r.route_key),
                protocol_id: key_id("protocol", &r.protocol),
                step_id: key_id("step", &r.step),
            });
        }

        let mandate = Mandate {
            mandate_id: mandate_num,
            issuer_id,
            issued_at_cut: mj.issued_at_cut,
            covered_acts,
            bounds: MandateBounds {
                max_loss,
                max_notional_per_act,
                max_attempts: mj.bounds.max_attempts,
                valid_from: UtcBucket {
                    ticks_ns: valid_from_ns,
                    step_ns: 1,
                },
                valid_until: UtcBucket {
                    ticks_ns: valid_until_ns,
                    step_ns: 1,
                },
                admits_risk_budgeted: mj.bounds.admits_risk_budgeted,
                risk_budget_limit,
            },
        };

        let mut stops = Vec::with_capacity(mj.active_stops.len());
        for s in &mj.active_stops {
            let scope = if s.scope == "allAccounts" {
                StopScope::AllAccounts
            } else {
                StopScope::Account {
                    account_id: key_id("account", &s.scope),
                }
            };
            stops.push(StopInstruction {
                stop_id: key_id("stop", &s.stop_id),
                issuer_id: key_id("party", &s.issuer),
                issued_at_cut: s.issued_at_cut,
                scope,
            });
        }

        let mut mandate_id_map = BTreeMap::new();
        mandate_id_map.insert(mandate_num, mj.mandate_id.clone());

        Ok(Self {
            principal_id,
            mandates: vec![mandate],
            stops,
            usages: BTreeMap::new(),
            hard_cap_max_loss: parse_decimal_q(HARD_OVERNIGHT_EXPOSURE_CAP_USD)?,
            mandate_id_map,
        })
    }

    pub fn issue_global_stop(&mut self, stop_label: &str, cut: u64) {
        self.stops.push(StopInstruction {
            stop_id: key_id("stop", stop_label),
            issuer_id: self.principal_id,
            issued_at_cut: cut,
            scope: StopScope::AllAccounts,
        });
    }

    /// Commit a durable global `StopInstruction` onto the tape (`receipt.sync()`) and activate it
    /// immediately in memory at its exact tape sequence cut so restarts can never clear it.
    pub fn issue_global_stop_on_tape(
        &mut self,
        receipt: &Receipt,
        clock: Clock,
        stop_label: &str,
        reason: &str,
    ) -> Result<u64, String> {
        let payload = serde_json::to_vec(&serde_json::json!({
            "stop_id": stop_label,
            "scope": "allAccounts",
            "reason": reason,
        }))
        .map_err(|e| format!("encode stop_instruction: {e}"))?;
        let seq = receipt
            .state("desk/stop_instruction", payload, clock())
            .map_err(|e| format!("write stop_instruction to tape: {e}"))?;
        receipt
            .sync()
            .map_err(|e| format!("sync stop_instruction: {e}"))?;
        self.issue_global_stop(stop_label, seq.0);
        Ok(seq.0)
    }

    /// Replay every marked `desk/order_intent`, `desk/order_ack`, `desk/order_rejected_definite`,
    /// `desk/order_terminal`, and `desk/stop_instruction` from an existing tape directory BEFORE
    /// dispatching so cumulative `$20.00` worst-case loss, attempt counts, stops, AND unresolved
    /// live sends survive crashes and restarts with zero amnesia!
    ///
    /// If ANY `live: true` intent lacks an ack/reject/terminal record on tape (e.g. crash mid-POST),
    /// automatically activates a global `StopInstruction("unresolved-restart-intent")` so NO new
    /// live orders can dispatch until reconciled against the venue!
    pub fn recover_from_tape(&mut self, tape_dir: &Path) -> Result<(u64, u64), String> {
        if !tape_dir.exists() {
            return Ok((0, 0));
        }
        let mut reader = TapeReader::open(tape_dir);
        let mut recovered_intents: u64 = 0;
        let mut recovered_stops: u64 = 0;
        let mut unresolved_live_coids: BTreeSet<String> = BTreeSet::new();
        let mut max_seq_seen: u64 = 0;
        loop {
            match reader
                .next_item()
                .map_err(|e| format!("tape recovery fault on {}: {e}", tape_dir.display()))?
            {
                TapeNext::Record(rec) => {
                    max_seq_seen = max_seq_seen.max(rec.seq.0);
                    match &rec.what {
                        What::Sent { stream, frame } => {
                            let is_intent = match reader.stream(*stream) {
                                Some(s) => s.channel == "desk/order_intent",
                                None => false,
                            };
                            if is_intent {
                                let val: serde_json::Value = serde_json::from_slice(&frame.bytes)
                                    .map_err(|e| format!("parse recovered desk/order_intent: {e}"))?;
                                let mid = val
                                    .get("mandate_id_hash")
                                    .and_then(serde_json::Value::as_u64)
                                    .ok_or_else(|| "recovered intent missing mandate_id_hash".to_owned())?;
                                let wl_s = val
                                    .get("worst_loss_usd")
                                    .and_then(serde_json::Value::as_str)
                                    .ok_or_else(|| "recovered intent missing worst_loss_usd".to_owned())?;
                                let wl = parse_decimal_q(wl_s)?;
                                self.record_consumption(mid, &wl);
                                recovered_intents += 1;
                                if val.get("live").and_then(serde_json::Value::as_bool) == Some(true) {
                                    if let Some(coid) = val
                                        .get("client_order_id")
                                        .and_then(serde_json::Value::as_str)
                                    {
                                        unresolved_live_coids.insert(coid.to_owned());
                                    }
                                }
                            }
                        }
                        What::Stated { channel, bytes, .. }
                            if channel == "desk/order_ack"
                                || channel == "desk/order_rejected_definite"
                                || channel == "desk/order_rejected_4xx"
                                || channel == "desk/order_terminal" =>
                        {
                            if let Ok(val) = serde_json::from_slice::<serde_json::Value>(bytes) {
                                if let Some(coid) = val
                                    .get("client_order_id")
                                    .and_then(serde_json::Value::as_str)
                                {
                                    unresolved_live_coids.remove(coid);
                                }
                            }
                        }
                        What::Stated { channel, bytes, .. }
                            if channel == "desk/stop_instruction" =>
                        {
                            let val: serde_json::Value = serde_json::from_slice(bytes)
                                .map_err(|e| format!("parse recovered desk/stop_instruction: {e}"))?;
                            let label = val
                                .get("stop_id")
                                .and_then(serde_json::Value::as_str)
                                .ok_or_else(|| "recovered stop missing stop_id".to_owned())?;
                            let scope_str = val
                                .get("scope")
                                .and_then(serde_json::Value::as_str)
                                .ok_or_else(|| "recovered stop missing scope".to_owned())?;
                            let scope = if scope_str == "allAccounts" {
                                StopScope::AllAccounts
                            } else {
                                StopScope::Account {
                                    account_id: key_id("account", scope_str),
                                }
                            };
                            self.stops.push(StopInstruction {
                                stop_id: key_id("stop", label),
                                issuer_id: self.principal_id,
                                issued_at_cut: rec.seq.0,
                                scope,
                            });
                            recovered_stops += 1;
                        }
                        What::Began(_)
                        | What::Stopped { .. }
                        | What::Opened(_)
                        | What::Ended { .. }
                        | What::Received { .. }
                        | What::Stated { .. } => {}
                    }
                }
                TapeNext::Marked { .. } => {}
                TapeNext::End(_) => break,
            }
        }
        if !unresolved_live_coids.is_empty() {
            self.issue_global_stop("unresolved-restart-intent", max_seq_seen);
            recovered_stops += 1;
        }
        Ok((recovered_intents, recovered_stops))
    }

    /// Record consumed attempt & worst-case loss after a dispatch is committed to tape.
    pub fn record_consumption(&mut self, mandate_id: u64, worst_loss: &Q) {
        let entry = self
            .usages
            .entry(mandate_id)
            .or_insert_with(|| MandateUsage {
                mandate_id,
                attempts_used: 0,
                cumulative_worst_loss: Q::zero(),
            });
        entry.attempts_used += 1;
        entry.cumulative_worst_loss = entry.cumulative_worst_loss.add(worst_loss);
    }

    /// Verify an order strictly through `exact::authority::check_live_dispatch_authorized`.
    #[allow(clippy::too_many_arguments)]
    pub fn authorize_order(
        &self,
        account_key: &str,
        route_key: &str,
        protocol: &str,
        step: &str,
        dispatch_cut: u64,
        dispatch_utc_ns: u64,
        act_notional: &Q,
        act_worst_loss: &Q,
        basis: &ClaimBasis,
        lineage_classes: &[String],
    ) -> AuthorityVerdict {
        let act = ActScope::OrderOnRoute {
            account_id: key_id("account", account_key),
            route_id: key_id("route", route_key),
            protocol_id: key_id("protocol", protocol),
            step_id: key_id("step", step),
        };
        let usages: Vec<MandateUsage> = self.usages.values().cloned().collect();
        let act_lineage: Vec<u64> = lineage_classes
            .iter()
            .map(|c| key_id("lineage", c))
            .collect();
        // Rule 5.3(n)(vii): bar live unclosed PMUS RFQ lineage on PMUS CLOB order acts!
        let mut barred = Vec::new();
        if protocol == "pmus.clob"
            && (step == "create_order" || step == "modify_order" || step == "cancel_order")
        {
            barred.push(key_id("lineage", "pmus.rfq.live"));
        }

        check_live_dispatch_authorized(
            self.principal_id,
            &self.mandates,
            &self.stops,
            &usages,
            act,
            dispatch_cut,
            UtcBucket {
                ticks_ns: dispatch_utc_ns,
                step_ns: CLOCK_UNCERTAINTY_NS,
            },
            act_notional,
            act_worst_loss,
            basis,
            &act_lineage,
            &barred,
            &self.hard_cap_max_loss,
        )
    }

    /// Authorize a risk-reducing cancellation (`step = "cancel_order"`) strictly through
    /// `exact::authority::check_live_dispatch_authorized`, enforcing `principal_id`, covered
    /// route/step scope, UTC validity window, and Rule 5.3(n)(vii) barred lineage (`pmus.rfq.live`)
    /// while permitting zero-loss risk-reducing cancels even when a stop is active!
    #[allow(clippy::too_many_arguments)]
    pub fn authorize_cancel(
        &self,
        account_key: &str,
        route_key: &str,
        protocol: &str,
        dispatch_cut: u64,
        dispatch_utc_ns: u64,
        lineage_classes: &[String],
    ) -> AuthorityVerdict {
        let act = ActScope::OrderOnRoute {
            account_id: key_id("account", account_key),
            route_id: key_id("route", route_key),
            protocol_id: key_id("protocol", protocol),
            step_id: key_id("step", "cancel_order"),
        };
        let act_lineage: Vec<u64> = lineage_classes
            .iter()
            .map(|c| key_id("lineage", c))
            .collect();
        let mut barred = Vec::new();
        if protocol == "pmus.clob" {
            barred.push(key_id("lineage", "pmus.rfq.live"));
        }
        let zero = Q::zero();
        check_live_dispatch_authorized(
            self.principal_id,
            &self.mandates,
            &[],
            &[],
            act,
            dispatch_cut,
            UtcBucket {
                ticks_ns: dispatch_utc_ns,
                step_ns: CLOCK_UNCERTAINTY_NS,
            },
            &zero,
            &zero,
            &ClaimBasis::Certified,
            &act_lineage,
            &barred,
            &self.hard_cap_max_loss,
        )
    }
}

/// Verified cancellation request routed exclusively through `dispatch_cancel_may_send`.
#[derive(Clone, Debug)]
pub struct CancelRequest {
    pub account_key: String,
    pub route_key: String,
    pub protocol: String,
    pub venue_order_id: String,
    pub instrument_id: String,
    pub lineage_classes: Vec<String>,
}

/// Concrete time-in-force mode for live/paper orders.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeInForce {
    Gtc,
    Ioc,
}

/// Unchecked economic inputs that `dispatch_order_may_send` ITSELF verifies via
/// `exact::certificate` + live `DeskLedger` open-lot checks right at the write boundary (never
/// trusting a pre-computed `CheckerVerdict` from callers, and making it type-impossible to stamp
/// `Certified` onto a standalone unhedged binary order!).
#[derive(Clone)]
pub enum CertificateInputs {
    /// Certified Leg-2 hedge completing an ALREADY-FILLED opposite lot `prior_lot_id` verified
    /// inside `ledger.open_lots` with matching `settlement_group_id`!
    /// `dispatch_order_may_send` ITSELF verifies `LotStatus::Filled`, opposite side, unhedged
    /// remaining quantity, and `check_certified_floor(&[qty, qty], prior_cost + act_worst_loss, min_required_floor)`.
    CertifiedHedgeOfOpenLot {
        prior_lot_id: String,
        min_required_floor: Q,
    },
    /// Honest risk-reducing hedge / unwind of an ALREADY-FILLED opposite lot `prior_lot_id` when
    /// Venue B slipped past `$1.00` total pair cost. NEVER claims `Certified`: verifies locked loss
    /// is strictly smaller than unhedged `prior_cost` and `<= max_locked_loss`, and routes under
    /// `ClaimBasis::RiskBudgeted`.
    RiskReducingHedgeOfOpenLot {
        prior_lot_id: String,
        max_locked_loss: Q,
    },
    /// Risk-budgeted single-order or non-atomic leg verified across the full conservative KL/Pinsker
    /// credal enclosure, charging FULL unhedged worst-case downside against `max_downside_budget`.
    BinaryKlRiskBudget {
        p_emp: Q,
        pinsker_outer_d: Q,
        min_required_edge: Q,
        max_downside_budget: Q,
    },
}

/// One complete order proposal ready for the `MaySend` gate.
#[derive(Clone)]
pub struct OrderProposal {
    pub client_order_id: String,
    pub account_key: String,
    pub route_key: String,
    pub protocol: String,
    pub step: String,
    pub instrument_id: String,
    /// Canonical settlement-equivalence group ID (e.g., `"btc-15m:2026-12-07-0800z"` for verbatim-
    /// identical Kalshi/PMUS 15m pairs, or the instrument's own ID for standalone contracts).
    pub settlement_group_id: String,
    pub side: Side,
    pub limit_price: Q,
    pub qty: Q,
    pub time_in_force: TimeInForce,
    pub post_only: bool,
    pub reduce_only: bool,
    pub exchange_index: Option<u64>,
    pub fee_schedule: FeeSchedule,
    pub lineage_classes: Vec<String>,
    pub certificate: CertificateInputs,
}

/// Output of the live/paper `MaySend` dispatch gate.
#[derive(Clone)]
pub struct DispatchOutcome {
    pub authorized_mandate_id: u64,
    pub client_order_id: String,
    pub worst_loss: Q,
    pub wire_status: Option<u16>,
    pub wire_body: Option<String>,
    pub live_sent: bool,
}

impl std::fmt::Debug for DispatchOutcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DispatchOutcome")
            .field("authorized_mandate_id", &self.authorized_mandate_id)
            .field("client_order_id", &self.client_order_id)
            .field("worst_loss", &format_decimal_q_lossy(&self.worst_loss, 6))
            .field("wire_status", &self.wire_status)
            .field("live_sent", &self.live_sent)
            .finish()
    }
}

/// Build verified Kalshi V2 `POST /trade-api/v2/portfolio/events/orders` JSON payload.
pub fn build_kalshi_v2_order_json(
    prop: &OrderProposal,
    exchange_index: u64,
) -> Result<String, String> {
    if prop.post_only && prop.time_in_force != TimeInForce::Gtc {
        return Err("Kalshi post_only requires GTC".to_owned());
    }
    let side_str = match prop.side {
        Side::Buy => "bid",
        Side::Sell => "ask",
    };
    let tif_str = match prop.time_in_force {
        TimeInForce::Gtc => "good_till_canceled",
        TimeInForce::Ioc => "immediate_or_cancel",
    };
    let count_str = format_decimal_q(&prop.qty, 2, true)?;
    let price_str = format_decimal_q(&prop.limit_price, 4, true)?;
    let payload = serde_json::json!({
        "ticker": prop.instrument_id,
        "client_order_id": prop.client_order_id,
        "side": side_str,
        "count": count_str,
        "price": price_str,
        "time_in_force": tif_str,
        "post_only": prop.post_only,
        "reduce_only": prop.reduce_only,
        "exchange_index": exchange_index,
        "subaccount": 0
    });
    serde_json::to_string(&payload).map_err(|e| format!("serialize kalshi payload: {e}"))
}

/// Build verified Polymarket US V2 `POST /v2/orders` JSON payload.
/// Strictly requires EXACT grid representation (`limit_price` exact at 4dp, `qty` exact at 6dp —
/// ZERO silent truncation!) and rejects unsupported `reduce_only == true` instead of omitting it.
pub fn build_pmus_v2_order_json(prop: &OrderProposal) -> Result<String, String> {
    if prop.post_only && prop.time_in_force != TimeInForce::Gtc {
        return Err("PMUS post_only requires GTC".to_owned());
    }
    if prop.reduce_only {
        return Err("PMUS /v2/orders does not support reduce_only flag".to_owned());
    }
    let side_str = match prop.side {
        Side::Buy => "BID",
        Side::Sell => "ASK",
    };
    let tif_str = match prop.time_in_force {
        TimeInForce::Gtc => "TIME_IN_FORCE_GOOD_TILL_CANCEL",
        TimeInForce::Ioc => "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
    };
    let _ = format_decimal_q(&prop.qty, 6, true)
        .map_err(|e| format!("PMUS qty off 6dp grid: {e}"))?;
    let _ = format_decimal_q(&prop.limit_price, 4, true)
        .map_err(|e| format!("PMUS limit_price off 4dp grid: {e}"))?;
    let qty_str = format_decimal_q_trimmed(&prop.qty, 6)?;
    let price_str = format_decimal_q_trimmed(&prop.limit_price, 4)?;
    let payload = serde_json::json!({
        "marketSlug": prop.instrument_id,
        "side": side_str,
        "price": {
            "value": price_str,
            "currency": "USD"
        },
        "quantity": qty_str,
        "time_in_force": tif_str,
        "post_only": prop.post_only
    });
    serde_json::to_string(&payload).map_err(|e| format!("serialize pmus payload: {e}"))
}

/// Enforce strict 1:1 binding between `account_key`, `protocol`, and Kalshi `exchange_index`
/// so a Shard-2 balance can NEVER fund a Shard-1 wire order (`sierra-prelive-0f4e914.md` §2).
pub fn validate_account_route_binding(prop: &OrderProposal) -> Result<(), String> {
    match (
        prop.account_key.as_str(),
        prop.protocol.as_str(),
        prop.exchange_index,
    ) {
        ("kalshi:shard2", "kalshi.clob", Some(2)) => Ok(()),
        ("kalshi:shard1", "kalshi.clob", Some(1)) => Ok(()),
        ("pmus:retail", "pmus.clob", None) => Ok(()),
        (acct, proto, ex) => Err(format!(
            "MaySend refused: account/protocol/exchange_index mismatch ({acct:?}, {proto:?}, {ex:?})"
        )),
    }
}

/// Credentials held strictly inside the signed HTTP execution boundary.
pub struct LiveSigners {
    pub kalshi: Option<KalshiSigner>,
    pub pmus: Option<PolymarketUsSigner>,
    pub trust: TrustStore,
}

impl LiveSigners {
    pub fn from_env() -> Result<Self, String> {
        let trust = TrustStore::webpki_mozilla();
        let env_opt = |k: &str| match std::env::var(k) {
            Ok(v) if !v.trim().is_empty() => Some(v),
            Ok(_) | Err(_) => None,
        };
        let kalshi = match (
            env_opt("KALSHI_API_KEY_ID"),
            env_opt("KALSHI_PRIVATE_KEY_PATH"),
            env_opt("KALSHI_PRIVATE_KEY"),
        ) {
            (Some(kid), Some(path), _) => {
                let pem = fs::read_to_string(path.trim())
                    .map_err(|e| format!("read KALSHI_PRIVATE_KEY_PATH: {e}"))?;
                Some(
                    KalshiSigner::new(kid, &pem, "kalshi-env-v1")
                        .map_err(|e| format!("kalshi signer: {e}"))?,
                )
            }
            (Some(kid), None, Some(pem)) => Some(
                KalshiSigner::new(kid, &pem, "kalshi-env-v1")
                    .map_err(|e| format!("kalshi signer: {e}"))?,
            ),
            (None, _, _) | (Some(_), None, None) => None,
        };
        let pmus = match (env_opt("PMUS_API_KEY_ID"), env_opt("PMUS_SECRET_KEY")) {
            (Some(kid), Some(sec)) => Some(
                PolymarketUsSigner::new(kid, &sec, "pmus-env-v1")
                    .map_err(|e| format!("pmus signer: {e}"))?,
            ),
            (None, _) | (Some(_), None) => None,
        };
        Ok(Self {
            kalshi,
            pmus,
            trust,
        })
    }

    /// Perform one signed read-only HTTP `GET` against Kalshi or PMUS, recording every wire byte
    /// on `receipt`.
    pub fn signed_get(
        &self,
        receipt: &Receipt,
        clock: Clock,
        venue: &str,
        path: &str,
    ) -> Result<Http1Resp, String> {
        let ts_ms = now_unix_ms();
        let (host, mut headers, channel) = match venue {
            "kalshi" => {
                let signer = self
                    .kalshi
                    .as_ref()
                    .ok_or_else(|| "Kalshi credentials missing".to_owned())?;
                let hdrs = signer
                    .sign_headers("GET", path, ts_ms)
                    .map_err(|e| format!("kalshi sign: {e}"))?;
                (KALSHI_HOST, hdrs, "kalshi/rest/v2/reconcile")
            }
            "pmus" => {
                let signer = self
                    .pmus
                    .as_ref()
                    .ok_or_else(|| "PMUS credentials missing".to_owned())?;
                let hdrs = signer.sign_headers("GET", path, ts_ms);
                (PMUS_HOST, hdrs, "pmus/rest/v1/reconcile")
            }
            other => return Err(format!("unsupported venue {other:?}")),
        };
        headers.push(Header::plain("Accept", "application/json"));
        headers.push(Header::plain("User-Agent", "SemArb-Desk/1.0"));
        let addr = format!("{host}:443");
        let mut conn = Http1Conn::connect(
            receipt,
            venue,
            channel,
            &addr,
            &addr,
            host,
            host,
            &self.trust,
            Duration::from_secs(10),
            Some(Duration::from_secs(10)),
            clock,
        )
        .map_err(|e| format!("connect {host}: {e}"))?;
        let req = Http1Req {
            method: "GET".to_owned(),
            target: path.to_owned(),
            headers,
            body: Vec::new(),
        };
        let resp = conn
            .exchange(&req, 4 * 1024 * 1024)
            .map_err(|e| format!("GET {host}{path}: {e}"))?;
        let _ = conn.close();
        Ok(resp)
    }

    /// Perform one signed live HTTP `POST` or `DELETE` against Kalshi or PMUS, recording every
    /// wire byte on `receipt`. Caller MUST have already passed `MaySend` and called `receipt.sync()`!
    #[allow(clippy::too_many_arguments)]
    fn signed_write(
        &self,
        receipt: &Receipt,
        clock: Clock,
        venue: &str,
        method: &str,
        path: &str,
        body_json: &str,
        idempotency_key: Option<&str>,
    ) -> Result<Http1Resp, String> {
        let ts_ms = now_unix_ms();
        let (host, mut headers, channel) = match venue {
            "kalshi" => {
                let signer = self
                    .kalshi
                    .as_ref()
                    .ok_or_else(|| "Kalshi credentials missing".to_owned())?;
                let hdrs = signer
                    .sign_headers(method, path, ts_ms)
                    .map_err(|e| format!("kalshi sign: {e}"))?;
                (KALSHI_HOST, hdrs, "kalshi/rest/v2/orders")
            }
            "pmus" => {
                let signer = self
                    .pmus
                    .as_ref()
                    .ok_or_else(|| "PMUS credentials missing".to_owned())?;
                let hdrs = signer.sign_headers(method, path, ts_ms);
                (PMUS_HOST, hdrs, "pmus/rest/v2/orders")
            }
            other => return Err(format!("unsupported venue {other:?}")),
        };
        headers.push(Header::plain("Content-Type", "application/json"));
        headers.push(Header::plain("Accept", "application/json"));
        headers.push(Header::plain("User-Agent", "SemArb-Desk/1.0"));
        if let Some(key) = idempotency_key {
            headers.push(Header::plain("Idempotency-Key", key));
        }
        let addr = format!("{host}:443");
        let mut conn = Http1Conn::connect(
            receipt,
            venue,
            channel,
            &addr,
            &addr,
            host,
            host,
            &self.trust,
            Duration::from_secs(10),
            Some(Duration::from_secs(10)),
            clock,
        )
        .map_err(|e| format!("connect {host}: {e}"))?;
        let req = Http1Req {
            method: method.to_owned(),
            target: path.to_owned(),
            headers,
            body: body_json.as_bytes().to_vec(),
        };
        let resp = conn
            .exchange(&req, 1024 * 1024)
            .map_err(|e| format!("{method} {host}{path}: {e}"))?;
        let _ = conn.close();
        Ok(resp)
    }

    /// Perform an unsigned read-only HTTPS `GET` (e.g., public Coinbase spot ticker) recording
    /// every wire byte on `receipt`.
    pub fn public_get(
        &self,
        receipt: &Receipt,
        clock: Clock,
        origin: &str,
        host: &str,
        path: &str,
    ) -> Result<Http1Resp, String> {
        let addr = format!("{host}:443");
        let mut conn = Http1Conn::connect(
            receipt,
            origin,
            "public/rest/get",
            &addr,
            &addr,
            host,
            host,
            &self.trust,
            Duration::from_secs(10),
            Some(Duration::from_secs(10)),
            clock,
        )
        .map_err(|e| format!("connect {host}: {e}"))?;
        let req = Http1Req {
            method: "GET".to_owned(),
            target: path.to_owned(),
            headers: vec![
                Header::plain("Accept", "application/json"),
                Header::plain("User-Agent", "SemArb-Desk/1.0"),
            ],
            body: Vec::new(),
        };
        let resp = conn
            .exchange(&req, 1024 * 1024)
            .map_err(|e| format!("GET {host}{path}: {e}"))?;
        let _ = conn.close();
        Ok(resp)
    }

    /// Cancel an open Kalshi order (private: MUST ONLY be invoked via `dispatch_cancel_may_send`!).
    fn cancel_kalshi_order(
        &self,
        receipt: &Receipt,
        clock: Clock,
        order_id: &str,
        ticker: &str,
    ) -> Result<Http1Resp, String> {
        let path = format!(
            "/trade-api/v2/portfolio/events/orders/{order_id}?market_ticker={ticker}&subaccount=0"
        );
        self.record_cancel_intent(receipt, clock.clone(), "kalshi", order_id, &path)?;
        self.signed_write(receipt, clock, "kalshi", "DELETE", &path, "", None)
    }

    /// Cancel an open Polymarket US order (private: MUST ONLY be invoked via `dispatch_cancel_may_send`!).
    fn cancel_pmus_order(
        &self,
        receipt: &Receipt,
        clock: Clock,
        order_id: &str,
        market_slug: &str,
    ) -> Result<Http1Resp, String> {
        let path = format!("/v1/order/{order_id}/cancel");
        let body = serde_json::json!({ "marketSlug": market_slug }).to_string();
        self.record_cancel_intent(receipt, clock.clone(), "pmus", order_id, &path)?;
        self.signed_write(receipt, clock, "pmus", "POST", &path, &body, None)
    }

    fn record_cancel_intent(
        &self,
        receipt: &Receipt,
        clock: Clock,
        venue: &str,
        order_id: &str,
        path: &str,
    ) -> Result<(), String> {
        let stream = receipt
            .open("semarb.desk", "desk/cancel_intent", "local/authority", venue, clock())
            .map_err(|e| format!("open cancel_intent stream: {e}"))?;
        let bytes = serde_json::to_vec(&serde_json::json!({
            "venue": venue,
            "order_id": order_id,
            "path": path,
        }))
        .map_err(|e| format!("encode cancel_intent: {e}"))?;
        stream
            .sent(Frame { kind: 2, bytes }, clock())
            .map_err(|e| format!("write cancel_intent: {e}"))?;
        let _ = stream.end(Why::Desk, clock());
        receipt
            .sync()
            .map_err(|e| format!("sync cancel_intent before wire cancel: {e}"))?;
        Ok(())
    }
}

/// The single audited `MaySend` gate for cancellations (`step = "cancel_order"`), routing EVERY
/// live or paper cancel through `exact::authority` (including Rule 5.3(n)(vii) barred lineage!)
/// before committing `desk/cancel_intent` + `receipt.sync()` + wire cancel.
pub fn dispatch_cancel_may_send(
    req: &CancelRequest,
    gate: &AuthorityGate,
    receipt: &Receipt,
    clock: Clock,
    dispatch_utc_ns: u64,
    live_signers: Option<&LiveSigners>,
) -> Result<Option<u16>, String> {
    let dispatch_cut = receipt.next_seq().0;
    match gate.authorize_cancel(
        &req.account_key,
        &req.route_key,
        &req.protocol,
        dispatch_cut,
        dispatch_utc_ns,
        &req.lineage_classes,
    ) {
        AuthorityVerdict::AuthorizedLive { .. } | AuthorityVerdict::AuthorizedRecovery { .. } => {}
        AuthorityVerdict::RefusedBarredLineage => {
            return Err("CancelMaySend refused: Rule 5.3(n)(vii) barred lineage".to_owned());
        }
        AuthorityVerdict::RefusedNoMatchingMandate => {
            return Err("CancelMaySend refused: no matching cancel_order mandate".to_owned());
        }
        AuthorityVerdict::RefusedOutsideTimeWindow => {
            return Err("CancelMaySend refused: cancel UTC bucket outside mandate window".to_owned());
        }
        AuthorityVerdict::RefusedInvalidBounds
        | AuthorityVerdict::RefusedStopped
        | AuthorityVerdict::RefusedAttemptsExhausted
        | AuthorityVerdict::RefusedNotionalExceeded
        | AuthorityVerdict::RefusedLossCapExceeded
        | AuthorityVerdict::RefusedRiskBudgetUnauthorized => {
            return Err("CancelMaySend refused by exact::authority".to_owned());
        }
    }
    match live_signers {
        None => {
            let stream = receipt
                .open(
                    "semarb.desk",
                    "desk/cancel_intent",
                    "local/authority",
                    &req.route_key,
                    clock(),
                )
                .map_err(|e| format!("open paper cancel_intent stream: {e}"))?;
            let bytes = serde_json::to_vec(&serde_json::json!({
                "account_key": req.account_key,
                "protocol": req.protocol,
                "order_id": req.venue_order_id,
                "instrument_id": req.instrument_id,
                "live": false,
            }))
            .map_err(|e| format!("encode paper cancel_intent: {e}"))?;
            stream
                .sent(Frame { kind: 2, bytes }, clock())
                .map_err(|e| format!("write paper cancel_intent: {e}"))?;
            let _ = stream.end(Why::Desk, clock());
            receipt
                .sync()
                .map_err(|e| format!("sync paper cancel_intent: {e}"))?;
            Ok(None)
        }
        Some(signers) => {
            let resp = match req.protocol.as_str() {
                "kalshi.clob" => signers.cancel_kalshi_order(
                    receipt,
                    clock,
                    &req.venue_order_id,
                    &req.instrument_id,
                )?,
                "pmus.clob" => signers.cancel_pmus_order(
                    receipt,
                    clock,
                    &req.venue_order_id,
                    &req.instrument_id,
                )?,
                other => return Err(format!("unsupported cancel protocol {other:?}")),
            };
            Ok(Some(resp.status))
        }
    }
}

/// The single audited `MaySend` gate + durable output-commit + live/paper dispatcher.
///
/// Enforces EVERY invariant from `sierra-prelive-0f4e914.md`:
/// 0. Normalizes & validates wire grid (`require_exact = true` on price/qty, no silent truncation,
///    no omitted `reduce_only`, strict `account_key` <-> `protocol` <-> `exchange_index` binding)
///    BEFORE funding, certificate, or authority!
/// 1. Derives `dispatch_cut` DIRECTLY from `receipt.next_seq().0`.
/// 2. Re-verifies `exact::funding` (including fractional-fill partition reserves), `exact::certificate`
///    (including live `Filled` opposite lot checks), and `exact::authority` right at the write boundary.
/// 3. Commits durable `desk/order_intent` + `receipt.sync()` BEFORE any wire bytes.
/// 4. Re-checks UTC window immediately before live socket handoff.
/// 5. Releases ledger reservation & `pending_hedge_qty` ONLY on definite non-side-effect rejections
///    (`400, 401, 403, 404, 422`); treats `408, 409, 429, 5xx`, and transport errors as UNKNOWN
///    and commits a durable global `StopInstruction` on tape until reconciled!
#[allow(clippy::too_many_arguments)]
pub fn dispatch_order_may_send(
    proposal: &OrderProposal,
    gate: &mut AuthorityGate,
    ledger: &mut DeskLedger,
    receipt: &Receipt,
    clock: Clock,
    dispatch_utc_ns: u64,
    live_signers: Option<&LiveSigners>,
) -> Result<DispatchOutcome, String> {
    let dispatch_cut = receipt.next_seq().0;

    // 0. Validate strict account/protocol/exchange_index binding AND build exact normalized wire
    //    payload BEFORE funding, certificate, and authority (zero silent truncation!).
    validate_account_route_binding(proposal)?;
    let (venue, path, body_json, idem_hdr) = match proposal.protocol.as_str() {
        "kalshi.clob" => {
            let ex_idx = proposal
                .exchange_index
                .ok_or_else(|| "Kalshi order requires verified exchange_index".to_owned())?;
            let json = build_kalshi_v2_order_json(proposal, ex_idx)?;
            (
                "kalshi",
                "/trade-api/v2/portfolio/events/orders",
                json,
                None,
            )
        }
        "pmus.clob" => {
            let json = build_pmus_v2_order_json(proposal)?;
            (
                "pmus",
                "/v2/orders",
                json,
                Some(proposal.client_order_id.as_str()),
            )
        }
        other => return Err(format!("unsupported live dispatch protocol {other:?}")),
    };

    // 1. Exact-core prefix funding check FIRST (computes authoritative notional, worst_prefix_fee,
    //    and worst-case unhedged outlay `act_worst_loss` directly from `exact::funding`).
    let Some(acct) = ledger.accounts.get(&proposal.account_key) else {
        return Err(format!(
            "MaySend refused: unknown account {}",
            proposal.account_key
        ));
    };
    let step = FundingStep {
        buy_only_venue: acct.buy_only,
        side: proposal.side,
        limit_price: proposal.limit_price.clone(),
        qty: proposal.qty.clone(),
        schedule: proposal.fee_schedule.clone(),
    };
    let (act_notional, worst_prefix_fee, act_worst_loss) =
        match check_prefix_funded(&acct.free_cash, &step) {
            PrefixFundingVerdict::Funded {
                act_notional,
                worst_prefix_fee,
                act_worst_loss,
                ..
            } => (act_notional, worst_prefix_fee, act_worst_loss),
            PrefixFundingVerdict::RefusedBuyOnlyVenue => {
                return Err("MaySend refused: buy-only venue rejects SELL".to_owned());
            }
            PrefixFundingVerdict::RefusedInvalidPrice => {
                return Err("MaySend refused: invalid limit price".to_owned());
            }
            PrefixFundingVerdict::RefusedNonPositiveQty => {
                return Err("MaySend refused: non-positive qty".to_owned());
            }
            PrefixFundingVerdict::RefusedPrefixCashDeficit { shortfall } => {
                return Err(format!(
                    "MaySend refused: prefix cash deficit ${}",
                    format_decimal_q_lossy(&shortfall, 6)
                ));
            }
        };

    // 2. Re-verify certificate AT THE WRITE BOUNDARY via `exact::certificate` + live ledger open-lot
    //    evidence using this exact order's side, limit_price, qty, and `worst_prefix_fee`.
    let mut hedged_prior_lot: Option<String> = None;
    let claim_basis = match &proposal.certificate {
        CertificateInputs::CertifiedHedgeOfOpenLot {
            prior_lot_id,
            min_required_floor,
        } => {
            let prior_cost = verify_hedge_prior_lot(ledger, prior_lot_id, proposal)?;
            let total_pair_cost = prior_cost.add(&act_worst_loss);
            let worlds = [proposal.qty.clone(), proposal.qty.clone()];
            match exact::certificate::check_certified_floor(
                &worlds,
                &total_pair_cost,
                min_required_floor,
            ) {
                CheckerVerdict::CertifiedEstablished { .. } => {
                    hedged_prior_lot = Some(prior_lot_id.clone());
                    ClaimBasis::Certified
                }
                CheckerVerdict::Refuted {
                    counterexample_idx,
                    realized_or_worst_net,
                    ..
                } => {
                    return Err(format!(
                        "MaySend refused: hedge CertifiedHedgeOfOpenLot REFUTED (idx={counterexample_idx}, net=${})",
                        format_decimal_q_lossy(&realized_or_worst_net, 6)
                    ));
                }
                CheckerVerdict::RejectedMissingEvidence { reason_code } => {
                    return Err(format!(
                        "MaySend refused: hedge certificate REJECTED (code={reason_code})"
                    ));
                }
                CheckerVerdict::RiskBudgetedEstablished { .. } => {
                    return Err("MaySend refused: unexpected risk-budgeted verdict on certified check".to_owned());
                }
            }
        }
        CertificateInputs::RiskReducingHedgeOfOpenLot {
            prior_lot_id,
            max_locked_loss,
        } => {
            let prior_cost = verify_hedge_prior_lot(ledger, prior_lot_id, proposal)?;
            let total_pair_cost = prior_cost.add(&act_worst_loss);
            let locked_loss = if matches!(total_pair_cost.compare(&proposal.qty), Cmp::Greater) {
                total_pair_cost.sub(&proposal.qty)
            } else {
                Q::zero()
            };
            if matches!(locked_loss.compare(max_locked_loss), Cmp::Greater) {
                return Err(format!(
                    "MaySend refused: risk-reducing hedge locked loss ${} exceeds max_locked_loss ${}",
                    format_decimal_q_lossy(&locked_loss, 6),
                    format_decimal_q_lossy(max_locked_loss, 6)
                ));
            }
            if !matches!(locked_loss.compare(&prior_cost), Cmp::Less) {
                return Err(format!(
                    "MaySend refused: hedge locked loss ${} does not strictly reduce prior exposure ${}",
                    format_decimal_q_lossy(&locked_loss, 6),
                    format_decimal_q_lossy(&prior_cost, 6)
                ));
            }
            hedged_prior_lot = Some(prior_lot_id.clone());
            ClaimBasis::RiskBudgeted {
                downside_budget: locked_loss,
            }
        }
        CertificateInputs::BinaryKlRiskBudget {
            p_emp,
            pinsker_outer_d,
            min_required_edge,
            max_downside_budget,
        } => {
            match exact::certificate::check_binary_kl_risk_budget(
                p_emp,
                pinsker_outer_d,
                proposal.side,
                &proposal.limit_price,
                &proposal.qty,
                &worst_prefix_fee,
                min_required_edge,
                max_downside_budget,
            ) {
                CheckerVerdict::RiskBudgetedEstablished {
                    worst_case_downside,
                    ..
                } => ClaimBasis::RiskBudgeted {
                    downside_budget: worst_case_downside,
                },
                CheckerVerdict::Refuted {
                    counterexample_idx,
                    realized_or_worst_net,
                    ..
                } => {
                    return Err(format!(
                        "MaySend refused: certificate REFUTED (counterexample_idx={counterexample_idx}, worst_net=${})",
                        format_decimal_q_lossy(&realized_or_worst_net, 6)
                    ));
                }
                CheckerVerdict::RejectedMissingEvidence { reason_code } => {
                    return Err(format!(
                        "MaySend refused: certificate REJECTED missing evidence (code={reason_code})"
                    ));
                }
                CheckerVerdict::CertifiedEstablished { .. } => {
                    return Err("MaySend refused: unexpected certified verdict on risk-budget check".to_owned());
                }
            }
        }
    };

    // 3. Exact-core authority & Rule 5.3(n)(vii) check (exact::authority::check_live_dispatch_authorized).
    let mandate_id = match gate.authorize_order(
        &proposal.account_key,
        &proposal.route_key,
        &proposal.protocol,
        &proposal.step,
        dispatch_cut,
        dispatch_utc_ns,
        &act_notional,
        &act_worst_loss,
        &claim_basis,
        &proposal.lineage_classes,
    ) {
        AuthorityVerdict::AuthorizedLive { mandate_id } => mandate_id,
        AuthorityVerdict::AuthorizedRecovery { mandate_id } => mandate_id,
        AuthorityVerdict::RefusedBarredLineage => {
            return Err("MaySend refused: Rule 5.3(n)(vii) barred lineage".to_owned());
        }
        AuthorityVerdict::RefusedInvalidBounds => {
            return Err("MaySend refused: invalid mandate bounds or > $20 hard cap".to_owned());
        }
        AuthorityVerdict::RefusedNoMatchingMandate => {
            return Err("MaySend refused: no matching mandate for act scope".to_owned());
        }
        AuthorityVerdict::RefusedStopped => {
            return Err("MaySend refused: blocked by active StopInstruction".to_owned());
        }
        AuthorityVerdict::RefusedAttemptsExhausted => {
            return Err("MaySend refused: mandate maxAttempts exhausted".to_owned());
        }
        AuthorityVerdict::RefusedNotionalExceeded => {
            return Err("MaySend refused: exceeds maxNotionalPerAct".to_owned());
        }
        AuthorityVerdict::RefusedLossCapExceeded => {
            return Err("MaySend refused: cumulative worst loss exceeds maxLoss cap".to_owned());
        }
        AuthorityVerdict::RefusedOutsideTimeWindow => {
            return Err("MaySend refused: dispatch UTC bucket outside mandate window".to_owned());
        }
        AuthorityVerdict::RefusedRiskBudgetUnauthorized => {
            return Err("MaySend refused: risk-budgeted basis unauthorized".to_owned());
        }
    };

    // 4. Commit durable `desk/order_intent` onto tape + `receipt.sync()` BEFORE wire!
    let intent_stream = receipt
        .open(
            "semarb.desk",
            "desk/order_intent",
            "local/authority",
            &proposal.route_key,
            clock(),
        )
        .map_err(|e| format!("open intent stream: {e}"))?;
    let intent_record = serde_json::json!({
        "client_order_id": proposal.client_order_id,
        "mandate_id_hash": mandate_id,
        "dispatch_cut": dispatch_cut,
        "account_key": proposal.account_key,
        "protocol": proposal.protocol,
        "instrument_id": proposal.instrument_id,
        "settlement_group_id": proposal.settlement_group_id,
        "notional_usd": format_decimal_q_lossy(&act_notional, 6),
        "worst_loss_usd": format_decimal_q_lossy(&act_worst_loss, 6),
        "live": live_signers.is_some(),
        "path": path,
        "wire_body": body_json,
    });
    let intent_bytes = serde_json::to_vec(&intent_record)
        .map_err(|e| format!("encode intent record: {e}"))?;
    let stamp: Stamp = clock();
    intent_stream
        .sent(
            Frame {
                kind: 1,
                bytes: intent_bytes,
            },
            stamp,
        )
        .map_err(|e| format!("record intent on tape: {e}"))?;
    let _ = intent_stream.end(Why::Desk, clock());

    // CRITICAL OUTPUT-COMMIT: block until durable on disk BEFORE any socket write!
    receipt
        .sync()
        .map_err(|e| format!("durable tape sync before wire send failed: {e}"))?;

    // 5. Reserve cash on ledger & record pending hedge commitment + mandate consumption on commit.
    let reserved = ledger.reserve_order(
        proposal.client_order_id.clone(),
        &proposal.account_key,
        proposal.instrument_id.clone(),
        proposal.settlement_group_id.clone(),
        proposal.side,
        proposal.limit_price.clone(),
        proposal.qty.clone(),
        proposal.fee_schedule.clone(),
        hedged_prior_lot.clone(),
    )?;
    if let Some(prior_id) = &hedged_prior_lot {
        ledger.record_lot_pending_hedge(prior_id, &proposal.qty)?;
    }
    gate.record_consumption(mandate_id, &reserved);
    ledger.verify_conservation()?;

    // 6. Dispatch live HTTP POST only when `live_signers` is `Some`.
    let (wire_status, wire_body, live_sent) = match live_signers {
        None => (None, None, false),
        Some(signers) => {
            // Re-verify UTC validity window right before socket handoff!
            let handoff_utc_ns = now_unix_ns();
            if !matches!(
                gate.authorize_order(
                    &proposal.account_key,
                    &proposal.route_key,
                    &proposal.protocol,
                    &proposal.step,
                    receipt.next_seq().0,
                    handoff_utc_ns,
                    &act_notional,
                    &act_worst_loss,
                    &claim_basis,
                    &proposal.lineage_classes,
                ),
                AuthorityVerdict::AuthorizedLive { .. } | AuthorityVerdict::AuthorizedRecovery { .. }
            ) {
                let _ = ledger.cancel_unfilled_lot(&proposal.client_order_id);
                ledger.verify_conservation()?;
                return Err(format!(
                    "MaySend aborted before wire send on {}: validity/stop changed during sync",
                    proposal.client_order_id
                ));
            }
            match signers.signed_write(
                receipt,
                clock.clone(),
                venue,
                "POST",
                path,
                &body_json,
                idem_hdr,
            ) {
                Ok(resp) => {
                    let body_str = String::from_utf8_lossy(&resp.body).into_owned();
                    if (200..300).contains(&resp.status) {
                        let ack_bytes = serde_json::to_vec(&serde_json::json!({
                            "client_order_id": proposal.client_order_id,
                            "status": resp.status,
                            "body": body_str,
                        }))
                        .map_err(|e| format!("encode order_ack: {e}"))?;
                        let _ = receipt.state("desk/order_ack", ack_bytes, clock());
                        let _ = receipt.sync();
                        (Some(resp.status), Some(body_str), true)
                    } else if matches!(resp.status, 400 | 401 | 403 | 404 | 422) {
                        // ONLY definite non-side-effect rejections release the ledger reservation
                        // and pending_hedge_qty (408/409/429/5xx leave venue effect OPEN!).
                        let rej_bytes = serde_json::to_vec(&serde_json::json!({
                            "client_order_id": proposal.client_order_id,
                            "status": resp.status,
                            "body": body_str,
                        }))
                        .map_err(|e| format!("encode order_rejected_definite: {e}"))?;
                        let _ = receipt.state("desk/order_rejected_definite", rej_bytes, clock());
                        let _ = receipt.sync();
                        let _ = ledger.cancel_unfilled_lot(&proposal.client_order_id);
                        ledger.verify_conservation()?;
                        return Err(format!(
                            "venue definitely rejected order {} with HTTP {}: {}",
                            proposal.client_order_id, resp.status, body_str
                        ));
                    } else {
                        // HTTP 408 / 409 / 429 / 5xx / unexpected: outcome is UNKNOWN! Keep ledger
                        // & pending_hedge_qty reserved, commit durable global stop, and halt!
                        let unk_bytes = serde_json::to_vec(&serde_json::json!({
                            "client_order_id": proposal.client_order_id,
                            "status": resp.status,
                            "body": body_str,
                        }))
                        .map_err(|e| format!("encode order_unknown: {e}"))?;
                        let _ = receipt.state("desk/order_unknown", unk_bytes, clock());
                        let _ = gate.issue_global_stop_on_tape(
                            receipt,
                            clock,
                            "venue-unknown-status-halt",
                            &format!(
                                "order {} returned ambiguous HTTP {}",
                                proposal.client_order_id, resp.status
                            ),
                        );
                        return Err(format!(
                            "UNKNOWN order outcome on {} (HTTP {}): global stop issued until reconciled",
                            proposal.client_order_id, resp.status
                        ));
                    }
                }
                Err(wire_err) => {
                    let _ = gate.issue_global_stop_on_tape(
                        receipt,
                        clock,
                        "transport-unknown-halt",
                        &format!("order {} wire error: {wire_err}", proposal.client_order_id),
                    );
                    return Err(format!(
                        "UNKNOWN transport outcome on {} ({wire_err}): global stop issued until reconciled",
                        proposal.client_order_id
                    ));
                }
            }
        }
    };

    Ok(DispatchOutcome {
        authorized_mandate_id: mandate_id,
        client_order_id: proposal.client_order_id.clone(),
        worst_loss: reserved,
        wire_status,
        wire_body,
        live_sent,
    })
}

/// Verify that `prior_lot_id` exists in `ledger.open_lots`, shares `proposal.settlement_group_id`,
/// is on the opposite side, has confirmed `LotStatus::Filled { filled_qty }` with sufficient
/// unhedged quantity (`filled_qty - filled_hedge_qty - pending_hedge_qty >= proposal.qty`),
/// and return its exact pro-rata prior cost.
fn verify_hedge_prior_lot(
    ledger: &DeskLedger,
    prior_lot_id: &str,
    proposal: &OrderProposal,
) -> Result<Q, String> {
    let Some(prior) = ledger.get_lot(prior_lot_id) else {
        return Err(format!(
            "MaySend refused: hedge prior_lot_id {prior_lot_id:?} not found in ledger"
        ));
    };
    if prior.settlement_group_id != proposal.settlement_group_id {
        return Err(format!(
            "MaySend refused: hedge settlement_group_id mismatch ({:?} != {:?})",
            prior.settlement_group_id, proposal.settlement_group_id
        ));
    }
    if prior.side == proposal.side {
        return Err(format!(
            "MaySend refused: hedge lot {prior_lot_id:?} is on the SAME side as proposal"
        ));
    }
    let filled_qty = match &prior.status {
        LotStatus::Filled { filled_qty } => filled_qty,
        LotStatus::Working => {
            return Err(format!(
                "MaySend refused: hedge prior lot {prior_lot_id:?} is still Working (unfilled!)"
            ));
        }
    };
    let next_hedged = prior
        .filled_hedge_qty
        .add(&prior.pending_hedge_qty)
        .add(&proposal.qty);
    if matches!(next_hedged.compare(filled_qty), Cmp::Greater) {
        return Err(format!(
            "MaySend refused: hedge qty exceeds unhedged filled qty on prior lot {prior_lot_id:?}"
        ));
    }
    if !prior.qty.is_positive() {
        return Err("prior lot qty is non-positive".to_owned());
    }
    // Pro-rata prior cost = prior.reserved_outlay * proposal.qty / prior.qty.
    Ok(prior
        .reserved_outlay
        .mul(&proposal.qty)
        .div_or(&prior.qty, &prior.reserved_outlay))
}
