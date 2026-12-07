//! Live & Paper continuous cross-venue certified-hedge + `Z*` + Coinbase-lead engine.
//!
//! Operates ONLY on verbatim-rulebook-verified identical 15-minute payoff pairs:
//! - Kalshi `KXBTC15M` == PMUS `cpc-btc-updown-15m` (96/96 exact match, `$0.000000` diff)
//! - Kalshi `KXETH15M` == PMUS `cpceth-eth-updown-15m` (96/96 exact match, `$0.000000` diff)
//! - Kalshi `KXSOL15M` == PMUS `cpcsol-sol-updown-15m` (96/96 exact match, `$0.000000` diff)
//!
//! Strictly excludes `KXXRP15M` (verified 4dp vs 5dp mismatch).
//!
//! Both `--mode paper` and `--mode live` execute the exact same live market discovery, `Z*` state
//! stepping, Coinbase quietness filter, `exact::certificate::check_certified_floor`,
//! `exact::funding::check_sequence_prefix_funded`, `exact::authority::check_live_dispatch_authorized`,
//! and durable `Receipt::sync()` path; ONLY `--mode live` transmits signed `POST`/`DELETE` writes.

use std::collections::BTreeMap;
use std::fs::OpenOptions;
use std::io::Write as _;
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant as MonoInstant};

use dataset::objects::SubjectId;
use exact::certificate::{check_binary_kl_risk_budget, check_certified_floor, CheckerVerdict};
use exact::funding::{
    check_sequence_prefix_funded, fee_and_worst_prefix, FundingStep, SequenceFundingVerdict, Side,
};
use exact::num::{Cmp, Q};
use latent::bundle::WeightBundle;
use latent::engine::{LatentEngine, PrimarySourceContext, StrikeGeometry};
use latent::query::{AnswerEnclosure, LatentAnswer, LatentQuery};
use latent::state::LatentState;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use tape::receipt::{Clock, Receipt};

use crate::engine::controller::{
    evaluate_certified_cross_venue_pair, hex32, ledger_from_balances, reconcile_live_balances,
    step_latent_trade_observation, step_latent_trade_observation_with_context, VenueTouch,
    VerbatimIdenticalPair, RULE_EQUIV_DIGEST_HEX_LEN,
};
use crate::engine::ledger::{format_decimal_q_lossy, parse_decimal_q, DeskLedger};
use crate::engine::live_order::{
    dispatch_cancel_may_send, dispatch_order_may_send, next_client_order_id, now_unix_ns,
    parse_rfc3339_utc_ns, AuthorityGate, CancelRequest, CertificateInputs, LiveSigners,
    OrderProposal, TimeInForce,
};
use crate::engine::rows_loader::CanonicalRows;

pub const COINBASE_EXCHANGE_HOST: &str = "api.exchange.coinbase.com";
/// Verified SHA-256 digest of `docs/local/audits/code-review/2026-12-07-crossvenue-legging-calibration.md`
/// binding the 288/288 verbatim rulebook equivalence + 27-minute live empirical calibration.
pub const VERBATIM_15M_CALIBRATION_SHA256: &str =
    "92b13134514736669570f4c145ba60c99909d0290c9f149161f29ea09d24c53d";

fn f64_to_f32_total(v: f64) -> f32 {
    match format!("{v:.6}").parse::<f32>() {
        Ok(x) if x.is_finite() => x,
        Ok(_) | Err(_) => 0.0,
    }
}

fn usize_to_f64_total(v: usize) -> f64 {
    match u32::try_from(v) {
        Ok(u) => f64::from(u),
        Err(_) => f64::from(u32::MAX),
    }
}

fn u64_to_f32_total(v: u64) -> f32 {
    match format!("{v}").parse::<f32>() {
        Ok(x) if x.is_finite() => x,
        Ok(_) | Err(_) => 0.0,
    }
}

fn i128_to_f64_total(v: i128) -> f64 {
    match format!("{v}").parse::<f64>() {
        Ok(x) if x.is_finite() => x,
        Ok(_) | Err(_) => 0.0,
    }
}

fn u128_to_f64_total(v: u128) -> f64 {
    match format!("{v}").parse::<f64>() {
        Ok(x) if x.is_finite() => x,
        Ok(_) | Err(_) => 1.0,
    }
}

/// Runtime configuration for the continuous cross-venue + `Z*` engine.
#[derive(Clone, Debug)]
pub struct LiveCrossVenueConfig {
    pub live_mode: bool,
    pub duration_secs: u64,
    pub poll_interval_ms: u64,
    pub order_qty: String,
    pub min_certified_floor_usd: String,
    pub maker_slippage_buffer_usd: String,
    pub legging_uncertainty_d: String,
    pub max_unhedged_downside_usd: String,
    pub min_opposite_depth: String,
    pub coinbase_quiet_bps: f64,
    pub min_secs_to_close: u64,
    pub allow_maker_hedge: bool,
    /// Calibrated per `2026-12-07-crossvenue-legging-calibration.md`: restrict maker-hedge to
    /// upfront-cash-positive `PMUS Maker ($0) -> Kalshi Taker` (`+0.466c` @ 100ms, 0 depletions).
    pub pmus_maker_only: bool,
}

impl Default for LiveCrossVenueConfig {
    fn default() -> Self {
        Self {
            live_mode: false,
            duration_secs: 180,
            poll_interval_ms: 250,
            order_qty: "5".to_owned(),
            min_certified_floor_usd: "0.025".to_owned(),
            maker_slippage_buffer_usd: "0.005".to_owned(),
            legging_uncertainty_d: "0.005".to_owned(),
            max_unhedged_downside_usd: "5.00".to_owned(),
            min_opposite_depth: "50".to_owned(),
            coinbase_quiet_bps: 1.5,
            min_secs_to_close: 300,
            allow_maker_hedge: true,
            pmus_maker_only: true,
        }
    }
}

/// Asset specification for verbatim-verified 15-minute identical payoff pairs.
struct IdenticalAssetSpec {
    asset: &'static str,
    kalshi_series: &'static str,
    pmus_slug_prefix: &'static str,
    coinbase_product: &'static str,
}

const VERBATIM_IDENTICAL_15M_ASSETS: &[IdenticalAssetSpec] = &[
    IdenticalAssetSpec {
        asset: "BTC",
        kalshi_series: "KXBTC15M",
        pmus_slug_prefix: "cpc-btc-updown-15m",
        coinbase_product: "BTC-USD",
    },
    IdenticalAssetSpec {
        asset: "ETH",
        kalshi_series: "KXETH15M",
        pmus_slug_prefix: "cpceth-eth-updown-15m",
        coinbase_product: "ETH-USD",
    },
    IdenticalAssetSpec {
        asset: "SOL",
        kalshi_series: "KXSOL15M",
        pmus_slug_prefix: "cpcsol-sol-updown-15m",
        coinbase_product: "SOL-USD",
    },
];

/// Convert Kalshi `open_time` (`"2026-12-07T08:00:00Z"`) into PMUS slug suffix
/// (`"2026-12-07-0800z"`). Returns `Err` on unexpected format (zero silent guessing).
pub fn kalshi_open_time_to_pmus_suffix(open_time: &str) -> Result<String, String> {
    let stripped = open_time
        .trim()
        .strip_suffix('Z')
        .ok_or_else(|| format!("Kalshi open_time must end in Z: {open_time:?}"))?;
    let (date_part, time_part) = stripped
        .split_once('T')
        .ok_or_else(|| format!("Kalshi open_time missing T: {open_time:?}"))?;
    let mut tparts = time_part.split(':');
    let hh = tparts
        .next()
        .ok_or_else(|| format!("missing hour in {open_time:?}"))?;
    let mm = tparts
        .next()
        .ok_or_else(|| format!("missing minute in {open_time:?}"))?;
    if date_part.len() != 10 || hh.len() != 2 || mm.len() != 2 {
        return Err(format!("unexpected Kalshi open_time shape: {open_time:?}"));
    }
    Ok(format!("{date_part}-{hh}{mm}z"))
}

struct KalshiOpen15m {
    ticker: String,
    open_time: String,
    close_time: String,
    floor_strike: Option<f64>,
    exchange_index: u64,
    best_bid_yes: String,
    best_bid_qty: String,
    best_ask_yes: String,
    best_ask_qty: String,
}

fn parse_kalshi_ob_best_yes_bid_ask(ob_json: &Value) -> Option<(String, String, String, String)> {
    let ob = ob_json
        .get("orderbook_fp")
        .or_else(|| ob_json.get("orderbook"))?;
    let yes_arr = ob.get("yes_dollars").and_then(Value::as_array)?;
    let no_arr = ob.get("no_dollars").and_then(Value::as_array)?;
    let best_yes = yes_arr.last()?.as_array()?;
    let best_no = no_arr.last()?.as_array()?;
    if best_yes.len() < 2 || best_no.len() < 2 {
        return None;
    }
    let yb_px = best_yes[0].as_str()?.to_owned();
    let yb_qty = best_yes[1].as_str()?.to_owned();
    let nb_px_str = best_no[0].as_str()?;
    let nb_qty = best_no[1].as_str()?.to_owned();
    let nb_q = match parse_decimal_q(nb_px_str) {
        Ok(q) => q,
        Err(_) => return None,
    };
    let ya_q = Q::one().sub(&nb_q);
    if !ya_q.is_positive() {
        return None;
    }
    let ya_px = format_decimal_q_lossy(&ya_q, 4);
    Some((yb_px, yb_qty, ya_px, nb_qty))
}

fn fetch_kalshi_open_15m(
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
    series: &str,
) -> Result<Option<KalshiOpen15m>, String> {
    let path = format!("/trade-api/v2/markets?series_ticker={series}&status=open&limit=2");
    let resp = signers.signed_get(receipt, clock.clone(), "kalshi", &path)?;
    if resp.status != 200 {
        return Err(format!("Kalshi open markets HTTP {}", resp.status));
    }
    let val: Value =
        serde_json::from_slice(&resp.body).map_err(|e| format!("parse kalshi markets: {e}"))?;
    let Some(m) = val
        .get("markets")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
    else {
        return Ok(None);
    };
    let Some(ticker) = m.get("ticker").and_then(Value::as_str) else {
        return Ok(None);
    };
    let Some(open_time) = m.get("open_time").and_then(Value::as_str) else {
        return Ok(None);
    };
    let Some(close_time) = m.get("close_time").and_then(Value::as_str) else {
        return Ok(None);
    };
    let exchange_index = m
        .get("exchange_index")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("Kalshi market {ticker} missing exchange_index"))?;
    let floor_strike = m.get("floor_strike").and_then(Value::as_f64);

    let ob_path = format!("/trade-api/v2/markets/{ticker}/orderbook?depth=3");
    let ob_resp = signers.signed_get(receipt, clock, "kalshi", &ob_path)?;
    if ob_resp.status != 200 {
        return Err(format!("Kalshi orderbook {ticker} HTTP {}", ob_resp.status));
    }
    let ob_val: Value =
        serde_json::from_slice(&ob_resp.body).map_err(|e| format!("parse kalshi ob: {e}"))?;
    let Some((yb, ybq, ya, yaq)) = parse_kalshi_ob_best_yes_bid_ask(&ob_val) else {
        return Ok(None);
    };
    Ok(Some(KalshiOpen15m {
        ticker: ticker.to_owned(),
        open_time: open_time.to_owned(),
        close_time: close_time.to_owned(),
        floor_strike,
        exchange_index,
        best_bid_yes: yb,
        best_bid_qty: ybq,
        best_ask_yes: ya,
        best_ask_qty: yaq,
    }))
}

fn fetch_pmus_open_book(
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
    slug: &str,
) -> Result<Option<(String, String, String, String)>, String> {
    let path = format!("/v1/markets/{slug}/book");
    let resp = signers.signed_get(receipt, clock, "pmus", &path)?;
    if resp.status != 200 {
        return Ok(None);
    }
    let val: Value =
        serde_json::from_slice(&resp.body).map_err(|e| format!("parse pmus book: {e}"))?;
    let Some(md) = val.get("marketData") else {
        return Ok(None);
    };
    if md.get("state").and_then(Value::as_str) != Some("MARKET_STATE_OPEN") {
        return Ok(None);
    }
    let Some(b0) = md
        .get("bids")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
    else {
        return Ok(None);
    };
    let Some(a0) = md
        .get("offers")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
    else {
        return Ok(None);
    };
    let Some(bp) = b0.get("px").and_then(|p| p.get("value")).and_then(Value::as_str) else {
        return Ok(None);
    };
    let Some(bq) = b0.get("qty").and_then(Value::as_str) else {
        return Ok(None);
    };
    let Some(ap) = a0.get("px").and_then(|p| p.get("value")).and_then(Value::as_str) else {
        return Ok(None);
    };
    let Some(aq) = a0.get("qty").and_then(Value::as_str) else {
        return Ok(None);
    };
    Ok(Some((
        bp.to_owned(),
        bq.to_owned(),
        ap.to_owned(),
        aq.to_owned(),
    )))
}

fn fetch_coinbase_mid(
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
    product: &str,
) -> Result<Option<f64>, String> {
    let path = format!("/products/{product}/ticker");
    let resp = signers.public_get(receipt, clock, "coinbase", COINBASE_EXCHANGE_HOST, &path)?;
    if resp.status != 200 {
        return Ok(None);
    }
    let val: Value =
        serde_json::from_slice(&resp.body).map_err(|e| format!("parse coinbase ticker: {e}"))?;
    let bid_s = val.get("bid").and_then(Value::as_str);
    let ask_s = val.get("ask").and_then(Value::as_str);
    match (bid_s, ask_s) {
        (Some(b), Some(a)) => match (b.parse::<f64>(), a.parse::<f64>()) {
            (Ok(bf), Ok(af)) if bf > 0.0 && af > 0.0 => Ok(Some(0.5 * (bf + af))),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// Active live/paper resting Leg-1 order awaiting fill or Coinbase/spread cancel.
struct ActiveMakerLeg {
    pair_id: String,
    asset: String,
    order_id: String,
    venue: String,
    instrument_id: String,
    maker_leg: OrderProposal,
    hedge_leg: OrderProposal,
    certified_floor_usd: Q,
    placed_at: MonoInstant,
    close_ns: u64,
}

/// Fetch authoritative Kalshi series fee multipliers `(maker_mult, taker_mult)` directly from
/// `GET /trade-api/v2/series/{series}` (`sierra-prelive-0f4e914.md` §4/§6 — NEVER hardcode `"0"` for taker!).
fn fetch_kalshi_series_fee_multipliers(
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
    series: &str,
) -> Result<(String, String), String> {
    let path = format!("/trade-api/v2/series/{series}");
    let resp = signers.signed_get(receipt, clock, "kalshi", &path)?;
    if resp.status != 200 {
        return Err(format!("Kalshi series {series} returned HTTP {}", resp.status));
    }
    let val: Value =
        serde_json::from_slice(&resp.body).map_err(|e| format!("parse kalshi series {series}: {e}"))?;
    let s = val
        .get("series")
        .ok_or_else(|| format!("Kalshi series {series} missing `series` object"))?;
    let fee_type = s
        .get("fee_type")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("Kalshi series {series} missing `fee_type`"))?;
    let mult_str = match s.get("fee_multiplier") {
        Some(Value::Number(n)) => n.to_string(),
        Some(Value::String(st)) => st.clone(),
        _ => return Err(format!("Kalshi series {series} missing `fee_multiplier`")),
    };
    let mult_q = parse_decimal_q(&mult_str)?;
    if !mult_q.is_positive() {
        return Err(format!("Kalshi series {series} has non-positive fee_multiplier {mult_str:?}"));
    }
    match fee_type {
        "quadratic" => Ok(("0".to_owned(), mult_str)),
        "quadratic_with_maker_fees" => Ok((mult_str.clone(), mult_str)),
        other => Err(format!("unsupported Kalshi series fee_type {other:?} on {series}")),
    }
}

/// Evaluate non-atomic Tier-1 Taker-Taker IOC pair across two separate venues.
/// Leg 1 is honestly classified as `BinaryKlRiskBudget` (checking BOTH completed-pair surplus,
/// opposite touch depth >= max(50, 5*qty), AND single-leg risk-budgeted edge under
/// `legging_uncertainty_d` & `max_unhedged_downside_usd`); Leg 2 is classified as
/// `CertifiedHedgeOfOpenLot` verified against confirmed Leg 1 fill!
#[allow(clippy::too_many_arguments)]
fn check_instant_taker_taker(
    pair: &VerbatimIdenticalPair,
    rows: &CanonicalRows,
    qty: &Q,
    min_floor_usd: &Q,
    legging_uncertainty_d: &Q,
    max_unhedged_downside_usd: &Q,
    min_opposite_depth: &Q,
    seq: u64,
) -> Result<Option<(OrderProposal, OrderProposal, Q)>, String> {
    if pair.rule_equivalence_digest.len() != RULE_EQUIV_DIGEST_HEX_LEN
        || !pair
            .rule_equivalence_digest
            .bytes()
            .all(|b| b.is_ascii_hexdigit())
    {
        return Ok(None);
    }
    let ask_a = parse_decimal_q(&pair.venue_a.best_ask_yes)?;
    let bid_a = parse_decimal_q(&pair.venue_a.best_bid_yes)?;
    let ask_b = parse_decimal_q(&pair.venue_b.best_ask_yes)?;
    let bid_b = parse_decimal_q(&pair.venue_b.best_bid_yes)?;
    let ask_qty_a = parse_decimal_q(&pair.venue_a.best_ask_qty)?;
    let bid_qty_a = parse_decimal_q(&pair.venue_a.best_bid_qty)?;
    let ask_qty_b = parse_decimal_q(&pair.venue_b.best_ask_qty)?;
    let bid_qty_b = parse_decimal_q(&pair.venue_b.best_bid_qty)?;
    let five_qty = qty.mul(&parse_decimal_q("5")?);
    let req_depth = match min_opposite_depth.compare(&five_qty) {
        Cmp::Greater | Cmp::Equal => min_opposite_depth.clone(),
        Cmp::Less => five_qty,
    };
    let tma = parse_decimal_q(&pair.venue_a.taker_fee_multiplier)?;
    let tmb = parse_decimal_q(&pair.venue_b.taker_fee_multiplier)?;
    let ta = rows.fee_schedule(&pair.venue_a.taker_fee_rule, &tma)?;
    let tb = rows.fee_schedule(&pair.venue_b.taker_fee_rule, &tmb)?;

    // Dir 1: Buy YES on A @ ask_a + Sell YES (Buy NO) on B @ bid_b (outlay 1 - bid_b)
    // Dir 2: Buy YES on B @ ask_b + Sell YES (Buy NO) on A @ bid_a (outlay 1 - bid_a)
    let dirs = [
        (&pair.venue_a, Side::Buy, ask_a, ask_qty_a, ta.clone(), &pair.venue_b, Side::Sell, bid_b.clone(), bid_qty_b, tb.clone(), bid_b),
        (&pair.venue_b, Side::Buy, ask_b, ask_qty_b, tb, &pair.venue_a, Side::Sell, bid_a.clone(), bid_qty_a, ta, bid_a),
    ];
    for (idx, (v1, s1, p1, d1, f1, v2, s2, p2, d2, f2, opp_yes)) in dirs.into_iter().enumerate() {
        if matches!(d1.compare(&req_depth), Cmp::Less) || matches!(d2.compare(&req_depth), Cmp::Less)
        {
            continue;
        }
        if !p1.is_positive()
            || !matches!(p1.compare(&Q::one()), Cmp::Less)
            || !p2.is_positive()
            || !matches!(p2.compare(&Q::one()), Cmp::Less)
        {
            continue;
        }
        let uo1 = match s1 {
            Side::Buy => p1.clone(),
            Side::Sell => Q::one().sub(&p1),
        };
        let uo2 = match s2 {
            Side::Buy => p2.clone(),
            Side::Sell => Q::one().sub(&p2),
        };
        let wf1 = fee_and_worst_prefix(&f1, &p1, qty).worst_prefix_fee;
        let wf2 = fee_and_worst_prefix(&f2, &p2, qty).worst_prefix_fee;
        let cost = qty.mul(&uo1).add(&qty.mul(&uo2)).add(&wf1).add(&wf2);
        let worlds = [qty.clone(), qty.clone()];
        let verdict = check_certified_floor(&worlds, &cost, min_floor_usd);
        let leg1_rb = check_binary_kl_risk_budget(
            &opp_yes,
            legging_uncertainty_d,
            s1,
            &p1,
            qty,
            &wf1,
            min_floor_usd,
            max_unhedged_downside_usd,
        );
        if !matches!(leg1_rb, CheckerVerdict::RiskBudgetedEstablished { .. }) {
            continue;
        }
        if let CheckerVerdict::CertifiedEstablished { certified_floor } = &verdict {
            let leg1_id = next_client_order_id(&format!("semarb-xvtt-{seq}-{idx}-1"));
            let leg1 = OrderProposal {
                client_order_id: leg1_id.clone(),
                account_key: v1.account_key.clone(),
                route_key: format!("{}:{}", v1.venue, v1.protocol),
                protocol: v1.protocol.clone(),
                step: "create_order".to_owned(),
                instrument_id: v1.instrument_id.clone(),
                settlement_group_id: pair.pair_id.clone(),
                side: s1,
                limit_price: p1,
                qty: qty.clone(),
                time_in_force: TimeInForce::Ioc,
                post_only: false,
                reduce_only: false,
                exchange_index: v1.exchange_index,
                fee_schedule: f1,
                lineage_classes: vec![
                    "public.market_data".to_owned(),
                    "publisher.reference".to_owned(),
                ],
                certificate: CertificateInputs::BinaryKlRiskBudget {
                    p_emp: opp_yes,
                    pinsker_outer_d: legging_uncertainty_d.clone(),
                    min_required_edge: min_floor_usd.clone(),
                    max_downside_budget: max_unhedged_downside_usd.clone(),
                },
            };
            let leg2 = OrderProposal {
                client_order_id: next_client_order_id(&format!("semarb-xvtt-{seq}-{idx}-2")),
                account_key: v2.account_key.clone(),
                route_key: format!("{}:{}", v2.venue, v2.protocol),
                protocol: v2.protocol.clone(),
                step: "create_order".to_owned(),
                instrument_id: v2.instrument_id.clone(),
                settlement_group_id: pair.pair_id.clone(),
                side: s2,
                limit_price: p2,
                qty: qty.clone(),
                time_in_force: TimeInForce::Ioc,
                post_only: false,
                reduce_only: false,
                exchange_index: v2.exchange_index,
                fee_schedule: f2,
                lineage_classes: vec![
                    "public.market_data".to_owned(),
                    "publisher.reference".to_owned(),
                ],
                certificate: CertificateInputs::CertifiedHedgeOfOpenLot {
                    prior_lot_id: leg1_id,
                    min_required_floor: min_floor_usd.clone(),
                },
            };
            return Ok(Some((leg1, leg2, certified_floor.clone())));
        }
    }
    Ok(None)
}

fn check_both_legs_funded(
    ledger: &DeskLedger,
    leg1: &OrderProposal,
    leg2: &OrderProposal,
) -> bool {
    let check_one = |leg: &OrderProposal| -> bool {
        let Some(acct) = ledger.accounts.get(&leg.account_key) else {
            return false;
        };
        let step = FundingStep {
            buy_only_venue: acct.buy_only,
            side: leg.side,
            limit_price: leg.limit_price.clone(),
            qty: leg.qty.clone(),
            schedule: leg.fee_schedule.clone(),
        };
        matches!(
            check_sequence_prefix_funded(&acct.free_cash, &[step]),
            SequenceFundingVerdict::FundedSequence { .. }
        )
    };
    check_one(leg1) && check_one(leg2)
}

fn parse_order_id_from_response(venue: &str, body: &str) -> Option<String> {
    let val: Value = match serde_json::from_str(body) {
        Ok(v) => v,
        Err(_) => return None,
    };
    match venue {
        "kalshi" => val
            .get("order")
            .and_then(|o| o.get("order_id"))
            .and_then(Value::as_str)
            .map(str::to_owned),
        "pmus" => val
            .get("id")
            .or_else(|| val.get("orderId"))
            .and_then(Value::as_str)
            .map(str::to_owned),
        _ => None,
    }
}

/// Authoritative single-order status & cumulative fill read-back on Kalshi (`GET /trade-api/v2/portfolio/orders/{id}?subaccount=0`)
/// and Polymarket US (`GET /v2/order/{id}`). Fails closed (`Err`) on HTTP errors or unknown schemas
/// — NEVER guesses `filled == 0` when an order disappears from an open-orders list!
fn check_live_order_filled_qty(
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
    venue: &str,
    order_id: &str,
) -> Result<(bool, Q), String> {
    match venue {
        "kalshi" => {
            let path = format!("/trade-api/v2/portfolio/orders/{order_id}?subaccount=0");
            let resp = signers.signed_get(receipt, clock, "kalshi", &path)?;
            if resp.status != 200 {
                return Err(format!(
                    "Kalshi order lookup {order_id} returned HTTP {}",
                    resp.status
                ));
            }
            let val: Value = serde_json::from_slice(&resp.body)
                .map_err(|e| format!("parse kalshi order status: {e}"))?;
            let ord = val
                .get("order")
                .ok_or_else(|| format!("Kalshi order lookup {order_id} missing `order` object"))?;
            let status = ord
                .get("status")
                .and_then(Value::as_str)
                .ok_or_else(|| format!("Kalshi order {order_id} missing `status`"))?;
            let fill_str = match ord.get("fill_count_fp").and_then(Value::as_str) {
                Some(s) => s.to_owned(),
                None => match ord.get("fill_count").and_then(Value::as_u64) {
                    Some(n) => n.to_string(),
                    None => {
                        return Err(format!("Kalshi order {order_id} missing fill_count_fp"));
                    }
                },
            };
            let filled = parse_decimal_q(&fill_str)?;
            let is_terminal = match status {
                "resting" => false,
                "executed" | "canceled" => true,
                other => return Err(format!("unknown Kalshi order status {other:?}")),
            };
            Ok((is_terminal, filled))
        }
        "pmus" => {
            let path = format!("/v2/order/{order_id}");
            let resp = signers.signed_get(receipt, clock, "pmus", &path)?;
            if resp.status != 200 {
                return Err(format!(
                    "PMUS order lookup {order_id} returned HTTP {}",
                    resp.status
                ));
            }
            let val: Value = serde_json::from_slice(&resp.body)
                .map_err(|e| format!("parse pmus order status: {e}"))?;
            let ord = val
                .get("order")
                .ok_or_else(|| format!("PMUS order lookup {order_id} missing `order` object"))?;
            let state = ord
                .get("state")
                .and_then(Value::as_str)
                .ok_or_else(|| format!("PMUS order {order_id} missing `state`"))?;
            let filled = match ord.get("cumQuantity") {
                Some(Value::String(s)) => parse_decimal_q(s)?,
                Some(Value::Number(n)) => parse_decimal_q(&n.to_string())?,
                Some(_) | None => {
                    return Err(format!(
                        "PMUS order {order_id} missing or non-numeric `cumQuantity`"
                    ));
                }
            };
            let is_terminal = match state {
                "ORDER_STATE_NEW"
                | "ORDER_STATE_PENDING_NEW"
                | "ORDER_STATE_PENDING_RISK"
                | "ORDER_STATE_PARTIALLY_FILLED"
                | "ORDER_STATE_PENDING_REPLACE"
                | "ORDER_STATE_PENDING_CANCEL" => false,
                "ORDER_STATE_FILLED"
                | "ORDER_STATE_CANCELED"
                | "ORDER_STATE_REJECTED"
                | "ORDER_STATE_EXPIRED"
                | "ORDER_STATE_REPLACED" => true,
                other => return Err(format!("unknown PMUS order state {other:?}")),
            };
            Ok((is_terminal, filled))
        }
        other => Err(format!("unknown venue {other:?}")),
    }
}

/// Dispatch Leg-2 IOC hedge against an ALREADY-CONFIRMED-FILLED `prior_lot_id` and finalize
/// its actual venue-confirmed fill quantity on `ledger` (`finalize_hedge_lot`)!
///
/// If the hedge IOC returns terminal zero fill, `finalize_hedge_lot(..., Q::zero())` releases
/// `pending_hedge_qty` on `prior_lot_id` cleanly so a replacement hedge can immediately execute!
/// Returns `Ok(actual_hedge_filled_qty)`.
#[allow(clippy::too_many_arguments)]
fn dispatch_confirmed_hedge(
    base_hedge: &OrderProposal,
    prior_lot_id: &str,
    unhedged_qty: &Q,
    max_unhedged_downside: &Q,
    gate: &mut AuthorityGate,
    ledger: &mut DeskLedger,
    receipt: &Receipt,
    clock: Clock,
    live_signers: Option<&LiveSigners>,
) -> Result<Q, String> {
    let mut hedge = base_hedge.clone();
    hedge.client_order_id = next_client_order_id("semarb-xvh");
    hedge.qty = unhedged_qty.clone();
    hedge.certificate = CertificateInputs::CertifiedHedgeOfOpenLot {
        prior_lot_id: prior_lot_id.to_owned(),
        min_required_floor: Q::zero(),
    };
    let out = match dispatch_order_may_send(
        &hedge,
        gate,
        ledger,
        receipt,
        clock.clone(),
        now_unix_ns(),
        live_signers,
    ) {
        Ok(o) => o,
        Err(_) => {
            // Adverse slippage beyond `$1.00` total pair cost: route honestly as RiskReducingHedgeOfOpenLot!
            hedge.client_order_id = next_client_order_id("semarb-xvh-rr");
            hedge.certificate = CertificateInputs::RiskReducingHedgeOfOpenLot {
                prior_lot_id: prior_lot_id.to_owned(),
                max_locked_loss: max_unhedged_downside.clone(),
            };
            dispatch_order_may_send(
                &hedge,
                gate,
                ledger,
                receipt,
                clock.clone(),
                now_unix_ns(),
                live_signers,
            )?
        }
    };

    // Reconcile actual IOC hedge fill BEFORE finalizing `pending_hedge_qty` -> `filled_hedge_qty`!
    match live_signers {
        None => {
            ledger.finalize_hedge_lot(&hedge.client_order_id, unhedged_qty.clone())?;
            Ok(unhedged_qty.clone())
        }
        Some(signers) => {
            let h_venue = if hedge.protocol == "kalshi.clob" {
                "kalshi"
            } else {
                "pmus"
            };
            let Some(body) = &out.wire_body else {
                return Err(format!("hedge {} ack missing body", hedge.client_order_id));
            };
            let Some(oid) = parse_order_id_from_response(h_venue, body) else {
                return Err(format!(
                    "hedge {} ack missing venue order id",
                    hedge.client_order_id
                ));
            };
            let (is_term, actual_filled) =
                check_live_order_filled_qty(signers, receipt, clock, h_venue, &oid)?;
            if is_term {
                ledger.finalize_hedge_lot(&hedge.client_order_id, actual_filled.clone())?;
                Ok(actual_filled)
            } else {
                Err(format!(
                    "IOC hedge {oid} reported non-terminal status after POST"
                ))
            }
        }
    }
}

/// Summary report emitted at the end of a live or paper cross-venue run.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiveCrossVenueSummary {
    pub mode: String,
    pub rows_version_sha256: String,
    pub bundle_digest_sha256: String,
    pub cycles_completed: u64,
    pub slices_observed: u64,
    pub quiet_slices: u64,
    pub taker_taker_certified_count: u64,
    pub maker_hedge_certified_count: u64,
    pub orders_dispatched: u64,
    pub hedges_completed: u64,
    pub cancels_issued: u64,
    pub start_balances_usd: BTreeMap<String, String>,
    pub end_balances_usd: BTreeMap<String, String>,
    pub ledger_realized_pnl_usd: String,
    pub ledger_full_denom_floor_usd: String,
    pub conservation_verified: bool,
    pub elapsed_secs: u64,
}

/// Run the live or paper continuous cross-venue certified-hedge + `Z*` + Coinbase-lead engine.
#[allow(clippy::too_many_arguments)]
pub fn run_live_crossvenue_loop(
    cfg: &LiveCrossVenueConfig,
    rows: &CanonicalRows,
    bundle: &WeightBundle,
    gate: &mut AuthorityGate,
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
    event_log_path: Option<&Path>,
) -> Result<LiveCrossVenueSummary, String> {
    let started = MonoInstant::now();
    let start_balances = reconcile_live_balances(signers, receipt, clock.clone())?;
    if !start_balances.contains_key("kalshi:shard2") || !start_balances.contains_key("pmus:retail")
    {
        return Err("both kalshi:shard2 and pmus:retail balances are required".to_owned());
    }
    let mut ledger = ledger_from_balances(&start_balances);
    let mut start_bal_fmt = BTreeMap::new();
    for (k, v) in &start_balances {
        start_bal_fmt.insert(k.clone(), format_decimal_q_lossy(v, 6));
    }

    let engine = LatentEngine::for_off_path_evaluation(bundle.clone());
    let mut z_state = LatentState::empty(
        bundle.manifest().spec,
        bundle.manifest().information_term.clone(),
    )
    .map_err(|e| format!("LatentState::empty: {e}"))?;

    let qty = parse_decimal_q(&cfg.order_qty)?;
    let min_floor = parse_decimal_q(&cfg.min_certified_floor_usd)?;
    let slip_buf = parse_decimal_q(&cfg.maker_slippage_buffer_usd)?;
    let maker_req_floor = min_floor.add(&slip_buf);
    let legging_d = parse_decimal_q(&cfg.legging_uncertainty_d)?;
    let max_unhedged_downside = parse_decimal_q(&cfg.max_unhedged_downside_usd)?;
    let min_opposite_depth = parse_decimal_q(&cfg.min_opposite_depth)?;

    let mut prev_cb_mid: BTreeMap<String, f64> = BTreeMap::new();
    let mut cb_history_60s: BTreeMap<String, Vec<(u64, f64)>> = BTreeMap::new();
    let mut kalshi_fee_mult_cache: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut active_makers: BTreeMap<String, ActiveMakerLeg> = BTreeMap::new();

    let mut cycles: u64 = 0;
    let mut slices_observed: u64 = 0;
    let mut quiet_slices: u64 = 0;
    let mut tt_count: u64 = 0;
    let mut mh_count: u64 = 0;
    let mut orders_dispatched: u64 = 0;
    let mut hedges_completed: u64 = 0;
    let mut cancels_issued: u64 = 0;
    let mut seq_counter: u64 = 1;

    let log_event = |ev: &Value| {
        if let Some(p) = event_log_path {
            if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(p) {
                if let Ok(line) = serde_json::to_string(ev) {
                    let _ = writeln!(f, "{line}");
                }
            }
        }
    };

    while started.elapsed() < Duration::from_secs(cfg.duration_secs) {
        cycles += 1;
        let cycle_ns = now_unix_ns();

        for spec in VERBATIM_IDENTICAL_15M_ASSETS {
            // 1. Coinbase real-time lead spot mid + rolling quietness check.
            let cb_mid = match fetch_coinbase_mid(signers, receipt, clock.clone(), spec.coinbase_product) {
                Ok(Some(m)) => m,
                Ok(None) | Err(_) => continue,
            };
            let move_bps = match prev_cb_mid.get(spec.coinbase_product) {
                Some(&prev) if prev > 0.0 => ((cb_mid - prev).abs() / prev) * 10_000.0,
                _ => 0.0,
            };
            prev_cb_mid.insert(spec.coinbase_product.to_owned(), cb_mid);
            let hist = cb_history_60s
                .entry(spec.coinbase_product.to_owned())
                .or_default();
            hist.push((cycle_ns, cb_mid));
            hist.retain(|(t, _)| *t + 60_000_000_000 >= cycle_ns);
            let avg_60s = {
                let mut sum = 0.0f64;
                for &(_, p) in hist.iter() {
                    sum += p;
                }
                sum / usize_to_f64_total(hist.len().max(1))
            };
            let realized_vol_bps = if hist.len() >= 2 {
                let mut sq_sum = 0.0f64;
                let mut cnt = 0usize;
                for w in hist.windows(2) {
                    if w[0].1 > 0.0 {
                        let r_bps = ((w[1].1 - w[0].1) / w[0].1) * 10_000.0;
                        sq_sum += r_bps * r_bps;
                        cnt += 1;
                    }
                }
                if cnt > 0 {
                    (sq_sum / usize_to_f64_total(cnt)).sqrt()
                } else {
                    5.0
                }
            } else {
                5.0
            };
            let cb_quiet = move_bps <= cfg.coinbase_quiet_bps;

            // Step Z* on Coinbase real-time spot observation.
            let cb_subj = SubjectId::new("coinbase.product", spec.coinbase_product);
            let cb_str = format!("{cb_mid:.4}");
            let _ = step_latent_trade_observation(
                &engine,
                &mut z_state,
                &cb_subj,
                &cb_str,
                "1",
                None,
                cycle_ns,
                seq_counter,
            );
            seq_counter += 1;

            // 2. Fetch Kalshi open 15m market + live orderbook.
            let Ok(Some(km)) = fetch_kalshi_open_15m(signers, receipt, clock.clone(), spec.kalshi_series) else {
                continue;
            };
            let Ok(close_ns) = parse_rfc3339_utc_ns(&km.close_time) else {
                continue;
            };
            let secs_to_close = if close_ns >= cycle_ns {
                (close_ns - cycle_ns) / 1_000_000_000
            } else {
                0
            };
            let Ok(suffix) = kalshi_open_time_to_pmus_suffix(&km.open_time) else {
                continue;
            };
            let pmus_slug = format!("{}-{suffix}", spec.pmus_slug_prefix);

            // 3. Fetch exact matching PMUS live book (requires MARKET_STATE_OPEN).
            let Ok(Some((pb, pbq, pa, paq))) = fetch_pmus_open_book(signers, receipt, clock.clone(), &pmus_slug) else {
                continue;
            };

            slices_observed += 1;
            if cb_quiet {
                quiet_slices += 1;
            }

            // Step Z* v2 with LIVE PrimarySourceContext (Coinbase/CFB spot + 60s rolling Asian
            // moneyness vs governing `floor_strike` + `remaining_secs` + cross-venue mid lead)!
            let k_mid = match (
                km.best_bid_yes.parse::<f64>(),
                km.best_ask_yes.parse::<f64>(),
            ) {
                (Ok(b), Ok(a)) => 0.5 * (b + a),
                _ => 0.5,
            };
            let p_mid = match (pb.parse::<f64>(), pa.parse::<f64>()) {
                (Ok(b), Ok(a)) => 0.5 * (b + a),
                _ => k_mid,
            };
            let ps_ctx = PrimarySourceContext::from_benchmark_and_flow(
                km.floor_strike
                    .filter(|&s| s > 0.0)
                    .map(|strike| StrikeGeometry::GreaterOrEqual {
                        strike: f64_to_f32_total(strike),
                    }),
                Some(f64_to_f32_total(cb_mid)),
                Some(f64_to_f32_total(avg_60s)),
                Some(f64_to_f32_total(realized_vol_bps)),
                Some(u64_to_f32_total(secs_to_close)),
                0.0,
                0.0,
                f64_to_f32_total(((p_mid - k_mid) * 10.0).clamp(-3.0, 3.0)),
                true,
            );
            let k_subj = SubjectId::new("kalshi.market", &km.ticker);
            let k_mid_str = format!("{k_mid:.4}");
            let _ = step_latent_trade_observation_with_context(
                &engine,
                &mut z_state,
                &k_subj,
                &k_mid_str,
                &km.best_bid_qty,
                None,
                cycle_ns,
                seq_counter,
                Some(&ps_ctx),
            );
            seq_counter += 1;
            let p_subj = SubjectId::new("pmus.market", &pmus_slug);
            let p_mid_str = format!("{p_mid:.4}");
            let _ = step_latent_trade_observation_with_context(
                &engine,
                &mut z_state,
                &p_subj,
                &p_mid_str,
                &pbq,
                None,
                cycle_ns,
                seq_counter,
                Some(&ps_ctx),
            );
            seq_counter += 1;

            // Emit non-disturbing Z* v2 probability read for live shadow OOS scoring!
            let zstar_p_yes: Option<f64> = match engine.read(
                &z_state,
                &LatentQuery::CredalDistribution {
                    scope_id: format!("live:{}", km.ticker),
                    subject: k_subj,
                    kl_certificate: None,
                },
                None,
                &AnswerEnclosure::UnboundedOpen,
            ) {
                Ok(r) => match r.raw_learned {
                    LatentAnswer::CredalProbability { point_p_yes, .. } => {
                        Some(i128_to_f64_total(point_p_yes.num()) / u128_to_f64_total(point_p_yes.den().max(1)))
                    }
                    LatentAnswer::Scalar(_)
                    | LatentAnswer::CashCorrespondence(_)
                    | LatentAnswer::Continuation { .. }
                    | LatentAnswer::MoveValue(_)
                    | LatentAnswer::JointScopeAssessment { .. }
                    | LatentAnswer::Proposal(_) => None,
                },
                Err(_) => None,
            };
            if let Some(zp) = zstar_p_yes {
                log_event(&serde_json::json!({
                    "ts_ns": cycle_ns,
                    "kind": "zstar_v2_live_slice",
                    "asset": spec.asset,
                    "kalshi_ticker": km.ticker,
                    "pmus_slug": pmus_slug,
                    "floor_strike": km.floor_strike,
                    "cb_mid": cb_mid,
                    "cb_avg_60s": avg_60s,
                    "cb_move_bps": move_bps,
                    "kalshi_bid": km.best_bid_yes,
                    "kalshi_ask": km.best_ask_yes,
                    "pmus_bid": pb,
                    "pmus_ask": pa,
                    "zstar_p_yes": zp,
                    "secs_to_close": secs_to_close,
                }));
            }

            // Fetch authoritative Kalshi series fee multipliers (cached; fail closed if unavailable!).
            let (k_maker_mult, k_taker_mult) = match kalshi_fee_mult_cache.get(spec.kalshi_series) {
                Some(pair_m) => pair_m.clone(),
                None => {
                    let Ok(pair_m) = fetch_kalshi_series_fee_multipliers(
                        signers,
                        receipt,
                        clock.clone(),
                        spec.kalshi_series,
                    ) else {
                        continue;
                    };
                    kalshi_fee_mult_cache.insert(spec.kalshi_series.to_owned(), pair_m.clone());
                    pair_m
                }
            };

            let pair = VerbatimIdenticalPair {
                pair_id: format!("{}:{}<->{}", spec.asset, km.ticker, pmus_slug),
                rule_equivalence_digest: VERBATIM_15M_CALIBRATION_SHA256.to_owned(),
                venue_a: VenueTouch {
                    venue: "pmus".to_owned(),
                    account_key: "pmus:retail".to_owned(),
                    protocol: "pmus.clob".to_owned(),
                    instrument_id: pmus_slug.clone(),
                    exchange_index: None,
                    best_bid_yes: pb.clone(),
                    best_bid_qty: pbq,
                    best_ask_yes: pa.clone(),
                    best_ask_qty: paq,
                    maker_fee_rule: "pmus_straight_maker".to_owned(),
                    maker_fee_multiplier: "1".to_owned(),
                    taker_fee_rule: "pmus_straight_taker".to_owned(),
                    taker_fee_multiplier: "1".to_owned(),
                },
                venue_b: VenueTouch {
                    venue: "kalshi".to_owned(),
                    account_key: "kalshi:shard2".to_owned(),
                    protocol: "kalshi.clob".to_owned(),
                    instrument_id: km.ticker.clone(),
                    exchange_index: Some(km.exchange_index),
                    best_bid_yes: km.best_bid_yes.clone(),
                    best_bid_qty: km.best_bid_qty,
                    best_ask_yes: km.best_ask_yes.clone(),
                    best_ask_qty: km.best_ask_qty,
                    maker_fee_rule: "kalshi_maker".to_owned(),
                    maker_fee_multiplier: k_maker_mult,
                    taker_fee_rule: "kalshi_taker".to_owned(),
                    taker_fee_multiplier: k_taker_mult,
                },
                coinbase_lead_product: spec.coinbase_product.to_owned(),
                coinbase_quiet_500ms: cb_quiet,
            };

            // 4. Manage any active resting maker leg for this asset FIRST!
            //    NEVER remove from `active_makers` while non-terminal OR while unhedged_qty > 0!
            if let Some(active) = active_makers.get(spec.asset) {
                let must_cancel = !cb_quiet
                    || secs_to_close + 15 < cfg.min_secs_to_close
                    || active.placed_at.elapsed() > Duration::from_secs(20);
                if cfg.live_mode {
                    let (mut is_term, mut filled_qty) = match check_live_order_filled_qty(
                        signers,
                        receipt,
                        clock.clone(),
                        &active.venue,
                        &active.order_id,
                    ) {
                        Ok(res) => res,
                        Err(e) => {
                            let _ = gate.issue_global_stop_on_tape(
                                receipt,
                                clock.clone(),
                                "maker-lookup-fault",
                                &e,
                            );
                            continue;
                        }
                    };
                    if !is_term && (must_cancel || filled_qty.is_positive()) {
                        let cancel_req = CancelRequest {
                            account_key: active.maker_leg.account_key.clone(),
                            route_key: active.maker_leg.route_key.clone(),
                            protocol: active.maker_leg.protocol.clone(),
                            venue_order_id: active.order_id.clone(),
                            instrument_id: active.instrument_id.clone(),
                            lineage_classes: active.maker_leg.lineage_classes.clone(),
                        };
                        if dispatch_cancel_may_send(
                            &cancel_req,
                            gate,
                            receipt,
                            clock.clone(),
                            now_unix_ns(),
                            Some(signers),
                        )
                        .is_ok()
                        {
                            cancels_issued += 1;
                        }
                        if let Ok((t2, f2)) = check_live_order_filled_qty(
                            signers,
                            receipt,
                            clock.clone(),
                            &active.venue,
                            &active.order_id,
                        ) {
                            is_term = t2;
                            filled_qty = f2;
                        }
                    }
                    if filled_qty.is_positive() {
                        ledger
                            .mark_lot_filled(&active.maker_leg.client_order_id, filled_qty.clone())?;
                        let unhedged = ledger.unhedged_filled_qty(&active.maker_leg.client_order_id);
                        if unhedged.is_positive() {
                            let mut live_hedge = active.hedge_leg.clone();
                            let fresh_px_str = if live_hedge.protocol == "pmus.clob" {
                                match live_hedge.side {
                                    Side::Buy => &pa,
                                    Side::Sell => &pb,
                                }
                            } else {
                                match live_hedge.side {
                                    Side::Buy => &km.best_ask_yes,
                                    Side::Sell => &km.best_bid_yes,
                                }
                            };
                            if let Ok(fp) = parse_decimal_q(fresh_px_str) {
                                if fp.is_positive() && matches!(fp.compare(&Q::one()), Cmp::Less) {
                                    live_hedge.limit_price = fp;
                                }
                            }
                            match dispatch_confirmed_hedge(
                                &live_hedge,
                                &active.maker_leg.client_order_id,
                                &unhedged,
                                &max_unhedged_downside,
                                gate,
                                &mut ledger,
                                receipt,
                                clock.clone(),
                                Some(signers),
                            ) {
                                Ok(hedged_now) => {
                                    orders_dispatched += 1;
                                    if hedged_now.is_positive() {
                                        hedges_completed += 1;
                                        log_event(&serde_json::json!({
                                            "ts_ns": now_unix_ns(),
                                            "kind": "maker_fill_hedged",
                                            "pair": active.pair_id,
                                            "asset": active.asset,
                                            "filled_qty": format_decimal_q_lossy(&filled_qty, 4),
                                            "hedged_now": format_decimal_q_lossy(&hedged_now, 4),
                                            "target_floor_usd": format_decimal_q_lossy(&active.certified_floor_usd, 6),
                                            "close_ns": active.close_ns,
                                        }));
                                    }
                                }
                                Err(e) => {
                                    let _ = gate.issue_global_stop_on_tape(
                                        receipt,
                                        clock.clone(),
                                        "hedge-dispatch-fault",
                                        &e,
                                    );
                                }
                            }
                        }
                        // ONLY remove when BOTH terminal on venue AND 100% of filled_qty is hedged!
                        if is_term
                            && ledger
                                .unhedged_filled_qty(&active.maker_leg.client_order_id)
                                .is_zero()
                        {
                            active_makers.remove(spec.asset);
                        }
                        continue;
                    } else if is_term {
                        let _ = ledger.cancel_unfilled_lot(&active.maker_leg.client_order_id);
                        active_makers.remove(spec.asset);
                    }
                } else if must_cancel {
                    let cancel_req = CancelRequest {
                        account_key: active.maker_leg.account_key.clone(),
                        route_key: active.maker_leg.route_key.clone(),
                        protocol: active.maker_leg.protocol.clone(),
                        venue_order_id: active.order_id.clone(),
                        instrument_id: active.instrument_id.clone(),
                        lineage_classes: active.maker_leg.lineage_classes.clone(),
                    };
                    let _ = dispatch_cancel_may_send(
                        &cancel_req,
                        gate,
                        receipt,
                        clock.clone(),
                        now_unix_ns(),
                        None,
                    );
                    let _ = ledger.cancel_unfilled_lot(&active.maker_leg.client_order_id);
                    cancels_issued += 1;
                    active_makers.remove(spec.asset);
                }
            }

            if secs_to_close < cfg.min_secs_to_close {
                continue;
            }

            // 5. Tier 1: Check non-atomic Taker-Taker IOC pair (Leg 1 RiskBudgeted -> verify fill -> Leg 2 CertifiedHedge)!
            if let Some((leg1, leg2, cert_floor)) = check_instant_taker_taker(
                &pair,
                rows,
                &qty,
                &min_floor,
                &legging_d,
                &max_unhedged_downside,
                &min_opposite_depth,
                seq_counter,
            )? {
                tt_count += 1;
                log_event(&serde_json::json!({
                    "ts_ns": cycle_ns,
                    "kind": "taker_taker_pair_candidate",
                    "pair": pair.pair_id,
                    "asset": spec.asset,
                    "completed_pair_floor_usd": format_decimal_q_lossy(&cert_floor, 6),
                    "cb_move_bps": move_bps,
                    "secs_to_close": secs_to_close,
                }));
                if check_both_legs_funded(&ledger, &leg1, &leg2) {
                    let live_opt = if cfg.live_mode { Some(signers) } else { None };
                    if let Ok(out1) = dispatch_order_may_send(
                        &leg1,
                        gate,
                        &mut ledger,
                        receipt,
                        clock.clone(),
                        now_unix_ns(),
                        live_opt,
                    ) {
                        orders_dispatched += 1;
                        let leg1_filled = if cfg.live_mode {
                            let v1 = if leg1.protocol == "kalshi.clob" {
                                "kalshi"
                            } else {
                                "pmus"
                            };
                            let oid1 = match &out1.wire_body {
                                Some(b) => match parse_order_id_from_response(v1, b) {
                                    Some(id) => id,
                                    None => leg1.client_order_id.clone(),
                                },
                                None => leg1.client_order_id.clone(),
                            };
                            match check_live_order_filled_qty(
                                signers,
                                receipt,
                                clock.clone(),
                                v1,
                                &oid1,
                            ) {
                                Ok((is_t, fq)) => {
                                    if is_t && fq.is_zero() {
                                        let _ = ledger.cancel_unfilled_lot(&leg1.client_order_id);
                                    }
                                    fq
                                }
                                Err(e) => {
                                    // Fail closed on IOC read failure: issue durable global stop!
                                    let _ = gate.issue_global_stop_on_tape(
                                        receipt,
                                        clock.clone(),
                                        "ioc-leg1-read-fault",
                                        &e,
                                    );
                                    Q::zero()
                                }
                            }
                        } else {
                            leg1.qty.clone()
                        };
                        if leg1_filled.is_positive() {
                            ledger.mark_lot_filled(&leg1.client_order_id, leg1_filled.clone())?;
                            if let Ok(hedged_now) = dispatch_confirmed_hedge(
                                &leg2,
                                &leg1.client_order_id,
                                &leg1_filled,
                                &max_unhedged_downside,
                                gate,
                                &mut ledger,
                                receipt,
                                clock.clone(),
                                live_opt,
                            ) {
                                orders_dispatched += 1;
                                if hedged_now.is_positive() {
                                    hedges_completed += 1;
                                }
                            }
                        }
                    }
                }
                continue;
            }

            // 6. Tier 2: Check Maker-Hedge when Coinbase is quiet and no active maker leg!
            if cfg.allow_maker_hedge && cb_quiet && !active_makers.contains_key(spec.asset) {
                if let Some(plan) = evaluate_certified_cross_venue_pair(
                    &pair,
                    rows,
                    &qty,
                    &maker_req_floor,
                    &legging_d,
                    &max_unhedged_downside,
                    &min_opposite_depth,
                    cfg.pmus_maker_only,
                    seq_counter,
                )? {
                    mh_count += 1;
                    log_event(&serde_json::json!({
                        "ts_ns": cycle_ns,
                        "kind": "maker_hedge_candidate",
                        "pair": pair.pair_id,
                        "asset": spec.asset,
                        "maker_venue": plan.maker_leg.account_key,
                        "hedge_venue": plan.hedge_leg.account_key,
                        "maker_px": format_decimal_q_lossy(&plan.maker_leg.limit_price, 4),
                        "hedge_px": format_decimal_q_lossy(&plan.hedge_leg.limit_price, 4),
                        "completed_pair_floor_usd": format_decimal_q_lossy(&plan.certified_floor_usd, 6),
                        "cb_move_bps": move_bps,
                        "secs_to_close": secs_to_close,
                    }));
                    if check_both_legs_funded(&ledger, &plan.maker_leg, &plan.hedge_leg) {
                        let live_opt = if cfg.live_mode { Some(signers) } else { None };
                        if let Ok(out) = dispatch_order_may_send(
                            &plan.maker_leg,
                            gate,
                            &mut ledger,
                            receipt,
                            clock.clone(),
                            now_unix_ns(),
                            live_opt,
                        ) {
                            orders_dispatched += 1;
                            let venue_name = if plan.maker_leg.protocol == "kalshi.clob" {
                                "kalshi"
                            } else {
                                "pmus"
                            };
                            let oid = match &out.wire_body {
                                Some(b) => match parse_order_id_from_response(venue_name, b) {
                                    Some(id) => id,
                                    None => plan.maker_leg.client_order_id.clone(),
                                },
                                None => plan.maker_leg.client_order_id.clone(),
                            };
                            active_makers.insert(
                                spec.asset.to_owned(),
                                ActiveMakerLeg {
                                    pair_id: plan.pair_id,
                                    asset: spec.asset.to_owned(),
                                    order_id: oid,
                                    venue: venue_name.to_owned(),
                                    instrument_id: plan.maker_leg.instrument_id.clone(),
                                    maker_leg: plan.maker_leg,
                                    hedge_leg: plan.hedge_leg,
                                    certified_floor_usd: plan.certified_floor_usd,
                                    placed_at: MonoInstant::now(),
                                    close_ns,
                                },
                            );
                        }
                    }
                }
            }
        }

        ledger.verify_conservation()?;
        thread::sleep(Duration::from_millis(cfg.poll_interval_ms));
    }

    // Clean shutdown: cancel any remaining resting maker legs through `dispatch_cancel_may_send`
    // and verify terminal fill state (hedging any late unhedged fill before releasing encumbrance!).
    for (_asset, active) in active_makers {
        let cancel_req = CancelRequest {
            account_key: active.maker_leg.account_key.clone(),
            route_key: active.maker_leg.route_key.clone(),
            protocol: active.maker_leg.protocol.clone(),
            venue_order_id: active.order_id.clone(),
            instrument_id: active.instrument_id.clone(),
            lineage_classes: active.maker_leg.lineage_classes.clone(),
        };
        if cfg.live_mode {
            if dispatch_cancel_may_send(
                &cancel_req,
                gate,
                receipt,
                clock.clone(),
                now_unix_ns(),
                Some(signers),
            )
            .is_ok()
            {
                cancels_issued += 1;
            }
            if let Ok((is_t, fq)) = check_live_order_filled_qty(
                signers,
                receipt,
                clock.clone(),
                &active.venue,
                &active.order_id,
            ) {
                if fq.is_positive() {
                    let _ = ledger.mark_lot_filled(&active.maker_leg.client_order_id, fq);
                    let unhedged = ledger.unhedged_filled_qty(&active.maker_leg.client_order_id);
                    if unhedged.is_positive() {
                        if let Ok(hedged_now) = dispatch_confirmed_hedge(
                            &active.hedge_leg,
                            &active.maker_leg.client_order_id,
                            &unhedged,
                            &max_unhedged_downside,
                            gate,
                            &mut ledger,
                            receipt,
                            clock.clone(),
                            Some(signers),
                        ) {
                            orders_dispatched += 1;
                            if hedged_now.is_positive() {
                                hedges_completed += 1;
                            }
                        }
                    }
                } else if is_t {
                    let _ = ledger.cancel_unfilled_lot(&active.maker_leg.client_order_id);
                }
            }
        } else {
            let _ = dispatch_cancel_may_send(
                &cancel_req,
                gate,
                receipt,
                clock.clone(),
                now_unix_ns(),
                None,
            );
            let _ = ledger.cancel_unfilled_lot(&active.maker_leg.client_order_id);
            cancels_issued += 1;
        }
    }

    ledger.verify_conservation()?;
    let end_balances = reconcile_live_balances(signers, receipt, clock)?;
    let mut end_bal_fmt = BTreeMap::new();
    for (k, v) in &end_balances {
        end_bal_fmt.insert(k.clone(), format_decimal_q_lossy(v, 6));
    }

    Ok(LiveCrossVenueSummary {
        mode: if cfg.live_mode {
            "live_crossvenue".to_owned()
        } else {
            "paper_crossvenue".to_owned()
        },
        rows_version_sha256: hex32(rows.version_digest),
        bundle_digest_sha256: hex32(bundle.bundle_digest()),
        cycles_completed: cycles,
        slices_observed,
        quiet_slices,
        taker_taker_certified_count: tt_count,
        maker_hedge_certified_count: mh_count,
        orders_dispatched,
        hedges_completed,
        cancels_issued,
        start_balances_usd: start_bal_fmt,
        end_balances_usd: end_bal_fmt,
        ledger_realized_pnl_usd: format_decimal_q_lossy(&ledger.total_realized_pnl(), 6),
        ledger_full_denom_floor_usd: format_decimal_q_lossy(&ledger.full_denominator_floor(), 6),
        conservation_verified: true,
        elapsed_secs: started.elapsed().as_secs(),
    })
}
