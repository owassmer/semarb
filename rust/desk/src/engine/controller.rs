//! Unified single pinned `desk` controller tying together EVERY layer of SemArb:
//! - Layer 0/2/3 (`exact::{num,amount,fees,authority,funding,certificate}` + `rows_loader`),
//! - Custody & causal folding (`tape::receipt`, `dataset::fold`, `EstablishesEvaluator`),
//! - The Centre (`latent::bundle::WeightBundle`, `latent::engine::LatentEngine`, `reading`),
//! - Live venue reconciliation & output-committed dispatch (`ledger`, `live_order`).

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;
use std::time::{Duration, Instant as MonoInstant};

use dataset::clock::{ClockDomain, Instant, TimePrecision};
use dataset::evaluator::{
    AssertionContent, EstablishedAssertion, EvaluatedPermittedQuery, PermittedAssertionView,
    PermittedCensoring, PermittedCoverageSummary, PermittedSupport, PosingProposal, PosingRule,
    ProvenanceStratum, RawRecordEvaluator, RestrictedAssessor,
};
use dataset::fold::Fold;
use dataset::objects::{AnswerValue, OccurrenceId, OpenPremise, SubjectId};
use dataset::DatasetError;
use exact::certificate::{check_binary_kl_risk_budget, check_certified_floor, CheckerVerdict};
use exact::funding::{fee_and_worst_prefix, FeeSchedule, Side};
use exact::num::{Cmp, Q};
use latent::bundle::WeightBundle;
use latent::engine::{LatentEngine, PrimarySourceContext};
use latent::query::{AnswerEnclosure, LatentAnswer, LatentQuery};
use latent::state::LatentState;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use tape::receipt::{Clock, Receipt};
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What,
};

use crate::engine::ledger::{
    format_decimal_q_lossy, mag_from_u128, parse_decimal_q, q_to_f64_telemetry, AccountState,
    DeskLedger,
};
use crate::engine::live_order::{
    dispatch_order_may_send, next_client_order_id, now_unix_ns, AuthorityGate, CertificateInputs,
    LiveSigners, OrderProposal, TimeInForce,
};
use crate::engine::rows_loader::{parse_exact_rat_dec, CanonicalRows};

/// Observed live top-of-book quote on one venue for a binary contract.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VenueTouch {
    pub venue: String,
    pub account_key: String,
    pub protocol: String,
    pub instrument_id: String,
    pub exchange_index: Option<u64>,
    pub best_bid_yes: String,
    pub best_bid_qty: String,
    pub best_ask_yes: String,
    pub best_ask_qty: String,
    pub maker_fee_rule: String,
    pub maker_fee_multiplier: String,
    pub taker_fee_rule: String,
    pub taker_fee_multiplier: String,
}

/// Verified identical-payoff cross-venue contract pair (ONLY admitted when verbatim governing
/// rules match 100%, e.g., Kalshi `KX{BTC,ETH,SOL}15M` == PMUS `cpc-{btc,eth,sol}-updown-15m`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VerbatimIdenticalPair {
    pub pair_id: String,
    pub rule_equivalence_digest: String,
    pub venue_a: VenueTouch,
    pub venue_b: VenueTouch,
    pub coinbase_lead_product: String,
    pub coinbase_quiet_500ms: bool,
}

/// Certified cross-venue quote/hedge opportunity verified by `exact::certificate::check_certified_floor`.
#[derive(Clone)]
pub struct CertifiedCrossVenuePlan {
    pub pair_id: String,
    pub maker_leg: OrderProposal,
    pub hedge_leg: OrderProposal,
    pub certified_floor_usd: Q,
}

/// Load a verified `WeightBundle` (`manifest.json` + `weights.bin`) from `bundle_dir` and check
/// its cryptographic `bundle_digest` + `weights_sha256` before constructing a `LatentEngine`.
pub fn load_verified_weight_bundle(bundle_dir: &Path) -> Result<WeightBundle, String> {
    let manifest_path = bundle_dir.join("manifest.json");
    let weights_path = bundle_dir.join("weights.bin");
    let manifest_bytes =
        fs::read(&manifest_path).map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
    let weights_bytes =
        fs::read(&weights_path).map_err(|e| format!("read {}: {e}", weights_path.display()))?;
    WeightBundle::load_and_verify(&manifest_bytes, &weights_bytes)
        .map_err(|e| format!("verify WeightBundle {}: {e}", bundle_dir.display()))
}

/// Extract conservative exact-rational Pinsker outer radius `d` from a `WeightBundle`'s scoped
/// calibration record (returns `Err` if no verified KL certificate exists!).
///
/// Computes exact conservative rational upper bound `d` satisfying `2 * d^2 >= rho` via exact
/// `exact::num::Mag` arithmetic and binary search over `10_000`ths (ZERO floats, ZERO saturation).
pub fn verified_bundle_pinsker_d(bundle: &WeightBundle) -> Result<Q, String> {
    for cal in &bundle.manifest().calibration {
        if let Some(cert) = &cal.kl_certificate {
            let num_u = u128::try_from(cert.kl_radius_upper_rho().num().max(0))
                .map_err(|_| "negative rho num")?;
            let den_u = cert.kl_radius_upper_rho().den().max(1);
            let num_m = mag_from_u128(num_u);
            let den_m = mag_from_u128(den_u);
            // Smallest k in 0..=10_000 with 2 * k^2 * den >= num * 100_000_000.
            let rhs = num_m.mul(&exact::num::Mag::from_u64(100_000_000));
            let two = exact::num::Mag::from_u64(2);
            let mut lo: u64 = 0;
            let mut hi: u64 = 10_000;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let mid_m = exact::num::Mag::from_u64(mid);
                let lhs = two.mul(&mid_m.mul(&mid_m)).mul(&den_m);
                match lhs.compare(&rhs) {
                    Cmp::Greater | Cmp::Equal => hi = mid,
                    Cmp::Less => lo = mid + 1,
                }
            }
            let d_str = format!("{}.{:04}", lo / 10_000, lo % 10_000);
            return parse_decimal_q(&d_str);
        }
    }
    Err("WeightBundle carries no verified LikelihoodKlBallCertificate".to_owned())
}

/// Minimum required verified SHA-256 hex digest length for `rule_equivalence_digest`.
pub const RULE_EQUIV_DIGEST_HEX_LEN: usize = 64;

/// Evaluate a verbatim-identical cross-venue pair (`C(YES) = $1.00`, `C(NO) = $1.00` across both
/// completed legs) for a **risk-budgeted** cross-venue maker-on-A + immediate-hedge-on-B plan.
///
/// Honest Layer-0 classification (`sierra-prelive-0f4e914.md`):
/// 1. Refuses empty or malformed `rule_equivalence_digest` (must be a 64-char SHA-256 hex digest
///    binding the verbatim rulebook equivalence proof);
/// 2. Enforces opposite-venue executable depth `>= max(min_opposite_depth, 5 * qty)`;
/// 3. Verifies positive completed-pair surplus via `check_certified_floor(&[qty, qty], total_cost,
///    min_completed_pair_surplus)` as a necessary economic screen; AND
/// 4. Each individual non-atomic leg carries `CertificateInputs::BinaryKlRiskBudget` (Leg 1) or
///    `CertificateInputs::CertifiedHedgeOfOpenLot` (Leg 2 verified against confirmed Leg-1 fill!).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_certified_cross_venue_pair(
    pair: &VerbatimIdenticalPair,
    rows: &CanonicalRows,
    qty: &Q,
    min_completed_pair_surplus_usd: &Q,
    legging_uncertainty_d: &Q,
    max_unhedged_downside_usd: &Q,
    min_opposite_depth: &Q,
    pmus_maker_only: bool,
    order_seq: u64,
) -> Result<Option<CertifiedCrossVenuePlan>, String> {
    if pair.rule_equivalence_digest.len() != RULE_EQUIV_DIGEST_HEX_LEN
        || !pair
            .rule_equivalence_digest
            .bytes()
            .all(|b| b.is_ascii_hexdigit())
    {
        return Ok(None);
    }
    if !pair.coinbase_quiet_500ms {
        return Ok(None);
    }

    let bid_a = parse_decimal_q(&pair.venue_a.best_bid_yes)?;
    let ask_a = parse_decimal_q(&pair.venue_a.best_ask_yes)?;
    let bid_b = parse_decimal_q(&pair.venue_b.best_bid_yes)?;
    let ask_b = parse_decimal_q(&pair.venue_b.best_ask_yes)?;
    let bid_qty_a = parse_decimal_q(&pair.venue_a.best_bid_qty)?;
    let ask_qty_a = parse_decimal_q(&pair.venue_a.best_ask_qty)?;
    let bid_qty_b = parse_decimal_q(&pair.venue_b.best_bid_qty)?;
    let ask_qty_b = parse_decimal_q(&pair.venue_b.best_ask_qty)?;
    let five_qty = qty.mul(&parse_decimal_q("5")?);
    let required_depth = match min_opposite_depth.compare(&five_qty) {
        Cmp::Greater | Cmp::Equal => min_opposite_depth.clone(),
        Cmp::Less => five_qty,
    };

    let m_mult_a = parse_decimal_q(&pair.venue_a.maker_fee_multiplier)?;
    let t_mult_a = parse_decimal_q(&pair.venue_a.taker_fee_multiplier)?;
    let m_mult_b = parse_decimal_q(&pair.venue_b.maker_fee_multiplier)?;
    let t_mult_b = parse_decimal_q(&pair.venue_b.taker_fee_multiplier)?;
    let maker_sched_a = rows.fee_schedule(&pair.venue_a.maker_fee_rule, &m_mult_a)?;
    let taker_sched_b = rows.fee_schedule(&pair.venue_b.taker_fee_rule, &t_mult_b)?;
    let maker_sched_b = rows.fee_schedule(&pair.venue_b.maker_fee_rule, &m_mult_b)?;
    let taker_sched_a = rows.fee_schedule(&pair.venue_a.taker_fee_rule, &t_mult_a)?;

    struct PairCandidate<'a> {
        m_venue: &'a VenueTouch,
        m_side: Side,
        m_px: Q,
        m_sched: FeeSchedule,
        h_venue: &'a VenueTouch,
        h_side: Side,
        h_px: Q,
        h_depth: Q,
        h_sched: FeeSchedule,
        /// Implied fair probability of YES from the opposite venue's executable hedge quote.
        opp_implied_yes: Q,
    }

    let candidates = vec![
        PairCandidate {
            m_venue: &pair.venue_a,
            m_side: Side::Buy,
            m_px: bid_a.clone(),
            m_sched: maker_sched_a.clone(),
            h_venue: &pair.venue_b,
            h_side: Side::Sell,
            h_px: bid_b.clone(),
            h_depth: bid_qty_b,
            h_sched: taker_sched_b.clone(),
            opp_implied_yes: bid_b.clone(),
        },
        PairCandidate {
            m_venue: &pair.venue_a,
            m_side: Side::Sell,
            m_px: ask_a.clone(),
            m_sched: maker_sched_a,
            h_venue: &pair.venue_b,
            h_side: Side::Buy,
            h_px: ask_b.clone(),
            h_depth: ask_qty_b,
            h_sched: taker_sched_b,
            opp_implied_yes: ask_b.clone(),
        },
        PairCandidate {
            m_venue: &pair.venue_b,
            m_side: Side::Buy,
            m_px: bid_b,
            m_sched: maker_sched_b.clone(),
            h_venue: &pair.venue_a,
            h_side: Side::Sell,
            h_px: bid_a.clone(),
            h_depth: bid_qty_a,
            h_sched: taker_sched_a.clone(),
            opp_implied_yes: bid_a,
        },
        PairCandidate {
            m_venue: &pair.venue_b,
            m_side: Side::Sell,
            m_px: ask_b,
            m_sched: maker_sched_b,
            h_venue: &pair.venue_a,
            h_side: Side::Buy,
            h_px: ask_a.clone(),
            h_depth: ask_qty_a,
            h_sched: taker_sched_a,
            opp_implied_yes: ask_a,
        },
    ];

    let mut best_plan: Option<CertifiedCrossVenuePlan> = None;

    for (idx, c) in candidates.into_iter().enumerate() {
        if pmus_maker_only && c.m_venue.venue != "pmus" {
            continue;
        }
        if matches!(c.h_depth.compare(&required_depth), Cmp::Less) {
            continue;
        }
        let (m_venue, m_side, m_px, m_sched, h_venue, h_side, h_px, h_sched, opp_yes) = (
            c.m_venue,
            c.m_side,
            c.m_px,
            c.m_sched,
            c.h_venue,
            c.h_side,
            c.h_px,
            c.h_sched,
            c.opp_implied_yes,
        );
        if !m_px.is_positive()
            || !matches!(m_px.compare(&Q::one()), Cmp::Less)
            || !h_px.is_positive()
            || !matches!(h_px.compare(&Q::one()), Cmp::Less)
        {
            continue;
        }
        let m_uo = match m_side {
            Side::Buy => m_px.clone(),
            Side::Sell => Q::one().sub(&m_px),
        };
        let h_uo = match h_side {
            Side::Buy => h_px.clone(),
            Side::Sell => Q::one().sub(&h_px),
        };
        let m_fee = fee_and_worst_prefix(&m_sched, &m_px, qty).worst_prefix_fee;
        let h_fee = fee_and_worst_prefix(&h_sched, &h_px, qty).worst_prefix_fee;
        let total_cost = qty.mul(&m_uo).add(&qty.mul(&h_uo)).add(&m_fee).add(&h_fee);

        let worlds = [qty.clone(), qty.clone()];
        let pair_verdict =
            check_certified_floor(&worlds, &total_cost, min_completed_pair_surplus_usd);

        // Also check single-leg risk-budgeted edge under `legging_uncertainty_d` so Leg 1 alone
        // has a genuine positive expected value even before Leg 2 executes!
        let maker_rb = check_binary_kl_risk_budget(
            &opp_yes,
            legging_uncertainty_d,
            m_side,
            &m_px,
            qty,
            &m_fee,
            min_completed_pair_surplus_usd,
            max_unhedged_downside_usd,
        );
        if !matches!(maker_rb, CheckerVerdict::RiskBudgetedEstablished { .. }) {
            continue;
        }

        if let CheckerVerdict::CertifiedEstablished { certified_floor } = &pair_verdict {
            let dominates = match &best_plan {
                None => true,
                Some(prev) => matches!(
                    certified_floor.compare(&prev.certified_floor_usd),
                    Cmp::Greater
                ),
            };
            if dominates {
                let maker_id = next_client_order_id(&format!("semarb-xvm-{order_seq}-{idx}"));
                let maker_leg = OrderProposal {
                    client_order_id: maker_id.clone(),
                    account_key: m_venue.account_key.clone(),
                    route_key: format!("{}:{}", m_venue.venue, m_venue.protocol),
                    protocol: m_venue.protocol.clone(),
                    step: "create_order".to_owned(),
                    instrument_id: m_venue.instrument_id.clone(),
                    settlement_group_id: pair.pair_id.clone(),
                    side: m_side,
                    limit_price: m_px.clone(),
                    qty: qty.clone(),
                    time_in_force: TimeInForce::Gtc,
                    post_only: true,
                    reduce_only: false,
                    exchange_index: m_venue.exchange_index,
                    fee_schedule: m_sched,
                    lineage_classes: vec![
                        "public.market_data".to_owned(),
                        "publisher.reference".to_owned(),
                    ],
                    // Honest RiskBudgeted certificate for non-atomic Leg 1 (re-checked at MaySend!).
                    certificate: CertificateInputs::BinaryKlRiskBudget {
                        p_emp: opp_yes,
                        pinsker_outer_d: legging_uncertainty_d.clone(),
                        min_required_edge: min_completed_pair_surplus_usd.clone(),
                        max_downside_budget: max_unhedged_downside_usd.clone(),
                    },
                };
                // Once Leg 1 IS CONFIRMED FILLED on `ledger`, Leg 2 locks in exact `$qty` across
                // both worlds `{YES, NO}` against `prior_cost + leg2_cost` (verified right inside
                // `MaySend` via `CertifiedHedgeOfOpenLot`!).
                let hedge_leg = OrderProposal {
                    client_order_id: next_client_order_id(&format!("semarb-xvh-{order_seq}-{idx}")),
                    account_key: h_venue.account_key.clone(),
                    route_key: format!("{}:{}", h_venue.venue, h_venue.protocol),
                    protocol: h_venue.protocol.clone(),
                    step: "create_order".to_owned(),
                    instrument_id: h_venue.instrument_id.clone(),
                    settlement_group_id: pair.pair_id.clone(),
                    side: h_side,
                    limit_price: h_px,
                    qty: qty.clone(),
                    time_in_force: TimeInForce::Ioc,
                    post_only: false,
                    reduce_only: false,
                    exchange_index: h_venue.exchange_index,
                    fee_schedule: h_sched,
                    lineage_classes: vec![
                        "public.market_data".to_owned(),
                        "publisher.reference".to_owned(),
                    ],
                    certificate: CertificateInputs::CertifiedHedgeOfOpenLot {
                        prior_lot_id: maker_id,
                        min_required_floor: min_completed_pair_surplus_usd.clone(),
                    },
                };
                best_plan = Some(CertifiedCrossVenuePlan {
                    pair_id: pair.pair_id.clone(),
                    maker_leg,
                    hedge_leg,
                    certified_floor_usd: certified_floor.clone(),
                });
            }
        }
    }

    Ok(best_plan)
}

/// Evaluate a directional risk-budgeted trade directly from `LatentEngine` (`Z*`) + exact
/// `check_binary_kl_risk_budget` over the bundle's verified KL/Pinsker outer radius.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_zstar_risk_budgeted_quote(
    engine: &LatentEngine,
    state: &LatentState,
    subject: &SubjectId,
    touch: &VenueTouch,
    rows: &CanonicalRows,
    qty: &Q,
    min_expected_edge_usd: &Q,
    max_downside_budget_usd: &Q,
    order_seq: u64,
) -> Result<Option<(Q, OrderProposal)>, String> {
    let pinsker_d = verified_bundle_pinsker_d(engine.bundle())?;
    let kl_cert = engine
        .bundle()
        .manifest()
        .calibration
        .iter()
        .find_map(|c| c.kl_certificate.clone());
    let query = LatentQuery::CredalDistribution {
        scope_id: format!("desk:{}", touch.instrument_id),
        subject: subject.clone(),
        kl_certificate: kl_cert,
    };
    let read_res = engine
        .read(state, &query, None, &AnswerEnclosure::UnboundedOpen)
        .map_err(|e| format!("Z* read failed: {e}"))?;
    let p_emp = match read_res.raw_learned {
        LatentAnswer::CredalProbability { point_p_yes, .. } => {
            let rat_str = format!("{}/{}", point_p_yes.num(), point_p_yes.den());
            parse_decimal_q(&rat_str)?
        }
        LatentAnswer::Scalar(_)
        | LatentAnswer::CashCorrespondence(_)
        | LatentAnswer::Continuation { .. }
        | LatentAnswer::MoveValue(_)
        | LatentAnswer::JointScopeAssessment { .. }
        | LatentAnswer::Proposal(_) => {
            return Err("unexpected Z* answer variant for CredalDistribution".to_owned());
        }
    };

    let mult = parse_decimal_q(&touch.maker_fee_multiplier)?;
    let maker_sched = rows.fee_schedule(&touch.maker_fee_rule, &mult)?;
    let bid_px = parse_decimal_q(&touch.best_bid_yes)?;
    let ask_px = parse_decimal_q(&touch.best_ask_yes)?;

    // Check passive maker BUY YES at `bid_px` AND passive maker SELL YES at `ask_px` through
    // `exact::certificate::check_binary_kl_risk_budget`.
    for (side, px, tag) in [(Side::Buy, bid_px, "b"), (Side::Sell, ask_px, "s")] {
        if !px.is_positive() || !matches!(px.compare(&Q::one()), Cmp::Less) {
            continue;
        }
        let worst_fee = fee_and_worst_prefix(&maker_sched, &px, qty).worst_prefix_fee;
        let verdict = check_binary_kl_risk_budget(
            &p_emp,
            &pinsker_d,
            side,
            &px,
            qty,
            &worst_fee,
            min_expected_edge_usd,
            max_downside_budget_usd,
        );
        if matches!(verdict, CheckerVerdict::RiskBudgetedEstablished { .. }) {
            let proposal = OrderProposal {
                client_order_id: next_client_order_id(&format!("semarb-zrb-{order_seq}-{tag}")),
                account_key: touch.account_key.clone(),
                route_key: format!("{}:{}", touch.venue, touch.protocol),
                protocol: touch.protocol.clone(),
                step: "create_order".to_owned(),
                instrument_id: touch.instrument_id.clone(),
                settlement_group_id: touch.instrument_id.clone(),
                side,
                limit_price: px,
                qty: qty.clone(),
                time_in_force: TimeInForce::Gtc,
                post_only: true,
                reduce_only: false,
                exchange_index: touch.exchange_index,
                fee_schedule: maker_sched,
                lineage_classes: vec![
                    "public.market_data".to_owned(),
                    "publisher.reference".to_owned(),
                ],
                certificate: CertificateInputs::BinaryKlRiskBudget {
                    p_emp: p_emp.clone(),
                    pinsker_outer_d: pinsker_d.clone(),
                    min_required_edge: min_expected_edge_usd.clone(),
                    max_downside_budget: max_downside_budget_usd.clone(),
                },
            };
            return Ok(Some((p_emp, proposal)));
        }
    }

    Ok(None)
}

/// Live read-only venue balance reconciliation via `wire::http1` + `wire::sign` (ZERO orders sent!).
pub fn reconcile_live_balances(
    signers: &LiveSigners,
    receipt: &Receipt,
    clock: Clock,
) -> Result<BTreeMap<String, Q>, String> {
    let mut balances = BTreeMap::new();

    if signers.kalshi.is_some() {
        let resp = signers.signed_get(
            receipt,
            clock.clone(),
            "kalshi",
            "/trade-api/v2/portfolio/balance?subaccount=0&exchange_index=2",
        )?;
        if resp.status != 200 {
            return Err(format!(
                "Kalshi balance HTTP {}: {}",
                resp.status,
                String::from_utf8_lossy(&resp.body)
            ));
        }
        let val: Value = serde_json::from_slice(&resp.body)
            .map_err(|e| format!("parse Kalshi balance JSON: {e}"))?;
        let bal_q = if let Some(s) = val.get("balance_dollars").and_then(Value::as_str) {
            parse_decimal_q(s)?
        } else if let Some(cents) = val.get("balance").and_then(Value::as_u64) {
            parse_decimal_q(&format!("{}.{:02}", cents / 100, cents % 100))?
        } else {
            return Err("Kalshi balance JSON missing balance_dollars/balance".to_owned());
        };
        balances.insert("kalshi:shard2".to_owned(), bal_q);
    }

    if signers.pmus.is_some() {
        let resp = signers.signed_get(receipt, clock, "pmus", "/v1/account/balances")?;
        if resp.status != 200 {
            return Err(format!(
                "PMUS balances HTTP {}: {}",
                resp.status,
                String::from_utf8_lossy(&resp.body)
            ));
        }
        let val: Value = serde_json::from_slice(&resp.body)
            .map_err(|e| format!("parse PMUS balances JSON: {e}"))?;
        let bp_val = val
            .get("balances")
            .and_then(Value::as_array)
            .and_then(|arr| arr.first())
            .and_then(|b| b.get("buyingPower"))
            .or_else(|| val.get("buyingPower"))
            .ok_or_else(|| "PMUS balances JSON missing buyingPower".to_owned())?;
        let bp_str = match bp_val {
            Value::String(s) => s.clone(),
            Value::Number(n) => n.to_string(),
            Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
                return Err("PMUS buyingPower must be string or number".to_owned());
            }
        };
        balances.insert("pmus:retail".to_owned(), parse_decimal_q(&bp_str)?);
    }

    Ok(balances)
}

/// Feed one decoded price observation into `LatentEngine` as a custody-free `PermittedAssertion`.
#[allow(clippy::too_many_arguments)]
pub fn step_latent_trade_observation(
    engine: &LatentEngine,
    state: &mut LatentState,
    subject: &SubjectId,
    price_str: &str,
    size_str: &str,
    aggressor_side: Option<String>,
    wall_ns: u64,
    step_idx: u64,
) -> Result<(), String> {
    step_latent_trade_observation_with_context(
        engine,
        state,
        subject,
        price_str,
        size_str,
        aggressor_side,
        wall_ns,
        step_idx,
        None,
    )
}

/// Feed one decoded price observation with live [`PrimarySourceContext`] (60s Asian moneyness,
/// spot lead, realized vol, remaining time-to-close, cross-venue flow) into `LatentEngine` (`Z*` v2).
#[allow(clippy::too_many_arguments)]
pub fn step_latent_trade_observation_with_context(
    engine: &LatentEngine,
    state: &mut LatentState,
    subject: &SubjectId,
    price_str: &str,
    size_str: &str,
    aggressor_side: Option<String>,
    wall_ns: u64,
    step_idx: u64,
    context: Option<&PrimarySourceContext>,
) -> Result<(), String> {
    let price =
        parse_exact_rat_dec(price_str).ok_or_else(|| format!("bad price decimal {price_str:?}"))?;
    let size =
        parse_exact_rat_dec(size_str).ok_or_else(|| format!("bad size decimal {size_str:?}"))?;
    // Wave 1 LCF compatibility adapter: produces sealed `PermittedAssertion` strictly through
    // `dataset::fold::Fold` (retired in Wave 2 when live `desk` runs one persistent `Fold`).
    struct SingleObsEval {
        content: AssertionContent,
        occurrence_id: OccurrenceId,
        instant: Instant,
        subject: SubjectId,
    }
    impl RawRecordEvaluator for SingleObsEval {
        fn version_digest(&self) -> Digest {
            Digest::of(b"desk.live.single_obs_fold_adapter.v1")
        }
        fn evaluate_record(
            &self,
            record: &Record,
            _run: Option<&Run>,
            _stream: Option<&Opened>,
            next_cut: Cut,
        ) -> Result<Vec<EstablishedAssertion>, DatasetError> {
            if !matches!(record.what, What::Received { .. }) {
                return Ok(Vec::new());
            }
            Ok(vec![EstablishedAssertion {
                record_seq: record.seq,
                available_at: next_cut.next,
                row_id: "desk.live.trade".to_owned(),
                content: self.content.clone(),
                occurrence_id: Some(self.occurrence_id.clone()),
                revision_key: None,
                permitted_source_instant: Some(self.instant.clone()),
                authority: "venue.public".to_owned(),
                target_mechanism_writer: "venue.public".to_owned(),
                stratum: ProvenanceStratum::RecordObs,
                lineage: vec!["public.market_data".to_owned()],
                subject: self.subject.clone(),
                arrival: None,
                releases_condition: None,
            }])
        }
    }
    struct NoopAssessor;
    impl RestrictedAssessor for NoopAssessor {
        fn assessor_digest(&self) -> Digest {
            Digest::of(b"desk.noop_assessor.v1")
        }
        fn assess_posing(
            &self,
            _posing: &PosingProposal,
            _posing_permitted_step: u64,
            _permitted_view: &PermittedAssertionView<'_>,
            _permitted_coverage: &PermittedCoverageSummary,
        ) -> Result<EvaluatedPermittedQuery, DatasetError> {
            Ok(EvaluatedPermittedQuery {
                support: PermittedSupport::Enclosure {
                    lower: None,
                    upper: None,
                    compatible_values: None,
                    open_premises: vec![OpenPremise {
                        premise: "live observation step".to_owned(),
                        job: "none".to_owned(),
                    }],
                },
                censoring: PermittedCensoring::Uncensored,
                coverage_refs: Vec::new(),
                evidence_projected_indices: Vec::new(),
                authority_lineage: Vec::new(),
            })
        }
    }
    struct NoopPosingRule;
    impl PosingRule for NoopPosingRule {
        fn rule_id(&self) -> &str {
            "desk.noop"
        }
        fn rule_version(&self) -> &str {
            "1"
        }
        fn rule_digest(&self) -> Digest {
            Digest::of(b"desk.noop.v1")
        }
        fn propose_posings(
            &self,
            _permitted_view: &PermittedAssertionView<'_>,
            _next_posing_id: &mut u64,
        ) -> Result<Vec<PosingProposal>, DatasetError> {
            Ok(Vec::new())
        }
    }
    let eval = SingleObsEval {
        content: AssertionContent::TradePrint {
            price,
            size,
            aggressor_side,
        },
        occurrence_id: OccurrenceId {
            authority: "venue.public".to_owned(),
            occurrence_key: format!("obs:{step_idx}"),
        },
        instant: Instant {
            domain: ClockDomain::HostWallUtc {
                host: "desk".to_owned(),
            },
            value_ns: i128::from(wall_ns),
            precision: TimePrecision::Nanoseconds,
        },
        subject: subject.clone(),
    };
    let mut fold = Fold::unrestricted(&eval, &NoopAssessor, &NoopPosingRule);
    let st = Stamp {
        wall_ns,
        monotonic_ns: step_idx,
    };
    let recs = [
        Record {
            seq: Seq(0),
            at: st,
            what: What::Began(Run {
                process: 0,
                monotonic_clock: "CLOCK_MONOTONIC".to_owned(),
                identity: Identity::AtReceipt {
                    host: "desk".to_owned(),
                    boot: "live".to_owned(),
                    binary: Digest::of(b"desk"),
                },
            }),
        },
        Record {
            seq: Seq(1),
            at: st,
            what: What::Opened(Opened {
                run: RunId(Seq(0)),
                origin: "venue.public".to_owned(),
                channel: "public.market_data".to_owned(),
                carried: Carried::Unstated,
            }),
        },
        Record {
            seq: Seq(2),
            at: st,
            what: What::Received {
                stream: StreamId(Seq(1)),
                frame: Frame {
                    kind: tape::import::TEXT,
                    bytes: format!("{price_str}:{size_str}").into_bytes(),
                },
            },
        },
    ];
    let mut batch = None;
    for r in &recs {
        batch = Some(
            fold.step_record_transition(r)
                .map_err(|e| format!("Fold step_record_transition: {e}"))?,
        );
    }
    let b = batch.ok_or_else(|| "missing fold batch".to_owned())?;
    let assertion = b
        .newly_visible
        .first()
        .ok_or_else(|| "fold emitted zero permitted assertions".to_owned())?;
    engine
        .step_assertion_with_context(state, assertion, &b.coverage, &b.clock_bridges, context)
        .map_err(|e| format!("LatentEngine step_assertion_with_context: {e}"))
}

/// Summary JSON emitted by `desk engine` CLI runs (`check-bundle`, `reconcile`, `paper`, `live`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EngineRunReport {
    pub mode: String,
    pub rows_version_sha256: String,
    pub bundle_digest_sha256: String,
    pub accounts_free_cash_usd: BTreeMap<String, String>,
    pub realized_pnl_usd: String,
    pub total_fees_usd: String,
    pub full_denominator_floor_usd: String,
    pub conservation_verified: bool,
    pub orders_dispatched: u64,
    pub elapsed_ms: u128,
}

/// Execute a verified paper/live cycle over a JSON list of `VerbatimIdenticalPair` snapshots,
/// enforcing `exact::certificate` + `exact::funding` + `exact::authority` + durable `Receipt::sync()`.
#[allow(clippy::too_many_arguments)]
pub fn run_cross_venue_cycle(
    mode: &str,
    rows: &CanonicalRows,
    bundle: &WeightBundle,
    pairs: &[VerbatimIdenticalPair],
    gate: &mut AuthorityGate,
    ledger: &mut DeskLedger,
    receipt: &Receipt,
    clock: Clock,
    qty: &Q,
    min_certified_floor_usd: &Q,
    live_signers: Option<&LiveSigners>,
) -> Result<EngineRunReport, String> {
    let t0 = MonoInstant::now();
    let engine = LatentEngine::for_off_path_evaluation(bundle.clone());
    let mut z_state = LatentState::empty(
        bundle.manifest().spec,
        bundle.manifest().information_term.clone(),
    )
    .map_err(|e| format!("LatentState::empty: {e}"))?;

    let mut dispatched: u64 = 0;
    let mut seq_counter: u64 = 1;

    for pair in pairs {
        // Step Z* on both venues' current live mid observations so latent state tracks live flow.
        let subj_a = SubjectId::new(&pair.venue_a.venue, &pair.venue_a.instrument_id);
        let subj_b = SubjectId::new(&pair.venue_b.venue, &pair.venue_b.instrument_id);
        let ts = now_unix_ns();
        let _ = step_latent_trade_observation(
            &engine,
            &mut z_state,
            &subj_a,
            &pair.venue_a.best_bid_yes,
            &pair.venue_a.best_bid_qty,
            None,
            ts,
            seq_counter,
        );
        seq_counter += 1;
        let _ = step_latent_trade_observation(
            &engine,
            &mut z_state,
            &subj_b,
            &pair.venue_b.best_bid_yes,
            &pair.venue_b.best_bid_qty,
            None,
            ts,
            seq_counter,
        );
        seq_counter += 1;

        let legg_d = parse_decimal_q("0.005")?;
        let max_down = parse_decimal_q("5.00")?;
        let min_opp_depth = parse_decimal_q("50")?;
        if let Some(plan) = evaluate_certified_cross_venue_pair(
            pair,
            rows,
            qty,
            min_certified_floor_usd,
            &legg_d,
            &max_down,
            &min_opp_depth,
            true,
            seq_counter,
        )? {
            let dispatch_utc_ns = now_unix_ns();
            let _out = dispatch_order_may_send(
                &plan.maker_leg,
                gate,
                ledger,
                receipt,
                clock.clone(),
                dispatch_utc_ns,
                live_signers,
            )?;
            dispatched += 1;
        }
    }

    ledger.verify_conservation()?;
    let mut accounts_free_cash_usd = BTreeMap::new();
    for (k, a) in &ledger.accounts {
        accounts_free_cash_usd.insert(k.clone(), format_decimal_q_lossy(&a.free_cash, 6));
    }

    let elapsed_ms = t0.elapsed().as_millis();

    Ok(EngineRunReport {
        mode: mode.to_owned(),
        rows_version_sha256: hex32(rows.version_digest),
        bundle_digest_sha256: hex32(bundle.bundle_digest()),
        accounts_free_cash_usd,
        realized_pnl_usd: format_decimal_q_lossy(&ledger.total_realized_pnl(), 6),
        total_fees_usd: format_decimal_q_lossy(&ledger.total_fees_paid(), 6),
        full_denominator_floor_usd: format_decimal_q_lossy(&ledger.full_denominator_floor(), 6),
        conservation_verified: true,
        orders_dispatched: dispatched,
        elapsed_ms,
    })
}

pub fn hex32(digest: Digest) -> String {
    let mut s = String::with_capacity(64);
    for b in digest.0 {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// Build a canonical true-monotonic + wall-clock `Stamp` closure for `tape::receipt::Receipt`.
pub fn make_system_clock() -> Clock {
    static MONO_ANCHOR: OnceLock<MonoInstant> = OnceLock::new();
    let anchor = *MONO_ANCHOR.get_or_init(MonoInstant::now);
    std::sync::Arc::new(move || Stamp {
        wall_ns: now_unix_ns(),
        monotonic_ns: u64::try_from(anchor.elapsed().as_nanos()).expect("uptime ns fits u64"),
    })
}

/// Convenience helper for read-only startup ledger construction from reconciled balances.
pub fn ledger_from_balances(balances: &BTreeMap<String, Q>) -> DeskLedger {
    let mut ledger = DeskLedger::new();
    for (k, v) in balances {
        let buy_only = k.starts_with("ibkr:fx") || k.starts_with("ibkr:cme");
        ledger.add_account(AccountState::new(k.clone(), v.clone(), buy_only));
    }
    ledger
}

/// Read-only helper returning a concise telemetry summary string of a `Q` amount.
pub fn fmt_usd_telemetry(q: &Q) -> String {
    format!("${:.4}", q_to_f64_telemetry(q))
}

/// Keep `Duration` and `AnswerValue` referenced cleanly for live loop timing and tests.
pub fn default_cycle_interval() -> Duration {
    Duration::from_millis(250)
}

pub fn scalar_yes_answer() -> AnswerValue {
    AnswerValue::Boolean(true)
}
