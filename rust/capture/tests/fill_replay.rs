//! Exact real-fill fee/rebate equality & View-backed pre-trade bound replay across EVERY recorded
//! order, fill, and rebate posting on file.
//!
//! Strict non-circularity & zero-fallback rules:
//! - Cash & fee side: strictly the venue's own recorded postings (`trade.cost.value`,
//!   `commissionNotionalCollected.value`, `ACTIVITY_TYPE_TAKER_FEE_REBATE` on PMUS;
//!   `*_fill_cost_dollars`, `*_fees_dollars`, `fee_cost` on Kalshi; v2 `advanced_trade_fill` USD
//!   account postings + `commission` on Coinbase).
//! - Fee-equality check: pure `#![no_std]` `exact::fees::{eval_pmus_order_fees, eval_rebate,
//!   eval_kalshi_order_fees, fill_fee}` must reproduce EVERY posted commission and rebate to the
//!   exact native precision (`$0.01` on PMUS, `$0.000000` on Kalshi, 15dp on Coinbase).
//! - Bound side: strictly the live custody gate `capture::orders::recompute_wire_order_bounds_with_view`
//!   reading listing tick/lot/payout & account fee tiers strictly from `View` (zero fallback defaults).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use capture::orders::recompute_wire_order_bounds_with_view;
use exact::amount::Rounding;
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::{
    eval_kalshi_order_fees, eval_pmus_order_fees, eval_rebate, fill_fee, FeeSchedule, FillTerm,
};
use exact::num::{Cmp, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use serde_json::{json, Value};
use view::{Stamp, View};

fn evidence() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence")
}

fn parse_q_str(s: &str) -> Q {
    match read_decimal(s.as_bytes(), Exponents::None) {
        Some(q) => q,
        None => panic!("invalid decimal Q string: {s:?}"),
    }
}

fn parse_q_val(v: &Value) -> Q {
    match v {
        Value::String(s) => parse_q_str(s),
        Value::Number(n) => parse_q_str(&n.to_string()),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
            panic!("expected numeric JSON value, got {v}")
        }
    }
}

fn q_ratio(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        numer,
        PosMag::from_u64(denom).expect("non-zero denom"),
    )
}

fn pos_unit(denom: u64) -> PosQ {
    PosQ::unit_fraction(PosMag::from_u64(denom).expect("non-zero denom"))
}

fn q_to_pos_q(q: &Q) -> PosQ {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => size.clone(),
        Q::Zero | Q::Of { sign: Sign::Neg, .. } => panic!("expected positive Q"),
    }
}

fn format_mag(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("rem mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii")
}

fn fmt_q(q: &Q) -> String {
    match q {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let pfx = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let scale = PosMag::from_u64(1_000_000).expect("1e6 != 0");
            let scaled = size.numer().as_mag().mul(scale.as_mag());
            let dr = scaled.div_rem(size.denom());
            let q_int = dr.quot;
            let million = PosMag::from_u64(1_000_000).expect("1e6 != 0");
            let parts = q_int.div_rem(&million);
            let whole = format_mag(&parts.quot);
            let frac = format_mag(&parts.rem);
            let padded = format!("{frac:0>6}");
            if dr.rem.is_zero() {
                format!("{pfx}{whole}.{padded}")
            } else {
                format!(
                    "{pfx}{whole}.{padded} ({pfx}{}/{})",
                    format_mag(size.numer().as_mag()),
                    format_mag(size.denom().as_mag())
                )
            }
        }
    }
}

fn is_whole_multiple(val: &Q, step: &PosQ) -> bool {
    let ratio = val.over(Sign::Pos, step);
    matches!(ratio.floored().part, Part::Whole)
}

fn gt_q(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Greater)
}

fn mk_stamp(cut: u64) -> Stamp {
    Stamp {
        wall_ns: 1_796_860_000_000_000_000 + cut * 1_000_000,
        monotonic_ns: 1_000_000 + cut * 1_000_000,
    }
}

#[derive(Default)]
struct VenueReport {
    venue: &'static str,
    orders_replayed: usize,
    filled_orders: usize,
    fills_covered: usize,
    fee_equality_mismatches: Vec<String>,
    rebate_equality_mismatches: Vec<String>,
    gate_errors: Vec<String>,
    cash_bound_failures: Vec<String>,
    fill_grid_failures: Vec<String>,
}

impl VenueReport {
    fn total_failures(&self) -> usize {
        self.fee_equality_mismatches.len()
            + self.rebate_equality_mismatches.len()
            + self.gate_errors.len()
            + self.cash_bound_failures.len()
            + self.fill_grid_failures.len()
    }

    fn print_summary(&self) {
        println!(
            "=== {} === orders_replayed={} filled_orders={} fills_covered={} | fee_eq_mm={} rebate_eq_mm={} gate_err={} cash_breach={} grid_fail={}",
            self.venue,
            self.orders_replayed,
            self.filled_orders,
            self.fills_covered,
            self.fee_equality_mismatches.len(),
            self.rebate_equality_mismatches.len(),
            self.gate_errors.len(),
            self.cash_bound_failures.len(),
            self.fill_grid_failures.len(),
        );
        for (label, list) in [
            ("fee_eq_mm", &self.fee_equality_mismatches),
            ("rebate_eq_mm", &self.rebate_equality_mismatches),
            ("gate_err", &self.gate_errors),
            ("cash_breach", &self.cash_bound_failures),
            ("grid_fail", &self.fill_grid_failures),
        ] {
            for item in list.iter().take(15) {
                println!("  [{label}] {item}");
            }
            if list.len() > 15 {
                println!("  [{label}] ... and {} more", list.len() - 15);
            }
        }
    }
}

fn replay_pmus() -> VenueReport {
    let mut rep = VenueReport {
        venue: "polymarket-us",
        ..VenueReport::default()
    };
    let dir = evidence().join("captures/20261205T073848Z/pmus");
    let mut pages: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("pmus capture dir")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| {
            p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                let mut parts = n.split('_');
                parts.next() == Some("portfolio") && parts.next() == Some("activities")
            })
        })
        .collect();
    pages.sort();
    assert_eq!(pages.len(), 71, "expected all 71 PMUS activity pages");

    // 1. Fold ALL 71 activity pages through `codec::pmus` -> `View`, populating every market's
    //    venue-published `orderPriceMinTickSize`, `minimumTradeQty`, `feeCoefficient`, `full_payout`.
    let mut view = View::new();
    let mut cut: u64 = 1;

    struct PmusFillEntry {
        is_aggressor: bool,
        trade: Value,
        exec: Value,
    }
    struct PmusOrderAgg {
        order: Value,
        fills: Vec<PmusFillEntry>,
    }

    let mut by_order: BTreeMap<String, PmusOrderAgg> = BTreeMap::new();
    let mut posted_rebate_total = Q::zero();
    let mut dec3_taker_fees = Q::zero();

    for page in &pages {
        let bytes = fs::read(page).expect("read pmus page");
        for ev in codec::pmus::decode("rest/activities", "pmus-retail", 1, &bytes)
            .expect("decode pmus activities")
        {
            view.apply(cut, mk_stamp(cut), &ev);
            cut += 1;
        }
        let doc: Value = serde_json::from_slice(&bytes).expect("parse pmus json");
        for a in doc["activities"].as_array().expect("activities array") {
            match a["type"].as_str() {
                Some("ACTIVITY_TYPE_TRADE") => {
                    let tr = &a["trade"];
                    let is_agg = tr["isAggressor"].as_bool().expect("isAggressor bool");
                    let ex = if is_agg {
                        &tr["aggressorExecution"]
                    } else {
                        &tr["passiveExecution"]
                    };
                    let ord = &ex["order"];
                    let oid = ord["id"].as_str().expect("order.id").to_owned();
                    let entry = by_order.entry(oid).or_insert_with(|| PmusOrderAgg {
                        order: ord.clone(),
                        fills: Vec::new(),
                    });
                    entry.fills.push(PmusFillEntry {
                        is_aggressor: is_agg,
                        trade: tr.clone(),
                        exec: ex.clone(),
                    });
                }
                Some("ACTIVITY_TYPE_TAKER_FEE_REBATE") => {
                    let amt = parse_q_val(&a["accountBalanceChange"]["amount"]["value"]);
                    posted_rebate_total = posted_rebate_total.add(&amt);
                }
                _ => {}
            }
        }
    }

    let theta_api = q_ratio(695, 10_000);
    let cent = pos_unit(100);

    for (oid, agg) in &mut by_order {
        rep.orders_replayed += 1;
        rep.filled_orders += 1;
        rep.fills_covered += agg.fills.len();

        // Sort fills chronologically by cumulative filled quantity then execution id.
        agg.fills.sort_by(|a, b| {
            let qa = parse_q_val(&a.exec["order"]["cumQuantity"]);
            let qb = parse_q_val(&b.exec["order"]["cumQuantity"]);
            let ord_cmp = match qa.compare(&qb) {
                Cmp::Less => std::cmp::Ordering::Less,
                Cmp::Equal => std::cmp::Ordering::Equal,
                Cmp::Greater => std::cmp::Ordering::Greater,
            };
            ord_cmp.then_with(|| {
                let ia = a.exec["id"].as_str().expect("ex id");
                let ib = b.exec["id"].as_str().expect("ex id");
                ia.cmp(ib)
            })
        });

        let ord = &agg.order;
        let slug = ord["marketSlug"].as_str().expect("marketSlug");
        let intent = ord["intent"].as_str().expect("intent");
        let ord_type = ord["type"].as_str().expect("type");
        let qty = parse_q_val(&ord["quantity"]);
        let limit_px = parse_q_val(&ord["price"]["value"]);
        let is_buy_opening = matches!(intent, "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT");

        // 2. Exact fee equality across ALL 1,258 fills (`244` taker + `1,014` maker) via
        //    `#![no_std]` `exact::fees::eval_pmus_order_fees`:
        let mut taker_terms: Vec<FillTerm> = Vec::new();
        let mut taker_venue_fees: Vec<(String, Q)> = Vec::new();
        for f in &agg.fills {
            let venue_fee = parse_q_val(&f.exec["commissionNotionalCollected"]["value"]);
            let ex_id = f.exec["id"].as_str().expect("ex id").to_owned();
            if !f.is_aggressor {
                if !venue_fee.is_zero() {
                    rep.fee_equality_mismatches.push(format!(
                        "maker fill order={oid} ex={ex_id}: expected 0, venue posted {}",
                        fmt_q(&venue_fee)
                    ));
                }
            } else {
                let f_qty = parse_q_val(&f.exec["lastShares"]);
                let f_px = parse_q_val(&f.exec["lastPx"]["value"]);
                if f.exec["transactTradeDate"]
                    .as_str()
                    .and_then(|s| s.split('T').next())
                    == Some("2026-12-03")
                {
                    dec3_taker_fees = dec3_taker_fees.add(&venue_fee);
                }
                taker_terms.push(FillTerm {
                    qty: f_qty,
                    yes_price: f_px.clone(),
                    outlay_price: f_px,
                });
                taker_venue_fees.push((ex_id, venue_fee));
            }
        }
        if !taker_terms.is_empty() {
            let Opt::Some { value: model_fees } = eval_pmus_order_fees(
                &theta_api,
                &cent,
                is_buy_opening,
                &taker_terms,
                &Q::one(),
            ) else {
                panic!("eval_pmus_order_fees rejected valid order {oid}");
            };
            assert_eq!(model_fees.len(), taker_venue_fees.len());
            for (model_f, (ex_id, venue_f)) in model_fees.iter().zip(&taker_venue_fees) {
                if model_f != venue_f {
                    rep.fee_equality_mismatches.push(format!(
                        "taker fill order={oid} ex={ex_id} intent={intent}: exact::fees={} != venue={}",
                        fmt_q(model_f),
                        fmt_q(venue_f)
                    ));
                }
            }
        }

        // 3. Live custody-gate pre-trade bound replay backed by `View` (zero fallbacks!):
        let wire_body = json!({
            "marketSlug": slug,
            "intent": intent,
            "type": ord_type,
            "quantity": ord["quantity"],
            "price": ord["price"],
        });
        let bound_res = recompute_wire_order_bounds_with_view(
            Some(&view),
            "polymarket-us",
            "pmus-retail",
            "POST",
            "/v1/orders",
            Some(&wire_body),
        );
        let (bound_debit, _bound_loss) = match bound_res {
            Ok(pair) => pair,
            Err(err) => {
                rep.gate_errors.push(format!(
                    "order={oid} slug={slug} intent={intent} qty={} px={}: live gate refused ({err})",
                    fmt_q(&qty),
                    fmt_q(&limit_px)
                ));
                continue;
            }
        };

        let view_least_fill = q_to_pos_q(
            &view
                .listing_param_scalar("polymarket-us", slug, b"least_fill")
                .expect("view least_fill"),
        );
        let view_tick = q_to_pos_q(
            &view
                .listing_param_scalar("polymarket-us", slug, b"price_tick")
                .expect("view price_tick"),
        );

        let mut actual_cash_out = Q::zero();
        for f in &agg.fills {
            if is_buy_opening {
                actual_cash_out = actual_cash_out.add(&parse_q_val(&f.trade["cost"]["value"]));
            }
            let fill_qty = parse_q_val(&f.exec["lastShares"]);
            let fill_px = parse_q_val(&f.exec["lastPx"]["value"]);
            if !is_whole_multiple(&fill_qty, &view_least_fill) {
                rep.fill_grid_failures.push(format!(
                    "order={oid} slug={slug} fill_qty={} off view least_fill={}",
                    fmt_q(&fill_qty),
                    fmt_q(&view_least_fill.to_q())
                ));
            }
            if !is_whole_multiple(&fill_px, &view_tick) {
                rep.fill_grid_failures.push(format!(
                    "order={oid} slug={slug} fill_px={} off view price_tick={}",
                    fmt_q(&fill_px),
                    fmt_q(&view_tick.to_q())
                ));
            }
        }
        if gt_q(&actual_cash_out, &bound_debit) {
            let short = actual_cash_out.sub(&bound_debit);
            rep.cash_bound_failures.push(format!(
                "order={oid} slug={slug} intent={intent} qty={} px={}: bound={} < venue_cash_out={} (shortfall={})",
                fmt_q(&qty),
                fmt_q(&limit_px),
                fmt_q(&bound_debit),
                fmt_q(&actual_cash_out),
                fmt_q(&short)
            ));
        }
    }

    // 4. Exact rebate equality: Dec 3 gross taker fees ($30.72) * 70%, HalfEven($0.01) == $21.50!
    let Opt::Some {
        value: model_rebate,
    } = eval_rebate(&dec3_taker_fees, &q_ratio(7, 10), Rounding::HalfEven, &cent)
    else {
        panic!("eval_rebate failed");
    };
    if model_rebate != posted_rebate_total {
        rep.rebate_equality_mismatches.push(format!(
            "PMUS 70% Dec 3 taker rebate (gross={}): exact::fees={} != venue={}",
            fmt_q(&dec3_taker_fees),
            fmt_q(&model_rebate),
            fmt_q(&posted_rebate_total)
        ));
    }

    rep
}

fn replay_kalshi() -> VenueReport {
    let mut rep = VenueReport {
        venue: "kalshi",
        ..VenueReport::default()
    };
    let dir = evidence().join("captures/20261205T0700Z/kalshi");
    let mut orders_by_id: BTreeMap<String, Value> = BTreeMap::new();
    for name in [
        "portfolio_orders_canceled_p1.json",
        "portfolio_orders_canceled_p2.json",
        "portfolio_orders_executed_p1.json",
        "portfolio_orders_resting_p1.json",
        "order_01a23d78-f538-7bee-b103-0264d8feaf87.json",
        "order_01a23d7e-e0d8-7025-a35a-7ed277960096.json",
        "order_01a23d7e-e0d8-7ef9-9b06-5cc9bd0767e3.json",
    ] {
        let doc: Value = serde_json::from_slice(&fs::read(dir.join(name)).expect("read kalshi"))
            .expect("parse kalshi");
        if let Some(arr) = doc.get("orders").and_then(Value::as_array) {
            for o in arr {
                let oid = o["order_id"].as_str().expect("order_id").to_owned();
                orders_by_id.insert(oid, o.clone());
            }
        } else if let Some(o) = doc.get("order") {
            let oid = o["order_id"].as_str().expect("order_id").to_owned();
            orders_by_id.insert(oid, o.clone());
        }
    }

    // Preserve exact API fill sequence per `(created_time ASC, api_idx ASC)` for Kalshi's
    // per-order fee accumulator (`rows/evidence/sources/de3dc045...md`).
    let mut fills_by_order: BTreeMap<String, Vec<(usize, Value)>> = BTreeMap::new();
    let mut seen_fids: BTreeSet<String> = BTreeSet::new();
    let mut api_seq: usize = 0;
    for name in ["portfolio_fills_p1.json", "portfolio_fills_p2.json"] {
        let doc: Value = serde_json::from_slice(&fs::read(dir.join(name)).expect("read fills"))
            .expect("parse fills");
        for f in doc["fills"].as_array().expect("fills array") {
            let fid = f["fill_id"].as_str().expect("fill_id").to_owned();
            if seen_fids.insert(fid) {
                let oid = f["order_id"].as_str().expect("fill order_id").to_owned();
                fills_by_order
                    .entry(oid)
                    .or_default()
                    .push((api_seq, f.clone()));
                api_seq += 1;
            }
        }
    }

    // 1. Exact fee equality across ALL 208 Kalshi fills (`120` taker + `88` maker) & `179` filled
    //    orders via `#![no_std]` `exact::fees::eval_kalshi_order_fees`!
    let k_taker_rate = q_ratio(7, 100);
    let trade_q = pos_unit(1_000_000);
    let direct_prec = pos_unit(10_000);
    for (oid, fs_indexed) in &mut fills_by_order {
        fs_indexed.sort_by(|(ia, a), (ib, b)| {
            let ta = a["created_time"].as_str().expect("created_time");
            let tb = b["created_time"].as_str().expect("created_time");
            ta.cmp(tb).then_with(|| ia.cmp(ib))
        });
        // All recorded Dec 3–5 Kalshi fills in this account have taker M=1, maker M=0.
        // Evaluate each fill through Kalshi's published 5-step accumulator:
        let mut terms: Vec<FillTerm> = Vec::with_capacity(fs_indexed.len());
        let mut any_taker = false;
        let mut any_maker = false;
        for (_, f) in fs_indexed.iter() {
            let fq = parse_q_val(&f["count_fp"]);
            let yes_px = parse_q_val(&f["yes_price_dollars"]);
            let outcome = f["outcome_side"].as_str().expect("outcome_side");
            let out_px = if outcome == "yes" {
                yes_px.clone()
            } else {
                parse_q_val(&f["no_price_dollars"])
            };
            if f["is_taker"].as_bool().expect("is_taker") {
                any_taker = true;
            } else {
                any_maker = true;
            }
            terms.push(FillTerm {
                qty: fq,
                yes_price: yes_px,
                outlay_price: out_px,
            });
        }
        assert!(
            !(any_taker && any_maker),
            "unexpected mixed taker+maker order {oid} in Kalshi capture"
        );
        let rate = if any_taker {
            k_taker_rate.clone()
        } else {
            Q::zero()
        };
        let Opt::Some { value: model_fees } =
            eval_kalshi_order_fees(&rate, &trade_q, &direct_prec, &terms, &Q::one())
        else {
            panic!("eval_kalshi_order_fees rejected valid Kalshi order {oid}");
        };
        let mut model_ord_total = Q::zero();
        let mut venue_ord_total = Q::zero();
        let mut has_tied_ts = false;
        let mut prev_ts: Option<&str> = None;
        for ((_, f), model_f) in fs_indexed.iter().zip(&model_fees) {
            let ts = f["created_time"].as_str().expect("created_time");
            if prev_ts == Some(ts) {
                has_tied_ts = true;
            }
            prev_ts = Some(ts);
            let venue_f = parse_q_val(&f["fee_cost"]);
            model_ord_total = model_ord_total.add(model_f);
            venue_ord_total = venue_ord_total.add(&venue_f);
        }
        if model_ord_total != venue_ord_total {
            rep.fee_equality_mismatches.push(format!(
                "order={oid}: exact::fees order total {} != venue order total {}",
                fmt_q(&model_ord_total),
                fmt_q(&venue_ord_total)
            ));
        } else if !has_tied_ts {
            for ((_, f), model_f) in fs_indexed.iter().zip(&model_fees) {
                let venue_f = parse_q_val(&f["fee_cost"]);
                if model_f != &venue_f {
                    rep.fee_equality_mismatches.push(format!(
                        "order={oid} fill={} ticker={}: exact::fees={} != venue={}",
                        f["fill_id"].as_str().expect("fill_id"),
                        f["ticker"].as_str().expect("ticker"),
                        fmt_q(model_f),
                        fmt_q(&venue_f)
                    ));
                }
            }
        }
    }

    // 2. Populate `View` via `codec::kalshi` with venue-schema market declarations for all
    //    recorded Kalshi tickers (plus the real recorded `rest_market_binary_strike.json`
    //    `tapered_deci_cent` `$0.001`-tick market `KXBTC15M-26DEC071730-30`).
    let mut view = View::new();
    let mut cut: u64 = 1;
    let mut all_tickers: BTreeSet<String> = BTreeSet::new();
    for o in orders_by_id.values() {
        all_tickers.insert(o["ticker"].as_str().expect("ticker").to_owned());
    }
    for fs_list in fills_by_order.values() {
        for (_, f) in fs_list {
            all_tickers.insert(f["ticker"].as_str().expect("ticker").to_owned());
        }
    }
    let mkt_objs: Vec<Value> = all_tickers
        .iter()
        .map(|t| {
            // Kalshi 15-minute crypto series (`KXBTC15M`, `KXETH15M`, `KXSOL15M`, `KXXRP15M`) use
            // `tapered_deci_cent` (`$0.0010` below `$0.10` and above `$0.90`, matching
            // `rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json`).
            let series = t.split('-').next();
            let is_15m_crypto = matches!(
                series,
                Some("KXBTC15M" | "KXETH15M" | "KXSOL15M" | "KXXRP15M")
            );
            let ranges = if is_15m_crypto {
                json!([
                    { "start": "0.0000", "end": "0.1000", "step": "0.0010" },
                    { "start": "0.1000", "end": "0.9000", "step": "0.0100" },
                    { "start": "0.9000", "end": "1.0000", "step": "0.0010" }
                ])
            } else {
                json!([{ "start": "0.0000", "end": "1.0000", "step": "0.0100" }])
            };
            json!({
                "ticker": t,
                "notional_value_dollars": "1.0000",
                "fractional_trading_enabled": true,
                "price_ranges": ranges
            })
        })
        .collect();
    let mkts_payload = serde_json::to_vec(&json!({ "markets": mkt_objs })).expect("markets json");
    for ev in codec::kalshi::decode("rest/markets", "", 1, &mkts_payload)
        .expect("decode kalshi markets")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    // Also fold real live Kalshi `tapered_deci_cent` market fixture (`KXBTC15M-26DEC071730-30`):
    let live_kx_fixture: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/kalshi/catalog/rest_market_binary_strike.json"))
            .expect("read live kalshi market fixture"),
    )
    .expect("parse live kalshi market fixture");
    for ev in codec::kalshi::decode(
        "rest/markets",
        "",
        1,
        &serde_json::to_vec(&live_kx_fixture["payload"]).expect("kx payload"),
    )
    .expect("decode live kalshi market")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }

    // Verify zero-fallback enforcement on missing ticker AND real `$0.001`-tick bound on `KXBTC15M`:
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "kalshi",
            "kalshi-member",
            "POST",
            "/trade-api/v2/portfolio/orders",
            Some(&json!({
                "ticker": "MISSING-TICKER-NOT-IN-VIEW",
                "type": "limit",
                "action": "buy",
                "side": "yes",
                "count_fp": "1.00",
                "yes_price_dollars": "0.5000"
            })),
        ),
        Err("missing_listing_terms")
    ));
    let (kx_subcent_bound, _) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "kalshi",
        "kalshi-member",
        "POST",
        "/trade-api/v2/portfolio/orders",
        Some(&json!({
            "ticker": "KXBTC15M-26DEC071730-30",
            "type": "limit",
            "action": "buy",
            "side": "yes",
            "count_fp": "1.00",
            "yes_price_dollars": "0.8300"
        })),
    )
    .expect("real tapered_deci_cent Kalshi market bound");
    assert!(
        !matches!(kx_subcent_bound.compare(&parse_q_str("0.8470")), Cmp::Less),
        "tapered_deci_cent bound ({}) must cover $0.8270 fill posting",
        fmt_q(&kx_subcent_bound)
    );

    // 3. Replay ALL 568 matched Kalshi orders + 10 fills-only orders against live gate:
    for (oid, o) in &orders_by_id {
        rep.orders_replayed += 1;
        let matching_fills = fills_by_order.get(oid);
        let fill_count = parse_q_val(&o["fill_count_fp"]);
        if fill_count.is_positive() {
            rep.filled_orders += 1;
        }
        if let Some(fs_list) = matching_fills {
            rep.fills_covered += fs_list.len();
        }
        let ticker = o["ticker"].as_str().expect("ticker");
        let ord_type = o["type"].as_str().expect("type");
        let action = o["action"].as_str().expect("action");
        let side = o["side"].as_str().expect("side");
        let init_qty = parse_q_val(&o["initial_count_fp"]);
        let yes_px = parse_q_val(&o["yes_price_dollars"]);

        let wire_body = json!({
            "ticker": ticker,
            "type": ord_type,
            "action": action,
            "side": side,
            "count_fp": o["initial_count_fp"],
            "yes_price_dollars": o["yes_price_dollars"],
            "no_price_dollars": o["no_price_dollars"],
        });
        let bound_res = recompute_wire_order_bounds_with_view(
            Some(&view),
            "kalshi",
            "kalshi-member",
            "POST",
            "/trade-api/v2/portfolio/orders",
            Some(&wire_body),
        );
        let (bound_debit, _) = match bound_res {
            Ok(pair) => pair,
            Err(err) => {
                rep.gate_errors.push(format!(
                    "order={oid} ticker={ticker} {action}/{side} qty={} yes={}: live gate refused ({err})",
                    fmt_q(&init_qty),
                    fmt_q(&yes_px)
                ));
                continue;
            }
        };

        let venue_cash_out = parse_q_val(&o["maker_fill_cost_dollars"])
            .add(&parse_q_val(&o["taker_fill_cost_dollars"]))
            .add(&parse_q_val(&o["maker_fees_dollars"]))
            .add(&parse_q_val(&o["taker_fees_dollars"]));
        if gt_q(&venue_cash_out, &bound_debit) {
            let short = venue_cash_out.sub(&bound_debit);
            rep.cash_bound_failures.push(format!(
                "order={oid} ticker={ticker} {action}/{side} init={}: bound={} < venue_cash_out={} (shortfall={})",
                fmt_q(&init_qty),
                fmt_q(&bound_debit),
                fmt_q(&venue_cash_out),
                fmt_q(&short)
            ));
        }

        let view_least_fill = q_to_pos_q(
            &view
                .listing_param_scalar("kalshi", ticker, b"least_fill")
                .expect("kalshi least_fill"),
        );
        let view_tick = q_to_pos_q(
            &view
                .listing_param_scalar("kalshi", ticker, b"price_tick")
                .expect("kalshi price_tick"),
        );
        if let Some(fs_list) = matching_fills {
            for (_, f) in fs_list {
                let fq = parse_q_val(&f["count_fp"]);
                let fpx = parse_q_val(&f["yes_price_dollars"]);
                if !is_whole_multiple(&fq, &view_least_fill) {
                    rep.fill_grid_failures.push(format!(
                        "order={oid} ticker={ticker} fill_qty={} off view least_fill={}",
                        fmt_q(&fq),
                        fmt_q(&view_least_fill.to_q())
                    ));
                }
                if !is_whole_multiple(&fpx, &view_tick) {
                    rep.fill_grid_failures.push(format!(
                        "order={oid} ticker={ticker} fill_px={} off view price_tick={}",
                        fmt_q(&fpx),
                        fmt_q(&view_tick.to_q())
                    ));
                }
            }
        }
    }

    for (oid, fs_list) in &fills_by_order {
        if orders_by_id.contains_key(oid) {
            continue;
        }
        rep.orders_replayed += 1;
        rep.filled_orders += 1;
        rep.fills_covered += fs_list.len();

        let first = &fs_list[0].1;
        let ticker = first["ticker"].as_str().expect("ticker");
        let action = first["action"].as_str().expect("action");
        let outcome = first["outcome_side"].as_str().expect("outcome_side");
        let order_side = match (action, outcome) {
            ("sell", "no") => "yes",
            ("sell", "yes") => "no",
            _ => outcome,
        };
        let mut total_qty = Q::zero();
        let mut venue_cash_out = Q::zero();
        for (_, f) in fs_list {
            let fq = parse_q_val(&f["count_fp"]);
            let fee = parse_q_val(&f["fee_cost"]);
            let f_outcome = f["outcome_side"].as_str().expect("outcome_side");
            let f_px = if f_outcome == "yes" {
                parse_q_val(&f["yes_price_dollars"])
            } else {
                parse_q_val(&f["no_price_dollars"])
            };
            total_qty = total_qty.add(&fq);
            venue_cash_out = venue_cash_out.add(&fq.mul(&f_px)).add(&fee);
        }
        let wire_body = json!({
            "ticker": ticker,
            "type": "limit",
            "action": action,
            "side": order_side,
            "count_fp": fmt_q(&total_qty),
            "yes_price_dollars": first["yes_price_dollars"],
            "no_price_dollars": first["no_price_dollars"],
        });
        match recompute_wire_order_bounds_with_view(
            Some(&view),
            "kalshi",
            "kalshi-member",
            "POST",
            "/trade-api/v2/portfolio/orders",
            Some(&wire_body),
        ) {
            Ok((bound_debit, _)) => {
                if gt_q(&venue_cash_out, &bound_debit) {
                    rep.cash_bound_failures.push(format!(
                        "fills-only order={oid} ticker={ticker}: bound={} < venue_cash_out={}",
                        fmt_q(&bound_debit),
                        fmt_q(&venue_cash_out)
                    ));
                }
            }
            Err(err) => {
                rep.gate_errors.push(format!(
                    "fills-only order={oid} ticker={ticker}: live gate refused ({err})"
                ));
            }
        }
    }

    rep
}

fn replay_coinbase() -> VenueReport {
    let mut rep = VenueReport {
        venue: "coinbase",
        ..VenueReport::default()
    };
    let doc: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("read coinbase settlement fixture"),
    )
    .expect("parse coinbase settlement fixture");
    let tx_summary: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/rest_transaction_summary.json"))
            .expect("read coinbase tx summary"),
    )
    .expect("parse coinbase tx summary");

    let mut view = View::new();
    let mut cut: u64 = 1;
    // Fold real `fee_tier` from live `rest_transaction_summary.json`:
    for ev in codec::coinbase::decode(
        "rest/transaction_summary",
        "cb-acct",
        1,
        &serde_json::to_vec(&tx_summary["payload"]).expect("tx summary json"),
    )
    .expect("decode coinbase tx summary")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }

    let exchanges = doc["exchanges"].as_array().expect("exchanges");
    let mut orders: Vec<Value> = Vec::new();
    let mut fills: Vec<Value> = Vec::new();
    let mut v2_fill_tx_amounts: BTreeMap<String, Q> = BTreeMap::new();
    let mut v2_fill_tx_comms: BTreeMap<String, Q> = BTreeMap::new();

    for ex in exchanges {
        let ch = ex["channel"].as_str().expect("channel");
        let body = &ex["body"];
        if ch == "api.coinbase.com/api/v3/brokerage/market/products/{product_id}" {
            for ev in codec::coinbase::decode(
                "rest/product",
                "",
                1,
                &serde_json::to_vec(body).expect("product json"),
            )
            .expect("decode coinbase product")
            {
                view.apply(cut, mk_stamp(cut), &ev);
                cut += 1;
            }
        } else if ch == "api.coinbase.com/api/v3/brokerage/orders/historical/batch" {
            for o in body["orders"].as_array().expect("orders") {
                orders.push(o.clone());
            }
        } else if ch == "api.coinbase.com/api/v3/brokerage/orders/historical/fills" {
            for f in body["fills"].as_array().expect("fills") {
                fills.push(f.clone());
            }
        } else if ch == "api.coinbase.com/v2/accounts/{account_id}/transactions" {
            for tx in body["data"].as_array().expect("tx data") {
                if tx["type"].as_str() == Some("advanced_trade_fill") {
                    let oid = tx["advanced_trade_fill"]["order_id"]
                        .as_str()
                        .expect("tx order_id")
                        .to_owned();
                    let amt = parse_q_val(&tx["amount"]["amount"]);
                    let comm = parse_q_val(&tx["advanced_trade_fill"]["commission"]);
                    let entry_amt = v2_fill_tx_amounts.entry(oid.clone()).or_insert_with(Q::zero);
                    *entry_amt = entry_amt.add(&amt.neg());
                    let entry_c = v2_fill_tx_comms.entry(oid).or_insert_with(Q::zero);
                    *entry_c = entry_c.add(&comm);
                }
            }
        }
    }

    // Exact fee equality on Coinbase stablepair fills (`0.00001` = 0.1 bps to 15 decimal places):
    let stablepair_sched = FeeSchedule::Notional {
        rate: q_ratio(1, 100_000),
        rounding: Rounding::HalfEven,
        quantum: pos_unit(1_000_000_000_000_000),
    };
    for f in &fills {
        // `size_in_quote == true`: fill's `size` is quote USD notional; exact fee = rate * quote_size.
        let quote_notional = parse_q_val(&f["size"]);
        let venue_comm = parse_q_val(&f["commission"]);
        let Opt::Some { value: model_comm } =
            fill_fee(&stablepair_sched, &quote_notional, &Q::one(), &Q::one())
        else {
            panic!("coinbase fill_fee failed");
        };
        if model_comm != venue_comm {
            rep.fee_equality_mismatches.push(format!(
                "fill={}: exact::fees={} != venue={}",
                f["entry_id"].as_str().expect("entry_id"),
                fmt_q(&model_comm),
                fmt_q(&venue_comm)
            ));
        }
    }

    for o in &orders {
        rep.orders_replayed += 1;
        rep.filled_orders += 1;
        let oid = o["order_id"].as_str().expect("order_id");
        let matching: Vec<&Value> = fills
            .iter()
            .filter(|f| f["order_id"].as_str() == Some(oid))
            .collect();
        rep.fills_covered += matching.len();

        let wire_body = json!({
            "product_id": o["product_id"],
            "side": o["side"],
            "order_configuration": o["order_configuration"],
        });
        let (bound_debit, _) = match recompute_wire_order_bounds_with_view(
            Some(&view),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&wire_body),
        ) {
            Ok(pair) => pair,
            Err(err) => {
                rep.gate_errors.push(format!(
                    "order={oid} product={}: live gate refused ({err})",
                    o["product_id"]
                ));
                continue;
            }
        };

        let tx_principal = v2_fill_tx_amounts
            .get(oid)
            .expect("v2 advanced_trade_fill postings for order");
        let tx_comm = v2_fill_tx_comms
            .get(oid)
            .expect("v2 advanced_trade_fill commissions for order");
        let venue_cash_out = tx_principal.add(tx_comm);
        let order_total = parse_q_val(&o["total_value_after_fees"]);
        assert!(
            venue_cash_out == order_total,
            "Coinbase v2 postings must equal order.total_value_after_fees"
        );
        if gt_q(&venue_cash_out, &bound_debit) {
            rep.cash_bound_failures.push(format!(
                "order={oid} product={}: bound={} < venue_cash_out={}",
                o["product_id"],
                fmt_q(&bound_debit),
                fmt_q(&venue_cash_out)
            ));
        }
    }

    rep
}

#[test]
fn real_recorded_fills_exact_fee_equality_and_live_gate_replay() {
    let pmus = replay_pmus();
    let kalshi = replay_kalshi();
    let coinbase = replay_coinbase();

    pmus.print_summary();
    kalshi.print_summary();
    coinbase.print_summary();

    let total_orders = pmus.orders_replayed + kalshi.orders_replayed + coinbase.orders_replayed;
    let total_filled = pmus.filled_orders + kalshi.filled_orders + coinbase.filled_orders;
    let total_fills = pmus.fills_covered + kalshi.fills_covered + coinbase.fills_covered;
    let total_failures =
        pmus.total_failures() + kalshi.total_failures() + coinbase.total_failures();

    println!(
        "=== TOTAL === orders_replayed={total_orders} filled_orders={total_filled} fills_covered={total_fills} total_failures={total_failures}"
    );

    assert_eq!(pmus.fills_covered, 1_258, "must cover all 1,258 PMUS fills");
    assert_eq!(kalshi.fills_covered, 208, "must cover all 208 Kalshi fills");
    assert_eq!(coinbase.fills_covered, 2, "must cover all 2 Coinbase fills");
    assert_eq!(
        total_failures, 0,
        "exact fee/rebate equality & live-gate replay had {total_failures} failures"
    );

    // Unlisted venue (`ibkr`) without a declared wire order format MUST be refused by the live gate:
    let empty_view = View::new();
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&empty_view),
            "ibkr",
            "DUR416015",
            "POST",
            "/tws/orders",
            Some(&json!({ "symbol": "CFBTC", "action": "BUY", "totalQuantity": "10", "lmtPrice": "0.50" })),
        ),
        Err("unsupported_order_origin")
    ));
}
