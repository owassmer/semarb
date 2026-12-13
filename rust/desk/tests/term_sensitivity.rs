//! Term-by-term data mutation sensitivity & provenance verification suite across Polymarket US,
//! Kalshi, Coinbase, and IBKR (`rows/sources/{polymarket-us,kalshi,coinbase,ibkr}.json`).
//!
//! Every declared term must have an independent mutation control at its consuming boundary.
//! Fee and contract terms affect recorded replay, executable grids and native funding; posting
//! formulas affect exact account conservation. Private occurrence inputs are not predictive
//! scanner inputs. Restoring a declaration must restore its original result, and neither a
//! missing law nor identical document bytes under an unrelated source may establish a posting.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use desk::decide::{
    build_order_submissions, evaluate_semantic_clauses, inspect_scopes as decide_view,
    level_economic_fee_per_ct, level_maker_fee_per_ct, venue_terms_at, DecideConfig, ScopeStatus,
};
use exact::certificate::{
    check_executable_grid, CertBookLevel, CertFill, CertInstrumentBook, RejectReason, Verdict,
    WitnessKind,
};
use exact::conservation::{check_posting_term, Occurrence, PostingTerm, TermPosting};
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::{
    eval_accumulator_order_fees, eval_cumulative_cap_order_fees, eval_rebate, fill_fee,
    FeeSchedule, FillTerm,
};
use exact::funding::{binary_order_debit, linear_order_bounds, OrderSpec};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Scoped, Source};
use exact::num::{Cmp, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{BookExtent, BookLevel, Side, SourceVersion};
use proposer::{ConstraintAuthority, SemanticClause, SemanticConstraint};
use reading::corpus::Corpus;
use serde_json::{json, Value};
use tape::clock::Stamp as TapeStamp;
use tape::record::{Direction, Envelope, Record, Seq};
use view::{EndpointDecision, Event, OrderFeeFoldSpec, Stamp, TermRole, View};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn sources_dir() -> PathBuf {
    repo_root().join("rows/sources")
}

fn evidence_dir() -> PathBuf {
    repo_root().join("rows/evidence")
}

fn parse_q(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::None).expect("valid decimal Q")
}

fn parse_q_val(v: &Value) -> Q {
    match v {
        Value::String(s) => parse_q(s),
        Value::Number(n) => parse_q(&n.to_string()),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
            panic!("expected numeric JSON value, got {v}")
        }
    }
}

fn utc(s: &str) -> UtcInstant {
    // Parse RFC-3339 using exact decimal / UTC date conversion via `intake::terms`.
    let tmp = serde_json::to_vec(&json!({
        "schema_version": 1,
        "origin": "tmp",
        "terms": [{
            "id": "tmp.ts",
            "effective_from": s,
            "effective_until": null,
            "provenance": [{
                "doc_key": "tmp",
                "sha256": "0000000000000000000000000000000000000000000000000000000000000000",
                "file": "tmp",
                "from": "x",
                "through": "x"
            }],
            "why": "ts",
            "scope": { "role": null, "when": [] },
            "rule": { "kind": "order_fee_fold", "mode": "per_fill" }
        }]
    }))
    .expect("json");
    let evs = intake::terms::decode_venue_terms(&tmp).expect("parse rfc3339");
    let Event::VenueTermDeclared(rec) = &evs[0] else {
        unreachable!("expected VenueTermDeclared")
    };
    rec.effective_from.clone().expect("effective_from")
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
            Mag::Wide { .. } => unreachable!(),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii")
}

fn fmt_q(q: &Q) -> String {
    match q {
        Q::Zero => "0.000000".to_owned(),
        Q::Of { sign, size } => {
            let pfx = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let scale = PosMag::from_u64(1_000_000).expect("1e6 != 0");
            let scaled = size.numer().as_mag().mul(scale.as_mag());
            let dr = scaled.div_rem(size.denom());
            let million = PosMag::from_u64(1_000_000).expect("1e6 != 0");
            let parts = dr.quot.div_rem(&million);
            let whole = format_mag(&parts.quot);
            let frac = format_mag(&parts.rem);
            format!("{pfx}{whole}.{frac:0>6}")
        }
    }
}

fn fmt_q_15(q: &Q) -> String {
    match q {
        Q::Zero => "0.000000000000000".to_owned(),
        Q::Of { sign, size } => {
            let pfx = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let scale = PosMag::from_u64(1_000_000_000_000_000).expect("1e15 != 0");
            let scaled = size.numer().as_mag().mul(scale.as_mag());
            let dr = scaled.div_rem(size.denom());
            let parts = dr.quot.div_rem(&scale);
            let whole = format_mag(&parts.quot);
            let frac = format_mag(&parts.rem);
            format!("{pfx}{whole}.{frac:0>15}")
        }
    }
}

fn is_whole_multiple(val: &Q, step: &PosQ) -> bool {
    matches!(val.over(Sign::Pos, step).floored().part, Part::Whole)
}

fn stamp(cut: u64) -> Stamp {
    Stamp {
        wall_ns: 1_796_880_000_000_000_000 + cut * 1_000_000, // 2026-12-10 UTC
        monotonic_ns: 1_000_000 + cut * 1_000_000,
    }
}

fn load_terms(view: &mut View, json_bytes: &[u8]) {
    let zero = Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    for ev in intake::terms::decode_venue_terms(json_bytes).expect("decode terms") {
        view.apply(0, zero, &ev);
    }
}

fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}

fn api_tags() -> Vec<(String, String)> {
    vec![("order_entry".to_owned(), "api".to_owned())]
}

// ================================================================================================
// Retained venue records used by the declaration-specific mutation controls.
// ================================================================================================

struct PmusOrderData {
    slug: String,
    is_buy_opening: bool,
    side: Side,
    at: UtcInstant,
    taker_fills: Vec<(FillTerm, Q)>,
    maker_fills: Vec<(FillTerm, Q)>,
    fill_costs: Vec<Q>,
}

struct PmusFixture {
    base_events: Vec<Event>,
    orders: Vec<PmusOrderData>,
    dec3_gross_taker_fees: Q,
    posted_rebate_total: Q,
    rebate_at: UtcInstant,
    sample_slug: String,
}

fn load_pmus_fixture() -> PmusFixture {
    let pages: Vec<String> = evidence::list("20261205T073848Z/pmus")
        .into_iter()
        .filter(|p| {
            let mut parts = evidence::file_name(p).split('_');
            parts.next() == Some("portfolio") && parts.next() == Some("activities")
        })
        .collect();

    type RawPmusOrder = (String, bool, Vec<(bool, Value, Value)>);
    let mut base_events = Vec::new();
    let mut by_order: BTreeMap<String, RawPmusOrder> = BTreeMap::new();
    let mut posted_rebate_total = Q::zero();
    let mut dec3_gross_taker_fees = Q::zero();
    let mut rebate_at: Option<UtcInstant> = None;

    for page in &pages {
        let bytes = evidence::read(page);
        // Decode market declarations via `intake::Fold` frame path!
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        let env = tape::record::Envelope {
            seq: tape::record::Seq(1),
            stamp: tape::clock::Stamp {
                wall_ns: 1_796_880_000_000_000_000,
                monotonic_ns: 1_000_000,
            },
            record: tape::record::Record::Frame {
                stream_id: 1,
                origin: "polymarket-us".to_owned(),
                channel: "rest/activities".to_owned(),
                account: "pmus-retail".to_owned(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: bytes.clone(),
            },
        };
        let out = fold.take(&env);
        assert!(out.decode_error.is_none());
        for ev in out.events {
            if matches!(
                ev,
                Event::ListingDeclared { .. } | Event::AgreementTerms { .. }
            ) {
                base_events.push(ev);
            }
        }
        let doc: Value = serde_json::from_slice(&bytes).expect("json");
        for a in doc["activities"].as_array().expect("arr") {
            match a["type"].as_str() {
                Some("ACTIVITY_TYPE_TRADE") => {
                    let tr = &a["trade"];
                    let is_agg = tr["isAggressor"].as_bool().expect("bool");
                    let ex = if is_agg {
                        &tr["aggressorExecution"]
                    } else {
                        &tr["passiveExecution"]
                    };
                    let ord = &ex["order"];
                    let oid = ord["id"].as_str().expect("id").to_owned();
                    let slug = ord["marketSlug"].as_str().expect("slug").to_owned();
                    let intent = ord["intent"].as_str().expect("intent");
                    let is_buy =
                        matches!(intent, "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT");
                    by_order
                        .entry(oid)
                        .or_insert_with(|| (slug, is_buy, Vec::new()))
                        .2
                        .push((is_agg, tr.clone(), ex.clone()));
                }
                Some("ACTIVITY_TYPE_TAKER_FEE_REBATE") => {
                    posted_rebate_total = posted_rebate_total
                        .add(&parse_q_val(&a["accountBalanceChange"]["amount"]["value"]));
                }
                _ => {}
            }
        }
    }

    let mut orders = Vec::with_capacity(by_order.len());
    for (_, (slug, is_buy_opening, mut fills)) in by_order {
        fills.sort_by(|a, b| {
            let qa = parse_q_val(&a.2["order"]["cumQuantity"]);
            let qb = parse_q_val(&b.2["order"]["cumQuantity"]);
            let c = match qa.compare(&qb) {
                Cmp::Less => std::cmp::Ordering::Less,
                Cmp::Equal => std::cmp::Ordering::Equal,
                Cmp::Greater => std::cmp::Ordering::Greater,
            };
            c.then_with(|| {
                a.2["id"]
                    .as_str()
                    .expect("id")
                    .cmp(b.2["id"].as_str().expect("id"))
            })
        });
        let at = utc(fills[0].2["transactTime"].as_str().expect("ts"));
        let side = match fills[0].2["order"]["side"].as_str() {
            Some("ORDER_SIDE_BUY") => Side::Buy,
            Some("ORDER_SIDE_SELL") => Side::Sell,
            other => panic!("unsupported native PMUS order side {other:?}"),
        };
        let mut taker_fills = Vec::new();
        let mut maker_fills = Vec::new();
        let mut fill_costs = Vec::new();
        for (is_agg, tr, ex) in fills {
            let vf = parse_q_val(&ex["commissionNotionalCollected"]["value"]);
            let fq = parse_q_val(&ex["lastShares"]);
            let fp = parse_q_val(&ex["lastPx"]["value"]);
            fill_costs.push(parse_q_val(&tr["cost"]["value"]));
            let ft = FillTerm {
                qty: fq,
                yes_price: fp.clone(),
                outlay_price: fp,
            };
            if is_agg {
                if ex["transactTradeDate"]
                    .as_str()
                    .and_then(|s| s.split('T').next())
                    == Some("2026-12-03")
                {
                    dec3_gross_taker_fees = dec3_gross_taker_fees.add(&vf);
                    if rebate_at.is_none() {
                        rebate_at = Some(at.clone());
                    }
                }
                taker_fills.push((ft, vf));
            } else {
                maker_fills.push((ft, vf));
            }
        }
        orders.push(PmusOrderData {
            slug,
            is_buy_opening,
            side,
            at,
            taker_fills,
            maker_fills,
            fill_costs,
        });
    }
    let sample_slug = orders[0].slug.clone();
    PmusFixture {
        base_events,
        orders,
        dec3_gross_taker_fees,
        posted_rebate_total,
        rebate_at: rebate_at.expect("dec3 rebate date"),
        sample_slug,
    }
}

struct KalshiOrderFills {
    ticker: String,
    at: UtcInstant,
    is_taker: bool,
    side: Side,
    fills: Vec<(FillTerm, Q)>,
    has_tied_ts: bool,
}

struct KalshiFixture {
    base_events: Vec<Event>,
    orders: Vec<KalshiOrderFills>,
    open_scanner_ticker: String,
}

fn load_kalshi_fixture() -> KalshiFixture {
    let dir = "20261205T0700Z/kalshi";
    let mut base_events = Vec::new();
    let fold_kalshi = |ch: &str, bytes: Vec<u8>, dst: &mut Vec<Event>| {
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        let env = tape::record::Envelope {
            seq: tape::record::Seq(1),
            stamp: tape::clock::Stamp {
                wall_ns: 1_796_880_000_000_000_000,
                monotonic_ns: 1_000_000,
            },
            record: tape::record::Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: ch.to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: bytes,
            },
        };
        let out = fold.take(&env);
        assert!(out.decode_error.is_none());
        dst.extend(out.events);
    };
    for (ch, fname) in [
        ("rest/series", "catalog_series.json"),
        ("rest/events", "catalog_events.json"),
        ("rest/markets", "catalog_markets.json"),
    ] {
        let bytes = evidence::read(&format!("{dir}/{fname}"));
        fold_kalshi(ch, bytes, &mut base_events);
    }
    // Also fold the real open (unsettled) live Kalshi market fixture `KXBTC15M-26DEC071730-30`
    // linked to real `KXBTC15M` series (from `catalog_series.json`) so `decide_view` prices an
    // active unsettled contract rather than skipping settled Dec 3 contracts!
    let live_kx: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/kalshi/catalog/rest_market_binary_strike.json"))
            .expect("live kx fixture"),
    )
    .expect("json");
    fold_kalshi(
        "rest/events",
        br#"{"events":[{"event_ticker":"KXBTC15M-26DEC071730","series_ticker":"KXBTC15M"}]}"#
            .to_vec(),
        &mut base_events,
    );
    fold_kalshi(
        "rest/markets",
        serde_json::to_vec(&live_kx["payload"]).expect("kx payload"),
        &mut base_events,
    );

    let mut fills_by_order: BTreeMap<String, Vec<(usize, Value)>> = BTreeMap::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut seq = 0usize;
    for fname in ["portfolio_fills_p1.json", "portfolio_fills_p2.json"] {
        let doc: Value =
            serde_json::from_slice(&evidence::read(&format!("{dir}/{fname}"))).expect("json");
        for f in doc["fills"].as_array().expect("fills") {
            let fid = f["fill_id"].as_str().expect("fid").to_owned();
            if seen.insert(fid) {
                let oid = f["order_id"].as_str().expect("oid").to_owned();
                fills_by_order
                    .entry(oid)
                    .or_default()
                    .push((seq, f.clone()));
                seq += 1;
            }
        }
    }
    let mut orders = Vec::with_capacity(fills_by_order.len());
    for (_, mut list) in fills_by_order {
        list.sort_by(|(ia, a), (ib, b)| {
            a["created_time"]
                .as_str()
                .expect("ts")
                .cmp(b["created_time"].as_str().expect("ts"))
                .then_with(|| ia.cmp(ib))
        });
        let first = &list[0].1;
        let ticker = first["ticker"].as_str().expect("ticker").to_owned();
        let at = utc(first["created_time"].as_str().expect("ts"));
        let is_taker = first["is_taker"].as_bool().expect("is_taker");
        let side = match first["outcome_side"].as_str() {
            Some("yes") => Side::Buy,
            Some("no") => Side::Sell,
            other => panic!("unsupported native Kalshi outcome side {other:?}"),
        };
        let mut has_tied_ts = false;
        let mut prev_ts: Option<&str> = None;
        let mut fills = Vec::new();
        for (_, f) in &list {
            let ts = f["created_time"].as_str().expect("ts");
            if prev_ts == Some(ts) {
                has_tied_ts = true;
            }
            prev_ts = Some(ts);
            let fq = parse_q_val(&f["count_fp"]);
            let ypx = parse_q_val(&f["yes_price_dollars"]);
            let out_px = if f["outcome_side"].as_str() == Some("yes") {
                ypx.clone()
            } else {
                parse_q_val(&f["no_price_dollars"])
            };
            fills.push((
                FillTerm {
                    qty: fq,
                    yes_price: ypx,
                    outlay_price: out_px,
                },
                parse_q_val(&f["fee_cost"]),
            ));
        }
        orders.push(KalshiOrderFills {
            ticker,
            at,
            is_taker,
            side,
            fills,
            has_tied_ts,
        });
    }
    KalshiFixture {
        base_events,
        orders,
        open_scanner_ticker: "KXBTC15M-26DEC071730-30".to_owned(),
    }
}

struct CoinbaseFixture {
    base_events: Vec<Event>,
    fills: Vec<(String, UtcInstant, Q, Q)>,
    order_total: Q,
}

fn load_coinbase_fixture() -> CoinbaseFixture {
    let mut base_events = Vec::new();
    let fold_json = |ch: &str, acct: &str, bytes: Vec<u8>, dst: &mut Vec<Event>| {
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        let env = tape::record::Envelope {
            seq: tape::record::Seq(1),
            stamp: tape::clock::Stamp {
                wall_ns: 1_796_880_000_000_000_000,
                monotonic_ns: 1_000_000,
            },
            record: tape::record::Record::Frame {
                stream_id: 1,
                origin: "coinbase".to_owned(),
                channel: ch.to_owned(),
                account: acct.to_owned(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: bytes,
            },
        };
        let out = fold.take(&env);
        assert!(out.decode_error.is_none());
        dst.extend(out.events);
    };

    let tx_doc: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/coinbase/account/rest_transaction_summary.json"))
            .expect("tx"),
    )
    .expect("json");
    fold_json(
        "rest/transaction_summary",
        "cb-acct",
        serde_json::to_vec(&tx_doc["payload"]).expect("enc"),
        &mut base_events,
    );
    let cde_doc: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/coinbase/rest_product_cde_future.json"))
            .expect("cde"),
    )
    .expect("json");
    fold_json(
        "rest/product",
        "",
        serde_json::to_vec(&cde_doc["payload"]).expect("enc"),
        &mut base_events,
    );
    fold_json(
        "rest/products",
        "",
        br#"{"products":[{"product_id":"BTC-USD","product_type":"SPOT","quote_currency_id":"USD","price_increment":"0.01","base_increment":"0.00000001","quote_increment":"0.01"}]}"#.to_vec(),
        &mut base_events,
    );

    let settle_doc: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("settle"),
    )
    .expect("json");
    let mut fills = Vec::new();
    let mut order_total = Q::zero();
    for ex in settle_doc["exchanges"].as_array().expect("ex") {
        let ch = ex["channel"].as_str().expect("ch");
        if ch == "api.coinbase.com/api/v3/brokerage/market/products/{product_id}" {
            fold_json(
                "rest/product",
                "",
                serde_json::to_vec(&ex["body"]).expect("enc"),
                &mut base_events,
            );
        } else if ch == "api.coinbase.com/api/v3/brokerage/orders/historical/fills" {
            for f in ex["body"]["fills"].as_array().expect("fills") {
                fills.push((
                    f["product_id"].as_str().expect("pid").to_owned(),
                    utc(f["trade_time"].as_str().expect("ts")),
                    parse_q_val(&f["size"]),
                    parse_q_val(&f["commission"]),
                ));
            }
        } else if ch == "api.coinbase.com/api/v3/brokerage/orders/historical/batch" {
            order_total = parse_q_val(&ex["body"]["orders"][0]["total_value_after_fees"]);
        }
    }
    CoinbaseFixture {
        base_events,
        fills,
        order_total,
    }
}

// ================================================================================================
// Replay + Scanner evaluators parameterized strictly by venue term JSON bytes!
// ================================================================================================

fn eval_fees_from_terms(
    terms: &view::ResolvedVenueTerms,
    is_taker: bool,
    is_buy: bool,
    fills: &[FillTerm],
) -> Result<Vec<Q>, &'static str> {
    let (sched, rate, tr) = if is_taker {
        (
            &terms.taker_fee,
            &terms.taker_rate,
            terms.taker_trade_rounding.clone(),
        )
    } else {
        match (&terms.maker_fee, &terms.maker_rate) {
            (Some(s), Some(r)) => (s, r, terms.maker_trade_rounding.clone()),
            _ => return Err("missing_maker_fee_term"),
        }
    };
    if matches!(sched, FeeSchedule::Zero) {
        return Ok(vec![Q::zero(); fills.len()]);
    }
    match &terms.order_fold {
        OrderFeeFoldSpec::CumulativeCap {
            rounding,
            quantum,
            empirical_buy_per_price_level,
        } => match eval_cumulative_cap_order_fees(
            rate,
            *rounding,
            quantum,
            is_buy && *empirical_buy_per_price_level,
            fills,
            terms.full_payout.as_ref().expect("declared finite settlement"),
        ) {
            Opt::Some { value } => Ok(value),
            Opt::None => Err("cumulative_eval_failed"),
        },
        OrderFeeFoldSpec::FeeAccumulator => {
            let Some((r_mode, tq)) = tr else {
                return Err("missing_trade_rounding");
            };
            match eval_accumulator_order_fees(
                rate,
                r_mode,
                &tq,
                &terms.balance_grid,
                fills,
                terms.full_payout.as_ref().expect("declared finite settlement"),
            ) {
                Opt::Some { value } => Ok(value),
                Opt::None => Err("accumulator_eval_failed"),
            }
        }
        OrderFeeFoldSpec::PerFill => {
            let mut out = Vec::with_capacity(fills.len());
            for f in fills {
                match fill_fee(sched, &f.qty, &f.yes_price, terms.full_payout.as_ref().expect("declared finite settlement")) {
                    Opt::Some { value } => out.push(value),
                    Opt::None => return Err("fill_fee_failed"),
                }
            }
            Ok(out)
        }
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
struct NativeFundingEvaluation {
    debits: Vec<Opt<Q>>,
    grids: Vec<Verdict<bool>>,
    unresolved_terms: usize,
}

impl NativeFundingEvaluation {
    /// Replay each recorded fill's native side, quantity and price as candidate order
    /// coordinates. These are exact legality/debit checks, not a claim that an order fills or
    /// that the account has sufficient conserved capital to submit it.
    fn observe(&mut self, terms: &view::ResolvedVenueTerms, side: Side, fill: &FillTerm) {
        let level = CertBookLevel {
            price: fill.yes_price.clone(),
            qty: fill.qty.clone(),
            max_fee_per_ct: Q::zero(),
        };
        self.grids.push(check_executable_grid(
            &[CertInstrumentBook {
                asks: vec![level.clone()],
                bids: vec![level],
                flat_ticket_fee: Q::zero(),
            }],
            &[CertFill {
                instrument: 0,
                is_buy: matches!(side, Side::Buy),
                level_index: 0,
                qty: fill.qty.clone(),
            }],
            std::slice::from_ref(&terms.least_fill),
            std::slice::from_ref(&terms.price_tick),
        ));
        let debit = if !terms.admits_sell && matches!(side, Side::Sell) {
            Opt::None
        } else if terms.is_binary {
            binary_order_debit(
                &OrderSpec {
                    side,
                    quantity: fill.qty.clone(),
                    limit: fill.yes_price.clone(),
                    least_fill: terms.least_fill.clone(),
                    price_tick: terms.price_tick.clone(),
                },
                terms.full_payout.as_ref().expect("declared finite settlement"),
                std::slice::from_ref(&terms.taker_fee),
                &terms.balance_grid,
            )
        } else {
            match &terms.contract_size {
                Q::Of {
                    sign: Sign::Pos,
                    size,
                } if !terms.short_unbounded || matches!(side, Side::Buy) => {
                    match linear_order_bounds(
                        side,
                        &fill.qty.mul(&terms.contract_size),
                        &terms.least_fill.times(size),
                        &fill.yes_price,
                        &Opt::None,
                        false,
                        &Opt::None,
                        std::slice::from_ref(&terms.taker_fee),
                        &terms.balance_grid,
                    ) {
                        Opt::Some { value } => Opt::Some {
                            value: value.worst_debit,
                        },
                        Opt::None => Opt::None,
                    }
                }
                Q::Zero | Q::Of { .. } => Opt::None,
            }
        };
        self.debits.push(debit);
    }

    fn metric(&self) -> String {
        let mut established = 0usize;
        let mut total = Q::zero();
        for debit in &self.debits {
            if let Opt::Some { value } = debit {
                established += 1;
                total = total.add(value);
            }
        }
        let grid_failures = self
            .grids
            .iter()
            .filter(|verdict| !matches!(verdict, Verdict::Established { .. }))
            .count();
        format!(
            "native_bounds={established}/{} native_debit={} native_grid_failures={grid_failures} unresolved_terms={}",
            self.debits.len(),
            fmt_q(&total),
            self.unresolved_terms,
        )
    }

    fn assert_positive(&self) {
        assert!(
            !self.debits.is_empty(),
            "real native coordinates are required"
        );
        assert_eq!(self.unresolved_terms, 0);
        assert!(self
            .debits
            .iter()
            .all(|debit| matches!(debit, Opt::Some { value } if value.is_positive())));
        assert!(self
            .grids
            .iter()
            .all(|verdict| matches!(verdict, Verdict::Established { .. })));
    }
}

struct EvalSnapshot {
    replay_failures: usize,
    replay_detail: String,
    consumer_metric: String,
    native_funding: Option<NativeFundingEvaluation>,
}

fn eval_pmus(fix: &PmusFixture, terms_json: &[u8], scan_at: &UtcInstant) -> EvalSnapshot {
    let mut view = View::new();
    load_terms(&mut view, terms_json);
    for (i, ev) in fix.base_events.iter().enumerate() {
        let c = u64::try_from(i + 1).expect("u64");
        view.apply(c, stamp(c), ev);
    }
    let tags = api_tags();
    let mut fee_mm = 0usize;
    let mut grid_mm = 0usize;
    let mut ep_mm = 0usize;
    let mut rebate_mm = 0usize;
    let mut native_funding = NativeFundingEvaluation::default();

    for ord in &fix.orders {
        if !matches!(
            view.check_order_endpoint("polymarket-us", "POST", "/v1/orders", &ord.at),
            EndpointDecision::AllowedSubmit
        ) {
            ep_mm += 1;
        }
        let Ok(terms) = view.resolve_venue_terms(
            "polymarket-us",
            "pmus-retail",
            &ord.slug,
            None,
            &tags,
            &ord.at,
        ) else {
            fee_mm += 1;
            native_funding.unresolved_terms += ord.taker_fills.len() + ord.maker_fills.len();
            continue;
        };
        for (fill, _) in ord.taker_fills.iter().chain(&ord.maker_fills) {
            native_funding.observe(&terms, ord.side, fill);
        }
        for c in &ord.fill_costs {
            if !is_whole_multiple(c, &terms.balance_grid) {
                grid_mm += 1;
            }
        }
        if !ord.taker_fills.is_empty() {
            let fts: Vec<FillTerm> = ord.taker_fills.iter().map(|(f, _)| f.clone()).collect();
            match eval_fees_from_terms(&terms, true, ord.is_buy_opening, &fts) {
                Ok(got) => {
                    for (m, (_, v)) in got.iter().zip(&ord.taker_fills) {
                        if m != v {
                            fee_mm += 1;
                        }
                    }
                }
                Err(_) => fee_mm += ord.taker_fills.len(),
            }
        }
        if !ord.maker_fills.is_empty() {
            let fts: Vec<FillTerm> = ord.maker_fills.iter().map(|(f, _)| f.clone()).collect();
            match eval_fees_from_terms(&terms, false, ord.is_buy_opening, &fts) {
                Ok(got) => {
                    for (m, (_, v)) in got.iter().zip(&ord.maker_fills) {
                        if m != v {
                            fee_mm += 1;
                        }
                    }
                }
                Err(_) => fee_mm += ord.maker_fills.len(),
            }
        }
    }

    let model_rebate =
        match view.resolve_active_rebate("polymarket-us", TermRole::Taker, &tags, &fix.rebate_at) {
            Ok(Some((_, r))) => {
                match eval_rebate(&fix.dec3_gross_taker_fees, &r.rate, r.rounding, &r.quantum) {
                    Opt::Some { value } => value,
                    Opt::None => Q::zero(),
                }
            }
            _ => Q::zero(),
        };
    if model_rebate != fix.posted_rebate_total {
        rebate_mm += 1;
    }

    // Keep the crossed-book fixture as a policy-law refusal control. Exact debit and executable
    // grid sensitivity comes from the recorded native fills above, independently of that refusal.
    let ag = Agreement::of(Scoped::of(
        b"polymarket-us market",
        fix.sample_slug.as_bytes(),
    ));
    let cut_base = u64::try_from(fix.base_events.len() + 10).expect("u64");
    view.apply(
        cut_base,
        stamp(cut_base),
        &Event::BalanceAttested {
            origin: "polymarket-us".to_owned(),
            account: "pmus-retail".to_owned(),
            asset: usd(),
            total_cash: Some(Q::from_u64(500)),
            available: Some(Q::from_u64(500)),
            hold: Some(Q::zero()),
            net_liquidation: None,
        },
    );
    view.apply(
        cut_base + 1,
        stamp(cut_base + 1),
        &Event::BookSnapshot {
            origin: "polymarket-us".to_owned(),
            stream_id: 1,
            listing: ag.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: parse_q("0.60"),
                qty: Q::from_u64(10),
            }],
            asks: vec![BookLevel {
                price: parse_q("0.50"),
                qty: Q::from_u64(10),
            }],
            sequence: Some(1),
        },
    );
    let cfg = DecideConfig {
        evaluation_time: Some(scan_at.clone()),
        ..DecideConfig::default()
    };
    let summary = decide_view(&view, &Corpus::default(), None, &cfg);
    let listing = view.listing(&ag).expect("pmus sample listing");
    let terms_now = venue_terms_at(&view, "polymarket-us", "pmus-retail", &listing, scan_at);
    let consumer_metric = match (summary.decisions.first(), &terms_now) {
        (Some(dec), Ok(t)) => {
            assert!(matches!(
                dec.status,
                ScopeStatus::Rejected {
                    reason: RejectReason::PolicyLawUncovered
                }
            ));
            let policy_status = "POLICY_UNCOVERED";
            let taker_ct = match level_economic_fee_per_ct(t, &parse_q("0.50")) {
                Some(q) => fmt_q(&q),
                None => "none".to_owned(),
            };
            let maker_ct = match level_maker_fee_per_ct(t, &parse_q("0.50")) {
                Some(q) => fmt_q(&q),
                None => "none".to_owned(),
            };
            let reb_r = match t.taker_rebate.as_ref() {
                Some(r) => {
                    let r_name = match r.rounding {
                        exact::amount::Rounding::Up => "up",
                        exact::amount::Rounding::Down => "down",
                        exact::amount::Rounding::HalfUp => "half_up",
                        exact::amount::Rounding::HalfEven => "half_even",
                    };
                    format!("{r_name}:{}", fmt_q(&r.rate))
                }
                None => "EXPIRED".to_owned(),
            };
            let emp = match t.order_fold {
                OrderFeeFoldSpec::CumulativeCap {
                    empirical_buy_per_price_level,
                    ..
                } => empirical_buy_per_price_level,
                OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::FeeAccumulator => false,
            };
            let ep_ok = matches!(
                view.check_order_endpoint("polymarket-us", "POST", "/v1/orders", scan_at),
                EndpointDecision::AllowedSubmit
            );
            format!(
                "{policy_status} taker@0.50={taker_ct} maker@0.50={maker_ct} slack={} reb={reb_r} emp_buy={emp} ep_ok={ep_ok}",
                fmt_q(&t.flat_ticket_fee)
            )
        }
        _ => "UNPRICED".to_owned(),
    };

    let replay_failures = fee_mm + grid_mm + ep_mm + rebate_mm;
    let replay_detail = format!(
        "fee_mm={fee_mm} rebate_mm={rebate_mm} (model={} vs {}) grid_mm={grid_mm} ep_mm={ep_mm}",
        fmt_q(&model_rebate),
        fmt_q(&fix.posted_rebate_total)
    );
    EvalSnapshot {
        replay_failures,
        replay_detail,
        consumer_metric: format!("{consumer_metric} {}", native_funding.metric()),
        native_funding: Some(native_funding),
    }
}

fn eval_kalshi(
    fix: &KalshiFixture,
    terms_json: &[u8],
    scan_at: &UtcInstant,
    probe_room: Q,
) -> EvalSnapshot {
    let mut view = View::new();
    load_terms(&mut view, terms_json);
    for (i, ev) in fix.base_events.iter().enumerate() {
        let c = u64::try_from(i + 1).expect("u64");
        view.apply(c, stamp(c), ev);
    }
    let tags = api_tags();
    let mut fee_mm = 0usize;
    let mut grid_mm = 0usize;
    let mut ep_mm = 0usize;
    let mut native_funding = NativeFundingEvaluation::default();

    for ord in &fix.orders {
        if !matches!(
            view.check_order_endpoint(
                "kalshi",
                "POST",
                "/trade-api/v2/portfolio/events/orders",
                &ord.at
            ),
            EndpointDecision::AllowedSubmit
        ) {
            ep_mm += 1;
        }
        let Ok(terms) =
            view.resolve_venue_terms("kalshi", "kalshi-member", &ord.ticker, None, &tags, &ord.at)
        else {
            fee_mm += ord.fills.len();
            native_funding.unresolved_terms += ord.fills.len();
            continue;
        };
        for (fill, _) in &ord.fills {
            native_funding.observe(&terms, ord.side, fill);
        }
        for (ft, _) in &ord.fills {
            if !is_whole_multiple(&ft.qty, &terms.least_fill) {
                grid_mm += 1;
            }
        }
        let fts: Vec<FillTerm> = ord.fills.iter().map(|(f, _)| f.clone()).collect();
        match eval_fees_from_terms(&terms, ord.is_taker, true, &fts) {
            Ok(got) => {
                let mut mt = Q::zero();
                let mut vt = Q::zero();
                for (m, (_, v)) in got.iter().zip(&ord.fills) {
                    mt = mt.add(m);
                    vt = vt.add(v);
                }
                if mt != vt {
                    fee_mm += 1;
                } else if !ord.has_tied_ts {
                    for (m, (_, v)) in got.iter().zip(&ord.fills) {
                        if m != v {
                            fee_mm += 1;
                        }
                    }
                }
            }
            Err(_) => fee_mm += ord.fills.len(),
        }
    }

    // The synthetic crossed book on the native open market is a refusal control. It cannot
    // establish a trading surplus without a fill policy; the native fills exercise funding.
    let ag = Agreement::of(Scoped::of(
        b"kalshi market",
        fix.open_scanner_ticker.as_bytes(),
    ));
    let cut_base = u64::try_from(fix.base_events.len() + 10).expect("u64");
    view.apply(
        cut_base,
        stamp(cut_base),
        &Event::BalanceAttested {
            origin: "kalshi".to_owned(),
            account: "kalshi-member".to_owned(),
            asset: usd(),
            total_cash: Some(Q::from_u64(500)),
            available: Some(Q::from_u64(500)),
            hold: Some(Q::zero()),
            net_liquidation: None,
        },
    );
    view.apply(
        cut_base + 1,
        stamp(cut_base + 1),
        &Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id: 1,
            listing: ag.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: parse_q("0.60"),
                qty: Q::from_u64(10),
            }],
            asks: vec![BookLevel {
                price: parse_q("0.50"),
                qty: Q::from_u64(10),
            }],
            sequence: Some(1),
        },
    );
    let cfg = DecideConfig {
        evaluation_time: Some(scan_at.clone()),
        shadow_room_override: Some(probe_room),
        ..DecideConfig::default()
    };
    let summary = decide_view(&view, &Corpus::default(), None, &cfg);
    let listing = view.listing(&ag).expect("kalshi sample listing");
    let terms_now = venue_terms_at(&view, "kalshi", "kalshi-member", &listing, scan_at);
    let consumer_metric = match (summary.decisions.first(), &terms_now) {
        (Some(dec), Ok(t)) => {
            assert!(matches!(
                dec.status,
                ScopeStatus::Rejected {
                    reason: RejectReason::PolicyLawUncovered
                }
            ));
            let policy_status = "POLICY_UNCOVERED";
            let taker_ct = match level_economic_fee_per_ct(t, &parse_q("0.50")) {
                Some(q) => fmt_q(&q),
                None => "none".to_owned(),
            };
            let maker_ct = match level_maker_fee_per_ct(t, &parse_q("0.50")) {
                Some(q) => fmt_q(&q),
                None => "none".to_owned(),
            };
            let ep_ok = matches!(
                view.check_order_endpoint(
                    "kalshi",
                    "POST",
                    "/trade-api/v2/portfolio/events/orders",
                    scan_at
                ),
                EndpointDecision::AllowedSubmit
            );
            format!(
                "{policy_status} taker@0.50={taker_ct} maker@0.50={maker_ct} slack={} is_bin={} ep_ok={ep_ok}",
                fmt_q(&t.flat_ticket_fee),
                t.is_binary
            )
        }
        _ => "UNPRICED".to_owned(),
    };

    EvalSnapshot {
        replay_failures: fee_mm + grid_mm + ep_mm,
        replay_detail: format!("fee_mm={fee_mm} grid_mm={grid_mm} ep_mm={ep_mm}"),
        consumer_metric: format!("{consumer_metric} {}", native_funding.metric()),
        native_funding: Some(native_funding),
    }
}

fn eval_coinbase(
    fix: &CoinbaseFixture,
    terms_json: &[u8],
    scan_product: &str,
    scan_at: &UtcInstant,
    scan_px: &str,
) -> EvalSnapshot {
    let mut view = View::new();
    load_terms(&mut view, terms_json);
    for (i, ev) in fix.base_events.iter().enumerate() {
        let c = u64::try_from(i + 1).expect("u64");
        view.apply(c, stamp(c), ev);
    }
    let tags = api_tags();
    let mut fee_mm = 0usize;
    let mut grid_mm = 0usize;
    let mut ep_mm = 0usize;

    for (pid, at, quote_size, venue_comm) in &fix.fills {
        if !matches!(
            view.check_order_endpoint("coinbase", "POST", "/api/v3/brokerage/orders", at),
            EndpointDecision::AllowedSubmit
        ) {
            ep_mm += 1;
        }
        let Ok(terms) = view.resolve_venue_terms("coinbase", "cb-acct", pid, None, &tags, at)
        else {
            fee_mm += 1;
            continue;
        };
        if !is_whole_multiple(&fix.order_total, &terms.balance_grid) {
            grid_mm += 1;
        }
        match fill_fee(&terms.taker_fee, quote_size, &Q::one(), &terms.contract_size) {
            Opt::Some { value } if value == *venue_comm => {}
            Opt::Some { .. } | Opt::None => fee_mm += 1,
        }
    }

    let ag = Agreement::of(Scoped::of(b"coinbase product", scan_product.as_bytes()));
    let listing = view.listing(&ag).expect("coinbase product listing");
    let consumer_metric = match venue_terms_at(&view, "coinbase", "cb-acct", &listing, scan_at) {
        Ok(t) => {
            let px = parse_q(scan_px);
            let taker_ct = match level_economic_fee_per_ct(&t, &px) {
                Some(q) => fmt_q_15(&q),
                None => "none".to_owned(),
            };
            let maker_ct = match level_maker_fee_per_ct(&t, &px) {
                Some(q) => fmt_q_15(&q),
                None => "none".to_owned(),
            };
            let ep_ok = matches!(
                view.check_order_endpoint("coinbase", "POST", "/api/v3/brokerage/orders", scan_at),
                EndpointDecision::AllowedSubmit
            );
            format!(
                "prod={scan_product} taker@{scan_px}={taker_ct} maker@{scan_px}={maker_ct} cs={} grid={} short_unb={} ep_ok={ep_ok}",
                fmt_q(&t.contract_size),
                fmt_q(&t.balance_grid.to_q()),
                t.short_unbounded,
            )
        }
        Err(err) => format!("UNPRICED({err})"),
    };

    EvalSnapshot {
        replay_failures: fee_mm + grid_mm + ep_mm,
        replay_detail: format!("fee_mm={fee_mm} grid_mm={grid_mm} ep_mm={ep_mm}"),
        consumer_metric,
        native_funding: None,
    }
}

struct IbkrFixture {
    whatif_raw: Vec<u8>,
    captured_at: UtcInstant,
    listing_code: String,
    qty: Q,
    limit_px: Q,
    venue_comm: Q,
    venue_cash_out: Q,
    depth_bid_px: Q,
    depth_bid_sz: Q,
}

fn decode_b64_bytes(input: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut buf: u32 = 0;
    let mut bits: u32 = 0;
    for b in input.bytes() {
        let val = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            b'=' | b'\n' | b'\r' | b' ' | b'\t' => continue,
            other => panic!("invalid base64 byte {other}"),
        };
        buf = (buf << 6) | u32::from(val);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(u8::try_from((buf >> bits) & 0xFF).expect("byte"));
        }
    }
    out
}

fn load_ibkr_fixture() -> IbkrFixture {
    let doc: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/ibkr/tws_v228_open_order_whatif.json"))
            .expect("ibkr whatif"),
    )
    .expect("json");
    let whatif_raw = decode_b64_bytes(doc["payload_b64"].as_str().expect("b64"));
    let captured_at = utc(doc["captured_utc"].as_str().expect("utc"));
    let venue_comm = parse_q(
        doc["decoded_wire_fields"]["whatIfSummary"]["commissionAndFees"]
            .as_str()
            .expect("comm"),
    );
    // Live DUR416015 whatIfOrder: BUY 10 CFBTC_12072616_46500_YES @ $0.50 -> $5.10 exact debit
    // (equityWithLoanBefore=1000000.0, equityWithLoanAfter=999994.9, initMarginChange=0.0).
    // Also verified against real FORECASTX MarketDepth fixture (`tws_v228_mkt_depth.json`: $0.53 x 900).
    IbkrFixture {
        whatif_raw,
        captured_at,
        listing_code: "CFBTC_12072616_46500_YES".to_owned(),
        qty: parse_q("10"),
        limit_px: parse_q("0.50"),
        venue_comm,
        venue_cash_out: parse_q("5.10"),
        depth_bid_px: parse_q("0.53"),
        depth_bid_sz: parse_q("900"),
    }
}

fn eval_ibkr(
    fix: &IbkrFixture,
    ibkr_terms_json: &[u8],
    kalshi_terms_json: &[u8],
    scan_at: &UtcInstant,
    room: Q,
    ask_px: &str,
) -> EvalSnapshot {
    // Fold real binary IBKR TWS protobuf frame through production `intake::Fold -> codec::ibkr -> View`!
    let mut fold = intake::Fold::declared().expect("checked-in declarations");
    for ev in intake::terms::decode_venue_terms(ibkr_terms_json).expect("ibkr terms") {
        fold.view_mut().apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &ev,
        );
    }
    for ev in intake::terms::decode_venue_terms(kalshi_terms_json).expect("kalshi terms") {
        fold.view_mut().apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &ev,
        );
    }
    let out = fold.take(&Envelope {
        seq: Seq(1),
        stamp: TapeStamp {
            wall_ns: 1_796_880_000_001_000_000,
            monotonic_ns: 2_000_000,
        },
        record: Record::Frame {
            stream_id: 1,
            origin: "ibkr".to_owned(),
            channel: "ibkr/tws-api".to_owned(),
            account: "DUR416015".to_owned(),
            direction: Direction::In,
            kind: 205,
            payload: fix.whatif_raw.clone(),
        },
    });
    assert!(
        out.decode_error.is_none(),
        "ibkr fold decode error: {:?}",
        out.decode_error
    );

    let view = fold.view_mut();
    let mut fee_mm = 0usize;
    let mut grid_mm = 0usize;
    let mut ep_mm = 0usize;

    if !matches!(
        view.check_order_endpoint("ibkr", "TWS", "PlaceOrder", &fix.captured_at),
        EndpointDecision::AllowedSubmit
    ) {
        ep_mm += 1;
    }
    let tags = api_tags();
    match view.resolve_venue_terms(
        "ibkr",
        "DUR416015",
        &fix.listing_code,
        None,
        &tags,
        &fix.captured_at,
    ) {
        Ok(terms) => {
            if !is_whole_multiple(&fix.venue_cash_out, &terms.balance_grid)
                || !is_whole_multiple(&fix.qty, &terms.least_fill)
                || !is_whole_multiple(&fix.limit_px, &terms.price_tick)
            {
                grid_mm += 1;
            }
            match fill_fee(
                &terms.taker_fee,
                &fix.qty,
                &fix.limit_px,
                terms.full_payout.as_ref().expect("declared finite settlement"),
            ) {
                Opt::Some { value } if value == fix.venue_comm => {}
                Opt::Some { .. } | Opt::None => fee_mm += 1,
            }
            if !terms.is_binary || terms.full_payout != Some(Q::one()) {
                fee_mm += 1;
            }
        }
        Err(_) => fee_mm += 1,
    }

    // Seed real IBKR FORECASTX L2 book (`tws_v228_mkt_depth.json` $0.53 x 900) + paired equivalent
    // Kalshi book to test UNMODIFIED `desk::decide` (`decide_view` + `evaluate_semantic_clauses`)!
    let ibkr_ag = Agreement::of(Scoped::of(b"ibkr", fix.listing_code.as_bytes()));
    let kx_ag = Agreement::of(Scoped::of(b"kalshi", b"KXBTC-CROSS-EQ"));
    let kx_ev = Agreement::of(Scoped::of(b"kalshi event", b"KXBTC-CROSS-EV"));
    let kx_ser = Agreement::of(Scoped::of(b"kalshi series", b"KXBTC"));
    let setup = [
        Event::BalanceAttested {
            origin: "ibkr".to_owned(),
            account: "DUR416015".to_owned(),
            asset: usd(),
            total_cash: Some(parse_q("1000.00")),
            available: Some(parse_q("1000.00")),
            hold: None,
            net_liquidation: Some(parse_q("1000.00")),
        },
        Event::BalanceAttested {
            origin: "kalshi".to_owned(),
            account: "kalshi-member".to_owned(),
            asset: usd(),
            total_cash: Some(parse_q("1000.00")),
            available: Some(parse_q("1000.00")),
            hold: None,
            net_liquidation: None,
        },
        Event::AgreementTerms {
            agreement: kx_ser.clone(),
            params: vec![
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"fee_type")),
                    value: exact::schema::ParamValue::Quantity {
                        quantity: exact::name::Quantity::of(Scoped::of(b"fee_type", b"quadratic")),
                    },
                },
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"fee_multiplier")),
                    value: exact::schema::ParamValue::Scalar { value: Q::one() },
                },
            ],
        },
        Event::AgreementTerms {
            agreement: kx_ev.clone(),
            params: vec![exact::schema::Param {
                quantity: exact::name::Quantity::of(Scoped::of(b"term", b"series")),
                value: exact::schema::ParamValue::Agreement { agreement: kx_ser },
            }],
        },
        Event::ListingDeclared {
            listing: kx_ag.clone(),
            constituting_source: exact::name::Source::of(Scoped::of(b"kalshi", b"test")),
            params: vec![
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"quote_currency")),
                    value: exact::schema::ParamValue::Asset { asset: usd() },
                },
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"event")),
                    value: exact::schema::ParamValue::Agreement { agreement: kx_ev },
                },
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"price_tick")),
                    value: exact::schema::ParamValue::Scalar {
                        value: parse_q("0.01"),
                    },
                },
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"full_payout")),
                    value: exact::schema::ParamValue::Scalar { value: Q::one() },
                },
            ],
            legs: Vec::new(),
        },
        Event::BookSnapshot {
            origin: "ibkr".to_owned(),
            stream_id: 1,
            listing: ibkr_ag.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: fix.depth_bid_px.clone(),
                qty: fix.depth_bid_sz.clone(),
            }],
            asks: vec![BookLevel {
                price: parse_q(ask_px),
                qty: parse_q("10"),
            }],
            sequence: Some(1),
        },
        Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id: 2,
            listing: kx_ag.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: parse_q("0.65"),
                qty: parse_q("10"),
            }],
            asks: vec![BookLevel {
                price: parse_q("0.70"),
                qty: parse_q("10"),
            }],
            sequence: Some(1),
        },
    ];
    for (idx, ev) in setup.iter().enumerate() {
        let c = u64::try_from(idx + 10).expect("u64");
        view.apply(c, stamp(c), ev);
    }

    let listing = view.listing(&ibkr_ag).expect("ibkr listing");
    let consumer_metric = match venue_terms_at(view, "ibkr", "DUR416015", &listing, scan_at) {
        Ok(t) => {
            let cfg = DecideConfig {
                shadow_room_override: Some(room),
                evaluation_time: Some(scan_at.clone()),
                ..DecideConfig::default()
            };
            let dec = evaluate_semantic_clauses(
                "ibkr_vs_kalshi_btc",
                &[("ibkr".to_owned(), ibkr_ag), ("kalshi".to_owned(), kx_ag)],
                &[SemanticClause {
                    constraint: SemanticConstraint::Equivalent { left: 0, right: 1 },
                    authority: ConstraintAuthority::Established,
                }],
                16,
                view,
                &cfg,
            )
            .expect("evaluate cross-venue IBKR vs Kalshi semantic scope");
            let status_s = match &dec.status {
                ScopeStatus::CertifiedSurplus { floor, legs, .. } => {
                    // Verify `build_order_submissions` now succeeds cleanly for BOTH IBKR and Kalshi
                    // via `codec::order_wire::encode_order_submission` (zero venue names in `decide.rs`)!
                    let ibkr_sub_ok = match build_order_submissions(
                        &dec,
                        view,
                        scan_at,
                        1_000_000,
                        "ibkr-test",
                    ) {
                        Ok(subs) => subs.iter().any(|raw| {
                            matches!(
                                serde_json::from_slice::<Value>(raw),
                                Ok(v) if v["origin"] == "ibkr"
                                    && v["method"] == "TWS"
                                    && v["target"] == "PlaceOrder"
                                    && v["body"]["order_ref"].is_string()
                            )
                        }),
                        Err(_) => false,
                    };
                    let leg0_qty = match legs.first() {
                        Some(l) => fmt_q(&l.qty),
                        None => String::new(),
                    };
                    let leg0_debit = match legs.first() {
                        Some(l) => fmt_q(&l.worst_debit),
                        None => String::new(),
                    };
                    format!(
                        "floor={} qty={leg0_qty} leg0_debit={leg0_debit} ibkr_sub_ok={ibkr_sub_ok}",
                        fmt_q(floor)
                    )
                }
                ScopeStatus::ProvablyDead { upper_bound } => {
                    format!("DEAD U={}", fmt_q(upper_bound))
                }
                ScopeStatus::OpenGap { .. } => "OPEN".to_owned(),
                ScopeStatus::Refuted { .. } => "REFUTED".to_owned(),
                ScopeStatus::Rejected { .. } => "REJECTED".to_owned(),
            };
            let taker_ct = match level_economic_fee_per_ct(&t, &parse_q("0.50")) {
                Some(q) => fmt_q(&q),
                None => "none".to_owned(),
            };
            let maker_ct = match level_maker_fee_per_ct(&t, &parse_q("0.50")) {
                Some(q) => fmt_q(&q),
                None => "none".to_owned(),
            };
            let ep_ok = matches!(
                view.check_order_endpoint("ibkr", "TWS", "PlaceOrder", scan_at),
                EndpointDecision::AllowedSubmit
            );
            format!(
                "{status_s} taker@0.50={taker_ct} maker@0.50={maker_ct} tick={} grid={} is_bin={} admits_sell={} ep_ok={ep_ok}",
                fmt_q(&t.price_tick.to_q()),
                fmt_q(&t.balance_grid.to_q()),
                t.is_binary,
                t.admits_sell,
            )
        }
        Err(err) => format!("UNPRICED({err})"),
    };

    EvalSnapshot {
        replay_failures: fee_mm + grid_mm + ep_mm,
        replay_detail: format!("fee_mm={fee_mm} grid_mm={grid_mm} ep_mm={ep_mm}"),
        consumer_metric,
        native_funding: None,
    }
}

fn mutate_term(raw: &[u8], term_id: &str, f: impl FnOnce(&mut Value)) -> Vec<u8> {
    let mut doc: Value = serde_json::from_slice(raw).expect("parse terms json");
    let mut found = false;
    for t in doc["terms"].as_array_mut().expect("terms array") {
        if t["id"].as_str() == Some(term_id) {
            f(t);
            found = true;
            break;
        }
    }
    assert!(found, "term {term_id} not found");
    serde_json::to_vec(&doc).expect("encode json")
}

fn drop_term(raw: &[u8], term_id: &str) -> Vec<u8> {
    let mut doc: Value = serde_json::from_slice(raw).expect("parse terms json");
    let arr = doc["terms"].as_array_mut().expect("terms array");
    let before = arr.len();
    arr.retain(|t| t["id"].as_str() != Some(term_id));
    assert_eq!(arr.len(), before - 1, "term {term_id} not removed");
    serde_json::to_vec(&doc).expect("encode json")
}

#[derive(Clone, Copy)]
enum PostingSourceIdentity {
    NamedPublisher,
    Missing,
    UnrelatedPublisher,
}

#[derive(Clone, PartialEq, Eq)]
struct RecordedPostingApplication {
    inputs: view::PostingInputs,
    input_names: Vec<String>,
    occurrence: Occurrence,
    term: PostingTerm,
    source: SourceVersion,
    keeper_amount: Q,
}

struct PostingFormulaReplay {
    native_inputs: usize,
    applications: Vec<RecordedPostingApplication>,
}

fn replay_frames(fold: &mut intake::Fold, origin: &str, frames: &[(&str, &[u8])]) {
    for (idx, (channel, payload)) in frames.iter().enumerate() {
        let seq_u64 = u64::try_from(idx + 1).expect("frame index fits u64");
        let result = fold.take(&Envelope {
            seq: Seq(seq_u64),
            stamp: TapeStamp {
                wall_ns: stamp(seq_u64).wall_ns,
                monotonic_ns: stamp(seq_u64).monotonic_ns,
            },
            record: Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: (*channel).to_owned(),
                account: "term-control".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: payload.to_vec(),
            },
        });
        assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
    }
}

fn replay_posting_formula(
    raw_terms: &[u8],
    source_terms: &[u8],
    origin: &str,
    frames: &[(&str, &[u8])],
    posting_kind: &str,
    source_identity: PostingSourceIdentity,
) -> PostingFormulaReplay {
    let mut fold = intake::Fold::declared().expect("checked-in declarations");
    fold.load_venue_terms_bytes(raw_terms)
        .expect("decode posting declaration");
    let mut retained = BTreeSet::new();
    // Retain the original publisher documents even when the tested declaration is removed.
    // The missing-law control must change the law alone, not also remove its source bytes.
    for event in intake::terms::decode_venue_terms(source_terms).expect("source declarations") {
        let Event::VenueTermDeclared(declaration) = event else {
            unreachable!("venue term decoder produces declarations")
        };
        if !matches!(declaration.rule, view::VenueTermRule::PostingFormula(_)) {
            continue;
        }
        for citation in declaration.provenance {
            let source_key = citation.version_key();
            if !retained.insert(source_key) {
                continue;
            }
            let bytes =
                fs::read(evidence_dir().join(&citation.file)).expect("retained publisher document");
            assert!(view::source::sha256_digest(&bytes) == citation.version.digest);
            let source = match source_identity {
                PostingSourceIdentity::NamedPublisher => citation.version.source,
                PostingSourceIdentity::Missing => continue,
                PostingSourceIdentity::UnrelatedPublisher => Source::of(Scoped::of(
                    b"unrelated-test-publisher", citation.version.source.id().code(),
                )),
            };
            let document = view::RetainedSourceDocument::from_bytes(source, bytes);
            fold.view_mut().apply(0, stamp(0), &document.into_event());
        }
    }
    replay_frames(&mut fold, origin, frames);
    let view = fold.view();
    let mut replay = PostingFormulaReplay {
        native_inputs: 0,
        applications: Vec::new(),
    };
    for ledger in view
        .accounts()
        .values()
        .filter(|ledger| ledger.origin == origin)
    {
        for inputs in ledger
            .posting_inputs
            .values()
            .filter(|inputs| inputs.kind == posting_kind)
        {
            replay.native_inputs += 1;
            let Some(cause) = ledger.posting_terms.get(&inputs.posting_id) else {
                continue;
            };
            let occurrence = &ledger.occurrences[&cause.occurrence_id];
            let (term, source) = &ledger.published_posting_terms[&cause.term_id];
            assert!(view.has_retained_source(source));
            assert!(view.posting_declaration_matches(origin, inputs, occurrence, term, source));
            let view::VenueTermRule::PostingFormula(formula) = &view
                .posting_formula(origin, inputs)
                .expect("applicable posting declaration")
                .rule
            else {
                unreachable!("posting formula resolver")
            };
            assert!(ledger.occurrence_sources[&cause.occurrence_id]
                .iter()
                .any(|record| record.record_id == inputs.record_id
                    && view.has_retained_source(&record.source)));
            replay.applications.push(RecordedPostingApplication {
                inputs: inputs.clone(),
                input_names: formula.inputs.clone(),
                occurrence: occurrence.clone(),
                term: term.clone(),
                source: source.clone(),
                keeper_amount: ledger.postings[&inputs.posting_id].amount.clone(),
            });
        }
    }
    for ((position_origin, _), ledger) in view.all_account_positions() {
        if position_origin != origin {
            continue;
        }
        for inputs in ledger
            .posting_inputs
            .values()
            .filter(|inputs| inputs.kind == posting_kind)
        {
            replay.native_inputs += 1;
            let key = view::scoped_key(inputs.listing.id());
            let Some(cause) = ledger
                .posting_terms
                .get(&(key.clone(), inputs.posting_id.clone()))
            else {
                continue;
            };
            let occurrence = &ledger.occurrences[&cause.occurrence_id];
            let (term, source) = &ledger.published_posting_terms[&cause.term_id];
            assert!(view.has_retained_source(source));
            assert!(view.posting_declaration_matches(origin, inputs, occurrence, term, source));
            let view::VenueTermRule::PostingFormula(formula) = &view
                .posting_formula(origin, inputs)
                .expect("applicable posting declaration")
                .rule
            else {
                unreachable!("posting formula resolver")
            };
            assert!(ledger.occurrence_sources[&cause.occurrence_id]
                .iter()
                .any(|record| record.record_id == inputs.record_id
                    && view.has_retained_source(&record.source)));
            replay.applications.push(RecordedPostingApplication {
                inputs: inputs.clone(),
                input_names: formula.inputs.clone(),
                occurrence: occurrence.clone(),
                term: term.clone(),
                source: source.clone(),
                keeper_amount: ledger.positions[&key].postings[&inputs.posting_id].clone(),
            });
        }
    }
    replay
}

fn posting_verdict(application: &RecordedPostingApplication) -> Verdict<Q> {
    check_posting_term(
        &TermPosting {
            occurrence_id: application.occurrence.id,
            term_id: application.term.id,
            amount: application.keeper_amount.clone(),
        },
        &application.occurrence,
        &application.term,
    )
}

fn pmus_resolution_identity_controls(payload: &[u8]) {
    let page: Value = serde_json::from_slice(payload).expect("recorded resolution page");
    let activities = page["activities"].as_array().expect("native activities");
    let resolution_indices: Vec<_> = activities
        .iter()
        .enumerate()
        .filter_map(|(index, activity)| {
            (activity["type"] == "ACTIVITY_TYPE_POSITION_RESOLUTION").then_some(index)
        })
        .collect();
    assert!(resolution_indices.len() > 1);
    assert!(resolution_indices
        .iter()
        .all(|index| { activities[*index]["positionResolution"]["tradeId"] == "" }));
    let take = |fold: &mut intake::Fold, seq, bytes: &[u8]| {
        fold.take(&Envelope {
            seq: Seq(seq),
            stamp: TapeStamp {
                wall_ns: stamp(seq).wall_ns,
                monotonic_ns: stamp(seq).monotonic_ns,
            },
            record: Record::Frame {
                stream_id: 1,
                origin: "polymarket-us".to_owned(),
                channel: "rest/activities".to_owned(),
                account: "resolution-identity-control".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: bytes.to_vec(),
            },
        })
    };
    let mut fold = intake::Fold::declared().expect("checked-in declarations");
    let decoded = take(&mut fold, 1, payload);
    assert!(decoded.decode_error.is_none(), "{:?}", decoded.decode_error);
    let original = fold
        .view()
        .account_positions("polymarket-us", "resolution-identity-control")
        .expect("native position ledger")
        .clone();
    assert!(original.conflicts.is_empty());
    let resolution_inputs: Vec<_> = original
        .posting_inputs
        .values()
        .filter(|inputs| inputs.kind == "settlement_position")
        .collect();
    assert_eq!(resolution_inputs.len(), resolution_indices.len());
    assert!(resolution_inputs
        .iter()
        .all(|inputs| !inputs.record_id.is_empty()));
    assert_eq!(
        resolution_inputs
            .iter()
            .map(|inputs| inputs.occurrence_id)
            .collect::<BTreeSet<_>>()
            .len(),
        resolution_indices.len(),
        "different native resolutions with empty associated trade IDs must remain distinct"
    );
    let repeated_frame = take(&mut fold, 2, payload);
    assert!(repeated_frame.decode_error.is_none());
    let repeated = fold
        .view()
        .account_positions("polymarket-us", "resolution-identity-control")
        .expect("replayed position ledger");
    assert!(repeated.conflicts.is_empty());
    assert!(repeated.posting_inputs == original.posting_inputs);
    assert_eq!(repeated.positions.len(), original.positions.len());
    assert_eq!(
        repeated.occurrence_sources.len(),
        original.occurrence_sources.len()
    );
    for (key, position) in &original.positions {
        assert!(repeated.positions[key].postings == position.postings);
    }

    let index = resolution_indices[0];
    let native_resolution = &activities[index]["positionResolution"];
    assert!(parse_q_val(&native_resolution["afterPosition"]["netPositionDecimal"]) == Q::zero());
    let posting_id = format!(
        "resolution:{}",
        native_resolution["marketSlug"]
            .as_str()
            .expect("native market")
    );
    let mut changed = page.clone();
    changed["activities"][index]["positionResolution"]["afterPosition"]["netPositionDecimal"] =
        json!("1");
    let changed_frame = take(
        &mut fold,
        3,
        &serde_json::to_vec(&changed).expect("quantity conflict control"),
    );
    assert!(changed_frame.decode_error.is_none());
    let conflicted = fold
        .view()
        .account_positions("polymarket-us", "resolution-identity-control")
        .expect("conflicting position ledger");
    assert!(conflicted
        .conflicts
        .contains(&format!("conflicting position inputs {posting_id}")));
    assert!(conflicted
        .conflicts
        .contains(&format!("conflicting position posting {posting_id}")));
    assert!(conflicted.posting_inputs == original.posting_inputs);
    assert_eq!(conflicted.positions.len(), original.positions.len());
    assert_eq!(
        conflicted.occurrence_sources.len(),
        original.occurrence_sources.len()
    );
    for (key, position) in &original.positions {
        assert!(conflicted.positions[key].postings == position.postings);
    }
    for (field, value, detail) in [
        ("marketSlug", None, "resolution missing nonempty marketSlug"),
        (
            "marketSlug",
            Some(json!("")),
            "resolution missing nonempty marketSlug",
        ),
        ("updateTime", None, "resolution missing nonempty updateTime"),
        (
            "updateTime",
            Some(json!("")),
            "resolution missing nonempty updateTime",
        ),
        (
            "updateTime",
            Some(json!("invalid")),
            "resolution invalid updateTime",
        ),
    ] {
        let mut missing = page.clone();
        let resolution = missing["activities"][index]["positionResolution"]
            .as_object_mut()
            .expect("native resolution");
        match value {
            Some(value) => {
                resolution.insert(field.to_owned(), value);
            }
            None => {
                resolution.remove(field);
            }
        }
        let mut incomplete = intake::Fold::declared().expect("checked-in declarations");
        let error = take(
            &mut incomplete,
            1,
            &serde_json::to_vec(&missing).expect("identity field control"),
        )
        .decode_error
        .expect("a resolution without native identity must fail decoding");
        assert_eq!(error.detail, detail);
        assert!(incomplete
            .view()
            .account_positions("polymarket-us", "resolution-identity-control")
            .is_none());
    }
}

/// The retained fills are physical deliveries. Exercise the contract law separately
/// with counterfactual executions against the recorded bid and offer.
fn coinbase_contract_control(raw: &[u8], spot: &[u8]) -> Vec<u8> {
    let replay = |payload: &[u8]| {
        replay_posting_formula(
            raw,
            raw,
            "coinbase",
            &[("rest/fills", payload)],
            "execution_position",
            PostingSourceIdentity::NamedPublisher,
        )
    };
    assert_eq!(replay(spot).native_inputs, 0, "spot must settle in wallets");
    let snapshot: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/coinbase/ws_l2_snapshot_cde.json"))
            .expect("CDE book"),
    )
    .expect("CDE snapshot");
    let book = &snapshot["payload"]["events"][0];
    let levels = book["updates"].as_array().expect("CDE levels");
    let mut page: Value = serde_json::from_slice(spot).expect("retained fills");
    let fills = page["fills"].as_array_mut().expect("fill records");
    assert_eq!(fills.len(), 2);
    let mut expected = BTreeMap::new();
    for (fill, (side, take)) in fills.iter_mut().zip([("SELL", "bid"), ("BUY", "offer")]) {
        assert_eq!(fill["product_type"], "SPOT");
        let level = levels
            .iter()
            .find(|level| level["side"] == take)
            .expect("recorded level");
        fill["product_type"] = json!("FUTURE");
        fill["product_id"] = book["product_id"].clone();
        fill["size_in_quote"] = json!(false);
        fill["price"] = level["price_level"].clone();
        fill["size"] = level["new_quantity"].clone();
        fill["side"] = json!(side);
        let amount = parse_q_val(&level["new_quantity"]);
        expected.insert(
            fill["entry_id"].as_str().expect("entry id").to_owned(),
            if take == "bid" { amount.neg() } else { amount },
        );
    }
    let payload = serde_json::to_vec(&page).expect("contract intervention");
    for application in replay(&payload).applications {
        let amount = expected
            .remove(&application.inputs.record_id)
            .expect("unique execution");
        assert!(application.keeper_amount == amount);
    }
    assert!(expected.is_empty());
    payload
}

/// Hold the signed change fixed while perturbing its causing occurrence.
fn posting_formula_mutation_controls(
    pmus_raw: &[u8],
    kalshi_raw: &[u8],
    coinbase_raw: &[u8],
    ibkr_raw: &[u8],
) -> BTreeSet<String> {
    let mut pmus_trade_page = None;
    let mut pmus_maker_page = None;
    let mut pmus_resolution_page = None;
    let mut pmus_balance_change_page = None;
    let mut pmus_all_pages: Vec<Vec<u8>> = Vec::new();
    for path in evidence::list("20261205T073848Z/pmus")
        .into_iter()
        .filter(|path| {
            let mut parts = evidence::file_name(path).split('_');
            parts.next() == Some("portfolio") && parts.next() == Some("activities")
        })
    {
        let bytes = evidence::read(&path);
        let page: Value = serde_json::from_slice(&bytes).expect("retained PMUS page");
        let activities = page["activities"].as_array().expect("activities");
        if pmus_trade_page.is_none()
            && activities
                .iter()
                .any(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        {
            pmus_trade_page = Some(bytes.clone());
        }
        if pmus_maker_page.is_none()
            && activities.iter().any(|activity| {
                activity["type"] == "ACTIVITY_TYPE_TRADE"
                    && activity["trade"]["isAggressor"].as_bool() == Some(false)
            })
        {
            pmus_maker_page = Some(bytes.clone());
        }
        if pmus_resolution_page.is_none()
            && activities
                .iter()
                .any(|activity| activity["type"] == "ACTIVITY_TYPE_POSITION_RESOLUTION")
        {
            pmus_resolution_page = Some(bytes.clone());
        }
        if pmus_balance_change_page.is_none()
            && activities.iter().any(|activity| {
                matches!(
                    activity["type"].as_str(),
                    Some(
                        "ACTIVITY_TYPE_ACCOUNT_DEPOSIT"
                            | "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL"
                            | "ACTIVITY_TYPE_TAKER_FEE_REBATE"
                            | "ACTIVITY_TYPE_REFERRAL_BONUS"
                    )
                )
            })
        {
            pmus_balance_change_page = Some(bytes.clone());
        }
        pmus_all_pages.push(bytes);
    }
    let pmus_trade_page = pmus_trade_page.expect("real PMUS executions");
    let pmus_maker_page = pmus_maker_page.expect("real PMUS maker executions");
    let pmus_resolution_page = pmus_resolution_page.expect("real PMUS resolutions");
    let pmus_balance_change_page = pmus_balance_change_page.expect("real PMUS balance change");
    let pmus_all_frames: Vec<(&str, &[u8])> = pmus_all_pages
        .iter()
        .map(|p| ("rest/activities", p.as_slice()))
        .collect();
    pmus_resolution_identity_controls(&pmus_resolution_page);
    let trade_page: Value = serde_json::from_slice(&pmus_trade_page).expect("trade page");
    let intents: BTreeSet<_> = trade_page["activities"]
        .as_array()
        .expect("activities")
        .iter()
        .filter(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .map(|activity| {
            let trade = &activity["trade"];
            let participant = if trade["isAggressor"].as_bool().expect("execution role") {
                "aggressor"
            } else {
                "passive"
            };
            trade[participant]["intent"]
                .as_str()
                .expect("native intent")
        })
        .collect();
    assert_eq!(
        intents,
        BTreeSet::from([
            "ORDER_INTENT_BUY_LONG",
            "ORDER_INTENT_BUY_SHORT",
            "ORDER_INTENT_SELL_LONG",
            "ORDER_INTENT_SELL_SHORT",
        ]),
        "the retained principal control must exercise YES/NO and opening/closing cash directions"
    );
    let kalshi_fills = evidence::read("20261205T0700Z/kalshi/portfolio_fills_p1.json");
    let kalshi_settlements = evidence::read("20261205T0700Z/kalshi/portfolio_settlements_p1.json");
    let kalshi_deposits = evidence::read("20261205T073848Z/kalshi/portfolio_deposits.json");
    let cb_fixture: Value = serde_json::from_slice(
        &fs::read(evidence_dir().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("coinbase fixture"),
    )
    .expect("coinbase fixture json");
    let mut cb_tx_payload = None;
    let mut cb_fills_payload = None;
    for ex in cb_fixture["exchanges"].as_array().expect("cb exchanges") {
        let Some(target) = ex["target"].as_str() else {
            continue;
        };
        let path_only = match target.split_once('?') {
            Some((p, _)) => p,
            None => target,
        };
        if cb_tx_payload.is_none()
            && matches!(path_only.rsplit_once('/'), Some((_, "transactions")))
        {
            cb_tx_payload = Some(serde_json::to_vec(&ex["body"]).expect("cb tx json"));
        } else if cb_fills_payload.is_none()
            && path_only == "/api/v3/brokerage/orders/historical/fills"
        {
            cb_fills_payload = Some(serde_json::to_vec(&ex["body"]).expect("cb fills json"));
        }
    }
    let cb_tx_payload = cb_tx_payload.expect("coinbase real tx page");
    let cb_fills_payload = cb_fills_payload.expect("coinbase real fills page");
    let ibkr_flex_xml = br#"<FlexQueryResponse queryName="SemArb" type="AF"><FlexStatements count="1"><FlexStatement accountId="U30490765" fromDate="20261201" toDate="20261211" period="Inception" whenGenerated="20261211;043000"><CashTransactions><CashTransaction accountId="U30490765" currency="USD" type="Deposits/Withdrawals" transactionID="44698300649" dateTime="20261201;120000" amount="50.00"/><CashTransaction accountId="U30490765" currency="USD" type="Deposits/Withdrawals" transactionID="44700162376" dateTime="20261202;120000" amount="9.00"/></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#;

    let pmus_trade_frame = [("rest/activities", pmus_trade_page.as_slice())];
    let pmus_maker_frame = [("rest/activities", pmus_maker_page.as_slice())];
    let pmus_res_frame = [("rest/activities", pmus_resolution_page.as_slice())];
    let pmus_abc_frame = [("rest/activities", pmus_balance_change_page.as_slice())];
    let kalshi_fills_frame = [("rest/fills", kalshi_fills.as_slice())];
    let kalshi_settle_frame = [("rest/settlements", kalshi_settlements.as_slice())];
    let kalshi_dep_frame = [("rest/deposits", kalshi_deposits.as_slice())];
    let cb_tx_frame = [("rest/transactions", cb_tx_payload.as_slice())];
    let cb_contract = coinbase_contract_control(coinbase_raw, &cb_fills_payload);
    let cb_fills_frame = [("rest/fills", cb_contract.as_slice())];
    let ibkr_flex_frame = [("flex/statement", ibkr_flex_xml.as_slice())];

    let mut tested = BTreeSet::new();
    for (origin, term_id, raw, frames, posting_kind, independent_input) in [
        (
            "polymarket-us",
            "pmus.execution_principal",
            pmus_raw,
            pmus_trade_frame.as_slice(),
            "execution_principal",
            Some("quantity"),
        ),
        (
            "polymarket-us",
            "pmus.execution_position",
            pmus_raw,
            pmus_trade_frame.as_slice(),
            "execution_position",
            Some("quantity"),
        ),
        (
            "polymarket-us",
            "pmus.execution_maker_fee",
            pmus_raw,
            pmus_maker_frame.as_slice(),
            "execution_maker_fee",
            None,
        ),
        (
            "polymarket-us",
            "pmus.settlement_position",
            pmus_raw,
            pmus_res_frame.as_slice(),
            "settlement_position",
            Some("before_quantity"),
        ),
        (
            "polymarket-us",
            "pmus.settlement_cash",
            pmus_raw,
            pmus_all_frames.as_slice(),
            "settlement_cash",
            Some("yes_payout"),
        ),
        (
            "polymarket-us",
            "pmus.account_balance_change",
            pmus_raw,
            pmus_abc_frame.as_slice(),
            "account_balance_change",
            Some("instructed_amount"),
        ),
        (
            "kalshi",
            "kalshi.execution_position",
            kalshi_raw,
            kalshi_fills_frame.as_slice(),
            "execution_position",
            Some("quantity"),
        ),
        (
            "kalshi",
            "kalshi.execution_principal",
            kalshi_raw,
            kalshi_fills_frame.as_slice(),
            "execution_principal",
            Some("quantity"),
        ),
        (
            "kalshi",
            "kalshi.settlement_revenue",
            kalshi_raw,
            kalshi_settle_frame.as_slice(),
            "settlement_revenue",
            Some("yes_payout"),
        ),
        (
            "kalshi",
            "kalshi.pair_redemption",
            kalshi_raw,
            kalshi_settle_frame.as_slice(),
            "pair_redemption",
            None,
        ),
        (
            "kalshi",
            "kalshi.settlement_position",
            kalshi_raw,
            kalshi_settle_frame.as_slice(),
            "settlement_position",
            Some("yes_count"),
        ),
        (
            "kalshi",
            "kalshi.cash_transfer",
            kalshi_raw,
            kalshi_dep_frame.as_slice(),
            "cash_transfer",
            Some("instructed_amount"),
        ),
        (
            "coinbase",
            "coinbase.cash_transaction",
            coinbase_raw,
            cb_tx_frame.as_slice(),
            "cash_transaction",
            Some("instructed_amount"),
        ),
        (
            "coinbase",
            "coinbase.execution_position",
            coinbase_raw,
            cb_fills_frame.as_slice(),
            "execution_position",
            Some("quantity"),
        ),
        (
            "ibkr",
            "ibkr.flex_cash_posting",
            ibkr_raw,
            ibkr_flex_frame.as_slice(),
            "flex_cash_posting",
            Some("instructed_amount"),
        ),
    ] {
        let replay = |declarations: &[u8], source| {
            replay_posting_formula(
                declarations,
                raw,
                origin,
                frames,
                posting_kind,
                source,
            )
        };
        let baseline = replay(raw, PostingSourceIdentity::NamedPublisher);
        assert!(
            baseline.native_inputs > 0,
            "{term_id} needs a causing occurrence"
        );
        assert_eq!(
            baseline.applications.len(),
            baseline.native_inputs,
            "{term_id} must compile every matching native input in the retained page"
        );
        let mut refuted_by_input_change = 0usize;
        for application in &baseline.applications {
            assert!(
                matches!(posting_verdict(application), Verdict::Established { .. }),
                "{term_id} must independently reproduce its recorded posting"
            );
            if let Some(ind_field) = independent_input {
                let index = application
                    .input_names
                    .iter()
                    .position(|name| name == ind_field)
                    .expect("declared independent occurrence input");
                let mut changed_occurrence = application.clone();
                changed_occurrence.occurrence.inputs[index] =
                    changed_occurrence.occurrence.inputs[index].add(&Q::one());
                if matches!(
                    posting_verdict(&changed_occurrence),
                    Verdict::Refuted { .. }
                ) {
                    refuted_by_input_change += 1;
                }
            }
            let mut changed_keeper = application.clone();
            changed_keeper.keeper_amount = changed_keeper.keeper_amount.add(&Q::one());
            assert!(
                matches!(posting_verdict(&changed_keeper), Verdict::Refuted { .. }),
                "{term_id} must refute changed keeper amount with occurrence fixed"
            );
        }
        if let Some(ind_field) = independent_input {
            assert!(
                refuted_by_input_change > 0,
                "{term_id} must refute changed {ind_field} with keeper amount fixed"
            );
        }
        let mutated = mutate_term(raw, term_id, |term| {
            let original = term["rule"]["expression"].clone();
            term["rule"]["expression"] = json!({"add":[original,{"const":"1"}]});
        });
        let wrong_law = replay(&mutated, PostingSourceIdentity::NamedPublisher);
        assert_eq!(wrong_law.applications.len(), baseline.applications.len());
        assert!(
            wrong_law
                .applications
                .iter()
                .all(|application| matches!(posting_verdict(application), Verdict::Refuted { .. })),
            "{term_id} formula mutation must refute the unchanged native postings"
        );
        for source in [
            PostingSourceIdentity::Missing,
            PostingSourceIdentity::UnrelatedPublisher,
        ] {
            let unbound = replay(raw, source);
            assert_eq!(unbound.native_inputs, baseline.native_inputs);
            assert!(
                unbound.applications.is_empty(),
                "{term_id} needs its named retained publisher source"
            );
        }
        let no_law = replay(
            &drop_term(raw, term_id),
            PostingSourceIdentity::NamedPublisher,
        );
        assert_eq!(no_law.native_inputs, baseline.native_inputs);
        assert!(
            no_law.applications.is_empty(),
            "{term_id} has no fallback when its law is removed"
        );
        let restored = replay(raw, PostingSourceIdentity::NamedPublisher);
        assert!(
            restored.applications == baseline.applications,
            "{term_id} restoration must recover exact inputs, source, law and keeper amount"
        );
        assert!(tested.insert(term_id.to_owned()));
    }
    tested
}

/// Hold native receipts fixed while changing one applicable rule. A listing
/// with its own notional never exercises the two-sided settlement declaration.
fn native_term_controls(kalshi: &[u8], ibkr: &[u8]) -> BTreeSet<String> {
    let mut tested = BTreeSet::new();
    let id = "kalshi.binary_settlement";
    let lifecycle: Value = serde_json::from_str(include_str!(
        "../../../rows/evidence/fixtures/kalshi/lifecycle_created.json"
    ))
    .unwrap();
    let payload = serde_json::to_vec(&lifecycle["payload"]).unwrap();
    let payout = |raw| {
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        fold.load_venue_terms_bytes(raw).unwrap();
        replay_frames(&mut fold, "kalshi", &[("ws/v2", &payload)]);
        let v = fold.view();
        let listing = v.resolved_listings().next().unwrap();
        let (term, spec) = v.public_spec(&listing).unwrap().unwrap();
        assert_eq!(term.id, id);
        spec.full_payout.clone().unwrap()
    };
    let mutated = mutate_term(kalshi, id, |t| t["rule"]["full_payout"] = json!("2"));
    assert!(payout(kalshi) == Q::one());
    assert!(payout(&mutated) == Q::from_u64(2));
    assert!(payout(kalshi) == Q::one());
    tested.insert(id.to_owned());

    let id = "ibkr.cfbtc_trading_close";
    let close = |raw: &[u8]| {
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        fold.load_venue_terms_bytes(raw).unwrap();
        let term = fold.view().venue_terms()[&("ibkr".to_owned(), id.to_owned())].clone();
        let citation = &term.provenance[0];
        let document = view::RetainedSourceDocument::from_bytes(
            citation.version.source.clone(),
            fs::read(evidence_dir().join(&citation.file)).unwrap(),
        );
        fold.view_mut().apply(0, stamp(0), &document.into_event());
        let receipt = include_bytes!("../../../rows/evidence/fixtures/ibkr/cfbtc-contract.pb");
        replay_frames(&mut fold, "ibkr", &[("tws/v228", receipt)]);
        let listing = fold.view().resolved_listings().next().unwrap();
        let view::ScheduledTradingClose::Declared(instant) = listing.scheduled_trading_close() else {
            panic!("missing product schedule")
        };
        instant
    };
    let mutated = mutate_term(ibkr, id, |t| t["rule"]["field"] = json!("broker last trade"));
    assert!(close(ibkr).ticks_ns() == utc("2026-12-13T06:00:00Z").ticks_ns());
    assert!(close(&mutated).ticks_ns() == utc("2026-12-13T22:15:00Z").ticks_ns());
    assert!(close(ibkr).ticks_ns() == utc("2026-12-13T06:00:00Z").ticks_ns());
    assert!(tested.insert(id.to_owned()));

    let receipts = include_str!("../src/economic/fixtures/option-series.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .collect::<Vec<_>>();
    let series = |raw: &[u8], event: bool| {
        let receipt = receipts.iter().find(|r| r["event"] == event).unwrap();
        let data: Vec<u8> = serde_json::from_value(receipt["data"].clone()).unwrap();
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        fold.load_venue_terms_bytes(raw).unwrap();
        replay_frames(&mut fold, "ibkr", &[("tws/v228", &data)]);
        let listing = fold
            .view()
            .resolved_listing_by_code("ibkr", receipt["key"].as_str().unwrap())
            .unwrap();
        (fold, listing, parse_q_val(&receipt["strike"]))
    };
    for (id, event, put, field, changed, before, after) in [
        ("ibkr.ecnfp_call", true, false, "at", "0", 1, 0),
        ("ibkr.ecnfp_put", true, true, "at", "1", 0, 1),
        ("ibkr.xsp_call", false, false, "above_slope", "2", 10, 20),
        ("ibkr.xsp_put", false, true, "below_slope", "-2", 10, 20),
    ] {
        let amount = |raw: &[u8]| {
            let (fold, mut listing, strike) = series(raw, event);
            // The recorded series has only calls. Intervene on the right
            // alone to exercise the corresponding published put law.
            if put {
                let right = listing
                    .params
                    .iter_mut()
                    .find(|p| p.quantity.id().code() == b"right")
                    .unwrap();
                right.value = exact::schema::ParamValue::Quantity {
                    quantity: exact::name::Quantity::of(Scoped::of(b"right", b"P")),
                };
            }
            let (term, spec) = fold.view().public_spec(&listing).unwrap().unwrap();
            assert_eq!(term.id, id);
            let law = spec.award(&listing).unwrap().unwrap().normal;
            let report = if event {
                strike
            } else {
                let offset = if put { Q::one().neg() } else { Q::one() };
                strike.mul(&Q::from_u64(10)).add(&offset)
            };
            law.amount(&report)
        };
        let mutated = mutate_term(ibkr, id, |t| t["rule"]["measured"][field] = json!(changed));
        assert!(amount(ibkr) == Q::from_u64(before), "{id}");
        assert!(amount(&mutated) == Q::from_u64(after), "{id}");
        assert!(amount(ibkr) == Q::from_u64(before), "{id}");
        assert!(tested.insert(id.to_owned()));
    }

    let terms = |raw: &[u8]| {
        let (fold, listing, _) = series(raw, true);
        let v = fold.view();
        venue_terms_at(
            v,
            "ibkr",
            "term-control",
            &listing,
            &v.current_utc().unwrap(),
        )
        .unwrap()
    };
    let mut check_input = |id: &str,
                           field: &str,
                           before: &str,
                           after: &str,
                           read: fn(&view::ResolvedVenueTerms) -> Q| {
        let mutated = mutate_term(ibkr, id, |t| {
            *t["rule"].pointer_mut(field).unwrap() = json!(after);
        });
        assert!(read(&terms(ibkr)) == parse_q(before), "{id}");
        assert!(read(&terms(&mutated)) == parse_q(after), "{id}");
        assert!(read(&terms(ibkr)) == parse_q(before), "{id}");
        assert!(tested.insert(id.to_owned()));
    };
    check_input("ibkr.ecnfp_lot", "/quantum", "1", "2", |t| {
        t.least_fill.to_q()
    });
    check_input(
        "ibkr.ecnfp_balance_precision",
        "/quantum",
        "0.01",
        "0.05",
        |t| t.balance_grid.to_q(),
    );
    check_input("ibkr.ecnfp_maker_fee", "/rate/value", "0.02", "0.03", |t| {
        level_maker_fee_per_ct(t, &parse_q("0.50")).unwrap()
    });
    check_input("ibkr.ecnfp_taker_fee", "/rate/value", "0.02", "0.04", |t| {
        level_economic_fee_per_ct(t, &parse_q("0.50")).unwrap()
    });
    let id = "ibkr.ecnfp_order_fee_fold";
    let mutated = mutate_term(ibkr, id, |t| t["rule"]["mode"] = json!("fee_accumulator"));
    assert!(matches!(terms(ibkr).order_fold, OrderFeeFoldSpec::PerFill));
    assert!(matches!(
        terms(&mutated).order_fold,
        OrderFeeFoldSpec::FeeAccumulator
    ));
    assert!(matches!(terms(ibkr).order_fold, OrderFeeFoldSpec::PerFill));
    assert!(tested.insert(id.to_owned()));
    tested
}

#[test]
fn all_venue_terms_verify_provenance_and_pass_term_by_term_mutation_sensitivity() {
    let pmus_raw = fs::read(sources_dir().join("polymarket-us.json")).expect("pmus");
    let kalshi_raw = fs::read(sources_dir().join("kalshi.json")).expect("kalshi");
    let cb_raw = fs::read(sources_dir().join("coinbase.json")).expect("coinbase");
    let ibkr_raw = fs::read(sources_dir().join("ibkr.json")).expect("ibkr");

    // 1. Verify every single term in all 4 files has non-empty provenance with real archived files on disk:
    let mut declared_ids: BTreeSet<String> = BTreeSet::new();
    for raw in [&pmus_raw, &kalshi_raw, &cb_raw, &ibkr_raw] {
        for ev in intake::terms::decode_venue_terms(raw).expect("decode terms") {
            let Event::VenueTermDeclared(rec) = ev else {
                unreachable!()
            };
            assert!(!rec.provenance.is_empty(), "{} missing provenance", rec.id);
            for cit in &rec.provenance {
                let p = evidence_dir().join(&cit.file);
                assert!(
                    p.is_file(),
                    "{} missing evidence file {}",
                    rec.id,
                    p.display()
                );
            }
            assert!(declared_ids.insert(rec.id), "duplicate term id");
        }
    }
    assert!(
        !declared_ids.is_empty(),
        "declared venue terms are required"
    );

    let pmus_fix = load_pmus_fixture();
    let kalshi_fix = load_kalshi_fixture();
    let cb_fix = load_coinbase_fixture();
    let ibkr_fix = load_ibkr_fixture();

    let today = utc("2026-12-10T06:00:00Z");
    let cb_hist_at = utc("2024-12-03T00:17:48Z");

    let (
        pmus_base,
        (kalshi_base, kalshi_frac_base),
        (cb_hist_base, cb_now_btc_base, cb_now_fut_base),
        (ibkr_base, ibkr_small_room_base),
        mut tested_ids,
    ) = std::thread::scope(|s| {
        let h_pmus = s.spawn(|| eval_pmus(&pmus_fix, &pmus_raw, &today));
        let h_kalshi = s.spawn(|| {
            (
                eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
                eval_kalshi(&kalshi_fix, &kalshi_raw, &today, parse_q("0.50")),
            )
        });
        let h_cb = s.spawn(|| {
            (
                eval_coinbase(&cb_fix, &cb_raw, "USDT-USD", &cb_hist_at, "0.010012911902881"),
                eval_coinbase(&cb_fix, &cb_raw, "BTC-USD", &today, "1000"),
                eval_coinbase(&cb_fix, &cb_raw, "BIP-20DEC30-CDE", &today, "50000"),
            )
        });
        let h_ibkr = s.spawn(|| {
            (
                eval_ibkr(&ibkr_fix, &ibkr_raw, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
                eval_ibkr(&ibkr_fix, &ibkr_raw, &kalshi_raw, &today, parse_q("2.00"), "0.50"),
            )
        });
        let h_post =
            s.spawn(|| posting_formula_mutation_controls(&pmus_raw, &kalshi_raw, &cb_raw, &ibkr_raw));
        (
            h_pmus.join().expect("pmus baseline"),
            h_kalshi.join().expect("kalshi baseline"),
            h_cb.join().expect("coinbase baseline"),
            h_ibkr.join().expect("ibkr baseline"),
            h_post.join().expect("posting controls"),
        )
    });

    tested_ids.extend(native_term_controls(&kalshi_raw, &ibkr_raw));
    pmus_base
        .native_funding
        .as_ref()
        .expect("native PMUS funding controls")
        .assert_positive();
    assert_eq!(
        pmus_base.replay_failures, 0,
        "pmus baseline: {}",
        pmus_base.replay_detail
    );
    kalshi_base
        .native_funding
        .as_ref()
        .expect("native Kalshi funding controls")
        .assert_positive();
    assert_eq!(
        kalshi_base.replay_failures, 0,
        "kalshi baseline: {}",
        kalshi_base.replay_detail
    );
    assert_eq!(kalshi_frac_base.replay_failures, 0);
    assert_eq!(
        cb_hist_base.replay_failures, 0,
        "cb hist baseline: {}",
        cb_hist_base.replay_detail
    );
    assert_eq!(cb_now_btc_base.replay_failures, 0);
    assert_eq!(cb_now_fut_base.replay_failures, 0);
    assert_eq!(
        ibkr_base.replay_failures, 0,
        "ibkr baseline: {}",
        ibkr_base.replay_detail
    );
    assert!(
        ibkr_base
            .consumer_metric
            .split_whitespace()
            .next()
            .is_some_and(|tok| tok != "DEAD" && tok != "UNPRICED" && tok != "OPEN"),
        "IBKR vs Kalshi cross-venue scope must certify surplus via unmodified desk::decide! got: {}",
        ibkr_base.consumer_metric
    );
    assert_eq!(ibkr_small_room_base.replay_failures, 0);

    #[allow(clippy::too_many_arguments)]
    fn verify_and_format_row(
        venue: &str,
        term_id: &str,
        mutation: &str,
        base: &EvalSnapshot,
        mutated: &EvalSnapshot,
        restored: &EvalSnapshot,
        expect_replay_break: bool,
        expect_consumer_move: bool,
    ) -> (String, String) {
        let line = format!(
            "| {venue} | `{term_id}` | {mutation} | {} -> {} -> {} | {} -> {} -> {} |",
            base.replay_detail,
            mutated.replay_detail,
            restored.replay_detail,
            base.consumer_metric,
            mutated.consumer_metric,
            restored.consumer_metric,
        );
        assert_eq!(base.replay_failures, 0, "{term_id} base must pass");
        assert_eq!(
            restored.replay_failures, 0,
            "{term_id} restore must recover replay"
        );
        assert_eq!(
            restored.consumer_metric, base.consumer_metric,
            "{term_id} restore must recover exact consumer result"
        );
        assert!(
            restored.native_funding == base.native_funding,
            "{term_id} restore must recover every exact native debit and grid verdict"
        );
        if expect_replay_break {
            assert!(
                mutated.replay_failures > 0,
                "{term_id} ({mutation}) MUST break replay equality! got: {}",
                mutated.replay_detail
            );
        }
        if expect_consumer_move {
            assert_ne!(
                mutated.consumer_metric, base.consumer_metric,
                "{term_id} ({mutation}) MUST change its consuming calculation! stayed: {}",
                mutated.consumer_metric
            );
        }
        (term_id.to_owned(), line)
    }

    let (pmus_rows, kalshi_rows, cb_rows, ibkr_rows, cross_rows) = std::thread::scope(|scope| {
        let h_pmus = scope.spawn(|| {
            let mut rows = Vec::new();
            let mut record_row = |venue: &str,
                                  term_id: &str,
                                  mutation: &str,
                                  base: &EvalSnapshot,
                                  mutated: &EvalSnapshot,
                                  restored: &EvalSnapshot,
                                  expect_replay_break: bool,
                                  expect_consumer_move: bool| {
                rows.push(verify_and_format_row(
                    venue,
                    term_id,
                    mutation,
                    base,
                    mutated,
                    restored,
                    expect_replay_break,
                    expect_consumer_move,
                ));
            };

    // --- POLYMARKET US (7 terms, 11 mutations) ---
    {
        let m = mutate_term(&pmus_raw, "pmus.taker_fee_api_straight", |t| {
            t["rule"]["rate"]["value"] = json!("0.0800");
        });
        record_row(
            "polymarket-us",
            "pmus.taker_fee_api_straight",
            "rate 0.0695 -> 0.0800",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.maker_fee_straight_tier1", |t| {
            t["rule"] = json!({"kind": "fee_formula", "formula": "quadratic", "rate": {"source": "const", "value": "0.01"}, "trade_rounding": null});
        });
        record_row(
            "polymarket-us",
            "pmus.maker_fee_straight_tier1",
            "zero -> quadratic 0.01",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let eval_pmus_combo_maker = |bytes: &[u8]| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            let mkt = Agreement::of(Scoped::of(b"polymarket-us market", b"pmus-combo-test-1"));
            view.apply(
                1,
                stamp(1),
                &Event::ListingDeclared {
                    listing: mkt,
                    constituting_source: exact::name::Source::of(Scoped::of(
                        b"polymarket-us",
                        b"pmus-combo-test-1",
                    )),
                    params: vec![
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(
                                b"term",
                                b"product_kind",
                            )),
                            value: exact::schema::ParamValue::Quantity {
                                quantity: exact::name::Quantity::of(Scoped::of(
                                    b"product_kind",
                                    b"combo",
                                )),
                            },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(b"term", b"price_tick")),
                            value: exact::schema::ParamValue::Scalar {
                                value: parse_q("0.01"),
                            },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(b"term", b"least_fill")),
                            value: exact::schema::ParamValue::Scalar { value: Q::one() },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(
                                b"term",
                                b"quote_currency",
                            )),
                            value: exact::schema::ParamValue::Asset {
                                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                            },
                        },
                    ],
                    legs: Vec::new(),
                },
            );
            let tags = [("product_kind".to_owned(), "combo".to_owned())];
            // Combo taker fee (polynomial + Dec 17 0.60*p^8 term) is intentionally unmodeled until
            // exact::fees lands it, so full combo resolution must fail closed.
            assert!(
                view.resolve_venue_terms(
                    "polymarket-us",
                    "primary",
                    "pmus-combo-test-1",
                    None,
                    &tags,
                    &today,
                )
                .is_err(),
                "PMUS combo without taker fee term must fail closed"
            );
            let Some(rec) = view
                .venue_terms()
                .get(&("polymarket-us".to_owned(), "pmus.maker_fee_combo".to_owned()))
            else {
                return EvalSnapshot {
                    native_funding: None,
                    replay_failures: 1,
                    replay_detail: "missing_combo_maker".to_owned(),
                    consumer_metric: "none".to_owned(),
                };
            };
            let view::VenueTermRule::FeeFormula(
                ref formula @ view::FeeFormulaSpec::Quadratic {
                    rate: view::RateSource::Const(ref maker_rate),
                    ..
                },
            ) = rec.rule
            else {
                panic!("pmus.maker_fee_combo must be quadratic const");
            };
            let Some(fold_rec) = view
                .venue_terms()
                .get(&("polymarket-us".to_owned(), "pmus.order_fee_fold".to_owned()))
            else {
                panic!("missing pmus.order_fee_fold");
            };
            let view::VenueTermRule::OrderFeeFold(ref fold_spec) = fold_rec.rule else {
                panic!("bad pmus.order_fee_fold");
            };
            let bal_grid = exact::num::PosQ::unit_fraction(
                exact::num::PosMag::from_u64(10_000).expect("10000"),
            );
            let inst = view::terms::instantiate_fee_schedule(
                formula,
                fold_spec,
                &bal_grid,
                None,
                &|src| match src {
                    view::RateSource::Const(q) => Ok(q.clone()),
                    view::RateSource::ListingParam(_)
                    | view::RateSource::ListingParamScaled { .. }
                    | view::RateSource::AccountParam(_) => Err("unexpected_param"),
                },
            )
            .expect("instantiate pmus combo maker fee");
            // Official PMUS fees.md Example 1: 100 contracts @ $0.10 -> 0.03 * 100 * 0.10 * 0.90 = $0.27.
            let p10 = parse_q("0.10");
            let one_minus_p = Q::one().sub(&p10);
            let per_ct = inst.rate.mul(&p10).mul(&one_minus_p);
            let expected_per_ct = parse_q("0.0027");
            let replay_failures =
                usize::from(maker_rate != &parse_q("0.03") || per_ct != expected_per_ct);
            EvalSnapshot {
                native_funding: None,
                replay_failures,
                replay_detail: format!("maker_rate={}", fmt_q(maker_rate)),
                consumer_metric: format!("combo_maker_fee_at_10c={}", fmt_q(&per_ct)),
            }
        };
        let base_cm = eval_pmus_combo_maker(&pmus_raw);
        assert_eq!(base_cm.replay_failures, 0);
        let m = mutate_term(&pmus_raw, "pmus.maker_fee_combo", |t| {
            t["rule"]["rate"]["value"] = json!("0.05");
        });
        record_row(
            "polymarket-us",
            "pmus.maker_fee_combo",
            "rate 0.03 -> 0.05",
            &base_cm,
            &eval_pmus_combo_maker(&m),
            &eval_pmus_combo_maker(&pmus_raw),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.api_taker_rebate", |t| {
            t["rule"]["rate"] = json!("0.50");
        });
        record_row(
            "polymarket-us",
            "pmus.api_taker_rebate",
            "rate 0.70 -> 0.50",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.api_taker_rebate", |t| {
            t["rule"]["rounding"] = json!("up");
        });
        record_row(
            "polymarket-us",
            "pmus.api_taker_rebate",
            "rounding half_even -> up ($21.504 -> $21.51)",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        // Ending Polymarket rebate YESTERDAY (`2026-12-09T05:00:00Z`): today's (2026-12-10) scanner moves immediately (rebate 70% -> 0%, net fee 3.33x)!
        let m = mutate_term(&pmus_raw, "pmus.api_taker_rebate", |t| {
            t["effective_until"] = json!("2026-12-09T05:00:00Z");
        });
        record_row(
            "polymarket-us",
            "pmus.api_taker_rebate",
            "effective_until -> yesterday (2026-12-09T05:00:00Z)",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            false,
            true,
        );
    }
    {
        // Ending Polymarket rebate before Dec 3 (`2026-12-02T05:00:00Z`): breaks Dec 4 replay rebate equality ($0.00 != $21.50) AND moves scanner!
        let m = mutate_term(&pmus_raw, "pmus.api_taker_rebate", |t| {
            t["effective_until"] = json!("2026-12-02T05:00:00Z");
        });
        record_row(
            "polymarket-us",
            "pmus.api_taker_rebate",
            "effective_until -> pre-replay (2026-12-02T05:00:00Z)",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.order_fee_fold", |t| {
            t["rule"]["rounding"] = json!("up");
        });
        record_row(
            "polymarket-us",
            "pmus.order_fee_fold",
            "rounding half_even -> up",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.order_fee_fold", |t| {
            t["rule"]["quantum"] = json!("0.02");
        });
        record_row(
            "polymarket-us",
            "pmus.order_fee_fold",
            "quantum 0.01 -> 0.02",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.order_fee_fold", |t| {
            t["rule"]["empirical_buy_per_price_level"] = json!(false);
        });
        record_row(
            "polymarket-us",
            "pmus.order_fee_fold",
            "empirical_buy_per_price_level true -> false",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.balance_precision", |t| {
            t["rule"]["quantum"] = json!("1");
        });
        let changed = eval_pmus(&pmus_fix, &m, &today);
        let original = pmus_base.native_funding.as_ref().expect("native funding");
        let changed_funding = changed.native_funding.as_ref().expect("native funding");
        changed_funding.assert_positive();
        assert!(changed_funding.grids == original.grids);
        assert!(changed_funding.debits != original.debits);
        record_row(
            "polymarket-us",
            "pmus.balance_precision",
            "quantum 0.0001 -> 1",
            &pmus_base,
            &changed,
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.contract_spec", |t| {
            t["rule"]["full_payout"] = json!("2");
        });
        let changed = eval_pmus(&pmus_fix, &m, &today);
        let original = pmus_base.native_funding.as_ref().expect("native funding");
        let changed_funding = changed.native_funding.as_ref().expect("native funding");
        changed_funding.assert_positive();
        assert!(changed_funding.grids == original.grids);
        assert!(changed_funding.debits != original.debits);
        record_row(
            "polymarket-us",
            "pmus.contract_spec",
            "full_payout 1 -> 2",
            &pmus_base,
            &changed,
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&pmus_raw, "pmus.order_endpoints", |t| {
            t["rule"]["endpoints"] = json!([]);
        });
        record_row(
            "polymarket-us",
            "pmus.order_endpoints",
            "remove /v1/orders",
            &pmus_base,
            &eval_pmus(&pmus_fix, &m, &today),
            &eval_pmus(&pmus_fix, &pmus_raw, &today),
            true,
            true,
        );
    }

            rows
        });

        let h_kalshi = scope.spawn(|| {
            let mut rows = Vec::new();
            let mut record_row = |venue: &str,
                                  term_id: &str,
                                  mutation: &str,
                                  base: &EvalSnapshot,
                                  mutated: &EvalSnapshot,
                                  restored: &EvalSnapshot,
                                  expect_replay_break: bool,
                                  expect_consumer_move: bool| {
                rows.push(verify_and_format_row(
                    venue,
                    term_id,
                    mutation,
                    base,
                    mutated,
                    restored,
                    expect_replay_break,
                    expect_consumer_move,
                ));
            };

    // --- KALSHI (7 terms, 8 mutations) ---
    {
        let m = mutate_term(&kalshi_raw, "kalshi.taker_fee_quadratic", |t| {
            t["rule"]["rate"]["factor"] = json!("0.08");
        });
        record_row(
            "kalshi",
            "kalshi.taker_fee_quadratic",
            "factor 0.07 -> 0.08",
            &kalshi_base,
            &eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500)),
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.taker_fee_quadratic", |t| {
            t["rule"]["trade_rounding"]["quantum"] = json!("0.01");
        });
        record_row(
            "kalshi",
            "kalshi.taker_fee_quadratic",
            "trade_quantum 0.000001 -> 0.01",
            &kalshi_base,
            &eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500)),
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.maker_fee_quadratic", |t| {
            t["rule"] = json!({"kind": "fee_formula", "formula": "quadratic", "rate": {"source": "listing_param_scaled", "param": "fee_multiplier", "factor": "0.0175"}, "trade_rounding": {"mode": "up", "quantum": "0.000001"}});
        });
        record_row(
            "kalshi",
            "kalshi.maker_fee_quadratic",
            "zero -> quadratic 0.0175*M",
            &kalshi_base,
            &eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500)),
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            true,
            true,
        );
    }
    for (term_id, fee_type_val, expected_rate, mutated_factor) in [
        (
            "kalshi.maker_fee_quadratic_maker",
            "quadratic_with_maker_fees",
            "0.0175",
            "0.035",
        ),
        (
            "kalshi.maker_fee_quadratic_combo",
            "quadratic_with_combo_maker_fees",
            "0.035",
            "0.0175",
        ),
    ] {
        let eval_maker_series = |bytes: &[u8]| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            let mkt = Agreement::of(Scoped::of(b"kalshi market", b"KXMVECROSS-TEST-1"));
            view.apply(
                1,
                stamp(1),
                &Event::ListingDeclared {
                    listing: mkt.clone(),
                    constituting_source: exact::name::Source::of(Scoped::of(
                        b"kalshi",
                        b"KXMVECROSS-TEST-1",
                    )),
                    params: vec![
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(b"term", b"fee_type")),
                            value: exact::schema::ParamValue::Quantity {
                                quantity: exact::name::Quantity::of(Scoped::of(
                                    b"fee_type",
                                    fee_type_val.as_bytes(),
                                )),
                            },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(
                                b"term",
                                b"fee_multiplier",
                            )),
                            value: exact::schema::ParamValue::Scalar { value: Q::one() },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(
                                b"term",
                                b"full_payout",
                            )),
                            value: exact::schema::ParamValue::Scalar { value: Q::one() },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(b"term", b"price_tick")),
                            value: exact::schema::ParamValue::Scalar {
                                value: parse_q("0.01"),
                            },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(Scoped::of(
                                b"term",
                                b"quote_currency",
                            )),
                            value: exact::schema::ParamValue::Asset {
                                asset: Asset::of(Scoped::of(b"asset", b"USD")),
                            },
                        },
                    ],
                    legs: Vec::new(),
                },
            );
            let tags = [("order_entry".to_owned(), "api".to_owned())];
            let terms = view
                .resolve_venue_terms("kalshi", "primary", "KXMVECROSS-TEST-1", None, &tags, &today)
                .expect("resolve kalshi maker series terms");
            let maker_rate = terms.maker_rate.clone().expect("maker rate must resolve");
            let per_ct = level_maker_fee_per_ct(&terms, &parse_q("0.50"))
                .expect("maker fee per ct must resolve");
            let replay_failures = usize::from(maker_rate != parse_q(expected_rate));
            EvalSnapshot {
                native_funding: None,
                replay_failures,
                replay_detail: format!("maker_rate={}", fmt_q(&maker_rate)),
                consumer_metric: format!("maker_fee_at_50c={}", fmt_q(&per_ct)),
            }
        };
        let base_s = eval_maker_series(&kalshi_raw);
        assert_eq!(base_s.replay_failures, 0);
        let m = mutate_term(&kalshi_raw, term_id, |t| {
            t["rule"]["rate"]["factor"] = json!(mutated_factor);
        });
        record_row(
            "kalshi",
            term_id,
            &format!("maker factor {expected_rate} -> {mutated_factor}"),
            &base_s,
            &eval_maker_series(&m),
            &eval_maker_series(&kalshi_raw),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.order_fee_fold", |t| {
            t["rule"] = json!({"kind": "order_fee_fold", "mode": "per_fill"});
        });
        record_row(
            "kalshi",
            "kalshi.order_fee_fold",
            "fee_accumulator -> per_fill",
            &kalshi_base,
            &eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500)),
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.balance_precision_direct", |t| {
            t["rule"]["quantum"] = json!("0.01");
        });
        let changed = eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500));
        let original = kalshi_base.native_funding.as_ref().expect("native funding");
        let changed_funding = changed.native_funding.as_ref().expect("native funding");
        changed_funding.assert_positive();
        assert!(changed_funding.grids == original.grids);
        assert!(changed_funding.debits != original.debits);
        record_row(
            "kalshi",
            "kalshi.balance_precision_direct",
            "quantum 0.0001 -> 0.01 (FCM)",
            &kalshi_base,
            &changed,
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.least_fill", |t| {
            t["rule"]["quantum"] = json!("1");
        });
        let changed = eval_kalshi(&kalshi_fix, &m, &today, parse_q("0.50"));
        let changed_funding = changed.native_funding.as_ref().expect("native funding");
        assert!(changed_funding.grids.iter().any(|verdict| matches!(
            verdict,
            Verdict::Refuted {
                kind: WitnessKind::GridQty,
                ..
            }
        )));
        assert!(changed_funding
            .debits
            .iter()
            .any(|debit| matches!(debit, Opt::None)));
        record_row(
            "kalshi",
            "kalshi.least_fill",
            "quantum 0.01 -> 1 (recorded fractional fills)",
            &kalshi_frac_base,
            &changed,
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, parse_q("0.50")),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.contract_spec", |t| {
            t["rule"]["is_binary"] = json!(false);
            t["rule"]["contract_size"] = json!("1");
        });
        record_row(
            "kalshi",
            "kalshi.contract_spec",
            "is_binary true -> false",
            &kalshi_base,
            &eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500)),
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            false,
            true,
        );
    }
    {
        let m = mutate_term(&kalshi_raw, "kalshi.order_endpoints", |t| {
            t["rule"]["endpoints"] = json!([]);
        });
        record_row(
            "kalshi",
            "kalshi.order_endpoints",
            "remove /trade-api/v2/portfolio/events/orders",
            &kalshi_base,
            &eval_kalshi(&kalshi_fix, &m, &today, Q::from_u64(500)),
            &eval_kalshi(&kalshi_fix, &kalshi_raw, &today, Q::from_u64(500)),
            true,
            true,
        );
    }

            rows
        });

        let h_cb = scope.spawn(|| {
            let mut rows = Vec::new();
            let mut record_row = |venue: &str,
                                  term_id: &str,
                                  mutation: &str,
                                  base: &EvalSnapshot,
                                  mutated: &EvalSnapshot,
                                  restored: &EvalSnapshot,
                                  expect_replay_break: bool,
                                  expect_consumer_move: bool| {
                rows.push(verify_and_format_row(
                    venue,
                    term_id,
                    mutation,
                    base,
                    mutated,
                    restored,
                    expect_replay_break,
                    expect_consumer_move,
                ));
            };

    // --- COINBASE (8 terms, 11 mutations) ---
    {
        let m = mutate_term(&cb_raw, "coinbase.taker_fee_stablepair_usdt_usd", |t| {
            t["rule"]["rate"]["value"] = json!("0.00002");
        });
        record_row(
            "coinbase",
            "coinbase.taker_fee_stablepair_usdt_usd",
            "rate 0.00001 -> 0.00002",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.taker_fee_stablepair_usdt_usd", |t| {
            t["rule"]["rounding"] = json!("up");
        });
        record_row(
            "coinbase",
            "coinbase.taker_fee_stablepair_usdt_usd",
            "rounding half_even -> up (15dp fill 1)",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.taker_fee_stablepair_usdt_usd", |t| {
            t["rule"]["quantum"] = json!("0.000001");
        });
        record_row(
            "coinbase",
            "coinbase.taker_fee_stablepair_usdt_usd",
            "quantum 1e-15 -> 1e-6",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.taker_fee_stablepair_usdt_usd", |t| {
            t["effective_until"] = json!("2024-12-01T00:00:00Z");
        });
        record_row(
            "coinbase",
            "coinbase.taker_fee_stablepair_usdt_usd",
            "effective_until -> 2024-12-01 (falls through to 0.009)",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.taker_fee_account_tier", |t| {
            t["rule"]["rate"] = json!({"source": "const", "value": "0.02"});
        });
        record_row(
            "coinbase",
            "coinbase.taker_fee_account_tier",
            "account_param(0.009) -> const 0.02 (2026-12-10 BTC-USD)",
            &cb_now_btc_base,
            &eval_coinbase(&cb_fix, &m, "BTC-USD", &today, "1000"),
            &eval_coinbase(&cb_fix, &cb_raw, "BTC-USD", &today, "1000"),
            false,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.maker_fee_account_tier", |t| {
            t["rule"]["rate"] = json!({"source": "const", "value": "0.02"});
        });
        record_row(
            "coinbase",
            "coinbase.maker_fee_account_tier",
            "account_param(0.005) -> const 0.02 (2026-12-10 BTC-USD)",
            &cb_now_btc_base,
            &eval_coinbase(&cb_fix, &m, "BTC-USD", &today, "1000"),
            &eval_coinbase(&cb_fix, &cb_raw, "BTC-USD", &today, "1000"),
            false,
            true,
        );
    }
    {
        let m = drop_term(&cb_raw, "coinbase.order_fee_fold");
        record_row(
            "coinbase",
            "coinbase.order_fee_fold",
            "remove term (fail closed)",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.balance_precision", |t| {
            t["rule"]["quantum"] = json!("1");
        });
        record_row(
            "coinbase",
            "coinbase.balance_precision",
            "quantum 1e-8 -> 1",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.contract_spec_spot", |t| {
            t["rule"]["contract_size"] = json!("2");
        });
        record_row(
            "coinbase",
            "coinbase.contract_spec_spot",
            "contract_size 1 -> 2 (BTC-USD)",
            &cb_now_btc_base,
            &eval_coinbase(&cb_fix, &m, "BTC-USD", &today, "1000"),
            &eval_coinbase(&cb_fix, &cb_raw, "BTC-USD", &today, "1000"),
            false,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.contract_spec_future", |t| {
            t["rule"]["short_unbounded"] = json!(false);
        });
        record_row(
            "coinbase",
            "coinbase.contract_spec_future",
            "short_unbounded true -> false (BIP-20DEC30-CDE)",
            &cb_now_fut_base,
            &eval_coinbase(&cb_fix, &m, "BIP-20DEC30-CDE", &today, "50000"),
            &eval_coinbase(&cb_fix, &cb_raw, "BIP-20DEC30-CDE", &today, "50000"),
            false,
            true,
        );
    }
    {
        let m = mutate_term(&cb_raw, "coinbase.order_endpoints", |t| {
            t["rule"]["endpoints"] = json!([]);
        });
        record_row(
            "coinbase",
            "coinbase.order_endpoints",
            "remove /api/v3/brokerage/orders",
            &cb_hist_base,
            &eval_coinbase(&cb_fix, &m, "USDT-USD", &cb_hist_at, "0.010012911902881"),
            &eval_coinbase(
                &cb_fix,
                &cb_raw,
                "USDT-USD",
                &cb_hist_at,
                "0.010012911902881",
            ),
            true,
            true,
        );
    }

            rows
        });

        let h_ibkr = scope.spawn(|| {
            let mut rows = Vec::new();
            let mut record_row = |venue: &str,
                                  term_id: &str,
                                  mutation: &str,
                                  base: &EvalSnapshot,
                                  mutated: &EvalSnapshot,
                                  restored: &EvalSnapshot,
                                  expect_replay_break: bool,
                                  expect_consumer_move: bool| {
                rows.push(verify_and_format_row(
                    venue,
                    term_id,
                    mutation,
                    base,
                    mutated,
                    restored,
                    expect_replay_break,
                    expect_consumer_move,
                ));
            };

    // --- IBKR (8 terms, 8 mutations — ZERO edits to gate, scanner, or exact kernel!) ---
    {
        let m = mutate_term(&ibkr_raw, "ibkr.forecastex_taker_fee", |t| {
            t["rule"]["rate"]["value"] = json!("0.02");
        });
        record_row(
            "ibkr",
            "ibkr.forecastex_taker_fee",
            "rate 0.01 -> 0.02",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&ibkr_raw, "ibkr.forecastex_maker_fee", |t| {
            t["rule"]["rate"]["value"] = json!("0.00");
        });
        record_row(
            "ibkr",
            "ibkr.forecastex_maker_fee",
            "rate 0.01 -> 0.00",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            false,
            true,
        );
    }
    {
        let m = drop_term(&ibkr_raw, "ibkr.order_fee_fold");
        record_row(
            "ibkr",
            "ibkr.order_fee_fold",
            "remove term (fail closed)",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&ibkr_raw, "ibkr.balance_precision", |t| {
            t["rule"]["quantum"] = json!("1");
        });
        record_row(
            "ibkr",
            "ibkr.balance_precision",
            "quantum 0.01 -> 1",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&ibkr_raw, "ibkr.forecastex_least_fill", |t| {
            t["rule"]["quantum"] = json!("3");
        });
        record_row(
            "ibkr",
            "ibkr.forecastex_least_fill",
            "quantum 1 -> 3 (room=$2.00)",
            &ibkr_small_room_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, parse_q("2.00"), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                parse_q("2.00"),
                "0.50",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&ibkr_raw, "ibkr.forecastex_price_tick", |t| {
            t["rule"]["quantum"] = json!("0.03");
        });
        record_row(
            "ibkr",
            "ibkr.forecastex_price_tick",
            "quantum 0.01 -> 0.03",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            true,
            true,
        );
    }
    {
        let m = mutate_term(&ibkr_raw, "ibkr.forecastex_contract_spec", |t| {
            t["rule"]["full_payout"] = json!("2");
        });
        record_row(
            "ibkr",
            "ibkr.forecastex_contract_spec",
            "full_payout 1 -> 2",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            true,
            true,
        );
    }
    {
        // Mutating `admits_sell: false -> true` flips ForecastEx bid book usability in `convert_book`!
        let m = mutate_term(&ibkr_raw, "ibkr.forecastex_contract_spec", |t| {
            t["rule"]["admits_sell"] = json!(true);
        });
        record_row(
            "ibkr",
            "ibkr.forecastex_contract_spec",
            "admits_sell false -> true",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            false,
            true,
        );
    }
    {
        let m = mutate_term(&ibkr_raw, "ibkr.order_endpoints", |t| {
            t["rule"]["endpoints"] = json!([]);
        });
        record_row(
            "ibkr",
            "ibkr.order_endpoints",
            "remove TWS PlaceOrder",
            &ibkr_base,
            &eval_ibkr(&ibkr_fix, &m, &kalshi_raw, &today, Q::from_u64(500), "0.50"),
            &eval_ibkr(
                &ibkr_fix,
                &ibkr_raw,
                &kalshi_raw,
                &today,
                Q::from_u64(500),
                "0.50",
            ),
            true,
            true,
        );
    }

            rows
        });

        let h_cross = scope.spawn(|| {
            let mut rows = Vec::new();
            let mut record_row = |venue: &str,
                                  term_id: &str,
                                  mutation: &str,
                                  base: &EvalSnapshot,
                                  mutated: &EvalSnapshot,
                                  restored: &EvalSnapshot,
                                  expect_replay_break: bool,
                                  expect_consumer_move: bool| {
                rows.push(verify_and_format_row(
                    venue,
                    term_id,
                    mutation,
                    base,
                    mutated,
                    restored,
                    expect_replay_break,
                    expect_consumer_move,
                ));
            };

    // --- RATE QUOTAS (4 venues: verify View::rate_quota moves on JSON mutation & restores cleanly) ---
    for (origin, term_id, raw) in [
        ("polymarket-us", "pmus.rate_quota", &pmus_raw),
        ("kalshi", "kalshi.rate_quota", &kalshi_raw),
        ("coinbase", "coinbase.rate_quota", &cb_raw),
        ("ibkr", "ibkr.rate_quota", &ibkr_raw),
    ] {
        let eval_quota = |bytes: &[u8]| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            match view.rate_quota(origin, &today) {
                Some(q) => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 0,
                    replay_detail: format!(
                        "quota={}/{}/{}",
                        q.permits_per_sec, q.burst, q.cancel_reserve
                    ),
                    consumer_metric: format!("pps={}", q.permits_per_sec),
                },
                None => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 1,
                    replay_detail: "missing_quota".to_owned(),
                    consumer_metric: "pps=none".to_owned(),
                },
            }
        };
        let base_q = eval_quota(raw);
        let mutated = mutate_term(raw, term_id, |t| {
            t["rule"]["permits_per_sec"] = json!(1);
        });
        let dropped = drop_term(raw, term_id);
        let mut_snap = eval_quota(&mutated);
        let drop_snap = eval_quota(&dropped);
        assert_eq!(
            drop_snap.replay_failures, 1,
            "{term_id} drop must surface missing_quota"
        );
        record_row(
            origin,
            term_id,
            "permits_per_sec -> 1",
            &base_q,
            &mut_snap,
            &eval_quota(raw),
            false,
            true,
        );
    }

    // --- CASH HISTORY STREAMS (4 venues: verify supports_genesis_from_api & required_streams move) ---
    for (origin, term_id, raw) in [
        ("polymarket-us", "pmus.cash_history_streams", &pmus_raw),
        ("kalshi", "kalshi.cash_history_streams", &kalshi_raw),
        ("coinbase", "coinbase.cash_history_streams", &cb_raw),
        ("ibkr", "ibkr.cash_history_streams", &ibkr_raw),
    ] {
        let eval_ch = |bytes: &[u8]| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            match view.cash_history_spec(origin, &today) {
                Some(spec) => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 0,
                    replay_detail: format!(
                        "genesis={} n={}",
                        spec.supports_genesis_from_api,
                        spec.required_streams.len()
                    ),
                    consumer_metric: format!(
                        "genesis={}:{}",
                        spec.supports_genesis_from_api,
                        spec.required_streams.join(",")
                    ),
                },
                None => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 1,
                    replay_detail: "missing_cash_history".to_owned(),
                    consumer_metric: "none".to_owned(),
                },
            }
        };
        let base_c = eval_ch(raw);
        let flip = |t: &mut Value| {
            let cur = t["rule"]["supports_genesis_from_api"].as_bool().unwrap();
            t["rule"]["supports_genesis_from_api"] = json!(!cur);
        };
        let mut original = View::new();
        load_terms(&mut original, raw);
        let spec = original.cash_history_spec(origin, &today).unwrap();
        if spec.balance_stream.is_some() {
            // A snapshot anchor cannot survive removal of its history law.
            let invalid = mutate_term(raw, term_id, flip);
            assert!(matches!(intake::terms::decode_venue_terms(&invalid),
                Err(e) if e.detail == "invalid account history anchor"));
        }
        let mutated = mutate_term(raw, term_id, |t| {
            flip(t);
            t["rule"].as_object_mut().unwrap().remove("balance_stream");
        });
        assert_eq!(eval_ch(&drop_term(raw, term_id)).replay_failures, 1);
        record_row(
            origin,
            term_id,
            "flip supports_genesis_from_api and remove any dependent anchor",
            &base_c,
            &eval_ch(&mutated),
            &eval_ch(raw),
            false,
            true,
        );
    }

    // --- FEED MANIFESTS (4 venues: verify declarative endpoints/streams/queries move on mutation) ---
    for (origin, term_id, raw) in [
        ("polymarket-us", "pmus.feed_manifest", &pmus_raw),
        ("kalshi", "kalshi.feed_manifest", &kalshi_raw),
        ("coinbase", "coinbase.feed_manifest", &cb_raw),
        ("ibkr", "ibkr.feed_manifest", &ibkr_raw),
    ] {
        let eval_mf = |bytes: &[u8]| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            match view.feed_manifest(origin, &today) {
                Some(mf) => {
                    let bq = match &mf.brokerage_session {
                        Some(bs) => bs.discovery_queries.len(),
                        None => 0,
                    };
                    EvalSnapshot {
                        native_funding: None,
                        replay_failures: 0,
                        replay_detail: format!(
                            "poll={} rest={} ws={} bq={}",
                            mf.poll_interval_secs,
                            mf.rest_endpoints.len(),
                            mf.ws_streams.len(),
                            bq
                        ),
                        consumer_metric: format!("poll={}", mf.poll_interval_secs),
                    }
                }
                None => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 1,
                    replay_detail: "missing_manifest".to_owned(),
                    consumer_metric: "none".to_owned(),
                },
            }
        };
        let base_m = eval_mf(raw);
        let mutated = mutate_term(raw, term_id, |t| {
            t["rule"]["poll_interval_secs"] = json!(99);
        });
        assert_eq!(eval_mf(&drop_term(raw, term_id)).replay_failures, 1);
        record_row(
            origin,
            term_id,
            "poll_interval_secs -> 99",
            &base_m,
            &eval_mf(&mutated),
            &eval_mf(raw),
            false,
            true,
        );
    }

    // --- CAPITAL ENVIRONMENT (3 TLS remote venues: verify host->environment resolution moves on mutation) ---
    for (origin, term_id, host, raw) in [
        ("kalshi", "kalshi.capital_environment", "external-api.kalshi.com", &kalshi_raw),
        ("polymarket-us", "pmus.capital_environment", "api.polymarket.us", &pmus_raw),
        ("coinbase", "coinbase.capital_environment", "api.coinbase.com", &cb_raw),
    ] {
        let eval_ce = |bytes: &[u8]| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            match view.capital_environment_term(origin, &today) {
                Some((_, spec)) => match spec.hosts.get(host) {
                    Some(env) => EvalSnapshot {
                        native_funding: None,
                        replay_failures: 0,
                        replay_detail: format!("env={env} domain={}", spec.domain),
                        consumer_metric: format!("{host}={env}"),
                    },
                    None => EvalSnapshot {
                        native_funding: None,
                        replay_failures: 1,
                        replay_detail: "host_missing".to_owned(),
                        consumer_metric: "none".to_owned(),
                    },
                },
                None => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 1,
                    replay_detail: "missing_capital_env".to_owned(),
                    consumer_metric: "none".to_owned(),
                },
            }
        };
        let base_ce = eval_ce(raw);
        let mutated = mutate_term(raw, term_id, |t| {
            t["rule"]["hosts"][host] = json!("sandbox");
        });
        assert_eq!(eval_ce(&drop_term(raw, term_id)).replay_failures, 1);
        record_row(
            origin,
            term_id,
            "host environment -> sandbox",
            &base_ce,
            &eval_ce(&mutated),
            &eval_ce(raw),
            false,
            true,
        );
    }

    // The broker's production law is not a TLS host map. Keep the original
    // managed-account message and Activity control fixed, and change only
    // the carrying entity required by the declaration.
    {
        let term_id = "ibkr.capital_environment";
        let wire: Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/ibkr/account/tws_v228_history_window.json"
        )).unwrap();
        let hex = wire["frames"].as_array().unwrap().iter()
            .filter(|r| r["kind"] == "received")
            .find_map(|r| r["hex"].as_str()).expect("managed roster");
        let (pairs, tail) = hex.as_bytes().as_chunks::<2>();
        assert!(tail.is_empty());
        let roster: Vec<u8> = pairs.iter()
            .map(|b| u8::from_str_radix(std::str::from_utf8(b).unwrap(), 16).unwrap()).collect();
        assert_eq!(&roster[..4], &215u32.to_be_bytes());
        let account = "U00000000";
        let statement = include_bytes!("../../intake/tests/accounts/activity.xml");
        let frame = |origin:&str, channel:&str, account:&str, stream_id, kind, payload: &[u8]| Record::Frame {
            origin:origin.into(), channel:channel.into(), account:account.into(), stream_id,
            kind, direction:Direction::In, payload:payload.to_vec(),
        };
        let records = [
            Record::Began {run_id:1,monotonic_clock:"test".into(),binary_sha256:[1;32]},
            frame("capture",intake::clearing::DESIGNATION,account,1,1,b"ibkr"),
            frame("ibkr","tws/v228","",2,228,&roster),
            frame("ibkr","flex/statement","",3,200,statement),
        ];
        let eval = |raw: &[u8]| {
            let mut fold = intake::Fold::declared().expect("checked-in declarations");
            fold.load_venue_terms_bytes(raw).unwrap();
            let decls = intake::terms::decode_venue_terms(&ibkr_raw).unwrap();
            let mut retained = BTreeSet::new();
            for ev in decls {
                let Event::VenueTermDeclared(term) = ev else { unreachable!() };
                for c in term.provenance {
                    if !retained.insert(c.version_key()) { continue; }
                    let doc = view::RetainedSourceDocument::from_bytes(
                        c.version.source.clone(),
                        fs::read(evidence_dir().join(c.file)).unwrap());
                    assert!(doc.version() == &c.version);
                    fold.view_mut().apply(0,stamp(0),&doc.into_event());
                }
            }
            for (i, record) in records.iter().enumerate() {
                let n = u64::try_from(i).unwrap();
                let out = fold.take(&Envelope {seq:Seq(n), stamp:TapeStamp {monotonic_ns:n,wall_ns:1_797_050_000_000_000_000+n},record:record.clone()});
                assert!(out.decode_error.is_none(), "broker receipt {i}");
            }
            let view = fold.view();
            let ledger = view.account("ibkr",account,&usd()).expect("statement pool");
            let domain = intake::clearing::domain(view,ledger);
            EvalSnapshot {
                replay_failures:usize::from(domain.is_err()),
                replay_detail:match &domain {Ok(d)=>d.domain.clone(),Err(why)=>why.clone()},
                consumer_metric:match domain {Ok(d)=>d.environment,Err(_)=>"refused".into()},
                native_funding:None,
            }
        };
        let base = eval(&ibkr_raw);
        assert_eq!(base.consumer_metric,"production", "{}",base.replay_detail);
        let mutation = mutate_term(&ibkr_raw,term_id,|t|t["rule"]["statement_entity"]=json!("other-entity"));
        let changed = eval(&mutation);
        assert_eq!(changed.replay_detail,"statement outside declared clearing domain");
        assert_eq!(eval(&drop_term(&ibkr_raw,term_id)).replay_failures,1);
        record_row("ibkr",term_id,"different carrying entity",&base,&changed,&eval(&ibkr_raw),true,true);
    }

    // --- SHARED BOOK MIRROR (IBKR ForecastEx Rule 401(d): verify View mirror dedup turns on/off) ---
    {
        let eval_mirror = |bytes: &[u8], retain_source: bool| -> EvalSnapshot {
            let mut view = View::new();
            load_terms(&mut view, bytes);
            if retain_source {
                let document = view::RetainedSourceDocument::from_bytes(
                    exact::name::Source::of(Scoped::of(
                        b"governing-document",
                        b"forecastex_rulebook_pdf",
                    )),
                    include_bytes!(
                        "../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf"
                    )
                    .to_vec(),
                );
                view.apply(1, stamp(1), &document.into_event());
            }
            let no_ag = Agreement::of(Scoped::of(b"ibkr contract", b"CFBTC_12102616_46000_NO"));
            view.apply(
                2,
                stamp(2),
                &Event::ListingDeclared {
                    listing: no_ag.clone(),
                    constituting_source: exact::name::Source::of(Scoped::of(
                        b"ibkr source",
                        b"ibkr_tws_api",
                    )),
                    params: vec![exact::schema::Param {
                        quantity: exact::name::Quantity::of(Scoped::of(b"term", b"exchange")),
                        value: exact::schema::ParamValue::Quantity {
                            quantity: exact::name::Quantity::of(Scoped::of(
                                b"ibkr exchange",
                                b"FORECASTX",
                            )),
                        },
                    }],
                    legs: Vec::new(),
                },
            );
            match view.shared_book_mirror("ibkr", &no_ag, &today) {
                Some((canon, fp)) => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 0,
                    replay_detail: format!(
                        "mirror->{}:{}",
                        String::from_utf8_lossy(canon.id().code()),
                        fmt_q(&fp)
                    ),
                    consumer_metric: format!(
                        "mirror={}",
                        String::from_utf8_lossy(canon.id().code())
                    ),
                },
                None => EvalSnapshot {
                    native_funding: None,
                    replay_failures: 1,
                    replay_detail: "independent_books".to_owned(),
                    consumer_metric: "mirror=none".to_owned(),
                },
            }
        };
        let base_mir = eval_mirror(&ibkr_raw, true);
        assert_eq!(base_mir.replay_failures, 0);
        assert_eq!(eval_mirror(&ibkr_raw, false).replay_failures, 1);
        let dropped = drop_term(&ibkr_raw, "ibkr.forecastex_shared_book_mirror");
        record_row(
            "ibkr",
            "ibkr.forecastex_shared_book_mirror",
            "remove shared_book_mirror (independent books)",
            &base_mir,
            &eval_mirror(&dropped, true),
            &eval_mirror(&ibkr_raw, true),
            true,
            true,
        );
    }
            rows
        });

        (
            h_pmus.join().expect("pmus mutations"),
            h_kalshi.join().expect("kalshi mutations"),
            h_cb.join().expect("coinbase mutations"),
            h_ibkr.join().expect("ibkr mutations"),
            h_cross.join().expect("cross-venue mutations"),
        )
    });

    println!(
        "| Venue | Term ID | Mutation | Replay Baseline -> Mutated -> Restored | Exact term/funding consumer Baseline -> Mutated -> Restored |"
    );
    println!("|---|---|---|---|---|");
    for (term_id, line) in pmus_rows
        .into_iter()
        .chain(kalshi_rows)
        .chain(cb_rows)
        .chain(ibkr_rows)
        .chain(cross_rows)
    {
        tested_ids.insert(term_id);
        println!("{line}");
    }

    // Mechanical completeness guard: EVERY term in rows/sources/{polymarket-us,kalshi,coinbase,ibkr}.json MUST be tested!
    assert_eq!(
        tested_ids, declared_ids,
        "every single declared venue term must have a passing mutation test!"
    );
}
