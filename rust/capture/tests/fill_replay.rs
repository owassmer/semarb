//! Original fee assessments, published fee calculations, and source-backed order funding.
//!
//! Historical cash uses the applicable original assessment authority and exact native member
//! identity. Published calculation discrepancies remain visible; an original assessment does
//! not establish a prospective fee formula. Funding and executable grids use the governing
//! terms at the native order clock. All original orders, fills and rebate postings remain in
//! the replay, including records whose source requirements cannot be established.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use capture::orders::recompute_wire_order_bounds_at;
use codec::num::parse_rfc3339;
use exact::certificate::Verdict;
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::{
    eval_accumulator_order_fees, eval_cumulative_cap_order_fees, eval_rebate, fill_fee,
    FeeSchedule, FillTerm,
};
use exact::instant::UtcInstant;
use exact::name::{Asset, Scoped};
use exact::num::{Cmp, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use serde_json::{json, Value};
use view::{OrderFeeFoldSpec, Stamp, TermRole, View};

#[path = "../../intake/tests/support/kalshi_capture.rs"]
mod kalshi_capture;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn evidence() -> PathBuf {
    repo_root().join("rows/evidence")
}

fn sources_dir() -> PathBuf {
    repo_root().join("rows/sources")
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

fn utc(s: &str) -> UtcInstant {
    parse_rfc3339("replay", s).expect("valid RFC3339 timestamp")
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

fn load_venue_terms_into(view: &mut View, json_bytes: &[u8]) {
    let zero = Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    for ev in codec::terms::decode_venue_terms(json_bytes).expect("decode venue terms") {
        view.apply(0, zero, &ev);
    }
}

fn source_document_fold(terms_json: &[u8]) -> (intake::Fold, u64) {
    let mut fold = intake::Fold::new();
    fold.load_venue_terms_bytes(terms_json)
        .expect("source declarations");
    let bundle = intake::provenance::load_source_bundle(&sources_dir())
        .expect("original governing source documents");
    let mut cut = 0;
    for frame in bundle
        .frames
        .into_iter()
        .filter(|frame| frame.origin == intake::provenance::DOCUMENT_ORIGIN)
    {
        cut += 1;
        let stamp = mk_stamp(cut);
        let output = fold.take(&tape::record::Envelope {
            seq: tape::record::Seq(cut),
            stamp: tape::clock::Stamp {
                wall_ns: stamp.wall_ns,
                monotonic_ns: stamp.monotonic_ns,
            },
            record: tape::record::Record::Frame {
                stream_id: 1,
                origin: frame.origin,
                channel: frame.channel,
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: frame.payload,
            },
        });
        assert!(output.decode_error.is_none(), "original source frame");
    }
    fold.prepare_source_texts()
        .expect("original governing PDF text");
    (fold, cut)
}

fn api_tags() -> Vec<(String, String)> {
    vec![("order_entry".to_owned(), "api".to_owned())]
}

#[derive(Default)]
struct VenueReport {
    venue: &'static str,
    orders_replayed: usize,
    filled_orders: usize,
    fills_covered: usize,
    market_term_gaps: usize,
    undeclared_origin_refusals: usize,
    issuer_assessed_fills: usize,
    published_fee_mismatches: Vec<String>,
    fee_equality_mismatches: Vec<String>,
    rebate_equality_mismatches: Vec<String>,
    gate_errors: Vec<String>,
    cash_bound_failures: Vec<String>,
    fill_grid_failures: Vec<String>,
    balance_grid_failures: Vec<String>,
}

impl VenueReport {
    fn total_failures(&self) -> usize {
        self.fee_equality_mismatches.len()
            + self.rebate_equality_mismatches.len()
            + self.gate_errors.len()
            + self.cash_bound_failures.len()
            + self.fill_grid_failures.len()
            + self.balance_grid_failures.len()
            + self.market_term_gaps
    }

    fn print_summary(&self) {
        println!(
            "=== {} === orders={} filled={} fills={} mkt_gaps={} undeclared_refusals={} issuer_assessed={} published_fee_mm={} | fee_eq_mm={} rebate_eq_mm={} gate_err={} cash_breach={} grid_fail={} bal_grid_fail={}",
            self.venue,
            self.orders_replayed,
            self.filled_orders,
            self.fills_covered,
            self.market_term_gaps,
            self.undeclared_origin_refusals,
            self.issuer_assessed_fills,
            self.published_fee_mismatches.len(),
            self.fee_equality_mismatches.len(),
            self.rebate_equality_mismatches.len(),
            self.gate_errors.len(),
            self.cash_bound_failures.len(),
            self.fill_grid_failures.len(),
            self.balance_grid_failures.len(),
        );
        for (label, list) in [
            ("published_fee_mm", &self.published_fee_mismatches),
            ("fee_eq_mm", &self.fee_equality_mismatches),
            ("rebate_eq_mm", &self.rebate_equality_mismatches),
            ("gate_err", &self.gate_errors),
            ("cash_breach", &self.cash_bound_failures),
            ("grid_fail", &self.fill_grid_failures),
            ("bal_grid_fail", &self.balance_grid_failures),
        ] {
            for item in list.iter().take(10) {
                println!("  [{label}] {item}");
            }
            if list.len() > 10 {
                println!("  [{label}] ... and {} more", list.len() - 10);
            }
        }
    }
}

fn eval_order_fees_from_terms(
    terms: &view::ResolvedVenueTerms,
    is_taker: bool,
    is_buy_opening: bool,
    fills: &[FillTerm],
) -> Result<Vec<Q>, &'static str> {
    let (sched, rate, trade_rounding) = if is_taker {
        (
            &terms.taker_fee,
            &terms.taker_rate,
            terms.taker_trade_rounding.clone(),
        )
    } else {
        let Some(ref mf) = terms.maker_fee else {
            return Err("missing_maker_fee_term");
        };
        let Some(ref mr) = terms.maker_rate else {
            return Err("missing_maker_fee_term");
        };
        (mf, mr, terms.maker_trade_rounding.clone())
    };
    if matches!(sched, FeeSchedule::Zero) {
        return Ok(vec![Q::zero(); fills.len()]);
    }
    match &terms.order_fold {
        OrderFeeFoldSpec::CumulativeCap {
            rounding,
            quantum,
            empirical_buy_per_price_level,
        } => {
            let per_price = is_buy_opening && *empirical_buy_per_price_level;
            match eval_cumulative_cap_order_fees(
                rate,
                *rounding,
                quantum,
                per_price,
                fills,
                &terms.full_payout,
            ) {
                Opt::Some { value } => Ok(value),
                Opt::None => Err("eval_cumulative_cap_order_fees_failed"),
            }
        }
        OrderFeeFoldSpec::FeeAccumulator => {
            let Some((trade_rounding_mode, trade_quantum)) = trade_rounding else {
                return Err("missing_trade_rounding");
            };
            match eval_accumulator_order_fees(
                rate,
                trade_rounding_mode,
                &trade_quantum,
                &terms.balance_grid,
                fills,
                &terms.full_payout,
            ) {
                Opt::Some { value } => Ok(value),
                Opt::None => Err("eval_accumulator_order_fees_failed"),
            }
        }
        OrderFeeFoldSpec::PerFill => {
            let mut out = Vec::with_capacity(fills.len());
            for f in fills {
                match fill_fee(sched, &f.qty, &f.yes_price, &terms.full_payout) {
                    Opt::Some { value } => out.push(value),
                    Opt::None => return Err("fill_fee_failed"),
                }
            }
            Ok(out)
        }
    }
}

fn replay_pmus_with_terms(pmus_terms_json: &[u8]) -> VenueReport {
    let mut rep = VenueReport {
        venue: "polymarket-us",
        ..VenueReport::default()
    };
    let pages: Vec<String> = evidence::list("20261205T073848Z/pmus")
        .into_iter()
        .filter(|p| {
            let mut parts = evidence::file_name(p).split('_');
            parts.next() == Some("portfolio") && parts.next() == Some("activities")
        })
        .collect();
    assert_eq!(pages.len(), 71, "expected all 71 PMUS activity pages");

    let (mut fold, mut cut) = source_document_fold(pmus_terms_json);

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
    let mut rebate_trade_date: Option<UtcInstant> = None;

    for page in &pages {
        let bytes = evidence::read(page);
        cut += 1;
        let stamp = mk_stamp(cut);
        let output = fold.take(&tape::record::Envelope {
            seq: tape::record::Seq(cut),
            stamp: tape::clock::Stamp {
                wall_ns: stamp.wall_ns,
                monotonic_ns: stamp.monotonic_ns,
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
        });
        assert!(
            output.decode_error.is_none(),
            "original PMUS activity frame"
        );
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
                    if is_agg
                        && ex["transactTradeDate"]
                            .as_str()
                            .and_then(|date| date.split('T').next())
                            == Some("2026-12-03")
                    {
                        dec3_taker_fees = dec3_taker_fees
                            .add(&parse_q_val(&ex["commissionNotionalCollected"]["value"]));
                        if rebate_trade_date.is_none() {
                            rebate_trade_date = Some(utc(ex["transactTime"]
                                .as_str()
                                .expect("original execution clock")));
                        }
                    }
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

    let view = fold.view();
    let asset = Asset::of(Scoped::of(b"asset", b"USD"));
    let ledger = view
        .account("polymarket-us", "pmus-retail", &asset)
        .expect("original native account");
    let mut fee_observations = 0;
    for (id, posting) in ledger
        .postings
        .iter()
        .filter(|(_, posting)| posting.kind == "trade_fee")
    {
        fee_observations += 1;
        match view.check_recorded_fee_assessment(ledger, id, &posting.amount) {
            Ok(assessment) if matches!(assessment.verdict, Verdict::Established { .. }) => {
                assert!(matches!(
                    assessment.basis,
                    view::FeeAssessmentBasis::IssuerStatement { .. }
                ));
                assert!(matches!(
                    assessment.scope,
                    view::FeeAssessmentScope::Execution
                ));
                assert!(
                    matches!(
                        view.check_recorded_posting(ledger, id, &posting.amount.sub(&Q::one())),
                        Verdict::Refuted { .. }
                    ),
                    "the original assessment cannot authorize an altered debit"
                );
                rep.issuer_assessed_fills += 1;
            }
            Ok(_) | Err(_) => rep.fee_equality_mismatches.push(format!(
                "original execution fee assessment unresolved: {id}"
            )),
        }
    }
    let tags = api_tags();

    for (oid, agg) in &mut by_order {
        rep.orders_replayed += 1;
        rep.filled_orders += 1;
        rep.fills_covered += agg.fills.len();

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
        let order_ts_str = agg.fills[0].exec["transactTime"]
            .as_str()
            .expect("transactTime");
        let order_at = utc(order_ts_str);

        let terms = match view.resolve_venue_terms(
            "polymarket-us",
            "pmus-retail",
            slug,
            None,
            &tags,
            &order_at,
        ) {
            Ok(t) => t,
            Err(err) => {
                rep.gate_errors.push(format!(
                    "order={oid} slug={slug}: resolve_venue_terms ({err})"
                ));
                continue;
            }
        };

        // 1. Published calculation diagnostics remain independent of the original assessment.
        let mut taker_terms: Vec<FillTerm> = Vec::new();
        let mut taker_venue_fees: Vec<(String, Q)> = Vec::new();
        let mut maker_terms: Vec<FillTerm> = Vec::new();
        let mut maker_venue_fees: Vec<(String, Q)> = Vec::new();
        for f in &agg.fills {
            let venue_fee = parse_q_val(&f.exec["commissionNotionalCollected"]["value"]);
            let ex_id = f.exec["id"].as_str().expect("ex id").to_owned();
            let f_qty = parse_q_val(&f.exec["lastShares"]);
            let f_px = parse_q_val(&f.exec["lastPx"]["value"]);
            let ft = FillTerm {
                qty: f_qty,
                yes_price: f_px.clone(),
                outlay_price: f_px,
            };
            if f.is_aggressor {
                taker_terms.push(ft);
                taker_venue_fees.push((ex_id, venue_fee));
            } else {
                maker_terms.push(ft);
                maker_venue_fees.push((ex_id, venue_fee));
            }
        }
        if !taker_terms.is_empty() {
            // Independently verify every recorded PMUS taker prefix obeys the published global
            // cumulative cap `cum_collected <= rounding(quantum, sum_raw)` (0 breaches across all
            // 244 recorded taker prefixes).
            if let OrderFeeFoldSpec::CumulativeCap {
                rounding, quantum, ..
            } = &terms.order_fold
            {
                let mut cum_raw = Q::zero();
                let mut cum_actual = Q::zero();
                for (ft, (ex_id, venue_f)) in taker_terms.iter().zip(&taker_venue_fees) {
                    let Opt::Some { value: raw } = exact::fees::raw_quadratic_fee(
                        &terms.taker_rate,
                        &ft.qty,
                        &ft.yes_price,
                        &terms.full_payout,
                    ) else {
                        panic!("valid raw quadratic fee");
                    };
                    cum_raw = cum_raw.add(&raw);
                    cum_actual = cum_actual.add(venue_f);
                    let cap = rounding.apply(quantum, &cum_raw);
                    if gt_q(&cum_actual, &cap) {
                        rep.fee_equality_mismatches.push(format!(
                            "taker prefix cap breach order={oid} ex={ex_id}: cum_actual={} > cap={}",
                            fmt_q(&cum_actual),
                            fmt_q(&cap)
                        ));
                    }
                }
            }
            match eval_order_fees_from_terms(&terms, true, is_buy_opening, &taker_terms) {
                Ok(model_fees) => {
                    for (model_f, (ex_id, venue_f)) in model_fees.iter().zip(&taker_venue_fees) {
                        if model_f != venue_f {
                            rep.published_fee_mismatches.push(format!(
                                "taker order={oid} ex={ex_id} intent={intent}: view_model={} != venue={}",
                                fmt_q(model_f),
                                fmt_q(venue_f)
                            ));
                        }
                    }
                }
                Err(err) => rep
                    .published_fee_mismatches
                    .push(format!("taker order={oid}: eval failed ({err})")),
            }
        }
        if !maker_terms.is_empty() {
            match eval_order_fees_from_terms(&terms, false, is_buy_opening, &maker_terms) {
                Ok(model_fees) => {
                    for (model_f, (ex_id, venue_f)) in model_fees.iter().zip(&maker_venue_fees) {
                        if model_f != venue_f {
                            rep.published_fee_mismatches.push(format!(
                                "maker order={oid} ex={ex_id}: view_model={} != venue={}",
                                fmt_q(model_f),
                                fmt_q(venue_f)
                            ));
                        }
                    }
                }
                Err(err) => rep
                    .published_fee_mismatches
                    .push(format!("maker order={oid}: eval failed ({err})")),
            }
        }

        // 2. Live custody gate bound at order's exact UTC timestamp (100% View-driven):
        let wire_body = json!({
            "marketSlug": slug,
            "intent": intent,
            "type": ord_type,
            "quantity": ord["quantity"],
            "price": ord["price"],
        });
        let (bound_debit, _bound_loss) = match recompute_wire_order_bounds_at(
            Some(view),
            "polymarket-us",
            "pmus-retail",
            "POST",
            "/v1/orders",
            Some(&wire_body),
            &order_at,
        ) {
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

        let mut actual_cash_out = Q::zero();
        for f in &agg.fills {
            let cost_v = parse_q_val(&f.trade["cost"]["value"]);
            if !is_whole_multiple(&cost_v, &terms.balance_grid) {
                rep.balance_grid_failures.push(format!(
                    "order={oid} cost={} off balance_grid={}",
                    fmt_q(&cost_v),
                    fmt_q(&terms.balance_grid.to_q())
                ));
            }
            if is_buy_opening {
                actual_cash_out = actual_cash_out.add(&cost_v);
            }
            let fill_qty = parse_q_val(&f.exec["lastShares"]);
            let fill_px = parse_q_val(&f.exec["lastPx"]["value"]);
            if !is_whole_multiple(&fill_qty, &terms.least_fill) {
                rep.fill_grid_failures.push(format!(
                    "order={oid} slug={slug} fill_qty={} off view least_fill={}",
                    fmt_q(&fill_qty),
                    fmt_q(&terms.least_fill.to_q())
                ));
            }
            if !is_whole_multiple(&fill_px, &terms.price_tick) {
                rep.fill_grid_failures.push(format!(
                    "order={oid} slug={slug} fill_px={} off view price_tick={}",
                    fmt_q(&fill_px),
                    fmt_q(&terms.price_tick.to_q())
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

    // 3. Exact rebate equality strictly from View's active Rebate term on Dec 3, 2026:
    let rebate_at = rebate_trade_date.expect("original rebate assessment trade date");
    let model_rebate =
        match view.resolve_active_rebate("polymarket-us", TermRole::Taker, &tags, &rebate_at) {
            Ok(Some((_, reb))) => {
                match eval_rebate(&dec3_taker_fees, &reb.rate, reb.rounding, &reb.quantum) {
                    Opt::Some { value } => value,
                    Opt::None => {
                        rep.rebate_equality_mismatches
                            .push("eval_rebate returned None".to_owned());
                        Q::zero()
                    }
                }
            }
            Ok(None) => Q::zero(),
            Err(err) => {
                rep.rebate_equality_mismatches
                    .push(format!("resolve_active_rebate failed: {err}"));
                Q::zero()
            }
        };
    if model_rebate != posted_rebate_total {
        rep.rebate_equality_mismatches.push(format!(
            "PMUS Dec 3 taker rebate (gross={}): view_model={} != venue={}",
            fmt_q(&dec3_taker_fees),
            fmt_q(&model_rebate),
            fmt_q(&posted_rebate_total)
        ));
    }

    assert_eq!(
        fee_observations, rep.fills_covered,
        "every original PMUS fee observation remains in the assessment control"
    );
    rep
}

fn original_kalshi_view() -> &'static (View, String) {
    static ORIGINAL: std::sync::OnceLock<(View, String)> = std::sync::OnceLock::new();
    ORIGINAL.get_or_init(|| {
        let original = fs::read(sources_dir().join("kalshi.json")).expect("original source declarations");
        let (fold, account) = kalshi_capture::fold(&original, &sources_dir());
        (fold.view().clone(), account)
    })
}

fn replay_kalshi_with_terms(kalshi_terms_json: &[u8]) -> VenueReport {
    let mut rep = VenueReport {
        venue: "kalshi",
        ..VenueReport::default()
    };
    let dir = "20261205T0700Z/kalshi";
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
        let doc: Value = serde_json::from_slice(&evidence::read(&format!("{dir}/{name}")))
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

    let mut fills_by_order: BTreeMap<String, Vec<(usize, Value)>> = BTreeMap::new();
    let mut seen_fids: BTreeSet<String> = BTreeSet::new();
    let mut api_seq: usize = 0;
    for name in ["portfolio_fills_p1.json", "portfolio_fills_p2.json"] {
        let doc: Value = serde_json::from_slice(&evidence::read(&format!("{dir}/{name}")))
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

    let (base, account) = original_kalshi_view();
    let mut view = base.clone();
    load_venue_terms_into(&mut view, kalshi_terms_json);

    // The later native statement is separately retained; original last-update and execution
    // fields, rather than its receipt time, establish the same completed historical orders.
    let original: Value = serde_json::from_slice(&evidence::read("native-history-index/00005258.raw"))
        .expect("original complete native order statement");
    for order in original["orders"].as_array().expect("native statement members") {
        orders_by_id.insert(order["order_id"].as_str().expect("native order ID").to_owned(), order.clone());
    }

    // Count market-term acquisition gaps explicitly across ALL traded tickers:
    let mut all_tickers: BTreeSet<String> = BTreeSet::new();
    for o in orders_by_id.values() {
        all_tickers.insert(o["ticker"].as_str().expect("ticker").to_owned());
    }
    for fs_list in fills_by_order.values() {
        for (_, f) in fs_list {
            all_tickers.insert(f["ticker"].as_str().expect("ticker").to_owned());
        }
    }
    for t in &all_tickers {
        if view.resolved_listing_by_code("kalshi", t).is_none() {
            rep.market_term_gaps += 1;
        }
    }

    let tags = api_tags();

    // Each native fee is a member of its independently completed issuer order assessment.
    // Equal execution timestamps remain unordered. No response order, UUID order or fitted
    // fee permutation substitutes for a native sequence.
    let ledger = view.account("kalshi", account, &codec::num::usd_asset()).expect("original native account");
    for (id, posting) in ledger.postings.iter().filter(|(_, posting)| posting.kind == "fill_fee") {
        match view.check_recorded_fee_assessment(ledger, id, &posting.amount) {
            Ok(assessment) if matches!(assessment.verdict, exact::certificate::Verdict::Established { .. }) => {
                assert!(matches!(assessment.basis, view::FeeAssessmentBasis::IssuerStatement { .. }));
                assert!(matches!(assessment.scope, view::FeeAssessmentScope::OrderTotal));
                assert!(!matches!(view.check_recorded_fee_assessment(ledger, id, &posting.amount.sub(&Q::one())),
                    Ok(changed) if matches!(changed.verdict, exact::certificate::Verdict::Established { .. })),
                    "an original issuer assessment cannot authorize an altered member debit");
                rep.issuer_assessed_fills += 1;
            }
            Ok(_) | Err(_) => rep.fee_equality_mismatches.push(format!("native member {id} lacks its independent issuer assessment")),
        }
        if !matches!(view.check_recorded_fee(ledger, id),
            Ok(exact::certificate::Verdict::Established { .. })) {
            rep.published_fee_mismatches.push(format!("native member {id}: published individual allocation is not established"));
        }
    }
    assert_eq!(rep.issuer_assessed_fills + rep.fee_equality_mismatches.len(), 208);

    // Every original order still exercises the actual source-backed wire bounds. The
    // additional terminal page supplies the ten order identities absent from the old walk.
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
        let action = o["action"].as_str().expect("action");
        let side = o["side"].as_str().expect("side");
        let init_qty = parse_q_val(&o["initial_count_fp"]);
        let yes_px = parse_q_val(&o["yes_price_dollars"]);
        let order_at = utc(o["created_time"].as_str().expect("order created_time"));
        let v2_side = match (action, side) {
            ("buy", "yes") | ("sell", "no") => "bid",
            ("sell", "yes") | ("buy", "no") => "ask",
            _ => panic!("unexpected Kalshi action={action} side={side}"),
        };

        let wire_body = json!({
            "ticker": ticker,
            "side": v2_side,
            "count": o["initial_count_fp"],
            "price": o["yes_price_dollars"],
            "time_in_force": "good_till_canceled",
            "self_trade_prevention_type": "taker_at_cross",
        });
        let (bound_debit, _) = match recompute_wire_order_bounds_at(
            Some(&view),
            "kalshi",
            account,
            "POST",
            "/trade-api/v2/portfolio/events/orders",
            Some(&wire_body),
            &order_at,
        ) {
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

        let terms = view
            .resolve_venue_terms("kalshi", account, ticker, None, &tags, &order_at)
            .expect("terms already resolved by gate");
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

        if let Some(fs_list) = matching_fills {
            for (_, f) in fs_list {
                let fq = parse_q_val(&f["count_fp"]);
                let fpx = parse_q_val(&f["yes_price_dollars"]);
                if !is_whole_multiple(&fq, &terms.least_fill) {
                    rep.fill_grid_failures.push(format!(
                        "order={oid} ticker={ticker} fill_qty={} off view least_fill={}",
                        fmt_q(&fq),
                        fmt_q(&terms.least_fill.to_q())
                    ));
                }
                if !is_whole_multiple(&fpx, &terms.price_tick) {
                    rep.fill_grid_failures.push(format!(
                        "order={oid} ticker={ticker} fill_px={} off view price_tick={}",
                        fmt_q(&fpx),
                        fmt_q(&terms.price_tick.to_q())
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
        let outcome = first["outcome_side"].as_str().expect("outcome_side");
        let order_at = utc(first["created_time"].as_str().expect("created_time"));
        let v2_side = match outcome {
            "yes" => "bid",
            "no" => "ask",
            _ => panic!("unexpected Kalshi outcome_side={outcome}"),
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
            "side": v2_side,
            "count": fmt_q(&total_qty),
            "price": first["yes_price_dollars"],
            "time_in_force": "good_till_canceled",
            "self_trade_prevention_type": "taker_at_cross",
        });
        match recompute_wire_order_bounds_at(
            Some(&view),
            "kalshi",
            account,
            "POST",
            "/trade-api/v2/portfolio/events/orders",
            Some(&wire_body),
            &order_at,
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

fn replay_coinbase_with_terms(coinbase_terms_json: &[u8]) -> VenueReport {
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
    load_venue_terms_into(&mut view, coinbase_terms_json);
    let mut cut: u64 = 1;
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

    let tags = api_tags();

    // 1. Exact fee equality on Coinbase fills strictly from View terms at each fill's actual timestamp
    //    (`2024-12-03T00:17:48Z`, when `coinbase.taker_fee_stablepair_usdt_usd` was in force!):
    for f in &fills {
        let product_id = f["product_id"].as_str().expect("product_id");
        let trade_at = utc(f["trade_time"].as_str().expect("trade_time"));
        let terms = match view.resolve_venue_terms(
            "coinbase",
            "cb-acct",
            product_id,
            None,
            &tags,
            &trade_at,
        ) {
            Ok(t) => t,
            Err(err) => {
                rep.fee_equality_mismatches.push(format!(
                    "fill={}: resolve_venue_terms ({err})",
                    f["entry_id"].as_str().expect("entry_id")
                ));
                continue;
            }
        };
        let quote_notional = parse_q_val(&f["size"]);
        let venue_comm = parse_q_val(&f["commission"]);
        let Opt::Some { value: model_comm } = fill_fee(
            &terms.taker_fee,
            &quote_notional,
            &Q::one(),
            &terms.full_payout,
        ) else {
            rep.fee_equality_mismatches.push("coinbase fill_fee failed".to_owned());
            continue;
        };
        if model_comm != venue_comm {
            rep.fee_equality_mismatches.push(format!(
                "fill={}: view_model={} != venue={}",
                f["entry_id"].as_str().expect("entry_id"),
                fmt_q(&model_comm),
                fmt_q(&venue_comm)
            ));
        }
    }

    // 2. Live custody gate bound at order's exact UTC timestamp (`2024-12-03T00:17:48Z`):
    for o in &orders {
        rep.orders_replayed += 1;
        rep.filled_orders += 1;
        let oid = o["order_id"].as_str().expect("order_id");
        let product_id = o["product_id"].as_str().expect("product_id");
        let order_at = utc(o["created_time"].as_str().expect("created_time"));
        let matching: Vec<&Value> = fills
            .iter()
            .filter(|f| f["order_id"].as_str() == Some(oid))
            .collect();
        rep.fills_covered += matching.len();

        let wire_body = json!({
            "product_id": product_id,
            "side": o["side"],
            "order_configuration": o["order_configuration"],
        });
        let (bound_debit, _) = match recompute_wire_order_bounds_at(
            Some(&view),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&wire_body),
            &order_at,
        ) {
            Ok(pair) => pair,
            Err(err) => {
                rep.gate_errors.push(format!(
                    "order={oid} product={product_id}: live gate refused ({err})"
                ));
                continue;
            }
        };

        let terms = view
            .resolve_venue_terms("coinbase", "cb-acct", product_id, None, &tags, &order_at)
            .expect("coinbase terms");
        let tx_principal = v2_fill_tx_amounts
            .get(oid)
            .expect("v2 advanced_trade_fill postings for order");
        let tx_comm = v2_fill_tx_comms
            .get(oid)
            .expect("v2 advanced_trade_fill commissions for order");
        let venue_cash_out = tx_principal.add(tx_comm);
        let order_total = parse_q_val(&o["total_value_after_fees"]);
        assert!(venue_cash_out == order_total);
        if !is_whole_multiple(&venue_cash_out, &terms.balance_grid) {
            rep.balance_grid_failures.push(format!(
                "order={oid} cash_out={} off balance_grid={}",
                fmt_q(&venue_cash_out),
                fmt_q(&terms.balance_grid.to_q())
            ));
        }
        if gt_q(&venue_cash_out, &bound_debit) {
            rep.cash_bound_failures.push(format!(
                "order={oid} product={product_id}: bound={} < venue_cash_out={}",
                fmt_q(&bound_debit),
                fmt_q(&venue_cash_out)
            ));
        }
    }

    rep
}

fn decode_b64_fixture(input: &str) -> Vec<u8> {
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

fn replay_ibkr_with_terms(ibkr_terms_bytes: &[u8]) -> VenueReport {
    let mut rep = VenueReport {
        venue: "ibkr",
        ..VenueReport::default()
    };
    let doc: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/tws_v228_open_order_whatif.json"))
            .expect("read ibkr whatif fixture"),
    )
    .expect("parse ibkr fixture");
    let raw = decode_b64_fixture(doc["payload_b64"].as_str().expect("payload_b64"));

    // Decode the real captured Paper DUR416015 TWS v228 protobuf frame via our ported grammar!
    let msg = codec::ibkr::decode_v228(&raw).expect("decode ibkr whatIf protobuf");
    let codec::ibkr::TwsMessage::OpenOrder(oo) = msg else {
        panic!("expected OpenOrder in tws_v228_open_order_whatif.json");
    };
    let mut view = View::new();
    load_venue_terms_into(&mut view, ibkr_terms_bytes);
    for (cut, ev) in (1u64..).zip(
        codec::ibkr::decode("ibkr/tws-api", "DUR416015", &raw).expect("fold ibkr whatIf"),
    ) {
        view.apply(cut, mk_stamp(cut), &ev);
    }

    let acct = match oo.order.account.as_deref() {
        Some(a) if !a.is_empty() => a,
        _ => "DUR416015",
    };
    let listing_code = oo
        .contract
        .listing_code()
        .expect("ibkr contract listing_code");
    let wire_body = json!({
        "contract": {
            "con_id": oo.contract.con_id,
            "symbol": oo.contract.symbol,
            "sec_type": oo.contract.sec_type,
            "exchange": oo.contract.exchange,
            "currency": oo.contract.currency,
            "local_symbol": listing_code,
        },
        "action": oo.order.action,
        "order_type": oo.order.order_type,
        "total_quantity": oo.order.total_quantity,
        "limit_price": oo.order.limit_price,
        "tif": oo.order.tif,
        "account": acct,
        "what_if": oo.order.what_if,
    });
    let at = utc(doc["captured_utc"].as_str().expect("captured_utc"));

    rep.orders_replayed += 1;
    let (bound_debit, _bound_loss) = match recompute_wire_order_bounds_at(
        Some(&view),
        "ibkr",
        acct,
        "TWS",
        "PlaceOrder",
        Some(&wire_body),
        &at,
    ) {
        Ok(pair) => pair,
        Err(err) => {
            rep.gate_errors.push(format!(
                "ibkr order={:?} listing={listing_code}: live gate refused ({err})",
                oo.order_id
            ));
            return rep;
        }
    };

    // Compare against IBKR's OWN live whatIfOrder commissionAndFees ($0.10) & net cash delta ($5.10)!
    let venue_comm = parse_q_str(
        oo.order_state
            .commission_and_fees
            .as_deref()
            .expect("whatIf commissionAndFees"),
    );
    let eq_before = parse_q_str(
        oo.order_state
            .equity_with_loan_before
            .as_deref()
            .expect("whatIf equityWithLoanBefore"),
    );
    let eq_after = parse_q_str(
        oo.order_state
            .equity_with_loan_after
            .as_deref()
            .expect("whatIf equityWithLoanAfter"),
    );
    let init_chg = parse_q_str(
        oo.order_state
            .init_margin_change
            .as_deref()
            .expect("whatIf initMarginChange"),
    );
    // Exact AvailableFunds consumed = initMarginChange + (equityWithLoanBefore - equityWithLoanAfter)
    let venue_cash_out = init_chg.add(&eq_before.sub(&eq_after));
    let qty = parse_q_str(oo.order.total_quantity.as_deref().expect("qty"));
    let limit_px = parse_q_str(oo.order.limit_price.as_deref().expect("lmt"));

    let tags = [
        ("order_entry".to_owned(), "api".to_owned()),
        (
            "exchange".to_owned(),
            oo.contract.exchange.clone().expect("exchange"),
        ),
        (
            "sec_type".to_owned(),
            oo.contract.sec_type.clone().expect("sec_type"),
        ),
    ];
    let terms = match view.resolve_venue_terms("ibkr", acct, &listing_code, None, &tags, &at) {
        Ok(t) => t,
        Err(err) => {
            rep.gate_errors
                .push(format!("ibkr resolve_venue_terms failed ({err})"));
            return rep;
        }
    };
    let Opt::Some { value: model_fee } =
        exact::fees::fill_fee(&terms.taker_fee, &qty, &limit_px, &terms.full_payout)
    else {
        rep.fee_equality_mismatches
            .push(format!("ibkr fill_fee returned None for {listing_code}"));
        return rep;
    };
    if model_fee != venue_comm {
        rep.fee_equality_mismatches.push(format!(
            "ibkr {listing_code}: model_fee={} != venue_whatif_comm={}",
            fmt_q(&model_fee),
            fmt_q(&venue_comm)
        ));
    }
    if !is_whole_multiple(&venue_cash_out, &terms.balance_grid) {
        rep.balance_grid_failures.push(format!(
            "ibkr {listing_code}: cash_out={} off balance_grid={}",
            fmt_q(&venue_cash_out),
            fmt_q(&terms.balance_grid.to_q())
        ));
    }
    if bound_debit != venue_cash_out {
        rep.cash_bound_failures.push(format!(
            "ibkr {listing_code}: gate_bound={} != venue_whatif_cash_out={}",
            fmt_q(&bound_debit),
            fmt_q(&venue_cash_out)
        ));
    }
    // Verify ForecastEx buy-only rule (`admits_sell = false`): direct SELL MUST be refused!
    let mut sell_body = wire_body;
    sell_body["action"] = json!("SELL");
    if !matches!(
        recompute_wire_order_bounds_at(
            Some(&view),
            "ibkr",
            acct,
            "TWS",
            "PlaceOrder",
            Some(&sell_body),
            &at,
        ),
        Err("sell_prohibited_by_contract_terms")
    ) {
        rep.gate_errors.push(format!(
            "ibkr {listing_code}: direct SELL on FORECASTX was not refused by admits_sell=false"
        ));
    }
    rep
}

#[test]
fn real_recorded_fills_exact_fee_equality_and_live_gate_replay() {
    let pmus_bytes = fs::read(sources_dir().join("polymarket-us.json")).expect("read pmus terms");
    let kalshi_bytes = fs::read(sources_dir().join("kalshi.json")).expect("read kalshi terms");
    let coinbase_bytes = fs::read(sources_dir().join("coinbase.json")).expect("read cb terms");
    let ibkr_bytes = fs::read(sources_dir().join("ibkr.json")).expect("read ibkr terms");

    let pmus = replay_pmus_with_terms(&pmus_bytes);
    let kalshi = replay_kalshi_with_terms(&kalshi_bytes);
    let coinbase = replay_coinbase_with_terms(&coinbase_bytes);
    let ibkr = replay_ibkr_with_terms(&ibkr_bytes);

    pmus.print_summary();
    kalshi.print_summary();
    coinbase.print_summary();
    ibkr.print_summary();

    let total_orders = pmus.orders_replayed
        + kalshi.orders_replayed
        + coinbase.orders_replayed
        + ibkr.orders_replayed;
    let total_filled =
        pmus.filled_orders + kalshi.filled_orders + coinbase.filled_orders + ibkr.filled_orders;
    let total_fills =
        pmus.fills_covered + kalshi.fills_covered + coinbase.fills_covered + ibkr.fills_covered;
    let total_failures =
        pmus.total_failures() + kalshi.total_failures() + coinbase.total_failures() + ibkr.total_failures();
    let total_undeclared = ibkr.undeclared_origin_refusals;

    println!(
        "=== TOTAL (4 venues) === orders_replayed={total_orders} filled_orders={total_filled} fills_covered={total_fills} kalshi_mkt_gaps={} declared_venue_failures={total_failures} undeclared_ibkr_refusals={total_undeclared}",
        kalshi.market_term_gaps
    );

    assert_eq!(total_orders, 1_230, "must keep all 1,230 orders across 4 venues");
    assert_eq!(pmus.fills_covered, 1_258, "must cover all 1,258 PMUS fills");
    assert_eq!(kalshi.fills_covered, 208, "must cover all 208 Kalshi fills");
    assert_eq!(coinbase.fills_covered, 2, "must cover all 2 Coinbase fills");
    assert_eq!(kalshi.market_term_gaps, 0, "all 122 Kalshi tickers are real venue data");
    assert_eq!(total_undeclared, 0, "all 4 venues (including IBKR) are now declared and replayed");
    assert_eq!(
        total_failures, 0,
        "exact fee/rebate equality & live-gate replay had {total_failures} failures"
    );

    // The original query itself states this market's series. The normal archive importer
    // retains that native parent ancestry; no invented event declaration supplies it.
    let live_kx: Value = serde_json::from_slice(&fs::read(evidence().join(
        "fixtures/kalshi/catalog/rest_market_binary_strike.json")).expect("original public market response"))
        .expect("native market capture");
    let target = live_kx["http_exchange"]["target"].as_str().expect("original request target");
    let (path, query) = target.split_once('?').expect("original scoped market query");
    let params: serde_json::Map<String, Value> = query.split('&').map(|part| {
        let (key, value) = part.split_once('=').expect("original query argument");
        (key.to_owned(), Value::String(value.to_owned()))
    }).collect();
    let body = serde_json::to_string(&live_kx["payload"]).expect("retained native response");
    let manifest = json!({"captured_by":live_kx["source_ref"],"entries":[{
        "file":"rest_market_binary_strike.json","method":live_kx["http_exchange"]["method"],
        "path":path,"params":params,"http_status":live_kx["http_exchange"]["status"],
        "fetched_at_utc":live_kx["captured_utc"],"bytes":body.len()}]});
    let (base, account) = original_kalshi_view();
    let mut folded = intake::Fold::new();
    *folded.view_mut() = base.clone();
    let outcome = folded.take(&tape::record::Envelope { seq: tape::record::Seq(base.cut_u64()),
        stamp: tape::clock::now(), record: tape::record::Record::Frame { stream_id: 0,
            origin:"capture".to_owned(),channel:"archive/entry".to_owned(),account:account.clone(),
            direction:tape::record::Direction::In,kind:200,
            payload:serde_json::to_vec(&json!({"schema":1,"origin":"kalshi","channel":"rest/markets",
                "manifest":serde_json::to_string(&manifest).expect("original query receipt"),
                "entry_index":0,"response":body})).expect("original archive wrapper"),
        } });
    assert!(outcome.decode_error.is_none(), "original public request ancestry refused");
    let check_view = folded.view();
    let at_dec7 = utc(live_kx["captured_utc"].as_str().expect("original market receipt clock"));
    assert!(matches!(
        recompute_wire_order_bounds_at(
            Some(check_view),
            "kalshi",
            account,
            "POST",
            "/trade-api/v2/portfolio/events/orders",
            Some(&json!({
                "ticker": "MISSING-TICKER-NOT-IN-VIEW",
                "side": "bid",
                "count": "1.00",
                "price": "0.5000",
                "time_in_force": "good_till_canceled",
                "self_trade_prevention_type": "taker_at_cross"
            })),
            &at_dec7,
        ),
        Err("missing_listing_terms")
    ));
    let (kx_subcent_bound, _) = recompute_wire_order_bounds_at(
        Some(check_view),
        "kalshi",
        account,
        "POST",
        "/trade-api/v2/portfolio/events/orders",
        Some(&json!({
            "ticker": "KXBTC15M-26DEC071730-30",
            "side": "bid",
            "count": "1.00",
            "price": "0.8300",
            "time_in_force": "good_till_canceled",
            "self_trade_prevention_type": "taker_at_cross"
        })),
        &at_dec7,
    )
    .expect("real tapered_deci_cent Kalshi market bound");
    assert!(!matches!(
        kx_subcent_bound.compare(&parse_q_str("0.8470")),
        Cmp::Less
    ));
}

#[test]
fn gate_endpoint_and_contract_term_mutations_break_and_recover() {
    // Prove live custody gate reads order_endpoints, balance_precision, contract_spec, and
    // taker_fee_account_tier directly from `rows/sources/*.json` via `View`.
    let pmus_raw = fs::read(sources_dir().join("polymarket-us.json")).expect("pmus");
    let kalshi_raw = fs::read(sources_dir().join("kalshi.json")).expect("kalshi");
    let cb_raw = fs::read(sources_dir().join("coinbase.json")).expect("cb");
    let ibkr_raw = fs::read(sources_dir().join("ibkr.json")).expect("ibkr");

    // 1. Mutate `pmus.order_endpoints` (drop `/v1/orders`) -> breaks all 650 PMUS gate checks, then restore.
    let mut pmus_doc: Value = serde_json::from_slice(&pmus_raw).expect("json");
    for t in pmus_doc["terms"].as_array_mut().expect("terms") {
        if t["id"] == "pmus.order_endpoints" {
            t["rule"]["endpoints"] = json!([]);
        }
    }
    let broken_pmus = replay_pmus_with_terms(&serde_json::to_vec(&pmus_doc).expect("enc"));
    assert_eq!(broken_pmus.gate_errors.len(), 650);
    assert_eq!(replay_pmus_with_terms(&pmus_raw).total_failures(), 0);

    // 2. Mutate `kalshi.order_endpoints` (drop `/trade-api/v2/portfolio/events/orders`) -> breaks all 578 Kalshi gate checks, then restore.
    let mut kalshi_doc: Value = serde_json::from_slice(&kalshi_raw).expect("json");
    for t in kalshi_doc["terms"].as_array_mut().expect("terms") {
        if t["id"] == "kalshi.order_endpoints" {
            t["rule"]["endpoints"] = json!([]);
        }
    }
    let broken_k = replay_kalshi_with_terms(&serde_json::to_vec(&kalshi_doc).expect("enc"));
    assert_eq!(broken_k.gate_errors.len(), 578);
    assert_eq!(replay_kalshi_with_terms(&kalshi_raw).total_failures(), 0);

    // 3. Mutate `kalshi.contract_spec` (`is_binary: true -> false`) -> breaks Kalshi gate sells/bounds, then restore.
    let mut kalshi_nonbin: Value = serde_json::from_slice(&kalshi_raw).expect("json");
    for t in kalshi_nonbin["terms"].as_array_mut().expect("terms") {
        if t["id"] == "kalshi.contract_spec" {
            t["rule"]["is_binary"] = json!(false);
            t["rule"]["contract_size"] = json!("1");
        }
    }
    let broken_k_bin = replay_kalshi_with_terms(&serde_json::to_vec(&kalshi_nonbin).expect("enc"));
    assert!(
        !broken_k_bin.gate_errors.is_empty(),
        "mutating kalshi.contract_spec.is_binary must break Kalshi gate bounds"
    );
    assert_eq!(replay_kalshi_with_terms(&kalshi_raw).total_failures(), 0);

    // 4. Mutate `coinbase.order_endpoints` (drop `/api/v3/brokerage/orders`) -> breaks Coinbase gate check, then restore.
    let mut cb_ep: Value = serde_json::from_slice(&cb_raw).expect("json");
    for t in cb_ep["terms"].as_array_mut().expect("terms") {
        if t["id"] == "coinbase.order_endpoints" {
            t["rule"]["endpoints"] = json!([]);
        }
    }
    let broken_cb_ep = replay_coinbase_with_terms(&serde_json::to_vec(&cb_ep).expect("enc"));
    assert_eq!(broken_cb_ep.gate_errors.len(), 1);
    assert_eq!(replay_coinbase_with_terms(&cb_raw).total_failures(), 0);

    // 4b. Mutate `ibkr.order_endpoints` & `ibkr.forecastex_taker_fee` -> breaks IBKR gate & equality, then restore.
    let mut ibkr_ep: Value = serde_json::from_slice(&ibkr_raw).expect("json");
    for t in ibkr_ep["terms"].as_array_mut().expect("terms") {
        if t["id"] == "ibkr.order_endpoints" {
            t["rule"]["endpoints"] = json!([]);
        }
    }
    let broken_ibkr_ep = replay_ibkr_with_terms(&serde_json::to_vec(&ibkr_ep).expect("enc"));
    assert_eq!(broken_ibkr_ep.gate_errors.len(), 1);
    let mut ibkr_fee: Value = serde_json::from_slice(&ibkr_raw).expect("json");
    for t in ibkr_fee["terms"].as_array_mut().expect("terms") {
        if t["id"] == "ibkr.forecastex_taker_fee" {
            t["rule"]["rate"]["value"] = json!("0.02");
        }
    }
    let broken_ibkr_fee = replay_ibkr_with_terms(&serde_json::to_vec(&ibkr_fee).expect("enc"));
    assert_eq!(broken_ibkr_fee.fee_equality_mismatches.len(), 1);
    assert_eq!(broken_ibkr_fee.cash_bound_failures.len(), 1);
    assert_eq!(replay_ibkr_with_terms(&ibkr_raw).total_failures(), 0);

    // Current-point fee inputs are observed only at their original receipt cut. This is an
    // exact conditional funding calculation, not a future fee ceiling or funded-order admission.
    let original_summary: Value = serde_json::from_slice(&fs::read(evidence().join(
        "fixtures/coinbase/account/rest_transaction_summary.json")).expect("original account-rate response"))
        .expect("native rate snapshot");
    let at = utc(original_summary["captured_utc"].as_str().expect("original observation time"));
    let at_stamp = |at: &UtcInstant| -> Stamp {
        let wall_ns = match at.ticks_ns() {
            exact::num::Int::Of { sign: Sign::Pos, mag } => match mag.as_mag() {
                Mag::Small { value } => *value, Mag::Wide { .. } => panic!("capture clock exceeds u64"),
            },
            exact::num::Int::Zero => 0,
            exact::num::Int::Of { sign: Sign::Neg, .. } => panic!("capture predates tape epoch"),
        };
        Stamp { wall_ns, monotonic_ns: 0 }
    };
    let mut contracts = Vec::new();
    for name in ["rest_product_spot.json", "rest_product_cde_future.json"] {
        contracts.push(serde_json::from_slice::<Value>(&fs::read(evidence().join("fixtures/coinbase").join(name))
            .expect("original native contract response")).expect("native contract capture"));
    }
    let observation_cut = 3;
    let make_cb_view = |terms_bytes: &[u8]| -> View {
        let mut view = View::new();
        load_venue_terms_into(&mut view, terms_bytes);
        for (index, contract) in contracts.iter().enumerate() {
            let cut = u64::try_from(index + 1).expect("native capture cut");
            for event in codec::decode_frame("coinbase", "rest/product", "", 1,
                &serde_json::to_vec(&contract["payload"]).expect("original contract"))
                .expect("native product grammar") {
                view.apply(cut, at_stamp(&utc(contract["captured_utc"].as_str().expect("contract observation"))), &event);
            }
        }
        for event in codec::decode_frame("coinbase", "rest/transaction_summary", "cb-acct", 1,
            &serde_json::to_vec(&original_summary["payload"]).expect("original rate response"))
            .expect("native rate grammar") {
            view.apply(observation_cut, at_stamp(&at), &event);
        }
        view
    };
    let point_bound = |view: &View, body: &Value| -> Opt<exact::funding::OrderBounds> {
        let decoded = codec::order_wire::decode_order_wire("coinbase", body, view).expect("native candidate grammar");
        let terms = view.resolve_venue_terms_query("coinbase", "cb-acct", &decoded.listing_code, None,
            &decoded.tags, view::terms::TermParameterQuery::Observed { at: &at, cut: observation_cut })
            .expect("original observed parameters");
        let codec::order_wire::OrderQtyWire::ContractsAtLimit { qty, limit_price, max_fill_price } = decoded.qty else {
            panic!("these controls use native base-unit limit quantities");
        };
        let Q::Of { sign: Sign::Pos, size } = &terms.contract_size else { panic!("positive native contract size"); };
        let max_fill = match max_fill_price { Some(value) => Opt::Some { value }, None => Opt::None };
        exact::funding::linear_order_bounds(decoded.side, &qty.mul(&terms.contract_size),
            &terms.least_fill.times(size), &limit_price, &max_fill,
            terms.short_unbounded && matches!(decoded.side, exact::schema::Side::Sell), &Opt::None,
            std::slice::from_ref(&terms.taker_fee), &terms.balance_grid)
    };
    // One unit is a counterfactual order quantity. Its contract and price are the retained
    // native product fields; these calculations do not claim contemporaneous executable depth.
    let btc_price = parse_q_val(&contracts[0]["payload"]["price"]);
    let future_price = parse_q_val(&contracts[1]["payload"]["price"]);
    let btc_order = json!({"product_id":contracts[0]["payload"]["product_id"],"side":"BUY",
        "order_configuration":{"limit_limit_gtc":{"base_size":"1","limit_price":contracts[0]["payload"]["price"]}}});
    let cde_short = json!({"product_id":contracts[1]["payload"]["product_id"],"side":"SELL",
        "max_fill_price":fmt_q(&future_price.mul(&Q::from_u64(2))),
        "order_configuration":{"limit_limit_gtc":{"base_size":"1","limit_price":contracts[1]["payload"]["price"]}}});
    let base_view = make_cb_view(&cb_raw);
    let Opt::Some { value: base_btc } = point_bound(&base_view, &btc_order) else { panic!("native conditional buy bound"); };
    assert!(gt_q(&base_btc.worst_debit, &btc_price));
    assert!(matches!(point_bound(&base_view, &cde_short), Opt::None));
    assert!(base_view.resolve_venue_terms("coinbase", "cb-acct", "BTC-USD", None, &api_tags(), &at).is_err(),
        "an observed current rate cannot become an issuer effective-date interval");

    let mut changed_rate: Value = serde_json::from_slice(&cb_raw).expect("source declarations");
    for term in changed_rate["terms"].as_array_mut().expect("terms") {
        if term["id"] == "coinbase.taker_fee_account_tier" {
            term["rule"]["rate"] = json!({"source":"const","value":"0.02"});
        }
    }
    let Opt::Some { value: increased_fee } = point_bound(&make_cb_view(&serde_json::to_vec(&changed_rate).expect("changed source")), &btc_order)
        else { panic!("changed conditional fee bound"); };
    assert!(gt_q(&increased_fee.worst_debit, &base_btc.worst_debit));
    let mut changed_size: Value = serde_json::from_slice(&cb_raw).expect("source declarations");
    for term in changed_size["terms"].as_array_mut().expect("terms") {
        if term["id"] == "coinbase.contract_spec_spot" { term["rule"]["contract_size"] = json!("2"); }
    }
    let Opt::Some { value: increased_size } = point_bound(&make_cb_view(&serde_json::to_vec(&changed_size).expect("changed source")), &btc_order)
        else { panic!("changed native contract-size bound"); };
    assert!(gt_q(&increased_size.worst_debit, &base_btc.worst_debit));
    let mut changed_liability: Value = serde_json::from_slice(&cb_raw).expect("source declarations");
    for term in changed_liability["terms"].as_array_mut().expect("terms") {
        if term["id"] == "coinbase.contract_spec_future" { term["rule"]["short_unbounded"] = json!(false); }
    }
    assert!(matches!(point_bound(&make_cb_view(&serde_json::to_vec(&changed_liability).expect("changed source")), &cde_short),
        Opt::Some { .. }));
    assert!(matches!(point_bound(&make_cb_view(&cb_raw), &btc_order), Opt::Some { value } if value == base_btc));

}
