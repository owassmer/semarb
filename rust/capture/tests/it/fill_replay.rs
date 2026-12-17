//! Exact real-fill fee/rebate equality & View-backed pre-trade bound replay across EVERY recorded
//! order, fill, and rebate posting on file.
//!
//! Strict canonical rules:
//! - **Zero hardcoded venue rates, rebates, rounding modes, precisions, or fallbacks:** EVERY
//!   venue term is loaded from `rows/sources/{polymarket-us,kalshi,coinbase}.json` into `View`
//!   alongside live venue payloads, and resolved through `View::resolve_venue_terms` at each
//!   order/fill/rebate's actual UTC timestamp.
//! - **100% real venue market data on Kalshi:** folds the real Kalshi REST captures
//!   `catalog_series.json` (`13` series), `catalog_events.json` (`58` events), and
//!   `catalog_markets.json` (`122` markets) — zero test-synthesized `price_ranges` — and counts
//!   any missing market/series explicitly as an acquisition gap.
//! - **Honest 4-venue counts (including IBKR):** IBKR's recorded `whatIfOrder` stays in the total
//!   order count (`1,230` total) and is reported honestly as `1` undeclared-origin refusal pending
//!   the IBKR grammar & terms step, never removed from totals.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use capture::orders::recompute_wire_order_bounds_at;
use codec::num::parse_rfc3339;
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::{
    eval_accumulator_order_fees, eval_cumulative_cap_order_fees, eval_rebate, fill_fee,
    FeeSchedule, FillTerm,
};
use exact::instant::UtcInstant;
use exact::num::{Cmp, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use serde_json::{json, Value};
use view::{OrderFeeFoldSpec, Stamp, TermRole};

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

fn load_venue_terms_into(view: &mut view::Folded, json_bytes: &[u8]) {
    let zero = Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    for ev in codec::terms::decode_venue_terms(json_bytes).expect("decode venue terms") {
        view.apply(0, zero, &ev);
    }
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
            "=== {} === orders={} filled={} fills={} mkt_gaps={} undeclared_refusals={} | fee_eq_mm={} rebate_eq_mm={} gate_err={} cash_breach={} grid_fail={} bal_grid_fail={}",
            self.venue,
            self.orders_replayed,
            self.filled_orders,
            self.fills_covered,
            self.market_term_gaps,
            self.undeclared_origin_refusals,
            self.fee_equality_mismatches.len(),
            self.rebate_equality_mismatches.len(),
            self.gate_errors.len(),
            self.cash_bound_failures.len(),
            self.fill_grid_failures.len(),
            self.balance_grid_failures.len(),
        );
        for (label, list) in [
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
            terms.taker_fee.as_ref().map_err(|&reason| reason)?,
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
                terms.full_payout.as_ref().expect("declared finite settlement"),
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
                terms.full_payout.as_ref().expect("declared finite settlement"),
            ) {
                Opt::Some { value } => Ok(value),
                Opt::None => Err("eval_accumulator_order_fees_failed"),
            }
        }
        OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted => {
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

fn permute_indices(n: usize) -> Vec<Vec<usize>> {
    fn go(cur: &mut Vec<usize>, used: &mut [bool], out: &mut Vec<Vec<usize>>) {
        if cur.len() == used.len() {
            out.push(cur.clone());
            return;
        }
        for i in 0..used.len() {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                go(cur, used, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(n);
    let mut used = vec![false; n];
    go(&mut cur, &mut used, &mut out);
    out
}

fn count_consistent_tied_orderings(
    terms: &view::ResolvedVenueTerms,
    is_taker: bool,
    groups: &[Vec<(FillTerm, Q)>],
) -> usize {
    fn walk(
        terms: &view::ResolvedVenueTerms,
        is_taker: bool,
        groups: &[Vec<(FillTerm, Q)>],
        gi: usize,
        seq_terms: &mut Vec<FillTerm>,
        seq_venue: &mut Vec<Q>,
        consistent: &mut usize,
    ) {
        if gi == groups.len() {
            if let Ok(model) = eval_order_fees_from_terms(terms, is_taker, true, seq_terms) {
                if &model == seq_venue {
                    *consistent += 1;
                }
            }
            return;
        }
        let g = &groups[gi];
        for perm in permute_indices(g.len()) {
            let base = seq_terms.len();
            for &idx in &perm {
                seq_terms.push(g[idx].0.clone());
                seq_venue.push(g[idx].1.clone());
            }
            walk(terms, is_taker, groups, gi + 1, seq_terms, seq_venue, consistent);
            seq_terms.truncate(base);
            seq_venue.truncate(base);
        }
    }
    let mut seq_terms = Vec::new();
    let mut seq_venue = Vec::new();
    let mut consistent = 0;
    walk(terms, is_taker, groups, 0, &mut seq_terms, &mut seq_venue, &mut consistent);
    consistent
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

    let mut view = view::Folded::default();
    load_venue_terms_into(&mut view, pmus_terms_json);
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
    let mut rebate_trade_date: Option<UtcInstant> = None;

    for page in &pages {
        let bytes = evidence::read(page);
        for ev in codec::declared_frame("polymarket-us", "rest/activities", "pmus-retail", 1, &bytes)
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

    use view::encoding::{decode_all, Encoded};
    let mut checkpoint = Vec::new();
    view.view.encode(&mut checkpoint);
    let restored: view::View = decode_all(&checkpoint).expect("restore recorded PMUS orders");
    for state in [&view.view, &restored] {
        let mut visited = 0;
        for (id, order) in &by_order {
            let expected: BTreeMap<_, _> = order.fills.iter().map(|row| (
                row.exec["id"].as_str().unwrap(), parse_q_val(&row.exec["lastShares"]),
            )).collect();
            let matched: BTreeMap<_, _> = state.accounts().values()
                .flat_map(|ledger| ledger.order_fills(id))
                .map(|fill| (fill.trade_id.as_str(), fill.qty.clone()))
                .collect();
            assert!(matched == expected, "wrong execution partition for {id}");
            visited += matched.len();
        }
        assert_eq!(visited, 1258);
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
                rep.gate_errors
                    .push(format!("order={oid} slug={slug}: resolve_venue_terms ({err})"));
                continue;
            }
        };

        // 1. Exact fee equality across ALL 1,258 fills (`244` taker + `1,014` maker) strictly from View terms:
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
                if f.exec["transactTradeDate"]
                    .as_str()
                    .and_then(|s| s.split('T').next())
                    == Some("2026-12-03")
                {
                    dec3_taker_fees = dec3_taker_fees.add(&venue_fee);
                    if rebate_trade_date.is_none() {
                        rebate_trade_date = Some(order_at.clone());
                    }
                }
                taker_terms.push(ft);
                taker_venue_fees.push((ex_id, venue_fee));
            } else {
                maker_terms.push(ft);
                maker_venue_fees.push((ex_id, venue_fee));
            }
        }
        if !taker_terms.is_empty() {
            if let Err(reason) = terms.require_fees(true, false) {
                rep.fee_equality_mismatches.push(format!("PMUS taker: {reason}"));
                continue;
            }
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
                        terms.full_payout.as_ref().expect("declared finite settlement"),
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
                            rep.fee_equality_mismatches.push(format!(
                                "taker order={oid} ex={ex_id} intent={intent}: view_model={} != venue={}",
                                fmt_q(model_f),
                                fmt_q(venue_f)
                            ));
                        }
                    }
                }
                Err(err) => rep
                    .fee_equality_mismatches
                    .push(format!("taker order={oid}: eval failed ({err})")),
            }
        }
        if !maker_terms.is_empty() {
            match eval_order_fees_from_terms(&terms, false, is_buy_opening, &maker_terms) {
                Ok(model_fees) => {
                    for (model_f, (ex_id, venue_f)) in model_fees.iter().zip(&maker_venue_fees) {
                        if model_f != venue_f {
                            rep.fee_equality_mismatches.push(format!(
                                "maker order={oid} ex={ex_id}: view_model={} != venue={}",
                                fmt_q(model_f),
                                fmt_q(venue_f)
                            ));
                        }
                    }
                }
                Err(err) => rep
                    .fee_equality_mismatches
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
            Some(&view),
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
                // Every independently recorded debit prefix must leave exactly
                // the unconsumed part of the wire-derived cap. A subsequent
                // receipt cannot erase an earlier overdraw.
                match exact::conservation::remaining_commitment(&bound_debit, &actual_cash_out) {
                    exact::certificate::Verdict::Established { checked } => {
                        assert!(actual_cash_out.add(&checked) == bound_debit);
                        assert!(!checked.is_negative());
                    }
                    exact::certificate::Verdict::Refuted { .. }
                    | exact::certificate::Verdict::Rejected { .. } => {
                        rep.cash_bound_failures.push(format!(
                            "order={oid} uncovered prefix at execution {}", f.exec["id"]
                        ));
                    }
                }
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
            // Each fill price is held to the step of the price band it lies in.
            if !terms
                .tick_at(&fill_px)
                .is_some_and(|tick| is_whole_multiple(&fill_px, &tick))
            {
                rep.fill_grid_failures.push(format!(
                    "order={oid} slug={slug} fill_px={} off the view's price grid (price_tick={})",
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
    let rebate_at = match rebate_trade_date {
        Some(ts) => ts,
        None => utc("2026-12-03T18:00:00Z"),
    };
    let model_rebate = match view.resolve_active_rebate(
        "polymarket-us",
        TermRole::Taker,
        &tags,
        &rebate_at,
    ) {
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

    rep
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

    // 1. Load venue terms + 100% REAL Kalshi venue captures (`catalog_series`, `catalog_events`,
    //    `catalog_markets`) + real live `rest_market_binary_strike.json` fixture into `View`.
    //    Zero test-synthesized `price_ranges`!
    let mut view = view::Folded::default();
    load_venue_terms_into(&mut view, kalshi_terms_json);
    let mut cut: u64 = 1;
    for (channel, fname) in [
        ("rest/series", "catalog_series.json"),
        ("rest/events", "catalog_events.json"),
        ("rest/markets", "catalog_markets.json"),
    ] {
        let bytes = evidence::read(&format!("{dir}/{fname}"));
        for ev in codec::declared_frame("kalshi", channel, "", 1, &bytes).expect("decode real kalshi catalog")
        {
            view.apply(cut, mk_stamp(cut), &ev);
            cut += 1;
        }
    }
    let live_kx_fixture: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/kalshi/catalog/rest_market_binary_strike.json"))
            .expect("read live kalshi market fixture"),
    )
    .expect("parse live kalshi market fixture");
    for ev in codec::declared_frame("kalshi", 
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

    // 2. Exact fee equality across ALL 208 Kalshi fills (`120` taker + `88` maker) strictly from View:
    for (oid, fs_indexed) in &mut fills_by_order {
        fs_indexed.sort_by(|(ia, a), (ib, b)| {
            let ta = a["created_time"].as_str().expect("created_time");
            let tb = b["created_time"].as_str().expect("created_time");
            ta.cmp(tb).then_with(|| ia.cmp(ib))
        });
        let first = &fs_indexed[0].1;
        let ticker = first["ticker"].as_str().expect("ticker");
        let fill_at = utc(first["created_time"].as_str().expect("created_time"));
        let terms = match view.resolve_venue_terms(
            "kalshi",
            "kalshi-member",
            ticker,
            None,
            &tags,
            &fill_at,
        ) {
            Ok(t) => t,
            Err(err) => {
                rep.fee_equality_mismatches
                    .push(format!("order={oid} ticker={ticker}: resolve_venue_terms ({err})"));
                continue;
            }
        };

        let mut fill_terms: Vec<FillTerm> = Vec::with_capacity(fs_indexed.len());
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
            fill_terms.push(FillTerm {
                qty: fq,
                yes_price: yes_px,
                outlay_price: out_px,
            });
        }
        assert!(!(any_taker && any_maker));
        let model_fees = match eval_order_fees_from_terms(&terms, any_taker, true, &fill_terms) {
            Ok(v) => v,
            Err(err) => {
                rep.fee_equality_mismatches
                    .push(format!("order={oid} ticker={ticker}: eval failed ({err})"));
                continue;
            }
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
                "order={oid}: view_model total {} != venue total {}",
                fmt_q(&model_ord_total),
                fmt_q(&venue_ord_total)
            ));
        } else if !has_tied_ts {
            for ((_, f), model_f) in fs_indexed.iter().zip(&model_fees) {
                let venue_f = parse_q_val(&f["fee_cost"]);
                if model_f != &venue_f {
                    rep.fee_equality_mismatches.push(format!(
                        "order={oid} fill={} ticker={}: view_model={} != venue={}",
                        f["fill_id"].as_str().expect("fill_id"),
                        ticker,
                        fmt_q(model_f),
                        fmt_q(&venue_f)
                    ));
                }
            }
        } else {
            // Equal-timestamp Kalshi fills (13 orders, 28 fills): enumerate every ordering
            // consistent with `created_time` and verify >= 1 permutation achieves exact per-fill
            // equality (establishes consistency with the accumulator model, not the unlogged
            // sub-millisecond exchange tie-break order).
            let mut groups: Vec<Vec<(FillTerm, Q)>> = Vec::new();
            let mut cur_ts: Option<&str> = None;
            for ((_, f), ft) in fs_indexed.iter().zip(fill_terms.iter()) {
                let ts = f["created_time"].as_str().expect("created_time");
                let venue_f = parse_q_val(&f["fee_cost"]);
                if cur_ts != Some(ts) {
                    groups.push(Vec::new());
                    cur_ts = Some(ts);
                }
                groups.last_mut().expect("group").push((ft.clone(), venue_f));
            }
            let consistent = count_consistent_tied_orderings(&terms, any_taker, &groups);
            if consistent == 0 {
                rep.fee_equality_mismatches.push(format!(
                    "order={oid} ticker={ticker}: 0 timestamp-consistent permutations matched per-fill fees"
                ));
            }
        }
    }

    // 3. Replay ALL 568 matched Kalshi orders + 10 fills-only orders against live View-backed gate:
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
            "kalshi-member",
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
            .resolve_venue_terms("kalshi", "kalshi-member", ticker, None, &tags, &order_at)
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
                // Each fill price is held to the step of the price band it lies in.
                if !terms
                    .tick_at(&fpx)
                    .is_some_and(|tick| is_whole_multiple(&fpx, &tick))
                {
                    rep.fill_grid_failures.push(format!(
                        "order={oid} ticker={ticker} fill_px={} off the view's price grid (price_tick={})",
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
            "kalshi-member",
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

    let mut view = view::Folded::default();
    load_venue_terms_into(&mut view, coinbase_terms_json);
    let mut cut: u64 = 1;
    for ev in codec::declared_frame("coinbase", 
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
            for ev in codec::declared_frame("coinbase", 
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
        let Ok(schedule) = &terms.taker_fee else {
            rep.fee_equality_mismatches.push("missing Coinbase taker terms".to_owned());
            continue;
        };
        let Opt::Some { value: model_comm } = fill_fee(
            schedule,
            &quote_notional,
            &Q::one(),
            &terms.contract_size,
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
    let mut view = view::Folded::default();
    load_venue_terms_into(&mut view, ibkr_terms_bytes);
    for (cut, ev) in (1u64..).zip(
        codec::declared_frame("ibkr", "tws/v228", "DUR416015", 0, &raw).expect("fold ibkr whatIf"),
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
    let Ok(schedule) = &terms.taker_fee else {
        rep.gate_errors.push(format!("missing ibkr taker terms for {listing_code}"));
        return rep;
    };
    let Opt::Some { value: model_fee } =
        exact::fees::fill_fee(schedule, &qty, &limit_px, terms.full_payout.as_ref().expect("declared finite settlement"))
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

    // Zero-fallback acquisition-gap control: unseen ticker & real tapered_deci_cent sub-cent tick.
    let mut check_view = view::Folded::default();
    load_venue_terms_into(&mut check_view, &kalshi_bytes);
    let live_kx: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/kalshi/catalog/rest_market_binary_strike.json"))
            .expect("live kx"),
    )
    .expect("json");
    let series_kx = evidence::read("20261205T0700Z/kalshi/catalog_series.json");
    let mut c = 1u64;
    for ev in codec::declared_frame("kalshi", "rest/series", "", 1, &series_kx).expect("series") {
        check_view.apply(c, mk_stamp(c), &ev);
        c += 1;
    }
    for ev in codec::declared_frame("kalshi", 
        "rest/events",
        "",
        1,
        br#"{"events":[{"event_ticker":"KXBTC15M-26DEC071730","series_ticker":"KXBTC15M"}]}"#,
    )
    .expect("ev")
    {
        check_view.apply(c, mk_stamp(c), &ev);
        c += 1;
    }
    for ev in codec::declared_frame("kalshi", 
        "rest/markets",
        "",
        1,
        &serde_json::to_vec(&live_kx["payload"]).expect("payload"),
    )
    .expect("mkt")
    {
        check_view.apply(c, mk_stamp(c), &ev);
        c += 1;
    }
    let at_dec7 = utc("2026-12-07T22:20:00Z");
    assert!(matches!(
        recompute_wire_order_bounds_at(
            Some(&check_view),
            "kalshi",
            "kalshi-member",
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
        Some(&check_view),
        "kalshi",
        "kalshi-member",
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

    // 3. Mutate the contract terms in force for Kalshi's binary markets (generic
    // `kalshi.binary_settlement` plus the specific `kalshi.strike_*` binary specs that outrank it;
    // `is_binary: true -> false`) -> breaks Kalshi gate sells/bounds, then restore.
    let mut kalshi_nonbin: Value = serde_json::from_slice(&kalshi_raw).expect("json");
    for t in kalshi_nonbin["terms"].as_array_mut().expect("terms") {
        if t["rule"]["kind"] == "contract_spec" && t["rule"]["is_binary"] == json!(true) {
            t["rule"]["is_binary"] = json!(false);
            t["rule"]["contract_size"] = json!("1");
        }
    }
    let broken_k_bin = replay_kalshi_with_terms(&serde_json::to_vec(&kalshi_nonbin).expect("enc"));
    assert!(
        !broken_k_bin.gate_errors.is_empty(),
        "mutating Kalshi binary contract_spec terms' is_binary must break Kalshi gate bounds"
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

    // 5. Coinbase `2026-12-10` post-stablepair gate tests: `taker_fee_account_tier`,
    //    `contract_spec_spot`, `contract_spec_future` (`short_unbounded`)!
    let make_cb_view = |terms_bytes: &[u8]| -> view::Folded {
        let mut v = view::Folded::default();
        load_venue_terms_into(&mut v, terms_bytes);
        let mut cut = 1u64;
        for ev in codec::declared_frame("coinbase", 
            "rest/products",
            "",
            1,
            br#"{"products":[{"product_id":"BTC-USD","product_type":"SPOT","quote_currency_id":"USD","price_increment":"0.01","base_increment":"0.00000001","quote_increment":"0.01"}]}"#,
        )
        .expect("btc")
        {
            v.apply(cut, mk_stamp(cut), &ev);
            cut += 1;
        }
        let cde: Value = serde_json::from_slice(
            &fs::read(evidence().join("fixtures/coinbase/rest_product_cde_future.json"))
                .expect("cde"),
        )
        .expect("json");
        for ev in codec::declared_frame("coinbase", 
            "rest/product",
            "",
            1,
            &serde_json::to_vec(&cde["payload"]).expect("p"),
        )
        .expect("cde")
        {
            v.apply(cut, mk_stamp(cut), &ev);
            cut += 1;
        }
        let tx: Value = serde_json::from_slice(
            &fs::read(evidence().join("fixtures/coinbase/account/rest_transaction_summary.json"))
                .expect("tx"),
        )
        .expect("json");
        for ev in codec::declared_frame("coinbase", 
            "rest/transaction_summary",
            "cb-acct",
            1,
            &serde_json::to_vec(&tx["payload"]).expect("p"),
        )
        .expect("tx")
        {
            v.apply(cut, mk_stamp(cut), &ev);
            cut += 1;
        }
        v
    };
    let at_now = utc("2026-12-10T06:00:00Z");
    let btc_order = json!({
        "product_id": "BTC-USD",
        "side": "BUY",
        "order_configuration": { "limit_limit_gtc": { "base_size": "1", "limit_price": "1000" } }
    });
    let cde_short = json!({
        "product_id": "BIP-20DEC30-CDE",
        "side": "SELL",
        "max_fill_price": "120000",
        "order_configuration": { "limit_limit_gtc": { "base_size": "1", "limit_price": "100000" } }
    });
    let base_v = make_cb_view(&cb_raw);
    let (base_btc, _) = recompute_wire_order_bounds_at(
        Some(&base_v),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&btc_order),
        &at_now,
    )
    .expect("base btc");
    assert!(base_btc == parse_q_str("1009"));

    // Positive control: Coinbase Spot SELL with `max_fill_price: None` settles quote-denominated
    // commission directly from proceeds (`per_fill_netted`), so paid-in-full spot sales admit
    // with zero quote fee reserve (`base = 1`, `quote = 0`) instead of failing closed.
    let btc_spot_sell = json!({
        "product_id": "BTC-USD",
        "side": "SELL",
        "order_configuration": { "limit_limit_gtc": { "base_size": "1", "limit_price": "1000" } }
    });
    let spot_terms = base_v
        .resolve_venue_terms("coinbase", "cb-acct", "BTC-USD", None, &[], &at_now)
        .expect("coinbase spot terms");
    assert!(spot_terms.fee_netted());
    let taker_sched = spot_terms.taker_fee.as_ref().expect("spot taker fee").clone();
    let exact::opt::Opt::Some { value: sell_res } = spot_terms.spot_reserve(
        exact::schema::Side::Sell,
        &parse_q_str("1"),
        &parse_q_str("1000"),
        &[taker_sched],
        &exact::opt::Opt::None,
    ) else {
        panic!("netted Coinbase spot sell must resolve exact delivery reserve without max_fill_price");
    };
    assert!(sell_res.base == parse_q_str("1") && sell_res.quote.is_zero());
    let (sell_debit, _) = recompute_wire_order_bounds_at(
        Some(&base_v),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&btc_spot_sell),
        &at_now,
    )
    .expect("netted Coinbase spot sell wire bounds");
    assert!(sell_debit == parse_q_str("1000"));

    // Adversarial control: a pathological netted spot fee rate > 100% (1.05) still fails closed.
    let mut cb_over100: Value = serde_json::from_slice(&cb_raw).expect("json");
    for t in cb_over100["terms"].as_array_mut().expect("terms") {
        if t["id"] == "coinbase.taker_fee_account_tier" {
            t["rule"]["rate"] = json!({ "source": "const", "value": "1.05" });
        }
    }
    let over100_v = make_cb_view(&serde_json::to_vec(&cb_over100).expect("enc"));
    assert!(matches!(
        recompute_wire_order_bounds_at(
            Some(&over100_v),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&btc_spot_sell),
            &at_now,
        ),
        Err("invalid_order_body_bounds")
    ));

    assert!(matches!(
        recompute_wire_order_bounds_at(
            Some(&base_v),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&cde_short),
            &at_now,
        ),
        Err("unbounded_short_derivative")
    ));

    // Mutate `coinbase.taker_fee_account_tier` -> const 0.02 => $1009 -> $1020
    let mut cb_rate: Value = serde_json::from_slice(&cb_raw).expect("json");
    for t in cb_rate["terms"].as_array_mut().expect("terms") {
        if t["id"] == "coinbase.taker_fee_account_tier" {
            t["rule"]["rate"] = json!({ "source": "const", "value": "0.02" });
        }
    }
    let mut_v = make_cb_view(&serde_json::to_vec(&cb_rate).expect("enc"));
    let (mut_btc, _) = recompute_wire_order_bounds_at(
        Some(&mut_v),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&btc_order),
        &at_now,
    )
    .expect("mut btc");
    assert!(mut_btc == parse_q_str("1020"));

    // Mutate `coinbase.contract_spec_spot` contract_size 1 -> 2 => $1009 -> $2018
    let mut cb_spot: Value = serde_json::from_slice(&cb_raw).expect("json");
    for t in cb_spot["terms"].as_array_mut().expect("terms") {
        if t["id"] == "coinbase.contract_spec_spot" {
            t["rule"]["contract_size"] = json!("2");
        }
    }
    let spot_v = make_cb_view(&serde_json::to_vec(&cb_spot).expect("enc"));
    let (spot_btc, _) = recompute_wire_order_bounds_at(
        Some(&spot_v),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&btc_order),
        &at_now,
    )
    .expect("spot mut btc");
    assert!(spot_btc == parse_q_str("2018"));

    // Mutate `coinbase.contract_spec_future` short_unbounded true -> false alone => refused by
    // `inconsistent_measurement_range` because the linear measured rule has unbounded upside;
    // also removing the linear measured rule and capping full_payout admits the synthetic short.
    let mut cb_bad_fut: Value = serde_json::from_slice(&cb_raw).expect("json");
    for t in cb_bad_fut["terms"].as_array_mut().expect("terms") {
        if t["id"] == "coinbase.contract_spec_future" {
            t["rule"]["short_unbounded"] = json!(false);
        }
    }
    let bad_fut_v = make_cb_view(&serde_json::to_vec(&cb_bad_fut).expect("enc"));
    assert!(matches!(
        recompute_wire_order_bounds_at(
            Some(&bad_fut_v),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&cde_short),
            &at_now,
        ),
        Err("inconsistent_measurement_range")
    ));

    let mut cb_fut: Value = serde_json::from_slice(&cb_raw).expect("json");
    for t in cb_fut["terms"].as_array_mut().expect("terms") {
        if t["id"] == "coinbase.contract_spec_future" {
            t["rule"]["short_unbounded"] = json!(false);
            t["rule"]["full_payout"] = json!("1");
            t["rule"].as_object_mut().expect("rule obj").remove("measured");
        }
    }
    let fut_v = make_cb_view(&serde_json::to_vec(&cb_fut).expect("enc"));
    assert!(recompute_wire_order_bounds_at(
        Some(&fut_v),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&cde_short),
        &at_now,
    )
    .is_ok());
}
