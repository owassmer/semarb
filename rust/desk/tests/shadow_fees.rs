//! Whole-order control on pinned PMUS activity receipts. This compares declared
//! rounding laws; a better empirical fit is not a governing term.
use exact::decimal::{read, Exponents};
use exact::fees::{eval_cumulative_cap_order_fees, raw_quadratic_fee, FillTerm};
use exact::num::{Cmp, Q};
use exact::opt::Opt;
use intake::Fold;
use proposer::q_to_ratio_string as ratio;
use serde_json::Value;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use view::{FeeFormulaSpec, OrderFeeFoldSpec, RateSource, VenueTermRule};

fn decimal(value: &Value) -> Q {
    let s = match value {
        Value::String(v) => v.as_str(),
        Value::Number(n) => n.as_str(),
        Value::Null | Value::Object(_) | Value::Array(_) | Value::Bool(_) => {
            panic!("missing quantity")
        }
    };
    read(s.as_bytes(), Exponents::None).expect("decimal")
}

fn order(a: &Q, b: &Q) -> Ordering {
    match a.compare(b) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

struct Receipt {
    trade_day: String,
    cumulative: Q,
    fill: FillTerm,
    fee: Q,
    total: Q,
    buy: bool,
}

#[test]
fn taker_fee_prefixes_use_quantity_order_not_page_order_or_tied_time() {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("archived terms");
    let term = |id: &str| {
        let row = &fold.view().venue_terms()[&("polymarket-us".into(), id.into())];
        assert!(fold.view().retained_governing_source(row).is_some());
        &row.rule
    };
    let VenueTermRule::FeeFormula(FeeFormulaSpec::Quadratic {
        rate: RateSource::Const(rate),
        ..
    }) = term("pmus.taker_fee_api_straight")
    else {
        panic!("taker rate")
    };
    let VenueTermRule::OrderFeeFold(OrderFeeFoldSpec::CumulativeCap {
        rounding,
        quantum,
        empirical_buy_per_price_level,
    }) = term("pmus.order_fee_fold")
    else {
        panic!("order fee fold")
    };
    let root = "20261205T073848Z";
    let manifest: Value = serde_json::from_slice(&evidence::read(&format!("{root}/manifest.json")))
        .expect("manifest");
    let mut orders: BTreeMap<String, Vec<Receipt>> = BTreeMap::new();
    let mut executions = BTreeSet::new();
    let mut pages = 0;
    let VenueTermRule::Rebate(rebate) = term("pmus.api_taker_rebate") else {
        panic!("rebate terms")
    };
    let mut payments = Vec::new();
    let mut days = BTreeMap::<String, Q>::new();
    for entry in manifest["entries"].as_array().expect("entries") {
        if entry["path"] != "/v1/portfolio/activities" {
            continue;
        }
        let path = entry["file"].as_str().expect("activity page");
        let body: Value =
            serde_json::from_slice(&evidence::read(&format!("{root}/{path}"))).expect("page");
        pages += 1;
        for a in body["activities"].as_array().expect("activities") {
            if a["type"] == "ACTIVITY_TYPE_TAKER_FEE_REBATE" {
                let payment = &a["accountBalanceChange"];
                assert_eq!(payment["status"], "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED");
                assert_eq!(payment["amount"]["currency"], "USD");
                payments.push(decimal(&payment["amount"]["value"]));
            }
            if a["type"] != "ACTIVITY_TYPE_TRADE" {
                continue;
            }
            let trade = &a["trade"];
            let taker = trade["isAggressor"].as_bool().expect("role");
            let ex = &trade[if taker {
                "aggressorExecution"
            } else {
                "passiveExecution"
            }];
            assert!(executions.insert(ex["id"].as_str().expect("execution").to_owned()));
            if !taker {
                continue;
            }
            let native = &ex["order"];
            let day = ex["transactTradeDate"].as_str().expect("exchange day");
            let gross = days.entry(day.to_owned()).or_insert_with(Q::zero);
            *gross = gross.add(&decimal(&ex["commissionNotionalCollected"]["value"]));
            assert_eq!(
                native["manualOrderIndicator"],
                "MANUAL_ORDER_INDICATOR_AUTOMATIC"
            );
            assert!(trade["comboLegDetails"]
                .as_array()
                .is_some_and(Vec::is_empty));
            let buy = match native["intent"].as_str().expect("intent") {
                "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT" => true,
                "ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_SELL_SHORT" => false,
                _ => panic!("unknown intent"),
            };
            let qty = decimal(&ex["lastShares"]);
            let price = decimal(&ex["lastPx"]["value"]);
            assert!(
                qty == decimal(&trade["qtyDecimal"]) && price == decimal(&trade["price"]["value"])
            );
            assert!(price == decimal(&ex["commissionSpreadPx"]["value"]));
            orders
                .entry(native["id"].as_str().expect("order").to_owned())
                .or_default()
                .push(Receipt {
                    trade_day: day.to_owned(),
                    cumulative: decimal(&native["cumQuantity"]),
                    fill: FillTerm {
                        qty,
                        yes_price: price.clone(),
                        outlay_price: price,
                    },
                    fee: decimal(&ex["commissionNotionalCollected"]["value"]),
                    total: decimal(&native["commissionNotionalTotalCollected"]["value"]),
                    buy,
                });
        }
    }
    // The December 4 arrears receipt is a separate measurement of December 3 fees.
    // No matching later receipt occurs in this capture for the December 4 trades.
    assert_eq!((days.len(), payments.len()), (2, 1));
    let paid_day = "2026-12-03T00:00:00Z";
    let rebate_on = |fees: &Q| {
        let Opt::Some { value } =
            exact::fees::eval_rebate(fees, &rebate.rate, rebate.rounding, &rebate.quantum)
        else {
            panic!("rebate")
        };
        value
    };
    assert!(rebate_on(&days[paid_day]) == payments[0]);
    let mut published_paid_day = Q::zero();
    let mut n = 0;
    let mut gaps = 0;
    let mut total_gaps = 0;
    let mut multi = 0;
    let mut literal = 0;
    let mut empirical = 0;
    let mut total = Q::zero();
    let mut published_total = Q::zero();
    let mut order_mismatches = 0;
    let mut whole_prefix_mismatches = 0;
    let mut level_mismatches = 0;
    for group in orders.values_mut() {
        group.sort_by(|a, b| order(&a.cumulative, &b.cumulative));
        multi += usize::from(group.len() > 1);
        let fills: Vec<_> = group.iter().map(|x| x.fill.clone()).collect();
        let fees = |levels| {
            let Opt::Some { value } =
                eval_cumulative_cap_order_fees(rate, *rounding, quantum, levels, &fills, &Q::one())
            else {
                panic!("fee evaluation refused")
            };
            value
        };
        let published = fees(false);
        let levels = fees(true);
        let observed = fees(group[0].buy && *empirical_buy_per_price_level);
        let mut quantity = Q::zero();
        let mut collected = Q::zero();
        let mut published_order = Q::zero();
        let mut raw = Q::zero();
        for (i, r) in group.iter().enumerate() {
            assert_eq!(r.buy, group[0].buy);
            quantity = quantity.add(&r.fill.qty);
            collected = collected.add(&r.fee);
            gaps += usize::from(r.cumulative != quantity);
            total_gaps += usize::from(r.total != collected);
            published_order = published_order.add(&published[i]);
            if r.trade_day == paid_day {
                published_paid_day = published_paid_day.add(&published[i]);
            }
            let Opt::Some { value } =
                raw_quadratic_fee(rate, &r.fill.qty, &r.fill.yes_price, &Q::one())
            else {
                panic!("raw fee")
            };
            raw = raw.add(&value);
            whole_prefix_mismatches += usize::from(rounding.apply(quantum, &raw) != r.total);
            level_mismatches += usize::from(r.fee != levels[i]);
            if r.fee != published[i] {
                println!(
                    "exception: buy={} fill={}/{} qty={} price={} observed={} literal={}",
                    r.buy,
                    i + 1,
                    group.len(),
                    ratio(&r.fill.qty),
                    ratio(&r.fill.yes_price),
                    ratio(&r.fee),
                    ratio(&published[i])
                );
            }
            literal += usize::from(r.fee != published[i]);
            empirical += usize::from(r.fee != observed[i]);
            n += 1;
        }
        order_mismatches += usize::from(published_order != collected);
        published_total = published_total.add(&published_order);
        total = total.add(&collected);
    }
    println!("order mismatches {order_mismatches}, literal total {}, whole-order rounded prefix mismatches {whole_prefix_mismatches}, all orders per price mismatches {level_mismatches}",ratio(&published_total));
    println!("pages {pages}, executions {}, taker fills {n}, orders {}, multi {multi}, quantity gaps {gaps}, cumulative fee gaps {total_gaps}, published errors {literal}, empirical errors {empirical}, posted fees {}",executions.len(),orders.len(),proposer::q_to_ratio_string(&total));
    assert_eq!(
        (pages, executions.len(), n, orders.len(), multi),
        (71, 1258, 244, 203, 29)
    );
    println!(
        "rebate: gross {} literal gross {} paid {} literal rebate {}",
        ratio(&days[paid_day]),
        ratio(&published_paid_day),
        ratio(&payments[0]),
        ratio(&rebate_on(&published_paid_day))
    );
    assert!(rebate_on(&published_paid_day) != payments[0]);
    assert_eq!((gaps, total_gaps), (0, 0));
    assert_eq!((literal, order_mismatches), (3, 3));
    assert_eq!((whole_prefix_mismatches, level_mismatches), (7, 3));
    assert!(published_total == decimal(&Value::String("31.14".into())));
    assert!(total == decimal(&Value::String("31.17".into())));
    assert_eq!(empirical, 0);
}
