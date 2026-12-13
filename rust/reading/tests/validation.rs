//! The settlement instrument on recorded Kalshi markets, held to each verdict it can give.
//!
//! `fixtures/kalshi_settled_markets.json` holds three market records exactly as Kalshi served them
//! in `GET /markets?status=settled`: an hourly ETH threshold, and two markets of one college
//! football spread event, one per team, both settled on the event's one stated margin.

use std::collections::BTreeMap;

use codec::declared_frame;
use exact::num::Q;
use reading::corpus::Corpus;
use reading::rules::listing_program;
use reading::validation::{judge, Verdict};
use serde_json::Value;
use view::{Stamp, View};

const PAGE: &str = include_str!("fixtures/kalshi_settled_markets.json");
const ETH: &str = "KXETHD-26DEC0822-T1854.99";
const LSU: &str = "KXNCAAFSPREAD-26NOV28LSUARK-LSU8";
const ARK: &str = "KXNCAAFSPREAD-26NOV28LSUARK-ARK7";

fn kind(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Preliminary => "preliminary".to_owned(),
        Verdict::FinalizedUnpaid => "finalized unpaid".to_owned(),
        Verdict::Undeclared => "undeclared".to_owned(),
        Verdict::Uncompiled => "uncompiled".to_owned(),
        Verdict::StatedNoNumber => "stated no number".to_owned(),
        Verdict::Reproduced => "reproduced".to_owned(),
        Verdict::Departs { paid: None } => "departs, unreadable".to_owned(),
        Verdict::Departs { paid: Some(paid) } if paid.is_zero() => "departs, pays 0".to_owned(),
        Verdict::Departs { paid: Some(paid) } if paid == &Q::one() => "departs, pays 1".to_owned(),
        Verdict::Departs { .. } => "departs, pays other".to_owned(),
    }
}

fn verdicts(page: &Value) -> BTreeMap<String, String> {
    let bytes = serde_json::to_vec(page).expect("the page");
    let mut view = View::new();
    for (at, event) in declared_frame("kalshi", "rest/markets", "", 0, &bytes)
        .expect("codec decodes the recorded page")
        .iter()
        .enumerate()
    {
        let cut = u64::try_from(at).expect("cut");
        view.apply(
            cut,
            Stamp {
                wall_ns: cut,
                monotonic_ns: cut,
            },
            event,
        );
    }
    let mut out = BTreeMap::new();
    judge(
        &view,
        &Corpus::default(),
        listing_program,
        |settled, _, verdict| {
            out.insert(
                String::from_utf8_lossy(settled.listing.id().code()).into_owned(),
                kind(&verdict),
            );
        },
    );
    out
}

fn recorded() -> Value {
    serde_json::from_str(PAGE).expect("the recorded page")
}

fn edit(page: &mut Value, ticker: &str, field: &str, value: Value) {
    let market = page["markets"]
        .as_array_mut()
        .expect("markets")
        .iter_mut()
        .find(|m| m["ticker"] == ticker)
        .expect("the market");
    market[field] = value;
}

#[test]
fn recorded_settlements_give_each_verdict_the_reader_earns() {
    let found = verdicts(&recorded());
    assert_eq!(found.len(), 3, "every fix on the page is judged");
    // The ETH index closed at 1413.34 against a strike of 1854.99: NO, paid 0, reproduced.
    assert_eq!(found[ETH], "reproduced");
    // LSU won by 15 against a line of 7.5: YES, reproduced.
    assert_eq!(found[LSU], "reproduced");
    // Kalshi states one margin for the event, LSU's 15. The ARK clause's subject is Arkansas's
    // margin, -15, so a reader that takes the stated figure as the clause's subject pays YES
    // where the venue paid NO. This is the defect the instrument exists to find.
    assert_eq!(found[ARK], "departs, pays 1");
}

#[test]
fn a_stated_value_across_the_strike_departs() {
    let mut page = recorded();
    edit(&mut page, ETH, "expiration_value", Value::from("1900.00"));
    assert_eq!(verdicts(&page)[ETH], "departs, pays 1");
}

#[test]
fn a_fix_without_a_stated_number_is_held_apart() {
    let mut page = recorded();
    edit(&mut page, ETH, "expiration_value", Value::from(""));
    assert_eq!(verdicts(&page)[ETH], "stated no number");
}

#[test]
fn a_finalized_listing_without_a_stated_payout_is_still_counted() {
    let mut page = recorded();
    edit(&mut page, ETH, "settlement_value_dollars", Value::Null);
    let found = verdicts(&page);
    assert_eq!(
        found.len(),
        3,
        "the unpaid listing stays in the settled universe"
    );
    assert_eq!(found[ETH], "finalized unpaid");
}

#[test]
fn a_preliminary_fix_is_not_a_settlement() {
    let mut page = recorded();
    edit(&mut page, ETH, "status", Value::from("determined"));
    assert_eq!(verdicts(&page)[ETH], "preliminary");
}

#[test]
fn text_the_reader_cannot_compile_is_uncompiled() {
    let mut page = recorded();
    edit(
        &mut page,
        ETH,
        "rules_primary",
        Value::from("The market resolves according to the Exchange's determination."),
    );
    assert_eq!(verdicts(&page)[ETH], "uncompiled");
}
