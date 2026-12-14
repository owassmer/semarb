//! `reading::semantic::family` on Kalshi's own declarations: the KXHIGHNY markets of 1 to 14
//! December 2026 as the operating tape recorded them, each market's latest declaration that
//! carries its primary rules, with every field it declares (`fixtures/kalshi_kxhighny_dec2026.json`,
//! read from the operating tape's spool decoded at 9a30a65a).

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use reading::semantic::family::{Families, FamilyDelta, Member, ALIGNMENT_CELLS};
use serde_json::Value;

/// One market of the fixture: its code, its event, its primary rules, and its declared fields.
#[derive(Clone)]
struct Market {
    code: String,
    event: String,
    rules: String,
    fields: BTreeMap<String, String>,
}

fn markets() -> Vec<Market> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("kalshi_kxhighny_dec2026.json");
    let bytes = std::fs::read(&path).expect("the fixture is read");
    let doc: Value = serde_json::from_slice(&bytes).expect("the fixture is JSON");
    doc["markets"]
        .as_array()
        .expect("the fixture lists markets")
        .iter()
        .map(|m| Market {
            code: m["code"].as_str().expect("a code").to_owned(),
            event: m["event"].as_str().expect("an event").to_owned(),
            rules: m["texts"]["primary rules"]
                .as_str()
                .expect("primary rules")
                .to_owned(),
            fields: m["fields"]
                .as_object()
                .expect("declared fields")
                .iter()
                .map(|(name, value)| {
                    (
                        name.clone(),
                        value.as_str().expect("a stated value").to_owned(),
                    )
                })
                .collect(),
        })
        .collect()
}

/// The fixture's markets by their event.
fn days(all: &[Market]) -> BTreeMap<String, Vec<Market>> {
    let mut out: BTreeMap<String, Vec<Market>> = BTreeMap::new();
    for m in all {
        out.entry(m.event.clone()).or_default().push(m.clone());
    }
    out
}

fn key() -> String {
    "family".to_owned()
}

/// One family of `markets`, filed in the order given.
fn family_of(markets: &[Market]) -> Families<String, String, String, String> {
    let mut families = Families::new(ALIGNMENT_CELLS);
    for m in markets {
        families
            .add(
                key(),
                Member {
                    id: m.code.clone(),
                    text: Arc::from(m.rules.as_str()),
                    fields: Arc::new(m.fields.clone()),
                },
            )
            .expect("a market is filed");
    }
    families
}

fn whole(families: &Families<String, String, String, String>) -> FamilyDelta<String, String> {
    families
        .family(&key())
        .expect("the family holds markets")
        .whole()
        .expect("the family is stated whole")
}

/// Every order of `n` indices.
fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![Vec::new()];
    }
    let mut out = Vec::new();
    for shorter in permutations(n - 1) {
        for at in 0..=shorter.len() {
            let mut order = shorter.clone();
            order.insert(at, n - 1);
            out.push(order);
        }
    }
    out
}

/// How many of `markets` declare `field`.
fn declaring(markets: &[Market], field: &str) -> usize {
    markets
        .iter()
        .filter(|m| m.fields.contains_key(field))
        .count()
}

fn of_kind(m: &Market, kind: &str) -> bool {
    m.fields.get("strike type").map(String::as_str) == Some(kind)
}

#[test]
fn the_fixture_holds_fourteen_days_of_six_markets() {
    let by_day = days(&markets());
    assert_eq!(by_day.len(), 14);
    assert!(by_day.values().all(|day| day.len() == 6));
}

#[test]
fn each_day_is_one_family_whatever_order_its_markets_arrive_in() {
    for (event, day) in days(&markets()) {
        let expected = whole(&family_of(&day));
        for order in permutations(day.len()) {
            let shuffled: Vec<Market> = order.iter().map(|&k| day[k].clone()).collect();
            assert_eq!(
                whole(&family_of(&shuffled)),
                expected,
                "{event} filed in the order {order:?}"
            );
        }
    }
}

#[test]
fn each_day_has_one_slot_and_it_narrows_to_the_declared_strikes_not_their_kind() {
    for (event, day) in days(&markets()) {
        let families = family_of(&day);
        let choices = families
            .family(&key())
            .expect("the family holds markets")
            .choices();
        let mut expected = BTreeMap::new();
        expected.insert("floor strike".to_owned(), declaring(&day, "floor strike"));
        expected.insert("cap strike".to_owned(), declaring(&day, "cap strike"));
        assert_eq!(choices, vec![expected], "{event}");
    }
}

#[test]
fn a_strike_stated_for_two_different_bounds_is_ruled_out() {
    for (event, mut day) in days(&markets()) {
        let between: Vec<usize> = day
            .iter()
            .enumerate()
            .filter(|(_, m)| of_kind(m, "between"))
            .map(|(k, _)| k)
            .collect();
        let first = day[between[0]].fields["cap strike"].clone();
        day[between[1]]
            .fields
            .insert("cap strike".to_owned(), first);
        let families = family_of(&day);
        let choices = families
            .family(&key())
            .expect("the family holds markets")
            .choices();
        assert!(
            choices.iter().all(|choice| !choice.contains_key("cap strike")),
            "{event}: {choices:?}"
        );
        assert!(
            choices.iter().any(|choice| choice.contains_key("floor strike")),
            "{event}: {choices:?}"
        );
    }
}

#[test]
fn across_days_the_date_narrows_to_the_declared_event_in_any_order() {
    let between: Vec<Market> = markets()
        .into_iter()
        .filter(|m| of_kind(m, "between"))
        .collect();
    let forward = family_of(&between);
    let reversed: Vec<Market> = between.iter().rev().cloned().collect();
    assert_eq!(whole(&family_of(&reversed)), whole(&forward));
    let choices = forward
        .family(&key())
        .expect("the family holds markets")
        .choices();
    assert!(
        choices.iter().any(|choice| choice.get("event") == Some(&14)),
        "{choices:?}"
    );
}
