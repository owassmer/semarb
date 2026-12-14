//! Kalshi's and Polymarket US's lists of incentive programs, read by their declarations
//! (rows/sources/kalshi.json, rows/sources/polymarket-us.json) from programs each venue's API
//! returned. A program is an agreement of its own that names the market it rewards resting
//! orders in, so a market under several programs at once keeps each one's pool, target size and
//! discount factor apart. Polymarket US names a time period only among its market's periods, so
//! a period is named by the market and then the program.
use exact::num::Q;
use exact::schema::{Param, ParamValue};
use serde_json::Value;
use view::Event;

fn fixture(venue: &str, name: &str) -> Value {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(venue)
        .join(format!("{name}.json"));
    let mut frame: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    frame["payload"].take()
}

fn read(venue: &str, payload: &Value) -> Result<Vec<Event>, codec::DecodeError> {
    codec::declared_frame(venue, "rest/incentives", "", 1, &serde_json::to_vec(payload).expect("payload"))
}

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

/// The terms stated of the agreement `code` names in `registry`.
fn terms<'a>(events: &'a [Event], registry: &str, code: &str) -> &'a [Param] {
    let mut found = events.iter().filter_map(|event| {
        if let Event::AgreementTerms { agreement, params } = event {
            if agreement.id().registry() == registry.as_bytes() && agreement.id().code() == code.as_bytes() {
                return Some(params.as_slice());
            }
        }
        None
    });
    let params = found.next().expect("the agreement's terms");
    assert!(found.next().is_none(), "stated once");
    params
}

fn value<'a>(params: &'a [Param], name: &str) -> Option<&'a ParamValue> {
    params.iter().find(|param| param.quantity.id().code() == name.as_bytes()).map(|param| &param.value)
}

fn scalar(params: &[Param], name: &str) -> Q {
    let Some(ParamValue::Scalar { value }) = value(params, name) else {
        panic!("{name} is a number");
    };
    value.clone()
}

fn market(params: &[Param], registry: &str, code: &str) -> bool {
    matches!(
        value(params, "market"),
        Some(ParamValue::Agreement { agreement })
            if agreement.id().registry() == registry.as_bytes() && agreement.id().code() == code.as_bytes()
    )
}

#[test]
fn a_kalshi_incentive_program_is_an_agreement_naming_its_market() {
    let events = read("kalshi", &fixture("kalshi", "incentive_programs")).expect("programs");
    assert!(events.len() == 3);
    let program = terms(&events, "kalshi incentive program", "1c9fc00f-7b66-46ab-be9c-30dd2e50d504");
    assert!(market(program, "kalshi market", "KXAALA-27JANPLF-81"));
    assert!(scalar(program, "period_reward_centicents") == q("950000"));
    assert!(scalar(program, "target_size") == q("1000"));
    assert!(scalar(program, "discount_factor_bps") == q("5000"));
    assert!(matches!(value(program, "paid_out"), Some(ParamValue::Flag { value: false })));
    assert!(matches!(value(program, "start"), Some(ParamValue::Instant { .. })));
    assert!(matches!(value(program, "end"), Some(ParamValue::Instant { .. })));
    // A program the venue does not name is no agreement.
    let unnamed = serde_json::json!({"incentive_programs": [{"market_ticker": "KXAALA-27JANPLF-81", "period_reward": 950000}]});
    assert!(read("kalshi", &unnamed).is_err());
}

#[test]
fn each_polymarket_us_time_period_is_its_markets_own_agreement() {
    let page = fixture("polymarket-us", "incentives");
    let events = read("polymarket-us", &page).expect("programs");
    // Four markets and the eight time periods they hold.
    assert!(events.len() == 12);
    let slug = "aec-t20icr-bah-bhu-2026-12-16";
    let live = terms(&events, "polymarket-us incentive period", &format!("{slug}/cricket_moneyline_live_20261205"));
    assert!(market(live, "polymarket-us market", slug));
    assert!(scalar(live, "reward_pool_usd") == q("90"));
    assert!(scalar(live, "discount_factor") == q("0.3"));
    assert!(scalar(live, "target_size") == q("10000"));
    assert!(value(live, "max_spread").is_none());
    assert!(value(live, "end").is_none());
    // The same market's other periods keep their own pools and discounts.
    let early = terms(&events, "polymarket-us incentive period", &format!("{slug}/cricket_moneyline_early_20260924"));
    assert!(scalar(early, "reward_pool_usd") == q("5"));
    assert!(scalar(early, "discount_factor") == q("0.4"));
    let day_of = terms(&events, "polymarket-us incentive period", &format!("{slug}/cricket_moneyline_dayof_20260924"));
    assert!(scalar(day_of, "reward_pool_usd") == q("15"));
    // A Max Spread and an end are stated where the venue states them.
    let spread = terms(
        &events,
        "polymarket-us incentive period",
        "lawec-anyst-vaxmandban-2026-12-31/politics_10_20261208-1",
    );
    assert!(scalar(spread, "max_spread") == q("0.055"));
    let ending = terms(
        &events,
        "polymarket-us incentive period",
        "aadc-mls-vwh-ner-2026-12-18-to-advance/mls_to_advance_day_of_20261206",
    );
    assert!(matches!(value(ending, "end"), Some(ParamValue::Instant { .. })));
    // The market itself is stated open, and a period no program names is refused.
    let listed = terms(&events, "polymarket-us market", slug);
    assert!(matches!(value(listed, "instrument_state"), Some(ParamValue::Quantity { .. })));
    let mut unnamed = page.clone();
    unnamed["programs"][0]["timePeriods"][0]
        .as_object_mut()
        .expect("period")
        .remove("programId");
    assert!(read("polymarket-us", &unnamed).is_err());
}
