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
    // The period states when its market's event starts, an instant however the venue writes it:
    // this market's as "2026-12-16 07:30:00+00", another's as "2026-09-25T22:10:00.000Z".
    let start_of = |params: &[Param]| match value(params, "event_start") {
        Some(ParamValue::Instant { value }) => Some(value.clone()),
        Some(_) | None => None,
    };
    assert!(start_of(live) == codec::num::parse_rfc3339("polymarket-us", "2026-12-16T07:30:00Z"));
    assert!(start_of(live).is_some());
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
    assert!(start_of(spread) == codec::num::parse_rfc3339("polymarket-us", "2026-09-25T22:10:00.000Z"));
    assert!(start_of(spread).is_some());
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

fn account_fixture(venue: &str, name: &str) -> Value {
    fixture(venue, &format!("account/{name}"))
}

fn read_on(venue: &str, channel: &str, payload: &Value) -> Result<Vec<Event>, codec::DecodeError> {
    codec::declared_frame(venue, channel, "member", 1, &serde_json::to_vec(payload).expect("payload"))
}

/// The two transfers of 2026-12-14 between Kalshi's exchange shards, as Kalshi answered and then
/// listed them: the reply is the transfer's id and nothing else, and the list states each
/// transfer whole. A transfer between two shards of the event-contract instance posts no cash,
/// because the account's total does not change.
#[test]
fn kalshis_recorded_shard_transfers_read_by_their_declarations() {
    let reply = read_on("kalshi", "rest/intra_exchange_instance_transfer", &account_fixture("kalshi", "rest_intra_exchange_instance_transfer_reply"))
        .expect("reply");
    let [Event::AccountTerms { scope, .. }] = reply.as_slice() else {
        panic!("one statement about the transfer");
    };
    assert!(scope.id().code() == b"6987e661-cf06-4cce-a622-4c6cae5d717d");
    let listed = read_on("kalshi", "rest/intra_exchange_instance_transfers", &account_fixture("kalshi", "rest_intra_exchange_instance_transfers"))
        .expect("list");
    assert!(listed.len() == 7);
    assert!(listed.iter().all(|event| matches!(event, Event::AccountTerms { .. })));
    let moved = listed.iter().find_map(|event| {
        if let Event::AccountTerms { scope, params, .. } = event {
            if scope.id().code() == b"eba6fc53-9336-426b-9f6f-dc8ed36870c3" {
                return Some(params.as_slice());
            }
        }
        None
    });
    let moved = moved.expect("the $19.00 transfer");
    assert!(scalar(moved, "amount") == q("19"));
    assert!(scalar(moved, "source_exchange_shard") == q("2"));
    assert!(scalar(moved, "destination_exchange_shard") == q("0"));
}

/// A Kalshi credit is cash, and it keeps the reason Kalshi gives for it, which is where a
/// liquidity reward names its market: the account's one recorded credit, of type incentive.
#[test]
fn a_kalshi_credit_is_cash_and_keeps_its_stated_reason() {
    let events = read_on("kalshi", "rest/credit_history", &account_fixture("kalshi", "rest_credit_history")).expect("credits");
    let posted = events.iter().find_map(|event| {
        if let Event::CashPosting { posting_id, amount, .. } = event {
            return Some((posting_id.as_str(), amount.clone()));
        }
        None
    });
    assert!(posted == Some(("credit:0c4b3caf-bea1-4c17-9ece-941ef758bbc7", q("20"))));
    let reason = events.iter().any(|event| {
        if let Event::AccountTerms { params, .. } = event {
            return value(params, "reason").is_some() && value(params, "credit type").is_some();
        }
        false
    });
    assert!(reason, "the credit's reason and type are stated");
}

/// Polymarket US states what the account has earned per market, Eastern date and program type.
/// The account has earned nothing yet, and the recorded reply says so; a reward as the endpoint's
/// schema states one (UserReward) is a statement about the account, named by all three, and no
/// cash: the payout arrives as its own activity.
#[test]
fn polymarket_us_earnings_are_stated_per_market_date_and_program() {
    let none = read_on("polymarket-us", "rest/incentive_earnings", &account_fixture("polymarket-us", "rest_incentive_earnings"))
        .expect("earnings");
    assert!(none.is_empty());
    let stated = serde_json::json!({"rewards": [
        {"reward": 1.25, "programType": "liquidityProgram", "marketSlug": "kpic-ttwo-gta6units-2026-12-31-gte60m", "date": "2026-12-15", "status": "paid"}
    ]});
    let events = read_on("polymarket-us", "rest/incentive_earnings", &stated).expect("earnings");
    let [Event::AccountTerms { account, scope, params, .. }] = events.as_slice() else {
        panic!("one statement, and no posting");
    };
    assert!(account == "member");
    assert!(scope.id().registry() == b"polymarket-us incentive earning");
    assert!(scope.id().code() == b"kpic-ttwo-gta6units-2026-12-31-gte60m/2026-12-15/liquidityProgram");
    assert!(scalar(params, "reward_usd") == q("1.25"));
    assert!(market(params, "polymarket-us market", "kpic-ttwo-gta6units-2026-12-31-gte60m"));
    let undated = serde_json::json!({"rewards": [{"reward": 1.25, "programType": "liquidityProgram", "marketSlug": "m"}]});
    assert!(read_on("polymarket-us", "rest/incentive_earnings", &undated).is_err());
}

/// A liquidity program's payout reaches the account as a balance change of its own activity type
/// (ACTIVITY_TYPE_LIQUIDITY_PROGRAM, "Liquidity program payout" in Polymarket US's activity
/// table), a credit like the taker fee rebate. None has been paid to this account, so the control
/// is the recorded rebate's own balance change under that type: it posts the same cash, and the
/// activity is read, not refused.
#[test]
fn a_polymarket_us_liquidity_payout_is_a_credit() {
    let mut page = account_fixture("polymarket-us", "rest_portfolio_activities");
    let posted = |events: &[Event]| -> Vec<(exact::num::Q, String)> {
        events
            .iter()
            .filter_map(|event| {
                if let Event::CashPosting { amount, kind, .. } = event {
                    if kind == "ACTIVITY_TYPE_TAKER_FEE_REBATE" || kind == "ACTIVITY_TYPE_LIQUIDITY_PROGRAM" {
                        return Some((amount.clone(), kind.clone()));
                    }
                }
                None
            })
            .collect()
    };
    let rebate = posted(&read_on("polymarket-us", "rest/activities", &page).expect("activities"));
    let [(amount, kind)] = rebate.as_slice() else {
        panic!("the recorded page holds one balance change");
    };
    assert!(kind == "ACTIVITY_TYPE_TAKER_FEE_REBATE" && *amount == q("21.5"));
    for activity in page["activities"].as_array_mut().expect("activities") {
        if activity["type"] == "ACTIVITY_TYPE_TAKER_FEE_REBATE" {
            activity["type"] = serde_json::json!("ACTIVITY_TYPE_LIQUIDITY_PROGRAM");
        }
    }
    let payout = posted(&read_on("polymarket-us", "rest/activities", &page).expect("the payout is read"));
    assert!(payout == [(q("21.5"), "ACTIVITY_TYPE_LIQUIDITY_PROGRAM".to_owned())]);
}

/// Each venue's liquidity program is declared with the rule its page states: Kalshi anchors at
/// the level where a fifth of the target rests, counts a snapshot only with both sides at target
/// and states each side's share; Polymarket US anchors at the best price, scores a side on its
/// own, and states when a reward is credited. Each names the parameters of its program records.
#[test]
fn each_venues_liquidity_program_is_declared_with_its_stated_rule() {
    let rule = |venue: &str| -> view::RestingRewardSpec {
        let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../rows/sources/{venue}.json"));
        let events = codec::terms::decode_venue_terms(&std::fs::read(source).expect("declaration")).expect("terms");
        let mut found = events.iter().filter_map(|event| {
            if let Event::VenueTermDeclared(term) = event {
                if let view::VenueTermRule::RestingReward(rule) = &term.rule {
                    return Some((**rule).clone());
                }
            }
            None
        });
        let rule = found.next().expect("the venue declares its liquidity program");
        assert!(found.next().is_none());
        rule
    };
    let pos = |text: &str| match q(text) {
        exact::num::Q::Of { sign: exact::num::Sign::Pos, size } => size,
        exact::num::Q::Zero | exact::num::Q::Of { sign: exact::num::Sign::Neg, .. } => panic!("positive"),
    };
    let kalshi = rule("kalshi");
    assert!(kalshi.program_registry == "kalshi incentive program");
    assert!(kalshi.reward == ("period_reward_centicents".to_owned(), pos("10000")));
    assert!(kalshi.discount_factor == ("discount_factor_bps".to_owned(), pos("10000")));
    assert!(kalshi.anchor_share_of_target == Some(pos("0.2")));
    assert!(kalshi.both_sides && kalshi.side_share == Some(pos("0.5")));
    assert!(kalshi.minimum_payout == pos("1") && kalshi.credited_within_business_days.is_none());
    let pmus = rule("polymarket-us");
    assert!(pmus.program_registry == "polymarket-us incentive period");
    assert!(pmus.reward == ("reward_pool_usd".to_owned(), pos("1")));
    assert!(pmus.anchor_share_of_target.is_none() && !pmus.both_sides && pmus.side_share == Some(pos("0.5")));
    // A Polymarket US period that states no end ends as its kind does; Kalshi's programs state
    // their end, and its rule names no kinds.
    assert!(kalshi.period_kind.is_none() && kalshi.period_ends.is_empty() && kalshi.event_start.is_none());
    assert!(pmus.period_kind.as_deref() == Some("period") && pmus.event_start.as_deref() == Some("event_start"));
    let ends = |kind: &str| pmus.period_ends.iter().find(|(stated, _)| stated == kind).map(|(_, end)| end.clone());
    assert!(ends("early") == Some(view::PeriodEnd::BeforeEventStart { seconds: 6 * 3600 }));
    assert!(ends("day_of") == Some(view::PeriodEnd::BeforeEventStart { seconds: 0 }));
    assert!(ends("live") == Some(view::PeriodEnd::Settlement));
    assert!(ends("daily_event") == Some(view::PeriodEnd::LocalMidnight { zone: "America/New_York".to_owned() }));
    assert!(ends("daily") == Some(view::PeriodEnd::LocalMidnight { zone: "America/New_York".to_owned() }));
    assert!(ends("unknown_period").is_none());
    // The page states when each kind starts too: a day-of period from six hours before the
    // event, a live one from the event's start, a daily pool at each Eastern midnight. An early
    // period runs "from market listing", which is its program's own `start`.
    let starts = |kind: &str| pmus.period_starts.iter().find(|(stated, _)| stated == kind).map(|(_, start)| start.clone());
    assert!(kalshi.period_starts.is_empty());
    assert!(starts("day_of") == Some(view::PeriodStart::BeforeEventStart { seconds: 6 * 3600 }));
    assert!(starts("live") == Some(view::PeriodStart::BeforeEventStart { seconds: 0 }));
    assert!(starts("daily_event") == Some(view::PeriodStart::LocalMidnight { zone: "America/New_York".to_owned() }));
    assert!(starts("daily") == Some(view::PeriodStart::LocalMidnight { zone: "America/New_York".to_owned() }));
    assert!(starts("early").is_none() && starts("unknown_period").is_none());
    assert!(pmus.max_spread.as_deref() == Some("max_spread"));
    assert!(pmus.minimum_payout == pos("1") && pmus.credited_within_business_days == Some(7));
    // The program records state the parameters the rule names.
    let programs = read("kalshi", &fixture("kalshi", "incentive_programs")).expect("programs");
    let program = terms(&programs, "kalshi incentive program", "1c9fc00f-7b66-46ab-be9c-30dd2e50d504");
    for name in [&kalshi.market, &kalshi.reward.0, &kalshi.start, &kalshi.end, &kalshi.target_size, &kalshi.discount_factor.0, &kalshi.applies.0] {
        assert!(value(program, name).is_some(), "a Kalshi program states {name}");
    }
    let periods = read("polymarket-us", &fixture("polymarket-us", "incentives")).expect("programs");
    let period = terms(&periods, "polymarket-us incentive period", "lawec-anyst-vaxmandban-2026-12-31/politics_10_20261208-1");
    for name in [&pmus.market, &pmus.reward.0, &pmus.start, &pmus.target_size, &pmus.discount_factor.0, &pmus.applies.0, "max_spread", "period", "event_start"] {
        assert!(value(period, name).is_some(), "a Polymarket US period states {name}");
    }
}

/// A market a Kalshi program is running on is declared by a lookup of its own, before the walk of
/// every open event: the running programs are read first, the books of the markets the liquidity
/// rule scores are subscribed from them, and those markets are asked for by ticker, fifty at a
/// time. A bid on such a market then waits for a few short pages and not for the open walk's
/// eighty.
#[test]
fn kalshis_running_programs_markets_are_looked_up_before_the_open_walk() {
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/kalshi.json");
    let events = codec::terms::decode_venue_terms(&std::fs::read(source).expect("declaration")).expect("terms");
    let manifest = events
        .iter()
        .find_map(|event| {
            if let Event::VenueTermDeclared(term) = event {
                if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                    return Some(manifest.clone());
                }
            }
            None
        })
        .expect("Kalshi declares its feeds");
    let at = |channel: &str| manifest.rest_endpoints.iter().position(|ep| ep.channel == channel).expect("declared");
    let (programs, markets, open) = (at("rest/incentives_active"), at("rest/program_markets"), at("rest/events_open"));
    assert!(programs < markets && markets < open);
    let lane = |index: usize| manifest.rest_endpoints[index].priority;
    assert!(lane(programs) == view::FeedPriority::LiveDiscovery && lane(markets) == lane(open) && lane(programs) == lane(open));
    assert!(manifest.rest_endpoints[programs].path == "/trade-api/v2/incentive_programs?status=active");
    let lookup = &manifest.rest_endpoints[markets];
    assert!(lookup.path == "/trade-api/v2/markets" && !lookup.require_auth);
    let query = lookup.key_query.as_ref().expect("keyed");
    assert!(query.parameter == "tickers" && query.batch_size.get() == 50 && query.lifecycle.is_none());
    assert!(
        query.inputs
            == [view::terms::KeyRows {
                channel: "rest/incentives_active".to_owned(),
                array: "incentive_programs".to_owned(),
                fields: vec!["market_ticker".to_owned()],
                pair: None,
            }]
    );
    // The books subscribed from the running programs are those of the markets the declared
    // liquidity rule applies to, by the rule's own parameter and value.
    let rule = events
        .iter()
        .find_map(|event| {
            if let Event::VenueTermDeclared(term) = event {
                if let view::VenueTermRule::RestingReward(rule) = &term.rule {
                    return Some((**rule).clone());
                }
            }
            None
        })
        .expect("Kalshi declares its liquidity program");
    assert!(
        manifest.rest_endpoints[programs].extract_symbols
            == Some(view::terms::SymbolExtractSpec::OnlineProducts {
                array_field: "incentive_programs".to_owned(),
                symbol_field: "market_ticker".to_owned(),
                status_field: rule.applies.0.clone(),
                online_value: rule.applies.1.clone(),
                disabled_field: None,
                allowed_quotes: Vec::new(),
                expiry: None,
            })
    );
    assert!(lookup.extract_symbols.is_none());
    // Both are read by the readers the same records already have.
    let codecs = codec::declared().expect("declarations");
    for (channel, like) in [("rest/incentives_active", "rest/incentives"), ("rest/program_markets", "rest/markets")] {
        assert!(codecs.reader("kalshi", channel).expect("bound").0 == codecs.reader("kalshi", like).expect("bound").0);
    }
}
