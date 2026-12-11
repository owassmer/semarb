use std::path::Path;

use exact::name::{Agreement, Asset, Scoped};
use exact::num::{Mag, Q};
use exact::schema::{ParamValue, SourceVersion};
use reading::continuation::{Continuation, SourceFault};
use reading::corpus::Corpus;
use view::{Event, Stamp, View};

const WALL_NS: u64 = 1_796_668_200_000_000_000;

fn stamp(cut: u64) -> Stamp {
    Stamp {
        wall_ns: WALL_NS + cut,
        monotonic_ns: cut,
    }
}

fn fixture(bytes: &[u8]) -> serde_json::Value {
    serde_json::from_slice(bytes).expect("retained native fixture")
}

fn take(view: &mut View, cut: u64, origin: &str, channel: &str, payload: &serde_json::Value) {
    let bytes = serde_json::to_vec(payload).expect("original JSON payload");
    for event in codec::decode_frame(origin, channel, "continuation-control", cut, &bytes)
        .expect("native decoding")
    {
        view.apply(cut, stamp(cut), &event);
    }
}

fn source_view() -> View {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&dir).expect("original governing sources");
    let mut view = View::new();
    for event in bundle
        .declarations
        .iter()
        .chain(codec::accounting::archived_documents(&dir, &bundle.declarations).iter())
    {
        view.apply(0, stamp(0), event);
    }
    view
}

fn read(view: &View, origin: &str, listing: &Agreement) -> Continuation {
    Continuation::at(
        view,
        &Corpus::default(),
        &view.current_utc().expect("recorded clock"),
        [(origin.to_owned(), listing.clone())],
    )
}

fn claim<'a>(
    state: &'a Continuation,
    origin: &str,
    listing: &Agreement,
) -> &'a reading::continuation::Claim {
    &state.claims[&(origin.to_owned(), view::scoped_key(listing.id()))]
}

#[test]
fn native_fractional_determination_fixes_amount_without_crediting_cash() {
    let native = fixture(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/rest_settlement_fractional.json"
    ));
    let mut view = View::new();
    take(
        &mut view,
        5,
        "polymarket-us",
        "rest/settlement",
        &native["payload"],
    );
    let listing = view
        .payout_fixes()
        .values()
        .next()
        .expect("native determination")
        .listing
        .clone();
    let state = read(&view, "polymarket-us", &listing);
    let cash = claim(&state, "polymarket-us", &listing)
        .fixed_cash(&codec::num::usd_asset())
        .expect("final native cash entitlement");
    assert!(
        cash.amount_per_contract == codec::num::parse_q_str("control", "", "", "0.57").unwrap()
    );
    assert!(cash.records == vec![Mag::from_u64(5)]);
    assert!(
        state.accounts.is_empty(),
        "a determination cannot manufacture a cash pool or posting"
    );
    let eur = Asset::of(Scoped::of(b"asset", b"EUR"));
    assert!(claim(&state, "polymarket-us", &listing)
        .fixed_cash(&eur)
        .is_none());

    let mut contradiction = native["payload"].clone();
    contradiction["settlement"] = serde_json::json!(0.58);
    take(
        &mut view,
        6,
        "polymarket-us",
        "rest/settlement",
        &contradiction,
    );
    let conflicting = read(&view, "polymarket-us", &listing);
    assert!(
        claim(&conflicting, "polymarket-us", &listing)
            .fixed_cash(&codec::num::usd_asset())
            .is_none(),
        "competing final values cannot leave the earlier point support active"
    );
}

#[test]
fn preliminary_fix_and_finality_retain_both_causes_and_the_owned_claim() {
    let native = fixture(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/lifecycle_determined_scalar_fractional.json"
    ));
    let mut view = View::new();
    take(&mut view, 10, "kalshi", "ws/v2", &native["payload"]);
    let listing = view
        .payout_fixes()
        .values()
        .next()
        .expect("native preliminary fix")
        .listing
        .clone();
    // The holding is a counterfactual control on this actual quoted contract, not a claim about
    // the account that supplied the public market-data fixture.
    view.apply(
        11,
        stamp(11),
        &Event::PositionAttested {
            origin: "kalshi".to_owned(),
            account: "continuation-control".to_owned(),
            asset: Some(codec::num::usd_asset()),
            listing: listing.clone(),
            qty: Q::one(),
            cost_basis: None,
            realized_pnl: None,
            unrealized_pnl: None,
        },
    );
    let at = view.current_utc().unwrap();
    let before = Continuation::at(&view, &Corpus::default(), &at, []);
    assert!(claim(&before, "kalshi", &listing)
        .fixed_cash(&codec::num::usd_asset())
        .is_none());
    assert_eq!(before.accounts.len(), 1);
    assert!(before.accounts[0].positions[0].qty == Q::one());
    assert!(
        before.accounts[0].cash_discharges().is_err(),
        "a partial account record is not conserved cash"
    );

    view.apply(
        12,
        stamp(12),
        &Event::SettlementFinalized {
            listing: listing.clone(),
        },
    );
    let after = Continuation::at(&view, &Corpus::default(), &view.current_utc().unwrap(), []);
    let fixed = claim(&after, "kalshi", &listing)
        .fixed_cash(&codec::num::usd_asset())
        .expect("finalized amount");
    assert!(fixed.records == vec![Mag::from_u64(10), Mag::from_u64(12)]);
    assert!(
        after.accounts[0].positions[0].qty == Q::one(),
        "amount finality does not discharge a holding"
    );
    assert!(
        after.accounts[0].cash_discharges().is_err(),
        "finalization is not a keeper payment"
    );
}

#[test]
fn recorded_timing_and_original_conditions_survive_the_continuation_read() {
    let native = fixture(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ));
    let mut view = source_view();
    take(&mut view, 20, "kalshi", "rest/markets", &native["payload"]);
    let listing = Agreement::of(Scoped::of(
        b"kalshi market",
        native["payload"]["markets"][0]["ticker"]
            .as_str()
            .unwrap()
            .as_bytes(),
    ));
    let state = read(&view, "kalshi", &listing);
    let claim = claim(&state, "kalshi", &listing);
    let params = claim.parameters().expect("native declaration");
    assert!(params.iter().any(
        |param| param.quantity.id().code() == b"settlement_timer_seconds"
            && matches!(&param.value, ParamValue::Scalar { value } if value == &Q::one())
    ));
    let governing = claim.governing.as_ref().expect("declared listing corpus");
    for field in ["rules_primary", "rules_secondary"] {
        let bytes = native["payload"]["markets"][0][field]
            .as_str()
            .unwrap()
            .as_bytes();
        assert!(
            governing.documents.iter().any(|doc| doc.bytes() == bytes),
            "all original conditions stay in scope"
        );
    }
    let cash_laws = &claim.laws["settlement_cash"];
    assert_eq!(cash_laws.len(), 1);
    let law = &state.laws[cash_laws[0]];
    assert_eq!(
        law.formula.inputs,
        ["yes_count", "no_count", "settlement_price"]
    );
    let Ok(sources) = law.sources.as_ref() else {
        panic!("original settlement schema must resolve");
    };
    assert!(sources.iter().all(|source| !source.passages.is_empty()));
    assert!(
        claim.fixed_cash(&codec::num::usd_asset()).is_none(),
        "a usual settlement timer does not fix cash"
    );
}

#[test]
fn an_unretained_digest_or_competing_law_cannot_select_a_convenient_interpretation() {
    let mut view = source_view();
    let term = view
        .venue_terms()
        .get(&(
            "polymarket-us".to_owned(),
            "pmus.settlement_cash".to_owned(),
        ))
        .expect("declared native cash law")
        .clone();
    let original = term.provenance[0].sha256.clone();
    let listing = Agreement::of(Scoped::of(
        b"polymarket-us market",
        b"source-binding-control",
    ));
    let mut competing = term.clone();
    competing.id = "counterfactual.competing_cash_law".to_owned();
    view.apply(21, stamp(21), &Event::VenueTermDeclared(competing));
    let state = read(&view, "polymarket-us", &listing);
    let alternatives = &claim(&state, "polymarket-us", &listing).laws["settlement_cash"];
    assert_eq!(
        alternatives.len(),
        2,
        "equal specificity leaves both laws visible"
    );

    let mut broken = term;
    broken.provenance[0].sha256 =
        view::source::sha256_digest(b"counterfactual bytes not present in the tape");
    let missing = SourceVersion {
        source: exact::name::Source::of(Scoped::of(
            b"governing-document",
            broken.provenance[0].doc_key.as_bytes(),
        )),
        digest: broken.provenance[0].sha256.clone(),
    };
    assert!(original != missing.digest);
    view.apply(22, stamp(22), &Event::VenueTermDeclared(broken));
    let state = read(&view, "polymarket-us", &listing);
    let broken = state
        .laws
        .iter()
        .find(|law| law.declaration.id == "pmus.settlement_cash")
        .unwrap();
    assert!(
        matches!(&broken.sources, Err(SourceFault::Superseded { version, .. }) if version == &missing)
    );
}
