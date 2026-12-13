//! These checks use publisher objects and actual declared term witnesses.
//! Altered grades, declarations and clocks below are controls, not observations.
use exact::{
    num::Q,
    schema::{FixBasis, Side},
};
use reading::{
    outcome::{Compiler, Law},
    quantity::quantity,
};
use serde_json::Value;
use view::{Stamp, View};

fn append(v: &mut View, origin: &str, channel: &str, bytes: &[u8]) {
    let stamp = Stamp {
        monotonic_ns: v.cut_u64(),
        wall_ns: 1_797_134_400_000_000_000,
    };
    let seq = v.cut_u64();
    for ev in codec::decode_frame(origin, channel, "", 1, bytes).unwrap() {
        v.apply(seq, stamp, &ev);
    }
}
fn public() -> View {
    let mut v = View::new();
    let dir = codec::terms::locate_sources_dir().unwrap();
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .unwrap()
        .frames
    {
        append(&mut v, &f.origin, &f.channel, &f.payload);
    }
    v
}
fn q(x: &str) -> Q {
    quantity(x).unwrap()
}

#[test]
fn grade_asset_dispute_and_withdrawal_are_not_interchangeable() -> Result<(), String> {
    let mut view = public();
    append(
        &mut view,
        "kalshi",
        "rest/markets",
        include_bytes!("fixtures/kalshi_settled_markets.json"),
    );
    let mut c = Compiler::default();
    let listings = view.resolved_listings().collect::<Vec<_>>();
    assert_eq!(listings.len(), 3);
    for listing in &listings {
        let law = c.compile(&view, listing)?;
        let fix = view.payout_fix(&listing.agreement).ok_or("no grade")?;
        let buy = law.observed(fix, Side::Buy, &q("2"))?;
        let sell = law.observed(fix, Side::Sell, &q("2"))?;
        assert!(buy.amount.add(&sell.amount) == q("2"));
        assert!(buy.basis == fix.basis && buy.determination == fix.record);
        assert!(law.delivery(Side::Buy, &Q::one(), &q("0.5")).is_err());
        assert!(law.pay(Side::Buy, &Q::one(), &q("1.01")).is_err());
        assert!(law.pay(Side::Sell, &q("-1"), &q("0.2")).is_err());
        let mut other = fix.clone();
        other.listing = listings
            .iter()
            .find(|l| l.agreement != listing.agreement)
            .unwrap()
            .agreement
            .clone();
        assert!(law.observed(&other, Side::Buy, &Q::one()).is_err());
        let mut reviewed = fix.clone();
        reviewed.value = q("0.09");
        reviewed.basis = Some(FixBasis::Review);
        reviewed.preliminary = true;
        let result = law.observed(&reviewed, Side::Sell, &q("2"))?;
        assert!(
            result.amount == q("1.82")
                && result.basis == Some(FixBasis::Review)
                && result.preliminary
        );
        reviewed.disputed = true;
        assert!(law.observed(&reviewed, Side::Buy, &Q::one()).is_err());
        let mut invalid = listing.clone();
        invalid.records.clear();
        assert!(c.compile(&view, &invalid).is_err());
    }
    let witness = c.compile(&view, &listings[0])?.witnesses[0].clone();
    let replacement = view::RetainedSourceDocument::from_bytes(
        witness.version.source,
        b"changed publisher version".to_vec(),
    );
    let seq = view.cut_u64();
    view.apply(
        seq,
        Stamp {
            monotonic_ns: seq,
            wall_ns: 1_797_134_400_000_000_000,
        },
        &replacement.into_event(),
    );
    let fresh = view.listing(&listings[0].agreement).unwrap();
    assert!(c.compile(&view, &fresh).is_err());
    Ok(())
}

#[test]
fn physical_principal_is_not_a_terminal_payment() -> Result<(), String> {
    let mut view = public();
    let receipt: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .unwrap();
    append(
        &mut view,
        "coinbase",
        "rest/product",
        &serde_json::to_vec(&receipt["payload"]).unwrap(),
    );
    let listing = view.resolved_listings().next().unwrap();
    let law = Compiler::default().compile(&view, &listing)?;
    let Law::Exchange(exchange) = &law.law else {
        panic!("non-delivery")
    };
    assert!(exchange.quote == law.asset && exchange.quote != exchange.base);
    let long = law.delivery(Side::Buy, &q("2"), &q("50"))?;
    let short = law.delivery(Side::Sell, &q("2"), &q("50"))?;
    assert!(long.base == q("2") && long.quote == q("-100"));
    assert!(long.base.add(&short.base).is_zero() && long.quote.add(&short.quote).is_zero());
    assert!(law.pay(Side::Buy, &q("2"), &q("50")).is_err());
    Ok(())
}

#[test]
fn option_report_and_multiplier_belong_to_the_same_declared_series() -> Result<(), String> {
    let mut view = public();
    let mut rows = vec![];
    for line in include_str!("../../desk/src/economic/fixtures/option-series.jsonl").lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let bytes: Vec<u8> = serde_json::from_value(row["data"].clone()).unwrap();
        append(&mut view, "ibkr", "tws/v228", &bytes);
        rows.push(row);
    }
    let mut c = Compiler::default();
    let mut tested = (0, 0);
    for row in rows {
        let listing = view
            .resolved_listing_by_code("ibkr", row["key"].as_str().unwrap())
            .unwrap();
        let law = c.compile(&view, &listing)?;
        let m = law.measurement().ok_or("no measurement")?;
        let x = &m.normal.piece.start_knot;
        let amount = |z: &Q| law.measured(Side::Buy, &q("2"), &m.fixing, z);
        let mut foreign = m.fixing.clone();
        foreign.reference.push('!');
        assert!(law.measured(Side::Buy, &Q::one(), &foreign, x).is_err());
        if row["event"] == true {
            assert!(amount(x)? == q("2"));
            assert!(law.pay(Side::Sell, &Q::one(), &q("0.45"))? == q("0.55"));
            tested.0 += 1;
        } else {
            assert!(amount(x)?.is_zero());
            assert!(amount(&x.add(&Q::one()))? == q("20"));
            assert_eq!(law.schedule.payment_business_days, Some(1));
            assert!(law.pay(Side::Sell, &Q::one(), &q("20")).is_err());
            tested.1 += 1;
        }
    }
    assert_eq!(tested, (4, 2));
    Ok(())
}
