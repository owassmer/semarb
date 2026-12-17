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
use view::Stamp;

fn append(v: &mut view::Folded, origin: &str, channel: &str, bytes: &[u8]) {
    let stamp = Stamp {
        monotonic_ns: v.cut_u64(),
        wall_ns: 1_797_134_400_000_000_000,
    };
    let seq = v.cut_u64();
    for ev in codec::declared_frame(origin, channel, "", 1, bytes).unwrap() {
        v.apply(seq, stamp, &ev);
    }
}
fn public() -> view::Folded {
    let mut v = view::Folded::default();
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
fn offline_pinned_possession_is_neither_a_delivery_nor_an_override() -> Result<(), String> {
    use reading::{archive::Prior, outcome::Provenance};
    use std::sync::Arc;
    let dir = std::path::PathBuf::from(
        std::env::var_os("SEMARB_PRIOR")
            .ok_or("SEMARB_PRIOR names the pinned pre-tape issuer archive directory")?,
    );
    let before = 1_797_021_389_566_796_016;
    let prior = Arc::new(Prior::open(&dir, before)?);
    assert_eq!(
        reading::safetensors::hex(&prior.digest()),
        "1fd3d30a1a339481f69bdcec79ff682ddb453ed90dd6339d4ef52e302f939588"
    );
    assert!(Prior::open(&dir, prior.pin().available_ns - 1).is_err());
    let mut view = view::Folded::default();
    append(
        &mut view,
        "kalshi",
        "venue/terms",
        include_bytes!("../../../../rows/sources/kalshi.json"),
    );
    append(
        &mut view,
        "kalshi",
        "rest/markets",
        include_bytes!("../fixtures/kalshi_settled_markets.json"),
    );
    let mut compiler = Compiler::historical(prior.clone());
    let listing = view.resolved_listings().next().ok_or("no listing")?;
    let (term, _) = view
        .public_spec(&listing)?
        .ok_or("no declared specification")?;
    let c = term.provenance[0].clone();
    let mut foreign = c.clone();
    foreign.version.source = exact::name::Source::of(exact::name::Scoped::of(
        b"unrelated",
        c.version.source.id().code(),
    ));
    assert!(prior.document(&foreign, before).is_err());
    assert!(prior.document(&c, before - 1).is_err());
    assert!(Compiler::default().compile(&view, &listing).is_err());
    let law = compiler.compile(&view, &listing)?;
    assert!(law
        .witnesses
        .iter()
        .all(|w| matches!(&w.provenance,Provenance::Archived(pin) if pin==prior.pin())));
    let mut retry = Vec::new();
    // The wall clock is monotone inside one view. Reuse the warm compiler on
    // the earlier snapshot to check the boundary even after a successful read.
    let boundary = view.last_stamp().ok_or("missing clock")?.wall_ns + 1;
    let mut clocked = Compiler::historical(Arc::new(Prior::open(&dir, boundary)?));
    let mut at_start = view.clone();
    let seq = at_start.cut_u64();
    at_start.view.advance(seq, Stamp { wall_ns: boundary, monotonic_ns: seq });
    let current = at_start.listing(&listing.agreement).ok_or("missing strike")?;
    let warm = clocked.compile_tracking(&at_start, &current, &mut |v| retry.push(v.clone()))?;
    assert!(retry.is_empty());
    // A caller with its own copy must still prove the listing at this cut.
    let mut foreign = current.clone();
    foreign.records.clear();
    assert!(matches!(
        clocked.compile_tracking(&at_start, &foreign, &mut |v| retry.push(v.clone())),
        Err(why) if why == "foreign or stale listing"
    ));
    assert!(retry.is_empty());
    assert!(clocked.compile_tracking(&view, &listing, &mut |v| retry.push(v.clone())).is_err());
    assert!(retry.as_slice() == [c.version.clone()]);
    retry.clear();
    let again = clocked.compile_tracking(&at_start, &current, &mut |v| retry.push(v.clone()))?;
    assert!(Arc::ptr_eq(&warm.witnesses, &again.witnesses));
    assert!(retry.is_empty());

    // Keep the real pin and manifest intact while withholding only the archived bodies.
    let isolated = std::env::temp_dir().join(format!("semarb-prior-{}", std::process::id()));
    std::fs::create_dir(&isolated).unwrap();
    for name in ["pin.json", "manifest.json"] {
        std::fs::copy(dir.join(name), isolated.join(name)).unwrap();
    }
    let mut restoring = Compiler::historical(Arc::new(Prior::open(&isolated, before)?));
    assert!(restoring.compile_tracking(&view, &listing, &mut |v| retry.push(v.clone())).is_err());
    assert!(retry.as_slice() == [c.version.clone()]);
    retry.clear();
    let manifest: Value = serde_json::from_slice(&std::fs::read(isolated.join("manifest.json")).unwrap()).unwrap();
    for item in manifest["documents"].as_array().unwrap() {
        let name = item["file"].as_str().unwrap();
        if law.witnesses.iter().any(|w| w.version.digest.lower_hex() == item["sha256"].as_str().unwrap().as_bytes()) {
            std::fs::copy(dir.join(name), isolated.join(name)).unwrap();
        }
    }
    let restored = restoring.compile_tracking(&view, &listing, &mut |v| retry.push(v.clone()))?;
    assert!(retry.is_empty());
    assert!(restored.law == law.law && restored.passages() == law.passages());
    std::fs::remove_dir_all(isolated).unwrap();
    assert!(view.term_publication(&c).is_none());
    assert!(Compiler::default().compile(&view, &listing).is_err());
    let replace = |v: &mut view::Folded, raw: Vec<u8>| {
        let seq = v.cut_u64();
        let doc = view::RetainedSourceDocument::from_bytes(c.version.source.clone(), raw);
        v.apply(
            seq,
            Stamp {
                wall_ns: before,
                monotonic_ns: seq,
            },
            &doc.into_event(),
        );
    };
    let mut rival = view.clone();
    replace(&mut rival, b"a different version".to_vec());
    assert!(compiler
        .compile_tracking(&rival, &rival.listing(&listing.agreement).unwrap(), &mut |v| retry.push(v.clone()))
        .is_err());
    assert!(retry.is_empty());
    let mut worker = compiler.fork();
    let archived = view.clone();
    let seq = view.cut_u64();
    replace(&mut view, prior.document(&c, before)?.bytes().into());
    let current = view.listing(&listing.agreement).unwrap();
    let now = worker.compile(&view, &current)?;
    let cold = Compiler::historical(prior.clone()).compile(&view, &current)?;
    assert!(now.witnesses.iter().zip(&cold.witnesses[..]).all(|(a, b)|
        a.version == b.version && a.provenance == b.provenance));
    assert!(Arc::ptr_eq(&now.witnesses, &compiler.compile(&view, &current)?.witnesses));
    let earlier = compiler.compile(&archived, &listing)?;
    assert!(earlier.witnesses.iter().all(|w| matches!(w.provenance, Provenance::Archived(_))));
    assert!(!Arc::ptr_eq(&earlier.witnesses, &now.witnesses));
    assert!(
        matches!(&now.witnesses[0].provenance,Provenance::Recorded(record) if *record==exact::num::Mag::from_u64(seq))
    );
    Ok(())
}

#[test]
fn grade_asset_dispute_and_withdrawal_are_not_interchangeable() -> Result<(), String> {
    let mut view = public();
    append(
        &mut view,
        "kalshi",
        "rest/markets",
        include_bytes!("../fixtures/kalshi_settled_markets.json"),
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
    let mut worker = c.fork();
    let proof = c.compile(&view, &listings[0])?.witnesses;
    let parallel = worker.compile(&view, &listings[0])?;
    assert!(std::sync::Arc::ptr_eq(&proof, &parallel.witnesses));
    let mut term_cache = reading::outcome::TermCache::default();
    let in0 = reading::outcome::CompileInput::of_cached(&view, &listings[0], &mut term_cache)?;
    let in1 = reading::outcome::CompileInput::of_cached(&view, &listings[1], &mut term_cache)?;
    assert!(in0.shares_term(&in1), "listings citing the same contract spec share one Arc<SharedTerm>");
    term_cache.clear();
    let in0_rebuilt = reading::outcome::CompileInput::of_cached(&view, &listings[0], &mut term_cache)?;
    assert!(!in0.shares_term(&in0_rebuilt), "clearing the cache builds a fresh SharedTerm");
    let mut absent = view::Folded::default();
    append(&mut absent, "kalshi", "venue/terms", include_bytes!("../../../../rows/sources/kalshi.json"));
    append(&mut absent, "kalshi", "rest/markets", include_bytes!("../fixtures/kalshi_settled_markets.json"));
    let bare = absent.listing(&listings[0].agreement).unwrap();
    let missing = Compiler::default().compile(&absent, &bare).map(|_| ()).expect_err("no source");
    assert_eq!(worker.compile(&absent, &bare).map(|_| ()), Err(missing));
    let witness = proof[0].clone();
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
    let cold = Compiler::default().compile(&view, &fresh).map(|_| ()).expect_err("rival edition");
    assert_eq!(worker.compile(&view, &fresh).map(|_| ()), Err(cold.clone()));
    assert_eq!(c.compile(&view, &fresh).map(|_| ()), Err(cold));
    Ok(())
}

#[test]
fn physical_principal_is_not_a_terminal_payment() -> Result<(), String> {
    let mut view = public();
    let receipt: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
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
    for line in include_str!("../fixtures/option-series.jsonl").lines() {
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
        let evidence = law.fixing.as_ref().ok_or("no published fixing")?;
        assert_eq!(law.cut, view.cut_u64());
        assert!(evidence.unit_registry.is_some());
        let passages = law.passages();
        assert!(law.witnesses.iter().flat_map(|w| &w.passages).all(|p| passages.contains(p)));
        assert!(passages.len() > law.witnesses[0].passages.len());
        assert!(evidence.observation.provenance.iter()
            .chain(evidence.observation.operators.iter().flat_map(|op| &op.provenance))
            .all(|citation| law.witnesses.iter().any(|w| w.version == citation.version)));
        let m = law.measurement().ok_or("no measurement")?;
        let x = &m.normal.piece.start_knot;
        let view::terms::PaysOn::Observation(fixing) = &m.pays_on else {
            return Err("an IBKR measured term names its published observation".into());
        };
        assert!(evidence.observation.fix(&listing)? == *fixing);
        let amount = |z: &Q| law.measured(Side::Buy, &q("2"), &m.pays_on, z);
        let mut foreign = fixing.clone();
        foreign.series.id.push('!');
        let foreign = view::terms::PaysOn::Observation(foreign);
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

#[test]
fn index_windows_pay_on_their_own_qualified_chainlink_mid() -> Result<(), String> {
    use view::terms::PaysOn;

    let mut view = public();
    let page: Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/polymarket-us/catalog/equity_windows.json"
    )).unwrap();
    let markets = &page["payload"];
    append(&mut view, "polymarket-us", "rest/markets", &serde_json::to_vec(markets).unwrap());
    let manifest: Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/sources/manifest.json"
    )).unwrap();
    let mut compiler = Compiler::default();
    let mut prior = None;
    for market in markets["markets"].as_array().unwrap() {
        let slug = market["slug"].as_str().unwrap();
        let listing = view.resolved_listing_by_code("polymarket-us", slug).unwrap();
        assert!(compiler.compile(&view, &listing)?.measurement().is_none());
        let url = market["contractTermsUrl"].as_str().unwrap();
        let source = manifest["documents"].as_array().unwrap().iter()
            .find(|entry| entry["url"] == url).unwrap();
        let body = std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/sources").join(source["file"].as_str().unwrap())).unwrap();
        append(&mut view, "issuer", "http/governing", &super::live::governing_record(url, &body));
        let listing = view.resolved_listing_by_code("polymarket-us", slug).unwrap();
        let law = compiler.compile(&view, &listing).map_err(|e| format!("{slug} {e}"))?;
        let award = law.measurement().ok_or_else(|| format!("{slug} unbound, {} obligations", listing.obligations.len()))?;
        let PaysOn::Observation(fixing) = &award.pays_on else {
            return Err("index has no identified series".into());
        };
        let series = format!("({})", fixing.series.id);
        let description = market["description"].as_str().unwrap();
        assert!(description.split_whitespace().any(|word| word == series), "{slug}");
        assert_eq!(fixing.operators.len(), 2);
        let opening = q(market["assetPriceTerms"]["priceToBeat"]["value"].as_str().unwrap());
        assert!(award.normal.piece.start_knot == opening);
        assert!(award.determination == Some((Q::zero(), Q::one())));
        let paid = |price: &Q| law.measured(Side::Buy, &Q::one(), &award.pays_on, price);
        assert!(paid(&opening.sub(&q("0.01")))?.is_zero());
        assert!(paid(&opening)? == Q::one());
        assert!(paid(&opening.add(&q("0.01")))? == Q::one());
        if let Some(other) = prior {
            assert!(law.measured(Side::Buy, &Q::one(), &other, &opening).is_err());
        }
        prior = Some(award.pays_on.clone());
    }
    let mut revised = markets["markets"][0].clone();
    let slug = revised["slug"].as_str().unwrap().to_owned();
    let stamped = revised["assetPriceTerms"]["priceToBeat"].take();
    revised["assetPriceTerms"]["pendingPriceToBeat"] = stamped;
    let replace = |view: &mut view::Folded, market: &Value| {
        let page = serde_json::json!({"market": market});
        append(view, "polymarket-us", "rest/markets", &serde_json::to_vec(&page).unwrap());
        view.resolved_listing_by_code("polymarket-us", &slug).unwrap()
    };
    let pending = replace(&mut view, &revised);
    assert!(compiler.compile(&view, &pending)?.measurement().is_none());
    revised = markets["markets"][0].clone();
    revised["assetPriceTerms"]["priceDecimals"] = 3.into();
    let wrong = replace(&mut view, &revised);
    assert!(compiler.compile(&view, &wrong).is_err());
    let restored = replace(&mut view, &markets["markets"][0]);
    assert!(compiler.compile(&view, &restored)?.measurement().is_some());

    // Original gateway.polymarket.us/v1/market/slug/{slug} responses,
    // 2026-12-16 UTC. The previous Japan daily had resolved at this cut.
    let mut up = 0;
    let mut down = 0;
    for line in include_str!("../fixtures/pmus-equity-settled.jsonl").lines() {
        let page: Value = serde_json::from_str(line).unwrap();
        let slug = page["market"]["slug"].as_str().unwrap();
        append(&mut view, "polymarket-us", "rest/markets", line.as_bytes());
        let listing = view.resolved_listing_by_code("polymarket-us", slug).ok_or("missing settled listing")?;
        let law = compiler.compile(&view, &listing)?;
        let award = law.measurement().ok_or("unbound settled index")?;
        let grade = view.payout_fix(&listing.agreement).ok_or("no venue grade")?;
        let reported = grade.stated_underlying.as_ref().and_then(|s| s.value.as_ref()).ok_or("no close")?;
        let paid = law.measured(Side::Buy, &Q::one(), &award.pays_on, reported)?;
        assert!(paid == law.observed(grade, Side::Buy, &Q::one())?.amount, "{slug}");
        assert!(paid.add(&law.observed(grade, Side::Sell, &Q::one())?.amount) == Q::one());
        if paid.is_zero() {
            down += 1;
        } else {
            up += 1;
        }
    }
    assert_eq!((up, down), (3, 7));
    Ok(())
}

#[test]
fn coinbase_cde_futures_compile_linear_settlement_with_per_product_contract_size_and_refuse_missing_size() -> Result<(), String> {
    let mut view = public();
    let raw = include_bytes!(
        "../../../../rows/evidence/sources/0d01c7258d9488bb038e88ec2e5fa33787e2275f024509fd6212117b578a0ae2.json"
    );
    append(&mut view, "coinbase", "rest/products", raw);
    let products: Value = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
    let list = products["products"]
        .as_array()
        .ok_or("missing products array")?;
    assert!(!list.is_empty());

    let mut compiler = Compiler::default();
    let mut compiled = 0usize;
    for prod in list {
        let pid = prod["product_id"].as_str().ok_or("missing product_id")?;
        let listing = view
            .resolved_listing_by_code("coinbase", pid)
            .ok_or_else(|| format!("missing CDE listing {pid}"))?;
        let settlement = compiler
            .compile(&view, &listing)
            .map_err(|e| format!("CDE future {pid} failed Settlement::compile: {e}"))?;
        let expected_size = q(prod["future_product_details"]["contract_size"]
            .as_str()
            .ok_or("missing contract_size")?);
        match &settlement.law {
            Law::Premium {
                multiplier,
                measured,
            } => {
                assert!(
                    *multiplier == expected_size,
                    "{pid}: multiplier mismatch"
                );
                assert!(
                    measured.upper.is_none(),
                    "{pid}: linear future must keep unbounded upside"
                );
                let paid = settlement.measured(Side::Buy, &Q::one(), &measured.pays_on, &q("50000"))?;
                assert!(
                    paid == expected_size.mul(&q("50000")),
                    "{pid}: linear settlement payout at $50,000"
                );
                let at_zero = settlement.measured(Side::Buy, &Q::one(), &measured.pays_on, &Q::zero())?;
                assert!(at_zero.is_zero(), "{pid}: zero underlying pays $0");
            }
            Law::Complement { .. } | Law::Exchange(_) => {
                return Err(format!("{pid}: expected Law::Premium linear future"));
            }
        }
        assert!(settlement.quotation_multiplier.as_ref() == Some(&expected_size));
        compiled += 1;
    }
    assert_eq!(compiled, list.len());

    // Adversarial control: omitting `contract_size` on a FUTURE product fails closed
    // (never falls back to 1).
    let mut missing = list[0].clone();
    missing["product_id"] = "NOSIZE-24DEC26-CDE".into();
    missing["future_product_details"]["contract_size"] = Value::Null;
    let body = serde_json::to_vec(&serde_json::json!({ "products": [missing] }))
        .map_err(|e| e.to_string())?;
    append(&mut view, "coinbase", "rest/products", &body);
    let broken = view
        .resolved_listing_by_code("coinbase", "NOSIZE-24DEC26-CDE")
        .ok_or("missing NOSIZE listing")?;
    assert!(
        compiler.compile(&view, &broken).is_err(),
        "CDE future without contract_size must fail closed"
    );
    Ok(())
}
