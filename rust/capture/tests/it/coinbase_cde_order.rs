//! Coinbase US CFTC (`CDE`) futures end-to-end order custody verification on the recorded
//! `tape-20261214T0615Z-coinbase` account extract (ACCEPTANCE B1/B2/C3).
//!
//! Coinbase holds futures buying power (`$104.99`) on `<account>:fcm`, linked to the HTTP
//! credential's primary account (`<account>`) by a declared `AccountFact::Recourse` edge.
//! This control verifies that:
//! - `wire_request` + `admit` route a `BuyLong` `SHP-20DEC30-CDE` (`contract_size = 10000`,
//!   notional `$33.00`) order cleanly against `<account>:fcm` via the declared `Recourse` link,
//!   without leaking an `"account"` key into Coinbase's HTTP POST JSON body;
//! - an oversized `CDE` buy exceeding `$104.99` is refused (`insufficient_buying_power`);
//! - a short `CDE` future (`SellLong`) is refused (`unbounded_short_derivative`);
//! - an unlinked foreign account is refused (`account_mismatch`);
//! - sending the same order against the spot account (`$0.16` USD) is refused
//!   (`insufficient_buying_power`).

use capture::orders::{admit, admit_with_overlay, wire_request, Local, PendingIntent};
use exact::decimal::{read as read_decimal, Exponents};
use exact::name::{Agreement, Quantity, Scoped};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue};
use intake::Fold;
use tape::record::{decode_body, Envelope};
use view::{Act, Event, OrderIntent, OrderRequest, Stamp};

const RECORDS: &str = "tape-20261214T0615Z-coinbase/records.bin";
const CDE_PRODUCT: &str = "SHP-20DEC30-CDE";

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn dec(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::None).expect("exact decimal")
}

fn records() -> Vec<Envelope> {
    let bytes = evidence::read(RECORDS);
    let mut envelopes = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let length = bytes.get(at..at + 4).expect("a record length");
        let length = u32::from_le_bytes(<[u8; 4]>::try_from(length).expect("four bytes"));
        let length = usize::try_from(length).expect("a length fits usize");
        let body = bytes.get(at + 4..at + 4 + length).expect("a whole record body");
        envelopes.push(decode_body(body).expect("a record the tape wrote"));
        at += 4 + length;
    }
    envelopes
}

#[test]
fn coinbase_cde_future_routes_through_recourse_subaccount_and_enforces_bounds() {
    let records = records();
    let last_wall = records.last().expect("at least one record").stamp.wall_ns;
    let last_mono = records.last().expect("at least one record").stamp.monotonic_ns;
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records {
        let _ = fold.take(envelope);
    }

    // Identify the real spot credential account and its recourse-linked FCM futures account.
    let (spot_account, fcm_account) = {
        let view = fold.view();
        let spot = view
            .accounts()
            .values()
            .find(|ledger| {
                ledger.origin == "coinbase"
                    && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
            })
            .expect("the recorded Coinbase spot USDC ledger")
            .account
            .clone();
        let fcm = view
            .accounts()
            .values()
            .find(|ledger| ledger.origin == "coinbase" && ledger.account != spot)
            .expect("the recorded Coinbase FCM futures ledger")
            .account
            .clone();
        assert!(
            view.has_recourse_link("coinbase", &spot, &fcm),
            "FCM account must be linked to spot account by AccountFact::Recourse"
        );
        assert!(
            !view.has_recourse_link("coinbase", &spot, "unlinked-account"),
            "an unrelated account must not have a recourse link"
        );
        (spot, fcm)
    };

    let cde_listing = fold
        .view()
        .resolved_listing_by_code("coinbase", CDE_PRODUCT)
        .expect("SHP-20DEC30-CDE declared on the recorded tape")
        .agreement;

    // Seed FCM account fee tier terms (`taker_fee_rate = 0.0005`, `maker_fee_rate = 0.0002`, as
    // returned by GET /api/v3/brokerage/transaction_summary?product_type=FUTURE&product_venue=FCM)
    // and an authoritative full L2 book on `SHP-20DEC30-CDE`.
    let stamp = Stamp {
        wall_ns: last_wall,
        monotonic_ns: last_mono,
    };
    seed_fee_tier(&mut fold, &fcm_account, stamp, "0.0005", "0.0002");
    let book_cut = fold.view().cut_u64() + 1;
    fold.folded_mut().apply(
        book_cut,
        stamp,
        &Event::BookSnapshot {
            stream_id: 77,
            origin: "coinbase".to_owned(),
            listing: cde_listing.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: dec("0.0032"),
                qty: dec("50"),
            }],
            asks: vec![BookLevel {
                price: dec("0.0033"),
                qty: dec("50"),
            }],
            sequence: Some(1),
        },
    );

    let folded = fold.folded();
    let local = Local {
        wall_ns: last_wall,
        monotonic_ns: last_mono,
        host: None,
        credential_account: spot_account.as_str().into(),
        credentialed: true,
        sessions: Default::default(),
    };
    let deadline = last_mono + 60_000_000_000;

    let make_req = |id: &str, account: Option<String>, intent: OrderIntent, qty: &str| OrderRequest {
        client_order_id: id.to_owned(),
        origin: "coinbase".to_owned(),
        account,
        act: Act::Enter {
            listing: cde_listing.clone(),
            intent,
            quantity: dec(qty),
            limit: dec("0.0033"),
            immediate: false,
            post_only: false,
        },
        deadline_monotonic_ns: deadline,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };

    // Positive: 1 contract of SHP-20DEC30-CDE (`contract_size = 10000`, notional $33.00 + fee)
    // routes to `<spot>:fcm` via declared Recourse, keeps Coinbase HTTP body clean, and admits
    // against `$104.99` `futures_buying_power`.
    let listing = folded.view.listing(&cde_listing).expect("future terms");
    let at = view::terms::utc_from_wall_ns(stamp.wall_ns);
    let choose = |accounts| intake::clearing::clearing_account(
        &folded.view, "coinbase", &listing, &at, accounts,
    );
    let selected = choose([spot_account.as_str(), fcm_account.as_str()]).expect("declared clearing route");
    assert_eq!(selected, fcm_account);
    assert_eq!(choose([fcm_account.as_str(), spot_account.as_str()]), Ok(selected));
    assert!(choose([spot_account.as_str(), spot_account.as_str()]).is_err());
    let req_ok = make_req("cde-buy-1", Some(selected.to_owned()), OrderIntent::BuyLong, "1");
    let wire_ok = wire_request(folded, &req_ok, &local).expect("wire_request builds CDE order");
    assert_eq!(wire_ok["account"].as_str(), Some(fcm_account.as_str()));
    assert!(
        wire_ok["body"].get("account").is_none(),
        "Coinbase HTTP POST body must not contain an account key"
    );
    assert_eq!(wire_ok["body"]["product_id"].as_str(), Some(CDE_PRODUCT));
    assert_eq!(wire_ok["body"]["side"].as_str(), Some("BUY"));
    let admitted = admit(folded, &wire_ok, &local).expect("CDE BuyLong admitted on FCM pool");
    assert_eq!(admitted.account, fcm_account);
    // 1 * 10000 * 0.0033 = 33.00, and the fee is 5 bps of it ($0.0165) plus the exchange's $0.10
    // and the clearing house's $0.01 for the one contract, $0.1265, up to the cent: $33.13.
    assert!(
        admitted.effective_debit == dec("33.13"),
        "unexpected CDE debit: {}",
        admitted.worst_debit
    );

    // A wallet order not yet reflected in the fold can consume FCM collateral.
    // Its final rejection releases that exposure immediately.
    let mut pending = PendingIntent {
        seq: folded.view.cut_u64(),
        origin: "coinbase".into(),
        account: spot_account.clone(),
        client_order_id: "wallet-buy".into(),
        asset: exact::name::Asset::of(Scoped::of(b"asset", b"USDC")),
        worst_debit: dec("100"),
        listing_code: None,
        position: None,
        liquidity: None,
        released: false,
        acted: false,
    };
    let Err(blocked) = admit_with_overlay(folded, std::slice::from_ref(&pending), &wire_ok, &local) else {
        panic!("wallet and FCM spent the same collateral");
    };
    assert_eq!(blocked.reason, "pending_shared_collateral");
    // Once the WAL enters custody, the overlay disappears. A lost reply
    // and a stale refusal must leave exactly the same collateral blocked.
    let mut committed = folded.clone();
    committed.apply(book_cut + 1, stamp, &Event::OrderSubmitted {
        origin: pending.origin.clone(),
        account: pending.account.clone(),
        client_order_id: pending.client_order_id.clone(),
        asset: pending.asset.clone(),
        worst_debit: pending.worst_debit.clone(),
        worst_loss: pending.worst_debit.clone(),
        listing: None,
        order_intent: None,
        body_sha256: None,
        body_bytes: 0,
        governing_term_sources: Vec::new(),
    });
    let dispatch = |outcome| Event::OrderDispatched {
        origin: pending.origin.clone(),
        account: pending.account.clone(),
        client_order_id: pending.client_order_id.clone(),
        outcome,
    };
    use view::DispatchOutcome::{VenueRejected, WireUncertain};
    let mut refused = committed.clone();
    refused.apply(book_cut + 2, stamp, &dispatch(VenueRejected));
    assert!(admit(&refused, &wire_ok, &local).is_ok());
    committed.apply(book_cut + 2, stamp, &dispatch(WireUncertain));
    committed.apply(book_cut + 3, stamp, &dispatch(VenueRejected));
    let Err(blocked) = admit(&committed, &wire_ok, &local) else {
        panic!("WAL fold freed collateral after an uncertain write");
    };
    assert_eq!(blocked.reason, "pending_shared_collateral");
    pending.released = true;
    assert!(admit_with_overlay(folded, &[pending], &wire_ok, &local).is_ok());

    // Adversarial 1: 4 contracts ($132.52 > $104.99 futures_buying_power) -> insufficient_buying_power.
    let req_big = make_req("cde-buy-4", Some(fcm_account.clone()), OrderIntent::BuyLong, "4");
    let wire_big = wire_request(folded, &req_big, &local).expect("wire_request builds 4-lot");
    let Err(big_refusal) = admit(folded, &wire_big, &local) else {
        panic!("4-lot CDE buy exceeding $104.99 must be refused");
    };
    assert_eq!(big_refusal.reason, "insufficient_buying_power");

    // Adversarial 2: short CDE future (SellLong) -> unbounded_short_derivative.
    let req_short = make_req("cde-sell-1", Some(fcm_account), OrderIntent::SellLong, "1");
    let Err(short_refusal) = wire_request(folded, &req_short, &local) else {
        panic!("unbounded short CDE future must be refused");
    };
    assert_eq!(short_refusal.reason, "unbounded_short_derivative");

    // Adversarial 3: unrelated foreign account -> account_mismatch.
    let req_foreign = make_req(
        "cde-foreign",
        Some("unlinked-account".to_owned()),
        OrderIntent::BuyLong,
        "1",
    );
    let Err(foreign_refusal) = wire_request(folded, &req_foreign, &local) else {
        panic!("unlinked account must be refused");
    };
    assert_eq!(foreign_refusal.reason, "account_mismatch");

    // Adversarial 4: sending against the spot account ($0.16 USD) -> insufficient_buying_power.
    let req_spot = make_req("cde-spot", None, OrderIntent::BuyLong, "1");
    let wire_spot = wire_request(folded, &req_spot, &local).expect("wire_request builds on spot");
    let Err(spot_refusal) = admit(folded, &wire_spot, &local) else {
        panic!("spot $0.16 USD must not fund $33 CDE order");
    };
    assert_eq!(spot_refusal.reason, "insufficient_buying_power");
}

/// The account's fee tier on `account`, as transaction_summary states it.
fn seed_fee_tier(fold: &mut Fold, account: &str, stamp: Stamp, taker: &str, maker: &str) {
    let cut = fold.view().cut_u64() + 1;
    let rate = |code: &[u8], value: &str| Param {
        quantity: Quantity::of(Scoped::of(b"term", code)),
        value: ParamValue::Scalar { value: dec(value) },
    };
    fold.folded_mut().apply(
        cut,
        stamp,
        &Event::AccountTerms {
            replace_scope: true,
            origin: "coinbase".to_owned(),
            account: account.to_owned(),
            scope: Agreement::of(Scoped::of(b"account", b"terms")),
            params: vec![rate(b"taker_fee_rate", taker), rate(b"maker_fee_rate", maker)],
        },
    );
}

/// Every CDE future the account lists is priced by one law at the order boundary and at the
/// desk, `ResolvedVenueTerms::spot_reserve`, which counts the listing's contracts: the exchange's
/// and the clearing house's fees are charged per contract whatever a contract delivers (SHP's
/// 10,000 units, BIP's 0.01 BTC), where the boundary had charged them per unit delivered.
#[test]
fn every_cde_future_is_priced_by_one_law_at_the_boundary_and_the_desk() {
    let records = records();
    let last = records.last().expect("at least one record");
    let stamp = Stamp {
        wall_ns: last.stamp.wall_ns,
        monotonic_ns: last.stamp.monotonic_ns,
    };
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records {
        let _ = fold.take(envelope);
    }
    let (spot, fcm) = {
        let view = fold.view();
        let ledgers = view.accounts();
        let spot = ledgers
            .values()
            .find(|ledger| {
                ledger.origin == "coinbase"
                    && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
            })
            .expect("the recorded Coinbase spot ledger")
            .account
            .clone();
        let fcm = ledgers
            .values()
            .find(|ledger| ledger.origin == "coinbase" && ledger.account != spot)
            .expect("the recorded Coinbase FCM ledger")
            .account
            .clone();
        (spot, fcm)
    };
    assert!(spot != fcm);
    // The FCM sub-account's tier as transaction_summary states it at product_venue FCM
    // (rows/evidence/fixtures/coinbase/account/rest_transaction_summary_fcm.json).
    seed_fee_tier(&mut fold, &fcm, stamp, "0.001", "0.00095");
    let folded = fold.folded();
    let view = &folded.view;
    let at = view::terms::utc_from_wall_ns(stamp.wall_ns);
    let contracts = dec("3");
    let body = |code: &str, limit: &str| {
        serde_json::json!({
            "product_id": code,
            "side": "BUY",
            "order_configuration": {
                "limit_limit_gtc": { "base_size": "3", "limit_price": limit }
            }
        })
    };

    let mut priced = Vec::new();
    let mut closed = 0;
    for listing in view.resolved_listings() {
        if !listing.belongs_to("coinbase") {
            continue;
        }
        let code = String::from_utf8(listing.agreement.id().code().to_vec()).expect("a product id");
        let product_type = view.listing_param_quantity("coinbase", &code, b"product_type");
        if product_type.as_deref() != Some(b"FUTURE".as_slice()) {
            continue;
        }
        let tags = codec::order_wire::decode_order_wire("coinbase", &body(&code, "1"), folded)
            .expect("a Coinbase order decodes")
            .tags;
        let terms = match view.resolve_venue_terms("coinbase", &fcm, &code, None, &tags, &at) {
            Ok(terms) => terms,
            Err(reason) => panic!("{code}: a CDE future resolves on the FCM account: {reason}"),
        };
        assert!(
            terms.fee_term_roles.contains_key("coinbase.cde_taker_fee"),
            "{code}: the CDE term prices every CDE future"
        );
        // A thousand price steps: a limit the listing admits.
        let limit = terms.price_tick.to_q().mul(&dec("1000"));
        let order = body(
            &code,
            &codec::order_wire::format_q_decimal_ceil(&limit, 18).expect("a decimal"),
        );
        let bounds = capture::orders::recompute_wire_order_bounds_at(
            Some(folded),
            "coinbase",
            &fcm,
            "POST",
            "/api/v3/brokerage/orders",
            Some(&order),
            &at,
        );
        let wire = codec::order_wire::decode_order_wire("coinbase", &order, folded)
            .expect("the order decodes");
        if let Err(reason) = wire.check_conditions(&terms) {
            // Closed to order entry at the tape's time: the boundary refuses it for that.
            assert!(bounds == Err(reason), "{code}: refused as its conditions state");
            closed += 1;
            continue;
        }
        let (debit, loss) = match bounds {
            Ok(pair) => pair,
            Err(reason) => panic!("{code}: the boundary prices the order: {reason}"),
        };
        let schedules = terms.fee_schedules(false, false).expect("both roles' schedules");
        let reserve = match terms.spot_reserve(
            exact::schema::Side::Buy,
            &contracts,
            &limit,
            &schedules,
            &exact::opt::Opt::None,
        ) {
            exact::opt::Opt::Some { value } => value,
            exact::opt::Opt::None => panic!("{code}: the desk's law prices the order"),
        };
        assert!(reserve.base.is_zero());
        assert!(debit == reserve.quote && loss == debit, "{code}: the boundary holds what the desk holds");
        // The fee is the rate's part plus $0.10 and $0.01 a contract, each contract's sum up to
        // the cent: at least $0.11 and at most a cent over the rate's part and $0.11, a contract.
        let principal = exact::amount::Rounding::Up.apply(
            &terms.balance_grid,
            &contracts.mul(&terms.contract_size).mul(&limit),
        );
        let fee = debit.sub(&principal);
        let least = contracts.mul(&dec("0.11"));
        let most = contracts.mul(&dec("0.001").mul(&terms.contract_size).mul(&limit).add(&dec("0.12")));
        assert!(
            !fee.sub(&least).is_negative() && !most.sub(&fee).is_negative(),
            "{code}: $0.11 a contract, whatever a contract delivers"
        );
        priced.push(code);
    }
    assert!(priced.len() + closed > 2);
    assert!(priced.iter().any(|code| code == CDE_PRODUCT));
    assert!(priced.iter().any(|code| code == "BIP-20DEC30-CDE"));
}

#[test]
fn coinbase_cde_custody_mode_matches_full_fold_bounds_while_dropping_other_products() {
    let records = records();
    let last_wall = records.last().expect("at least one record").stamp.wall_ns;
    let last_mono = records.last().expect("at least one record").stamp.monotonic_ns;

    let mut full = Fold::declared().expect("checked-in declarations");
    full.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records {
        let _ = full.take(envelope);
    }
    let full_listings = full.view().listings().len();
    assert!(full_listings > 1, "expected multiple Coinbase products in recorded extract");

    let cde_listing = full
        .view()
        .resolved_listing_by_code("coinbase", CDE_PRODUCT)
        .expect("recorded CDE product")
        .agreement;
    let mut custody = Fold::declared_custody().expect("checked-in declarations");
    custody
        .load_default_venue_terms()
        .expect("published declarations and their documents");
    for ancestor in full.view().agreement_lineage(&cde_listing) {
        custody.folded_mut().pin_listing(&ancestor);
    }
    for envelope in &records {
        let _ = custody.take(envelope);
    }
    assert!(
        custody.view().listing(&cde_listing).is_some(),
        "pinned CDE product must be held in custody mode"
    );
    assert!(
        custody.view().listings().len() <= 2 && custody.view().listings().len() < full_listings,
        "custody mode must drop unpinned Coinbase products (held {} vs full {full_listings})",
        custody.view().listings().len()
    );
    for l in custody.view().listings() {
        assert!(custody.view().is_pinned(&l.agreement), "every kept listing must be pinned");
    }
    assert_eq!(custody.market().book_count(), 0);
    custody.view().check_laws().expect("custody check_laws");

    let spot_account = custody
        .view()
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "coinbase" && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
        })
        .expect("Coinbase spot ledger")
        .account
        .clone();
    let fcm_account = custody
        .view()
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "coinbase" && ledger.account != spot_account)
        .expect("Coinbase FCM ledger")
        .account
        .clone();

    let stamp = Stamp { wall_ns: last_wall, monotonic_ns: last_mono };
    seed_fee_tier(&mut full, &fcm_account, stamp, "0.001", "0.00095");
    seed_fee_tier(&mut custody, &fcm_account, stamp, "0.001", "0.00095");
    let local = Local {
        wall_ns: last_wall,
        monotonic_ns: last_mono,
        host: None,
        credential_account: spot_account.into(),
        credentialed: true,
        sessions: Default::default(),
    };

    let req = OrderRequest {
        client_order_id: "cde-custody-buy-1".to_owned(),
        origin: "coinbase".to_owned(),
        account: Some(fcm_account.clone()),
        act: Act::Enter {
            listing: cde_listing.clone(),
            intent: OrderIntent::BuyLong,
            quantity: dec("1"),
            limit: dec("0.0033"),
            immediate: false,
            post_only: true,
        },
        deadline_monotonic_ns: last_mono + 60_000_000_000,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    let wire_full = wire_request(full.folded(), &req, &local).expect("full wire_request");
    let wire_cust = wire_request(custody.folded(), &req, &local).expect("custody wire_request");
    assert_eq!(wire_full, wire_cust);

    // Resting post-only orders need no market book; admit on full vs custody must agree exactly.
    let admit_full = admit(full.folded(), &wire_full, &local).expect("full admit");
    let admit_cust = admit(custody.folded(), &wire_cust, &local).expect("custody admit");
    assert_eq!(admit_full.account, admit_cust.account);
    assert!(admit_full.effective_debit == admit_cust.effective_debit);
    assert!(admit_full.worst_debit == admit_cust.worst_debit);
    assert!(admit_full.worst_loss == admit_cust.worst_loss);
    assert!(
        full.view().current_utc() == custody.view().current_utc(),
        "stamp parity at {last_wall}"
    );

    // Also verify durable `capture:custody/pin-listing` on a zero-catalog cold custody fold
    // produces byte-identical `wire_request` and exact `admit` bounds as the full catalog fold!
    let cde_pin = full
        .view()
        .extract_pin_listing("coinbase", &cde_listing, [0x11u8; 32], None)
        .expect("the CDE pin's documents are read")
        .expect("extract CDE PinListing");
    let mut pin_custody = Fold::declared_custody().expect("declared_custody");
    pin_custody
        .load_default_venue_terms()
        .expect("default venue terms");
    let mut max_seq = 0u64;
    let mut last_ts = tape::clock::Stamp { wall_ns: 0, monotonic_ns: 0 };
    for env in &records {
        max_seq = max_seq.max(env.seq.0);
        last_ts = env.stamp;
        let is_catalog = matches!(
            &env.record,
            tape::record::Record::Frame { origin, channel, .. }
                if origin == "coinbase" && (channel == "rest/products" || channel == "rest/product_book")
        );
        if !is_catalog {
            let _ = pin_custody.take(env);
        }
    }
    let pin_out = pin_custody.take(&tape::record::Envelope {
        seq: tape::record::Seq(max_seq + 1),
        stamp: last_ts,
        record: intake::pin::encode_record(&cde_pin),
    });
    assert!(pin_out.decode_error.is_none());
    seed_fee_tier(&mut pin_custody, &fcm_account, stamp, "0.001", "0.00095");
    let wire_pin = wire_request(pin_custody.folded(), &req, &local).expect("pin wire_request");
    assert_eq!(wire_full, wire_pin);
    let admit_pin = admit(pin_custody.folded(), &wire_pin, &local).expect("pin admit");
    assert_eq!(admit_full.account, admit_pin.account);
    assert!(admit_full.effective_debit == admit_pin.effective_debit);
    assert!(admit_full.worst_debit == admit_pin.worst_debit);
    assert!(admit_full.worst_loss == admit_pin.worst_loss);
}

#[test]
fn recorded_book_capacity_survives_freezes_and_reach_changes_without_depth_duplication() {
    use exact::schema::Side;
    use std::sync::Arc;
    use tape::record::{Direction, Record, Seq};
    use view::liquidity::{DepthIndex, LiquidityInventory, NativeRouteKey, OrderReach};

    let mut fold = Fold::declared().expect("checked-in declarations");
    let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let declarations = intake::provenance::load_scoped_bundle(&sources, |name| name == "coinbase")
        .expect("recorded Coinbase terms")
        .frames;
    let product: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    )).unwrap();
    let snapshot = include_bytes!("../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
    let frames = declarations.into_iter().map(|f| (f.origin, f.channel, 200, f.payload));
    for (origin, channel, kind, payload) in frames.chain([
        ("coinbase".into(), "rest/product".into(), 200, serde_json::to_vec(&product["payload"]).unwrap()),
        ("coinbase".into(), "ws/advanced".into(), 1, snapshot.to_vec()),
    ]) {
        let cut = fold.view().cut_u64();
        let step = fold.take(&Envelope {
            seq: Seq(cut),
            stamp: tape::clock::Stamp {
                wall_ns: 1_796_961_337_917_580_000 + cut,
                monotonic_ns: cut,
            },
            record: Record::Frame {
                stream_id: 1,
                origin,
                channel,
                account: String::new(),
                direction: Direction::In,
                kind,
                payload,
            },
        });
        if let Some(error) = step.decode_error {
            panic!("receipt {cut}: {error}");
        }
    }
    let folded = fold.folded_mut();
    let listing = folded.view.resolved_listing_by_code("coinbase", "BTC-USD").unwrap().agreement;
    let at = folded.view.current_utc().unwrap();
    let clocks = view::market::MarketClocks::at(&folded.market, folded.cut_u64());
    let book = folded.market.book("coinbase", &listing).unwrap();
    let name = ("coinbase".to_owned(), view::scoped_key(listing.id()));
    let raw = book.updated_at.monotonic_ns;
    let publication = |epoch, cut| clocks.publication(&name, book.stream_id, raw, epoch, cut);
    assert_eq!(clocks.observed(&name), Some(raw));
    assert_eq!(publication(book.epoch, book.cut + 1), Some(raw));
    assert_eq!(publication(book.epoch, book.cut), None);
    assert_eq!(publication(book.epoch + 1, book.cut + 1), None);
    let mut index = DepthIndex::default();
    let mut freeze = |reaches: Option<Vec<Option<OrderReach>>>| {
        let slots = folded.market.take_changed_slots();
        let orders = reaches.into_iter().map(|r| ("coinbase".into(), listing.clone(), r));
        index.snapshot(&folded.view, &folded.market, &at, &slots, orders)
    };
    let initial = freeze(Some(vec![None, None]));
    let warm = freeze(None);
    assert!(Arc::ptr_eq(&initial, &warm));
    let buy_only = freeze(Some(vec![Some(OrderReach { buy: Q::one(), sell: Q::zero() })]));
    let removed = freeze(Some(vec![]));
    let cold = LiquidityInventory::for_orders(folded, &at, [("coinbase".into(), listing.clone())]);
    for (side, price, qty) in [
        (Side::Buy, "46517.37", "0.29960809"),
        (Side::Sell, "46517.36", "0.00446767"),
    ] {
        let key = NativeRouteKey {
            origin: "coinbase".into(), listing: listing.clone(), side, price: dec(price),
        };
        let id = initial.route_id(&key).unwrap();
        let route = initial.route_capacity(id).unwrap();
        let capacity = initial.resource_capacity(route.resource_id).unwrap();
        assert!(route.capacity == dec(qty) && capacity.capacity == route.capacity);
        assert!(cold.route_capacity(cold.route(&key).unwrap().id).unwrap().capacity == route.capacity);
        assert_eq!(buy_only.route_id(&key).is_some(), matches!(side, Side::Buy));
        assert!(buy_only.route_capacity(id).is_none());
        assert!(removed.route_id(&key).is_none());
    }
}
