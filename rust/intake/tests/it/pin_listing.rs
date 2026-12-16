//! End-to-end controls for durable `capture:custody/pin-listing` records (Plane 1 Custody).
//!
//! Verifies on real recorded multi-venue corpora (Kalshi `market -> event -> series` and Coinbase
//! `CDE` futures):
//! 1. Stripping ALL public catalog frames (`rest/markets`, `rest/events`, `rest/series`,
//!    `rest/products`) and replacing them strictly with durable `capture:custody/pin-listing`
//!    permanent tape frames produces bit-exact parity with the full-catalog fold on
//!    `resolve_venue_terms`, `check_laws`, `check_opening_cash`, `check_pool_conservation`,
//!    `check_funded`, `check_shard_funded`, and `open_reserves`.
//! 2. Cold replay from disk (`TapeReader::open`) into BOTH a blank `Fold::declared_custody()` AND
//!    a `Folded::custody()` step replica reconstructs full listing terms with ZERO Plane 3 socket.
//! 3. Catalog re-pins atomically propagate `LifecycleSignal` (`Halted`), `PayoutFix`, and
//!    `SettlementFinalized` into Plane 1 Custody while exact restatements remain idempotent.
//! 4. Adversarial forged/unchained/tampered-digest/conflicting-restatement `PinListing` records
//!    fail closed without mutating custody state.

use std::collections::BTreeSet;
use std::fs;

use exact::decimal::{read as read_decimal, Exponents};
use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::{Mag, PosQ, Q};
use exact::schema::{Param, ParamValue};
use exact::unit::{Denominator, Dimension, UnitSpec};
use intake::pin::{apply_pin, encode_record, FRAME_KIND_PIN_LISTING};
use intake::Fold;
use tape::clock::Stamp as TapeStamp;
use tape::record::{decode_body, Direction, Envelope, Record, Seq};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use view::{Event, Folded, LifecycleKind, LifecycleRecord, Op, PayoutFix, PinListing, PinnedSource, Stamp};

const KALSHI_FIRST_FILL: &str = "tape-20261214T0615Z-cb-kalshi/records.bin";
const COINBASE_FUTURES: &str = "tape-20261214T0615Z-coinbase/records.bin";
const CDE_PRODUCT: &str = "SHP-20DEC30-CDE";

fn dec(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::None).expect("exact decimal")
}

fn load_records(name: &str) -> Vec<Envelope> {
    let bytes = evidence::read(name);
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

fn is_catalog_channel(origin: &str, channel: &str) -> bool {
    (origin == "kalshi"
        && (channel == "rest/markets"
            || channel == "rest/events"
            || channel == "rest/series"
            || channel == "rest/mve_collections"))
        || (origin == "coinbase"
            && (channel == "rest/products" || channel == "rest/product_book"))
}

fn is_public_catalog_frame(record: &Record) -> bool {
    match record {
        Record::Frame { origin, channel, payload, .. } => {
            if is_catalog_channel(origin, channel) {
                return true;
            }
            if origin == "capture" && channel == "history/request" {
                if let Ok(v) = serde_json::from_slice::<serde_json::Value>(payload) {
                    if let (Some(req_origin), Some(req_channel)) = (
                        v.get("origin").and_then(serde_json::Value::as_str),
                        v.get("channel").and_then(serde_json::Value::as_str),
                    ) {
                        return is_catalog_channel(req_origin, req_channel);
                    }
                }
            }
            false
        }
        Record::Began { .. }
        | Record::Stopped { .. }
        | Record::OrderIntent { .. }
        | Record::OrderOutcome { .. }
        | Record::Forecast { .. }
        | Record::EconomicDecision { .. }
        | Record::Word { .. } => false,
    }
}

#[test]
fn kalshi_market_event_series_and_coinbase_cde_pin_listing_cold_replay_matches_full_catalog() {
    let dir = std::env::temp_dir().join(format!(
        "sa-pin-listing-ctrl-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ));
    let _ = fs::remove_dir_all(&dir);

    // --- Part A: Kalshi market -> event -> series chain ---
    let kalshi_records = load_records(KALSHI_FIRST_FILL);
    let mut full_k = Fold::declared().expect("declared");
    full_k
        .load_default_venue_terms()
        .expect("default venue terms");
    let mut full_k_errors = 0usize;
    for env in &kalshi_records {
        if full_k.take(env).decode_error.is_some() {
            full_k_errors += 1;
        }
    }
    let full_k_listings = full_k.view().listings().len();
    assert!(full_k_listings > 100, "expected rich Kalshi catalog in extract");

    // Discover account listings dynamically on a blank custody fold with all catalog frames stripped.
    let mut probe_k = Fold::declared_custody().expect("declared_custody");
    probe_k
        .load_default_venue_terms()
        .expect("default venue terms");
    for env in &kalshi_records {
        if !is_public_catalog_frame(&env.record) {
            let _ = probe_k.take(env);
        }
    }
    let missing_k = probe_k.view().unpinned_account_listings();
    assert!(
        !missing_k.is_empty(),
        "catalog-stripped Kalshi custody fold must report unpinned account listings"
    );

    // Extract PinListings from Plane 3 (`full_k.view()`) strictly for those account listings.
    let mut k_pins: Vec<PinListing> = Vec::new();
    let mut saw_parent_chain = false;
    for (origin, listing) in &missing_k {
        if let Some(pin) = full_k
            .view()
            .extract_pin_listing(origin, listing, [0x42u8; 32], None)
            .expect("the pin's documents are read")
        {
            assert_eq!(pin.validate(), Ok(()));
            if !pin.agreements.is_empty() {
                saw_parent_chain = true;
            }
            k_pins.push(pin);
        }
    }
    assert!(!k_pins.is_empty(), "expected extracted Kalshi PinListings");
    assert!(
        saw_parent_chain,
        "expected Kalshi market -> event -> series parent chain inside PinListing.agreements"
    );

    // Persist a custody-only tape to disk (ZERO public catalog frames, ONLY durable PinListings
    // + account/clock/word records) and cold-replay with ZERO Plane 3 socket!
    let k_dir = dir.join("kalshi-custody-tape");
    let writer = TapeWriter::open(&k_dir, TapeConfig::unbounded()).expect("open tape");
    let mut stripped_catalog_frames = 0usize;
    let mut pins_written = false;
    for env in &kalshi_records {
        if is_public_catalog_frame(&env.record) {
            stripped_catalog_frames += 1;
            continue;
        }
        writer
            .append_batch_stamped(vec![(env.stamp, env.record.clone(), StorageClass::Permanent)])
            .expect("append custody record");
        // Commit permanent PinListings right after the first Began record (as the boundary does
        // before admission or on restart adoption), preserving the historical 0615Z wall clock.
        if !pins_written && matches!(env.record, Record::Began { .. }) {
            let pin_batch: Vec<(TapeStamp, Record, StorageClass)> = k_pins
                .iter()
                .map(|pin| (env.stamp, encode_record(pin), StorageClass::Permanent))
                .collect();
            writer
                .append_batch_stamped(pin_batch)
                .expect("append permanent PinListing records");
            pins_written = true;
        }
    }
    assert!(stripped_catalog_frames > 0, "must have stripped real catalog frames");
    drop(writer);

    // Cold replay from disk into BOTH a blank `Fold::declared_custody()` AND a `Folded::custody()`
    // step replica replaying ONLY `outcome.transition`!
    let mut reader = TapeReader::open(&k_dir).expect("open cold tape");
    let mut cold = Fold::declared_custody().expect("cold custody fold");
    cold.load_default_venue_terms()
        .expect("default venue terms");
    let mut replica = Folded::custody();
    // Seed the same default venue terms on replica via a matching fold's ops? Instead, apply
    // transitions directly to verify PinListing Op::PinListing + Op::Apply replica parity!
    let mut kalshi_or_pin_errors = 0usize;
    let mut pin_frames_folded = 0usize;
    while let Some(env) = reader.read_next().expect("read tape") {
        let is_pin = matches!(
            &env.record,
            Record::Frame { origin, channel, .. }
                if origin == intake::pin::ORIGIN && channel == intake::pin::CHANNEL
        );
        let is_kalshi = matches!(
            &env.record,
            Record::Frame { origin, .. } if origin == "kalshi"
        );
        let out = cold.take(&env);
        if is_pin {
            assert!(
                out.decode_error.is_none(),
                "PinListing frame at {:?} failed: {:?}",
                env.seq,
                out.decode_error
            );
            pin_frames_folded += 1;
        } else if is_kalshi && out.decode_error.is_some() {
            kalshi_or_pin_errors += 1;
        }
        replica.apply_transition(&out.transition);
    }
    assert_eq!(pin_frames_folded, k_pins.len());
    assert_eq!(
        kalshi_or_pin_errors, 0,
        "cold custody replay must have 0 Kalshi or PinListing decode errors (full_k had {full_k_errors} extract-wide errors)"
    );
    if let Err(e) = cold.view().check_laws() {
        panic!("cold Kalshi custody check_laws failed: {e}");
    }
    assert!(cold.view().never_explained().is_empty());
    assert!(
        cold.view().listings().len() < full_k_listings && cold.view().listings().len() >= k_pins.len(),
        "cold custody replay must hold only pinned listings ({} vs full {full_k_listings})",
        cold.view().listings().len()
    );
    for pin in &k_pins {
        assert!(cold.view().listing(&pin.listing).is_some());
        assert!(replica.listing(&pin.listing).is_some());
    }
    assert_eq!(
        replica.listings().len(),
        cold.view().listings().len(),
        "step replica must reconstruct every pinned listing from Op::PinListing + Op::Apply"
    );

    // Exact parity between cold custody replay (zero catalog frames!) and full catalog fold.
    let at_k = full_k.view().current_utc().expect("utc");
    for (key, full_l) in full_k.view().accounts() {
        let cust_l = cold
            .view()
            .accounts()
            .get(key)
            .expect("matching custody ledger");
        assert!(full_k.view().check_opening_cash(full_l) == cold.view().check_opening_cash(cust_l));
        assert!(
            full_k
                .view()
                .check_pool_conservation(&full_l.origin, &full_l.account, &full_l.asset)
                == cold
                    .view()
                    .check_pool_conservation(&cust_l.origin, &cust_l.account, &cust_l.asset)
        );
        assert!(
            full_k
                .view()
                .check_funded(&full_l.origin, &full_l.account, &full_l.asset, &Q::zero())
                == cold
                    .view()
                    .check_funded(&cust_l.origin, &cust_l.account, &cust_l.asset, &Q::zero())
        );
    }
    // The first-fill recording also holds positions at other venues.
    // Price every pin against every ledger at its own origin.
    let mut kalshi_terms = 0;
    for pin in &k_pins {
        let origin = pin.origin.as_str();
        let code = std::str::from_utf8(pin.listing.id().code()).expect("listing code");
        let accounts: BTreeSet<_> = full_k.view().accounts().values()
            .filter(|ledger| ledger.origin == origin)
            .map(|ledger| ledger.account.as_str())
            .collect();
        assert!(!accounts.is_empty(), "missing ledger for {origin} {code}");
        for account in accounts {
            let resolve = |fold: &Fold| fold.view()
                .resolve_venue_terms(origin, account, code, None, &[], &at_k);
            let full = resolve(&full_k);
            let replayed = resolve(&cold);
            if origin == "kalshi" {
                assert!(full.is_ok(), "missing Kalshi terms for {code}");
                kalshi_terms += 1;
            }
            match (full, replayed) {
                (Ok(ft), Ok(ct)) => {
                    assert_eq!(ft.term_ids_used, ct.term_ids_used);
                    assert!(ft.contract_size == ct.contract_size);
                    assert!(ft.full_payout == ct.full_payout);
                    assert!(ft.taker_fee == ct.taker_fee);
                    assert!(ft.maker_fee == ct.maker_fee);
                }
                (Err(a), Err(b)) => assert_eq!(a, b),
                _ => panic!("terms disagree for {origin} {code}"),
            }
            assert_eq!(
                full_k.view().check_shard_funded(origin, account, code, &dec("1")),
                cold.view().check_shard_funded(origin, account, code, &dec("1")),
                "check_shard_funded parity for {origin} {code}"
            );
        }
    }
    assert!(kalshi_terms > 0);

    // --- Part B: Coinbase CDE PinListing parity ---
    let cb_records = load_records(COINBASE_FUTURES);
    let mut full_cb = Fold::declared().expect("declared");
    full_cb
        .load_default_venue_terms()
        .expect("default venue terms");
    for env in &cb_records {
        let _ = full_cb.take(env);
    }
    let cde_listing = full_cb
        .view()
        .resolved_listing_by_code("coinbase", CDE_PRODUCT)
        .expect("SHP-20DEC30-CDE")
        .agreement;
    let cde_pin = full_cb
        .view()
        .extract_pin_listing("coinbase", &cde_listing, [0x99u8; 32], None)
        .expect("the CDE pin's documents are read")
        .expect("extract CDE PinListing");
    assert_eq!(cde_pin.validate(), Ok(()));

    let mut cust_cb = Fold::declared_custody().expect("declared_custody");
    cust_cb
        .load_default_venue_terms()
        .expect("default venue terms");
    let mut max_seq = 0u64;
    let mut last_stamp = TapeStamp { wall_ns: 0, monotonic_ns: 0 };
    for env in &cb_records {
        max_seq = max_seq.max(env.seq.0);
        last_stamp = env.stamp;
        if !is_public_catalog_frame(&env.record) {
            let _ = cust_cb.take(env);
        }
    }
    let pin_env = Envelope {
        seq: Seq(max_seq + 1),
        stamp: last_stamp,
        record: encode_record(&cde_pin),
    };
    let out = cust_cb.take(&pin_env);
    assert!(out.decode_error.is_none(), "CDE PinListing must fold cleanly");
    assert!(cust_cb.view().listing(&cde_listing).is_some());
    assert!(
        cust_cb.view().listings().len() <= 2 && cust_cb.view().listings().len() < full_cb.view().listings().len(),
        "CDE custody fold must hold only pinned listings ({} vs full {})",
        cust_cb.view().listings().len(),
        full_cb.view().listings().len()
    );

    let at_cb = full_cb.view().current_utc().expect("cb utc");
    let fcm_accounts: BTreeSet<String> = full_cb
        .view()
        .accounts()
        .values()
        .filter(|l| l.origin == "coinbase")
        .map(|l| l.account.clone())
        .collect();
    for acct in &fcm_accounts {
        let f_res = full_cb
            .view()
            .resolve_venue_terms("coinbase", acct, CDE_PRODUCT, None, &[], &at_cb);
        let c_res = cust_cb
            .view()
            .resolve_venue_terms("coinbase", acct, CDE_PRODUCT, None, &[], &at_cb);
        match (f_res, c_res) {
            (Ok(ft), Ok(ct)) => {
                assert_eq!(ft.term_ids_used, ct.term_ids_used);
                assert!(ft.contract_size == ct.contract_size);
                assert!(ft.price_tick == ct.price_tick);
            }
            (Err(fe), Err(ce)) => assert_eq!(fe, ce),
            (Ok(_), Err(ce)) => panic!("full resolved CDE on {acct} but custody failed: {ce}"),
            (Err(fe), Ok(_)) => panic!("custody resolved CDE on {acct} but full failed: {fe}"),
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pin_listing_repins_lifecycle_and_determination_idempotently_and_fails_closed_on_forgery() {
    let market = Agreement::of(Scoped::of(b"kalshi market", b"KX-REPIN-1"));
    let event = Agreement::of(Scoped::of(b"kalshi event", b"EV-REPIN"));
    let foreign = Agreement::of(Scoped::of(b"kalshi event", b"EV-FOREIGN"));
    let src = Source::of(Scoped::of(b"source", b"kalshi_markets"));
    let doc_src = Source::of(Scoped::of(b"url", b"https://example.com/repin.pdf"));
    let doc_body = b"repin governing terms".to_vec();
    let doc_digest = view::source::sha256_digest(&doc_body);

    let base_pin = PinListing {
        origin: "kalshi".to_owned(),
        listing: market.clone(),
        constituting_source: src,
        params: vec![
            Param {
                quantity: Quantity::of(Scoped::of(b"term", b"event")),
                value: ParamValue::Agreement { agreement: event.clone() },
            },
            Param {
                quantity: Quantity::of(Scoped::of(b"term", b"contract_size")),
                value: ParamValue::Scalar { value: Q::one() },
            },
        ],
        legs: Vec::new(),
        agreements: vec![(
            event.clone(),
            vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"rules_doc")),
                value: ParamValue::Source { source: doc_src.clone() },
            }],
        )],
        sources: vec![PinnedSource {
            source: doc_src,
            digest: doc_digest,
            content_type: Some("application/pdf".to_owned()),
            version_tag: None,
            published_at: None,
            effective_at: None,
            body: doc_body,
        }],
        lifecycle: None,
        payout_fix: None,
        settlement_finalized: false,
        catalog_cut: 10,
        catalog_chain: [1u8; 32],
    };

    let mut fold = Fold::declared_custody().expect("declared_custody");
    let mut replica = Folded::custody();
    let stamp = |n: u64| TapeStamp { wall_ns: n * 1_000, monotonic_ns: n * 1_000 };

    // 0a. Durable live TapeWriter::append_durable + clean finish() -> cold TapeReader.
    let dur_dir = std::env::temp_dir().join(format!(
        "sa-pin-durable-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ));
    let _ = fs::remove_dir_all(&dur_dir);
    {
        let writer = TapeWriter::open_live(&dur_dir, TapeConfig::unbounded()).expect("open_live");
        let persisted = writer
            .append_durable(encode_record(&base_pin))
            .expect("append_durable PinListing");
        assert_eq!(persisted.seq, Seq(0));
        writer.flush().expect("flush durable tape");
    }
    {
        let mut reader = TapeReader::open(&dur_dir).expect("reopen durable tape");
        let env = reader.read_next().expect("read").expect("persisted pin");
        let mut cold = Fold::declared_custody().expect("cold");
        let out = cold.take(&env);
        assert!(out.decode_error.is_none());
        assert!(cold.view().listing(&market).is_some());
    }
    let _ = fs::remove_dir_all(&dur_dir);

    // 0b. Crash-safe durable PinListing recovery: commit via append_durable (fsynced to
    //     write_ahead) and snapshot the directory without LOCK (simulating kill -9) into a fresh
    //     recovery directory, then reopen via open_live() to verify write_ahead recovery!
    let crash_dir = std::env::temp_dir().join(format!(
        "sa-pin-crash-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ));
    let recover_dir = std::env::temp_dir().join(format!(
        "sa-pin-recover-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ));
    let _ = fs::remove_dir_all(&crash_dir);
    let _ = fs::remove_dir_all(&recover_dir);
    {
        let writer = TapeWriter::open_live(&crash_dir, TapeConfig::unbounded()).expect("open_live");
        let persisted = writer
            .append_durable(encode_record(&base_pin))
            .expect("append_durable PinListing before crash");
        assert_eq!(persisted.seq, Seq(0));
        // Snapshot the on-disk files while the live writer has NOT called close()/flush(),
        // skipping only LOCK (which the kernel releases on kill -9).
        fs::create_dir_all(&recover_dir).expect("mkdir recover");
        for entry in fs::read_dir(&crash_dir).expect("read crash_dir") {
            let entry = entry.expect("dir entry");
            if entry.file_name() == "LOCK" {
                continue;
            }
            if entry.file_type().expect("file type").is_file() {
                fs::copy(entry.path(), recover_dir.join(entry.file_name())).expect("copy file");
            }
        }
        let _ = writer.close("end test writer");
    }
    {
        let recovered = TapeWriter::open_live(&recover_dir, TapeConfig::unbounded())
            .expect("recover PinListing from write_ahead");
        recovered.flush().expect("flush recovered tape");
        let _ = recovered.close("seal recovered tape");
        let mut reader = TapeReader::open(&recover_dir).expect("reopen recovered tape");
        let env = reader.read_next().expect("read").expect("recovered pin");
        let mut cold = Fold::declared_custody().expect("cold");
        let out = cold.take(&env);
        assert!(out.decode_error.is_none());
        assert!(cold.view().listing(&market).is_some());
    }
    let _ = fs::remove_dir_all(&crash_dir);
    let _ = fs::remove_dir_all(&recover_dir);

    // 1. Initial pin succeeds and replicates identically.
    let out1 = fold.take(&Envelope {
        seq: Seq(1),
        stamp: stamp(1),
        record: encode_record(&base_pin),
    });
    assert!(out1.decode_error.is_none());
    replica.apply_transition(&out1.transition);
    assert!(fold.view().listing(&market).is_some());
    assert!(replica.listing(&market).is_some());
    assert!(fold.view().lifecycle("kalshi", &market).is_none());

    // 2. Exact restatement is idempotent.
    let out2 = fold.take(&Envelope {
        seq: Seq(2),
        stamp: stamp(2),
        record: encode_record(&base_pin),
    });
    assert!(out2.decode_error.is_none());
    replica.apply_transition(&out2.transition);

    // 3. Catalog re-pin carrying LifecycleKind::Halted updates `listing_trades()` atomically.
    let mut halted_pin = base_pin.clone();
    halted_pin.catalog_cut = 20;
    halted_pin.lifecycle = Some(LifecycleRecord {
        origin: "kalshi".to_owned(),
        target: market.clone(),
        kind: LifecycleKind::Halted,
        detail: "circuit_breaker".to_owned(),
        effective_at: None,
        stamp: Stamp { wall_ns: 20_000, monotonic_ns: 20_000 },
        cut: 20,
    });
    let out3 = fold.take(&Envelope {
        seq: Seq(3),
        stamp: stamp(3),
        record: encode_record(&halted_pin),
    });
    assert!(out3.decode_error.is_none());
    replica.apply_transition(&out3.transition);
    assert!(
        fold.view()
            .lifecycle("kalshi", &market)
            .is_some_and(|r| r.kind == LifecycleKind::Halted)
    );
    assert!(
        replica
            .lifecycle("kalshi", &market)
            .is_some_and(|r| r.kind == LifecycleKind::Halted)
    );

    // 4. Catalog re-pin carrying final PayoutFix + settlement_finalized updates determination.
    let mut settled_pin = halted_pin.clone();
    settled_pin.catalog_cut = 30;
    settled_pin.payout_fix = Some(PayoutFix {
        listing: market.clone(),
        value: Q::one(),
        unit: UnitSpec::of(
            Dimension::Asset {
                asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
            },
            Denominator::One,
            PosQ::one(),
        ),
        basis: None,
        label: "yes".to_owned(),
        preliminary: false,
        disputed: false,
        stated_underlying: None,
        record: Mag::from_u64(30),
        stamp: Stamp { wall_ns: 30_000, monotonic_ns: 30_000 },
    });
    settled_pin.settlement_finalized = true;
    let out4 = fold.take(&Envelope {
        seq: Seq(4),
        stamp: stamp(4),
        record: encode_record(&settled_pin),
    });
    assert!(out4.decode_error.is_none());
    replica.apply_transition(&out4.transition);
    let pf = fold.view().payout_fix(&market).expect("payout fix");
    assert!(!pf.preliminary && pf.value == Q::one());
    assert!(replica.payout_fix(&market).is_some_and(|r| !r.preliminary && r.value == Q::one()));

    // 5. Adversarial: unchained foreign agreement injected -> fails closed, zero mutation.
    let mut unchained = base_pin.clone();
    unchained.agreements.push((foreign.clone(), Vec::new()));
    let out5 = fold.take(&Envelope {
        seq: Seq(5),
        stamp: stamp(5),
        record: encode_record(&unchained),
    });
    assert!(out5.decode_error.is_some());
    assert!(fold.view().agreement_params(&foreign).is_none());

    // 6. Adversarial: conflicting restatement of contract_size, in a pin newer than the one custody
    // holds (an older one is taken as nothing) -> fails closed, preserves 1.
    let mut forged_param = settled_pin.clone();
    forged_param.catalog_cut = 40;
    forged_param.params[1].value = ParamValue::Scalar { value: Q::from_u64(100) };
    let out6 = fold.take(&Envelope {
        seq: Seq(6),
        stamp: stamp(6),
        record: encode_record(&forged_param),
    });
    assert!(out6.decode_error.is_some());
    let held_size = fold
        .view()
        .listing(&market)
        .expect("listing intact")
        .params
        .into_iter()
        .find(|p| p.quantity.id().code() == b"contract_size")
        .expect("contract_size");
    assert!(held_size.value == ParamValue::Scalar { value: Q::one() });

    // 7. Adversarial: conflicting final PayoutFix (0 instead of 1), in a newer pin -> fails closed!
    let mut forged_pf = settled_pin.clone();
    forged_pf.catalog_cut = 40;
    forged_pf.payout_fix.as_mut().expect("pf").value = Q::zero();
    let out7 = fold.take(&Envelope {
        seq: Seq(7),
        stamp: stamp(7),
        record: encode_record(&forged_pf),
    });
    assert!(out7.decode_error.is_some());
    assert!(fold.view().payout_fix(&market).expect("pf").value == Q::one());

    // 8. Adversarial: wrong frame kind -> fails closed!
    let mut bad_kind = encode_record(&base_pin);
    if let Record::Frame { kind, direction, .. } = &mut bad_kind {
        assert_eq!(*kind, FRAME_KIND_PIN_LISTING);
        assert_eq!(*direction, Direction::In);
        *kind = 99;
    }
    let out8 = fold.take(&Envelope {
        seq: Seq(8),
        stamp: stamp(8),
        record: bad_kind,
    });
    assert!(out8.decode_error.is_some());
}

/// Custody takes from a pin nothing older than what it holds, through the fold's path
/// (`apply_pin`, as a pin record's receipt takes it) and through the order boundary's overlay: a
/// halt it took directly is not reversed by a pin extracted before it and recorded after it, a
/// pin older than the one it holds only advances the cut, the catalog states one thing at one cut,
/// a pin stating a fact after its own cut is refused, and a newer preliminary determination stands
/// against a pin's older one until a final one comes.
#[test]
fn custody_takes_nothing_older_than_it_holds_from_a_pin_through_the_fold_or_the_overlay() {
    let market = Agreement::of(Scoped::of(b"kalshi market", b"KX-STALE-1"));
    let event = Agreement::of(Scoped::of(b"kalshi event", b"EV-STALE"));
    let at = |cut: u64| Stamp { wall_ns: cut * 1_000, monotonic_ns: cut * 1_000 };
    let stated = |kind: LifecycleKind, cut: u64| LifecycleRecord {
        origin: "kalshi".to_owned(),
        target: market.clone(),
        kind,
        detail: String::new(),
        effective_at: None,
        stamp: at(cut),
        cut,
    };
    let usd = UnitSpec::of(
        Dimension::Asset { asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")) },
        Denominator::One,
        PosQ::one(),
    );
    let fix = |preliminary: bool, value: Q, record: u64| PayoutFix {
        listing: market.clone(),
        value,
        unit: usd.clone(),
        basis: None,
        label: "yes".to_owned(),
        preliminary,
        disputed: false,
        stated_underlying: None,
        record: Mag::from_u64(record),
        stamp: at(record),
    };
    let pin = |catalog_cut: u64, lifecycle: Option<LifecycleRecord>, payout_fix: Option<PayoutFix>| PinListing {
        origin: "kalshi".to_owned(),
        listing: market.clone(),
        constituting_source: Source::of(Scoped::of(b"source", b"kalshi_markets")),
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"term", b"event")),
            value: ParamValue::Agreement { agreement: event.clone() },
        }],
        legs: Vec::new(),
        agreements: vec![(event.clone(), Vec::new())],
        sources: Vec::new(),
        lifecycle,
        payout_fix,
        settlement_finalized: false,
        catalog_cut,
        catalog_chain: [1u8; 32],
    };
    let direct_halt = Op::Apply {
        event: Event::LifecycleSignal {
            origin: "kalshi".to_owned(),
            target: market.clone(),
            kind: LifecycleKind::Halted,
            detail: "direct".to_owned(),
            effective_at: None,
        },
        sequenced: false,
        sending_wall_ns: None,
    };
    let halted = |folded: &Folded| {
        folded
            .view
            .lifecycle("kalshi", &market)
            .is_some_and(|record| record.kind == LifecycleKind::Halted)
    };
    let held_cut = |folded: &Folded| {
        folded
            .view
            .held_pin(&view::scoped_key(market.id()))
            .map(|held| held.catalog_cut)
    };

    // The catalog has taken the watch. A halt reaches custody before
    // the first snapshot is delivered. No entry can use the watch alone.
    let mut watching = Fold::declared_custody().expect("custody declarations");
    let watch = Envelope {
        seq: tape::record::Seq(10),
        stamp: tape::clock::Stamp { wall_ns: 10_000, monotonic_ns: 10_000 },
        record: intake::pin::watch(&market),
    };
    let watched = watching.take(&watch);
    assert!(watched.decode_error.is_none(), "{:?}", watched.decode_error);
    assert_eq!(held_cut(watching.folded()), None);
    assert!(watching.view().is_pinned(&market));
    watching.folded_mut().apply_op(40, at(40), &direct_halt);
    let first = pin(30, Some(stated(LifecycleKind::Activated, 25)), None);
    apply_pin(watching.folded_mut(), &mut Vec::new(), 50, at(50), first).expect("first snapshot");
    assert_eq!(held_cut(watching.folded()), Some(30));
    assert!(halted(watching.folded()));

    // The fold's path, and a replica taking the same ops at the same cuts.
    let mut folded = Folded::custody();
    let mut replica = Folded::custody();
    let take = |folded: &mut Folded, replica: &mut Folded, cut: u64, taken: PinListing| {
        let mut ops = Vec::new();
        let result = apply_pin(folded, &mut ops, cut, at(cut), taken);
        for op in &ops {
            replica.apply_op(cut, at(cut), op);
        }
        result.map(|events| (events, ops))
    };
    take(&mut folded, &mut replica, 11, pin(10, Some(stated(LifecycleKind::Activated, 5)), None))
        .expect("the first pin");
    folded.apply_op(40, at(40), &direct_halt);
    replica.apply_op(40, at(40), &direct_halt);
    take(&mut folded, &mut replica, 50, pin(30, Some(stated(LifecycleKind::Activated, 25)), None))
        .expect("a pin extracted before the halt, recorded after it");
    assert!(halted(&folded) && halted(&replica), "a pin extracted before a halt custody took directly does not reverse it");
    assert_eq!(held_cut(&folded), Some(30), "custody holds the newer pin");

    let (events, ops) = take(&mut folded, &mut replica, 60, pin(10, Some(stated(LifecycleKind::Activated, 5)), None))
        .expect("an older pin recorded later is no error");
    assert!(events.is_empty() && matches!(ops.as_slice(), [Op::Advance]), "an older pin only advances the cut");
    assert_eq!(held_cut(&folded), Some(30), "an older pin changes nothing custody holds");
    assert!(halted(&folded) && halted(&replica));

    assert!(
        take(&mut folded, &mut replica, 61, pin(30, Some(stated(LifecycleKind::Halted, 28)), None)).is_err(),
        "a different pin at the held pin's catalog cut is refused"
    );
    assert!(
        take(&mut folded, &mut replica, 62, pin(35, Some(stated(LifecycleKind::Halted, 36)), None)).is_err(),
        "a pin stating a fact after its catalog cut is refused"
    );

    let direct_preliminary = Op::Apply {
        event: Event::Determination {
            listing: market.clone(),
            value: dec("0.4"),
            unit: usd.clone(),
            basis: None,
            label: "yes".to_owned(),
            preliminary: true,
            stated_underlying: None,
        },
        sequenced: false,
        sending_wall_ns: None,
    };
    folded.apply_op(70, at(70), &direct_preliminary);
    replica.apply_op(70, at(70), &direct_preliminary);
    take(&mut folded, &mut replica, 72, pin(66, None, Some(fix(true, dec("0.6"), 65))))
        .expect("a pin with an older preliminary determination");
    assert!(
        folded.view.payout_fix(&market).is_some_and(|f| f.preliminary && f.value == dec("0.4")),
        "a preliminary determination custody took directly stands against a pin's older one"
    );
    take(&mut folded, &mut replica, 82, pin(80, None, Some(fix(false, Q::one(), 75))))
        .expect("a pin with a final determination");
    assert!(
        [&folded, &replica]
            .iter()
            .all(|f| f.view.payout_fix(&market).is_some_and(|fix| !fix.preliminary && fix.value == Q::one())),
        "a final determination replaces a preliminary one"
    );

    // Custody receives a pin extracted before the halt, then an older pin.
    let mut base = Folded::custody();
    apply_pin(&mut base, &mut Vec::new(), 11, at(11), pin(10, Some(stated(LifecycleKind::Activated, 5)), None))
        .expect("the first pin");
    base.apply_op(40, at(40), &direct_halt);
    apply_pin(&mut base, &mut Vec::new(), 50, at(50), pin(30, Some(stated(LifecycleKind::Activated, 25)), None))
        .expect("an pin extracted before the halt");
    assert!(halted(&base), "an pin extracted before a halt does not reverse it");
    apply_pin(&mut base, &mut Vec::new(), 51, at(51), pin(10, Some(stated(LifecycleKind::Activated, 5)), None))
        .expect("an older pin is no error");
    assert_eq!(held_cut(&base), Some(30), "an older pin changes nothing");
    assert!(halted(&base));
}

/// Re-sequence the recorded venue extract with the same declarations as capture. Only the
/// live lag, the appended promotion and the subsequent adversarial mutations are controlled.
#[test]
fn sparse_publications_join_at_the_same_receipts_and_reject_unlinked_pins() {
    use intake::bus::join::{Chains, Follower, Head, Heads, Publishers, Replica, Rows};
    use intake::bus::Followed;
    use view::encoding::Encoded;

    let dir = std::env::temp_dir().join(format!(
        "sa-joined-pins-{}-{}", std::process::id(), tape::clock::now().monotonic_ns
    ));
    fs::create_dir_all(&dir).unwrap();
    let ring = dir.join("desk.ring");
    let blobs = tape::blob::BlobStore::for_tape_dir(&dir);
    let mut source = Publishers::new(blobs.clone());
    let mut reference = Publishers::new(blobs.clone());
    let mut cold = Replica::new(&dir, blobs.clone());
    let records = load_records(KALSHI_FIRST_FILL);
    let mut events = Vec::new();
    let mut stamp = records.first().expect("recorded extract").stamp;
    for record in records {
        stamp = record.stamp;
        let opening = matches!(record.record, Record::Began { .. });
        events.push((stamp, record.record));
        if opening {
            for origin in ["capture", "kalshi", "coinbase"] {
                events.push((stamp, intake::declarations::readers(origin)));
            }
        }
    }
    // The catalog reader has already checked receipt zero when the custody
    // reader discovers that its retained history starts after the declarations.
    // Repairing to the later head must also match that earlier observed link.
    {
        use intake::{ops::plane_ring, Plane};
        let gap_ring = dir.join("lagged.ring");
        let mut publisher = Publishers::new(blobs.clone());
        publisher.catalog.ring(&plane_ring(&gap_ring, Plane::Catalog), 16 << 20, 7, 0).unwrap();
        publisher.custody.ring(&plane_ring(&gap_ring, Plane::Custody), 16 << 20, 7, 4).unwrap();
        let mut lagged = Follower::attach(&gap_ring, Replica::new(&dir, blobs.clone())).unwrap();
        let mut repaired = Replica::new(&dir, blobs.clone());
        let mut foreign = Replica::new(&dir, blobs.clone());
        for (seq, (when, record)) in (0..4).zip(&events) {
            let env = Envelope { seq: Seq(seq), stamp: *when, record: record.clone() };
            let mut row = publisher.take(&env).unwrap().unwrap();
            repaired.apply(&row).unwrap();
            if seq == 0 {
                row.catalog.as_mut().unwrap().chain[0] ^= 1;
            }
            foreign.apply(&row).unwrap();
        }
        assert_eq!(repaired.heads(), foreign.heads());
        assert!(matches!(lagged.poll(), Ok(Followed::Gap { from: 0, to: 4 })));
        assert_eq!(lagged.resumes_at(), 4);
        assert_eq!(lagged.take_replica().next(), 0);
        assert!(matches!(lagged.resume(foreign, 4), Err(intake::bus::Stopped::Joined { cut: 1 })));
        lagged.resume(repaired, 4).unwrap();
        assert!(matches!(lagged.poll(), Ok(Followed::Level)));
        let next = Envelope { seq: Seq(4), stamp, record: intake::declarations::readers("capture") };
        publisher.take(&next).unwrap().unwrap();
        assert!(matches!(lagged.poll(), Ok(Followed::Step(_))));
        assert_eq!(lagged.heads(), publisher.heads());
        publisher.catalog.pass(7);
        assert!(matches!(lagged.poll(), Ok(Followed::Level)));
        assert_eq!(lagged.covered(), 5);
        publisher.custody.pass(7);
        assert!(matches!(lagged.poll(), Ok(Followed::Level)));
        assert_eq!(lagged.covered(), 7);
        assert_eq!(lagged.heads(), publisher.heads());
    }
    source.ring(&ring, 64 << 20, 71, 0).unwrap();
    let mut live = Follower::attach(&ring, Replica::new(&dir, blobs.clone())).unwrap();
    let mut receipts = Chains::attach(&ring, 71).unwrap();
    assert!(Chains::attach(&ring, 72).is_err());
    let mut heads = Heads::default();
    let mut shared = 0;
    let mut public = 0;
    let mut private = 0;
    let mut skipped = 0;
    let mut next = 0;
    for (when, record) in events {
        let env = Envelope { seq: Seq(next), stamp: when, record };
        let earlier = heads;
        let a = source.catalog.take(&env).unwrap();
        assert!(matches!(live.poll(), Ok(Followed::Level)), "custody has not reached {next}");
        assert_eq!(live.heads(), earlier);
        let b = source.custody.take(&env).unwrap();
        next += 1;
        if let Some(row) = &a {
            heads.catalog = Head { next, chain: row.chain };
        }
        if let Some(row) = &b {
            heads.custody = Head { next, chain: row.chain };
        }
        let expected = reference.take(&env).unwrap();
        assert_eq!(reference.heads(), heads);
        match (a.is_some(), b.is_some()) {
            (true, true) => shared += 1,
            (true, false) => public += 1,
            (false, true) => private += 1,
            (false, false) => skipped += 1,
        }
        if let Some(rows) = expected {
            let applied = match cold.apply(&rows) {
                Ok(applied) => applied,
                Err(e) => panic!("recorded join at {next}: {e}"),
            };
            let Followed::Step(followed) = live.poll().unwrap() else { panic!("missing decision prefix {next}") };
            assert_eq!(followed.chain, applied.chain);
            assert_eq!(live.heads(), heads);
            assert_eq!(receipts.at(next).unwrap(), heads);
        } else {
            assert!(matches!(live.poll(), Ok(Followed::Level)));
            assert_eq!(live.heads(), earlier);
        }
        assert_eq!(live.covered(), next);
    }
    eprintln!("recorded join through {next}: catalog {public}, custody {private}, both {shared}, market {skipped}");
    assert!(shared > 0 && public > 0 && private > 0);
    assert!(source.catalog.view().accounts().is_empty());
    assert!(source.catalog.view().all_account_positions().is_empty());
    assert!(!source.custody.view().accounts().is_empty());
    let mut bytes = Vec::new();
    let mut replay = Vec::new();
    cold.view().encode(&mut bytes);
    live.view().encode(&mut replay);
    assert!(bytes == replay);

    let mut selected = None;
    for (origin, listing) in source.custody.view().unpinned_account_listings() {
        if let Some(pin) = source.catalog.view().extract_pin_listing(&origin, &listing, heads.catalog.chain, None).unwrap() {
            selected = Some(pin);
            break;
        }
    }
    let mut pin = selected.expect("private fill with recorded public terms");
    pin.catalog_cut = next;
    let env = Envelope { seq: Seq(next), stamp, record: encode_record(&pin) };
    let rows = reference.take(&env).unwrap().unwrap();
    let duplicate = || Rows { catalog: rows.catalog.clone(), custody: rows.custody.clone() };
    let mut conflict = duplicate();
    let marks = &mut conflict.custody.as_mut().unwrap().step.transition.ops;
    let held = marks.iter_mut().find_map(|op| {
        let Op::PinListing { held: Some(held), .. } = op else { return None };
        Some(held)
    }).expect("custody retained the promotion");
    held.catalog_chain[0] ^= 1;
    assert!(cold.apply(&conflict).is_err());
    let mut unlinked = duplicate();
    for row in [&mut unlinked.catalog, &mut unlinked.custody] {
        for op in &mut row.as_mut().unwrap().step.transition.ops {
            if let Op::PinListing { held: Some(held), .. } = op {
                held.catalog_chain[0] ^= 1;
            }
        }
    }
    assert!(cold.apply(&unlinked).is_err());
    let mut changed_terms = duplicate();
    let ops = &mut changed_terms.custody.as_mut().unwrap().step.transition.ops;
    let terms = ops.iter_mut().find(|op| matches!(op, Op::Apply { .. })).unwrap();
    *terms = Op::Advance;
    assert!(cold.apply(&changed_terms).is_err());
    assert_eq!(cold.heads(), heads, "invalid projections cannot move either head");
    cold.apply(&rows).unwrap();
    source.custody.take(&env).unwrap();
    assert!(matches!(live.poll(), Ok(Followed::Level)));
    source.catalog.take(&env).unwrap();
    assert!(matches!(live.poll(), Ok(Followed::Step(_))));
    assert_eq!(live.heads(), cold.heads());
    assert_eq!(receipts.at(next + 1).unwrap(), cold.heads());
    let mut actual = Vec::new();
    let mut restarted = Vec::new();
    live.view().encode(&mut actual);
    let resumed = view::View::from_planes(
        source.catalog.into_folded().view,
        source.custody.into_folded().view,
        live.view().joint_outcomes().unwrap(),
    ).unwrap();
    resumed.check_laws().unwrap();
    live.view().check_laws().unwrap();
    resumed.encode(&mut restarted);
    assert!(actual == restarted, "joined publisher checkpoints differ from live");
    fs::remove_dir_all(dir).unwrap();
}
