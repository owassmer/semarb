use super::*;
use crate::outcome::forecast::{append, Basis, Issue, Model, Subject, CELLS};
use exact::name::{Agreement, Scoped};
use view::Folded;
use intake::{forecast::number, order_wire::format_ratio};
use serde_json::{json, Value};
use std::{fs, io::Write};
use tape::{
    record::{Direction, Record},
    store::{TapeConfig, TapeWriter},
};

struct Fixture {
    path: PathBuf,
    model: Model,
    market: Subject,
    book: view::Event,
    chain: Digest,
}

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sa-joint-reader-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let w = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
        let data: Vec<Value> =
            serde_json::from_str(include_str!("../../../bin/zstar-state/btc_pair.json")).unwrap();
        let raw = data[0]["body"].as_str().unwrap();
        let body: Value = serde_json::from_str(raw).unwrap();
        let market = &body["markets"][0];
        let receipt = w
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".into(),
                channel: "rest/markets".into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: raw.as_bytes().to_vec(),
            })
            .unwrap();
        let chain = tape::blob::sha256_bytes(&tape::record::encode_envelope(&receipt).unwrap());
        w.close("read fixture").unwrap();
        drop(w);
        let model = Model {
            tape: crate::source_epoch(&path).unwrap(),
            trained_through: 0,
            weights_sha256: tape::blob::sha256_bytes(raw.as_bytes()),
            prior_sha256: None,
            max_maturity_wall_ns: None,
        };
        let level = |price: &str, size: &str| exact::schema::BookLevel {
            price: number(market[price].as_str().unwrap()).unwrap(),
            qty: number(market[size].as_str().unwrap()).unwrap(),
        };
        let book = view::Event::BookSnapshot {
            origin: "kalshi".into(),
            stream_id: 1,
            listing: Agreement::of(Scoped::of(
                b"kalshi market",
                market["ticker"].as_str().unwrap().as_bytes(),
            )),
            extent: exact::schema::BookExtent::Full,
            bids: vec![level("yes_bid_dollars", "yes_bid_size_fp")],
            asks: vec![level("yes_ask_dollars", "yes_ask_size_fp")],
            sequence: None,
        };
        let market = Subject {
            action_id: chain,
            origin: "kalshi".into(),
            listing: (
                b"kalshi market".to_vec(),
                market["ticker"].as_str().unwrap().as_bytes().to_vec(),
            ),
            book: 1,
            buy: true,
            immediate: true,
            post_only: false,
            limit: format_ratio(&number(market["yes_ask_dollars"].as_str().unwrap()).unwrap()),
            quantity: "1".into(),
            arrival_ns: None,
            horizon_ns: 1,
            basis: Basis::Displayed,
            one_in: 1,
            context: None,
            ex_ante_tte_ns: None,
        };
        fs::write(path.join("forecast"), []).unwrap();
        Self {
            path,
            model,
            market,
            book,
            chain,
        }
    }

    fn open(&self) -> Reader {
        Reader::open(&self.path, self.path.join("forecast"), None).unwrap()
    }
    fn writer(&self) -> File {
        File::options()
            .append(true)
            .open(self.path.join("forecast"))
            .unwrap()
    }
    fn issue(&self, n: u64) -> Publication {
        let mut subject = self.market.clone();
        subject.action_id = action(n);
        Publication::Issue(Issue {
            monotonic_ns: n,
            wall_ns: None,
            evidence: n,
            chain: self.chain,
            model: self.model.clone(),
            orders: vec![subject],
            cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
            lineage: vec![vec![self.chain]],
            missing_sources: vec![0],
            epistemic: None,
        })
    }
}

fn action(n: u64) -> Digest {
    tape::blob::sha256_bytes(&n.to_le_bytes())
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.path).unwrap()
    }
}

fn record(c: Citation) -> Value {
    json!({"zstar":{"history": c}})
}

#[test]
fn future_short_tail_restart_and_verified_cold_replay() -> Result<(), String> {
    let f = Fixture::new();
    let mut w = f.writer();
    let mut input = f.open();
    // More than the former tail capacity, in reverse order. Every one
    // remains a distinct prospective question.
    let count = 1025;
    for at in (1..=count).rev() {
        append(&mut w, &f.issue(at))?;
    }
    let mut scalar = Vec::new();
    append(
        &mut scalar,
        &json!({"kind":"kalshi:ask:1", "body":{
            "mean": 0.0, "deviation": 1.0, "horizon_ns": 1
        }}),
    )?;
    w.write_all(&scalar[..3]).unwrap();
    assert!(input.poll(1)?.citation.is_none());
    let first = input.poll(2)?.citation.unwrap();
    assert_eq!(first.questions, 1);
    w.write_all(&scalar[3..]).unwrap();
    let mut body = Vec::new();
    append(
        &mut body,
        &Publication::Censored {
            action: action(1),
            horizon_ns: 1,
            evidence: 2,
            label: f.chain,
        },
    )?;
    w.write_all(&body[..body.len() - 1]).unwrap();
    let second = input.poll(3)?.citation.unwrap();
    assert_eq!((second.questions, second.censored), (2, 0));
    let mut resumed = f.open();
    resumed.resume(second)?;
    w.write_all(&body[body.len() - 1..]).unwrap();
    let third = resumed.poll(count + 1)?.citation.unwrap();
    assert_eq!((third.questions, third.censored), (count, 1));
    assert!(input.poll(count + 1)?.citation == Some(third));
    assert!(resumed.poll(count).is_err());
    let mut replay = Replay::open(&f.path)?;
    assert!(replay.restore(&record(first), 2)?.unwrap().citation == Some(first));
    assert!(replay.restore(&record(third), count).is_err());
    assert!(replay.restore(&record(third), count + 1)?.unwrap().citation == Some(third));
    assert!(replay.restore(&record(second), count + 1).is_err());
    let mut forged = third;
    forged.censored += 1;
    assert!(Replay::open(&f.path)?
        .restore(&record(forged), count + 1)
        .is_err());
    let mut source = fs::read(f.path.join("forecast")).unwrap();
    let needle = b"\"mean\":0";
    let at = source
        .windows(needle.len())
        .position(|v| v == needle)
        .unwrap()
        + needle.len()
        - 1;
    source[at] = b'1';
    fs::write(f.path.join("forecast"), &source).unwrap();
    assert!(f.open().resume(third).is_err());
    fs::remove_file(f.path.join("forecast")).unwrap();
    assert!(
        Replay::open(&f.path)?
            .restore(&record(third), count + 1)?
            .unwrap()
            .citation
            == Some(third)
    );
    Ok(())
}

fn outcome(n: u64, at: u64, settlement: Digest, whole: bool, paid: bool) -> Publication {
    Publication::Outcome {
        evidence: at,
        action: action(n),
        horizon_ns: 1,
        fill: action(n + 1),
        settlement,
        whole,
        paid,
    }
}

#[test]
fn withdrawal_fixes_only_the_award_of_a_known_trial() -> Result<(), String> {
    let f = Fixture::new();
    let mut writer = f.writer();
    let mut input = f.open();
    let first = action(2);
    append(&mut writer, &f.issue(1))?;
    append(&mut writer, &outcome(1, 2, first, false, true))?;
    append(
        &mut writer,
        &Publication::Retract {
            settlement: first,
            evidence: 3,
        },
    )?;
    let cited = input.poll(4)?.citation.unwrap();
    assert_eq!((cited.outcomes, cited.withdrawals), (1, 1));
    let mut corrected = f.open();
    corrected.resume(cited)?;
    append(&mut writer, &outcome(1, 4, action(4), false, false))?;
    let correction = corrected.poll(5)?.citation.unwrap();
    assert_eq!(correction.outcomes, 2);
    assert!(
        Replay::open(&f.path)?
            .restore(&record(correction), 5)?
            .unwrap()
            .citation
            == Some(correction)
    );
    append(
        &mut writer,
        &Publication::Retract {
            settlement: action(4),
            evidence: 5,
        },
    )?;
    append(&mut writer, &outcome(1, 6, action(6), true, false))?;
    assert!(corrected.poll(7).is_err());
    Ok(())
}

#[test]
fn withdrawal_invalidates_just_the_dependent_calibration() -> Result<(), String> {
    // Use one recorded determination per event. The two controlled order
    // probes have distinct sides (buy vs sell) and share no calibration observations.
    let f = Fixture::new();
    let source =
        include_bytes!("../../../../../reading/tests/fixtures/kalshi_kxhighny_settled.json");
    let page: Value = serde_json::from_slice(source).map_err(reason)?;
    let mut events = BTreeMap::new();
    for market in page["markets"].as_array().unwrap() {
        events
            .entry(market["event_ticker"].as_str().unwrap())
            .or_insert(market);
    }
    let design = Design {
        model: f.model.clone(),
        registered_through: 0,
        evidence_sha256: BlobStore::for_tape_dir(&f.path)
            .put(source)
            .map_err(reason)?,
        origin: f.market.origin.clone(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: f.market.horizon_ns,
        route_rtt: false,
        max_age_ns: 1000,
        drift: "1/100".into(),
        risk_rank: 0,
    };
    let plan = f.path.join("design");
    fs::write(&plan, serde_json::to_vec(&design).map_err(reason)?).map_err(reason)?;
    let open = || Reader::open(&f.path, f.path.join("forecast"), Some(&plan)).unwrap();
    let mut reader = open();
    let mut w = f.writer();
    let issue = |n, listing: &[u8], buy: bool| {
        let Publication::Issue(mut row) = f.issue(n) else {
            unreachable!()
        };
        row.orders[0].listing.1 = listing.to_vec();
        row.orders[0].buy = buy;
        row.cells = CELLS
            .map(|bits| (vec![bits], if bits.1 { "1/12" } else { "5/12" }.into()))
            .into();
        Publication::Issue(row)
    };
    let mut n = 1;
    let mut settlements = Vec::new();
    for (i, market) in events.values().enumerate() {
        let ticker = market["ticker"].as_str().unwrap();
        let paid = match market["result"].as_str().unwrap() {
            "yes" => true,
            "no" => false,
            result => return Err(format!("unexpected result {result}")),
        };
        let settlement = tape::blob::sha256_bytes(&serde_json::to_vec(market).map_err(reason)?);
        let buy = i % 2 == 0;
        append(&mut w, &issue(n, ticker.as_bytes(), buy))?;
        append(&mut w, &outcome(n, n + 1, settlement, i % 4 < 2, paid))?;
        settlements.push(settlement);
        n += 2;
    }
    // The most recent witnesses have one prospective bound per stratum.
    let listing = f.market.listing.1.as_slice();
    append(&mut w, &issue(n, listing, true))?;
    append(&mut w, &issue(n + 1, listing, false))?;
    let before = reader.poll(n + 2)?.clone();
    assert_eq!(before.active.len(), 2);
    assert!(Arc::ptr_eq(&before.active, &reader.poll(n + 2)?.active));
    assert!(f.open().poll(n + 2)?.active.is_empty());
    let untouched = before.active.iter().find(|b| b.receipt == n + 1).unwrap();
    // The publication still cites the original bound. The receipt fold
    // has already withdrawn one outcome used exclusively by the other stratum.
    let first_market = events.values().next().ok_or("missing recorded market")?;
    let claim = (
        f.market.listing.0.clone(),
        first_market["ticker"].as_str().unwrap().as_bytes().to_vec(),
    );
    let localized = Disputes(BTreeMap::from([(claim.clone(), (2, n + 2))]));
    let usable: Vec<_> = before.supported(&localized).collect();
    assert_eq!(usable.len(), 1);
    assert!(Arc::ptr_eq(untouched, usable[0]));
    let inherited = Disputes(BTreeMap::from([(claim.clone(), (0, n + 2))]));
    assert_eq!(before.supported(&inherited).count(), 0);
    assert_eq!(before.supported(&Disputes::default()).count(), 2);
    // The recorded BTC quote has not changed. A clock crossing must
    // wake the decision exactly at issue and exactly at expiry.
    let mut view = Folded::default();
    let at = |t| view::Stamp {
        wall_ns: t,
        monotonic_ns: t,
    };
    view.apply(1, at(1), &f.book);
    view.view.advance(n + 2, at(n + 2));
    let current = |view: &Folded, now, disputes: &Disputes| {
        let snapshot = crate::outcome::menu::PricingSnapshot::of_market(view).unwrap();
        let (laws, next) = before.applicable(&snapshot, now, disputes);
        (laws.len(), next)
    };
    let clean = Disputes::default();
    let until = n + design.max_age_ns;
    assert_eq!(current(&view, n - 1, &clean), (0, Some(n)));
    assert_eq!(current(&view, n, &clean), (1, Some(n + 1)));
    assert_eq!(current(&view, n + 1, &clean), (2, Some(until)));
    assert_eq!(current(&view, n + 1, &localized), (1, Some(until + 1)));
    assert_eq!(current(&view, n + 1, &inherited), (0, None));
    assert_eq!(current(&view, until, &clean), (1, Some(until + 1)));
    assert_eq!(current(&view, until + 1, &clean), (0, None));
    view.apply(n + 3, at(n + 3), &f.book);
    assert_eq!(current(&view, n + 3, &clean), (0, None));
    append(
        &mut w,
        &Publication::Retract {
            settlement: settlements[0],
            evidence: n + 2,
        },
    )?;
    let after = reader.poll(n + 3)?.clone();
    assert_eq!(after.active.len(), 1);
    assert!(Arc::ptr_eq(untouched, &after.active[0]));
    let cited = after.citation.unwrap();
    let mut cold = Replay::open(&f.path)?;
    let rebuilt = cold.restore(&record(cited), n + 3)?.unwrap();
    assert_eq!(rebuilt.active.len(), 1);
    assert_eq!(rebuilt.active[0].receipt, n + 1);
    let held = Arc::clone(&rebuilt.active);
    let same = cold.restore(&record(cited), n + 4)?.unwrap();
    assert!(Arc::ptr_eq(&held, &same.active));
    let mut restored = open();
    restored.resume(cited)?;
    // The original execution is immutable. A corrected award restores
    // that same trial, and can inform the next forecast only.
    append(&mut w, &outcome(1, n + 3, action(n + 3), true, true))?;
    append(&mut w, &issue(n + 4, listing, true))?;
    let fixed = restored.poll(n + 5)?;
    assert_eq!(fixed.active.len(), 2);
    assert!(fixed.active.iter().all(|b| b.receipt > n));
    let fixed_citation = fixed.citation;
    assert!(fixed_citation == reader.poll(n + 5)?.citation);
    append(
        &mut w,
        &Publication::Invalidate {
            evidence: n + 5,
            model: design.model,
            claim,
            first: 0,
        },
    )?;
    assert_eq!(reader.poll(n + 5)?.active.len(), 2);
    let removed = reader.poll(n + 6)?;
    assert!(removed.active.is_empty());
    let head = removed.citation.unwrap();
    assert_eq!(head.withdrawals, 2);
    assert!(cold
        .restore(&record(head), n + 6)?
        .unwrap()
        .active
        .is_empty());
    let mut reopened = open();
    reopened.resume(head)?;
    assert!(reopened.poll(n + 6)?.active.is_empty());
    append(&mut w, &issue(n + 6, listing, true))?;
    assert!(reader.poll(n + 7).is_err());
    assert!(reopened.poll(n + 7).is_err());
    Ok(())
}

#[test]
fn model_withdrawals_are_bound_to_one_authenticated_training_prefix() -> Result<(), String> {
    for (evidence, first, other_tape, duplicate) in [
        (0, 0, false, false),
        (3, 1, false, false),
        (3, 0, true, false),
        (3, 0, false, true),
    ] {
        let f = Fixture::new();
        let mut reader = f.open();
        let mut writer = f.writer();
        let mut model = f.model.clone();
        if other_tape {
            model.tape = action(13);
        }
        let row = Publication::Invalidate {
            evidence,
            model,
            first,
            claim: f.market.listing.clone(),
        };
        append(&mut writer, &row)?;
        if duplicate {
            assert_eq!(reader.poll(evidence + 1)?.citation.unwrap().withdrawals, 1);
            append(&mut writer, &row)?;
        }
        assert!(reader.poll(evidence + 2).is_err());
    }
    Ok(())
}

#[test]
fn in_memory_direct_ledger_matches_snapshot_applicable_and_book_freshness() -> Result<(), String> {
    let f = Fixture::new();
    let blobs = BlobStore::for_tape_dir(&f.path);
    let source =
        include_bytes!("../../../../../reading/tests/fixtures/kalshi_kxhighny_settled.json");
    let page: Value = serde_json::from_slice(source).map_err(reason)?;
    let mut events = BTreeMap::new();
    for market in page["markets"].as_array().unwrap() {
        events
            .entry(market["event_ticker"].as_str().unwrap())
            .or_insert(market);
    }
    let design = Design {
        model: f.model.clone(),
        registered_through: 0,
        evidence_sha256: blobs.put(source).map_err(reason)?,
        origin: f.market.origin.clone(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: f.market.horizon_ns,
        route_rtt: false,
        max_age_ns: 1000,
        drift: "1/100".into(),
        risk_rank: 0,
    };
    let mut ledger = Ledger::in_memory(f.model.tape, BlobStore::new(f.path.join("unused")));
    ledger.authorize_designs(&blobs, vec![design.clone()])?;

    let issue = |n, listing: &[u8], buy: bool| {
        let Publication::Issue(mut row) = f.issue(n) else {
            unreachable!()
        };
        row.orders[0].listing.1 = listing.to_vec();
        row.orders[0].buy = buy;
        row.cells = CELLS
            .map(|bits| (vec![bits], if bits.1 { "1/12" } else { "5/12" }.into()))
            .into();
        Publication::Issue(row)
    };
    let mut n = 1;
    let mut rows = Vec::new();
    for (i, market) in events.values().enumerate() {
        let ticker = market["ticker"].as_str().unwrap();
        let paid = match market["result"].as_str().unwrap() {
            "yes" => true,
            "no" => false,
            result => return Err(format!("unexpected result {result}")),
        };
        let settlement = tape::blob::sha256_bytes(&serde_json::to_vec(market).map_err(reason)?);
        rows.push(issue(n, ticker.as_bytes(), i % 2 == 0));
        rows.push(outcome(n, n + 1, settlement, i % 4 < 2, paid));
        n += 2;
    }
    let listing = f.market.listing.1.as_slice();
    rows.push(issue(n, listing, true));
    rows.push(issue(n + 1, listing, false));
    ledger.apply_direct(n + 2, rows)?;

    let mut folded = Folded::default();
    let at = |t| view::Stamp {
        wall_ns: t,
        monotonic_ns: t,
    };
    folded.apply(1, at(1), &f.book);
    folded.view.advance(n + 2, at(n + 2));
    let clean = Disputes::default();
    let first_market = events.values().next().ok_or("missing recorded market")?;
    let claim = (
        f.market.listing.0.clone(),
        first_market["ticker"].as_str().unwrap().as_bytes().to_vec(),
    );
    let localized = Disputes(BTreeMap::from([(claim.clone(), (2, n + 2))]));
    let inherited = Disputes(BTreeMap::from([(claim, (0, n + 2))]));

    assert_eq!(ledger.active_bounds(&folded, n + 2, n - 1, &clean).len(), 0);
    assert_eq!(ledger.active_bounds(&folded, n + 2, n, &clean).len(), 1);
    assert_eq!(ledger.active_bounds(&folded, n + 2, n + 1, &clean).len(), 2);
    assert_eq!(
        ledger.active_bounds(&folded, n + 2, n + 1, &localized).len(),
        1
    );
    assert_eq!(
        ledger.active_bounds(&folded, n + 2, n + 1, &inherited).len(),
        0
    );
    assert_eq!(
        ledger
            .active_bounds(&folded, n + 2, n + design.max_age_ns, &clean)
            .len(),
        1
    );
    assert_eq!(
        ledger
            .active_bounds(&folded, n + 2, n + design.max_age_ns + 1, &clean)
            .len(),
        0
    );
    // Advancing the book retires all stale bounds bound to book cut 1.
    folded.apply(n + 3, at(n + 3), &f.book);
    assert_eq!(ledger.active_bounds(&folded, n + 4, n + 1, &clean).len(), 0);
    Ok(())
}

#[test]
fn cross_tape_wall_clock_causal_issue_is_accepted_and_past_or_missing_wall_is_refused()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = BlobStore::for_tape_dir(&f.path)
        .put(b"cross-tape-h1-graduation-scorecard")
        .map_err(reason)?;
    let mut trained_tape = f.model.tape;
    trained_tape[0] ^= 0xFF;
    let max_maturity_wall_ns = 1_766_000_000_000_000_000u64;
    let cross_model = Model {
        tape: trained_tape,
        trained_through: 100_000,
        weights_sha256: f.model.weights_sha256,
        prior_sha256: None,
        max_maturity_wall_ns: Some(max_maturity_wall_ns),
    };
    let design = Design {
        model: cross_model.clone(),
        registered_through: 0,
        evidence_sha256,
        origin: f.market.origin.clone(),
        account: None,
        basis: f.market.basis,
        horizon_ns: f.market.horizon_ns,
        route_rtt: false,
        max_age_ns: 60_000_000_000,
        drift: "1/20".into(),
        risk_rank: 0,
    };
    let design_path = f.path.join("design.json");
    fs::write(&design_path, serde_json::to_vec(&design).map_err(reason)?).map_err(reason)?;

    // Positive control: strictly prospective cross-tape Issue (wall_ns > max_maturity_wall_ns)
    // is accepted, activates a live Bound, and leaves Snapshot::trained_through = None so
    // live-tape dispute cuts <= model.trained_through never cross-invalidate the foreign tape cut.
    let mut reader = Reader::open(&f.path, f.path.join("forecast"), Some(&design_path))?;
    let mut w = f.writer();
    let mut subj = f.market.clone();
    subj.action_id = action(10);
    let future_issue = Publication::Issue(Issue {
        monotonic_ns: 10,
        wall_ns: Some(max_maturity_wall_ns + 1),
        evidence: 2,
        chain: f.chain,
        model: cross_model.clone(),
        orders: vec![subj],
        cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
        lineage: vec![vec![f.chain]],
        missing_sources: vec![0],
        epistemic: None,
    });
    append(&mut w, &future_issue)?;
    let snap = reader.poll(3)?;
    assert_eq!(snap.citation.unwrap().questions, 1);
    // At trials == 0, anytime-valid Calibration starts wide (radius == 1, empty active bounds)
    // and narrows automatically only as prospective live outcomes arrive.
    assert_eq!(snap.active.len(), 0);
    assert_eq!(snap.trained_through, None);

    // Adversarial control 1: cross-tape Issue at wall_ns <= max_maturity_wall_ns is refused.
    let mut subj_past = f.market.clone();
    subj_past.action_id = action(11);
    let past_issue = Publication::Issue(Issue {
        monotonic_ns: 11,
        wall_ns: Some(max_maturity_wall_ns),
        evidence: 4,
        chain: f.chain,
        model: cross_model.clone(),
        orders: vec![subj_past],
        cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
        lineage: vec![vec![f.chain]],
        missing_sources: vec![0],
        epistemic: None,
    });
    append(&mut w, &past_issue)?;
    assert!(reader.poll(5).is_err());

    // Adversarial control 2: cross-tape Issue without wall_ns is refused.
    let f2 = Fixture::new();
    let mut r2 = f2.open();
    let mut w2 = f2.writer();
    let mut subj_none = f2.market.clone();
    subj_none.action_id = action(12);
    let missing_wall = Publication::Issue(Issue {
        monotonic_ns: 12,
        wall_ns: None,
        evidence: 2,
        chain: f2.chain,
        model: cross_model,
        orders: vec![subj_none],
        cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
        lineage: vec![vec![f2.chain]],
        missing_sources: vec![0],
        epistemic: None,
    });
    append(&mut w2, &missing_wall)?;
    assert!(r2.poll(3).is_err());
    Ok(())
}

#[test]
fn multi_design_covers_multiple_origins_and_bases_and_refuses_duplicate_ranks_or_scopes()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = BlobStore::for_tape_dir(&f.path)
        .put(b"multi-scope-h1-graduation-scorecard")
        .map_err(reason)?;
    let mut trained_tape = f.model.tape;
    trained_tape[0] ^= 0xAA;
    let max_wall = 1_766_000_000_000_000_000u64;
    let model = Model {
        tape: trained_tape,
        trained_through: 50_000,
        weights_sha256: f.model.weights_sha256,
        prior_sha256: None,
        max_maturity_wall_ns: Some(max_wall),
    };
    let make = |origin: &str, basis: Basis, horizon_ns: u64, risk_rank: u64| Design {
        model: model.clone(),
        registered_through: 0,
        evidence_sha256,
        origin: origin.to_owned(),
        account: None,
        basis,
        horizon_ns,
        route_rtt: false,
        max_age_ns: 60_000_000_000,
        drift: "1/20".into(),
        risk_rank,
    };

    // Positive control: JSON array of 2 distinct (origin, basis, horizon) designs with unique ranks.
    let valid_list = vec![
        make("kalshi", Basis::Displayed, 1, 0),
        make("polymarket-us", Basis::TradedThrough, 60_000_000_000, 1),
    ];
    let p_valid = f.path.join("multi_valid.json");
    fs::write(&p_valid, serde_json::to_vec(&valid_list).map_err(reason)?).map_err(reason)?;
    let mut reader = Reader::open(&f.path, f.path.join("forecast"), Some(&p_valid))?;
    let mut w = f.writer();
    let mut s1 = f.market.clone();
    s1.action_id = action(101);
    let mut s2 = f.market.clone();
    s2.action_id = action(102);
    s2.origin = "polymarket-us".into();
    s2.immediate = false;
    s2.basis = Basis::TradedThrough;
    s2.horizon_ns = 60_000_000_000;
    for (ev, subj) in [(2u64, s1), (3u64, s2)] {
        append(
            &mut w,
            &Publication::Issue(Issue {
                monotonic_ns: ev,
                wall_ns: Some(max_wall + ev),
                evidence: ev,
                chain: f.chain,
                model: model.clone(),
                orders: vec![subj],
                cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
                lineage: vec![vec![f.chain]],
                missing_sources: vec![0],
                epistemic: None,
            }),
        )?;
    }
    let snap = reader.poll(4)?;
    assert_eq!(snap.citation.unwrap().questions, 2);

    // Adversarial 1: empty design list is refused.
    let p_empty = f.path.join("multi_empty.json");
    fs::write(&p_empty, b"[]").map_err(reason)?;
    assert!(Reader::open(&f.path, f.path.join("forecast"), Some(&p_empty)).is_err());

    // Adversarial 2: duplicate risk_rank is refused (violates union bound).
    let p_dup_rank = f.path.join("multi_dup_rank.json");
    let dup_rank = vec![
        make("kalshi", Basis::Displayed, 1, 0),
        make("polymarket-us", Basis::Displayed, 1, 0),
    ];
    fs::write(&p_dup_rank, serde_json::to_vec(&dup_rank).map_err(reason)?).map_err(reason)?;
    assert!(Reader::open(&f.path, f.path.join("forecast"), Some(&p_dup_rank)).is_err());

    // Adversarial 3: overlapping (origin, basis, horizon_ns) scope is refused.
    let p_dup_scope = f.path.join("multi_dup_scope.json");
    let dup_scope = vec![
        make("kalshi", Basis::Displayed, 1, 0),
        make("kalshi", Basis::Displayed, 1, 1),
    ];
    fs::write(&p_dup_scope, serde_json::to_vec(&dup_scope).map_err(reason)?).map_err(reason)?;
    assert!(Reader::open(&f.path, f.path.join("forecast"), Some(&p_dup_scope)).is_err());
    Ok(())
}

#[test]
fn economic_strata_coalesce_varying_price_size_and_jittering_rtt_and_isolate_yearly_contracts()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = BlobStore::for_tape_dir(&f.path)
        .put(b"route-rtt-coalescence-evidence")
        .map_err(reason)?;
    let design = Design {
        model: f.model.clone(),
        registered_through: 0,
        evidence_sha256,
        origin: f.market.origin.clone(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: 0,
        route_rtt: true,
        max_age_ns: 60_000_000_000,
        drift: "1/100".into(),
        risk_rank: 0,
    };
    let plan = f.path.join("rtt_design.json");
    fs::write(&plan, serde_json::to_vec(&design).map_err(reason)?).map_err(reason)?;
    let mut reader = Reader::open(&f.path, f.path.join("forecast"), Some(&plan))?;
    let mut w = f.writer();

    // First enroll an unresolved 365-day contract (tte_octave = Some(4)) — must NOT block
    // subsequent 15-minute contracts (tte_octave = Some(0)) from calibrating and narrowing!
    let mut yearly_subj = f.market.clone();
    yearly_subj.action_id = action(1);
    yearly_subj.listing.1 = b"YEARLY-2027".to_vec();
    yearly_subj.arrival_ns = Some(15_100_000);
    yearly_subj.horizon_ns = 15_100_000;
    yearly_subj.ex_ante_tte_ns = Some(365 * 24 * 3600 * 1_000_000_000);
    append(
        &mut w,
        &Publication::Issue(Issue {
            monotonic_ns: 1,
            wall_ns: None,
            evidence: 1,
            chain: f.chain,
            model: f.model.clone(),
            orders: vec![yearly_subj],
            cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
            lineage: vec![vec![f.chain]],
            missing_sources: vec![0],
            epistemic: None,
        }),
    )?;

    // Now run 200 sequential 15-minute trials with DIFFERENT limit prices, DIFFERENT sizes,
    // DIFFERENT one_in weights, and DIFFERENT microsecond-jittering route RTTs — all must
    // coalesce into one HorizonBand::RouteRtt + tte_octave=Some(0) martingale and narrow radius < 1!
    let mut cut = 2u64;
    for i in 0..200u64 {
        let rtt = 15_000_000 + i * 7_331;
        let mut subj = f.market.clone();
        subj.action_id = action(10 + i);
        subj.listing.1 = format!("KXBTC15M-{i}").into_bytes();
        let cents = 10 + (i % 80);
        subj.limit = format_ratio(&exact::num::Q::from_u64_ratio(
            exact::num::Sign::Pos,
            cents,
            exact::num::PosMag::from_u64(100).unwrap(),
        ));
        subj.quantity = format!("{}", 1 + (i % 25));
        subj.one_in = 1 + (i % 5);
        subj.arrival_ns = Some(rtt);
        subj.horizon_ns = rtt;
        subj.ex_ante_tte_ns = Some(600_000_000_000); // 10 min -> octave 0
        append(
            &mut w,
            &Publication::Issue(Issue {
                monotonic_ns: cut,
                wall_ns: None,
                evidence: cut,
                chain: f.chain,
                model: f.model.clone(),
                orders: vec![subj],
                cells: CELLS
                    .map(|b| (vec![b], if b == (true, true) { "9/10" } else { "1/30" }.into()))
                    .into(),
                lineage: vec![vec![f.chain]],
                missing_sources: vec![0],
                epistemic: None,
            }),
        )?;
        let settlement = tape::blob::sha256_bytes(&format!("settle-{i}").into_bytes());
        let paid = i % 10 != 0; // matches 90% predicted probability closely
        append(
            &mut w,
            &Publication::Outcome {
                evidence: cut + 1,
                action: action(10 + i),
                horizon_ns: rtt,
                fill: settlement,
                settlement,
                whole: paid,
                paid,
            },
        )?;
        cut += 2;
    }

    // Issue one final prospective 15-min order at a brand-new price/size/RTT and verify it
    // receives a genuinely narrowed active CredalSet law (not stuck at radius == 1)!
    let mut probe = f.market.clone();
    probe.action_id = action(999);
    probe.listing.1 = b"KXBTC15M-LIVE".to_vec();
    probe.limit = "73/100".into();
    probe.quantity = "19".into();
    probe.arrival_ns = Some(16_421_999);
    probe.horizon_ns = 16_421_999;
    probe.ex_ante_tte_ns = Some(300_000_000_000);
    append(
        &mut w,
        &Publication::Issue(Issue {
            monotonic_ns: cut,
            wall_ns: None,
            evidence: cut,
            chain: f.chain,
            model: f.model.clone(),
            orders: vec![probe],
            cells: CELLS
                .map(|b| (vec![b], if b == (true, true) { "9/10" } else { "1/30" }.into()))
                .into(),
            lineage: vec![vec![f.chain]],
            missing_sources: vec![0],
            epistemic: None,
        }),
    )?;
    let snap = reader.poll(cut + 1)?;
    assert_eq!(
        snap.active.len(),
        1,
        "coalesced RouteRtt octave-0 stratum must emit an active narrowed CredalSet law despite open yearly contract"
    );
    Ok(())
}

#[test]
fn parse_designs_accepts_single_object_and_multi_scope_array_and_refuses_empty()
-> Result<(), String> {
    let f = Fixture::new();
    let d0 = Design {
        model: f.model.clone(),
        registered_through: 0,
        evidence_sha256: f.chain,
        origin: "kalshi".into(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: 0,
        route_rtt: true,
        max_age_ns: 60_000_000_000,
        drift: "1/100".into(),
        risk_rank: 0,
    };
    let mut d1 = d0.clone();
    d1.origin = "polymarket-us".into();
    d1.risk_rank = 1;

    let one_bytes = serde_json::to_vec(&d0).map_err(reason)?;
    let parsed_one = parse_designs(&one_bytes)?;
    assert_eq!(parsed_one.len(), 1);
    assert_eq!(parsed_one[0].origin, "kalshi");

    let many_bytes = serde_json::to_vec(&vec![d0, d1]).map_err(reason)?;
    let parsed_many = parse_designs(&many_bytes)?;
    assert_eq!(parsed_many.len(), 2);
    assert_eq!(parsed_many[1].origin, "polymarket-us");

    assert!(parse_designs(b"[]").is_err());
    Ok(())
}
