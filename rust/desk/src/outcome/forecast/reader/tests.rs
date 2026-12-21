use super::*;
use crate::outcome::forecast::{Basis, Issue, Model, Subject, CELLS};
use exact::name::{Agreement, Scoped};
use intake::{forecast::number, order_wire::format_ratio};
use serde_json::Value;
use std::{fs, path::PathBuf};
use tape::{
    record::{Direction, Record},
    store::{TapeConfig, TapeWriter},
};
use view::Folded;

struct Fixture {
    path: PathBuf,
    blobs: BlobStore,
    model: Model,
    market: Subject,
    book: view::Event,
    chain: Digest,
}

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sa-joint-ledger-{}-{}",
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
        let blobs = BlobStore::for_tape_dir(&path);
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
        Self {
            path,
            blobs,
            model,
            market,
            book,
            chain,
        }
    }

    fn ledger(&self) -> Ledger {
        Ledger::in_memory(self.model.tape)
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
        let _ = fs::remove_dir_all(&self.path);
    }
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
    let mut ledger = f.ledger();
    let first = action(2);
    ledger.apply_direct(
        4,
        vec![
            f.issue(1),
            outcome(1, 2, first, false, true),
            Publication::Retract {
                settlement: first,
                evidence: 3,
            },
        ],
    )?;
    let cited = ledger.citation().unwrap();
    assert_eq!((cited.outcomes, cited.withdrawals), (1, 1));
    ledger.apply_direct(5, vec![outcome(1, 4, action(4), false, false)])?;
    assert_eq!(ledger.citation().unwrap().outcomes, 2);
    // Changing the immutable fill witness on a second retraction must fail closed.
    let err = ledger.apply_direct(
        7,
        vec![
            Publication::Retract {
                settlement: action(4),
                evidence: 5,
            },
            outcome(1, 6, action(6), true, false),
        ],
    );
    assert!(err.is_err());
    Ok(())
}

#[test]
fn withdrawal_invalidates_just_the_dependent_calibration_and_respects_book_freshness()
-> Result<(), String> {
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
        evidence_sha256: f.blobs.put(source).map_err(reason)?,
        origin: f.market.origin.clone(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: f.market.horizon_ns,
        route_rtt: false,
        max_age_ns: 1000,
        drift: "1/100".into(),
        risk_rank: 0,
    };
    let mut ledger = f.ledger();
    ledger.authorize_designs(&f.blobs, vec![design.clone()])?;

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
    let mut settlements = Vec::new();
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
        settlements.push(settlement);
        n += 2;
    }
    let listing = f.market.listing.1.as_slice();
    rows.push(issue(n, listing, true));
    rows.push(issue(n + 1, listing, false));
    ledger.apply_direct(n + 2, rows)?;

    let before = ledger.snapshot();
    assert_eq!(before.active.len(), 2);
    let untouched = before.active.iter().find(|b| b.receipt == n + 1).unwrap();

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
    let inherited = Disputes(BTreeMap::from([(claim.clone(), (0, n + 2))]));

    assert_eq!(before.active_bounds(&folded, n + 2, n - 1, &clean).len(), 0);
    assert_eq!(before.active_bounds(&folded, n + 2, n, &clean).len(), 1);
    assert_eq!(before.active_bounds(&folded, n + 2, n + 1, &clean).len(), 2);
    assert_eq!(
        before.active_bounds(&folded, n + 2, n + 1, &localized).len(),
        1
    );
    assert_eq!(
        before.active_bounds(&folded, n + 2, n + 1, &inherited).len(),
        0
    );
    assert_eq!(
        before
            .active_bounds(&folded, n + 2, n + design.max_age_ns, &clean)
            .len(),
        1
    );
    assert_eq!(
        before
            .active_bounds(&folded, n + 2, n + design.max_age_ns + 1, &clean)
            .len(),
        0
    );

    // Retracting settlement 0 drops ONLY the buy=true stratum bound, leaving buy=false untouched.
    ledger.apply_direct(
        n + 3,
        vec![Publication::Retract {
            settlement: settlements[0],
            evidence: n + 2,
        }],
    )?;
    let after = ledger.snapshot();
    assert_eq!(after.active.len(), 1);
    assert!(Arc::ptr_eq(untouched, &after.active[0]));

    // Advancing the book retires stale bounds bound to book cut 1.
    folded.apply(n + 3, at(n + 3), &f.book);
    assert_eq!(after.active_bounds(&folded, n + 4, n + 1, &clean).len(), 0);

    // Corrected award restores the retracted trial and permits new bounds; model invalidation drops all.
    ledger.apply_direct(
        n + 5,
        vec![
            outcome(1, n + 3, action(n + 3), true, true),
            issue(n + 4, listing, true),
        ],
    )?;
    assert_eq!(ledger.snapshot().active.len(), 2);

    ledger.apply_direct(
        n + 6,
        vec![Publication::Invalidate {
            evidence: n + 5,
            model: design.model,
            claim,
            first: 0,
        }],
    )?;
    assert!(ledger.snapshot().active.is_empty());
    assert_eq!(ledger.citation().unwrap().withdrawals, 2);
    assert!(ledger
        .apply_direct(n + 7, vec![issue(n + 6, listing, true)])
        .is_err());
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
        let mut ledger = f.ledger();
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
        if duplicate {
            ledger.apply_direct(evidence + 1, vec![row.clone()])?;
            assert_eq!(ledger.citation().unwrap().withdrawals, 1);
            assert!(ledger.apply_direct(evidence + 2, vec![row]).is_err());
        } else {
            assert!(ledger.apply_direct(evidence + 2, vec![row]).is_err());
        }
    }
    Ok(())
}

#[test]
fn cross_tape_wall_clock_causal_issue_is_accepted_and_past_or_missing_wall_is_refused()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = f
        .blobs
        .put(b"cross-tape-h4-graduation-scorecard")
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

    let mut ledger = f.ledger();
    ledger.authorize_designs(&f.blobs, vec![design])?;
    let mut subj = f.market.clone();
    subj.action_id = action(10);
    ledger.apply_direct(
        3,
        vec![Publication::Issue(Issue {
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
        })],
    )?;
    let snap = ledger.snapshot();
    assert_eq!(snap.citation.unwrap().questions, 1);
    assert_eq!(snap.active.len(), 0);
    assert_eq!(snap.trained_through, None);

    // Adversarial 1: cross-tape Issue at wall_ns <= max_maturity_wall_ns is refused.
    let mut subj_past = f.market.clone();
    subj_past.action_id = action(11);
    assert!(ledger
        .apply_direct(
            5,
            vec![Publication::Issue(Issue {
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
            })],
        )
        .is_err());

    // Adversarial 2: cross-tape Issue without wall_ns is refused.
    let mut ledger2 = f.ledger();
    let mut subj_none = f.market.clone();
    subj_none.action_id = action(12);
    assert!(ledger2
        .apply_direct(
            3,
            vec![Publication::Issue(Issue {
                monotonic_ns: 12,
                wall_ns: None,
                evidence: 2,
                chain: f.chain,
                model: cross_model,
                orders: vec![subj_none],
                cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
                lineage: vec![vec![f.chain]],
                missing_sources: vec![0],
                epistemic: None,
            })],
        )
        .is_err());
    Ok(())
}

#[test]
fn multi_design_covers_multiple_origins_and_bases_and_refuses_duplicate_ranks_or_scopes()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = f
        .blobs
        .put(b"multi-scope-h4-graduation-scorecard")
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

    let valid_list = vec![
        make("kalshi", Basis::Displayed, 1, 0),
        make("polymarket-us", Basis::TradedThrough, 60_000_000_000, 1),
    ];
    let mut ledger = f.ledger();
    ledger.authorize_designs(&f.blobs, valid_list)?;
    let mut s1 = f.market.clone();
    s1.action_id = action(101);
    let mut s2 = f.market.clone();
    s2.action_id = action(102);
    s2.origin = "polymarket-us".into();
    s2.immediate = false;
    s2.basis = Basis::TradedThrough;
    s2.horizon_ns = 60_000_000_000;
    ledger.apply_direct(
        4,
        vec![
            Publication::Issue(Issue {
                monotonic_ns: 2,
                wall_ns: Some(max_wall + 2),
                evidence: 2,
                chain: f.chain,
                model: model.clone(),
                orders: vec![s1],
                cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
                lineage: vec![vec![f.chain]],
                missing_sources: vec![0],
                epistemic: None,
            }),
            Publication::Issue(Issue {
                monotonic_ns: 3,
                wall_ns: Some(max_wall + 3),
                evidence: 3,
                chain: f.chain,
                model: model.clone(),
                orders: vec![s2],
                cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
                lineage: vec![vec![f.chain]],
                missing_sources: vec![0],
                epistemic: None,
            }),
        ],
    )?;
    assert_eq!(ledger.citation().unwrap().questions, 2);

    // Adversarial 1: empty design list is refused.
    assert!(f.ledger().authorize_designs(&f.blobs, Vec::new()).is_err());

    // Adversarial 2: duplicate risk_rank is refused (violates union bound).
    assert!(f
        .ledger()
        .authorize_designs(
            &f.blobs,
            vec![
                make("kalshi", Basis::Displayed, 1, 0),
                make("polymarket-us", Basis::Displayed, 1, 0),
            ],
        )
        .is_err());

    // Adversarial 3: overlapping (origin, basis, horizon_ns) scope is refused.
    assert!(f
        .ledger()
        .authorize_designs(
            &f.blobs,
            vec![
                make("kalshi", Basis::Displayed, 1, 0),
                make("kalshi", Basis::Displayed, 1, 1),
            ],
        )
        .is_err());
    Ok(())
}

#[test]
fn economic_strata_coalesce_varying_price_size_and_jittering_rtt_and_isolate_yearly_contracts()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = f
        .blobs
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
    let mut ledger = f.ledger();
    ledger.authorize_designs(&f.blobs, vec![design])?;

    let mut rows = Vec::new();
    let mut yearly_subj = f.market.clone();
    yearly_subj.action_id = action(1);
    yearly_subj.listing.1 = b"YEARLY-2027".to_vec();
    yearly_subj.arrival_ns = Some(15_100_000);
    yearly_subj.horizon_ns = 15_100_000;
    yearly_subj.ex_ante_tte_ns = Some(365 * 24 * 3600 * 1_000_000_000);
    rows.push(Publication::Issue(Issue {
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
    }));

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
        subj.ex_ante_tte_ns = Some(600_000_000_000);
        rows.push(Publication::Issue(Issue {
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
        }));
        let settlement = tape::blob::sha256_bytes(&format!("settle-{i}").into_bytes());
        let paid = i % 10 != 0;
        rows.push(Publication::Outcome {
            evidence: cut + 1,
            action: action(10 + i),
            horizon_ns: rtt,
            fill: settlement,
            settlement,
            whole: paid,
            paid,
        });
        cut += 2;
    }

    let mut probe = f.market.clone();
    probe.action_id = action(999);
    probe.listing.1 = b"KXBTC15M-LIVE".to_vec();
    probe.limit = "73/100".into();
    probe.quantity = "19".into();
    probe.arrival_ns = Some(16_421_999);
    probe.horizon_ns = 16_421_999;
    probe.ex_ante_tte_ns = Some(300_000_000_000);
    rows.push(Publication::Issue(Issue {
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
    }));
    ledger.apply_direct(cut + 1, rows)?;
    assert_eq!(
        ledger.snapshot().active.len(),
        1,
        "coalesced RouteRtt octave-0 stratum must emit an active narrowed CredalSet law despite open yearly contract"
    );
    Ok(())
}

#[test]
fn parse_designs_requires_canonical_non_empty_array() -> Result<(), String> {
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

    // Canonical array succeeds for 1 or N designs.
    let single_arr = serde_json::to_vec(&vec![d0.clone()]).map_err(reason)?;
    assert_eq!(parse_designs(&single_arr)?.len(), 1);
    let multi_arr = serde_json::to_vec(&vec![d0.clone(), d1]).map_err(reason)?;
    let parsed_many = parse_designs(&multi_arr)?;
    assert_eq!(parsed_many.len(), 2);
    assert_eq!(parsed_many[1].origin, "polymarket-us");

    // Legacy unwrapped single object and empty array are both refused.
    let legacy_obj = serde_json::to_vec(&d0).map_err(reason)?;
    assert!(parse_designs(&legacy_obj).is_err());
    assert!(parse_designs(b"[]").is_err());
    Ok(())
}

#[test]
fn multi_leg_cross_venue_issue_calibrates_emits_active_bound_and_checks_all_leg_books()
-> Result<(), String> {
    let f = Fixture::new();
    let evidence_sha256 = f
        .blobs
        .put(b"cross-venue-kalshi-pmus-assay-evidence")
        .map_err(reason)?;
    let kalshi_design = Design {
        model: f.model.clone(),
        registered_through: 0,
        evidence_sha256,
        origin: "kalshi".into(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: 0,
        route_rtt: true,
        max_age_ns: 60_000_000_000,
        drift: "1/200".into(),
        risk_rank: 0,
    };
    let pmus_design = Design {
        model: f.model.clone(),
        registered_through: 0,
        evidence_sha256,
        origin: "polymarket-us".into(),
        account: None,
        basis: Basis::Displayed,
        horizon_ns: 0,
        route_rtt: true,
        max_age_ns: 30_000_000_000,
        drift: "1/200".into(),
        risk_rank: 1,
    };

    let mut ledger = f.ledger();
    ledger.authorize_designs(&f.blobs, vec![kalshi_design.clone(), pmus_design.clone()])?;

    let make_2leg_cells = || -> Vec<(Vec<(bool, bool)>, String)> {
        let mut cells = Vec::with_capacity(16);
        for &a in &CELLS {
            for &b in &CELLS {
                let mass = if a == (true, true) && b == (true, false) {
                    "17/20"
                } else {
                    "1/100"
                };
                cells.push((vec![a, b], mass.into()));
            }
        }
        cells
    };

    let make_pair = |ev: u64, k_code: &str, p_code: &str, k_book: u64, p_book: u64| {
        let rtt_k = 12_000_000 + ev * 11;
        let rtt_p = 18_000_000 + ev * 13;
        let mut sk = f.market.clone();
        sk.action_id = action(ev * 2);
        sk.origin = "kalshi".into();
        sk.listing = (b"kalshi market".to_vec(), k_code.as_bytes().to_vec());
        sk.book = k_book;
        sk.buy = true;
        sk.arrival_ns = Some(rtt_k);
        sk.horizon_ns = rtt_k;
        sk.ex_ante_tte_ns = Some(600_000_000_000);

        let mut sp = f.market.clone();
        sp.action_id = action(ev * 2 + 1);
        sp.origin = "polymarket-us".into();
        sp.listing = (b"pmus market".to_vec(), p_code.as_bytes().to_vec());
        sp.book = p_book;
        sp.buy = false;
        sp.arrival_ns = Some(rtt_p);
        sp.horizon_ns = rtt_p;
        sp.ex_ante_tte_ns = Some(600_000_000_000);

        (
            Publication::Issue(Issue {
                monotonic_ns: ev,
                wall_ns: None,
                evidence: ev,
                chain: f.chain,
                model: f.model.clone(),
                orders: vec![sk, sp],
                cells: make_2leg_cells(),
                lineage: vec![vec![f.chain], vec![f.chain]],
                missing_sources: vec![0, 0],
                epistemic: None,
            }),
            rtt_k,
            rtt_p,
        )
    };

    let mut cut = 1u64;
    for i in 0..300u64 {
        let (iss, rtt_k, rtt_p) = make_pair(
            cut,
            &format!("KXBTC15M-{i}"),
            &format!("PMBTC15M-{i}"),
            1,
            1,
        );
        let sk_settle = tape::blob::sha256_bytes(&format!("k-settle-{i}").into_bytes());
        let sp_settle = tape::blob::sha256_bytes(&format!("p-settle-{i}").into_bytes());
        let ok = Publication::Outcome {
            evidence: cut + 1,
            action: action(cut * 2),
            horizon_ns: rtt_k,
            fill: sk_settle,
            settlement: sk_settle,
            whole: true,
            paid: true,
        };
        let op = Publication::Outcome {
            evidence: cut + 2,
            action: action(cut * 2 + 1),
            horizon_ns: rtt_p,
            fill: sp_settle,
            settlement: sp_settle,
            whole: true,
            paid: false,
        };
        ledger.apply_direct(cut + 3, vec![iss, ok, op])?;
        cut += 3;
    }

    let (live_pair, _, _) = make_pair(cut, "KXBTC15M-LIVE", "PMBTC15M-LIVE", 1, 2);
    ledger.apply_direct(cut + 1, vec![live_pair])?;

    let mut folded = Folded::default();
    let stamp = |t| view::Stamp {
        wall_ns: t,
        monotonic_ns: t,
    };
    let book_ev = |origin: &str, reg: &[u8], code: &[u8]| view::Event::BookSnapshot {
        origin: origin.into(),
        stream_id: 1,
        listing: Agreement::of(Scoped::of(reg, code)),
        extent: exact::schema::BookExtent::Full,
        bids: vec![exact::schema::BookLevel {
            price: exact::num::Q::from_u64_ratio(
                exact::num::Sign::Pos,
                49,
                exact::num::PosMag::from_u64(100).unwrap(),
            ),
            qty: exact::num::Q::from_u64(10),
        }],
        asks: vec![exact::schema::BookLevel {
            price: exact::num::Q::from_u64_ratio(
                exact::num::Sign::Pos,
                51,
                exact::num::PosMag::from_u64(100).unwrap(),
            ),
            qty: exact::num::Q::from_u64(10),
        }],
        sequence: None,
    };
    folded.apply(
        1,
        stamp(1),
        &book_ev("kalshi", b"kalshi market", b"KXBTC15M-LIVE"),
    );
    folded.apply(
        2,
        stamp(2),
        &book_ev("polymarket-us", b"pmus market", b"PMBTC15M-LIVE"),
    );
    folded.view.advance(cut + 1, stamp(cut + 1));

    let clean = Disputes::default();
    let active = ledger.active_bounds(&folded, cut + 1, cut, &clean);
    assert_eq!(
        active.len(),
        1,
        "calibrated 2-leg cross-venue pair must emit an active Bound"
    );
    assert_eq!(active[0].orders.len(), 2);
    assert_eq!(
        active[0].until,
        cut + pmus_design.max_age_ns,
        "until must clamp to min leg max_age_ns"
    );

    // Adversarial control 1: mutating ONLY leg 2's book retires the cross-venue Bound.
    folded.apply(
        cut + 2,
        stamp(cut + 2),
        &book_ev("polymarket-us", b"pmus market", b"PMBTC15M-LIVE"),
    );
    assert_eq!(
        ledger.active_bounds(&folded, cut + 3, cut + 2, &clean).len(),
        0,
        "stale second leg book must retire multi-leg Bound"
    );

    // Adversarial control 2: uncovered leg fails closed (radius = 1, 0 active bounds).
    let mut unauth_ledger = f.ledger();
    unauth_ledger.authorize_designs(&f.blobs, vec![kalshi_design])?;
    let (unauth_pair, _, _) = make_pair(cut + 5, "KXBTC15M-UNAUTH", "PMBTC15M-UNAUTH", 1, 2);
    unauth_ledger.apply_direct(cut + 6, vec![unauth_pair])?;
    assert!(
        unauth_ledger.snapshot().active.is_empty(),
        "multi-leg issue with any uncovered leg must fail closed"
    );
    Ok(())
}
