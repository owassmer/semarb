//! A fold of one plane of the desk reads only that plane's frames (codec's declared planes). On
//! every recorded account corpus of the four connected venues, folded under today's checked-in
//! declarations: the custody fold holds every account the whole fold holds, and declares no
//! listing the whole fold reads from a catalog page; the catalog fold holds no account; the market
//! fold holds neither an account nor a listing. Each keeps the tape's sequence numbers.
use codec::Plane;
use intake::Fold;
use tape::record::{decode_body, Envelope};

const CORPORA: [&str; 5] = [
    "tape-20261214T0436Z-ibkr-account/records.bin",
    "tape-20261214T0615Z-ibkr-account/records.bin",
    "tape-20261214T0615Z-coinbase/records.bin",
    "tape-20261214T0615Z-cb-kalshi/records.bin",
    "tape-20261214T0536Z-pmus-account/records.bin",
];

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

fn folded(plane: Option<Plane>, records: &[Envelope]) -> Fold {
    let fold = Fold::declared().expect("checked-in declarations");
    let mut fold = match plane {
        Some(plane) => fold.for_plane(plane),
        None => fold,
    };
    for envelope in records {
        let outcome = fold.take(envelope);
        assert_eq!(outcome.cut, envelope.seq.0, "a plane's step keeps the tape's sequence number");
    }
    fold
}

#[test]
fn each_plane_reads_its_own_frames_and_only_advances_past_the_others() {
    for corpus in CORPORA {
        let records = load_records(corpus);
        let every = folded(None, &records);
        let custody = folded(Some(Plane::Custody), &records);
        let catalog = folded(Some(Plane::Catalog), &records);
        let market = folded(Some(Plane::Market), &records);
        let accounts = |fold: &Fold| fold.view().accounts().keys().cloned().collect::<Vec<_>>();
        assert!(!accounts(&every).is_empty(), "{corpus}: the corpus states an account");
        assert_eq!(accounts(&custody), accounts(&every), "{corpus}: custody holds every account");
        assert!(accounts(&catalog).is_empty(), "{corpus}: the catalog holds no account");
        assert!(accounts(&market).is_empty(), "{corpus}: the market holds no account");
        // A frame the declarations place on two planes (one carrying prices and listings both, as
        // a market page does) is read on each, so a plane's fold may declare listings; it never
        // declares one the whole fold does not.
        let listings = |fold: &Fold| fold.view().resolved_listings().map(|l| view::scoped_key(l.agreement.id())).collect::<std::collections::BTreeSet<_>>();
        let whole = listings(&every);
        assert!(listings(&market).is_subset(&whole), "{corpus}: the market declares no listing the whole fold does not");
        assert!(listings(&catalog).is_subset(&whole), "{corpus}: the catalog declares no listing the whole fold does not");
        assert!(listings(&custody).is_subset(&whole), "{corpus}: custody declares no listing the whole fold does not");
    }
}

fn open_book() -> (Vec<u8>, String) {
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/polymarket-us/book_open_no_settlement.json"
    )).expect("recorded PMUS book");
    let payload = &fixture["payload"];
    let slug = payload["marketData"]["marketSlug"].as_str().expect("market slug");
    (serde_json::to_vec(payload).expect("market frame"), slug.to_owned())
}

#[test]
fn native_depth_preserves_the_recorded_book_and_rejects_malformed_sides_atomically() {
    use intake::liquidity::{apply_cell, cell_read_to_market, socket_book_to_cell_read};
    use view::{Event, Market, OriginState, Stamp};

    let origin = "polymarket-us";
    let (payload, _) = open_book();
    let events = codec::declared_frame(origin, "ws/markets", "", 303, &payload).unwrap();
    let snapshot = events.iter().find(|event| matches!(event, Event::BookSnapshot { .. })).unwrap();
    let Event::BookSnapshot { listing, sequence, .. } = snapshot else { unreachable!() };
    let mut reference = Market::default();
    let stamp = Stamp { wall_ns: 123, monotonic_ns: 91 };
    reference.apply_delivery(42, stamp, snapshot, sequence.is_some(), None, |_| {
        OriginState { epoch: 2, in_maintenance: false }
    });
    let book = reference.book(origin, listing).expect("whole recorded book");
    let cell = socket_book_to_cell_read(book);
    assert_eq!((cell.bids.len(), cell.asks.len()), (31, 14));
    let mut market = cell_read_to_market(origin, listing, &cell).unwrap();
    assert_eq!(market.book(origin, listing), Some(book));
    assert_eq!(socket_book_to_cell_read(market.book(origin, listing).unwrap()), cell);

    let mut invalid = cell.clone();
    invalid.bids.swap(0, 1);
    assert!(apply_cell(&mut market, origin, listing, &invalid).is_err());
    invalid = cell.clone();
    invalid.asks[1].0 = invalid.asks[0].0;
    assert!(apply_cell(&mut market, origin, listing, &invalid).is_err());
    invalid = cell.clone();
    invalid.asks.last_mut().unwrap().1 = 0;
    assert!(apply_cell(&mut market, origin, listing, &invalid).is_err());
    invalid = cell;
    invalid.ask_scales.1 = u8::MAX;
    assert!(apply_cell(&mut market, origin, listing, &invalid).is_err());
    assert_eq!(market.book(origin, listing), Some(book));
}

/// A PMUS open is carried by a market-only book. Capture retains the venue's lifecycle
/// independently so both the catalog and the exact ledger see it after a restart.
#[test]
fn a_market_only_open_reaches_the_catalog_through_its_retained_lifecycle() {
    use intake::{bus::Publisher, lifecycle};
    use tape::record::{Direction, Record, Seq};
    use view::Event;

    let (payload, listing_code) = open_book();
    let origin = "polymarket-us";
    let channel = "ws/markets";
    let stream = 303;
    let events = codec::declared_frame(origin, channel, "", stream, &payload).expect("decode market");
    let event = events.iter().find(|event| matches!(event, Event::LifecycleSignal { .. }))
        .expect("the recorded frame states its lifecycle");
    let envelope = |seq, record| Envelope {
        seq: Seq(seq),
        stamp: tape::clock::Stamp { wall_ns: seq, monotonic_ns: seq },
        record,
    };
    let book = envelope(0, Record::Frame {
        stream_id: stream,
        origin: origin.into(),
        channel: channel.into(),
        account: String::new(),
        direction: Direction::In,
        kind: 1,
        payload,
    });
    let stated = envelope(1, lifecycle::encode_record(stream, book.seq.0, event));
    let declared = || Fold::declared().expect("declared readers");
    let mut market = Publisher::new(declared().for_plane(Plane::Market));
    let book_step = market.take(&book).expect("book").expect("market step");
    assert!(market.take(&stated).expect("ledger record").is_none());

    // A catalog following the exact ring can answer at a market-only
    // suffix, but only once the publisher has delivered the lifecycle.
    let path = std::env::temp_dir().join(format!("exact-coverage-{}.ring", std::process::id()));
    let mut exact = Publisher::new(declared().exact());
    exact.ring(&path, 1 << 16, 1, 0).unwrap();
    let mut reader = tape::shm::RingReader::open_retained(&path).unwrap();
    let mut bytes = Vec::new();
    assert!(exact.take(&book).unwrap().is_none());
    assert_eq!(reader.next(&mut bytes).unwrap(), tape::shm::Next::Idle);
    assert_eq!((reader.cut(), reader.covered()), (0, 1));

    let mut publication = exact.publication();
    let (receipt, outcome) = exact.take_predecoded_unpublished(&stated, None);
    let mut later = book.clone();
    later.seq = Seq(2);
    assert!(exact.take(&later).unwrap().is_none());
    assert_eq!(reader.next(&mut bytes).unwrap(), tape::shm::Next::Idle);
    assert_eq!(reader.covered(), 1, "the fold is ahead of publication");
    let published = publication.publish(receipt, outcome).unwrap();
    publication.pass(exact.taken());
    assert_eq!(reader.covered(), 1);
    assert_eq!(reader.next(&mut bytes).unwrap(), tape::shm::Next::Record { seq: 1 });
    let mut encoded = Vec::new();
    view::encoding::Encoded::encode(&published.step, &mut encoded);
    encoded.extend_from_slice(&published.chain);
    assert_eq!(bytes, encoded);
    assert_eq!(reader.next(&mut bytes).unwrap(), tape::shm::Next::Idle);
    assert_eq!((reader.cut(), reader.covered()), (2, 3));
    exact.rejoin(publication);
    assert_eq!(exact.chain(), published.chain);
    std::fs::remove_file(path).unwrap();

    // A stop resets the ledger at its own sequence even when every preceding
    // receipt was market-only. Compare with a ledger that advanced at the book.
    let mut sparse = Publisher::new(declared().exact());
    assert!(sparse.take(&book).unwrap().is_none());
    let stop = envelope(1, Record::Stopped { reason: "sigterm".into() });
    let stopped = sparse.take(&stop).unwrap().unwrap();
    let transition = &stopped.step.transition;
    assert!(transition.ops.contains(&view::Op::RetireSessionBooks));
    assert!(!view::Op::RetireStreamBooks { origin: origin.into(), stream_id: stream }.is_market());
    let mut replay = view::Folded::default();
    replay.view.advance(book.seq.0, book_step.step.transition.stamp);
    replay.apply_transition(transition);
    let mut expected = Vec::new();
    let mut actual = Vec::new();
    view::encoding::Encoded::encode(&replay.view, &mut expected);
    view::encoding::Encoded::encode(sparse.view(), &mut actual);
    assert_eq!(actual, expected);

    // A forecast immediately after the skipped frame borrows the market inside
    // its transition. No lane step can ever arrive for that frame.
    let mut live = Publisher::new(declared().exact());
    let lane = live.hand_market_to_lane();
    assert!(live.take(&book).expect("pass the open book").is_none());
    let forecast = envelope(1, Record::Forecast {
        cut: Seq(1),
        model_training_cut: Seq(0),
        listing_registry: "polymarket-us market".into(),
        listing_code,
        probabilities: vec!["0.5".into(), "0.5".into()],
        weights_sha256: [0; 32],
        manifest_blob: None,
    });
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let step = live.take(&forecast).expect("fold forecast");
            done.send(step.is_some()).unwrap();
        });
        let result = finished.recv_timeout(std::time::Duration::from_secs(2));
        lane.end();
        assert_eq!(result, Ok(true), "a forecast can borrow the market across a skipped tail");
    });

    for fold in [declared().exact(), declared().for_plane(Plane::Catalog)] {
        let mut straight = Publisher::new(fold);
        let initial_chain = straight.chain();
        assert!(straight.take(&book).expect("market only").is_none());
        assert_eq!(straight.taken(), 1);
        assert_eq!(straight.chain(), initial_chain);
        let snapshot = straight.snapshot().expect("after the skipped frame");
        let mut resumed = Publisher::resume(&snapshot, None).expect("resume sparse session");
        assert_eq!(resumed.fold().market().is_apart(), straight.fold().market().is_apart());
        assert!(!resumed.fold().reads(&book));
        for publisher in [&mut straight, &mut resumed] {
            let step = publisher.take(&stated).expect("fold lifecycle").expect("retained step");
            assert!(step.step.decode_error.is_none(), "{:?}", step.step.decode_error);
            assert!(step.step.transition.events().any(|applied| applied == event));
            assert!(!step.step.transition.ops.iter().any(view::Op::is_market));
            let invalid = envelope(2, lifecycle::encode_record(stream, 2, event));
            let refused = publisher.take(&invalid).expect("fold refusal").expect("refusal step");
            assert!(refused.step.decode_error.is_some());
            assert!(!refused.step.transition.events().any(|applied| applied == event));
        }
        assert_eq!(straight.chain(), resumed.chain());
        assert!(straight.snapshot().unwrap() == resumed.snapshot().unwrap());
    }
}

/// Each interval contains one retained lifecycle followed by a burst of recorded books.
/// The clock for scheduling passes the books, while the restart stays on the retained step.
#[test]
fn a_sparse_checkpoint_is_due_by_receipts_and_restarts_at_its_step() {
    use intake::{bus::Publisher, lifecycle, ops};
    use std::num::NonZeroU64;
    use tape::record::{Direction, Record, Seq};
    let (payload, _) = open_book();
    let event = codec::declared_frame("polymarket-us", "ws/markets", "", 303, &payload).unwrap()
        .into_iter().find(|event| matches!(event, view::Event::LifecycleSignal { .. })).unwrap();
    for keep in [ops::Keep::Every, ops::Keep::Newest] {
        let dir = std::env::temp_dir().join(format!("sparse-carried-{}-{}", std::process::id(), tape::clock::now().monotonic_ns));
        let mut store = ops::Store::open_dir(&dir, 0).unwrap();
        store.keep(keep);
        let mut publisher = Publisher::new(Fold::declared().unwrap().for_plane(Plane::Catalog));
        let every = NonZeroU64::new(10).unwrap();
        let advance = || ops::advance(&dir, None, every, keep, &mut |_| {}).unwrap();
        for seq in 0..20 {
            let record = if seq == 2 || seq == 11 {
                lifecycle::encode_record(303, seq - 1, &event)
            } else {
                Record::Frame {
                    stream_id: 303, origin: "polymarket-us".into(), channel: "ws/markets".into(),
                    account: String::new(), direction: Direction::In, kind: 1, payload: payload.clone(),
                }
            };
            let env = Envelope { seq: Seq(seq), stamp: tape::clock::Stamp { wall_ns: seq, monotonic_ns: seq }, record };
            if let Some(step) = publisher.take(&env).unwrap() {
                let count = ops::Counted::of(publisher.fold().count(), &step.step.receipt);
                store.append(&step, count).unwrap();
            }
            if publisher.taken().is_multiple_of(every.get()) {
                let mut carried = Vec::new();
                publisher.fold().carried(&mut carried).unwrap();
                let cut = store.next() - 1;
                assert!(store.carry_through(&publisher.chain(), &carried, cut).is_err());
                store.carry_through(&publisher.chain(), &carried, publisher.taken()).unwrap();
                let built = advance();
                assert_eq!(built.len(), 1);
                assert_eq!(built[0].cut, if seq == 9 { 2 } else { 11 });
                assert!(advance().is_empty());
                let restored = ops::restore_dir(&dir, None, u64::MAX, |_| Ok(false)).unwrap().unwrap();
                assert_eq!(restored.publisher.taken(), cut + 1);
                assert_eq!(restored.publisher.chain(), publisher.chain());
            }
        }
        drop(store);
        std::fs::remove_dir_all(dir).unwrap();
    }
}

/// A sparse plane opens at a frontier its store proves complete, not at its last step: the
/// carried checkpoint states the frontier, and the plane opens through the last step before
/// it, whatever receipts without a step lie between. Before every kept checkpoint, or at
/// receipt 0, there is nothing to open.
#[test]
fn a_sparse_plane_opens_through_the_frontier_its_store_proves() {
    use intake::{bus::Publisher, lifecycle, ops};
    use std::num::NonZeroU64;
    use tape::record::{Direction, Record, Seq};
    let (payload, _) = open_book();
    let event = codec::declared_frame("polymarket-us", "ws/markets", "", 303, &payload).unwrap()
        .into_iter().find(|event| matches!(event, view::Event::LifecycleSignal { .. })).unwrap();
    let two = ops::Keep::Last(std::num::NonZeroU16::new(2).unwrap());
    let two_all_steps = ops::Keep::SnapshotsAndAllSteps(std::num::NonZeroU16::new(2).unwrap());
    for keep in [ops::Keep::Every, ops::Keep::Newest, two, two_all_steps] {
        let dir = std::env::temp_dir().join(format!("sparse-frontier-{}-{}", std::process::id(), tape::clock::now().monotonic_ns));
        let mut store = ops::Store::open_dir(&dir, 0).unwrap();
        store.keep(keep);
        let mut publisher = Publisher::new(Fold::declared().unwrap().for_plane(Plane::Catalog));
        let every = NonZeroU64::new(10).unwrap();
        assert_eq!(ops::covered(&dir).unwrap(), None);
        let mut chains = std::collections::BTreeMap::new();
        for seq in 0..20 {
            let record = if seq == 2 || seq == 11 {
                lifecycle::encode_record(303, seq - 1, &event)
            } else {
                Record::Frame {
                    stream_id: 303, origin: "polymarket-us".into(), channel: "ws/markets".into(),
                    account: String::new(), direction: Direction::In, kind: 1, payload: payload.clone(),
                }
            };
            let env = Envelope { seq: Seq(seq), stamp: tape::clock::Stamp { wall_ns: seq, monotonic_ns: seq }, record };
            if let Some(step) = publisher.take(&env).unwrap() {
                let count = ops::Counted::of(publisher.fold().count(), &step.step.receipt);
                store.append(&step, count).unwrap();
                chains.insert(seq, publisher.chain());
            }
            if publisher.taken().is_multiple_of(every.get()) {
                let mut carried = Vec::new();
                publisher.fold().carried(&mut carried).unwrap();
                store.carry_through(&publisher.chain(), &carried, publisher.taken()).unwrap();
                // Carried before any full checkpoint: proven, and nothing to open from yet.
                if publisher.taken() == every.get() {
                    assert_eq!(ops::covered(&dir).unwrap(), Some(publisher.taken()));
                    assert!(!ops::opens_through(&dir, publisher.taken()).unwrap());
                }
                ops::advance(&dir, None, every, keep, &mut |_| {}).unwrap();
                assert_eq!(ops::covered(&dir).unwrap(), Some(publisher.taken()));
                assert!(ops::opens_through(&dir, publisher.taken()).unwrap());
                // Keeping only the newest, the store opens no frontier its checkpoint is past.
                if matches!(keep, ops::Keep::Newest) {
                    assert!(!ops::opens_through(&dir, publisher.taken() - every.get()).unwrap());
                }
            }
        }
        // Proved through 20, last step 11: opened through 11, linked to its chain.
        let opened = ops::open_through(&dir, None, 20, |_, _| Ok(())).unwrap().expect("a checkpoint before 20");
        assert_eq!(opened.replica.next(), 12);
        assert_eq!(opened.replica.chain(), Some(chains[&11]));
        // A frontier just past a step opens through that step and no further.
        let opened = ops::open_through(&dir, None, 12, |_, _| Ok(())).unwrap().expect("a checkpoint before 12");
        assert_eq!((opened.replica.next(), opened.replica.chain()), (12, Some(chains[&11])));
        // Between the two steps: only a store that kept the older checkpoint, and the steps
        // after it, can open there.
        match keep {
            ops::Keep::Every | ops::Keep::Last(_) | ops::Keep::SnapshotsAndAllSteps(_) => {
                let opened = ops::open_through(&dir, None, 11, |_, _| Ok(())).unwrap().expect("the checkpoint at 2");
                assert_eq!((opened.replica.next(), opened.replica.chain()), (3, Some(chains[&2])));
            }
            ops::Keep::Newest => assert!(ops::open_through(&dir, None, 11, |_, _| Ok(())).unwrap().is_none()),
        }
        if matches!(keep, ops::Keep::SnapshotsAndAllSteps(_)) {
            assert!(!dir.join("pruned").exists(), "SnapshotsAndAllSteps must never write pruned marker");
            let mut steps = ops::Steps::open_store(&dir).expect("all steps remain readable from cut 0");
            let mut seen = Vec::new();
            while let Some(step) = steps.next_step().unwrap() {
                seen.push(step.step.cut());
            }
            assert_eq!(seen, vec![2, 11], "every catalog step from cut 0 survives snapshot rotation");
        }
        assert!(ops::open_through(&dir, None, 0, |_, _| Ok(())).unwrap().is_none());
        drop(store);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
