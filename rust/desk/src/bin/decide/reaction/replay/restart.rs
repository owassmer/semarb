//! A replacement writer starts from the last custody state. The named
//! open venue and a halt spanning the restart both have a prior revision.
use super::*;
use tape::{
    record::Direction,
    shm::cells::{CellRead, CellsReader, NO_BOOK},
    store::{TapeConfig, TapeWriter},
};

#[test]
fn replacement_inherits_origin_revision_without_publishing_a_historical_change() {
    let path = Scratch(std::env::temp_dir().join(format!(
        "decide-marks-{}-{}", std::process::id(), tape::clock::now().monotonic_ns,
    )));
    let writer = TapeWriter::open(&path.0, TapeConfig::unbounded()).unwrap();
    let mut rows = Vec::new();
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    // Recorded public replies, tapes 20261215T0735Z #259 and 20261215T194523Z
    // #1302. Turn trading off in the middle writer, then resume.
    let open = br#"{"exchange_active":true,"trading_active":true}"#;
    let halted = br#"{"exchange_active":true,"trading_active":false}"#;
    for (run_id, payload) in [(1, open.as_slice()), (2, halted.as_slice()), (3, open.as_slice())] {
        rows.push(writer.append(Record::Began {
            run_id, monotonic_clock: "test".into(), binary_sha256: [0; 32],
        }).unwrap());
        for frame in intake::provenance::load_source_bundle(&sources).unwrap().frames {
            rows.push(writer.append(Record::Frame {
                origin: frame.origin, channel: frame.channel, stream_id: 0,
                account: String::new(), direction: Direction::In, kind: 200, payload: frame.payload,
            }).unwrap());
        }
        rows.push(writer.append(Record::Frame {
            origin: "kalshi-margin".into(), channel: "rest/margin_exchange_status".into(),
            stream_id: run_id, account: String::new(), direction: Direction::In, kind: 200,
            payload: payload.to_vec(),
        }).unwrap());
        rows.push(writer.append(Record::Stopped { reason: "restart".into() }).unwrap());
    }
    writer.flush().unwrap();
    let mut tally = Tally::reconstruct(desk::tape_bodies(writer.blob_store())).unwrap();
    let mut split = Split::open(&path.0, 3, std::iter::empty()).unwrap();
    // A live attachment with no previous decision folds the joined
    // ledger through the new writer before opening its first market.
    let mut joined = Tally::reconstruct(desk::tape_bodies(writer.blob_store())).unwrap();
    let mut publisher = Publishers::new(writer.blob_store());
    let mut replica = Replica::new(&path.0, writer.blob_store());
    let mut previous = None;
    for (run, batch) in [1, 2, 3].into_iter().zip(rows.chunks_exact(rows.len() / 3)) {
        let (stop, live) = batch.split_last().unwrap();
        let (status, start) = live.split_last().unwrap();
        let receipt = status.seq.0;
        let mut bytes = Vec::new();
        split.publisher.custody.fold().snapshot(&mut bytes).unwrap();
        let mut restored = intake::Fold::resume(&bytes, Some(writer.blob_store())).unwrap();
        let file = path.0.join(format!("control-{run}.cells"));
        let cells = Arc::new(Cells::create(&file, run).unwrap());
        for (name, state) in restored.view().origin_states() {
            cells.origin(&name, state.epoch, state.in_maintenance).unwrap();
        }
        let mut control = ChangesReader::open_oldest(&file.with_extension("changes")).unwrap();
        assert_eq!(control.reserved(), 0);
        for env in start {
            split.take(env, &mut tally).unwrap();
            restored.take(env);
        }
        let mut reader = CellsReader::open(&split.overlay._scratch.0.join("publisher.cells")).unwrap();
        assert_eq!(split.overlay.decoded.reserved(), 0);
        assert_eq!(reader.named(), u32::from(run != 1));
        let mut image = CellRead::default();
        if let Some(old) = previous {
            assert!(reader.read(0, &mut image));
            assert_eq!((image.seq, image.epoch, image.flags & NO_BOOK != 0), (2, u64::from(run == 3), run == 3));
            assert_eq!(split.deliver(market::Run(old, 0, 1)).unwrap_err(), "market receipt predates its writer");
            assert_eq!(split.overlay.feed.source.position(), 0);
        }
        let step = restored.take(status);
        intake::lane::CellMarks::custody(cells).apply_custody(restored.view(), &step.transition);
        let mut observed = Vec::new();
        assert!(control.next(&mut observed).unwrap());
        assert_eq!(observed.len(), 1);
        split.remaining.insert((receipt, 0), 1);
        let ledger = split.follower.heads();
        split.release(receipt, 0).unwrap();
        assert_eq!(split.follower.heads(), ledger, "a market delivery advanced the ledger");
        split.take(status, &mut tally).unwrap();
        let pending = &split.pending[&(receipt, 0)][0];
        assert_eq!(pending.0, observed[0].made);
        // Replaying earlier socket frames can intern unrelated names. Compare
        // the same logical origin and its exact revision, as the feed does.
        let Change::Origin { slot, cell_seq, halted } = observed[0].change else { panic!("missing control origin") };
        let name = CellsReader::open(&file).unwrap().book_name(slot).unwrap();
        let slot = reader.slot(&name.origin, b"", b"").unwrap();
        assert_eq!(pending.1, [Change::Origin { slot, cell_seq, halted }]);
        assert!(reader.read(slot, &mut image));
        assert_eq!((image.seq, image.epoch, image.flags & NO_BOOK != 0),
            (if run == 1 { 2 } else { 4 }, u64::from(run > 1), run == 2));
        for env in live {
            if let Some(rows) = publisher.take(env).unwrap() {
                let applied = replica.apply(&rows).unwrap();
                joined.step_published(&applied, replica.folded(), replica.heads()).unwrap();
            }
        }
        assert_eq!(tally.prediction.market_cursor(), None);
        if run == 3 {
            let mut cold = Vec::new();
            let mut expected = Vec::new();
            tally.prediction.write_checkpoint(&mut cold).unwrap();
            joined.prediction.write_checkpoint(&mut expected).unwrap();
            assert!(cold == expected, "an unobserved writer changed the prediction checkpoint");
            split.deliver(market::Run(receipt, 0, 1)).unwrap();
            split.overlay.feed.drain(&mut split.follower, &mut tally).unwrap();
            assert_eq!(tally.prediction.market_cursor(), Some((run, 1)));
        }
        let stop_rows = publisher.take(stop).unwrap().unwrap();
        let applied = replica.apply(&stop_rows).unwrap();
        joined.step_published(&applied, replica.folded(), replica.heads()).unwrap();
        split.take(stop, &mut tally).unwrap();
        previous = Some(receipt);
    }
}

#[test]
fn only_finality_survives_a_relisted_socket_after_restart() {
    use exact::name::{Agreement, Scoped};
    use view::{Event, LifecycleKind, Stamp};

    let path = Scratch(std::env::temp_dir().join(format!(
        "decide-ends-{}-{}", std::process::id(), tape::clock::now().monotonic_ns,
    )));
    let writer = TapeWriter::open(&path.0, TapeConfig::unbounded()).unwrap();
    let frame = writer.append(Record::Frame {
        origin: "coinbase".into(), channel: "ws/advanced".into(),
        stream_id: 81, account: String::new(), direction: Direction::In, kind: 1,
        payload: include_bytes!("../../../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json").to_vec(),
    }).unwrap();
    let btc = Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD"));
    let eth = Agreement::of(Scoped::of(b"coinbase product", b"ETH-USD"));
    let life = |kind| Event::LifecycleSignal {
        target: btc.clone(), kind, origin: "coinbase".into(), detail: String::new(), effective_at: None,
    };
    // Exchange the finalized listing, leaving both pins and the socket
    // bytes alone. Neither a pin nor a closure proves the book ended.
    for settled in [&btc, &eth] {
        let mut cold = intake::Fold::declared().unwrap().for_plane(intake::Plane::Catalog);
        let state = cold.folded_mut();
        state.view.pin_listing(&btc);
        state.view.pin_listing(&eth);
        for (cut, event) in [
            (1, life(LifecycleKind::Closed)),
            (2, life(LifecycleKind::Activated)),
            (3, Event::SettlementFinalized { listing: settled.clone() }),
        ] {
            state.apply(cut, Stamp { wall_ns: cut, monotonic_ns: cut }, &event);
        }
        assert!(!state.view.is_retired(settled));
        assert!(state.view.payout_fix(settled).is_none());
        let mut bytes = Vec::new();
        cold.snapshot(&mut bytes).unwrap();
        let restored = intake::Fold::resume(&bytes, Some(writer.blob_store())).unwrap();
        for catalog in [cold, restored] {
            let mut publishers = Publishers::new(writer.blob_store());
            publishers.catalog = intake::bus::Publisher::new(catalog);
            let mut overlay = Overlay::open(&publishers, 1, 16).unwrap();
            let mut reader = CellsReader::open(&overlay._scratch.0.join("publisher.cells")).unwrap();
            assert_eq!(reader.named(), 0);
            assert_eq!(overlay.decoded.reserved(), 0);
            overlay.sockets.take(&frame).unwrap();
            let slot = (0..reader.named()).find(|&slot| reader.book_name(slot)
                .is_some_and(|name| name.code == b"BTC-USD")).unwrap();
            let mut image = CellRead::default();
            assert!(reader.read(slot, &mut image));
            assert_eq!(image.flags & NO_BOOK != 0, settled == &btc);
            assert_eq!(image.bids.is_empty(), settled == &btc);
            assert_eq!(image.asks.is_empty(), settled == &btc);
            let mut changes = Vec::new();
            assert!(overlay.decoded.next(&mut changes).unwrap());
            assert_eq!(changes.len(), 1);
            assert_eq!((changes[0].made.receipt, changes[0].made.stream_id), (frame.seq.0, 81));
            assert!(matches!(changes[0].change, Change::Book { .. }));
            assert_eq!(overlay.decoded.position(), overlay.decoded.reserved());
        }
    }
}

// On the 075603 tape the reader saw 19911/62 before consuming the
// 17070/65 publication on the same instrument. Retain that interleaving
// with the public snapshot, without copying account data into fixtures.
#[test]
fn overlapping_sockets_keep_the_intervening_run_and_the_read_ahead_book() {
    use market::{Coordinate, Drain, Run};
    let path = Scratch(std::env::temp_dir().join(format!(
        "decide-interleave-{}-{}", std::process::id(), tape::clock::now().monotonic_ns,
    )));
    let writer = TapeWriter::open(&path.0, TapeConfig::unbounded()).unwrap();
    let mut rows = vec![writer.append(Record::Began {
        run_id: 1, monotonic_clock: "test".into(), binary_sha256: [0; 32],
    }).unwrap()];
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for frame in intake::provenance::load_source_bundle(&sources).unwrap().frames {
        rows.push(writer.append(Record::Frame {
            origin: frame.origin, channel: frame.channel, stream_id: 0,
            account: String::new(), direction: Direction::In, kind: 200, payload: frame.payload,
        }).unwrap());
    }
    let fixture = include_bytes!("../../../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
    let mut payload: Value = serde_json::from_slice(fixture).unwrap();
    let mut append = |stream_id, seq: u64| {
        payload["sequence_num"] = seq.into();
        let env = writer.append(Record::Frame {
            origin: "coinbase".into(), channel: "ws/advanced".into(),
            stream_id, account: String::new(), direction: Direction::In, kind: 1,
            payload: serde_json::to_vec(&payload).unwrap(),
        }).unwrap();
        let receipt = env.seq.0;
        rows.push(env);
        receipt
    };
    let first = append(62, 0);
    let intervening = append(65, 0);
    let ahead = append(62, 1);
    writer.flush().unwrap();
    let start = Drain {
        cut: first, end: 1, runs: vec![Run(first, 62, 1)],
        reads: vec![Coordinate(7, ahead, 62)], read_digest: String::new(),
        change_digest: Some(String::new()), depth_pages: 1,
    };
    let finish = Drain {
        end: 3, runs: vec![Run(intervening, 65, 1), Run(ahead, 62, 1)],
        depth_pages: 2, ..start.clone()
    };
    // Tape 093431 first scanned slot 49801 at 97388. Its first
    // publication (21328/11) did not arrive until position 105999.
    let initial = Drain {
        end: 0, runs: vec![], reads: vec![Coordinate(7, first, 62)],
        change_digest: None, depth_pages: 0, ..start.clone()
    };
    let cited = serde_json::json!({
        "run":1, "begin":0, "end":3, "wall_ns":1, "monotonic_ns":1,
        "schedule":[initial,start,finish], "observations":"", "gaps":[]
    });
    let mut tally = Tally::reconstruct(desk::tape_bodies(writer.blob_store())).unwrap();
    let mut split = Split::open(&path.0, 1, std::iter::once((first, &cited))).unwrap();
    for row in rows.iter().take_while(|row| row.seq.0 < first) {
        split.take(row, &mut tally).unwrap();
    }
    split.replay_drain(&initial).unwrap();
    let ring = split.overlay._scratch.0.join("publisher.ring");
    let reference = intake::markets::Markets::open_oldest(&ring).unwrap()
        .overlay(&mut view::Market::default(), |_| {}).unwrap();
    let source = &mut split.overlay.feed.source;
    let scanned = source.overlay(split.follower.market_mut(), |_| {}).unwrap();
    assert_eq!(scanned, reference);
    assert_eq!(scanned.reads.len(), 1);
    assert_eq!(scanned.reads[0].receipt, first);
    assert!(scanned.runs.is_empty());
    assert_eq!(source.position(), 0);
    let slot = scanned.reads[0].slot;
    let mut prior = CellRead::default();
    assert!(source.cells().read(slot, &mut prior));
    let mut duplicate = intake::markets::Markets::open_oldest(&ring).unwrap();
    duplicate.seed_replay(split.publisher.custody.view()).unwrap();
    duplicate.replay_books(vec![(slot, prior.clone()), (slot, prior.clone())]).unwrap();
    assert!(duplicate.overlay(&mut view::Market::default(), |_| {}).is_err());
    source.replay_books(vec![(slot, prior)]).unwrap();
    assert!(source.overlay(split.follower.market_mut(), |_| {}).is_err());
    split.replay_drain(&start).unwrap();
    let source = &mut split.overlay.feed.source;
    assert!(source.replay_books(Vec::new()).is_err());
    let first_read = source.overlay(split.follower.market_mut(), |_| {}).unwrap();
    assert_eq!(first_read.runs, start.runs);
    assert_eq!(first_read.reads.len(), 1);
    assert_eq!(first_read.reads[0].receipt, ahead);
    let slot = first_read.reads[0].slot;
    let mut image = CellRead::default();
    assert!(source.cells().read(slot, &mut image));
    for invalid in [Vec::new(), vec![(slot, image.clone()), (slot, image.clone())]] {
        let mut invalid_reader = intake::markets::Markets::open_oldest(&ring).unwrap();
        assert!(invalid_reader.replay_books(Vec::new()).is_err());
        invalid_reader.seed_replay(split.publisher.custody.view()).unwrap();
        assert!(invalid_reader.seed_replay(split.publisher.custody.view()).is_err());
        invalid_reader.replay_books(invalid).unwrap();
        assert!(invalid_reader.overlay(&mut view::Market::default(), |_| {}).is_err());
        // Failed overlays consume their image, too.
        invalid_reader.replay_books(Vec::new()).unwrap();
    }
    split.replay_drain(&finish).unwrap();
    let source = &mut split.overlay.feed.source;
    let second_read = source.overlay(split.follower.market_mut(), |_| {}).unwrap();
    assert_eq!(second_read.runs, finish.runs);
    assert_eq!(second_read.reads, first_read.reads);
    source.replay_books(vec![(7, CellRead::default())]).unwrap();
    assert!(source.overlay(split.follower.market_mut(), |_| {}).is_err());
    source.replay_books(Vec::new()).unwrap();
    assert!(source.overlay(split.follower.market_mut(), |_| {}).is_ok());
}

// On tape 075603 a large batch at 686670/20 wrote shared series
// before 687637/18, but its publication followed the smaller batch.
#[test]
fn interleaved_series_keep_the_write_sequence_of_each_socket() {
    use market::{Drain, Run};
    let path = Scratch(std::env::temp_dir().join(format!(
        "decide-series-{}-{}", std::process::id(), tape::clock::now().monotonic_ns,
    )));
    let writer = TapeWriter::open(&path.0, TapeConfig::unbounded()).unwrap();
    writer.append(Record::Began {
        run_id: 1, monotonic_clock: "test".into(), binary_sha256: [0; 32],
    }).unwrap();
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for frame in intake::provenance::load_source_bundle(&sources).unwrap().frames {
        writer.append(Record::Frame {
            origin: frame.origin, channel: frame.channel, stream_id: 0,
            account: String::new(), direction: Direction::In, kind: 200, payload: frame.payload,
        }).unwrap();
    }
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../../../../../rows/evidence/fixtures/deribit/ws_price_index.json"
    )).unwrap();
    let append = |stream_id| writer.append(Record::Frame {
        origin: "deribit".into(), channel: "ws/api/v2".into(), stream_id,
        account: String::new(), direction: Direction::In, kind: 1,
        payload: serde_json::to_vec(&fixture["payload"]).unwrap(),
    }).unwrap().seq.0;
    let earlier = append(20);
    let later = append(18);
    writer.flush().unwrap();
    let drain = Drain {
        cut: later, end: 2, runs: vec![Run(later, 18, 1), Run(earlier, 20, 1)],
        reads: Vec::new(), read_digest: String::new(), change_digest: Some(String::new()), depth_pages: 0,
    };
    let cited = serde_json::json!({
        "run":1,"begin":0,"end":2,"wall_ns":1,"monotonic_ns":1,
        "schedule":[drain],"observations":"","gaps":[]
    });
    let mut split = Split::open(&path.0, 1, std::iter::once((later, &cited))).unwrap();
    let (newer, mut second, _) = split.regenerate(Run(later, 18, 1)).unwrap();
    let (older, mut first, _) = split.regenerate(Run(earlier, 20, 1)).unwrap();
    let [Change::Series { slot, cell_seq: newest, .. }] = second.as_mut_slice() else { panic!("missing index") };
    let [Change::Series { slot: other, cell_seq: oldest, .. }] = first.as_mut_slice() else { panic!("missing index") };
    assert_eq!(slot, other);
    assert_eq!((*newest, *oldest), (4, 2));
    let slot = *slot;
    let replay = || {
        let mut split = Split::open(&path.0, 1, std::iter::once((later, &cited)))?;
        split.replay_drain(&drain)?;
        let source = &mut split.overlay.feed.source;
        let seen = source.overlay(split.follower.market_mut(), |_| {}).unwrap();
        assert_eq!(seen.runs, drain.runs);
        Ok::<_, String>(source.revision(slot).unwrap())
    };
    let absent = std::fs::File::open(path.0.join("market-publications")).unwrap_err();
    assert_eq!(replay().unwrap_err(), format!("market series evidence at 0: {absent}"));
    // The other physically possible write order must be decided by
    // history. Neither the source receipts nor publication order proves it.
    std::mem::swap(newest, oldest);
    let archive = ChangesWriter::create(&path.0.join("archive.changes"), 8, 1).unwrap();
    archive.record(&path.0, |error| panic!("{error}")).unwrap();
    archive.publish(newer, &second).unwrap();
    archive.publish(older, &first).unwrap();
    archive.checkpoint_history().unwrap();
    assert_eq!(replay().unwrap(), (4, older));
    drop(archive);
    use std::os::unix::fs::FileExt;
    let file = path.0.join("market-publications").join(format!("{:016x}", 1)).join("data");
    let data = std::fs::OpenOptions::new().read(true).write(true).open(file).unwrap();
    let mut byte = [0u8];
    data.read_exact_at(&mut byte, 0).unwrap();
    byte[0] ^= 1;
    data.write_all_at(&byte, 0).unwrap();
    assert_eq!(replay().unwrap_err(), "market series evidence at 0: market publication digest mismatch");
}

// Two socket writers can cross the initial scan before either one has
// reached the publication ring. The two overlapping rosters have no
// unique assignment until the archived slot identities are checked.
#[test]
fn initial_scan_binds_partial_rosters_without_delivering_their_changes() {
    use market::{Coordinate, Drain, Run};
    let path = Scratch(std::env::temp_dir().join(format!(
        "decide-partial-roster-{}-{}", std::process::id(), tape::clock::now().monotonic_ns,
    )));
    let writer = TapeWriter::open(&path.0, TapeConfig::unbounded()).unwrap();
    writer.append(Record::Began {
        run_id: 1, monotonic_clock: "test".into(), binary_sha256: [0; 32],
    }).unwrap();
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for frame in intake::provenance::load_source_bundle(&sources).unwrap().frames {
        writer.append(Record::Frame {
            origin: frame.origin, channel: frame.channel, stream_id: 0,
            account: String::new(), direction: Direction::In, kind: 200, payload: frame.payload,
        }).unwrap();
    }
    // A controlled interleaving of two batches using the recorded
    // Coinbase L2 snapshot. Only product membership and sequence change.
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json",
    )).unwrap();
    let append = |stream_id, products: &[&str]| {
        let mut payload = fixture.clone();
        payload["sequence_num"] = 0.into();
        payload["events"] = Value::Array(products.iter().map(|&name| {
            let mut event = fixture["events"][0].clone();
            event["product_id"] = name.into();
            event
        }).collect());
        writer.append(Record::Frame {
            origin: "coinbase".into(), channel: "ws/advanced".into(), stream_id,
            account: String::new(), direction: Direction::In, kind: 1,
            payload: serde_json::to_vec(&payload).unwrap(),
        }).unwrap().seq.0
    };
    let products = ["BTC-USD", "ETH-USD", "SOL-USD", "XLM-USD"];
    let first = append(62, &products);
    let second = append(65, &products[1..]);
    writer.flush().unwrap();
    let initial = Drain {
        cut: second, end: 0, runs: vec![], depth_pages: 0, change_digest: None, read_digest: String::new(),
        reads: vec![
            Coordinate(11, first, 62), Coordinate(12, first, 62),
            Coordinate(13, second, 65), Coordinate(14, second, 65),
        ],
    };
    let mut delivered = Drain {
        end: 7, runs: vec![Run(first, 62, 4), Run(second, 65, 3)],
        change_digest: Some(String::new()), depth_pages: 7, ..initial.clone()
    };
    delivered.reads[1] = Coordinate(12, second, 65);
    let cited = serde_json::json!({
        "run":1, "begin":0, "end":7, "wall_ns":1, "monotonic_ns":1,
        "schedule":[initial,delivered], "observations":"", "gaps":[]
    });
    let open = || Split::open(&path.0, 1, std::iter::once((second, &cited))).unwrap();
    let mut reference = open();
    let ring = reference.overlay._scratch.0.join("publisher.ring");
    let scan = || intake::markets::Markets::open_oldest(&ring).unwrap()
        .overlay(&mut view::Market::default(), |_| {}).unwrap().reads;
    let (made_a, mut a, depth_a) = reference.regenerate(delivered.runs[0].clone()).unwrap();
    let before = scan();
    let (made_b, mut b, depth_b) = reference.regenerate(delivered.runs[1].clone()).unwrap();
    let after = scan();
    assert_eq!((before.len(), after.len()), (4, 4));
    assert_eq!(before[1].receipt, first);
    assert_eq!(after[1].receipt, second);
    // The replay decoder names different slots. Only authenticated
    // evidence can force ownership of the overlapping pair.
    let local: Vec<_> = before.iter().map(|read| read.slot).collect();
    for change in a.iter_mut().chain(&mut b) {
        let Change::Book { slot, .. } = change else { panic!("expected book") };
        *slot = 11 + u32::try_from(local.iter().position(|s| *s == *slot).unwrap()).unwrap();
    }
    drop(reference);
    let absent = std::fs::File::open(path.0.join("market-publications")).unwrap_err();
    let missing = open().replay_drain(&initial).unwrap_err();
    let archive = ChangesWriter::create(&path.0.join("archive.changes"), 16, 1).unwrap();
    archive.record(&path.0, |e| panic!("{e}")).unwrap();
    depth_a.publish(&archive, made_a, &a).unwrap();
    depth_b.publish(&archive, made_b, &b).unwrap();
    archive.checkpoint_history().unwrap();
    let mut split = open();
    split.replay_drain(&initial).unwrap();
    let source = &mut split.overlay.feed.source;
    let early = source.overlay(split.follower.market_mut(), |_| {}).unwrap();
    assert_eq!(source.position(), 0);
    assert!(early.runs.is_empty() && early.change_digest.is_none());
    assert_eq!(early.reads[..2], before[..2]);
    assert_eq!(early.reads[2..], after[2..]);
    split.replay_drain(&delivered).unwrap();
    let source = &mut split.overlay.feed.source;
    let actual = source.overlay(split.follower.market_mut(), |_| {}).unwrap();
    assert_eq!(source.position(), 7);
    assert_eq!(actual.runs, delivered.runs);
    assert_eq!(actual.reads, after);
    let ring = split.overlay._scratch.0.join("publisher.ring");
    let independent = intake::markets::Markets::open_oldest(&ring).unwrap()
        .overlay(&mut view::Market::default(), |_| {}).unwrap();
    assert!(actual.change_digest.is_some());
    assert_eq!(actual.change_digest, independent.change_digest);
    assert_eq!(actual.depth_pages, independent.depth_pages);
    assert_eq!(actual.reads, independent.reads);
    drop(split);
    assert_eq!(missing, format!("market book evidence at 0: {absent}"));
    // Seeing a book early cannot excuse its omission after publication.
    let mut incomplete = open();
    incomplete.replay_drain(&initial).unwrap();
    incomplete.overlay.feed.source.overlay(incomplete.follower.market_mut(), |_| {}).unwrap();
    let mut short = delivered.clone();
    short.reads.remove(1);
    assert_eq!(incomplete.replay_drain(&short).unwrap_err(), "1 unmatched market slots");
    assert_eq!(incomplete.overlay.feed.source.position(), 0);
    drop(incomplete);
    drop(archive);
    use std::os::unix::fs::FileExt;
    let file = path.0.join("market-publications").join(format!("{:016x}", 1)).join("data");
    let data = std::fs::OpenOptions::new().read(true).write(true).open(file).unwrap();
    let mut byte = [0u8];
    data.read_exact_at(&mut byte, 0).unwrap();
    byte[0] ^= 1;
    data.write_all_at(&byte, 0).unwrap();
    let mut damaged = open();
    assert_eq!(damaged.replay_drain(&initial).unwrap_err(),
        "market book evidence at 0: market publication digest mismatch");
    assert_eq!(damaged.overlay.feed.source.position(), 0);
}
