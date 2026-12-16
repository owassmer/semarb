//! Pin a real public ladder before the decoder is allowed to move on.
//! The reference overlay reads the physical cells at each cited drain.
use super::*;
use tape::shm::cells::{Cells, NO_BOOK};

type Test<T> = Result<T, Box<dyn std::error::Error>>;

fn recorded(path: &Path) -> Test<(BookName, CellRead)> {
    let input: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/deribit/ws_book_snapshot.json"
    ))?;
    let cells = Arc::new(Cells::create(&path.with_extension("cells"), 1)?);
    let (guards, _) = crate::guards::GuardBook::new();
    let mut socket = crate::book_cells::SocketCells::of(
        cells,
        codec::declared().unwrap(),
        guards,
        input["origin"].as_str().unwrap(),
        input["channel"].as_str().unwrap(),
        "",
        1,
    )
    .ok_or("public socket")?;
    let mut reader = Markets::open_oldest(path)?;
    socket.frame(
        &serde_json::to_vec(&input["payload"])?,
        1,
        tape::clock::Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        },
    );
    let overlay = reader.overlay(&mut view::Market::default(), |_| {})?;
    assert_eq!(overlay.books, 1);
    let name = reader
        .cells
        .book_name(overlay.reads[0].slot)
        .ok_or("book name")?;
    assert!(reader.read.bids.len() > LEVELS);
    Ok((name, reader.read))
}

fn root() -> io::Result<PathBuf> {
    let path = std::env::temp_dir().join(format!(
        "replay-visibility-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    std::fs::create_dir(&path)?;
    Ok(path)
}

fn publish(cells: &Cells, slot: u32, image: &mut CellRead) -> io::Result<()> {
    let made = Made {
        receipt: image.receipt,
        stream_id: image.stream_id,
        wall_ns: image.wall_ns,
        monotonic_ns: image.monotonic_ns,
    };
    image.seq = cells.write(slot, &image.as_book())?;
    cells
        .changes()
        .publish_book(made, slot, image.seq, &image.as_book())
}

fn mark(cells: &Cells, name: &BookName, epoch: u64, halted: bool, cut: u64) -> io::Result<()> {
    crate::lane::publish_marks(
        cells,
        Made {
            receipt: cut,
            stream_id: 0,
            wall_ns: cut,
            monotonic_ns: cut,
        },
        vec![crate::lane::Mark::Origin(
            name.origin.clone(),
            epoch,
            halted,
        )],
    )
}

#[test]
fn ends_without_a_change_row_are_visible_at_pin() -> Test<()> {
    let dir = root()?;
    let (name, original) = recorded(&dir.join("original"))?;
    for seed in [false, true] {
        let path = dir.join(if seed { "seeded" } else { "ended" });
        let cells = Cells::create(&path.with_extension("cells"), 1)?;
        if seed {
            cells.seed_ended(std::iter::once(&(name.registry.clone(), name.code.clone())))?;
        } else {
            assert!(cells.end_listing(&name.registry, &name.code).is_empty());
        }
        let mut replay = Markets::open_oldest(&path)?;
        replay.seed_replay(&view::View::new())?;
        let mut live = Markets::open_oldest(&path)?;
        let slot = cells.slot(&name.origin, &name.registry, &name.code)?;
        let mut raw = original.clone();
        publish(&cells, slot, &mut raw)?;
        let mut pin = raw.clone();
        replay.cells.mask_book(slot, &mut pin)?;
        assert_ne!(pin.flags & NO_BOOK, 0);
        assert!(pin.asks.is_empty() && pin.bids.is_empty());
        assert_eq!(pin.seq, raw.seq);
        replay.replay_books(vec![(slot, pin)])?;
        let read = replay.overlay(&mut view::Market::default(), |_| {})?;
        assert_eq!(read.books, 0);
        assert_eq!(read.reads.len(), 1);
        assert_eq!(read, live.overlay(&mut view::Market::default(), |_| {})?);
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn a_later_drain_cannot_rewrite_a_pin_and_resume_requires_the_new_epoch() -> Test<()> {
    let dir = root()?;
    let (name, mut raw) = recorded(&dir.join("original"))?;
    let path = dir.join("market");
    let cells = Cells::create(&path.with_extension("cells"), 1)?;
    let mut replay = Markets::open_oldest(&path)?;
    assert!(replay.replay_books(vec![]).is_err());
    let custody = view::View::new();
    replay.seed_replay(&custody)?;
    assert!(replay.seed_replay(&custody).is_err());
    let mut live = Markets::open_oldest(&path)?;
    let slot = cells.slot(&name.origin, &name.registry, &name.code)?;
    let mut actual = view::Market::default();
    let mut expected = view::Market::default();

    publish(&cells, slot, &mut raw)?;
    let mut pin = raw.clone();
    replay.cells.mask_book(slot, &mut pin)?;
    let cited = live.overlay(&mut expected, |_| {})?;
    assert_eq!(cited.books, 1);
    // Decoder has crossed the halt, but its ordered delivery is still pending.
    let (origin, sequence) = cells.origin(&name.origin, 1, true)?;
    replay.replay_books(vec![(slot, pin)])?;
    assert_eq!(cited, replay.overlay(&mut actual, |_| {})?);
    assert_eq!(replay.read, raw);
    cells.changes().publish(
        Made {
            receipt: 2,
            stream_id: 0,
            wall_ns: 2,
            monotonic_ns: 2,
        },
        &[Change::Origin {
            slot: origin,
            cell_seq: sequence,
            halted: true,
        }],
    )?;
    replay.replay_books(vec![])?;
    assert_eq!(
        live.overlay(&mut expected, |_| {})?,
        replay.overlay(&mut actual, |_| {})?
    );
    assert!(actual.book(&name.origin, &listing_of(&name)).is_none());

    mark(&cells, &name, 1, false, 3)?;
    raw.epoch = 1;
    raw.receipt = 4;
    publish(&cells, slot, &mut raw)?;
    let mut pin = raw.clone();
    replay.cells.mask_book(slot, &mut pin)?;
    // A fresh halt and resume both follow this pin within its own drain.
    mark(&cells, &name, 2, true, 5)?;
    mark(&cells, &name, 2, false, 6)?;
    replay.replay_books(vec![(slot, pin)])?;
    let stale = replay.overlay(&mut actual, |_| {})?;
    assert_eq!(stale, live.overlay(&mut expected, |_| {})?);
    assert_eq!(stale.books, 0);
    assert_eq!(replay.revision(slot), None);

    raw.epoch = 2;
    raw.receipt = 7;
    publish(&cells, slot, &mut raw)?;
    replay.cells.mask_book(slot, &mut raw)?;
    replay.replay_books(vec![(slot, raw)])?;
    let fresh = replay.overlay(&mut actual, |_| {})?;
    assert_eq!(fresh, live.overlay(&mut expected, |_| {})?);
    assert_eq!(fresh.books, 1);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn a_seeded_epoch_and_delivered_halt_have_exact_origin_scope() -> Test<()> {
    let dir = root()?;
    let (name, mut raw) = recorded(&dir.join("original"))?;
    let path = dir.join("market");
    let cells = Cells::create(&path.with_extension("cells"), 1)?;
    let mut custody = view::Folded::default();
    for (cut, active) in [(0, true), (1, false)] {
        custody.apply(
            cut,
            view::Stamp {
                wall_ns: cut,
                monotonic_ns: cut,
            },
            &view::Event::Maintenance {
                origin: name.origin.clone(),
                active,
            },
        );
    }
    for (origin, state) in custody.view.origin_states() {
        cells.origin(&origin, state.epoch, state.in_maintenance)?;
    }
    let mut replay = Markets::open_oldest(&path)?;
    replay.seed_replay(&custody.view)?;
    let mut live = Markets::open_oldest(&path)?;
    let slot = cells.slot(&name.origin, &name.registry, &name.code)?;
    let mut actual = view::Market::default();
    let mut expected = view::Market::default();
    raw.epoch = 1;
    raw.receipt = 2;
    publish(&cells, slot, &mut raw)?;
    let mut first = raw.clone();
    replay.cells.mask_book(slot, &mut first)?;
    cells.origin("unrelated", 1, true)?;
    replay.replay_books(vec![(slot, first)])?;
    let open = replay.overlay(&mut actual, |_| {})?;
    assert_eq!(open, live.overlay(&mut expected, |_| {})?);
    assert_eq!(open.books, 1);
    raw.receipt = 3;
    publish(&cells, slot, &mut raw)?;
    replay.cells.mask_book(slot, &mut raw)?;
    mark(&cells, &name, 2, true, 4)?;
    replay.replay_books(vec![(slot, raw)])?;
    let halted = replay.overlay(&mut actual, |_| {})?;
    assert_eq!(halted, live.overlay(&mut expected, |_| {})?);
    assert_eq!(halted.books, 0);
    assert!(actual.book(&name.origin, &listing_of(&name)).is_none());
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
