use super::super::{Print, Side, Top};
use super::*;
use crate::shm::cells::NO_BOOK;
use std::sync::mpsc;

struct Scratch(PathBuf);

impl Scratch {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "semarb-changes-history-{}-{label}",
            std::process::id()
        ));
        fs::create_dir(&path).expect("scratch tape");
        Self(path)
    }

    fn ring(&self) -> PathBuf {
        self.0.join("ring.changes")
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// Do not pace the producer by elapsed time. Force the exact interleaving
// where recording is current and a statistical reader has stalled.
fn recorded(reader: &ChangesReader, end: u64) {
    loop {
        let event = reader.map.atomic_u32(H_EVENT);
        let before = event.load(Ordering::Acquire);
        if reader.map.atomic_u64(H_RECORDED).load(Ordering::Acquire) >= end {
            return;
        }
        assert_eq!(
            reader.map.atomic_u32(H_STATE).load(Ordering::Acquire),
            RUNNING
        );
        sleep_until_changed(event, before);
    }
}

fn receipt(i: u64) -> (Made, [Change; 2], CellRead) {
    let made = Made {
        receipt: i + 50,
        stream_id: 7,
        wall_ns: 1000 + i,
        monotonic_ns: 40 + i,
    };
    // A withdrawal can reveal another socket's older ladder. Its clocks,
    // source and quantity below an identical touch must all survive.
    let mut depth = CellRead {
        seq: i * 2 + 2,
        epoch: 11,
        book_sequence: 20 + i,
        stream_id: made.stream_id,
        receipt: made.receipt,
        wall_ns: made.wall_ns,
        monotonic_ns: made.monotonic_ns,
        bid_scales: (2, 3),
        ask_scales: (2, 4),
        flags: 0,
        bids: (0..24)
            .map(|n| (992 - n, 40 + n * i64::try_from(i).unwrap()))
            .collect(),
        asks: vec![(995, 30), (997, 400)],
    };
    if i == 2 {
        depth.stream_id = 6;
        depth.receipt -= 2;
        depth.wall_ns -= 2;
        depth.monotonic_ns -= 2;
    } else if i == 3 {
        depth.flags = NO_BOOK;
        depth.bids.clear();
        depth.asks.clear();
    }
    let slot = 2;
    let changes = [
        Change::Print {
            slot,
            print: Print::Decimal {
                price: 992,
                quantity: i64::try_from(i + 1).unwrap(),
                price_scale: 2,
                quantity_scale: 3,
                side: Side::Sell,
            },
        },
        Change::Book {
            slot,
            cell_seq: depth.seq,
            top: Top::of(&depth.as_book()),
        },
    ];
    (made, changes, depth)
}

fn send(writer: &ChangesWriter, i: u64) {
    let (made, changes, depth) = receipt(i);
    let mut images = Images::default();
    images.push(1, 2, depth.seq, &depth.as_book());
    writer.publish_images(made, &changes, &mut images).unwrap();
}

#[test]
fn repair_wraps_at_receipt_boundaries_without_charging_a_print_twice() {
    let tape = Scratch::new("repair");
    let ring = tape.ring();
    let writer = ChangesWriter::create(&ring, 4, 47).unwrap();
    let (send_error, errors) = mpsc::channel();
    writer
        .record(&tape.0, move |s| send_error.send(s).unwrap())
        .unwrap();
    assert!(writer.record(&tape.0, |_| {}).is_err());
    let mut reader = ChangesReader::open_oldest(&ring).unwrap();
    let mut hot = ChangesReader::open_oldest(&ring).unwrap();
    let mut stalled = ChangesReader::open_oldest(&ring).unwrap();
    for i in 0..6 {
        send(&writer, i);
        let mut stage = Vec::new();
        assert!(hot
            .visit(|entry, _| {
                stage.push(entry.change);
                Ok::<_, ()>(())
            })
            .unwrap());
        assert_eq!(stage, receipt(i).1);
        recorded(&reader, (i + 1) * 2);
    }
    assert!(matches!(
        stalled.visit(|_, _| Ok::<_, ()>(())),
        Err(VisitError::Gap(_))
    ));
    assert_eq!(stalled.position(), 0);
    let mut journal = Journal::at(&tape.0, reader.run());
    assert!(Journal::at(&tape.0, 48).seek(&mut reader, 0).is_err());
    assert!(journal.seek(&mut reader, 1).is_err());
    assert_eq!(reader.position(), 0);
    journal.seek(&mut reader, 2).unwrap();
    assert_eq!(reader.position(), 2);
    journal.seek(&mut reader, 0).unwrap();
    let mut ordered = Ordered::default();
    for i in 0..6 {
        let (made, changes, depth) = receipt(i);
        assert!(ordered.next(&mut reader, Some(&mut journal)).unwrap());
        assert_eq!(ordered.repaired, i < 4);
        assert_eq!(ordered.entries.len(), 2);
        for (j, entry) in ordered.entries.iter().enumerate() {
            assert_eq!(
                (entry.position, entry.made, entry.change),
                (i * 2 + to_u64(j), made, changes[j])
            );
        }
        assert_eq!(ordered.books(), &[depth]);
        assert_eq!(reader.position(), (i + 1) * 2);
    }
    assert!(!ordered.next(&mut reader, Some(&mut journal)).unwrap());
    // An unfinished block must survive a clean close, too.
    let last = Change::Ended { slot: 2 };
    writer.publish(receipt(6).0, &[last]).unwrap();
    drop(writer);
    assert!(errors.try_recv().is_err());
    assert_eq!(
        reader.map.atomic_u32(H_STATE).load(Ordering::Acquire),
        FINISHED
    );
    assert_eq!(
        reader.map.atomic_u64(H_RECORDED).load(Ordering::Acquire),
        13
    );
    journal.recorded(0, &mut ordered).unwrap();
    assert_eq!(ordered.books(), &[receipt(0).2]);
    assert!(journal.recorded(1, &mut ordered).is_err());
    assert!(journal.recorded(13, &mut ordered).is_err());
    assert!(Journal::at(&tape.0, 48).recorded(0, &mut ordered).is_err());
    journal.recover(&reader, 12, &mut ordered).unwrap();
    assert_eq!(ordered.entries[0].change, last);
    assert_eq!(ordered.books(), &[]);
    let data = OpenOptions::new()
        .read(true)
        .write(true)
        .open(directory(&tape.0, 47).join("data"))
        .unwrap();
    let mut byte = [0u8];
    data.read_exact_at(&mut byte, 0).unwrap();
    byte[0] ^= 1;
    data.write_all_at(&byte, 0).unwrap();
    let mut corrupt = Journal::at(&tape.0, 47);
    assert_eq!(corrupt.recorded(0, &mut ordered).unwrap_err().to_string(),
        "market publication digest mismatch");
    let e = ordered.next(&mut stalled, Some(&mut corrupt)).unwrap_err();
    assert_eq!(e.to_string(), "market publication digest mismatch");
    assert_eq!(stalled.position(), 0);
    // Live history is independent of the damaged first archival block.
    assert!(ordered.next(&mut reader, Some(&mut corrupt)).unwrap());
    assert_eq!(ordered.entries[0].change, last);
    assert!(!ordered.repaired);
}

#[test]
fn failed_publication_revokes_both_readers_and_notifies_the_owner_once() {
    let tape = Scratch::new("publication-failure");
    let ring = tape.ring();
    let writer = ChangesWriter::create(&ring, 8, 78).unwrap();
    let (send_error, errors) = mpsc::channel();
    writer
        .record(&tape.0, move |e| send_error.send(e).unwrap())
        .unwrap();
    let mut fast = ChangesReader::open(&ring).unwrap();
    let mut ordered = ChangesReader::open(&ring).unwrap();
    send(&writer, 1);
    assert_eq!(writer.checkpoint_history().unwrap(), 2);
    let mut archive = Journal::at(&tape.0, 78);
    let mut batch = Ordered::default();
    archive.recover(&ordered, 0, &mut batch).unwrap();
    writer.discontinue("missing change at receipt 52".into());
    writer.discontinue("another pending publisher".into());
    let mut called = false;
    assert!(matches!(
        fast.visit(|_, _| {
            called = true;
            Ok::<_, ()>(())
        }),
        Err(VisitError::WriterChanged { .. })
    ));
    assert!(!called);
    assert!(batch.next(&mut ordered, Some(&mut archive)).is_err());
    assert_eq!(ordered.position(), 0);
    assert!(archive.seek(&mut ordered, 0).is_err());
    assert!(writer
        .publish(receipt(3).0, &[Change::Ended { slot: 2 }])
        .is_err());
    assert!(writer.checkpoint_history().is_err());
    drop(writer);
    assert_eq!(
        errors.into_iter().collect::<Vec<_>>(),
        ["market history through 2: missing change at receipt 52"]
    );
}

#[test]
fn a_damaged_inline_reference_rejects_the_whole_receipt_before_any_delivery() {
    let dir = Scratch::new("precision");
    let path = dir.ring();
    let writer = ChangesWriter::create(&path, 8, 79).unwrap();
    let mut input = ChangesReader::open(&path).unwrap();
    let (made, plain, _) = receipt(0);
    let exact = Change::Print {
        slot: 2,
        print: Print::Exact { side: Side::Sell },
    };
    let entries = [plain[0], exact];
    let mut images = Images::default();
    assert!(writer.publish_images(made, &entries, &mut images).is_err());
    assert_eq!(input.reserved(), 0);
    images.push_value(1, &exact, b"a complete encoded pair");
    *images.words.last_mut().unwrap() ^= 1;
    writer.publish_images(made, &entries, &mut images).unwrap();
    let mut batch = Ordered::default();
    let e = batch
        .next(&mut input, Some(&mut Journal::at(&dir.0, 79)))
        .unwrap_err();
    assert_eq!(e.to_string(), "market value digest mismatch");
    assert_eq!(input.position(), 0);
}

#[test]
fn recorder_keeps_uncommitted_depth_even_when_its_arena_wraps_first() {
    let tape = Scratch::new("depth-wrap");
    let ring = tape.ring();
    let entries = 1 << 18;
    let writer = ChangesWriter::create(&ring, entries, 83).unwrap();
    let (fail, errors) = mpsc::channel();
    writer.record(&tape.0, move |e| fail.send(e).unwrap()).unwrap();
    let mut reader = ChangesReader::open_oldest(&ring).unwrap();
    let (mut made, changes, depth) = receipt(4);
    let mut images = Images::default();
    images.push(1, 2, depth.seq, &depth.as_book());
    let count = to_u64(entries) / Images::pages_for(&depth) + 1;
    assert!(1 + count * to_u64(changes.len()) < to_u64(entries));
    // Hold an earlier socket inside publication. Later sockets can use
    // the depth arena more than once before any run can be committed.
    let mut journal = Journal::at(&tape.0, 83);
    let mut ordered = Ordered::default();
    let (first, wrong, without, pending) = thread::scope(|scope| {
        let (started, inside) = mpsc::channel();
        let (release, wait) = mpsc::channel();
        let shared = &writer;
        scope.spawn(move || {
            shared.publish_stepped(receipt(0).0, &[Change::Ended { slot: 3 }], None, |_| {
                started.send(()).unwrap();
                wait.recv().unwrap();
            }).unwrap();
        });
        inside.recv().unwrap();
        for _ in 0..count {
            writer.publish_images(made, &changes, &mut images).unwrap();
            made.receipt += 1;
        }
        assert_eq!(writer.checkpoint_history().unwrap(), 0);
        // All the entry words are in place. Release the first exactly as
        // its publisher does, then hold it until just before commit().
        writer.map.0.atomic_u64(writer.entry(0) + super::super::E_PUBLISHED)
            .store(1, Ordering::Release);
        let first = ordered.next(&mut reader, Some(&mut journal));
        let wrong = ordered.next(&mut reader, Some(&mut Journal::at(&tape.0, 84)));
        let without = ordered.next(&mut reader, None);
        let pending = ordered.next(&mut reader, Some(&mut journal));
        release.send(()).unwrap();
        (first, wrong, without, pending)
    });
    assert!(first.unwrap());
    assert_eq!(wrong.unwrap_err().kind(), io::ErrorKind::InvalidData);
    assert_eq!(without.unwrap_err().kind(), io::ErrorKind::NotFound);
    assert!(!pending.unwrap());
    assert_eq!(reader.position(), 1);
    assert!(ordered.entries.is_empty() && ordered.books().is_empty());
    assert!(!ordered.repaired);
    let end = 1 + count * to_u64(changes.len());
    assert_eq!(writer.checkpoint_history().unwrap(), end);
    drop(writer);
    assert!(errors.into_iter().next().is_none());
    let first = receipt(4).0.receipt;
    for i in 0..count {
        assert!(ordered.next(&mut reader, Some(&mut journal)).unwrap());
        if i == 0 {
            assert!(ordered.repaired);
        }
        assert_eq!(ordered.entries[0].made.receipt, first + i);
        assert_eq!(ordered.entries[1].change, changes[1]);
        assert_eq!(ordered.books(), std::slice::from_ref(&depth));
    }
    assert_eq!(reader.position(), end);
}

#[test]
fn a_pending_run_survives_reservation_past_entry_capacity() {
    let tape = Scratch::new("pending-entry-wrap");
    let ring = tape.ring();
    let writer = ChangesWriter::create(&ring, 2, 19).unwrap();
    let (fail, errors) = mpsc::channel();
    writer.record(&tape.0, move |e| fail.send(e).unwrap()).unwrap();
    let mut reader = ChangesReader::open_oldest(&ring).unwrap();
    let mut journal = Journal::at(&tape.0, 19);
    let mut ordered = Ordered::default();
    let first = [Change::Ended { slot: 3 }];
    let shared = &writer;
    let (offered, seek, oldest) = thread::scope(|scope| {
        let (start, begun) = mpsc::channel();
        let (release, wait) = mpsc::channel();
        scope.spawn(move || {
            shared.publish_stepped(receipt(0).0, &first, None, |_| {
                start.send(()).unwrap();
                wait.recv().unwrap();
            }).unwrap();
        });
        begun.recv().unwrap();
        // A full receipt needs the same slot. Its writer must wait until
        // the preceding one commits before writing any of its entries.
        scope.spawn(move || send(shared, 1));
        while reader.reserved() < 3 {
            thread::yield_now();
        }
        let offered = ordered.next(&mut reader, Some(&mut journal));
        let seek = journal.seek(&mut reader, 0);
        let oldest = ChangesReader::open_oldest(&ring).unwrap().position();
        release.send(()).unwrap();
        (offered, seek, oldest)
    });
    assert!(!offered.unwrap());
    seek.unwrap();
    assert_eq!(oldest, 0);
    assert_eq!(reader.position(), 0);
    assert_eq!(writer.checkpoint_history().unwrap(), 3);
    assert!(ordered.next(&mut reader, Some(&mut journal)).unwrap());
    assert_eq!(ordered.entries[0].change, first[0]);
    assert!(ordered.repaired);
    assert!(ordered.next(&mut reader, Some(&mut journal)).unwrap());
    assert_eq!(ordered.entries[0].made.receipt, receipt(1).0.receipt);
    assert_eq!(ordered.books(), std::slice::from_ref(&receipt(1).2));
    assert_eq!(reader.position(), 3);
    assert!(journal.seek(&mut reader, 2).is_err());
    drop(writer);
    assert!(errors.into_iter().next().is_none());
}
