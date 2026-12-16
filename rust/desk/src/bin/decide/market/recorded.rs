//! The opt-in intake projection closes its sockets after the selected
//! interval. Exercise the actual desk stack after the reader has been lapped.
use super::*;
use crate::{Replica, TapeReader};
use intake::bus::join::Publishers;
use std::{env, fs, hint::black_box, path::PathBuf, time::Instant};

#[test]
#[ignore = "requires the SEMARB_MARKET_EXPORT from the recorded intake test"]
fn publication_schedule_is_shared_until_the_decision_is_recorded() {
    let tape = PathBuf::from(env::var_os("SEMARB_MARKET_TAPE").expect("input tape"));
    let dir = PathBuf::from(env::var_os("SEMARB_MARKET_EXPORT").expect("output directory"));
    let projection = dir.join("recording");
    let mut feed = Feed::follow(&projection.join("run.ring"), &projection, 0).unwrap();
    let reader = TapeReader::open(&tape).unwrap();
    let mut tally = Tally::reconstruct(desk::tape_bodies(reader.blob_store())).unwrap();
    let mut publishers = Publishers::new(reader.blob_store());
    let scratch = dir.join(format!(
        "rings-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    fs::create_dir(&scratch).unwrap();
    let ring = scratch.join("publisher.ring");
    let capacity = u64::try_from(tape::record::MAX_ENVELOPE_BYTES).unwrap() * 2;
    publishers.ring(&ring, capacity, feed.run, 0).unwrap();
    let mut follower = Follower::attach(&ring, Replica::new(&tape, reader.blob_store())).unwrap();

    let start = Instant::now();
    assert!(feed.drain(&mut follower, &mut tally).unwrap());
    let drain = start.elapsed();
    let now = tape::clock::now();
    let read = feed.finish(&tally, now.wall_ns, feed.last_ns);
    assert!(read.end > 0 && read.gaps.is_empty());
    assert_eq!(read.schedule.len(), 1);
    let batch = &read.schedule[0];
    assert!(batch.change_digest.is_some());
    assert_eq!(read.end, batch.runs.iter().map(|r| r.2).sum::<u64>());
    assert!(!feed.drain(&mut follower, &mut tally).unwrap());
    let mut shared_ns = Vec::new();
    let mut copied_ns = Vec::new();
    // classified(wire_fact): repeated measurements of the identical receipt interval.
    for _ in 0..31 {
        let start = Instant::now();
        let shared = black_box(feed.finish(&tally, now.wall_ns, feed.last_ns));
        shared_ns.push(start.elapsed().as_nanos());
        assert!(Arc::ptr_eq(&shared.schedule[0], batch));
        let start = Instant::now();
        let copied = black_box(batch.as_ref().clone());
        copied_ns.push(start.elapsed().as_nanos());
        assert_eq!(&copied, batch.as_ref());
    }
    shared_ns.sort_unstable();
    copied_ns.sort_unstable();
    let start = Instant::now();
    let encoded = serde_json::to_value(&read).unwrap();
    let encode = start.elapsed();
    // Control the previous array representation on exactly the same
    // publications, slots and machine. Include the two vectors only.
    let start = Instant::now();
    let arrays = serde_json::to_value((&batch.runs, &batch.reads)).unwrap();
    let arrays_time = start.elapsed();
    let arrays_bytes = serde_json::to_vec(&arrays).unwrap().len();
    drop(arrays);
    let mut bytes_on_wire = Vec::new();
    schedule::serialize(
        &read.schedule,
        &mut serde_json::Serializer::new(&mut bytes_on_wire),
    )
    .unwrap();
    assert_eq!(
        bytes_on_wire,
        serde_json::to_vec(&[batch.as_ref()]).unwrap()
    );
    let bytes = serde_json::to_vec(&encoded).unwrap().len();
    let restored: Read = serde_json::from_value(encoded).unwrap();
    assert!(restored == read);
    feed.verify(&tally, &restored, &mut ReplaySlots::default())
        .unwrap();
    assert_eq!(feed.begin, read.end);
    assert!(feed.schedule.is_empty());
    eprintln!("receipts={} changes={} witnesses={} drain={drain:?} shared_read_ns_p50={} deep_copy_ns_p50={} encode={encode:?} json_bytes={bytes} arrays_time={arrays_time:?} arrays_bytes={arrays_bytes}",
        batch.runs.len(), read.end, batch.reads.len(), shared_ns[shared_ns.len()/2], copied_ns[copied_ns.len()/2]);
    fs::remove_dir_all(scratch).unwrap();
}
