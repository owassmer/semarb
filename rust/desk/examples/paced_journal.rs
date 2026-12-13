//! Re-emit an entire stopped feed run into the real live sequencer at its
//! measured spacings. Preserve original frame timestamps for the economic
//! fold; take independent monotonic measurements around replay submission.
//! This measures ingress to journal, NOT TLS, selection or wire latency.
use desk::execution::ExecutionJournal;
use std::{path::Path, thread, time::Duration};
use tape::{
    clock::now,
    record::{Direction, Record},
    retention::StorageClass,
    store::{TapeConfig, TapeReader, TapeWriter},
};

fn report(label: &str, mut times: Vec<(u64, usize)>) {
    times.sort_unstable();
    let n = times.len();
    let quantile = |q: usize| times[(n * q).div_ceil(1000) - 1];
    println!(
        "{label} n={n} p50={} p99={} p999={} max={} max_seq={} ns",
        quantile(500).0,
        quantile(990).0,
        quantile(999).0,
        quantile(1000).0,
        quantile(1000).1
    );
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [src, out] = args.as_slice() else {
        return Err("expected SOURCE NEW_DIRECTORY".into());
    };
    let mut original = TapeReader::open(Path::new(src))?;
    let began = original.read_next()?.ok_or("empty run")?;
    if began.seq.0 != 0 || !matches!(began.record, Record::Began { .. }) {
        return Err("expected one complete feed run".into());
    }
    let mut frames = Vec::new();
    let mut ws = Vec::new();
    loop {
        let e = original.read_next()?.ok_or("missing stop")?;
        if e.seq.0 != 1 + u64::try_from(frames.len())? {
            return Err("noncontiguous tape".into());
        }
        match &e.record {
            Record::Stopped { .. } => break,
            Record::Frame {
                direction: Direction::In,
                channel,
                ..
            } if channel
                .split_once('/')
                .is_some_and(|(protocol, _)| protocol == "ws") =>
            {
                ws.push(frames.len())
            }
            Record::Frame { .. } => {}
            Record::Began { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. } => {
                return Err("expected feed frames, not decisions or orders".into())
            }
        }
        frames.push(e);
    }
    if original.read_next()?.is_some() || ws.is_empty() {
        return Err("expected a single run with inbound websocket frames".into());
    }
    let dir = Path::new(out);
    std::fs::create_dir(dir)?;
    let writer = TapeWriter::open_live(dir, TapeConfig::unbounded())?;
    writer.append_durable(began.record)?;
    let mut journal = ExecutionJournal::live(dir, None, None)?;
    let n = frames.len();
    let mut done = Vec::with_capacity(n);
    let publisher = thread::spawn(move || -> std::io::Result<_> {
        let mut stamps = Vec::with_capacity(n);
        let first = frames
            .iter()
            .map(|e| e.stamp.monotonic_ns)
            .min()
            .expect("inbound frames");
        let base = now().monotonic_ns;
        for e in frames {
            let target = base + (e.stamp.monotonic_ns - first);
            let actual = loop {
                let tick = now().monotonic_ns;
                if tick >= target {
                    break tick;
                }
                let delay = target - tick;
                if delay > 2_000_000 {
                    thread::sleep(Duration::from_nanos(delay - 1_000_000));
                } else {
                    std::hint::spin_loop();
                }
            };
            writer.ingest(e.stamp, e.record, StorageClass::Permanent)?;
            stamps.push((target, actual));
        }
        writer.published_cut()?;
        Ok((writer, stamps))
    });
    while done.len() < n {
        if let Some(seq) = journal.step()? {
            let end = now().monotonic_ns;
            if seq != 1 + u64::try_from(done.len())? {
                return Err("skipped receipt".into());
            }
            done.push(end);
        } else {
            thread::yield_now();
        }
    }
    let (writer, times) = publisher.join().map_err(|_| "publisher failed")??;
    let mut cold = ExecutionJournal::open(dir, None, None)?;
    if cold.catch_up()? != 1 + u64::try_from(n)?
        || cold.receipt()? != journal.receipt()?
        || cold.desk().counts().by_channel != journal.desk().counts().by_channel
        || journal.desk().counts().decode_errors != 0
    {
        return Err("live/cold journal mismatch or decode error".into());
    }
    writer.close("paced control")?;
    println!("ordered_frames={n} cold_receipt_match=true");
    report(
        "publisher_lateness",
        ws.iter()
            .map(|&i| (times[i].1 - times[i].0, i + 1))
            .collect(),
    );
    report(
        "submission_to_journal",
        ws.iter().map(|&i| (done[i] - times[i].1, i + 1)).collect(),
    );
    report(
        "scheduled_to_journal",
        ws.iter().map(|&i| (done[i] - times[i].0, i + 1)).collect(),
    );
    Ok(())
}
