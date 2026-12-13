//! What the one fold and one follower cost per receipt, on a recording.
//!
//! `bus_cost TAPE_DIR RING_PATH RING_BYTES [RECEIPTS]`
//!
//! Folds the contiguous prefix of the tape through [`Publisher`] exactly as capture does, with a
//! [`Follower`] of the ring in a second thread, and reports, in nanoseconds at p50, p99, p99.9
//! and max:
//!
//! - what the tape itself says: how fast receipts arrived (mean, and the busiest second and
//!   ten milliseconds), and for frames whose venue stamps its send time, receive minus send;
//! - the fold's service time per receipt (decode, apply, encode, chain, publish), overall and for
//!   each origin and channel, with its mean in CPU time;
//! - the follower's service time per step (read, check the link, decode the bytes, apply);
//! - the bytes of a step, which is what sizes the ring;
//! - the delay from a receipt's recorded arrival to the fold holding it, and to the follower
//!   holding it, had the recording's own arrival times been served one at a time at the
//!   measured service times. That last figure is computed from the two measured series; it is
//!   not a timing of a live run.
//!
//! Service times are wall-clock on the thread that did the work, so a host that deschedules the
//! thread shows in the tail: run it on idle cores. The CPU-time mean does not have that defect.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use intake::bus::{Followed, Follower, Publisher, Replica};
use intake::Fold;
use tape::clock;
use tape::record::Record;
use tape::store::TapeReader;
use view::Op;

/// The value at `per_mille` thousandths of the way through `sorted`.
fn at(sorted: &[u64], per_mille: usize) -> u64 {
    match sorted.len().checked_sub(1) {
        Some(last) => sorted[(last * per_mille).div_ceil(1000)],
        None => 0,
    }
}

fn line(name: &str, samples: &mut [u64]) {
    samples.sort_unstable();
    println!(
        "{name:<44} n={:<10} p50={:<9} p99={:<9} p99.9={:<10} max={}",
        samples.len(),
        at(samples, 500),
        at(samples, 990),
        at(samples, 999),
        at(samples, 1000),
    );
}

/// The most receipts whose arrival stamps fall within any `window_ns` of each other. `sorted`
/// is the stamps in time order (readers stamp before the sequencer orders, so sequence order
/// is not quite time order).
fn busiest(sorted: &[u64], window_ns: u64) -> usize {
    let mut most = 0;
    let mut from = 0;
    for (to, arrived) in sorted.iter().enumerate() {
        while arrived - sorted[from] >= window_ns {
            from += 1;
        }
        most = most.max(to + 1 - from);
    }
    most
}

/// `count` per second over `span_ns`, in whole units.
fn per_second(count: u64, span_ns: u64) -> u64 {
    let rate = u128::from(count) * 1_000_000_000 / u128::from(span_ns.max(1));
    u64::try_from(rate).expect("a rate fits u64")
}

fn mean(total: u64, count: u64) -> u64 {
    total / count.max(1)
}

/// Each receipt's delay from arrival to leaving a server that takes them one at a time, in
/// arrival order, and takes `service[i]` for the i-th. Returns the delays and the departures.
fn served(arrivals: &[u64], service: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let mut free_at = 0u64;
    let mut delays = Vec::with_capacity(arrivals.len());
    let mut departures = Vec::with_capacity(arrivals.len());
    for (arrived, takes) in arrivals.iter().zip(service) {
        let leaves = free_at.max(*arrived) + takes;
        delays.push(leaves - arrived);
        departures.push(leaves);
        free_at = leaves;
    }
    (delays, departures)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (Some(dir), Some(ring), Some(ring_bytes)) = (args.get(1), args.get(2), args.get(3)) else {
        eprintln!("usage: bus_cost TAPE_DIR RING_PATH RING_BYTES [RECEIPTS]");
        std::process::exit(2);
    };
    let ring_bytes: u64 = ring_bytes.parse().expect("RING_BYTES is a byte count");
    let limit: Option<usize> = args.get(4).map(|n| n.parse().expect("RECEIPTS is a count"));
    let ring = Path::new(ring).to_owned();

    let mut reader = TapeReader::open(Path::new(dir)).expect("open the tape");
    let blobs = reader.blob_store();
    let mut publisher = Publisher::new(Fold::with_blob_store(blobs.clone()));
    let first = reader.next_seq().0;
    publisher
        .ring(&ring, ring_bytes, 1, first)
        .expect("create the ring");

    // The follower: its own thread, spinning on the ring so that what it times is its work and
    // not a wake-up. It reports how far it has got so the fold can stay within the ring of it.
    let applied = Arc::new(AtomicU64::new(first));
    let done = Arc::new(AtomicU64::new(u64::MAX));
    let following = {
        let (applied, done, ring) = (Arc::clone(&applied), Arc::clone(&done), ring.clone());
        std::thread::spawn(move || {
            let mut follower =
                Follower::attach(&ring, Replica::new(Some(blobs))).expect("attach to the ring");
            let mut service = Vec::new();
            loop {
                let began = clock::now().monotonic_ns;
                match follower.poll() {
                    Ok(Followed::Step(step)) => {
                        service.push(clock::now().monotonic_ns - began);
                        applied.store(step.outcome.cut + 1, Ordering::Release);
                    }
                    Ok(Followed::Level) => {
                        if applied.load(Ordering::Acquire) >= done.load(Ordering::Acquire) {
                            break;
                        }
                        std::hint::spin_loop();
                    }
                    Ok(Followed::Gap { from, to }) => panic!("the follower was lapped: {from}..{to}"),
                    Err(stopped) => panic!("the follower stopped: {stopped:?}"),
                }
            }
            service
        })
    };

    let mut arrivals = Vec::new();
    let mut fold_service = Vec::new();
    let mut by_class: BTreeMap<(String, String), Vec<u64>> = BTreeMap::new();
    let mut step_bytes = Vec::new();
    let mut inbound: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    let mut decode_errors = 0u64;
    let mut refused: BTreeMap<(String, String, String), u64> = BTreeMap::new();
    let mut fold_cpu = 0u64;
    let mut next = first;
    let mut encoded = Vec::new();
    loop {
        if limit.is_some_and(|limit| arrivals.len() >= limit) {
            break;
        }
        let Some(env) = reader.read_next().expect("read the tape") else {
            break;
        };
        // The recording's rolling files can end before its ledger does: past that point the
        // tape is not what arrived, so the contiguous prefix is what is measured.
        if env.seq.0 != next {
            println!("contiguous prefix ends before seq {} (next on tape {})", next, env.seq.0);
            break;
        }
        next += 1;
        // Stay within a quarter of the ring of the follower, so it is never lapped.
        while env.seq.0 - applied.load(Ordering::Acquire) > 4096 {
            std::hint::spin_loop();
        }
        let class = match &env.record {
            Record::Frame { origin, channel, .. } => (origin.clone(), channel.clone()),
            Record::Began { .. } => ("tape".to_owned(), "began".to_owned()),
            Record::OrderIntent { .. } => ("tape".to_owned(), "order_intent".to_owned()),
            Record::OrderOutcome { .. } => ("tape".to_owned(), "order_outcome".to_owned()),
            Record::Forecast { .. } => ("tape".to_owned(), "forecast".to_owned()),
            Record::EconomicDecision { .. } => ("tape".to_owned(), "economic_decision".to_owned()),
            Record::Word { .. } => ("tape".to_owned(), "word".to_owned()),
            Record::Stopped { .. } => ("tape".to_owned(), "stopped".to_owned()),
        };
        let began_cpu = clock::thread_cpu_ns();
        let began = clock::now().monotonic_ns;
        let published = publisher.take(&env).expect("fold and publish");
        let took = clock::now().monotonic_ns - began;
        fold_cpu += clock::thread_cpu_ns() - began_cpu;

        arrivals.push(env.stamp.monotonic_ns);
        fold_service.push(took);
        by_class.entry(class.clone()).or_default().push(took);
        encoded.clear();
        view::encoding::Encoded::encode(&published.step, &mut encoded);
        step_bytes.push(u64::try_from(encoded.len()).expect("a length") + 32);
        if let Some(error) = &published.step.decode_error {
            decode_errors += 1;
            *refused
                .entry((error.origin.clone(), error.channel.clone(), error.detail.clone()))
                .or_default() += 1;
        }
        for op in &published.step.transition.ops {
            if let Op::Apply {
                sending_wall_ns: Some(sent),
                ..
            } = op
            {
                if let Some(delay) = env.stamp.wall_ns.checked_sub(*sent) {
                    inbound.entry(class.0.clone()).or_default().push(delay);
                }
                break;
            }
        }
    }
    done.store(next, Ordering::Release);
    let mut follow_service = following.join().expect("the follower's thread");
    let _ = std::fs::remove_file(&ring);

    let receipts = arrivals.len();
    let count = u64::try_from(receipts).expect("a count");
    let mut in_time = arrivals.clone();
    in_time.sort_unstable();
    let span_ns = match (in_time.first(), in_time.last()) {
        (Some(first), Some(last)) => last - first,
        _ => 0,
    };
    println!("receipts {receipts}  seq {first}..{next}  decode errors {decode_errors}");
    println!(
        "recorded span {} ms  mean {} receipts/s  busiest 1 s: {}  busiest 10 ms: {}",
        span_ns / 1_000_000,
        per_second(count, span_ns),
        busiest(&in_time, 1_000_000_000),
        busiest(&in_time, 10_000_000),
    );
    let mut reasons: Vec<_> = refused.into_iter().collect();
    reasons.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    for ((origin, channel, detail), count) in reasons.iter().take(24) {
        println!("  refused {count:>8}  {origin} {channel}: {detail}");
    }
    println!();
    for (origin, delays) in &mut inbound {
        line(&format!("receive minus venue send, {origin} (ns)"), delays);
    }
    println!();

    // The delay under the recording's own arrivals, before the service series are sorted.
    let (fold_delay, fold_left) = served(&arrivals, &fold_service);
    let both = follow_service.len().min(fold_left.len());
    let (follow_delay, _) = served(&fold_left[..both], &follow_service[..both]);
    let mut to_view = fold_delay.clone();
    let mut to_follower: Vec<u64> = fold_delay.iter().zip(&follow_delay).map(|(a, b)| a + b).collect();

    line("fold service per receipt (ns, wall)", &mut fold_service);
    println!(
        "{:<44} {} ns CPU  -> {} receipts/s on one core",
        "fold service mean",
        mean(fold_cpu, count),
        per_second(count, fold_cpu),
    );
    let mut classes: Vec<_> = by_class.into_iter().collect();
    classes.sort_by_key(|(_, samples)| std::cmp::Reverse(samples.len()));
    for ((origin, channel), samples) in classes.iter_mut().take(16) {
        line(&format!("  {origin} {channel}"), samples);
    }
    println!();
    let steps = u64::try_from(follow_service.len()).expect("a count");
    let follow_wall: u64 = follow_service.iter().sum();
    line("follower service per step (ns, wall)", &mut follow_service);
    println!(
        "{:<44} {} ns wall -> {} steps/s on one core",
        "follower service mean",
        mean(follow_wall, steps),
        per_second(steps, follow_wall),
    );
    println!();
    let total_bytes: u64 = step_bytes.iter().sum();
    line("step bytes on the ring", &mut step_bytes);
    println!(
        "{:<44} {} bytes over the span -> {} bytes/s of recording",
        "ring bytes",
        total_bytes,
        per_second(total_bytes, span_ns),
    );
    println!();
    println!("computed from the two measured series and the recording's arrival stamps:");
    line("arrival to the fold holding it (ns)", &mut to_view);
    line("arrival to the follower holding it (ns)", &mut to_follower);
}
