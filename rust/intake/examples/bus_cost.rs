//! What the one fold and one follower cost per receipt, on a recording.
//!
//! `bus_cost TAPE_DIR RING_PATH RING_BYTES WIDTHS [RECEIPTS]`
//!
//! WIDTHS is a comma-separated list of decode-pool widths to replay the recording through.
//!
//! `bus_cost split TAPE_DIR [RECEIPTS]` folds the prefix alone, with no publisher and no follower,
//! and splits every receipt's time on the fold's thread into its decode and its apply, for every
//! channel, frames whose reader keeps session state included: the fold calls its event filter just
//! before applying each decoded event, so the time to the first call is the decode, and the rest is
//! the apply.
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
//!   measured service times. That last figure is computed online from the two measured series; it
//!   is not a timing of a live run.
//!
//! All series use bounded-memory log-linear histograms (exact below 512, <= 0.39% upper-bound
//! quantization error above, exact count/sum/max) and bounded sliding arrival windows so long
//! recordings (tens of millions of receipts) never exhaust host memory.
//!
//! Service times are wall-clock on the thread that did the work, so a host that deschedules the
//! thread shows in the tail: run it on idle cores. The CPU-time mean does not have that defect.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, VecDeque};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc};

use intake::bus::{Followed, Follower, Publisher, Replica};
use intake::Fold;
use tape::clock;
use codec::Predecoded;
use tape::record::{Direction, Record};
use tape::store::TapeReader;
use view::Op;

const SUB_BITS: u32 = 8;
const SUB_COUNT: usize = 1 << SUB_BITS;
const LINEAR_LIMIT: u64 = 1 << (SUB_BITS + 1);
const LINEAR_BUCKETS: usize = 1 << (SUB_BITS + 1);

/// Bounded-memory log-linear histogram covering `0..=u64::MAX` in at most 14,592 buckets
/// (~114 KiB worst case, ~54 KiB for typical nanosecond series). Values below 512 are exact;
/// larger values use 256 sub-buckets per power-of-two octave (<= 0.39% upper-bound error), while
/// `count`, `sum`, and `max` remain exact.
#[derive(Default)]
struct Hist {
    buckets: Vec<u64>,
    count: u64,
    sum: u128,
    max: u64,
}

impl Hist {
    fn bucket_index(v: u64) -> usize {
        if v < LINEAR_LIMIT {
            return usize::try_from(v).expect("below linear limit fits usize");
        }
        let msb = 63 - v.leading_zeros();
        let shift = msb - SUB_BITS;
        let octave = usize::try_from(shift - 1).expect("octave fits usize");
        let sub = usize::try_from((v >> shift) & 0xff).expect("8-bit sub-bucket fits usize");
        LINEAR_BUCKETS + octave * SUB_COUNT + sub
    }

    fn bucket_upper(idx: usize) -> u64 {
        if idx < LINEAR_BUCKETS {
            return u64::try_from(idx).expect("linear bucket fits u64");
        }
        let rel = idx - LINEAR_BUCKETS;
        let shift = u32::try_from(rel / SUB_COUNT + 1).expect("shift <= 55");
        let sub = u64::try_from(rel % SUB_COUNT).expect("sub < 256");
        let base = u64::try_from(SUB_COUNT).expect("256 fits u64");
        let lo = (base + sub) << shift;
        let mask = (1u64 << shift) - 1;
        lo | mask
    }

    fn record(&mut self, value: u64) {
        let idx = Self::bucket_index(value);
        if idx >= self.buckets.len() {
            let next_len = ((idx / SUB_COUNT) + 1) * SUB_COUNT;
            self.buckets.resize(next_len, 0);
        }
        self.buckets[idx] += 1;
        self.count += 1;
        self.sum += u128::from(value);
        if value > self.max {
            self.max = value;
        }
    }

    fn count(&self) -> u64 {
        self.count
    }

    fn sum(&self) -> u128 {
        self.sum
    }

    /// Value at `per_mille` thousandths through the sorted series (upper end of its bucket,
    /// clamped to the exact observed `max`).
    fn at(&self, per_mille: u64) -> u64 {
        let Some(last) = self.count.checked_sub(1) else {
            return 0;
        };
        if per_mille >= 1000 {
            return self.max;
        }
        let target_idx = (u128::from(last) * u128::from(per_mille)).div_ceil(1000);
        let target_rank = target_idx + 1;
        let mut seen = 0u128;
        for (idx, &n) in self.buckets.iter().enumerate() {
            if n == 0 {
                continue;
            }
            seen += u128::from(n);
            if seen >= target_rank {
                return Self::bucket_upper(idx).min(self.max);
            }
        }
        self.max
    }
}

fn line(name: &str, hist: &Hist) {
    println!(
        "{name:<44} n={:<10} p50={:<9} p99={:<9} p99.9={:<10} max={}",
        hist.count(),
        hist.at(500),
        hist.at(990),
        hist.at(999),
        hist.at(1000),
    );
}

const REORDER_HORIZON_NS: u64 = 10_000_000_000;
const ONE_SECOND_NS: u64 = 1_000_000_000;
const TEN_MILLIS_NS: u64 = 10_000_000;

/// Streaming arrival-rate tracker with a bounded reorder heap (readers stamp before the
/// sequencer orders, so sequence order is not quite time order).
#[derive(Default)]
struct ArrivalWindow {
    heap: BinaryHeap<Reverse<u64>>,
    has_seen: bool,
    first_ts: u64,
    last_ts: u64,
    has_emitted: bool,
    last_emitted: u64,
    max_reorder_ns: u64,
    late_beyond_horizon: u64,
    w_1s: VecDeque<u64>,
    best_1s: usize,
    w_10ms: VecDeque<u64>,
    best_10ms: usize,
}

impl ArrivalWindow {
    fn push(&mut self, ts: u64) {
        if !self.has_seen {
            self.has_seen = true;
            self.first_ts = ts;
            self.last_ts = ts;
        } else {
            if ts < self.first_ts {
                self.first_ts = ts;
            }
            if let Some(lag) = self.last_ts.checked_sub(ts) {
                if lag > self.max_reorder_ns {
                    self.max_reorder_ns = lag;
                }
            } else {
                self.last_ts = ts;
            }
        }
        if self.has_emitted && ts < self.last_emitted {
            self.late_beyond_horizon += 1;
        }
        self.heap.push(Reverse(ts));
        while let Some(&Reverse(oldest)) = self.heap.peek() {
            if self
                .last_ts
                .checked_sub(oldest)
                .is_some_and(|gap| gap >= REORDER_HORIZON_NS)
            {
                let _ = self.heap.pop();
                self.emit(oldest);
            } else {
                break;
            }
        }
    }

    fn emit(&mut self, ts: u64) {
        self.has_emitted = true;
        if ts > self.last_emitted {
            self.last_emitted = ts;
        }
        while let Some(&front) = self.w_1s.front() {
            if ts.checked_sub(front).is_some_and(|d| d >= ONE_SECOND_NS) {
                let _ = self.w_1s.pop_front();
            } else {
                break;
            }
        }
        self.w_1s.push_back(ts);
        if self.w_1s.len() > self.best_1s {
            self.best_1s = self.w_1s.len();
        }
        while let Some(&front) = self.w_10ms.front() {
            if ts.checked_sub(front).is_some_and(|d| d >= TEN_MILLIS_NS) {
                let _ = self.w_10ms.pop_front();
            } else {
                break;
            }
        }
        self.w_10ms.push_back(ts);
        if self.w_10ms.len() > self.best_10ms {
            self.best_10ms = self.w_10ms.len();
        }
    }

    fn finish(&mut self) {
        while let Some(Reverse(ts)) = self.heap.pop() {
            self.emit(ts);
        }
    }

    fn span_ns(&self) -> u64 {
        if self.has_seen {
            self.last_ts - self.first_ts
        } else {
            0
        }
    }
}

/// `count` per second over `span_ns`, in whole units.
/// `part` as a percentage of `whole` to two decimals, rounded down.
fn basis_points(part: u128, whole: u128) -> String {
    // classified(objective_output): a share is reported in basis points, 10000 to the whole
    let bp = part * 10_000 / whole.max(1);
    // classified(objective_output): 100 basis points to the percent
    format!("{}.{:02}%", bp / 100, bp % 100)
}

fn per_second(count: u128, span_ns: u128) -> u64 {
    let rate = count * 1_000_000_000 / span_ns.max(1);
    u64::try_from(rate).expect("a rate fits u64")
}

fn mean(total: u128, count: u64) -> u64 {
    u64::try_from(total / u128::from(count.max(1))).expect("a mean fits u64")
}

/// The live pipeline at one decode-pool width (`intake::predecode`), replayed on the recording's
/// arrival stamps with the measured decode and apply times. A frame that reads alone decodes on
/// the first of `width` workers free at or after its arrival; the fold applies every receipt in
/// sequence, a frame that reads alone once its decode is done and any other as it arrives, with
/// its decode on the fold's own thread.
struct Pipeline {
    width: usize,
    workers: BinaryHeap<Reverse<u64>>,
    applied_at: u64,
    delay: Hist,
}

impl Pipeline {
    fn new(width: std::num::NonZeroUsize) -> Self {
        Pipeline {
            width: width.get(),
            workers: std::iter::repeat_n(Reverse(0), width.get()).collect(),
            applied_at: 0,
            delay: Hist::default(),
        }
    }

    /// `decode` is the frame's decode time when it reads alone; `apply` is what the fold's
    /// thread then spends on it.
    fn take(&mut self, arrived: u64, decode: Option<u64>, apply: u64) {
        let ready = match decode {
            Some(decode) => {
                let Reverse(free) = self
                    .workers
                    .pop()
                    .expect("a pool of nonzero width has a worker");
                let decoded = free.max(arrived) + decode;
                self.workers.push(Reverse(decoded));
                decoded
            }
            None => arrived,
        };
        self.applied_at = self.applied_at.max(ready) + apply;
        self.delay.record(self.applied_at - arrived);
    }
}

fn record_by_class(
    by_class: &mut BTreeMap<String, BTreeMap<String, Hist>>,
    origin: &str,
    channel: &str,
    value: u64,
) {
    if let Some(channels) = by_class.get_mut(origin) {
        if let Some(hist) = channels.get_mut(channel) {
            hist.record(value);
            return;
        }
        let mut hist = Hist::default();
        hist.record(value);
        channels.insert(channel.to_owned(), hist);
        return;
    }
    let mut channels = BTreeMap::new();
    let mut hist = Hist::default();
    hist.record(value);
    channels.insert(channel.to_owned(), hist);
    by_class.insert(origin.to_owned(), channels);
}

fn record_inbound(inbound: &mut BTreeMap<String, Hist>, origin: &str, value: u64) {
    if let Some(hist) = inbound.get_mut(origin) {
        hist.record(value);
        return;
    }
    let mut hist = Hist::default();
    hist.record(value);
    inbound.insert(origin.to_owned(), hist);
}

fn linux_rss_summary() -> Option<String> {
    let Ok(text) = std::fs::read_to_string("/proc/self/status") else {
        return None;
    };
    let mut hwm = None;
    let mut rss = None;
    for row in text.lines() {
        let Some((key, val)) = row.split_once(':') else {
            continue;
        };
        if key == "VmHWM" {
            hwm = Some(val.trim().to_owned());
        } else if key == "VmRSS" {
            rss = Some(val.trim().to_owned());
        }
    }
    match (rss, hwm) {
        (Some(r), Some(h)) => Some(format!("rss={r}  peak_rss={h}")),
        (Some(r), None) => Some(format!("rss={r}")),
        (None, Some(h)) => Some(format!("peak_rss={h}")),
        (None, None) => None,
    }
}

/// The fold alone over the prefix, each receipt's time split into decode and apply (see the
/// module's `split` usage). A receipt that applies no event is all decode.
fn split(args: &[String]) {
    let Some(dir) = args.first() else {
        eprintln!("usage: bus_cost split TAPE_DIR [RECEIPTS]");
        std::process::exit(2);
    };
    let limit: Option<u64> = args.get(1).map(|n| n.parse().expect("RECEIPTS is a count"));
    let mut reader = TapeReader::open(Path::new(dir)).expect("open the tape");
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut next = reader.next_seq().0;
    let mut receipts = 0u64;
    let mut decode: BTreeMap<String, BTreeMap<String, Hist>> = BTreeMap::new();
    let mut apply: BTreeMap<String, BTreeMap<String, Hist>> = BTreeMap::new();
    let mut total_decode = Hist::default();
    let mut total_apply = Hist::default();
    let mut alone: BTreeMap<String, BTreeMap<String, bool>> = BTreeMap::new();
    let began_run = clock::now().monotonic_ns;
    loop {
        if limit.is_some_and(|cap| receipts >= cap) {
            break;
        }
        let Some(env) = reader.read_next().expect("read the tape") else {
            break;
        };
        if env.seq.0 != next {
            println!("contiguous prefix ends before seq {next} (next on tape {})", env.seq.0);
            break;
        }
        next += 1;
        let (origin, channel): (&str, &str) = match &env.record {
            Record::Frame {
                origin, channel, ..
            } => (origin.as_str(), channel.as_str()),
            Record::Began { .. } => ("tape", "began"),
            Record::OrderIntent { .. } => ("tape", "order_intent"),
            Record::OrderOutcome { .. } => ("tape", "order_outcome"),
            Record::Forecast { .. } => ("tape", "forecast"),
            Record::EconomicDecision { .. } => ("tape", "economic_decision"),
            Record::Word { .. } => ("tape", "word"),
            Record::Stopped { .. } => ("tape", "stopped"),
        };
        alone
            .entry(origin.to_owned())
            .or_default()
            .insert(channel.to_owned(), fold.codecs().reads_alone(origin, channel));
        let mut first_apply: Option<u64> = None;
        let began = clock::now().monotonic_ns;
        fold.take_projected(&env, |_| {
            if first_apply.is_none() {
                first_apply = Some(clock::now().monotonic_ns);
            }
            true
        });
        let ended = clock::now().monotonic_ns;
        let decoded = match first_apply {
            Some(at) => at,
            None => ended,
        };
        receipts += 1;
        total_decode.record(decoded - began);
        total_apply.record(ended - decoded);
        record_by_class(&mut decode, origin, channel, decoded - began);
        record_by_class(&mut apply, origin, channel, ended - decoded);
    }
    let wall = clock::now().monotonic_ns - began_run;
    println!("receipts {receipts}  seq ..{next}  wall {} ms", wall / 1_000_000);
    if let Some(mem) = linux_rss_summary() {
        println!("memory   {mem}");
    }
    line("decode per receipt (ns, wall)", &total_decode);
    line("apply per receipt (ns, wall)", &total_apply);
    let whole = total_decode.sum() + total_apply.sum();
    println!(
        "{:<44} decode={} ns  apply={} ns  decode share={}",
        "fold thread total",
        total_decode.sum(),
        total_apply.sum(),
        basis_points(total_decode.sum(), whole),
    );
    let mut classes: Vec<(String, String, u128, u128, u64)> = Vec::new();
    for (origin, channels) in &decode {
        for (channel, d) in channels {
            let a = apply
                .get(origin)
                .and_then(|c| c.get(channel))
                .map(Hist::sum)
                .expect("every class records both");
            classes.push((origin.clone(), channel.clone(), d.sum(), a, d.count()));
        }
    }
    // Ranked by the fold thread's whole time on the class; every class is listed.
    classes.sort_by_key(|(_, _, d, a, _)| Reverse(d + a));
    for (origin, channel, d, a, n) in &classes {
        let reads_alone = alone
            .get(origin)
            .and_then(|c| c.get(channel))
            .is_some_and(|alone| *alone);
        println!(
            "  {:<42} n={:<9} share={:<7} decode={} ns ({})  apply={} ns  {}",
            format!("{origin} {channel}"),
            n,
            basis_points(d + a, whole),
            d,
            basis_points(*d, d + a),
            a,
            if reads_alone { "reads alone" } else { "keeps session state" },
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).is_some_and(|mode| mode == "split") {
        split(&args[2..]);
        return;
    }
    let (Some(dir), Some(ring), Some(ring_bytes), Some(widths)) =
        (args.get(1), args.get(2), args.get(3), args.get(4))
    else {
        eprintln!("usage: bus_cost TAPE_DIR RING_PATH RING_BYTES WIDTHS [RECEIPTS]");
        std::process::exit(2);
    };
    let ring_bytes: u64 = ring_bytes.parse().expect("RING_BYTES is a byte count");
    let mut pipelines: Vec<Pipeline> = widths
        .split(',')
        .map(|w| Pipeline::new(w.parse().expect("each of WIDTHS is a positive count")))
        .collect();
    let limit: Option<u64> = args.get(5).map(|n| n.parse().expect("RECEIPTS is a count"));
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
    let (timing_tx, timing_rx) = mpsc::channel::<(u64, u64, u64)>();
    let following = {
        let (applied, done, ring) = (Arc::clone(&applied), Arc::clone(&done), ring.clone());
        std::thread::spawn(move || {
            let mut follower =
                Follower::attach(&ring, Replica::new(Some(blobs))).expect("attach to the ring");
            let mut follow_service = Hist::default();
            let mut to_follower = Hist::default();
            let mut follow_free_at = 0u64;
            loop {
                let began = clock::now().monotonic_ns;
                match follower.poll() {
                    Ok(Followed::Step(step)) => {
                        let took = clock::now().monotonic_ns - began;
                        follow_service.record(took);
                        loop {
                            let (seq, arrived, fold_leaves) =
                                timing_rx.recv().expect("step timing from publisher");
                            if seq == step.outcome.cut {
                                let follow_leaves = follow_free_at.max(fold_leaves) + took;
                                follow_free_at = follow_leaves;
                                to_follower.record(follow_leaves - arrived);
                                break;
                            }
                        }
                        applied.store(step.outcome.cut + 1, Ordering::Release);
                    }
                    Ok(Followed::Level) => {
                        if applied.load(Ordering::Acquire) >= done.load(Ordering::Acquire) {
                            break;
                        }
                        std::hint::spin_loop();
                    }
                    Ok(Followed::Gap { from, to }) => {
                        panic!("the follower was lapped: {from}..{to}")
                    }
                    Err(stopped) => panic!("the follower stopped: {stopped:?}"),
                }
            }
            (follow_service, to_follower)
        })
    };

    let mut receipts = 0u64;
    let mut arrivals = ArrivalWindow::default();
    let mut fold_service = Hist::default();
    let mut to_view = Hist::default();
    let mut fold_free_at = 0u64;
    let mut by_class: BTreeMap<String, BTreeMap<String, Hist>> = BTreeMap::new();
    let mut decode_by_class: BTreeMap<String, BTreeMap<String, Hist>> = BTreeMap::new();
    let mut apply_service = Hist::default();
    let mut apply_cpu = 0u128;
    let mut alone_receipts = 0u64;
    let mut step_bytes = Hist::default();
    let mut inbound: BTreeMap<String, Hist> = BTreeMap::new();
    let mut decode_errors = 0u64;
    let mut refused: BTreeMap<(String, String, String), u64> = BTreeMap::new();
    let mut fold_cpu = 0u128;
    let mut next = first;
    let mut encoded = Vec::new();
    loop {
        if limit.is_some_and(|cap| receipts >= cap) {
            break;
        }
        let Some(env) = reader.read_next().expect("read the tape") else {
            break;
        };
        // The recording's rolling files can end before its ledger does: past that point the
        // tape is not what arrived, so the contiguous prefix is what is measured.
        if env.seq.0 != next {
            println!(
                "contiguous prefix ends before seq {} (next on tape {})",
                next, env.seq.0
            );
            break;
        }
        next += 1;
        // Stay within a quarter of the ring of the follower, so it is never lapped.
        while env.seq.0 - applied.load(Ordering::Acquire) > 4096 {
            std::hint::spin_loop();
        }
        let (origin, channel): (&str, &str) = match &env.record {
            Record::Frame {
                origin, channel, ..
            } => (origin.as_str(), channel.as_str()),
            Record::Began { .. } => ("tape", "began"),
            Record::OrderIntent { .. } => ("tape", "order_intent"),
            Record::OrderOutcome { .. } => ("tape", "order_outcome"),
            Record::Forecast { .. } => ("tape", "forecast"),
            Record::EconomicDecision { .. } => ("tape", "economic_decision"),
            Record::Word { .. } => ("tape", "word"),
            Record::Stopped { .. } => ("tape", "stopped"),
        };
        // A frame that reads alone is decoded here, timed, and handed to the fold as capture's
        // decoders hand it (`intake::predecode`), so its decode and its ordered apply are
        // measured apart. Any other receipt is decoded and applied by the fold, as in capture.
        let alone = match &env.record {
            Record::Frame {
                direction: Direction::In,
                origin,
                channel,
                account,
                stream_id,
                payload,
                ..
            } if publisher.codecs().reads_alone(origin, channel) => {
                Some((origin, channel, account, *stream_id, payload))
            }
            Record::Frame { .. }
            | Record::Began { .. }
            | Record::Stopped { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. } => None,
        };
        let began_cpu = clock::thread_cpu_ns();
        let began = clock::now().monotonic_ns;
        let (decode, decode_cpu, published) = match alone {
            Some((origin, channel, account, stream_id, payload)) => {
                let codecs = Arc::clone(publisher.codecs());
                let predecoded =
                    Predecoded::of(&codecs, origin, channel, account, stream_id, payload);
                let decoded = clock::now().monotonic_ns;
                let decoded_cpu = clock::thread_cpu_ns();
                let published = publisher
                    .take_predecoded(&env, predecoded)
                    .expect("fold and publish");
                (Some(decoded - began), decoded_cpu - began_cpu, published)
            }
            None => (None, 0, publisher.take(&env).expect("fold and publish").expect("a whole fold steps on every receipt")),
        };
        let took = clock::now().monotonic_ns - began;
        let spent_cpu = clock::thread_cpu_ns() - began_cpu;
        fold_cpu += u128::from(spent_cpu);
        apply_cpu += u128::from(spent_cpu - decode_cpu);
        let apply = match decode {
            Some(decode) => {
                alone_receipts += 1;
                record_by_class(&mut decode_by_class, origin, channel, decode);
                took - decode
            }
            None => took,
        };
        apply_service.record(apply);
        for pipeline in &mut pipelines {
            pipeline.take(env.stamp.monotonic_ns, decode, apply);
        }

        let arrived = env.stamp.monotonic_ns;
        let fold_leaves = fold_free_at.max(arrived) + took;
        fold_free_at = fold_leaves;
        to_view.record(fold_leaves - arrived);
        timing_tx
            .send((env.seq.0, arrived, fold_leaves))
            .expect("send step timing");

        receipts += 1;
        arrivals.push(arrived);
        fold_service.record(took);
        record_by_class(&mut by_class, origin, channel, took);
        encoded.clear();
        view::encoding::Encoded::encode(&published.step, &mut encoded);
        step_bytes.record(u64::try_from(encoded.len()).expect("a length") + 32);
        if let Some(error) = &published.step.decode_error {
            decode_errors += 1;
            *refused
                .entry((
                    error.origin.clone(),
                    error.channel.clone(),
                    error.detail.clone(),
                ))
                .or_default() += 1;
        }
        for op in &published.step.transition.ops {
            if let Op::Apply {
                sending_wall_ns: Some(sent),
                ..
            } = op
            {
                if let Some(delay) = env.stamp.wall_ns.checked_sub(*sent) {
                    record_inbound(&mut inbound, origin, delay);
                }
                break;
            }
        }
    }
    drop(timing_tx);
    done.store(next, Ordering::Release);
    let (follow_service, to_follower) = following.join().expect("the follower's thread");
    let _ = std::fs::remove_file(&ring);

    arrivals.finish();
    let span_ns = arrivals.span_ns();
    println!("receipts {receipts}  seq {first}..{next}  decode errors {decode_errors}");
    if let Some(mem) = linux_rss_summary() {
        println!("memory   {mem}");
    }
    println!(
        "recorded span {} ms  mean {} receipts/s  busiest 1 s: {}  busiest 10 ms: {}  (max_reorder_ns={} late_beyond_10s={})",
        span_ns / 1_000_000,
        per_second(u128::from(receipts), u128::from(span_ns)),
        arrivals.best_1s,
        arrivals.best_10ms,
        arrivals.max_reorder_ns,
        arrivals.late_beyond_horizon,
    );
    let mut reasons: Vec<_> = refused.into_iter().collect();
    reasons.sort_by_key(|(_, count)| Reverse(*count));
    for ((origin, channel, detail), count) in &reasons {
        println!("  refused {count:>8}  {origin} {channel}: {detail}");
    }
    println!();
    for (origin, delays) in &inbound {
        line(&format!("receive minus venue send, {origin} (ns)"), delays);
    }
    println!();

    line("fold service per receipt (ns, wall)", &fold_service);
    println!(
        "{:<44} {} ns CPU  -> {} receipts/s on one core",
        "fold service mean",
        mean(fold_cpu, receipts),
        per_second(u128::from(receipts), fold_cpu),
    );
    line("ordered apply per receipt (ns, wall)", &apply_service);
    println!(
        "{:<44} {} ns CPU  -> {} receipts/s on one core; {} of {} receipts read alone",
        "ordered apply mean",
        mean(apply_cpu, receipts),
        per_second(u128::from(receipts), apply_cpu),
        alone_receipts,
        receipts,
    );
    let mut classes: Vec<(String, String, Hist)> = Vec::new();
    for (origin, channels) in by_class {
        for (channel, hist) in channels {
            classes.push((origin.clone(), channel, hist));
        }
    }
    // Ranked by the fold's wall time each class took, since that is what blocks what queues
    // behind it; every class is listed, with its decode (when it reads alone) and its ordered
    // apply apart.
    classes.sort_by_key(|(_, _, hist)| Reverse(hist.sum()));
    let fold_wall = fold_service.sum();
    let total = |map: &BTreeMap<String, BTreeMap<String, Hist>>, origin: &str, channel: &str| -> Option<u128> {
        map.get(origin)
            .and_then(|channels| channels.get(channel))
            .map(Hist::sum)
    };
    for (origin, channel, hist) in &classes {
        line(&format!("  {origin} {channel}"), hist);
        // A class's total is its decode and its apply, so the apply is what the decode leaves.
        let (decode, apply) = match total(&decode_by_class, origin, channel) {
            Some(ns) => (format!("decode={ns} ns"), hist.sum() - ns),
            None => ("decoded by the fold".to_owned(), hist.sum()),
        };
        println!(
            "{:<44} total={} ns  share={}  {decode}  apply={apply} ns",
            "",
            hist.sum(),
            basis_points(hist.sum(), fold_wall),
        );
    }
    println!();
    let steps = follow_service.count();
    let follow_wall = follow_service.sum();
    line("follower service per step (ns, wall)", &follow_service);
    println!(
        "{:<44} {} ns wall -> {} steps/s on one core",
        "follower service mean",
        mean(follow_wall, steps),
        per_second(u128::from(steps), follow_wall),
    );
    println!();
    let total_bytes = step_bytes.sum();
    line("step bytes on the ring", &step_bytes);
    println!(
        "{:<44} {} bytes over the span -> {} bytes/s of recording",
        "ring bytes",
        total_bytes,
        per_second(total_bytes, u128::from(span_ns)),
    );
    println!();
    println!("computed online from the two measured series and the recording's arrival stamps:");
    line("arrival to the fold holding it (ns)", &to_view);
    line("arrival to the follower holding it (ns)", &to_follower);
    for pipeline in &pipelines {
        line(
            &format!("  with {} decoders ahead of the fold", pipeline.width),
            &pipeline.delay,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference_at(sorted: &[u64], per_mille: usize) -> u64 {
        match sorted.len().checked_sub(1) {
            Some(last) => sorted[(last * per_mille).div_ceil(1000)],
            None => 0,
        }
    }

    fn reference_busiest(sorted: &[u64], window_ns: u64) -> usize {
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

    #[test]
    fn hist_matches_exact_below_512_and_within_half_percent_above() {
        let mut h = Hist::default();
        let mut exact = Vec::new();
        for v in 0u64..10_000 {
            let sample = if v < 600 { v } else { v * v * 3 + 17 };
            h.record(sample);
            exact.push(sample);
        }
        exact.sort_unstable();
        assert_eq!(h.count(), u64::try_from(exact.len()).expect("len"));
        assert_eq!(h.sum(), exact.iter().map(|&x| u128::from(x)).sum::<u128>());
        assert_eq!(h.at(1000), *exact.last().expect("max"));
        for pm in [500usize, 990, 999] {
            let want = reference_at(&exact, pm);
            let got = h.at(u64::try_from(pm).expect("pm"));
            assert!(got >= want, "pm={pm}: got {got} < want {want}");
            let err = got - want;
            assert!(
                err * 256 <= want.max(1),
                "pm={pm}: got={got}, want={want}, err={err}"
            );
        }
        // Extreme boundary: u64::MAX never overflows.
        h.record(u64::MAX);
        assert_eq!(h.at(1000), u64::MAX);
    }

    #[test]
    fn arrival_window_matches_full_sort_under_reordering() {
        let raw = [
            1_000_000_500u64,
            1_000_000_100,
            1_000_005_000,
            1_000_002_000,
            1_005_000_000,
            1_500_000_000,
            1_500_009_999,
            1_500_000_001,
            25_000_000_000,
            25_000_001_000,
            24_999_500_000,
            25_000_002_000,
            25_000_003_000,
        ];
        let mut w = ArrivalWindow::default();
        for &ts in &raw {
            w.push(ts);
        }
        w.finish();
        let mut sorted = raw.to_vec();
        sorted.sort_unstable();
        assert_eq!(w.late_beyond_horizon, 0);
        assert_eq!(w.span_ns(), *sorted.last().expect("last") - sorted[0]);
        assert_eq!(w.best_1s, reference_busiest(&sorted, ONE_SECOND_NS));
        assert_eq!(w.best_10ms, reference_busiest(&sorted, TEN_MILLIS_NS));
    }

    /// Decoders ahead of the fold overlap the decodes of frames that read alone, but the fold
    /// applies in sequence, so a receipt behind a slow decode waits for it at any width.
    #[test]
    fn the_pool_overlaps_decodes_and_the_fold_still_applies_in_sequence() {
        let width = |w| Pipeline::new(std::num::NonZeroUsize::new(w).expect("nonzero"));
        // Two pages arriving together, each decoding in 10 and applying in 1.
        let mut one = width(1);
        let mut two = width(2);
        for pipeline in [&mut one, &mut two] {
            pipeline.take(0, Some(10), 1);
            pipeline.take(0, Some(10), 1);
        }
        assert_eq!((one.delay.max, two.delay.max), (21, 12));
        // A book update that arrives just after a page decoding in 100 waits for that decode,
        // though nothing of its own needs a decoder.
        let mut many = width(64);
        many.take(0, Some(100), 1);
        many.take(1, None, 1);
        assert_eq!(many.delay.max, 101);
    }
}
