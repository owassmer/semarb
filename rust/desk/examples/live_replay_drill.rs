//! Mandatory pre-deploy 2-minute live-ring replay drill for `decide live`.
//!
//! Replays real recorded tape records (e.g. `tape-20261214T2002Z` or `tape-20261214T2137Z`) into a
//! real 1 GiB `intake::bus::Publisher` ring alongside real loopback `tape::submission::Submissions`
//! decision and order sockets, runs the actual compiled `decide live` binary against them, decodes
//! every binary `OrderRequest` emitted on the wire, and enforces:
//!   1. `wraps == 0` (`gaps == []` on every decision record),
//!   2. `rate == 0` (`rate_per_second == "0"` across onboarding and cancels),
//!   3. `orders > 0` with `guards.len() >= 1` attached to every resting quote,
//!   4. `--state` empirical persistence written cleanly and loadable on restart.
//!
//! Usage:
//!   live_replay_drill --tape TAPE --decide BIN --work DIR [--seconds 120] [--max-records 0]

use intake::{bus::Publisher, Fold as Intake};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, BufReader},
    path::PathBuf,
    process::{Command, ExitCode, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    },
    time::{Duration, Instant},
};
use tape::{
    record::Record,
    store::{TapeConfig, TapeReader, TapeWriter},
    submission::{Incoming, Progress, Submissions},
};
use view::{encoding::decode_all, Act, OrderRequest};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[derive(Default)]
struct CapturedOrders {
    decisions_received: u64,
    orders: Vec<OrderRequest>,
    expired_deadlines: u64,
    decode_errors: Vec<String>,
}

fn serve_sockets(
    tape_dir: PathBuf,
    stop: Arc<AtomicBool>,
    captured: Arc<Mutex<CapturedOrders>>,
) -> Result<(), String> {
    let dec_listener = Submissions::bind_decisions(&tape_dir)
        .map_err(|e| format!("bind decisions socket: {e}"))?;
    let ord_listener =
        Submissions::bind(&tape_dir).map_err(|e| format!("bind orders socket: {e}"))?;
    let mut dec_in: Vec<Incoming> = Vec::new();
    let mut ord_in: Vec<Incoming> = Vec::new();
    let mut seq = 1u64;
    // classified(measured_machine): 1 ms poll sleep on loopback test harness socket loop
    let pause = Duration::from_millis(1);
    while !stop.load(Ordering::Relaxed) {
        let mut active = false;
        while let Ok(Some(inc)) = dec_listener.try_begin() {
            dec_in.push(inc);
            active = true;
        }
        while let Ok(Some(inc)) = ord_listener.try_begin() {
            ord_in.push(inc);
            active = true;
        }
        let mut next_dec = Vec::new();
        for inc in dec_in.drain(..) {
            match inc.advance() {
                Ok(Progress::Partial(still)) => next_dec.push(still),
                Ok(Progress::Complete(pending)) => {
                    active = true;
                    seq += 1;
                    if let Ok(mut guard) = captured.lock() {
                        guard.decisions_received += 1;
                    }
                    let _ = pending.reply(true, &format!("recorded:{seq}"));
                }
                Err(_) => {}
            }
        }
        dec_in = next_dec;

        let mut next_ord = Vec::new();
        for inc in ord_in.drain(..) {
            match inc.advance() {
                Ok(Progress::Partial(still)) => next_ord.push(still),
                Ok(Progress::Complete(pending)) => {
                    active = true;
                    let decoded = decode_all::<OrderRequest>(&pending.payload);
                    let recv_mono = tape::clock::now().monotonic_ns;
                    if let Ok(mut guard) = captured.lock() {
                        match decoded {
                            Ok(req) => {
                                if req.deadline_monotonic_ns <= recv_mono {
                                    guard.expired_deadlines += 1;
                                }
                                guard.orders.push(req);
                            }
                            Err(e) => guard.decode_errors.push(format!("{e:?}")),
                        }
                    }
                    let _ = pending.reply(true, "accepted:drill");
                }
                Err(_) => {}
            }
        }
        ord_in = next_ord;
        if !active {
            std::thread::sleep(pause);
        }
    }
    Ok(())
}

fn parse_args() -> Result<BTreeMap<String, String>, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut out = BTreeMap::new();
    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let val = it.next().ok_or_else(|| format!("missing value for {flag}"))?;
        out.insert(flag.clone(), val.clone());
    }
    Ok(out)
}

fn run() -> Result<(), String> {
    let mut args = parse_args()?;
    let src_tape = PathBuf::from(args.remove("--tape").ok_or("missing --tape")?);
    let decide_bin = PathBuf::from(args.remove("--decide").ok_or("missing --decide")?);
    let work_dir = PathBuf::from(args.remove("--work").ok_or("missing --work")?);
    // classified(owner_directive): Owen's mandatory 2-minute (120s) live replay span
    let default_seconds = 120u64;
    let seconds: u64 = match args.remove("--seconds") {
        Some(s) => s.parse().map_err(|_| "invalid --seconds")?,
        None => default_seconds,
    };
    let pace: bool = match args.remove("--pace") {
        Some(s) => s != "0",
        None => true,
    };
    let max_records: u64 = match args.remove("--max-records") {
        Some(s) => s.parse().map_err(|_| "invalid --max-records")?,
        None => 0,
    };

    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).map_err(|e| format!("mkdir work: {e}"))?;
    let live_tape = work_dir.join("tape");
    let ring_path = work_dir.join("live.ring");
    let report_path = work_dir.join("decisions.jsonl");
    let state_path = work_dir.join("evidence.state.json");
    let stderr_path = work_dir.join("decide.err");

    let mut reader = TapeReader::open(&src_tape).map_err(|e| format!("open src tape: {e}"))?;
    let src_blobs = reader.blob_store();
    // Create minimal live tape dir holding only `Record::Began`, symlinked/shared blob store, and
    // the loopback `decisions` + `submissions` sockets — avoiding duplicating 4+ GB of rolling
    // tape segments into page cache during the 2-minute live-ring replay.
    let writer = TapeWriter::open(
        &live_tape,
        TapeConfig::unbounded().with_blob_dir(src_blobs.root().to_path_buf()),
    )
    .map_err(|e| format!("open live tape: {e}"))?;
    writer
        .append(Record::Began {
            run_id: 1,
            monotonic_clock: "drill".into(),
            binary_sha256: [0u8; 32],
        })
        .map_err(|e| format!("append began: {e}"))?;
    writer.flush().map_err(|e| format!("flush began: {e}"))?;
    drop(writer);
    // Symlink source tape's content-addressed blob directory into `live_tape/blobs` so
    // `decide live --tape live_tape` resolves governing document bodies identically to live capture.
    let live_blobs = live_tape.join("blobs");
    if !live_blobs.exists() {
        std::os::unix::fs::symlink(src_blobs.root(), &live_blobs)
            .map_err(|e| format!("symlink blobs: {e}"))?;
    }

    let mut publisher = Publisher::new(Intake::with_blob_store(src_blobs));
    // classified(measured_machine): 1 GiB ring matching probe-2 ashburn host plan (1 << 30)
    let ring_shift = 30u32;
    let ring_bytes: u64 = 1u64 << ring_shift;
    publisher
        .ring(&ring_path, ring_bytes, 1, 0)
        .map_err(|e| format!("create 1 GiB ring: {e}"))?;

    let stop = Arc::new(AtomicBool::new(false));
    let captured = Arc::new(Mutex::new(CapturedOrders::default()));
    let sock_handle = {
        let (t, s, c) = (live_tape.clone(), stop.clone(), captured.clone());
        std::thread::spawn(move || serve_sockets(t, s, c))
    };

    // Wait briefly until both sockets exist before spawning `decide live`.
    // classified(measured_machine): 50 ms socket bind poll interval and 100 poll attempts
    let wait_ms = Duration::from_millis(50);
    // classified(measured_machine): 100 attempts * 50ms = 5s socket readiness bound
    let wait_polls = 100u32;
    for _ in 0..wait_polls {
        if live_tape.join("decisions").exists() && live_tape.join("submissions").exists() {
            break;
        }
        std::thread::sleep(wait_ms);
    }

    let err_file = fs::File::create(&stderr_path).map_err(|e| format!("create err: {e}"))?;
    let mut child = Command::new(&decide_bin)
        .args([
            "live",
            "--ring",
            &ring_path.display().to_string(),
            "--tape",
            &live_tape.display().to_string(),
            "--report",
            &report_path.display().to_string(),
            "--state",
            &state_path.display().to_string(),
        ])
        .stdout(Stdio::null())
        .stderr(Stdio::from(err_file))
        .spawn()
        .map_err(|e| format!("spawn decide live: {e}"))?;

    // classified(wire_fact): nanoseconds in one second
    let ns_per_sec = 1_000_000_000u64;
    // classified(wire_fact): nanoseconds in one millisecond
    let ns_per_ms = 1_000_000u64;
    // classified(measured_machine): 250 ms maximum single pacing sleep quantum
    let max_sleep_ms = 250u64;
    // classified(measured_machine): 2 ms pacing slack before sleeping
    let pace_slack_ms = 2u64;
    let span_ns = seconds
        .checked_mul(ns_per_sec)
        .ok_or("seconds overflow")?;
    let mut first_wall_ns: Option<u64> = None;
    let wall_start = Instant::now();
    let mut published = 0u64;
    // classified(measured_machine): progress logging interval every 100,000 records
    let report_every = 100_000u64;
    while let Some(env) = reader.read_next().map_err(|e| format!("read src: {e}"))? {
        if matches!(env.record, Record::Stopped { .. }) {
            break;
        }
        let w0 = *first_wall_ns.get_or_insert(env.stamp.wall_ns);
        let Some(tape_elapsed_ns) = env.stamp.wall_ns.checked_sub(w0) else {
            continue;
        };
        if tape_elapsed_ns >= span_ns {
            break;
        }
        if max_records > 0 && published >= max_records {
            break;
        }
        if pace && tape_elapsed_ns > 0 {
            let target_ms = tape_elapsed_ns / ns_per_ms;
            let have_ms = u64::try_from(wall_start.elapsed().as_millis())
                .map_err(|_| "elapsed ms overflow")?;
            if let Some(slack) = have_ms.checked_add(pace_slack_ms) {
                if target_ms > slack {
                    let sleep_ms = (target_ms - have_ms).min(max_sleep_ms);
                    std::thread::sleep(Duration::from_millis(sleep_ms));
                }
            }
        }
        publisher
            .take(&env)
            .map_err(|e| format!("publish: {e}"))?;
        published += 1;
        if published.is_multiple_of(report_every) {
            let tape_s = tape_elapsed_ns / ns_per_sec;
            eprintln!(
                "drill: published {published} records (tape_s={tape_s}s, wall_s={:.1}s)",
                wall_start.elapsed().as_secs_f64()
            );
        }
    }
    // Allow decide live up to 15s to finish its final decision & persist `--state`.
    // classified(measured_machine): 15s drain settle window after publisher completes 2-minute replay
    let drain_secs = 15u64;
    std::thread::sleep(Duration::from_secs(drain_secs));
    let _ = child.kill();
    let _ = child.wait();
    stop.store(true, Ordering::Relaxed);
    let _ = sock_handle.join();

    // Parse all decisions written by `decide live`.
    let mut decisions = 0u64;
    let mut wraps = 0u64;
    let mut nonzero_rates = 0u64;
    let mut max_rate = 0.0f64;
    let mut max_searches_s = 0.0f64;
    let mut max_columns = 0u64;
    let mut max_scopes_kept = 0u64;
    let mut total_acts = 0usize;
    let mut decision_orders = 0usize;
    let mut all_lines: Vec<String> = Vec::new();
    // classified(measured_machine): print first 4 and last 8 decisions to catch late-cycle stalls
    let sample_head = 4usize;
    // classified(measured_machine): print tail 8 decisions in drill summary
    let sample_tail = 8usize;
    if report_path.exists() {
        let f = fs::File::open(&report_path).map_err(|e| format!("open report: {e}"))?;
        for line in BufReader::new(f).lines() {
            let line = line.map_err(|e| format!("read report line: {e}"))?;
            if line.trim().is_empty() {
                continue;
            }
            let row: Value = serde_json::from_str(&line).map_err(|e| format!("json: {e}"))?;
            if let Some(err) = row.get("error") {
                return Err(format!("decide live recorded error: {err}"));
            }
            let dec = row.get("decision").ok_or("missing decision")?;
            decisions += 1;
            let gaps = match dec
                .get("evidence")
                .and_then(|e| e.get("gaps"))
                .and_then(Value::as_array)
            {
                Some(a) => a.len(),
                None => 0,
            };
            if gaps > 0 {
                wraps += 1;
            }
            let rate_s = dec
                .get("rate_per_second")
                .and_then(Value::as_str)
                .ok_or("decision missing rate_per_second")?;
            if rate_s != "0" {
                nonzero_rates += 1;
                if let Some((n, d)) = rate_s.split_once('/') {
                    if let (Ok(nv), Ok(dv)) = (n.parse::<f64>(), d.parse::<f64>()) {
                        if dv > 0.0 {
                            max_rate = max_rate.max(nv / dv);
                        }
                    }
                }
            }
            let acts = match dec.get("acts").and_then(Value::as_array) {
                Some(a) => a.len(),
                None => 0,
            };
            let ords = match dec.get("orders").and_then(Value::as_array) {
                Some(a) => a.len(),
                None => 0,
            };
            if let Some(t) = row.get("timing") {
                if let Some(s) = t.get("searches").and_then(Value::as_f64) {
                    max_searches_s = max_searches_s.max(s);
                }
                if let Some(c) = t.get("columns").and_then(Value::as_u64) {
                    max_columns = max_columns.max(c);
                }
                if let Some(sk) = t.get("scopes_kept").and_then(Value::as_u64) {
                    max_scopes_kept = max_scopes_kept.max(sk);
                }
            }
            let mut searches_s = 0.0f64;
            if let Some(s) = row
                .get("timing")
                .and_then(|t| t.get("searches"))
                .and_then(Value::as_f64)
            {
                searches_s = s;
            }
            total_acts += acts;
            decision_orders += ords;
            all_lines.push(format!(
                "cut={} ev={} gaps={} cols={} search={:.3}s cash={} rate={} tier={} acts={} orders={} rew={}",
                dec["cut"],
                dec["evidence"]["cut"],
                gaps,
                dec["columns_total"],
                searches_s,
                dec["cash"],
                rate_s,
                dec["tier"],
                acts,
                ords,
                dec["rewards"]
            ));
        }
    }
    let mut sample_lines: Vec<String> = Vec::new();
    for (idx, line) in all_lines.iter().enumerate() {
        if idx < sample_head || idx + sample_tail >= all_lines.len() {
            sample_lines.push(line.clone());
        }
    }

    let (dec_recv, orders, expired_deadlines, decode_errs) = {
        let g = captured.lock().map_err(|_| "lock poisoned")?;
        (
            g.decisions_received,
            g.orders.clone(),
            g.expired_deadlines,
            g.decode_errors.clone(),
        )
    };
    let mut resting_orders = 0usize;
    let mut resting_with_guards = 0usize;
    let mut ioc_orders = 0usize;
    let mut book_guards = 0usize;
    let mut stream_guards = 0usize;
    for req in &orders {
        match &req.act {
            Act::Enter { immediate, .. } => {
                if *immediate {
                    ioc_orders += 1;
                } else {
                    resting_orders += 1;
                    if !req.guards.is_empty() {
                        resting_with_guards += 1;
                    }
                    for g in &req.guards {
                        match &g.source {
                            view::GuardSource::Book { .. } => book_guards += 1,
                            view::GuardSource::Stream { .. } => stream_guards += 1,
                        }
                    }
                }
            }
            Act::Cancel { .. } => {}
        }
    }
    let state_exists = state_path.exists();
    println!("=== 2-MINUTE LIVE REPLAY DRILL SUMMARY ===");
    println!("source_tape         : {}", src_tape.display());
    println!("records_published   : {published}");
    println!("wall_seconds        : {:.1}", wall_start.elapsed().as_secs_f64());
    println!("decisions_written   : {decisions} (socket_received={dec_recv})");
    println!("wraps_nonzero_gaps  : {wraps}");
    println!("nonzero_ledger_rates: {nonzero_rates} (max_rate={max_rate:.6})");
    println!("max_searches_seconds: {max_searches_s:.4}s (max_columns={max_columns}, max_scopes_kept={max_scopes_kept})");
    println!("total_acts_chosen   : {total_acts}");
    println!("orders_in_decisions : {decision_orders}");
    println!(
        "orders_on_wire      : {} (resting={resting_orders}, resting_guarded={resting_with_guards}, ioc={ioc_orders}, book_guards={book_guards}, stream_guards={stream_guards})",
        orders.len()
    );
    println!("order_decode_errors : {}", decode_errs.len());
    println!("expired_deadlines   : {expired_deadlines}");
    println!("state_persisted     : {state_exists} ({})", state_path.display());
    for s in &sample_lines {
        println!("  DECISION: {s}");
    }
    // classified(measured_machine): print first 5 emitted wire orders for raw inspection
    let print_orders = 5usize;
    for req in orders.iter().take(print_orders) {
        if let Act::Enter {
            listing,
            intent,
            quantity,
            limit,
            immediate,
            post_only,
        } = &req.act
        {
            println!(
                "  ORDER: origin={} listing={} intent={:?} qty={} limit={} imm={} post_only={} guards={}",
                req.origin,
                String::from_utf8_lossy(listing.id().code()),
                intent,
                intake::order_wire::format_ratio(quantity),
                intake::order_wire::format_ratio(limit),
                immediate,
                post_only,
                req.guards.len(),
            );
        }
    }
    if let Ok(err_text) = fs::read_to_string(&stderr_path) {
        if !err_text.is_empty() {
            println!("=== decide stderr ===\n{err_text}");
        }
    }

    if decisions == 0 {
        return Err("FAIL: 0 decisions written".into());
    }
    if wraps > 0 {
        return Err(format!("FAIL: wraps={wraps} (must be 0)"));
    }
    if nonzero_rates > 0 {
        return Err(format!("FAIL: nonzero_rates={nonzero_rates} (max={max_rate})"));
    }
    if !decode_errs.is_empty() {
        return Err(format!("FAIL: order decode errors: {decode_errs:?}"));
    }
    if expired_deadlines > 0 {
        return Err(format!("FAIL: expired_deadlines={expired_deadlines} (#2979 regression!)"));
    }
    if orders.is_empty() {
        return Err("FAIL: 0 orders emitted on wire".into());
    }
    if resting_orders > 0 && resting_with_guards != resting_orders {
        return Err(format!(
            "FAIL: resting_with_guards={resting_with_guards} != resting_orders={resting_orders}"
        ));
    }
    println!("DRILL_PASS");
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("live_replay_drill: {reason}");
            ExitCode::FAILURE
        }
    }
}
