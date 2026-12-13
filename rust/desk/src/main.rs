//! Desk CLI: read-only inspection of a tape, live following, account tie-out and tape upkeep.
//!
//! ```text
//! desk count TAPE
//! desk follow TAPE
//! desk books TAPE
//! desk reconcile TAPE
//! desk streams TAPE
//! desk export-public TAPE --out PATH
//! desk compact TAPE | compact-retention TAPE | bench-compact TAPE
//! ```

use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::Duration;

use desk::Desk;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Sign, Q};
use exact::opt::Opt;

const USAGE: &str = "usage: desk <count|follow|books|reconcile|streams|compact|compact-retention|bench-compact|export-public> TAPE [--out PATH] [--max-records N] [--max-rolling N] [--min-wall-ns NS] [--from-last-began] [--keeper-only] [--segments N] [--level N] [--archive PATH] [--blob-dir PATH]";

fn format_mag(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii")
}

fn format_q(val: &Q) -> String {
    match val {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            format!(
                "{prefix}{}/{}",
                format_mag(size.numer().as_mag()),
                format_mag(size.denom().as_mag())
            )
        }
    }
}

fn format_opt_q(val: Option<&Q>) -> String {
    match val {
        Some(q) => format_q(q),
        None => "none".to_owned(),
    }
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let cmd = args.next().ok_or_else(|| USAGE.to_owned())?;
    let tape_arg = args.next().ok_or_else(|| USAGE.to_owned())?;
    let mut max_records: Option<u64> = None;
    let mut max_rolling: Option<u64> = None;
    let mut min_wall_ns: Option<u64> = None;
    let mut segments_arg: Option<usize> = None;
    let mut level_arg: i32 = tape::segment::ZSTD_LEVEL_COMPACT;
    let mut keeper_only = false;
    let mut from_last_began = false;
    let mut out_dir: Option<PathBuf> = None;
    let mut archive: Option<String> = None;
    let mut blob_dir: Option<PathBuf> = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--keeper-only" => keeper_only = true,
            "--from-last-began" => from_last_began = true,
            "--out" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--out requires a directory path".to_owned())?;
                out_dir = Some(PathBuf::from(raw));
            }
            "--archive" => {
                archive = Some(
                    args.next()
                        .ok_or_else(|| "--archive requires a path".to_owned())?,
                );
            }
            "--max-records" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--max-records requires an integer argument".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|err| format!("invalid --max-records {raw:?}: {err}"))?;
                max_records = Some(parsed);
            }
            "--max-rolling" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--max-rolling requires an integer argument".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|err| format!("invalid --max-rolling {raw:?}: {err}"))?;
                max_rolling = Some(parsed);
            }
            "--min-wall-ns" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--min-wall-ns requires an integer argument".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|err| format!("invalid --min-wall-ns {raw:?}: {err}"))?;
                min_wall_ns = Some(parsed);
            }
            "--segments" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--segments requires an integer argument".to_owned())?;
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|err| format!("invalid --segments {raw:?}: {err}"))?;
                segments_arg = Some(parsed);
            }
            "--level" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--level requires an integer argument".to_owned())?;
                let parsed = raw
                    .parse::<i32>()
                    .map_err(|err| format!("invalid --level {raw:?}: {err}"))?;
                level_arg = parsed;
            }
            "--blob-dir" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--blob-dir requires a path argument".to_owned())?;
                blob_dir = Some(PathBuf::from(raw));
            }
            other => return Err(format!("unrecognized flag {other:?}; {USAGE}")),
        }
    }
    let tape_dir = Path::new(&tape_arg);
    if cmd == "export-public" {
        let dst = out_dir.ok_or_else(|| "export-public requires --out PATH".to_owned())?;
        let sum = desk::export_public_tape(
            tape_dir,
            &dst,
            segments_arg,
            max_records,
            min_wall_ns,
            from_last_began,
        )?;
        println!(
            "source_tape_id={} exported_records={} skipped_records={} first_orig_seq={} last_orig_seq={} out={}",
            sum.source_tape_id,
            sum.exported_records,
            sum.skipped_records,
            match sum.first_orig_seq {
                Some(v) => v.to_string(),
                None => "none".to_owned(),
            },
            match sum.last_orig_seq {
                Some(v) => v.to_string(),
                None => "none".to_owned(),
            },
            dst.display()
        );
        return Ok(());
    }
    if cmd == "compact-retention" {
        let sum = tape::store::compact_retention_manifest(tape_dir)
            .map_err(|err| format!("compact-retention {}: {err}", tape_dir.display()))?;
        println!(
            "orig_bytes={} compact_bytes={} records_before={} records_after={}",
            sum.orig_bytes, sum.compact_bytes, sum.records_before, sum.records_after
        );
        return Ok(());
    }
    if cmd == "compact" {
        let sum = tape::store::compact_tape_dir(tape_dir, level_arg)
            .map_err(|err| format!("compact {}: {err}", tape_dir.display()))?;
        println!(
            "compacted={} already_columnar={} records={} orig_bytes={} compact_bytes={}",
            sum.segments_compacted,
            sum.segments_already_columnar,
            sum.total_records,
            sum.orig_bytes,
            sum.compact_bytes
        );
        return Ok(());
    }
    if cmd == "bench-compact" {
        let segs = tape::store::list_segments(tape_dir)
            .map_err(|err| format!("list segments {}: {err}", tape_dir.display()))?;
        // Skip the very last (possibly open) segment when > 1 segment exists.
        let closed_count = if segs.len() > 1 {
            segs.len() - 1
        } else {
            segs.len()
        };
        let take_n = match segments_arg {
            Some(n) => n.min(closed_count),
            None => 15usize.min(closed_count),
        };
        let start = closed_count - take_n;
        let paths: Vec<PathBuf> = segs[start..closed_count]
            .iter()
            .map(|(_, p)| p.clone())
            .collect();
        let res = tape::segment::benchmark_columnar_segments(&paths, level_arg)
            .map_err(|err| format!("bench-compact {}: {err}", tape_dir.display()))?;
        println!(
            "segments={} records={} span_ms={} raw_bytes={} cur_zst_bytes={} columnar_zst_bytes={} load_ms={} encode_ms={} decode_verify_ms={} t2={} t5={} t4={} t16={} t17_matched={} t17_full={} raw_grouped={} mkts={} creators={} strs={} groups={}",
            res.segments_read,
            res.total_records,
            res.span_ns / 1_000_000,
            res.raw_envelope_bytes,
            res.current_disk_bytes,
            res.columnar_zst_bytes,
            res.load_ms,
            res.encode_ms,
            res.decode_verify_ms,
            res.stats.kalshi_t2_frames,
            res.stats.kalshi_t5_frames,
            res.stats.kalshi_t4_frames,
            res.stats.kalshi_t16_frames,
            res.stats.kalshi_t17_matched_frames,
            res.stats.kalshi_t17_full_frames,
            res.stats.raw_grouped_frames,
            res.stats.unique_markets,
            res.stats.unique_creators,
            res.stats.unique_strings,
            res.stats.raw_groups
        );
        return Ok(());
    }

    let mut desk = if let Some(path) = archive.as_deref() {
        Desk::open_with_archive(tape_dir, Path::new(path)).map_err(|e| e.to_string())?
    } else if let Some(limit) = max_rolling {
        Desk::open_with_rolling_limit(tape_dir, limit)
            .map_err(|err| format!("open desk: {err}"))?
    } else {
        Desk::open(tape_dir).map_err(|err| format!("open desk: {err}"))?
    };
    if let Some(dir) = &blob_dir {
        desk.set_blob_dir(dir.clone());
    }

    match cmd.as_str() {
        "count" => {
            match max_records {
                Some(limit) => desk.catch_up_limit(limit).map_err(|err| err.to_string())?,
                None => desk.catch_up().map_err(|err| err.to_string())?,
            };
            let c = desk.counts();
            let gaps = desk.view().acquisition_gap_summary();
            println!(
                "records={} events={} decode_errors={} streams_answered={}/{} listings={} books={} top_quotes={} stream_ticks={} accounts={} positions={} open_rfqs={} sources={} gaps_total={} (parent={} source={} body={} history={} conflicts={})",
                c.records,
                c.events,
                c.decode_errors,
                c.streams_answered(),
                c.streams_declared(),
                desk.view().listings().len(),
                desk.view().books().len(),
                desk.view().top_quotes().len(),
                desk.view().stream_ticks().len(),
                desk.view().accounts().len(),
                desk.view().positions().len(),
                desk.view().open_rfqs().len(),
                desk.view().source_lineages().len(),
                gaps.total_acquisition_gaps(),
                gaps.parent_agreements_missing,
                gaps.governing_sources_unfetched,
                gaps.governing_bodies_missing,
                gaps.history_streams_incomplete,
                gaps.normative_conflicts,
            );
            for (origin, count) in &c.by_origin {
                println!("  origin={origin} frames={count}");
            }
            for (sid, ds, sub) in c.pending_streams() {
                println!(
                    "  PENDING_STREAM id={sid} [{}:{}] kind={} subscribed={sub}",
                    ds.origin, ds.channel, ds.kind
                );
            }
            for ((origin, channel, detail), count) in &c.decode_error_counts {
                let sample = match c.decode_error_samples.get(&(
                    origin.clone(),
                    channel.clone(),
                    detail.clone(),
                )) {
                    Some(s) => s.as_str(),
                    None => "",
                };
                println!("  ERROR x{count} [{origin}:{channel}] {detail} | sample={sample:?}");
            }
        }
        "streams" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            for ((origin, channel), count) in &desk.counts().by_channel {
                println!("{origin}\t{channel}\t{count}");
            }
        }
        "books" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            println!(
                "full_books={} top_quotes={}",
                desk.view().books().len(),
                desk.view().top_quotes().len()
            );
            for book in desk.view().books().values().take(50) {
                let code = String::from_utf8_lossy(book.listing.id().code());
                let best_bid = match book.bids.first() {
                    Some(b) => format!("{}@{}", format_q(&b.qty), format_q(&b.price)),
                    None => "none".to_owned(),
                };
                let best_ask = match book.asks.first() {
                    Some(a) => format!("{}@{}", format_q(&a.qty), format_q(&a.price)),
                    None => "none".to_owned(),
                };
                println!(
                    "  {} {} stream={} bids={}({}) asks={}({}) seq={:?}",
                    book.origin,
                    code,
                    book.stream_id,
                    book.bids.len(),
                    best_bid,
                    book.asks.len(),
                    best_ask,
                    book.last_sequence
                );
            }
        }
        "reconcile" => {
            if keeper_only {
                let (records, skipped_public) =
                    desk.catch_up_keeper_only().map_err(|err| err.to_string())?;
                println!(
                    "MODE=keeper-only (bounded-RAM keeper-history projection; omits displayed books & unowned public listings; NOT a full-market decision) cut={} records={} skipped_public={} excluded_forecasts={} decode_errors={} max_rolling={}",
                    desk.view().cut_u64(),
                    records,
                    skipped_public,
                    desk.counts().projected_forecasts,
                    desk.counts().decode_errors,
                    match max_rolling {
                        Some(v) => v.to_string(),
                        None => "all".to_owned(),
                    }
                );
            } else {
                desk.catch_up().map_err(|err| err.to_string())?;
            }
            // Do not call a skipped decode a completed tie-out. Keep payloads and
            // decoder details private, but identify each affected source and count.
            if desk.counts().decode_errors != 0 {
                let mut failures = std::collections::BTreeMap::new();
                for ((origin, channel, _), n) in &desk.counts().decode_error_counts {
                    *failures.entry((origin, channel)).or_insert(0u64) += *n;
                }
                return Err(format!(
                    "incomplete reconciliation: decode failures {failures:?}"
                ));
            }
            let mut unresolved = 0;
            for ledger in desk.view().accounts().values() {
                let asset = String::from_utf8_lossy(ledger.asset.id().code());
                let status = match ledger.reconcile() {
                    CashCheck::Unestablished { attested, postings } => {
                        unresolved += 1;
                        let att = match attested {
                            Opt::Some { value } => format_q(&value),
                            Opt::None => "none".to_owned(),
                        };
                        format!("UNESTABLISHED attested={att} postings={postings}")
                    }
                    CashCheck::Reconciled { balance, postings } => {
                        format!(
                            "RECONCILED balance={} postings={postings}",
                            format_q(&balance)
                        )
                    }
                    CashCheck::Residual {
                        computed,
                        attested,
                        residual,
                        postings,
                    } => {
                        unresolved += 1;
                        format!(
                            "RESIDUAL computed={} attested={} residual={} postings={postings}",
                            format_q(&computed),
                            format_q(&attested),
                            format_q(&residual)
                        )
                    }
                };
                println!(
                    "origin={} account={} asset={} total_cash={} available={} hold={} net_liq={} streams={}/{} fills={} orders={} conflicts={} {status} keeper={}",
                    ledger.origin,
                    ledger.account,
                    asset,
                    format_opt_q(ledger.attested_total_cash.as_ref()),
                    format_opt_q(ledger.attested_available.as_ref()),
                    format_opt_q(ledger.attested_hold.as_ref()),
                    format_opt_q(ledger.attested_net_liquidation.as_ref()),
                    ledger.completed_streams.intersection(&ledger.required_streams).count(),
                    ledger.required_streams.len(),
                    ledger.fills.len(),
                    ledger.orders.len(),
                    ledger.conflicts.len(),
                    intake::admission::keeper_receipt(desk.view(), ledger),
                );
                if !ledger.conflicts.is_empty()
                    && matches!(ledger.reconcile(), CashCheck::Reconciled { .. })
                {
                    unresolved += 1;
                }
            }
            let missing = desk.missing_cash_origins();
            if !missing.is_empty() {
                return Err(format!("incomplete reconciliation: no current-run total cash for authorized origins {missing:?}; {unresolved} unresolved observed ledgers"));
            }
            if unresolved > 0 || desk.view().accounts().is_empty() {
                return Err(format!(
                    "cash tie-out incomplete: {unresolved} unresolved of {} observed ledgers",
                    desk.view().accounts().len()
                ));
            }
        }
        "follow" => loop {
            let n = desk.catch_up().map_err(|err| err.to_string())?;
            if n > 0 {
                let c = desk.counts();
                println!(
                    "records={} events={} decode_errors={} listings={} books={} top_quotes={}",
                    c.records,
                    c.events,
                    c.decode_errors,
                    desk.view().listings().len(),
                    desk.view().books().len(),
                    desk.view().top_quotes().len()
                );
            }
            if let Some(reason) = desk.stopped_reason() {
                println!("stopped reason={reason}");
                break;
            }
            thread::sleep(Duration::from_millis(250));
        },
        other => return Err(format!("unknown command {other:?}; {USAGE}")),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("desk: {err}");
            ExitCode::FAILURE
        }
    }
}
