//! Desk CLI: read-only inspection, live tape following, account tie-out, rulebook compilation,
//! and shadow whole-view decision valuation (`decide`).
//!
//! ```text
//! desk count TAPE
//! desk follow TAPE
//! desk books TAPE
//! desk reconcile TAPE
//! desk rulebooks TAPE
//! desk streams TAPE
//! desk decide TAPE --live [--persist-economic [--dispatch]]
//! desk decide TAPE [--economic-output PATH] [--persist-economic [--dispatch]] [--policy-output PATH]
//! desk decide TAPE --shadow-issue SEQ [--shadow-output PATH]
//! desk shadow TAPE --live [--economic-output NEW_PRIVATE_COMPARISONS]
//! desk shadow TAPE [--persist-economic] [--shadow-output DIRECTORY]
//! desk verify-shadow TAPE --shadow-output DIRECTORY
//! desk execution TAPE --as-of-cut N --policy-output PRIVATE [--archive PATH] [--blob-dir PATH]
//! desk verify-economic TAPE [--archive PATH]
//! desk verify-admission TAPE [--blob-dir PATH] [--archive PATH]
//! desk execution TAPE [--out PRIVATE_RECEIPT] [--archive PATH] [--blob-dir PATH]
//! ```

use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::Duration;

use desk::decide::{
    decide_view, format_scope_line, DecideConfig, DecisionSummary, ScopeStatus, ShadowAssessment,
};
use desk::Desk;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use proposer::q_to_ratio_string;
use reading::corpus::Corpus;
use reading::rules::Compiled;

const USAGE: &str = "usage: desk <count|follow|books|reconcile|rulebooks|streams|decide|shadow|verify-shadow|verify-economic|verify-admission|execution|compact|compact-retention|bench-compact|export-public> TAPE [--live] [--out PATH] [--as-of-cut N] [--max-scopes N] [--max-records N] [--max-rolling N] [--min-wall-ns NS] [--from-last-began] [--keeper-only] [--segments N] [--level N] [--economic-output PATH] [--persist-economic [--dispatch]] [--policy-output PATH] [--shadow-issue SEQ] [--shadow-output PATH] [--archive PATH] [--blob-dir PATH]";

fn print_economic(decision: &desk::economic::EconomicDecision) -> Result<(), String> {
    let stdout = std::io::stdout();
    let mut output = stdout.lock();
    output.write_all(b"ECONOMIC ").map_err(|e| e.to_string())?;
    desk::persistence::write_canonical_payload(decision, &mut output)?;
    output.write_all(b"\n").map_err(|e| e.to_string())
}

fn print_assessed(assessment: &ShadowAssessment, summary: &DecisionSummary) -> Result<(), String> {
    let stdout = std::io::stdout();
    let mut output = stdout.lock();
    output.write_all(b"ASSESSED ").map_err(|e| e.to_string())?;
    desk::persistence::write_assessed_payload(assessment, summary, &mut output)?;
    output.write_all(b"\n").map_err(|e| e.to_string())
}

fn read_shadow_assessment(
    tape_dir: &Path,
    blob_dir: Option<&Path>,
    issue_seq: u64,
) -> Result<ShadowAssessment, String> {
    let mut journal =
        desk::settlement::journal::Journal::audit(tape_dir, blob_dir.map(Path::to_path_buf))?;
    while journal.desk().view().cut_u64() <= issue_seq {
        journal
            .step()?
            .ok_or_else(|| format!("evidence ends before issue {issue_seq}"))?;
    }
    let index = journal
        .entries()
        .binary_search_by_key(&issue_seq, |entry| entry.issue.seq)
        .map_err(|_| format!("record {issue_seq} is not a distinct issued law"))?;
    desk::shadow::assessment_at(&journal, index)
}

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

fn decision_journal(
    tape: &Path,
    archive: Option<&Path>,
    blobs: Option<&Path>,
) -> Result<Box<desk::execution::ExecutionJournal>, String> {
    desk::execution::ExecutionJournal::open(tape, archive, blobs).map(Box::new)
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let cmd = args.next().ok_or_else(|| USAGE.to_owned())?;
    let tape_arg = args.next().ok_or_else(|| USAGE.to_owned())?;
    let mut max_scopes: Option<usize> = None;
    let mut max_records: Option<u64> = None;
    let mut max_rolling: Option<u64> = None;
    let mut min_wall_ns: Option<u64> = None;
    let mut segments_arg: Option<usize> = None;
    let mut level_arg: i32 = tape::segment::ZSTD_LEVEL_COMPACT;
    let mut economic_output: Option<String> = None;
    let mut shadow_issue: Option<u64> = None;
    let mut shadow_output: Option<String> = None;
    let mut persist_economic = false;
    let mut dispatch = false;
    let mut live = false;
    let mut policy_output = None;
    let mut as_of_cut = None;
    let mut keeper_only = false;
    let mut from_last_began = false;
    let mut out_dir: Option<PathBuf> = None;
    let mut archive: Option<String> = None;
    let mut blob_dir: Option<PathBuf> = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--persist-economic" => persist_economic = true,
            "--dispatch" => dispatch = true,
            "--live" => live = true,
            "--policy-output" => {
                if policy_output.replace(args.next().ok_or("missing policy output path")?).is_some() {
                    return Err("repeated --policy-output".into());
                }
            }
            "--as-of-cut" => {
                let cut = args.next().ok_or("missing exclusive cut")?.parse::<u64>()
                    .map_err(|_| "invalid exclusive cut")?;
                if cmd != "execution" || cut == 0 || as_of_cut.replace(cut).is_some() {
                    return Err("--as-of-cut requires one positive execution prefix".into());
                }
            }
            "--keeper-only" => keeper_only = true,
            "--from-last-began" => from_last_began = true,
            "--out" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--out requires a directory path".to_owned())?;
                out_dir = Some(PathBuf::from(raw));
            }
            "--shadow-issue" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--shadow-issue requires a sequence".to_owned())?;
                shadow_issue = Some(
                    raw.parse::<u64>()
                        .map_err(|e| format!("invalid --shadow-issue {raw:?}: {e}"))?,
                );
            }
            "--shadow-output" => {
                shadow_output = Some(
                    args.next()
                        .ok_or_else(|| "--shadow-output requires a path".to_owned())?,
                );
            }
            "--archive" => {
                archive = Some(
                    args.next()
                        .ok_or_else(|| "--archive requires a path".to_owned())?,
                );
            }
            "--economic-output" => {
                economic_output = Some(
                    args.next()
                        .ok_or_else(|| "--economic-output requires a path".to_owned())?,
                );
            }
            "--max-scopes" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "--max-scopes requires an integer argument".to_owned())?;
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|err| format!("invalid --max-scopes {raw:?}: {err}"))?;
                max_scopes = Some(parsed);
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
    if (dispatch || (policy_output.is_some() && cmd != "execution"))
        && (cmd != "decide" || shadow_issue.is_some())
    {
        return Err("policy output and dispatch require the full current decision".into());
    }
    if dispatch
        && (!persist_economic
            || archive.is_some()
            || from_last_began
            || min_wall_ns.is_some()
            || max_scopes.is_some())
    {
        return Err(
            "dispatch requires explicit durable current unfiltered decide --persist-economic"
                .into(),
        );
    }

    if live {
        if !matches!(cmd.as_str(), "decide" | "shadow")
            || max_records.is_some()
            || max_rolling.is_some()
            || max_scopes.is_some()
            || shadow_issue.is_some()
            || min_wall_ns.is_some()
            || keeper_only
            || from_last_began
            || (cmd != "shadow" && economic_output.is_some())
            || policy_output.is_some()
            || shadow_output.is_some()
            || out_dir.is_some()
            || segments_arg.is_some()
        {
            return Err("--live requires a full current decision stream".into());
        }
        if cmd == "shadow" {
            if persist_economic || dispatch {
                return Err("public revision feed is read-only".into());
            }
            let mut replay = desk::shadow::ShadowReplay::live(
                tape_dir,
                archive.as_deref().map(Path::new),
                blob_dir.as_deref(),
            )?;
            let mut stdout = std::io::stdout().lock();
            // The alert stream contains only public evidence. Comparing
            // portfolios consumes keeper data: never send it to stdout.
            let mut comparisons = economic_output.as_ref().map(|path| {
                use std::os::unix::fs::OpenOptionsExt;
                std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)
            }).transpose().map_err(|e| format!("create private portfolio stream: {e}"))?;
            let mut bootstrap = true;
            loop {
                replay.valuation()?.write_corrections(&mut stdout, bootstrap)?;
                if let Some(sink) = &mut comparisons {
                    replay.write_portfolios(sink, bootstrap)?;
                }
                bootstrap = false;
                replay.receive_live()?;
            }
        }
        return desk::execution::live::serve(
            tape_dir,
            archive.as_deref().map(Path::new),
            blob_dir.as_deref(),
            persist_economic,
            dispatch,
        );
    }
    if cmd == "verify-admission" {
        if max_records.is_some()
            || max_rolling.is_some()
            || persist_economic
            || keeper_only
            || from_last_began
            || economic_output.is_some()
            || shadow_output.is_some()
            || shadow_issue.is_some()
            || out_dir.is_some()
            || min_wall_ns.is_some()
            || segments_arg.is_some()
        {
            return Err("verify-admission requires a complete, read-only evidence prefix".into());
        }
        return desk::execution::worker::serve(
            tape_dir,
            archive.as_deref().map(Path::new),
            blob_dir.as_deref(),
        );
    }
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

    if cmd == "execution" {
        if max_scopes.is_some()
            || segments_arg.is_some()
            || as_of_cut.is_some() != policy_output.is_some()
            || max_records.is_some()
            || max_rolling.is_some()
            || keeper_only
            || persist_economic
            || from_last_began
            || min_wall_ns.is_some()
            || shadow_issue.is_some()
            || economic_output.is_some()
            || shadow_output.is_some()
        {
            return Err("execution needs the complete original prefix and is read-only".into());
        }
        let mut journal = desk::execution::ExecutionJournal::open(
            tape_dir,
            archive.as_deref().map(Path::new),
            blob_dir.as_deref(),
        )?;
        if let (Some(cut), Some(path)) = (as_of_cut, policy_output) {
            journal.publish_policy(cut, Path::new(&path))
                .map_err(|_| format!("private policy replay failed at exclusive cut {cut}"))?;
        } else {
            journal.catch_up()?;
        }
        println!("{}", journal.publish(out_dir.as_deref())?);
        return Ok(());
    }
    if cmd == "verify-economic" {
        let report = desk::persistence::verify_tape_with_blob_dir(
            tape_dir,
            archive.as_deref().map(Path::new),
            blob_dir.as_deref(),
        )?;
        println!("{}", report.to_json());
        if report.decisions == 0 {
            return Err("tape contains no economic decisions to verify".to_owned());
        }
        return Ok(());
    }
    let verify_shadow = cmd == "verify-shadow";
    if (cmd == "decide" || cmd == "shadow" || verify_shadow)
        && (max_rolling.is_some() || max_records.is_some())
    {
        return Err("economic decisions require the complete available tape prefix; record limits apply only to inspection".to_owned());
    }
    if keeper_only && cmd != "reconcile" {
        return Err("--keeper-only is strictly a bounded-RAM keeper reconciliation inspection mode and is forbidden on decisions".to_owned());
    }
    if keeper_only && max_rolling.is_none() && archive.is_none() {
        max_rolling = Some(0);
    }
    if shadow_issue.is_some() && cmd != "decide" {
        return Err("--shadow-issue requires the decide command".into());
    }
    if shadow_output.is_some() && shadow_issue.is_none() && cmd != "shadow" && !verify_shadow {
        return Err("--shadow-output requires --shadow-issue or a shadow replay command".into());
    }
    if verify_shadow && (shadow_output.is_none() || persist_economic || economic_output.is_some()) {
        return Err("verify-shadow requires --shadow-output DIRECTORY and is read-only".into());
    }
    if archive.is_some() && max_rolling.is_some() {
        return Err("verified archive replay uses the complete exact view".to_owned());
    }

    if cmd == "shadow" || verify_shadow {
        let mut comparisons = desk::shadow::IssuedComparisons::default();
        let mut replay = desk::shadow::ShadowReplay::open(
            tape_dir,
            archive.as_deref().map(Path::new),
            blob_dir.as_deref(),
        )?
        .with_valuation()?;
        loop {
            if let Some(cut) = replay.poll()? {
                if verify_shadow {
                    let dir = shadow_output
                        .as_deref()
                        .ok_or("missing comparison directory")?;
                    let report = comparisons.through(&cut, Path::new(dir), true)?;
                    println!(
                        "paired={} refused={} duplicates={}",
                        report.paired, report.refused, report.duplicates
                    );
                    if report.paired == 0 {
                        return Err("no successfully paired shadow decisions".into());
                    }
                    return Ok(());
                }
                let decision = cut.decision();
                if let Some(path) = &economic_output {
                    let file = std::fs::File::create(path)
                        .map_err(|e| format!("create economic decision: {e}"))?;
                    let mut writer = std::io::BufWriter::new(file);
                    decision.write_json(&mut writer)?;
                    std::io::Write::flush(&mut writer)
                        .map_err(|e| format!("write economic decision: {e}"))?;
                }
                print_economic(decision)?;
                if let Some(marks) = &cut.marks {
                    eprintln!("conditional order marks={} positive={} no_graph={} no_observation={} excluded={:?}",
                        marks.conditional.len(),marks.conditional.iter().filter(|i|i.after_debit.is_positive()).count(),marks.no_graph,marks.no_observation,marks.excluded);
                }
                if persist_economic {
                    let seq = desk::persistence::persist_live_with_blob_store(
                        tape_dir,
                        &cut.blob_store(),
                        cut.view(),
                        decision,
                    )?;
                    println!("economic_record_seq={}", seq.0);
                }
                if let Some(dir) = &shadow_output {
                    let report = comparisons.through(&cut, Path::new(dir), false)?;
                    println!(
                        "paired={} refused={} duplicates={}",
                        report.paired, report.refused, report.duplicates
                    );
                }
            } else if verify_shadow {
                return Err("no evidence to verify".into());
            }
            thread::sleep(Duration::from_millis(10));
        }
    }

    let mut desk = if let Some(path) = archive.as_deref() {
        Desk::open_view_only_with_archive(tape_dir, Path::new(path)).map_err(|e| e.to_string())?
    } else if let Some(limit) = max_rolling {
        Desk::open_view_only_with_rolling_limit(tape_dir, limit)
            .map_err(|err| format!("open desk: {err}"))?
    } else {
        Desk::open_view_only(tape_dir).map_err(|err| format!("open desk: {err}"))?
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
                "records={} events={} stepped={} decode_errors={} streams_answered={}/{} listings={} books={} top_quotes={} stream_ticks={} accounts={} positions={} open_rfqs={} sources={} gaps_total={} (parent={} source={} body={} history={} conflicts={})",
                c.records,
                c.events,
                c.stepped,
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
        "rulebooks" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            let blobs = desk.blob_store();
            let corpus =
                Corpus::from_view_with_loader(desk.view(), |digest| blobs.get_verified(digest))?;
            let compiled = Compiled::at(desk.view(), &corpus);
            println!(
                "declarations={} shared_values={} supplied_documents={}",
                compiled.declarations,
                compiled.shared_values.len(),
                compiled.supplied_documents.len()
            );
        }
        "decide" => {
            let assessment = shadow_issue
                .map(|seq| read_shadow_assessment(tape_dir, blob_dir.as_deref(), seq))
                .transpose()?;
            let mut journal = decision_journal(
                tape_dir,
                archive.as_deref().map(Path::new),
                blob_dir.as_deref(),
            )?;
            let selection = if assessment.is_none() {
                journal.catch_up()?;
                Some(journal.select()?)
            } else {
                None
            };
            // Commit and submit a funded program before any whole-universe
            // diagnostic re-solve, file output or potentially blocked stdout.
            if dispatch {
                let (choice, rows) = selection.ok_or("dispatch without current policy")?;
                let result = desk::execution::live::commit(
                    &mut journal,
                    tape_dir,
                    choice.as_ref(),
                    true,
                    true,
                )?;
                if let Some(path) = &policy_output {
                    let file = std::fs::OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(path)
                        .map_err(|e| e.to_string())?;
                    serde_json::to_writer(&file, &rows).map_err(|e| e.to_string())?;
                }
                if let Some(d) = choice {
                    if let Some(path) = &economic_output {
                        d.write_json(&mut std::fs::File::create(path).map_err(|e| e.to_string())?)?;
                    }
                    print_economic(&d)?;
                }
                println!("DISPATCH {result}");
                return Ok(());
            }
            let selected = match &assessment {
                Some(a) => a.desk(),
                None => journal.desk(),
            };
            let blobs = selected.blob_store();
            let corpus = Corpus::from_view_with_loader(selected.view(), |digest| {
                blobs.get_verified(digest)
            })?;
            let config = DecideConfig {
                max_scopes,
                ..DecideConfig::default()
            };
            let mut summary = decide_view(selected.view(), &corpus, assessment.as_ref(), &config);
            if let Some((active, comparisons)) = selection {
                if let Some(d) = active {
                    summary.economic = Some(d);
                }
                if let Some(path) = &policy_output {
                    let file = std::fs::OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(path)
                        .map_err(|e| e.to_string())?;
                    serde_json::to_writer(&file, &comparisons).map_err(|e| e.to_string())?;
                    file.sync_all().map_err(|e| e.to_string())?;
                }
                println!(
                    "policy_cut={} evaluated_issues={} admitted={}",
                    summary.cut,
                    comparisons
                        .iter()
                        .filter(|v| v.get("issue").is_some())
                        .count(),
                    summary.economic.as_ref().is_some_and(|d| d.admitted)
                );
            }
            if let Some(decision) = &summary.economic {
                if let Some(path) = &economic_output {
                    let file = std::fs::File::create(path)
                        .map_err(|e| format!("create economic decision: {e}"))?;
                    let mut writer = std::io::BufWriter::new(file);
                    decision.write_json(&mut writer)?;
                    std::io::Write::flush(&mut writer)
                        .map_err(|e| format!("write economic decision: {e}"))?;
                }
                match &assessment {
                    Some(assessment) => {
                        print_assessed(assessment, &summary)?;
                        if let Some(path) = &shadow_output {
                            let file = std::fs::File::create(path)
                                .map_err(|e| format!("create assessed decision: {e}"))?;
                            let mut writer = std::io::BufWriter::new(file);
                            desk::persistence::write_assessed_payload(
                                assessment,
                                &summary,
                                &mut writer,
                            )?;
                            writer.flush().map_err(|e| e.to_string())?;
                        }
                    }
                    None => print_economic(decision)?,
                }
                if persist_economic {
                    let seq = desk::persistence::persist_live_with_blob_store(
                        tape_dir,
                        &blobs,
                        selected.view(),
                        decision,
                    )?;
                    println!("economic_record_seq={}", seq.0);
                }
            }
            let unpriced: usize = summary.unpriced_by_reason.values().sum();
            println!(
                "cut={} active_full_books={} scopes={} certified={} dead={} open_gaps={} refuted={} rejected={} unpriced={} ranked_moves={} elapsed_us={}",
                summary.cut,
                summary.active_full_books,
                summary.scopes_evaluated,
                summary.certified_surplus,
                summary.provably_dead,
                summary.open_gaps,
                summary.refuted,
                summary.rejected,
                unpriced,
                summary.ranked_moves.len(),
                summary.total_elapsed_us
            );
            for (reason, books) in &summary.unpriced_by_reason {
                println!("  UNPRICED reason={reason} books={books}");
            }
            for dec in &summary.decisions {
                if !matches!(dec.status, ScopeStatus::ProvablyDead { .. }) {
                    println!("  {}", format_scope_line(dec));
                }
            }
            for dec in summary
                .decisions
                .iter()
                .filter(|d| matches!(d.status, ScopeStatus::ProvablyDead { .. }))
                .take(15)
            {
                println!("  {}", format_scope_line(dec));
            }
            for mv in summary.ranked_moves.iter().take(10) {
                println!(
                    "  RANKED scope={} net_gain={} rate_per_sec={}",
                    mv.scope_id,
                    q_to_ratio_string(&mv.net_gain),
                    q_to_ratio_string(&mv.net_gain_per_sec)
                );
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
