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
//! desk decide TAPE [--with-latent] [--max-scopes N]
//! ```

use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::Duration;

use desk::decide::{decide_view, format_scope_line, DecideConfig, ScopeStatus};
use desk::Desk;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use latent::Latent;
use proposer::q_to_ratio_string;
use reading::corpus::Corpus;
use reading::rules::Compiled;

const USAGE: &str = "usage: desk <count|follow|books|reconcile|rulebooks|streams|decide> TAPE [--with-latent] [--max-scopes N] [--max-records N] [--max-rolling N] [--blob-dir PATH]";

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
    let mut with_latent = false;
    let mut max_scopes: Option<usize> = None;
    let mut max_records: Option<u64> = None;
    let mut max_rolling: Option<u64> = None;
    let mut blob_dir: Option<PathBuf> = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--with-latent" => with_latent = true,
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

    let mut desk = if cmd == "decide" && with_latent {
        Desk::open(tape_dir, Latent::new(0)).map_err(|err| format!("open desk: {err}"))?
    } else if let Some(limit) = max_rolling {
        Desk::open_view_only_with_rolling_limit(tape_dir, limit)
            .map_err(|err| format!("open desk: {err}"))?
    } else {
        Desk::open_view_only(tape_dir).map_err(|err| format!("open desk: {err}"))?
    };
    if let Some(dir) = blob_dir {
        desk.set_blob_dir(dir);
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
                println!(
                    "  ERROR x{count} [{origin}:{channel}] {detail} | sample={sample:?}"
                );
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
            desk.catch_up().map_err(|err| err.to_string())?;
            for ledger in desk.view().accounts().values() {
                let asset = String::from_utf8_lossy(ledger.asset.id().code());
                let status = match ledger.reconcile() {
                    CashCheck::Unestablished { attested, postings } => {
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
                    } => format!(
                        "RESIDUAL computed={} attested={} residual={} postings={postings}",
                        format_q(&computed),
                        format_q(&attested),
                        format_q(&residual)
                    ),
                };
                println!(
                    "origin={} account={} asset={} total_cash={} available={} hold={} net_liq={} streams={}/{} fills={} orders={} conflicts={} {status}",
                    ledger.origin,
                    ledger.account,
                    asset,
                    format_opt_q(ledger.attested_total_cash.as_ref()),
                    format_opt_q(ledger.attested_available.as_ref()),
                    format_opt_q(ledger.attested_hold.as_ref()),
                    format_opt_q(ledger.attested_net_liquidation.as_ref()),
                    ledger.completed_streams.len(),
                    ledger.required_streams.len(),
                    ledger.fills.len(),
                    ledger.orders.len(),
                    ledger.conflicts.len()
                );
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
            desk.catch_up().map_err(|err| err.to_string())?;
            let blobs = desk.blob_store();
            let corpus =
                Corpus::from_view_with_loader(desk.view(), |digest| blobs.get_verified(digest))?;
            let config = DecideConfig {
                max_scopes,
                ..DecideConfig::default()
            };
            let latent_ctx = match (desk.latent(), desk.state()) {
                (Some(l), Some(s)) => Some((l, s)),
                _ => None,
            };
            let summary = decide_view(desk.view(), &corpus, latent_ctx, &config);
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
