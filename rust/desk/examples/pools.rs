//! `pools TAPE BLOBS runs` lists the runs of a recorded tape's permanent records.
//! `pools TAPE BLOBS from BEGAN_SEQ [END_SEQ]` says what the order gate's checks say of every
//! pool in the state a capture holds that started at that run boundary, at the end of the
//! tape or just before END_SEQ (the next run's boundary, to ask it of one run alone).
//!
//! It folds the permanent records from that boundary on (accounts, terms, governing sources
//! and custody live there), whole, reading governing bodies from the blob store BLOBS:
//! conservation and the clearing domain both rest on retained governing sources, so a fold
//! that leaves those out answers a different question. A capture on a new tape holds exactly
//! what one run delivers, which is why the question is asked of a run and not of the tape's
//! whole history.
//! It prints one JSON line per pool: the conservation
//! verdict, whether venue-reported cash net of open reserves funds a zero debit and what is
//! left, whether the venue declares an order endpoint, the account's clearing domain and
//! authenticated host, and the first receipt of that origin a decoder refused in the tape's
//! last run. A final line gives the facts that are not per pool. It sends nothing and reads
//! no key.
use std::collections::BTreeMap;
use std::path::Path;

use exact::certificate::Verdict;
use exact::funding::{Funded, FundingInvalid};
use exact::num::Q;
use intake::Fold;
use proposer::qmath::{reject_reason_name, witness_kind_name};
use serde_json::json;
use tape::blob::BlobStore;
use tape::record::Record;
use tape::store::TapeReader;

fn decimal(q: &Q) -> String {
    match intake::order_wire::format_q_decimal_ceil(q, 6) {
        Ok(text) => text,
        Err(reason) => format!("unprintable: {reason}"),
    }
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let usage = "pools TAPE BLOBS runs | pools TAPE BLOBS from BEGAN_SEQ [END_SEQ]";
    let dir = args.next().ok_or(usage)?;
    let dir = Path::new(&dir);
    let blobs = args.next().ok_or(usage)?;
    let mut reader = match (args.next().as_deref(), args.next()) {
        (Some("runs"), None) => {
            // Every run boundary, with what follows it up to the next: nothing is decoded.
            let mut reader =
                TapeReader::open_with_rolling_limit(dir, 0).map_err(|err| err.to_string())?;
            let mut run: Option<(u64, u64, u64, u64)> = None;
            let close = |run: Option<(u64, u64, u64, u64)>| {
                if let Some((began, wall_ns, records, last_wall_ns)) = run {
                    println!(
                        "{}",
                        json!({ "began": began, "wall_ns": wall_ns, "records": records,
                                "seconds": last_wall_ns.checked_sub(wall_ns).map(|ns| ns / 1_000_000_000) })
                    );
                }
            };
            while let Some(env) = reader.read_next().map_err(|err| err.to_string())? {
                if matches!(env.record, Record::Began { .. }) {
                    close(run.take());
                    run = Some((env.seq.0, env.stamp.wall_ns, 0, env.stamp.wall_ns));
                }
                if let Some((_, _, records, last)) = &mut run {
                    *records += 1;
                    if env.stamp.wall_ns > *last {
                        *last = env.stamp.wall_ns;
                    }
                }
            }
            close(run);
            return Ok(());
        }
        (Some("from"), Some(began)) => TapeReader::open_at_run_with_rolling_limit(
            dir,
            tape::record::Seq(began.parse().map_err(|_| format!("from {began:?}"))?),
            0,
        ),
        _ => return Err(usage.into()),
    }
    .map_err(|err| err.to_string())?;
    let end = match args.next() {
        Some(end) => Some(end.parse::<u64>().map_err(|_| format!("END_SEQ {end:?}"))?),
        None => None,
    };
    let mut fold = Fold::with_blob_store(BlobStore::new(blobs.into()));
    // The first refused receipt of each origin since the last run boundary, and every refusal
    // on the tape by origin and channel.
    let mut gaps = BTreeMap::<String, (u64, String, String)>::new();
    let mut refused = BTreeMap::<(String, String), u64>::new();
    let (mut records, mut runs) = (0u64, 0u64);
    while let Some(env) = reader.read_next().map_err(|err| err.to_string())? {
        if end.is_some_and(|end| env.seq.0 >= end) {
            break;
        }
        records += 1;
        if matches!(env.record, Record::Began { .. }) {
            runs += 1;
            gaps.clear();
        }
        if records % 1_000_000 == 0 {
            eprintln!("pools: {records} records, seq {}", env.seq.0);
        }
        let taken = fold.take(&env);
        if let Some(error) = taken.decode_error {
            let origin = match &env.record {
                Record::Frame { origin, .. } => origin.clone(),
                Record::Began { .. }
                | Record::Stopped { .. }
                | Record::OrderIntent { .. }
                | Record::OrderOutcome { .. }
                | Record::Word { .. }
                | Record::Forecast { .. }
                | Record::EconomicDecision { .. } => error.origin.clone(),
            };
            *refused
                .entry((origin.clone(), error.channel.clone()))
                .or_insert(0) += 1;
            gaps.entry(origin)
                .or_insert((env.seq.0, error.channel.clone(), error.detail.clone()));
        }
    }
    let view = fold.view();
    let at = view.current_utc().ok_or("the tape has no clock")?;
    for ledger in view.accounts().values() {
        let (origin, account) = (ledger.origin.as_str(), ledger.account.as_str());
        let conservation = match view.check_pool_conservation(origin, account, &ledger.asset) {
            Verdict::Established { .. } => json!("established"),
            Verdict::Refuted { kind, violation, .. } => json!({
                "refuted": witness_kind_name(kind), "violation": decimal(&violation),
            }),
            Verdict::Rejected { reason } => json!({ "rejected": reject_reason_name(reason) }),
        };
        let funded = match view.check_funded(origin, account, &ledger.asset, &Q::zero()) {
            Funded::Admits { left } => json!({ "cash_net_of_reserves": decimal(&left) }),
            Funded::Short { by } => json!({ "reserves_exceed_cash_by": decimal(&by) }),
            Funded::Invalid { reason } => json!({
                "invalid": match reason {
                    FundingInvalid::ConservationRefused => "conservation_refused",
                    FundingInvalid::BalanceMissing => "balance_missing",
                    FundingInvalid::ReserveMissing => "reserve_missing",
                    FundingInvalid::ReserveNegative => "reserve_negative",
                    FundingInvalid::DebitMissing => "debit_missing",
                    FundingInvalid::DebitNegative => "debit_negative",
                }
            }),
        };
        // The first thing conservation finds missing, in the order the check asks for it.
        let named = |source: &exact::schema::SourceVersion| {
            format!(
                "{}/{} {}",
                String::from_utf8_lossy(source.source.id().registry()),
                String::from_utf8_lossy(source.source.id().code()),
                String::from_utf8_lossy(&source.digest.lower_hex())
            )
        };
        let completion = ledger
            .active_inception_completion
            .and_then(|id| ledger.inception_completions.get(&id));
        let missing = if let Err(reason) = view.physical_delivery(ledger) {
            json!({ "physical_delivery": reason })
        } else if !matches!(view.check_opening_cash(ledger), Verdict::Established { .. }) {
            json!({
                "opening_cash": match view.check_opening_cash(ledger) {
                    Verdict::Established { .. } => "established",
                    Verdict::Refuted { kind, .. } => witness_kind_name(kind),
                    Verdict::Rejected { reason } => reject_reason_name(reason),
                },
                "custody_start": view.custody_start(&ledger.origin).map(|(cut, _)| cut),
                "opening": view.opening(ledger),
                "total_cash_attested_at": ledger.attested_cut,
            })
        } else if let Some(completion) = completion {
            let unretained: Vec<_> = completion
                .sources
                .iter()
                .filter(|source| !view.has_retained_source(source))
                .map(named)
                .collect();
            let balance = ledger.attestation_sources.get(&completion.attestation_cut);
            if !unretained.is_empty() {
                json!({ "completion_sources_not_retained": unretained })
            } else {
                match balance {
                    None => json!({ "no_source_for_balance_attested_at": completion.attestation_cut }),
                    Some(source) if !completion.sources.contains(source) => {
                        json!({ "completion_does_not_cite_balance_source": named(source) })
                    }
                    Some(_) => json!("the history is complete; a later step of the check refuses"),
                }
            }
        } else {
            json!({
                "no_inception_completion": {
                    "required_streams": ledger.required_streams,
                    "completed_streams": ledger.completed_streams,
                    "streams_without_completion": ledger
                        .required_streams
                        .difference(&ledger.completed_streams)
                        .collect::<Vec<_>>(),
                    "completions_received": ledger.inception_completions.len(),
                    "postings": ledger.postings.len(),
                    "fills": ledger.fills.len(),
                }
            })
        };
        // And what the clearing domain wants: the venue's capital-environment term, and the
        // governing document that term cites, retained.
        let capital = match view.capital_environment_term(origin, &at) {
            None => json!("no one capital-environment term is active for this origin"),
            Some((term, _)) => json!({
                "term": term.id,
                "cites": term.provenance.iter().map(|c| json!({
                    "file": c.file, "source": named(&c.version),
                    "retained": view.has_retained_source(&c.version),
                })).collect::<Vec<_>>(),
                "governing_source_retained": view.retained_governing_source(term).is_some(),
            }),
        };
        let domain = match intake::clearing::domain(view, ledger) {
            Ok(domain) => json!({
                "environment": domain.environment, "domain": domain.domain, "host": domain.host,
            }),
            Err(reason) => json!({ "unbound": reason }),
        };
        // The account id is private; its digest tells two accounts apart.
        let account_digest = tape::blob::sha256_bytes(account.as_bytes())[..4]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();
        let gap = gaps.get(origin).map(|(seq, channel, detail)| {
            json!({ "seq": seq, "channel": channel, "reason": detail })
        });
        let acting = view
            .word()
            .is_some_and(|w| w.acting.iter().any(|o| o == origin));
        println!(
            "{}",
            json!({
                "origin": origin,
                "account_sha256_prefix": account_digest,
                "asset": String::from_utf8_lossy(ledger.asset.id().code()),
                "conservation": conservation,
                "conservation_first_missing": missing,
                "capital_environment": capital,
                "funding": funded,
                "order_endpoint_declared": view.order_endpoint_config(origin, &at).is_some(),
                "clearing": domain,
                "acting_under_word": acting,
                "undecoded_in_last_run": gap,
            })
        );
    }
    let own_fills = match view.check_own_fills() {
        Ok(()) => json!("conform"),
        Err(reason) => json!({ "contradicted": reason }),
    };
    let word = view.word().map(|w| w.acting.clone());
    let refusals = refused
        .iter()
        .map(|((origin, channel), n)| json!({ "origin": origin, "channel": channel, "n": n }))
        .collect::<Vec<_>>();
    println!(
        "{}",
        json!({
            "records": records,
            "runs": runs,
            "cut": view.cut_u64(),
            "own_fills": own_fills,
            "open_reserves": view.open_reserves().len(),
            "word": word,
            "refused_receipts": refusals,
        })
    );
    Ok(())
}
