//! `pools TAPE [--max-rolling N]`: what the order gate's checks say of every pool on a recorded
//! tape, before any particular order.
//!
//! It folds the tape's account, term and custody events (with `--max-rolling 0`, from its
//! permanent records only, which is where they live) and leaves out listings, books, forecasts
//! and governing documents, which no pool check reads and which are most of a fold's memory.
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
    let dir = args.next().ok_or("pools TAPE [--max-rolling N]")?;
    let dir = Path::new(&dir);
    let mut reader = match (args.next().as_deref(), args.next()) {
        (None, _) => TapeReader::open(dir),
        (Some("--max-rolling"), Some(n)) => TapeReader::open_with_rolling_limit(
            dir,
            n.parse().map_err(|_| format!("--max-rolling {n:?}"))?,
        ),
        _ => return Err("pools TAPE [--max-rolling N]".into()),
    }
    .map_err(|err| err.to_string())?;
    let mut fold = Fold::with_blob_store(BlobStore::for_tape_dir(dir));
    // The first refused receipt of each origin since the last run boundary, and every refusal
    // on the tape by origin and channel.
    let mut gaps = BTreeMap::<String, (u64, String, String)>::new();
    let mut refused = BTreeMap::<(String, String), u64>::new();
    let (mut records, mut runs) = (0u64, 0u64);
    while let Some(env) = reader.read_next().map_err(|err| err.to_string())? {
        records += 1;
        if matches!(env.record, Record::Began { .. }) {
            runs += 1;
            gaps.clear();
        }
        if records % 1_000_000 == 0 {
            eprintln!("pools: {records} records, seq {}", env.seq.0);
        }
        let apart = match &env.record {
            Record::Forecast { .. } => true,
            Record::Frame { origin, channel, .. } => {
                origin == "governing-document" || (origin == "issuer" && channel == "http/governing")
            }
            Record::Began { .. }
            | Record::Stopped { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Word { .. }
            | Record::EconomicDecision { .. } => false,
        };
        if apart {
            let stamp = view::Stamp {
                wall_ns: env.stamp.wall_ns,
                monotonic_ns: env.stamp.monotonic_ns,
            };
            fold.view_mut().advance(env.seq.0, stamp);
            continue;
        }
        let taken = fold.take_projected(&env, |event| {
            matches!(
                event,
                view::Event::BalanceAttested { .. }
                    | view::Event::PositionAttested { .. }
                    | view::Event::CashPosting { .. }
                    | view::Event::AccountEvidence { .. }
                    | view::Event::PositionEvidence { .. }
                    | view::Event::HistoryWindow { .. }
                    | view::Event::Fill { .. }
                    | view::Event::OrderState { .. }
                    | view::Event::AccountTerms { .. }
                    | view::Event::AccountLifecycle { .. }
                    | view::Event::VenueTermDeclared(_)
                    | view::Event::WordStated { .. }
                    | view::Event::OrderSubmitted { .. }
                    | view::Event::OrderDispatched { .. }
                    | view::Event::Maintenance { .. }
            )
        });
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
