//! Retain a supplied original Flex report through the ordinary permanent tape and Fold.
//! Import time is the acquisition clock. Original report/row clocks, units, accounts and
//! scope remain in the native XML; no endpoint environment or complete history is invented.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use intake::Fold;
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeReader, TapeWriter};

/// Compare an independently retained native account observation with only the explicitly
/// denominated cash rows in this report. This is an amount/identity control, not a claim that
/// a customized report includes every section or begins at account inception.
fn compare_original_tape(
    report: &view::KeeperStatement,
    directory: &Path,
) -> Result<(), String> {
    let native_account = std::str::from_utf8(report.account.id().code())
        .map_err(|_| "native statement account is not UTF-8")?;
    let mut by_asset = BTreeMap::<String, Vec<exact::num::Q>>::new();
    let mut native_ids = BTreeSet::new();
    for quantity in &report.quantities {
        let row = report.nodes.get(quantity.node).ok_or("quantity has no original row")?;
        if row.name().is_none_or(|name| name.local != "CashTransaction")
            || quantity.attribute != "amount" { continue; }
        if row.attribute("accountId") != Some(native_account) {
            return Err("cash transaction belongs to a different or unstated account".to_owned());
        }
        let transaction = row.attribute("transactionID").filter(|id| !id.is_empty())
            .ok_or("native cash transaction omitted its identity")?;
        if !native_ids.insert(transaction) {
            return Err("native cash transaction identity is repeated in one report".to_owned());
        }
        let exact::unit::Dimension::Asset { asset } = quantity.unit.numerator() else {
            return Err("native cash transaction has no currency unit".to_owned());
        };
        let currency = std::str::from_utf8(asset.id().code())
            .map_err(|_| "native currency is not UTF-8")?;
        by_asset.entry(currency.to_owned()).or_default().push(quantity.value.clone());
    }
    if by_asset.is_empty() { return Err("report has no explicitly denominated native cash rows".to_owned()); }
    let mut reader = TapeReader::open(directory).map_err(|_| "cannot open original TWS tape")?;
    let mut observed = BTreeMap::<String, (usize, usize)>::new();
    let mut foreign_accounts = BTreeSet::new();
    let mut matching_position_rows = 0usize;
    while let Some(envelope) = reader.read_next().map_err(|_| "original tape checksum or sequencing failed")? {
        let Record::Frame { origin, channel, direction: Direction::In, payload, .. } = &envelope.record else { continue; };
        if origin != "ibkr" || channel != "tws/v228" { continue; }
        let message = codec::ibkr::decode_v228(payload)
            .map_err(|_| "original IBKR frame did not decode as its native protocol")?;
        if let codec::ibkr::TwsMessage::AccountSummary {
            account: Some(account), tag: Some(tag), value: Some(value), currency: Some(currency), ..
        } = &message {
            if tag != "TotalCashValue" { continue; }
            if account != native_account { foreign_accounts.insert(account.clone()); continue; }
            let Some(rows) = by_asset.get(currency) else { continue; };
            let attested = codec::num::parse_q_str("ibkr", channel, tag, value)
                .map_err(|_| "original keeper cash is not exact")?;
            let computed = exact::conservation::sum_postings(rows);
            let result = exact::conservation::compare_amounts(exact::conservation::Coordinate::Cash,
                &computed, &attested);
            let counts = observed.entry(currency.clone()).or_default();
            counts.0 += 1;
            if matches!(result, exact::certificate::Verdict::Established { .. }) { counts.1 += 1; }
            let changed = exact::conservation::compare_amounts(exact::conservation::Coordinate::Cash,
                &computed.add(&exact::num::Q::one()), &attested);
            if counts.0 == counts.1 && !matches!(changed, exact::certificate::Verdict::Refuted { .. }) {
                return Err("altered native cash sum was not refuted".to_owned());
            }
        }
        if let codec::ibkr::TwsMessage::Position { account: Some(account), .. } = &message {
            if account == native_account { matching_position_rows += 1; }
        }
    }
    if observed.is_empty() { return Err("original tape has no cash attestation for the exact statement account".to_owned()); }
    println!("{}", serde_json::json!({"native_cash_transaction_ids":native_ids.len(),
        "same_native_account_cash_comparisons":observed,
        "other_native_accounts_kept_separate":foreign_accounts.len(),
        "same_account_native_position_rows":matching_position_rows,
        "report_from_date":report.from_date,"report_to_date":report.to_date,
        "report_period":report.nodes[report.statement_node].attribute("period"),
        "report_environment_explicit":report.environment.is_some(),
        "generated_utc_explicit":report.generated_at.as_ref().is_some_and(|clock|clock.instant.is_some()),
        "comparison_is_inception_coverage":false}));
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    if !(3..=4).contains(&args.len()) {
        return Err("usage: import_ibkr_flex ORIGINAL_XML NEW_TAPE_DIRECTORY [ORIGINAL_TWS_TAPE]".to_owned());
    }
    let bytes = std::fs::read(&args[1]).map_err(|_| "cannot read supplied original XML")?;
    let decoded = codec::ibkr_flex::decode("", &bytes)
        .map_err(|failure| format!("original Flex XML refused: {}", failure.detail))?;
    let mut accounts = BTreeSet::new();
    let mut statements = 0;
    let mut quantities = 0;
    for event in &decoded {
        if let view::Event::AccountStatement {
            account, statement, ..
        } = event
        {
            accounts.insert(account.clone());
            statements += 1;
            quantities += statement.quantities.len();
        }
    }
    let source = decoded
        .iter()
        .find_map(|event| {
            if let view::Event::SourceServed { source, digest, .. } = event {
                Some(exact::schema::SourceVersion {
                    source: source.clone(),
                    digest: digest.clone(),
                })
            } else {
                None
            }
        })
        .ok_or("original source identity was not retained")?;
    let directory = Path::new(&args[2]);
    std::fs::create_dir(directory)
        .map_err(|_| "destination must be a new accessible tape directory")?;
    let writer = TapeWriter::open(directory, TapeConfig::unbounded())
        .map_err(|_| "cannot create import tape")?;
    let record = writer
        .append_durable(Record::Frame {
            stream_id: 0,
            origin: "ibkr".to_owned(),
            channel: codec::ibkr_flex::CHANNEL.to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 0,
            payload: bytes.clone(),
        })
        .map_err(|_| "cannot durably retain original statement")?;
    let mut live = Fold::new();
    if live.take(&record).decode_error.is_some() {
        return Err("ordinary statement fold refused the source".to_owned());
    }
    writer
        .close("original Flex source imported")
        .map_err(|_| "cannot close original statement tape")?;
    let mut replay = Fold::new();
    let mut reader =
        TapeReader::open(directory).map_err(|_| "cannot read original statement tape")?;
    while let Some(record) = reader
        .read_next()
        .map_err(|_| "statement tape sequence or checksum failed")?
    {
        if replay.take(&record).decode_error.is_some() {
            return Err("statement replay refused the source".to_owned());
        }
    }
    for account in &accounts {
        if !live
            .view()
            .account_statements("ibkr", account)
            .eq(replay.view().account_statements("ibkr", account))
        {
            return Err(
                "original statement identity, quantities or source clocks changed on replay"
                    .to_owned(),
            );
        }
    }
    let retained = replay
        .view()
        .retained_source(&source)
        .ok_or("replay lost original statement source")?;
    if retained.bytes() != bytes {
        return Err("replay changed original XML bytes".to_owned());
    }
    if replay.view().accounts().values().any(|ledger| ledger.attested_cut.is_some()
        || ledger.active_inception_completion.is_some()) || !replay.view().all_account_positions().is_empty() {
        return Err("historical XML was promoted to a current account attestation".to_owned());
    }
    let cash_transactions = replay.view().accounts().values()
        .map(|ledger| ledger.statement_cash_transactions.len()).sum::<usize>();
    let mut changed_cash_rows_refuted = 0usize;
    for ledger in replay.view().accounts().values() {
        let original = live.view().account(&ledger.origin, &ledger.account, &ledger.asset)
            .ok_or("replay introduced a different statement account")?;
        if original.statement_cash_transactions != ledger.statement_cash_transactions {
            return Err("statement transaction identity, original cut or source changed on replay".to_owned());
        }
        for (id, transactions) in &ledger.statement_cash_transactions {
            let posting = ledger.postings.get(id).ok_or("original statement cash row was not projected")?;
            for (transaction, _) in transactions {
                if transaction.amount != posting.amount || !replay.view().has_retained_source(&transaction.source) {
                    return Err("cash projection changed the original native row or source".to_owned());
                }
                if matches!(replay.view().check_recorded_posting(ledger, id, &posting.amount),
                    exact::certificate::Verdict::Established { .. }) {
                    return Err("a ledger amount was promoted into an independent transfer or fee cause".to_owned());
                }
                let original_amount = exact::conservation::compare_amounts(
                    exact::conservation::Coordinate::Cash, &transaction.amount, &posting.amount);
                let changed_amount = exact::conservation::compare_amounts(
                    exact::conservation::Coordinate::Cash, &transaction.amount,
                    &posting.amount.add(&exact::num::Q::one()));
                if !matches!(original_amount, exact::certificate::Verdict::Established { .. })
                    || !matches!(changed_amount, exact::certificate::Verdict::Refuted { .. }) {
                    return Err("native ledger amount comparison did not discriminate the changed row".to_owned());
                }
                changed_cash_rows_refuted += 1;
            }
        }
    }
    println!(
        "{}",
        serde_json::json!({
            "statements":statements,"native_accounts":accounts.len(),"unit_bound_fields":quantities,
            "source_bytes":bytes.len(),
            "source_sha256":String::from_utf8(source.digest.lower_hex()).expect("digest is ASCII"),
            "permanent_source_replay_equal":true,"native_cash_transactions":cash_transactions,
            "changed_native_cash_rows_refuted":changed_cash_rows_refuted
        })
    );
    if let Some(original_tape) = args.get(3) {
        for event in &decoded {
            if let view::Event::AccountStatement { statement, .. } = event {
                compare_original_tape(statement, Path::new(original_tape))?;
            }
        }
    }
    Ok(())
}
