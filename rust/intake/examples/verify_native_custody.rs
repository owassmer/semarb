//! Explicit private-input controls for original custody receipts and individually quoted trades.
//! The caller supplies the original tape. Mutations below are adversarial controls, never
//! observations or substitutes for the missing causes of other wallet entries.

use std::path::Path;

use exact::certificate::Verdict;
use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, Envelope, Record, Seq};

fn selected(record: &Record) -> bool {
    match record {
        Record::Began { .. } => true,
        Record::Frame { origin, channel, direction: Direction::In, .. } =>
            (origin == "capture" && channel == "runtime/streams")
                || (origin == "coinbase" && matches!(channel.as_str(), "venue/terms" | "rest/accounts"
                    | "rest/transactions" | "rest/fills" | "rest/orders")),
        Record::Frame { direction: Direction::Out, .. } | Record::Stopped { .. }
        | Record::OrderIntent { .. } | Record::OrderOutcome { .. } | Record::Forecast { .. }
        | Record::Word { .. } | Record::EconomicDecision { .. } | Record::DecisionEntropy { .. }
        | Record::PolicyCommitment { .. } => false,
    }
}

fn acquire_sources(fold: &mut Fold, cut: u64) -> Result<(), String> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&directory)
        .map_err(|_| "cannot read retained governing sources")?;
    let mut cut = cut;
    for frame in bundle.frames {
        cut = cut.checked_add(1).ok_or("cut overflow")?;
        let envelope = Envelope { seq: Seq(cut), stamp: tape::clock::now(),
            record: Record::Frame { stream_id: 0, origin: frame.origin, channel: frame.channel,
                account: String::new(), direction: Direction::In, kind: 0, payload: frame.payload } };
        if fold.take(&envelope).decode_error.is_some() { return Err("governing source decoding failed".to_owned()); }
    }
    Ok(())
}

fn replay(records: &[Envelope]) -> Result<(Fold, usize), String> {
    let mut fold = Fold::new();
    let mut errors = 0;
    let mut cut = 0;
    for record in records {
        cut = cut.max(record.seq.0);
        errors += usize::from(fold.take(record).decode_error.is_some());
    }
    acquire_sources(&mut fold, cut)?;
    Ok((fold, errors))
}

fn coverage(fold: &Fold, account: &str) -> usize {
    fold.view().accounts().values().filter(|ledger| ledger.origin == "coinbase" && ledger.account == account
        && ledger.active_inception_completion.is_some()).count()
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 { return Err("usage: verify_native_custody ORIGINAL_TAPE".to_owned()); }
    let mut reader = tape::store::TapeReader::open(Path::new(&args[1]))
        .map_err(|_| "cannot open the original native tape")?;
    let mut records = Vec::new();
    while let Some(record) = reader.read_next().map_err(|_| "original tape checksum or sequence failure")? {
        if selected(&record.record) { records.push(record); }
    }
    let inventory = records.iter().find(|record| matches!(&record.record,
        Record::Frame { origin,channel,.. } if origin == "coinbase" && channel == "rest/accounts"))
        .ok_or("original tape has no authenticated wallet inventory")?;
    let Record::Frame { account, payload, .. } = &inventory.record else { unreachable!("inventory frame"); };
    let account = account.clone();
    let value: Value = serde_json::from_slice(payload).map_err(|_| "native inventory is not JSON")?;
    let wallets = value["accounts"].as_array().ok_or("native inventory omitted accounts")?.len();
    if wallets == 0 || value["has_next"] != false { return Err("control requires the complete retained wallet inventory".to_owned()); }
    let inventory_cut = inventory.seq.0;
    let (positive, errors) = replay(&records)?;
    if errors != 0 || coverage(&positive, &account) != wallets { return Err("complete original wallet receipt did not establish every wallet".to_owned()); }
    for ledger in positive.view().accounts().values().filter(|ledger| ledger.origin == "coinbase" && ledger.account == account) {
        let completion = ledger.active_inception_completion.and_then(|id| ledger.inception_completions.get(&id))
            .ok_or("wallet completion missing")?;
        if completion.attestation_cut != inventory_cut || completion.first_received_cut <= inventory_cut
            || !matches!(ledger.check_inception_cash(), Verdict::Established { .. }) {
            return Err("wallet receipt changed the observation time or did not reconstruct native cash".to_owned());
        }
    }
    let usd = codec::num::usd_asset();
    let ledger = positive.view().account("coinbase", &account, &usd).ok_or("original USD wallet missing")?;
    if ledger.wallet_trade_postings.is_empty() || !ledger.conflicts.is_empty() {
        return Err("quoted retail movements missing or their identities conflict".to_owned());
    }
    let retail_count = ledger.wallet_trade_postings.len();
    for id in ledger.wallet_trade_postings.keys() {
        if !matches!(positive.view().check_recorded_posting(ledger, id, &ledger.postings[id].amount), Verdict::Established { .. }) {
            return Err("original individually quoted USD movement did not reproduce exactly".to_owned());
        }
        let changed = ledger.postings[id].amount.add(&exact::num::Q::one());
        if !matches!(positive.view().check_recorded_posting(ledger, id, &changed), Verdict::Refuted { .. }) {
            return Err("changing wallet money was not refuted independently of the quote".to_owned());
        }
    }
    let first_page = records.iter().position(|record| matches!(&record.record,
        Record::Frame { origin,channel,.. } if origin == "coinbase" && channel == "rest/transactions"))
        .ok_or("native transaction walk missing")?;
    let mut early = records.clone();
    let Record::Frame { kind, .. } = &mut early[first_page].record else { unreachable!("native page"); };
    *kind = codec::FRAME_KIND_HISTORY_COMPLETE;
    let (early, errors) = replay(&early)?;
    if errors == 0 || coverage(&early, &account) != 0 { return Err("premature producer completion admitted omitted wallets".to_owned()); }
    let empty_page = records.iter().position(|record| {
        let Record::Frame { origin,channel,payload,.. } = &record.record else { return false; };
        if origin != "coinbase" || channel != "rest/transactions" { return false; }
        let value: Value = serde_json::from_slice(payload).expect("already decoded native response");
        value["data"].as_array().is_some_and(Vec::is_empty)
    }).ok_or("original traversal contains no empty wallet control")?;
    let mut omitted = records.clone();
    omitted.remove(empty_page);
    let (omitted, errors) = replay(&omitted)?;
    if errors == 0 || coverage(&omitted, &account) != 0 { return Err("omitting a native empty wallet admitted a shifted traversal".to_owned()); }
    let mut wrong = records.clone();
    let Record::Frame { payload, .. } = &mut wrong[first_page].record else { unreachable!("native page"); };
    let mut value: Value = serde_json::from_slice(payload).map_err(|_| "native page is not JSON")?;
    let rows = value["data"].as_array_mut().filter(|rows| !rows.is_empty()).ok_or("first native wallet page has no identity-bearing row")?;
    rows[0]["resource_path"] = Value::String("/v2/accounts/wrong-wallet/transactions/wrong-record".to_owned());
    *payload = serde_json::to_vec(&value).map_err(|_| "cannot encode adversarial control")?;
    let (wrong, errors) = replay(&wrong)?;
    if errors == 0 || coverage(&wrong, &account) != 0 { return Err("wrong native wallet identity was admitted".to_owned()); }
    let mut stale = records.clone();
    let mut later = inventory.clone();
    later.seq = Seq(stale.last().ok_or("no native records")?.seq.0.checked_add(1).ok_or("cut overflow")?);
    later.stamp.wall_ns = later.stamp.wall_ns.checked_add(1_000_000_000).ok_or("time overflow")?;
    later.stamp.monotonic_ns = later.stamp.monotonic_ns.checked_add(1_000_000_000).ok_or("time overflow")?;
    stale.push(later);
    let (stale, errors) = replay(&stale)?;
    if errors != 0 || coverage(&stale, &account) != 0 { return Err("old completion was upgraded to a later native observation".to_owned()); }
    println!("native wallets={wallets}; original observation cut preserved; retail quote checks={retail_count}; changed cash, early completion, missing empty wallet, wrong wallet identity, and stale observation rejected");
    Ok(())
}
