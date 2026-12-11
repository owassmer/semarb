//! Source-scope controls over an explicitly supplied, sequence-verified original tape.
//! The control retains original account records and mutates only named counterfactuals.
//! No private capture, account name or asserted inception is compiled into this executable.

use std::path::Path;

use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, Envelope, Record, Seq};

fn sources(fold: &mut Fold, mut cut: u64) -> Result<(), String> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&directory)
        .map_err(|_| "cannot read original governing sources")?;
    for frame in bundle.frames {
        cut = cut.checked_add(1).ok_or("cut overflow")?;
        let result = fold.take(&Envelope { seq: Seq(cut), stamp: tape::clock::now(),
            record: Record::Frame { stream_id: 0, origin: frame.origin, channel: frame.channel,
                account: String::new(), direction: Direction::In, kind: 0, payload: frame.payload } });
        if result.decode_error.is_some() { return Err("governing source decoding failed".to_owned()); }
    }
    fold.prepare_source_texts().map_err(|_| "original PDF text binding failed")?;
    Ok(())
}

fn replay(records: &[Envelope]) -> Result<(Fold, usize), String> {
    let mut fold = Fold::new();
    let mut errors = 0;
    let mut cut = 0;
    for record in records {
        cut = cut.max(record.seq.0);
        if let Some(error) = fold.take(record).decode_error {
            eprintln!("native receipt rejected: {}", error.detail);
            errors += 1;
        }
    }
    sources(&mut fold, cut)?;
    Ok((fold, errors))
}

fn covered(fold: &Fold, origin: &str, account: &str) -> bool {
    let ledgers: Vec<_> = fold.view().accounts().values()
        .filter(|ledger| ledger.origin == origin && ledger.account == account).collect();
    !ledgers.is_empty() && ledgers.iter().all(|ledger| ledger.active_inception_completion.is_some())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    if args.len() != 4 {
        return Err("usage: verify_native_history ORIGINAL_TAPE ORIGIN EXPECTED_ACCOUNTS_JSON".to_owned());
    }
    let origin = &args[2];
    let expected: Value = serde_json::from_slice(&std::fs::read(&args[3])
        .map_err(|_| "cannot read supplied expected account scope")?)
        .map_err(|_| "invalid expected account scope")?;
    let account = expected.as_array().ok_or("expected accounts must be an array")?.iter()
        .find(|entry| entry["origin"] == origin.as_str())
        .and_then(|entry| entry["account"].as_str()).filter(|account| !account.is_empty())
        .ok_or("expected scope has no account for the requested origin")?;
    let mut declaration = Fold::new();
    sources(&mut declaration, 0)?;
    let at = declaration.view().current_utc().ok_or("source clock missing")?;
    let manifest = declaration.view().feed_manifest(origin, &at).ok_or("native feed grammar missing")?;
    let spec = declaration.view().cash_history_spec(origin, &at).ok_or("source history union missing")?.clone();
    if !spec.supports_genesis_from_api || spec.required_streams.is_empty() {
        return Err("publisher has not declared a complete native account-history union".to_owned());
    }
    let private_channels: std::collections::BTreeSet<_> = manifest.rest_endpoints.iter()
        .filter(|endpoint| endpoint.require_auth && endpoint.auth_only)
        .map(|endpoint| endpoint.channel.clone()).collect();
    let mut reader = tape::store::TapeReader::open(Path::new(&args[1]))
        .map_err(|_| "cannot open original tape")?;
    let mut records = Vec::new();
    // TapeReader checks the complete original sequence and checksums before this projection.
    // Omitting an entire governed partition below is a source-coverage counterfactual, not a
    // claim that a truncated tape retains the original custodian's complete-page guarantee.
    while let Some(record) = reader.read_next().map_err(|_| "original tape checksum or sequence failure")? {
        let keep = match &record.record {
            Record::Began { .. } => true,
            Record::Frame { origin: native, channel, direction: Direction::In, .. } =>
                (native == "capture" && channel == "runtime/streams")
                    || (native == origin && (channel == "venue/terms" || private_channels.contains(channel))),
            Record::Frame { direction: Direction::Out, .. } | Record::Stopped { .. }
            | Record::OrderIntent { .. } | Record::OrderOutcome { .. } | Record::Forecast { .. }
            | Record::Word { .. } | Record::EconomicDecision { .. } | Record::DecisionEntropy { .. }
            | Record::PolicyCommitment { .. } => false,
        };
        if keep { records.push(record); }
    }
    let (positive, errors) = replay(&records)?;
    if errors != 0 || !covered(&positive, origin, account) {
        return Err(format!("original complete partitions did not establish their source-declared union (decode errors: {errors})"));
    }
    let mut ledgers = 0;
    for ledger in positive.view().accounts().values().filter(|ledger| ledger.origin == *origin && ledger.account == account) {
        let completion = ledger.active_inception_completion.and_then(|id| ledger.inception_completions.get(&id))
            .ok_or("original completion missing")?;
        if Some(completion.attestation_cut) != ledger.attested_cut || completion.first_received_cut <= completion.attestation_cut
            || completion.required.len() != 1 || completion.observed.len() != 1
            || completion.sources.iter().any(|source| !positive.view().has_retained_source(source)) {
            return Err("union lost original source scope or promoted the observed balance cut".to_owned());
        }
        ledgers += 1;
    }
    let positions = positive.view().account_positions(origin, account).ok_or("original inventory missing")?;
    if positions.covered_inventory_cut.is_none() || positions.covered_inventory_cut != positions.inventory_cut {
        return Err("complete union did not retain the original position inventory cut".to_owned());
    }
    drop(positive);
    for channel in &spec.required_streams {
        let omitted: Vec<_> = records.iter().filter(|record| !matches!(&record.record,
            Record::Frame { origin: native, channel: candidate, .. } if native == origin && candidate == channel)).cloned().collect();
        if omitted.len() == records.len() { return Err("required original partition has no retained response".to_owned()); }
        let (adverse, _) = replay(&omitted)?;
        if covered(&adverse, origin, account) { return Err("omitted native partition was admitted as the complete union".to_owned()); }
    }
    let mut filtered = records.clone();
    let changed_channel = &spec.required_streams[0];
    let declared_path = spec.unfiltered_paths.get(changed_channel).ok_or("declared partition path missing")?;
    let original_terms = filtered.iter_mut().find_map(|record| {
        let Record::Frame { origin: native, channel, payload, .. } = &mut record.record else { return None; };
        if native == origin && channel == "venue/terms" { Some(payload) } else { None }
    }).ok_or("original producer grammar missing")?;
    let mut value: Value = serde_json::from_slice(original_terms).map_err(|_| "original grammar is not JSON")?;
    let endpoint = value["terms"].as_array_mut().ok_or("original grammar omitted declarations")?.iter_mut()
        .find(|term| term["rule"]["kind"] == "feed_manifest")
        .and_then(|term| term["rule"]["rest_endpoints"].as_array_mut())
        .and_then(|endpoints| endpoints.iter_mut().find(|endpoint|
            endpoint["channel"] == changed_channel.as_str() && endpoint["path"] == declared_path.as_str()))
        .ok_or("original grammar omitted the declared partition")?;
    endpoint["path"] = Value::String(format!("{declared_path}{}min_ts=1", if declared_path.split_once('?').is_some() { '&' } else { '?' }));
    *original_terms = serde_json::to_vec(&value).map_err(|_| "cannot encode scope counterfactual")?;
    let (filtered, _) = replay(&filtered)?;
    if covered(&filtered, origin, account) { return Err("time-filtered partition was admitted as unfiltered source coverage".to_owned()); }
    drop(filtered);
    let mut inventory = None;
    for record in &records {
        let Record::Frame { origin: native, channel, account: owner, stream_id, payload, .. } = &record.record else { continue; };
        if native != origin || owner != account { continue; }
        let events = codec::decode_frame(native, channel, owner, *stream_id, payload)
            .map_err(|_| "retained native account frame no longer decodes")?;
        if events.iter().any(|event| matches!(event, view::Event::BalanceAttested { .. })) {
            inventory = Some(record);
            break;
        }
    }
    let inventory = inventory.ok_or("original balance observation missing")?;
    let mut later = inventory.clone();
    let last = records.last().ok_or("native record scope is empty")?;
    later.seq = Seq(last.seq.0.checked_add(1).ok_or("cut overflow")?);
    later.stamp.wall_ns = last.stamp.wall_ns.checked_add(1).ok_or("time overflow")?;
    later.stamp.monotonic_ns = last.stamp.monotonic_ns.checked_add(1).ok_or("time overflow")?;
    records.push(later);
    let (later, _) = replay(&records)?;
    if covered(&later, origin, account) { return Err("old complete partition union was promoted to a new balance observation".to_owned()); }
    println!("source partitions={}; native cash ledgers={ledgers}; omitted partitions, filtered scope and later balance rejected; original inventory and balance cuts preserved", spec.required_streams.len());
    Ok(())
}
