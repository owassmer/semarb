//! Read-only control on an explicitly supplied private native capture. Its original bytes and
//! request lineage use ordinary Fold ingestion, and the same receipt sequence is folded cold.
//! No account identity, expected balance, or private capture is embedded in this executable.

use std::collections::BTreeMap;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use exact::certificate::Verdict;
use exact::name::{Asset, Scoped};
use intake::Fold;
use proposer::qmath::q_to_ratio_string;
use reading::continuation::Continuation;
use reading::corpus::Corpus;
use tape::record::{Direction, Envelope, Record, Seq};
use view::{Event, Stamp, View};

fn folded(envelopes: &[Envelope]) -> Result<Fold, String> {
    let mut fold = Fold::new();
    for envelope in envelopes {
        if let Some(error) = fold.take(envelope).decode_error {
            return Err(format!(
                "native decoding at cut {}: {error}",
                envelope.seq.0
            ));
        }
    }
    fold.prepare_source_texts()
        .map_err(|error| error.to_string())?;
    Ok(fold)
}

fn receipt(
    fold: &Fold,
    origin: &str,
    account: &str,
    asset: &Asset,
    expected: &exact::num::Q,
) -> Result<serde_json::Value, String> {
    let view = fold.view();
    let ledger = view
        .account(origin, account, asset)
        .ok_or("no native cash coordinate")?;
    if ledger.attested_total_cash.as_ref() != Some(expected) {
        return Err("keeper cash differs from the independently supplied exact amount".to_owned());
    }
    let state = Continuation::at(
        view,
        &Corpus::default(),
        &view.current_utc().ok_or("no recorded clock")?,
        [],
    );
    let account = state
        .accounts
        .iter()
        .find(|state| state.origin == origin && state.account == account)
        .ok_or("continuation omitted the original account")?;
    if !matches!(account.conservation.verdict, Verdict::Established { .. }) {
        return Err(
            "cash and complete positions do not establish source-backed conservation".to_owned(),
        );
    }
    let discharges = account
        .cash_discharges()
        .map_err(|faults| format!("{} unbound cash applications", faults.len()))?;
    let settlements = account.settlements();
    if settlements.is_empty()
        || settlements
            .iter()
            .any(|application| !application.cash_applied())
    {
        return Err(
            "native settlement causes lack independently checked cash applications".to_owned(),
        );
    }
    for application in settlements {
        for receipt in application.cash_receipts() {
            let flow = &discharges[receipt.ok_or("missing original settlement application")?];
            if flow.inputs().record_id != application.native.record_id
                || flow.inputs().listing != application.native.listing
            {
                return Err("cash was matched to a different native settlement cause".to_owned());
            }
        }
    }
    let mut kinds = BTreeMap::<String, usize>::new();
    let mut identities = Vec::new();
    for flow in discharges {
        *kinds.entry(flow.inputs().kind.clone()).or_default() += 1;
        identities.push(serde_json::json!({
            "posting":flow.posting().posting_id,
            "amount":q_to_ratio_string(&flow.posting().amount),
            "kind":flow.posting().kind,
            "effective_at":flow.posting().effective_at.as_ref().map(|at|q_to_ratio_string(&at.ticks_ns().to_q())),
            "occurrence":flow.occurrence().id,
            "inputs":flow.occurrence().inputs.iter().map(q_to_ratio_string).collect::<Vec<_>>(),
            "term":flow.term().id,
            "source":flow.term_source().digest.lower_hex(),
            "native":flow.native_sources().iter().map(|source| serde_json::json!({
                "source":source.source.digest.lower_hex(),"record":source.record_id,
                "cut":source.first_received_cut,
            })).collect::<Vec<_>>(),
        }));
    }
    if kinds.get("settlement_cash").is_none_or(|count| *count == 0) {
        return Err(
            "supplied account capture contains no independently conserved settlement cash control"
                .to_owned(),
        );
    }
    for position in &account.positions {
        if !state
            .claims
            .contains_key(&(origin.to_owned(), view::scoped_key(position.listing.id())))
        {
            return Err("continuation omitted a keeper-attested holding".to_owned());
        }
    }
    Ok(serde_json::json!({
        "cut":view.cut_u64(), "positions":account.positions.len(), "cash_applications":identities,
        "holding_coordinates":account.positions.iter().map(|position|serde_json::json!({
            "listing":[position.listing.id().registry(),position.listing.id().code()],
            "quantity":q_to_ratio_string(&position.qty),"cut":position.cut,
        })).collect::<Vec<_>>(),
        "kinds":kinds, "claim_scope":state.claims.len(),
        "settlement_causes":settlements.len(),
        "settlement_applications":settlements.iter().map(|application|serde_json::json!({
            "record":application.native.record_id,
            "listing":[application.native.listing.id().registry(),application.native.listing.id().code()],
            "receipts":application.cash_receipts(),
        })).collect::<Vec<_>>(),
    }))
}

/// Perturb only application delivery, retaining the original response bytes, source IDs,
/// native position closure and complete account scope. This is an adapter fault control.
fn settlement_application_controls(
    envelopes: &[Envelope],
    origin: &str,
    account: &str,
) -> Result<(), String> {
    let mut decoded = Fold::new();
    let mut trace = Vec::<(u64, Stamp, Event)>::new();
    for envelope in envelopes {
        let outcome = decoded.take(envelope);
        if let Some(error) = outcome.decode_error {
            return Err(error.to_string());
        }
        trace.extend(
            outcome
                .events
                .into_iter()
                .map(|event| (outcome.cut, outcome.stamp, event)),
        );
    }
    decoded
        .prepare_source_texts()
        .map_err(|error| error.to_string())?;
    let at = decoded.view().current_utc().ok_or("no source clock")?;
    let source = Continuation::at(decoded.view(), &Corpus::default(), &at, []);
    let owner = source
        .accounts
        .iter()
        .find(|row| row.origin == origin && row.account == account)
        .ok_or("native account absent from source continuation")?;
    let original = owner
        .settlements()
        .iter()
        .find(|row| {
            row.cash_applied()
                && !row.native.positions.is_empty()
                && owner.positions.iter().any(|position| {
                    position.listing == row.native.listing && position.qty.is_zero()
                })
        })
        .ok_or("capture has no paid settlement with a retained zero position control")?;
    let target = original
        .native
        .cash
        .first()
        .ok_or("settlement has no native cash component")?;
    let target_posting = &target.inputs.posting_id;
    for fault in 0..3 {
        let mut perturbed = View::new();
        let mut changed = 0;
        for (cut, stamp, event) in &trace {
            perturbed.advance(*cut, *stamp);
            if let Event::CashPosting {
                origin: event_origin,
                account: event_account,
                posting_id,
                ..
            } = event
            {
                if event_origin == origin
                    && event_account == account
                    && posting_id == target_posting
                {
                    changed += 1;
                    if fault == 0 {
                        continue;
                    }
                    let mut moved = event.clone();
                    let Event::CashPosting { posting_id, .. } = &mut moved else {
                        unreachable!()
                    };
                    posting_id.push_str(":different-native-application");
                    perturbed.apply(*cut, *stamp, &moved);
                    if fault == 2 {
                        perturbed.apply(*cut, *stamp, &moved);
                    }
                    continue;
                }
            }
            // Every other original fact, including the application inputs and occurrence,
            // remains unchanged. An unrelated posting cannot consume their entitlement.
            perturbed.apply(*cut, *stamp, event);
        }
        if changed == 0 {
            return Err("adverse control did not withhold an actual application".to_owned());
        }
        perturbed
            .prepare_source_texts()
            .map_err(|error| error.to_string())?;
        let state = Continuation::at(&perturbed, &Corpus::default(), &at, []);
        let owner = state
            .accounts
            .iter()
            .find(|row| row.origin == origin && row.account == account)
            .ok_or("fault removed the source account")?;
        let pending = owner
            .settlements()
            .iter()
            .find(|row| {
                row.native.record_id == original.native.record_id
                    && row.native.listing == original.native.listing
            })
            .ok_or("zero inventory erased the unpaid native settlement cause")?;
        if pending.cash_applied()
            || pending.native.positions.is_empty()
            || !owner.positions.iter().any(|position| {
                position.listing == pending.native.listing && position.qty.is_zero()
            })
        {
            return Err(
                "a missing or misidentified cash application cleared a retained settlement cause"
                    .to_owned(),
            );
        }
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() < 7 {
        return Err("usage: continuation_capture SOURCES_DIRECTORY MANIFEST ORIGIN ACCOUNT_ALIAS ASSET EXPECTED_CASH /native/path=rest/channel ...".to_owned());
    }
    let channels = args[6..]
        .iter()
        .filter(|argument| {
            !argument.starts_with("--fixture=") && argument.as_str() != "--policy-diagnostic"
        })
        .map(|argument| {
            let (path, channel) = argument
                .split_once('=')
                .ok_or("endpoint must be /native/path=rest/channel")?;
            Ok((path.to_owned(), channel.to_owned()))
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let expected = exact::decimal::read(args[5].as_bytes(), exact::decimal::Exponents::None)
        .ok_or("expected cash must be an exact decimal")?;
    let asset = Asset::of(Scoped::of(b"asset", args[4].as_bytes()));
    let bundle = intake::provenance::load_source_bundle(Path::new(&args[0]))
        .map_err(|error| error.to_string())?;
    let mut records: Vec<_> = bundle
        .frames
        .into_iter()
        .map(|frame| Record::Frame {
            stream_id: 0,
            origin: frame.origin,
            channel: frame.channel,
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: frame.payload,
        })
        .collect();
    let captured =
        intake::archive::load_capture_manifest(Path::new(&args[1]), &args[2], &args[3], &channels)
            .map_err(|error| error.to_string())?;
    let response_count = captured.len();
    if response_count == 0 {
        return Err("manifest has no selected native responses".to_owned());
    }
    records.extend(captured);
    // These are complete retained public responses supplied explicitly by the caller. They
    // add actual book/catalog observations to the original private account control; they do
    // not supply inventory, account completion, or a replacement law for the source program.
    let mut public_fixtures = Vec::new();
    for argument in args[6..]
        .iter()
        .filter_map(|argument| argument.strip_prefix("--fixture="))
    {
        let (channel, path) = argument
            .split_once('=')
            .ok_or("public fixture must be --fixture=NATIVE_CHANNEL=PATH")?;
        let bytes = std::fs::read(path).map_err(|error| error.to_string())?;
        let document: serde_json::Value =
            serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
        let origin = document["origin"]
            .as_str()
            .ok_or("public fixture has no original origin")?;
        let payload = document
            .get("payload")
            .ok_or("public fixture has no original payload")?;
        if document["http_exchange"]["method"] != "GET"
            || document["http_exchange"]["status"] != 200
        {
            return Err(
                "public fixture is not an original successful read-only response".to_owned(),
            );
        }
        records.push(Record::Frame {
            stream_id: 0,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(payload).map_err(|error| error.to_string())?,
        });
        public_fixtures.push(serde_json::json!({
            "path":path, "channel":channel, "source_ref":document["source_ref"],
            "captured_utc":document["captured_utc"],
            "retained_fixture_sha256":String::from_utf8(view::source::sha256_digest(&bytes).lower_hex())
                .map_err(|error| error.to_string())?,
        }));
    }
    let wall_ns = u64::try_from(
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos(),
    )
    .map_err(|_| "clock exceeds tape range")?;
    let envelopes: Vec<_> = records
        .into_iter()
        .enumerate()
        .map(|(index, record)| {
            let cut = u64::try_from(index).map_err(|_| "record count exceeds tape range")?;
            Ok(Envelope {
                seq: Seq(cut),
                stamp: tape::clock::Stamp {
                    wall_ns: wall_ns.checked_add(cut).ok_or("receipt clock overflow")?,
                    monotonic_ns: cut,
                },
                record,
            })
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let first_fold = folded(&envelopes)?;
    let first = receipt(&first_fold, &args[2], &args[3], &asset, &expected)?;
    let policy_diagnostic = args[6..]
        .iter()
        .any(|argument| argument == "--policy-diagnostic");
    if !policy_diagnostic {
        let cold = receipt(&folded(&envelopes)?, &args[2], &args[3], &asset, &expected)?;
        if first != cold {
            return Err(
                "cold fold changed a source, occurrence, payment, or holding binding".to_owned(),
            );
        }
        settlement_application_controls(&envelopes, &args[2], &args[3])?;
    }
    let at = first_fold
        .view()
        .current_utc()
        .ok_or("no source decision clock")?;
    let decision = desk::economic::decide_input_owned(desk::economic::compile_view(
        first_fold.view(),
        &Corpus::default(),
        &at,
    ));
    let outcome = decision.outcome_json();
    let policy = outcome
        .get("source_policy")
        .filter(|value| !value.is_null())
        .ok_or_else(|| {
            format!(
                "original source policy construction failed: {:?}",
                decision.input_identity.get("native_policy_construction")
            )
        })?;
    println!(
        "{}",
        serde_json::json!({"responses":response_count,"cut":first["cut"],
        "claim_scope":first["claim_scope"],"positions":first["positions"],"cash_application_kinds":first["kinds"],
        "settlement_causes":first["settlement_causes"],
        "conservation":"established","exact_cold_replay":(!policy_diagnostic).then_some(true),
        "settlement_application_adverse_controls":if policy_diagnostic {0}else{3},
        "scope":if public_fixtures.is_empty(){"archived native account continuation"}
            else{"composed archived account and public response control; no later account-state authority"},
        "native_policy_coordinates":policy["source_coordinates"],"native_policy_events":policy["source_events"],
        "public_fixtures":public_fixtures,"native_policy_search":policy["policy_search"],
        "native_invariant_proofs":policy["hard_support_certificate"]["proofs"].as_array().map(Vec::len)})
    );
    Ok(())
}
