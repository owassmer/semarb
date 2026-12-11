//! Complete reconstruction of explicitly supplied native tape and expected account snapshots.
//! Private tape, account identifiers, and expected amounts are supplied by the caller. Missing
//! evidence or any unestablished account fails the control; no case is silently skipped.

use std::collections::BTreeMap;
use std::path::Path;

use exact::certificate::Verdict;
use exact::conservation::sum_postings;
use exact::num::{Mag, PosMag, Q, Sign};
use intake::Fold;
use serde_json::{json, Value};
use tape::record::{Direction, Envelope, Record, Seq};

fn magnitude(value: &Mag) -> String {
    if value.is_zero() { return "0".to_owned(); }
    let ten = PosMag::from_u64(10).expect("ten is nonzero");
    let mut rest = value.clone();
    let mut digits = Vec::new();
    while !rest.is_zero() {
        let step = rest.div_rem(&ten);
        let Mag::Small { value } = step.rem else { unreachable!("decimal remainder is small"); };
        digits.push(b'0' + u8::try_from(value).expect("decimal digit fits byte"));
        rest = step.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("decimal digits are UTF-8")
}

fn rational(value: &Q) -> String {
    match value {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => format!("{}{}/{}",
            if *sign == Sign::Neg { "-" } else { "" },
            magnitude(size.numer().as_mag()), magnitude(size.denom().as_mag())),
    }
}

fn requirement(value: &view::ConservationRequirement) -> &'static str {
    use view::ConservationRequirement as Need;
    match value {
        Need::KeeperAttestation => "keeper attestation",
        Need::HistoryScopeDeclaration => "source scope",
        Need::InceptionCoverage { .. } => "inception coverage",
        Need::CompletePositionInventory => "position inventory",
        Need::RecordedOccurrence { .. } => "native occurrence",
        Need::OccurrenceEffectiveTime { .. } => "effective time",
        Need::RetainedOccurrenceSource { .. } => "native source",
        Need::ApplicablePostingTerm { .. } => "posting law",
        Need::RetainedDocument { .. } => "retained document",
        Need::ConflictingRecords { .. } => "conflicting records",
    }
}

fn check_capital_identities(view: &view::View, cut: u64) -> Result<(), String> {
    let mut checked = 0usize;
    let mut zero_wallets = 0usize;
    let mut native_accounts = 0usize;
    let mut scoped_components = 0usize;
    for ledger in view.accounts().values() {
        if !ledger.issuer_transfer_receipts.is_empty() {
            let identity = view.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset)
                .ok_or("original issuer transfer and native member scope did not establish capital identity")?;
            let native = ledger.native_account_scopes.values().find(|scope| scope.account == identity.clearing_account)
                .ok_or("capital identity lost the original native member/subaccount")?;
            let scoped = view.account_scoped_balance_components(&ledger.origin, &ledger.account, &ledger.asset)
                .ok_or("original native subaccount inventory did not establish the same balance state")?;
            if scoped.iter().any(|scope| scope.attestation_cut != identity.attestation_cut
                || scope.clearing_account != identity.clearing_account
                || scope.original.cut <= scope.attestation_cut || scope.original.component.subaccount.is_none()
                || scope.sources.iter().any(|source| !view.has_retained_source(source))) {
                return Err("component scope bridge lost original receipt, native account, or source identity".to_owned());
            }
            scoped_components += scoped.len();
            if identity.attestation_cut != ledger.attested_cut.ok_or("native capital scope lacks its balance cut")?
                || identity.sources.is_empty() || identity.sources.iter().any(|source| !view.has_retained_source(source)) {
                return Err("native capital identity lost its original cut or source lineage".to_owned());
            }
            let mut wrong_owner = view.clone();
            let mut changed = native.clone();
            changed.owner = exact::name::Agreement::of(exact::name::Scoped::of(
                changed.owner.id().registry(), b"counterfactual-other-member"));
            wrong_owner.apply(cut, identity.source_stamp, &view::Event::AccountEvidence {
                origin: ledger.origin.clone(), account: ledger.account.clone(), asset: ledger.asset.clone(),
                fact: view::AccountFact::NativeAccountScope { scope: Box::new(changed) },
            });
            if wrong_owner.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset).is_some() {
                return Err("conflicting native member identity was admitted".to_owned());
            }
            drop(wrong_owner);
            let mut later = view.clone();
            later.apply(cut, identity.source_stamp, &view::Event::BalanceAttested {
                origin: ledger.origin.clone(), account: ledger.account.clone(), asset: ledger.asset.clone(),
                total_cash: ledger.attested_total_cash.clone(), available: None, hold: None, net_liquidation: None,
            });
            if later.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset).is_some() {
                return Err("native account history was promoted to an unrelated later balance cut".to_owned());
            }
            native_accounts += 1;
        }
        let receipt_account = view.accounts().values().any(|base|
            base.origin == ledger.origin && base.account == ledger.account
                && !base.issuer_trade_quotes.is_empty());
        if !receipt_account { continue; }
        if ledger.custody_accounts.is_empty() {
            if view.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset).is_some() {
                return Err("issuer receipt promoted a balance outside the native wallet inventory".to_owned());
            }
            continue;
        }
        let identity = view.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset)
            .ok_or("original issuer trade and complete wallet inventory did not establish capital identity")?;
        let native = ledger.custody_accounts.iter().find(|native|
            native.source_cut == identity.attestation_cut && native.identity == identity.clearing_account)
            .ok_or("capital identity lost the original native wallet and observation cut")?;
        if identity.sources.is_empty() || identity.sources.iter().any(|source| !view.has_retained_source(source)) {
            return Err("capital identity lost its original source lineage".to_owned());
        }
        let mut wrong_wallet = view.clone();
        let mut changed = native.clone();
        changed.identity = exact::name::Agreement::of(exact::name::Scoped::of(
            changed.identity.id().registry(), b"counterfactual-other-wallet"));
        wrong_wallet.apply(cut, native.source_stamp, &view::Event::AccountEvidence {
            origin: ledger.origin.clone(), account: ledger.account.clone(), asset: ledger.asset.clone(),
            fact: view::AccountFact::CustodyAccount { identity: Box::new(changed) },
        });
        if wrong_wallet.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset).is_some() {
            return Err("conflicting native wallet identity was admitted".to_owned());
        }
        drop(wrong_wallet);
        let mut later = view.clone();
        later.apply(cut, native.source_stamp, &view::Event::BalanceAttested {
            origin: ledger.origin.clone(), account: ledger.account.clone(), asset: ledger.asset.clone(),
            total_cash: ledger.attested_total_cash.clone(), available: None, hold: None, net_liquidation: None,
        });
        if later.account_capital_identity(&ledger.origin, &ledger.account, &ledger.asset).is_some() {
            return Err("original custody evidence was promoted to an unrelated later observation".to_owned());
        }
        checked += 1;
        zero_wallets += usize::from(ledger.attested_total_cash.as_ref() == Some(&Q::zero()));
    }
    if checked == 0 && native_accounts == 0 { return Err("issuer control has no original native account identity".to_owned()); }
    println!("{}", json!({"capital_wallet_identities_established":checked,"zero_wallet_identities":zero_wallets,
        "changed_wallet_identities_rejected":checked,"native_member_identities_established":native_accounts,
        "source_scoped_balance_components":scoped_components,
        "changed_member_identities_rejected":native_accounts,"later_balance_cuts_rejected":checked+native_accounts}));
    Ok(())
}

fn check_transfer_receipt(view: &view::View, origin: &str, account: &str, payload: &[u8], cut: u64,
    stamp: view::Stamp) -> Result<(), String>
{
    let events = codec::decode_frame(origin, "issuer/gmail", account, 0, payload)
        .map_err(|error| format!("original issuer receipt did not decode: {}", error.detail))?;
    check_custody_receipt(view, origin, account, &events, cut, stamp)?;
    let assets: Vec<_> = events.iter().filter_map(|event| {
        if let view::Event::AccountEvidence { asset, fact: view::AccountFact::IssuerTransferReceipt { .. }, .. } = event {
            Some(asset.clone())
        } else { None }
    }).collect();
    if assets.is_empty() { return Ok(()); }
    for change_amount in [false, true] {
        let mut changed = view.clone();
        for original in &events {
            let mut event = original.clone();
            if let view::Event::AccountEvidence { fact: view::AccountFact::IssuerTransferReceipt { receipt }, .. } = &mut event {
                if change_amount { receipt.amount = receipt.amount.add(&Q::one()); }
                else { receipt.transfer_id = "00000000-0000-0000-0000-000000000000".to_owned(); }
            }
            changed.apply(cut, stamp, &event);
        }
        if assets.iter().any(|asset| changed.account_capital_identity(origin, account, asset).is_some()) {
            return Err("changed issuer transfer identity or amount established native capital scope".to_owned());
        }
    }
    println!("{}", json!({"issuer_transfer_receipts":assets.len(),"foreign_transfer_identities_rejected":assets.len(),
        "changed_issuer_transfer_amounts_rejected":assets.len()}));
    Ok(())
}

fn check_custody_receipt(view: &view::View, origin: &str, account: &str, events: &[view::Event],
    cut: u64, stamp: view::Stamp) -> Result<(), String>
{
    for receipt in events.iter().filter_map(|event| {
        if let view::Event::AccountEvidence { fact: view::AccountFact::IssuerCustodyConversion { receipt }, .. } = event {
            Some(receipt.as_ref())
        } else { None }
    }) {
        let original = view.accounts().values().filter(|ledger| ledger.origin == origin && ledger.account == account)
            .flat_map(|ledger| ledger.custody_movements.values().filter(|movement|
                movement.wallet == receipt.wallet && movement.native_type == receipt.native_type).map(move |movement| (ledger, movement)))
            .collect::<Vec<_>>();
        let [(ledger, movement)] = original.as_slice() else { return Err("issuer receipt did not force one original completed wallet operation".to_owned()); };
        for adverse in [false, true] {
            let mut changed = view.clone();
            for event in events {
                let mut event = event.clone();
                if adverse {
                    if let view::Event::AccountEvidence { fact: view::AccountFact::IssuerCustodyConversion { receipt }, .. } = &mut event {
                        receipt.wallet = exact::name::Agreement::of(exact::name::Scoped::of(receipt.wallet.id().registry(), b"other-native-wallet"));
                    }
                }
                changed.apply(cut, stamp, &event);
            }
            let target = changed.account(origin, account, &ledger.asset).ok_or("custody wallet disappeared")?;
            if changed.completed_custody_inputs(target, movement).is_some() == adverse {
                return Err("original issuer wallet join failed to discriminate the foreign-wallet receipt".to_owned());
            }
            if !adverse {
                let mut duplicate = (*movement).clone();
                duplicate.posting_id = "counterfactual-second-wrap".to_owned();
                duplicate.record_id = duplicate.posting_id.clone();
                duplicate.occurrence_id = duplicate.occurrence_id.checked_add(1).ok_or("custody counterfactual identity overflow")?;
                changed.apply(cut, stamp, &view::Event::AccountEvidence { origin: origin.to_owned(), account: account.to_owned(),
                    asset: ledger.asset.clone(), fact: view::AccountFact::CustodyMovement { movement: Box::new(duplicate) } });
                let target = changed.account(origin, account, &ledger.asset).ok_or("custody wallet disappeared")?;
                if changed.completed_custody_inputs(target, movement).is_some() {
                    return Err("ambiguous complete conversion universe was attributed to one receipt".to_owned());
                }
            }
        }
        println!("{}", json!({"issuer_custody_wallet_joins":1,"foreign_custody_wallets_rejected":1,"ambiguous_conversion_operations_rejected":1}));
    }
    Ok(())
}

fn check_custody_movements(view: &view::View) -> Result<(), String> {
    let mut checked = 0usize;
    let mut transfers = 0usize;
    let mut conversions = 0usize;
    let accounts: std::collections::BTreeSet<_> = view.accounts().values()
        .filter(|ledger| !ledger.custody_movements.is_empty()).map(|ledger| (ledger.origin.clone(), ledger.account.clone())).collect();
    for (origin, account) in accounts {
        for transition in view.custody_transitions(&origin, &account) {
            if !matches!(transition.check, Verdict::Established { .. }) || transition.inputs.is_none()
                || transition.sources.is_empty() || transition.sources.iter().any(|source| !view.has_retained_source(source)) {
                return Err("original custody movement lost its independently checked assessment or source".to_owned());
            }
            let ledger = view.account(&origin, &account, &transition.asset).ok_or("native custody wallet absent")?;
            let original = ledger.postings.get(&transition.movement.posting_id).ok_or("native custody wallet posting absent")?;
            if !matches!(view.check_recorded_posting(ledger, &transition.movement.posting_id, &original.amount.add(&Q::one())),
                Verdict::Refuted { .. }) { return Err("changed native custody amount was not refuted".to_owned()); }
            match transition.movement.kind {
                view::CustodyMovementKind::Transfer => transfers += 1,
                view::CustodyMovementKind::Conversion => {
                    let receipt = transition.receipt.ok_or("custody conversion discarded its independent original receipt")?;
                    if receipt.displayed_input.is_empty() || receipt.displayed_output.is_empty() { return Err("custody conversion lost original display precision".to_owned()); }
                    conversions += 1;
                }
            }
            checked += 1;
        }
    }
    if checked != 0 { println!("{}", json!({"custody_transfers_checked":transfers,"custody_conversions_checked":conversions,
        "changed_custody_amounts_refuted":checked,"continuing_custody_movements_retained":checked})); }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if !(3..=5).contains(&args.len()) {
        return Err("usage: reconstruct_tape ORIGINAL_TAPE EXPECTED_ACCOUNTS_JSON [PUBLIC_CAPTURE_SELECTION_JSON] [ISSUER_RECEIPTS_JSON]; expected input is an array of {origin,account,asset,cash} records; optional selection is an array of {manifest,origin,channel,path,indices}; issuer selection is an array of {origin,account,path} naming original Gmail API receipts".to_owned());
    }
    let expected: Value = serde_json::from_slice(&std::fs::read(&args[2])
        .map_err(|_| "cannot read expected account snapshots")?)
        .map_err(|_| "invalid expected account snapshot JSON")?;
    let expected = expected.as_array().filter(|rows| !rows.is_empty())
        .ok_or("expected account snapshots must be a nonempty array")?;
    let mut reader = tape::store::TapeReader::open(Path::new(&args[1]))
        .map_err(|_| "cannot open original tape")?;
    let mut fold = Fold::new();
    let mut errors: BTreeMap<String, usize> = BTreeMap::new();
    let mut last = 0;
    while let Some(envelope) = reader.read_next().map_err(|_| "original tape checksum or sequencing failure")? {
        last = envelope.seq.0;
        if fold.take(&envelope).decode_error.is_some() {
            let label = match &envelope.record {
                Record::Frame { origin, channel, .. } => format!("{origin}/{channel}"),
                Record::Began { .. } | Record::Stopped { .. } | Record::OrderIntent { .. }
                | Record::OrderOutcome { .. } | Record::Forecast { .. } | Record::Word { .. }
                | Record::EconomicDecision { .. } | Record::DecisionEntropy { .. }
                | Record::PolicyCommitment { .. } => "non-frame record".to_owned(),
            };
            *errors.entry(label).or_default() += 1;
        }
    }
    // Later acquisition of original governing documents remains later evidence. The original
    // native observations keep their actual tape cuts and source times.
    let source_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&source_dir)
        .map_err(|_| "cannot read retained governing sources")?;
    for frame in bundle.frames {
        last = last.checked_add(1).ok_or("tape cut overflow")?;
        let envelope = Envelope { seq: Seq(last), stamp: tape::clock::now(),
            record: Record::Frame { stream_id: 0, origin: frame.origin, channel: frame.channel,
                account: String::new(), direction: Direction::In, kind: 0, payload: frame.payload } };
        if fold.take(&envelope).decode_error.is_some() { return Err("governing source acquisition failed".to_owned()); }
    }
    fold.prepare_source_texts().map_err(|_| "governing PDF text preparation failed")?;
    if let Some(selection_path) = args.get(3) {
        let selections: Value = serde_json::from_slice(&std::fs::read(selection_path)
            .map_err(|_| "cannot read original public capture selection")?)
            .map_err(|_| "invalid public capture selection JSON")?;
        for selection in selections.as_array().filter(|rows| !rows.is_empty())
            .ok_or("public capture selection must be nonempty")? {
            let field = |name| selection.get(name).and_then(Value::as_str).filter(|value| !value.is_empty())
                .ok_or("public capture selection missing named field");
            let indices = selection.get("indices").and_then(Value::as_array).filter(|indices| !indices.is_empty())
                .ok_or("public capture selection missing original entry indices")?.iter().map(|value|
                    usize::try_from(value.as_u64().ok_or("invalid public capture entry index")?)
                        .map_err(|_| "public capture entry index overflow")).collect::<Result<Vec<_>,_>>()?;
            let records = intake::archive::load_capture_entries(Path::new(field("manifest")?), field("origin")?, "",
                &[(field("path")?.to_owned(),field("channel")?.to_owned())], Some(&indices))
                .map_err(|_| "cannot load original public capture pages")?;
            if records.len() != indices.len() { return Err("selected public pages do not match their declared endpoint".to_owned()); }
            for record in records {
                last = last.checked_add(1).ok_or("tape cut overflow")?;
                let outcome = fold.take(&Envelope { seq:Seq(last), stamp:tape::clock::now(), record });
                if let Some(error) = outcome.decode_error { return Err(format!("original public page did not decode: {}", error.detail)); }
            }
        }
    }
    if let Some(issuer_path) = args.get(4) {
        let receipts: Value = serde_json::from_slice(&std::fs::read(issuer_path)
            .map_err(|_| "cannot read original issuer receipt selection")?)
            .map_err(|_| "invalid issuer receipt selection JSON")?;
        for receipt in receipts.as_array().filter(|rows| !rows.is_empty())
            .ok_or("issuer receipt selection must be nonempty")? {
            let field = |name| receipt.get(name).and_then(Value::as_str).filter(|value| !value.is_empty())
                .ok_or("issuer receipt selection missing named field");
            let payload = std::fs::read(field("path")?).map_err(|_| "original issuer API receipt is missing")?;
            last = last.checked_add(1).ok_or("tape cut overflow")?;
            let stamp = tape::clock::now();
            check_transfer_receipt(fold.view(), field("origin")?, field("account")?, &payload, last,
                view::Stamp { wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns })?;
            let outcome = fold.take(&Envelope { seq: Seq(last), stamp,
                record: Record::Frame { stream_id: 0, origin: field("origin")?.to_owned(),
                    channel: "issuer/gmail".to_owned(), account: field("account")?.to_owned(),
                    direction: Direction::In, kind: 200, payload } });
            if let Some(error) = outcome.decode_error {
                return Err(format!("original issuer receipt did not decode: {}", error.detail));
            }
        }
    }
    if args.get(4).is_some() {
        check_custody_movements(fold.view())?;
        let mut quotes = 0usize;
        let mut checked = std::collections::BTreeSet::new();
        for ledger in fold.view().accounts().values() {
            for quote in ledger.issuer_trade_quotes.values() {
                quotes += 1;
                let native = ledger.wallet_trade_postings.values().find(|posting|
                    posting.record_id == quote.transaction_id).ok_or("issuer transaction has no original wallet counterpart")?;
                let mut legs = 0usize;
                for account in fold.view().accounts().values().filter(|account|
                    account.origin == ledger.origin && account.account == ledger.account) {
                    for posting in account.wallet_trade_postings.values().filter(|posting|
                        posting.operation_id == native.operation_id) {
                        let keeper = account.postings.get(&posting.posting_id).ok_or("issuer-linked wallet movement is absent")?;
                        if !matches!(fold.view().check_recorded_posting(account, &posting.posting_id, &keeper.amount),
                            Verdict::Established { .. }) { return Err("actual issuer-linked wallet member did not reconcile".to_owned()); }
                        if !matches!(fold.view().check_recorded_posting(account, &posting.posting_id, &keeper.amount.add(&Q::one())),
                            Verdict::Refuted { .. }) { return Err("changed issuer-linked keeper amount was not refuted".to_owned()); }
                        checked.insert((account.origin.clone(), account.account.clone(), posting.posting_id.clone()));
                        legs += 1;
                    }
                }
                if legs < 2 { return Err("issuer trade lacks separate original asset and quote movements".to_owned()); }
            }
        }
        if quotes == 0 || checked.is_empty() { return Err("supplied issuer receipts produced no checked trade terms".to_owned()); }
        println!("{}", json!({"issuer_trade_quotes":quotes,"issuer_wallet_members_established":checked.len(),
            "changed_member_amounts_refuted":checked.len()}));
        check_capital_identities(fold.view(), last.checked_add(1).ok_or("control cut overflow")?)?;
    }
    let mut failures = !errors.is_empty();
    for target in expected {
        let text = |name: &str| target.get(name).and_then(Value::as_str)
            .filter(|text| !text.is_empty()).ok_or("expected snapshot is missing a named string");
        let origin = text("origin")?;
        let account = text("account")?;
        let currency = text("asset")?;
        let expected_cash = codec::num::parse_q_str("control", "expected", "cash", text("cash")?)
            .map_err(|_| "expected cash is not an exact decimal")?;
        let asset = codec::num::asset(currency);
        let ledger = fold.view().account(origin, account, &asset).ok_or("expected account was not observed on the original tape")?;
        let mut obligations: BTreeMap<&str, usize> = BTreeMap::new();
        for obligation in fold.view().account_conservation_obligations(origin, account) {
            *obligations.entry(requirement(&obligation.required)).or_default() += 1;
        }
        let fee_failures = ledger.fee_posting_inputs.keys().filter(|id| {
            !matches!(fold.view().check_recorded_fee(ledger, id), Ok(Verdict::Established { .. }))
        }).count();
        let fee_reasons: BTreeMap<&str, usize> = ledger.fee_posting_inputs.keys().filter_map(|id| {
            match fold.view().check_recorded_fee(ledger, id) {
                Err(reason) => Some(reason),
                Ok(Verdict::Refuted { .. }) => Some("fee arithmetic refuted"),
                Ok(Verdict::Rejected { .. }) => Some("fee arithmetic domain rejected"),
                Ok(Verdict::Established { .. }) => None,
            }
        }).fold(BTreeMap::new(), |mut counts, reason| { *counts.entry(reason).or_default() += 1; counts });
        let mut fee_assessment_members = BTreeMap::new();
        let mut fee_assessment_failures = 0usize;
        let mut fee_amount_controls = 0usize;
        let mut complete_fee_groups = std::collections::BTreeSet::new();
        for id in ledger.fee_posting_inputs.keys() {
            let posting = ledger.postings.get(id).ok_or("native execution fee omitted its keeper posting")?;
            match fold.view().check_recorded_fee_assessment(ledger, id, &posting.amount) {
                Ok(assessment) if matches!(assessment.verdict, Verdict::Established { .. }) => {
                    let scope = match assessment.scope {
                        view::FeeAssessmentScope::Execution => "execution",
                        view::FeeAssessmentScope::OrderedExecutions => "ordered executions",
                        view::FeeAssessmentScope::OrderTotal => "complete order total",
                    };
                    *fee_assessment_members.entry(scope).or_insert(0usize) += 1;
                    if assessment.scope == view::FeeAssessmentScope::OrderTotal {
                        let mut members = assessment.posting_ids;
                        members.sort();
                        if members.iter().any(|member| !ledger.postings.contains_key(member)) {
                            return Err("complete fee group omitted an original keeper member".to_owned());
                        }
                        complete_fee_groups.insert(members);
                    }
                    if matches!(fold.view().check_recorded_fee_assessment(ledger, id,
                        &posting.amount.add(&Q::one())), Ok(changed)
                            if matches!(changed.verdict, Verdict::Established { .. })) {
                        return Err("changed native fee amount was admitted by its assessment scope".to_owned());
                    }
                    fee_amount_controls += 1;
                }
                Ok(_) | Err(_) => fee_assessment_failures += 1,
            }
        }
        let established = matches!(fold.view().check_account_conservation(origin, account), Verdict::Established { .. });
        let mut delayed_derivations = 0usize;
        if let Some(completion) = ledger.active_inception_completion.and_then(|id| ledger.inception_completions.get(&id)) {
            if matches!(ledger.check_inception_cash(), Verdict::Established { .. }) {
                for (id, posting) in ledger.postings.iter().filter(|(_, posting)| posting.cut > completion.first_received_cut) {
                    let input = ledger.posting_inputs.get(id).ok_or("late derived posting has no original inputs")?;
                    let records = ledger.occurrence_sources.get(&input.occurrence_id).ok_or("late derived posting lost its original source")?;
                    let original: Vec<_> = records.iter().filter(|record|
                        record.source.source.id().registry() == b"venue-frame"
                            && record.source_observed_cut <= completion.first_received_cut
                            && completion.sources.contains(&record.source)).map(|record| record.source.clone()).collect();
                    if original.is_empty() { return Err("late derived posting was admitted without original completed source membership".to_owned()); }
                    let mut elsewhere = ledger.clone();
                    let active = elsewhere.active_inception_completion.ok_or("active completion disappeared")?;
                    elsewhere.inception_completions.get_mut(&active).ok_or("completion disappeared")?.sources
                        .retain(|source| !original.contains(source));
                    if matches!(elsewhere.check_inception_cash(), Verdict::Established { .. }) {
                        return Err("source retained elsewhere was admitted as part of the completed native union".to_owned());
                    }
                    let mut later = ledger.clone();
                    for record in later.occurrence_sources.get_mut(&input.occurrence_id).ok_or("native occurrence disappeared")? {
                        record.source_observed_cut = posting.cut;
                    }
                    if matches!(later.check_inception_cash(), Verdict::Established { .. }) {
                        return Err("later acquired source was backdated into the completed native union".to_owned());
                    }
                    delayed_derivations += 1;
                }
            }
        }
        let matched = ledger.attested_total_cash.as_ref() == Some(&expected_cash);
        let posted = sum_postings(&ledger.postings.values().map(|posting| posting.amount.clone()).collect::<Vec<_>>());
        let mut unresolved: BTreeMap<&str, Vec<Q>> = BTreeMap::new();
        let mut posting_amount_controls = 0usize;
        for (id, posting) in &ledger.postings {
            if !matches!(fold.view().check_recorded_posting(ledger, id, &posting.amount), Verdict::Established { .. }) {
                unresolved.entry(&posting.kind).or_default().push(posting.amount.clone());
            } else {
                if matches!(fold.view().check_recorded_posting(ledger, id, &posting.amount.add(&Q::one())),
                    Verdict::Established { .. }) {
                    return Err("changed native posting amount was admitted by its independent cause".to_owned());
                }
                posting_amount_controls += 1;
            }
        }
        let unresolved: BTreeMap<_, _> = unresolved.into_iter().map(|(kind, amounts)|
            (kind, json!({"count":amounts.len(),"signed_total":rational(&sum_postings(&amounts))}))).collect();
        let statement_failures = ledger.market_position_statements.values().filter(|statement|
            !matches!(fold.view().check_market_position_statement(ledger, statement), Verdict::Established { .. })).count();
        let mut statement_amount_controls = 0usize;
        for statement in ledger.market_position_statements.values() {
            if !matches!(fold.view().check_market_position_statement(ledger, statement), Verdict::Established { .. }) { continue; }
            let mut changed = statement.clone();
            changed.realized_pnl = changed.realized_pnl.add(&Q::one());
            if matches!(fold.view().check_market_position_statement(ledger, &changed), Verdict::Established { .. }) {
                return Err("changed native realized cash was admitted by the closed-position statement".to_owned());
            }
            changed = statement.clone();
            changed.remaining_quantity = changed.remaining_quantity.add(&Q::one());
            if matches!(fold.view().check_market_position_statement(ledger, &changed), Verdict::Established { .. }) {
                return Err("nonzero native position was admitted as a complete discharge".to_owned());
            }
            statement_amount_controls += 1;
        }
        println!("{}", json!({"origin":origin,"asset":currency,"expected_cash_equal":matched,
            "established":established,"cash_postings":ledger.postings.len(),"compiled_causes":ledger.posting_terms.len(),
            "quoted_trades":ledger.quoted_trades.len(),"wallet_trade_postings":ledger.wallet_trade_postings.len(),
            "executions":ledger.fills.len(),"fee_postings":ledger.fee_posting_inputs.len(),
            "native_quote_executions":ledger.quote_executions.len(),"order_cash_members":ledger.order_cash_legs.len(),
            "market_position_statements":ledger.market_position_statements.len(),"statement_failures":statement_failures,
            "changed_statement_amounts_rejected":statement_amount_controls,
            "delayed_derivations_with_original_sources":delayed_derivations,
            "fee_failures":fee_failures,"fee_reasons":fee_reasons,"conflicts":ledger.conflicts.len(),
            "fee_assessment_members":fee_assessment_members,"fee_assessment_failures":fee_assessment_failures,
            "complete_fee_groups":complete_fee_groups.len(),"changed_fee_amounts_rejected":fee_amount_controls,
            "changed_posting_amounts_rejected":posting_amount_controls,
            "requirements":obligations,"unresolved_postings_by_kind":unresolved,
            "zero_opening_residual":rational(&posted.sub(&expected_cash))}));
        failures |= !established || !matched || fee_assessment_failures != 0 || !obligations.is_empty()
            || !ledger.conflicts.is_empty() || statement_failures != 0;
    }
    if !errors.is_empty() { println!("{}", json!({"decode_error_channels":errors})); }
    if failures { return Err("original tape did not establish every supplied account from source-bound causes".to_owned()); }
    Ok(())
}
