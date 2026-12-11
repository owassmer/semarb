//! Explicit control over a supplied, privately retained native capture. Missing input fails.
//! No archive, customer identifier, opening balance, or expected cash is embedded here.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use exact::certificate::{RejectReason, Verdict};
use exact::num::Q;
use intake::Fold;
use tape::record::{Direction, Envelope, Record, Seq};

fn envelope(index:usize, wall_ns:u64, record:Record) -> Result<Envelope,String> {
    let cut = u64::try_from(index).map_err(|_| "capture exceeds tape range")?
        .checked_add(1).ok_or("capture exceeds tape range")?;
    Ok(Envelope { seq:Seq(cut), stamp:tape::clock::Stamp {
        wall_ns:wall_ns.checked_add(cut).ok_or("receipt clock overflow")?, monotonic_ns:cut,
    }, record })
}

fn sourced_fold() -> Result<Fold,String> {
    let mut fold = Fold::new();
    fold.load_default_venue_terms().map_err(|_| "cannot load retained governing sources")?;
    Ok(fold)
}

fn requirement_label(required:&view::ConservationRequirement) -> &'static str {
    match required {
        view::ConservationRequirement::KeeperAttestation => "keeper attestation",
        view::ConservationRequirement::HistoryScopeDeclaration => "source scope",
        view::ConservationRequirement::InceptionCoverage { .. } => "inception coverage",
        view::ConservationRequirement::CompletePositionInventory => "position inventory",
        view::ConservationRequirement::RecordedOccurrence { .. } => "native occurrence",
        view::ConservationRequirement::OccurrenceEffectiveTime { .. } => "effective time",
        view::ConservationRequirement::RetainedOccurrenceSource { .. } => "native source",
        view::ConservationRequirement::ApplicablePostingTerm { .. } => "posting law",
        view::ConservationRequirement::RetainedDocument { .. } => "retained document",
        view::ConservationRequirement::ConflictingRecords { .. } => "conflicting records",
    }
}

fn main() -> Result<(),String> {
    let args:Vec<String> = std::env::args().collect();
    if args.len() < 7 {
        return Err("usage: reconstruct_capture MANIFEST ORIGIN ACCOUNT_ALIAS ASSET EXPECTED_CASH /native/path=rest/channel ...".to_owned());
    }
    let channels = args[6..].iter().map(|arg| {
        let (path,channel) = arg.split_once('=').ok_or("endpoint argument must be /native/path=rest/channel")?;
        if path.is_empty() || channel.is_empty() { return Err("endpoint and channel must be nonempty"); }
        Ok((path.to_owned(),channel.to_owned()))
    }).collect::<Result<Vec<_>,&str>>()?;
    let records = intake::archive::load_capture_manifest(Path::new(&args[1]), &args[2], &args[3], &channels)
        .map_err(|_| "cannot load supplied native manifest and all selected response bytes")?;
    if records.is_empty() { return Err("supplied manifest contains no selected responses".to_owned()); }
    let wall_ns = u64::try_from(SystemTime::now().duration_since(UNIX_EPOCH)
        .map_err(|_| "receipt clock precedes epoch")?.as_nanos()).map_err(|_| "receipt clock exceeds tape range")?;
    let asset = codec::num::asset(&args[4]);
    let expected = codec::num::parse_q_str("control", "expected", "cash", &args[5])
        .map_err(|_| "expected cash must be an exact decimal")?;
    let mut fold = sourced_fold()?;
    for (index,record) in records.iter().cloned().enumerate() {
        if fold.take(&envelope(index,wall_ns,record)?).decode_error.is_some() {
            return Err(format!("native archive decoding failed at selected response {}",index+1));
        }
    }
    fold.prepare_source_texts().map_err(|_| "source text preparation failed")?;
    let ledger = fold.view().account(&args[2], &args[3], &asset).ok_or("capture did not produce the selected asset account")?;
    let obligations = fold.view().account_conservation_obligations(&args[2], &args[3]);
    let mut kinds = BTreeMap::<&str,usize>::new();
    for obligation in &obligations { *kinds.entry(requirement_label(&obligation.required)).or_default() += 1; }
    let published_schedule_failures = ledger.fee_posting_inputs.keys().filter(|id| !matches!(
        fold.view().check_recorded_fee(ledger,id), Ok(Verdict::Established { .. })
    )).count();
    let fee_ids: BTreeSet<_> = ledger.fee_posting_inputs.keys()
        .chain(ledger.execution_fee_assessments.keys()).collect();
    let mut assessment_members = BTreeMap::new();
    let mut assessment_bases = BTreeMap::new();
    let mut assessment_failures = 0usize;
    let mut changed_fee_amounts_refuted = 0usize;
    for id in &fee_ids {
        let posting = ledger.postings.get(*id).ok_or("fee assessment omitted its original keeper posting")?;
        match fold.view().check_recorded_fee_assessment(ledger,id,&posting.amount) {
            Ok(assessment) if matches!(assessment.verdict,Verdict::Established { .. }) => {
                let scope = match assessment.scope {
                    view::FeeAssessmentScope::Execution => "execution",
                    view::FeeAssessmentScope::OrderedExecutions => "ordered executions",
                    view::FeeAssessmentScope::OrderTotal => "complete order total",
                };
                let basis = match assessment.basis {
                    view::FeeAssessmentBasis::PublishedSchedule => "published schedule",
                    view::FeeAssessmentBasis::IssuerStatement { .. } => "issuer statement",
                };
                *assessment_members.entry(scope).or_insert(0usize) += 1;
                *assessment_bases.entry(basis).or_insert(0usize) += 1;
                if !assessment.posting_ids.contains(id)
                    || assessment.posting_ids.iter().any(|member| !ledger.postings.contains_key(member)) {
                    return Err("fee assessment omitted an original keeper member".to_owned());
                }
                if matches!(fold.view().check_recorded_fee_assessment(ledger,id,
                    &posting.amount.add(&Q::one())),Ok(changed)
                        if matches!(changed.verdict,Verdict::Established { .. })) {
                    return Err("changed native fee amount was admitted".to_owned());
                }
                changed_fee_amounts_refuted += 1;
            }
            Ok(_) | Err(_) => assessment_failures += 1,
        }
    }
    println!("{}",serde_json::json!({"responses":records.len(),"cash_postings":ledger.postings.len(),
        "executions":ledger.fills.len(),"fee_postings":fee_ids.len(),
        "published_schedule_failures":published_schedule_failures,
        "fee_assessment_members":assessment_members,"fee_assessment_bases":assessment_bases,
        "fee_assessment_failures":assessment_failures,"changed_fee_amounts_refuted":changed_fee_amounts_refuted,
        "conflicts":ledger.conflicts.len(),"requirements":kinds,
        "expected_cash_equal":ledger.attested_total_cash.as_ref()==Some(&expected)}));
    if ledger.attested_total_cash.as_ref()!=Some(&expected) { return Err("keeper snapshot differs from supplied exact cash".to_owned()); }
    if !matches!(fold.view().check_account_conservation(&args[2],&args[3]),Verdict::Established { .. }) {
        return Err("normal Fold did not establish complete source-bound cash and position conservation".to_owned());
    }
    if assessment_failures!=0 || !ledger.conflicts.is_empty() || !obligations.is_empty() {
        return Err("source-bound reconstruction contains unresolved evidence or arithmetic".to_owned());
    }

    let mut changed = records[0].clone();
    let Record::Frame { payload, .. } = &mut changed else { return Err("capture was not a frame".to_owned()); };
    let mut wrapper:serde_json::Value = serde_json::from_slice(payload).map_err(|_| "invalid receipt")?;
    wrapper["response"] = serde_json::json!("{}");
    *payload = serde_json::to_vec(&wrapper).map_err(|_| "cannot encode changed-byte control")?;
    if sourced_fold()?.take(&envelope(0,wall_ns,changed)?).decode_error.is_none() {
        return Err("changed-byte adverse control was accepted".to_owned());
    }

    let mut current_balance = None;
    for record in &records {
        let Record::Frame { payload, .. } = record else { return Err("capture was not a frame".to_owned()); };
        let wrapper:serde_json::Value = serde_json::from_slice(payload).map_err(|_| "invalid receipt")?;
        let channel = wrapper["channel"].as_str().ok_or("receipt omitted channel")?;
        let payload = wrapper["response"].as_str().ok_or("receipt omitted response")?.as_bytes();
        let events = codec::decode_frame(&args[2],channel,&args[3],1,payload).map_err(|_| "cannot decode original balance control")?;
        if events.iter().any(|event| matches!(event,view::Event::BalanceAttested { asset:found,.. } if found==&asset)) {
            current_balance=Some(Record::Frame { stream_id:1,origin:args[2].clone(),channel:channel.to_owned(),
                account:args[3].clone(),direction:Direction::In,kind:200,payload:payload.to_vec() });
        }
    }
    let mut stale_control = sourced_fold()?;
    let balance = current_balance.ok_or("archive has no native balance observation for adverse control")?;
    if stale_control.take(&envelope(0,wall_ns,balance)?).decode_error.is_some() { return Err("cannot decode current observation control".to_owned()); }
    for (index,record) in records.iter().cloned().enumerate() {
        if stale_control.take(&envelope(index+1,wall_ns,record)?).decode_error.is_some() { return Err("archive failed during stale-observation control".to_owned()); }
    }
    stale_control.prepare_source_texts().map_err(|_| "source text preparation failed")?;
    let current = stale_control.view().account(&args[2],&args[3],&asset).ok_or("current balance control disappeared")?;
    if current.attested_cut!=Some(1) || !matches!(current.check_inception_cash(),Verdict::Rejected { reason:RejectReason::IncompleteHistory }) {
        return Err("historical capture incorrectly covered a later balance observation".to_owned());
    }
    println!("complete conservation established; changed bytes rejected; historical observation cannot cover a later balance");
    Ok(())
}
