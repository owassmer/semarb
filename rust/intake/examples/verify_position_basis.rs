//! Original PMUS intent-history control for the separately retained complementary claim basis.
//! The private archive is supplied explicitly; an absent input or a partial history fails.

use std::collections::BTreeMap;
use std::path::Path;

use exact::certificate::Verdict;
use exact::conservation::{check_posting_term, sum_postings, TermPosting};
use exact::instant::UtcInstant;
use exact::num::Q;
use serde_json::Value;
use tape::record::{Envelope, Record, Seq};

const ORIGIN: &str = "polymarket-us";
const ACCOUNT: &str = "original-basis-control";

fn field<'a>(value: &'a Value, name: &str) -> Result<&'a str, String> {
    value.get(name).and_then(Value::as_str).filter(|value| !value.is_empty())
        .ok_or_else(|| format!("native basis control missing {name}"))
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    if args.len() != 2 { return Err("usage: verify_position_basis ORIGINAL_PMUS_MANIFEST".to_owned()); }
    let channels = [("/v1/account/balances".to_owned(), "rest/balances".to_owned()),
        ("/v1/portfolio/positions".to_owned(), "rest/positions".to_owned()),
        ("/v1/portfolio/activities".to_owned(), "rest/activities".to_owned())];
    let records = intake::archive::load_capture_manifest(Path::new(&args[1]), ORIGIN, ACCOUNT, &channels)
        .map_err(|_| "cannot read the supplied original capture and all response bytes")?;
    if records.is_empty() { return Err("native capture is empty".to_owned()); }
    let mut fold = intake::Fold::new();
    fold.load_default_venue_terms().map_err(|_| "original source bundle failed to load")?;
    fold.prepare_source_texts().map_err(|_| "source text preparation failed")?;
    let mut raw: BTreeMap<String, (String, UtcInstant, Q)> = BTreeMap::new();
    let mut resolutions = Vec::new();
    for (index, record) in records.iter().enumerate() {
        let Record::Frame { payload, .. } = record else { return Err("original capture is not a native frame".to_owned()); };
        let receipt: Value = serde_json::from_slice(payload).map_err(|_| "invalid original capture receipt")?;
        let response: Value = serde_json::from_str(field(&receipt, "response")?).map_err(|_| "invalid original response JSON")?;
        if let Some(activities) = response.get("activities").and_then(Value::as_array) {
            for activity in activities {
                if activity.get("type").and_then(Value::as_str) == Some("ACTIVITY_TYPE_TRADE") {
                    let trade = activity.get("trade").ok_or("original trade is absent")?;
                    let aggressor = trade.get("isAggressor").and_then(Value::as_bool).ok_or("original ownership flag is absent")?;
                    let (side, execution) = if aggressor { ("aggressor", "aggressorExecution") } else { ("passive", "passiveExecution") };
                    let execution = trade.get(execution).ok_or("original execution is absent")?;
                    let id = field(execution, "id")?.to_owned();
                    let quantity = codec::num::parse_q_value(ORIGIN, "control", "qtyDecimal", trade.get("qtyDecimal").ok_or("original quantity is absent")?)
                        .map_err(|_| "original quantity is not exact")?;
                    let intent = field(trade.get(side).ok_or("original order side absent")?, "intent")?;
                    let basis = match intent {
                        "ORDER_INTENT_BUY_SHORT" => quantity,
                        "ORDER_INTENT_SELL_SHORT" => quantity.neg(),
                        "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_SELL_LONG" => Q::zero(),
                        _ => return Err("native order intent is outside the source control grammar".to_owned()),
                    };
                    let at = codec::num::parse_rfc3339(ORIGIN, field(execution, "transactTime")?).ok_or("invalid native execution time")?;
                    if raw.insert(id, (field(trade, "marketSlug")?.to_owned(), at, basis)).is_some() {
                        return Err("original control has duplicate native executions".to_owned());
                    }
                } else if activity.get("type").and_then(Value::as_str) == Some("ACTIVITY_TYPE_POSITION_RESOLUTION") {
                    let resolution = activity.get("positionResolution").ok_or("original resolution is absent")?;
                    let at = codec::num::parse_rfc3339(ORIGIN, field(resolution, "updateTime")?).ok_or("invalid original resolution time")?;
                    resolutions.push((field(resolution, "marketSlug")?.to_owned(), at));
                }
            }
        }
        let cut = u64::try_from(index).map_err(|_| "capture cut overflow")?.checked_add(1).ok_or("capture cut overflow")?;
        if let Some(error) = fold.take(&Envelope { seq: Seq(cut), stamp: tape::clock::now(), record: record.clone() }).decode_error {
            return Err(format!("original capture failed: {}", error.detail));
        }
    }
    let positions = fold.view().account_positions(ORIGIN, ACCOUNT).ok_or("original position inventory absent")?;
    let mut executions = 0usize;
    let mut nonzero = 0usize;
    for input in positions.posting_inputs.values().filter(|input| input.kind == "execution_position") {
        let (listing, _, expected) = raw.get(&input.record_id).ok_or("compiled execution is absent from original native history")?;
        if input.listing.id().code() != listing.as_bytes() { return Err("source basis lost its original listing identity".to_owned()); }
        let mut basis = input.clone();
        basis.kind = "position_basis".to_owned();
        let (occurrence, term, _) = fold.view().bind_posting_inputs(ORIGIN, &basis).ok_or("original basis law did not bind")?;
        if !matches!(check_posting_term(&TermPosting { occurrence_id: occurrence.id, term_id: term.id, amount: expected.clone() },
            &occurrence, &term), Verdict::Established { .. }) { return Err("compiled basis differs from native NO acquisition/disposal quantity".to_owned()); }
        if !matches!(check_posting_term(&TermPosting { occurrence_id: occurrence.id, term_id: term.id, amount: expected.add(&Q::one()) },
            &occurrence, &term), Verdict::Refuted { .. }) { return Err("changed basis amount was not refuted".to_owned()); }
        executions += 1;
        nonzero += usize::from(!expected.is_zero());
    }
    if executions == 0 || executions != raw.len() || nonzero == 0 { return Err("original basis control omitted native executions or NO intents".to_owned()); }
    for (listing, at) in &resolutions {
        let prior: Vec<_> = raw.values().filter(|(candidate, time, _)| candidate == listing && time.strictly_before(at))
            .map(|(_, _, quantity)| quantity.clone()).collect();
        if raw.values().any(|(candidate, time, quantity)| candidate == listing && time == at && !quantity.is_zero())
            || !sum_postings(&prior).is_zero() { return Err("original resolution did not occur after closure of its prepaid NO basis".to_owned()); }
    }
    let mut bases = 0usize;
    for position in positions.positions.values() {
        let expected = sum_postings(&raw.values().filter(|(listing, _, _)| position.listing.id().code() == listing.as_bytes())
            .map(|(_, _, quantity)| quantity.clone()).collect::<Vec<_>>());
        let basis = fold.view().position_basis(ORIGIN, ACCOUNT, &position.listing, "position_basis")
            .ok_or("complete source history did not establish the original position basis")?;
        if basis.quantity != expected || Some(basis.attestation_cut) != positions.covered_inventory_cut
            || basis.sources.is_empty() || basis.sources.iter().any(|source| !fold.view().has_retained_source(source)) {
            return Err("position basis lost native quantity, cut or source lineage".to_owned());
        }
        bases += 1;
    }
    println!("responses={}; original_execution_basis_checks={executions}; nonzero_NO_intents={nonzero}; changed_basis_amounts_refuted={executions}; original_resolution_prefixes={}; complete_listing_bases={bases}", records.len(), resolutions.len());
    Ok(())
}
