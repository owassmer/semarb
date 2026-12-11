//! Check a declared cumulative fee bound on original native execution prefixes.
//! The cap is a support enclosure. Historical assessments are checked separately against
//! their original source authority; this control makes no account-conservation claim.
//! Captures, account identifiers and source amounts are supplied privately at invocation.

use std::collections::BTreeMap;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::{Occurrence, check_execution_quantity};
use exact::fee_expression::{
    CumulativeFeeTotalsExpressions, FeeFillExpressions, compile_cumulative_fee_cap,
};
use exact::fees::{FeeSchedule, raw_quadratic_fee};
use exact::num::{Cmp, Q, Sign};
use exact::opt::Opt;
use intake::Fold;
use tape::record::{Envelope, Record, Seq};
use view::terms::OrderFeeFoldSpec;

fn envelope(index: usize, wall_ns: u64, record: Record) -> Result<Envelope, String> {
    let cut = u64::try_from(index)
        .map_err(|_| "capture exceeds tape range")?
        .checked_add(1)
        .ok_or("capture exceeds tape range")?;
    Ok(Envelope {
        seq: Seq(cut),
        stamp: tape::clock::Stamp {
            wall_ns: wall_ns.checked_add(cut).ok_or("receipt clock overflow")?,
            monotonic_ns: cut,
        },
        record,
    })
}

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}

fn compare(left: &Q, right: &Q) -> std::cmp::Ordering {
    match left.compare(right) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 6 {
        return Err("usage: verify_fee_caps MANIFEST ORIGIN ACCOUNT_ALIAS ASSET /native/path=rest/channel ...".to_owned());
    }
    let channels = args[5..]
        .iter()
        .map(|arg| {
            let (path, channel) = arg
                .split_once('=')
                .ok_or("endpoint argument must be /native/path=rest/channel")?;
            if path.is_empty() || channel.is_empty() {
                return Err("endpoint and channel must be nonempty");
            }
            Ok((path.to_owned(), channel.to_owned()))
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let records =
        intake::archive::load_capture_manifest(Path::new(&args[1]), &args[2], &args[3], &channels)
            .map_err(|_| "cannot load original manifest and complete selected responses")?;
    if records.is_empty() {
        return Err("supplied manifest contains no selected responses".to_owned());
    }
    let wall_ns = u64::try_from(
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|_| "receipt clock precedes epoch")?
            .as_nanos(),
    )
    .map_err(|_| "receipt clock exceeds tape range")?;
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .map_err(|_| "cannot load retained governing sources")?;
    for (index, record) in records.iter().cloned().enumerate() {
        if fold
            .take(&envelope(index, wall_ns, record)?)
            .decode_error
            .is_some()
        {
            return Err(format!(
                "native decoding failed at selected response {}",
                index + 1
            ));
        }
    }
    let asset = codec::num::asset(&args[4]);
    let ledger = fold
        .view()
        .account(&args[2], &args[3], &asset)
        .ok_or("capture has no selected account")?;
    if !ledger.conflicts.is_empty() {
        return Err("capture has conflicting native facts".to_owned());
    }
    let mut orders = BTreeMap::<&str, Vec<(&view::FeePostingInputs, &Q)>>::new();
    for row in ledger.fee_posting_inputs.values() {
        let cumulative = row
            .cumulative_quantity
            .as_ref()
            .ok_or("native cumulative execution quantity is required for this control")?;
        orders
            .entry(&row.order_id)
            .or_default()
            .push((row, cumulative));
    }
    if orders.is_empty() {
        return Err("capture has no native fee assessments".to_owned());
    }
    let mut checked = 0usize;
    let mut adverse = 0usize;
    let mut issuer_assessments = 0usize;
    let mut assessment_mutations = 0usize;
    let mut schedule_refuted_members = 0usize;
    let mut schedule_unknown_members = 0usize;
    for rows in orders.values_mut() {
        rows.sort_by(|left, right| compare(left.1, right.1));
        let mut raw = Q::zero();
        let mut collected = Q::zero();
        let mut quantities = Vec::new();
        let mut prior_terms = None;
        for (row, cumulative) in rows {
            let fill = ledger
                .fills
                .get(&row.record_id)
                .ok_or("missing native execution")?;
            if fill.order_id != row.order_id
                || fill.listing != row.listing
                || fill.qty != row.quantity
                || fill.price != row.native_price
            {
                return Err("fee member differs from original native execution".to_owned());
            }
            if !ledger
                .occurrence_sources
                .get(&row.occurrence_id)
                .is_some_and(|sources| {
                    sources.iter().any(|source| {
                        source.record_id == row.record_id
                            && fold.view().has_retained_source(&source.source)
                    })
                })
            {
                return Err("native fee source bytes are not retained".to_owned());
            }
            quantities.push(row.quantity.clone());
            if !matches!(
                check_execution_quantity(cumulative, &quantities),
                Verdict::Established { .. }
            ) {
                return Err("retained executions do not establish this native prefix".to_owned());
            }
            let terms = fold.view().resolve_fee_terms(ledger, row)?;
            let OrderFeeFoldSpec::CumulativeCap {
                rounding, quantum, ..
            } = &terms.order_fold
            else {
                return Err("selected fee does not declare a cumulative cap".to_owned());
            };
            let current_terms = (
                *rounding,
                quantum.clone(),
                terms.full_payout.clone(),
                row.listing.clone(),
            );
            if prior_terms
                .as_ref()
                .is_some_and(|previous| previous != &current_terms)
            {
                return Err("native order crosses different cumulative fee units".to_owned());
            }
            prior_terms = Some(current_terms);
            let rate = match &terms.fee {
                FeeSchedule::Zero => Q::zero(),
                FeeSchedule::QuadraticCumulative {
                    rate,
                    rounding: schedule_rounding,
                    quantum: schedule_quantum,
                    ..
                } if schedule_rounding == rounding && schedule_quantum == quantum => rate.clone(),
                FeeSchedule::PerContract { .. }
                | FeeSchedule::Notional { .. }
                | FeeSchedule::Quadratic { .. }
                | FeeSchedule::QuadraticCumulative { .. }
                | FeeSchedule::QuadraticAccumulator { .. }
                | FeeSchedule::FlatTicket { .. }
                | FeeSchedule::MinTicketPerContract { .. }
                | FeeSchedule::MinTicketNotional { .. }
                | FeeSchedule::TieredNotional { .. }
                | FeeSchedule::CarryFinancing { .. } => {
                    return Err(
                        "cumulative cap lacks its applicable quadratic source rate".to_owned()
                    );
                }
            };
            let posting = ledger
                .postings
                .get(&row.posting_id)
                .ok_or("missing native fee posting")?;
            let charge = posting.amount.neg();
            let assessment = fold.view().check_recorded_fee_assessment(
                ledger,
                &row.posting_id,
                &posting.amount,
            )?;
            if !matches!(assessment.verdict, Verdict::Established { .. }) {
                return Err("native fee fails its original source assessment".to_owned());
            }
            if matches!(
                assessment.basis,
                view::FeeAssessmentBasis::IssuerStatement { .. }
            ) {
                issuer_assessments += 1;
            }
            if !matches!(
                fold.view()
                    .check_recorded_fee_assessment(
                        ledger,
                        &row.posting_id,
                        &posting.amount.sub(&Q::one()),
                    )?
                    .verdict,
                Verdict::Refuted { .. }
            ) {
                return Err("changed fee amount was accepted by the original assessment".to_owned());
            }
            assessment_mutations += 1;
            match fold.view().check_recorded_fee(ledger, &row.posting_id) {
                Ok(Verdict::Established { .. }) => {}
                Ok(Verdict::Refuted { .. }) => schedule_refuted_members += 1,
                Ok(Verdict::Rejected { .. }) | Err(_) => schedule_unknown_members += 1,
            }
            let Opt::Some { value: program } = compile_cumulative_fee_cap(
                &rate,
                *rounding,
                quantum,
                &terms.full_payout,
                &FeeFillExpressions {
                    quantity: input(0),
                    yes_price: input(1),
                    outlay_price: input(2),
                },
                &CumulativeFeeTotalsExpressions {
                    raw: input(3),
                    collected: input(4),
                },
                &input(5),
            ) else {
                return Err("source fee cap failed static validation".to_owned());
            };
            let occurrence = Occurrence {
                id: row.occurrence_id,
                inputs: vec![
                    row.quantity.clone(),
                    row.yes_price.clone(),
                    row.outlay_price.clone(),
                    raw.clone(),
                    collected.clone(),
                    charge.clone(),
                ],
            };
            if program
                .fee
                .domain
                .iter()
                .any(|condition| condition.eval(&occurrence).is_negative())
            {
                return Err("original native fee is outside its declared cumulative cap".to_owned());
            }
            let Opt::Some { value: raw_fill } =
                raw_quadratic_fee(&rate, &row.quantity, &row.yes_price, &terms.full_payout)
            else {
                return Err("native execution fails the quadratic fee source domain".to_owned());
            };
            let next_raw = raw.add(&raw_fill);
            let next_collected = collected.add(&charge);
            let cap = rounding.apply(quantum, &next_raw);
            if program.fee.charge.eval(&occurrence) != charge
                || program.next_raw.eval(&occurrence) != next_raw
                || program.next_collected.eval(&occurrence) != next_collected
                || program.rounded_cap.eval(&occurrence) != cap
            {
                return Err(
                    "compiled source cap differs from the independent exact recurrence".to_owned(),
                );
            }
            let mut changed = occurrence;
            changed.inputs[5] = cap.sub(&collected).add(&Q::Of {
                sign: Sign::Pos,
                size: quantum.clone(),
            });
            if !program
                .fee
                .domain
                .iter()
                .any(|condition| condition.eval(&changed).is_negative())
            {
                return Err("fee above the original prefix cap was accepted".to_owned());
            }
            raw = next_raw;
            collected = next_collected;
            checked += 1;
            adverse += 1;
        }
    }
    println!(
        "{}",
        serde_json::json!({"responses":records.len(), "orders":orders.len(),
        "native_prefixes":checked, "changed_charges_rejected":adverse,
        "issuer_assessed_members":issuer_assessments,
        "changed_assessment_amounts_rejected":assessment_mutations,
        "members_in_schedule_refuted_orders":schedule_refuted_members,
        "members_in_schedule_unresolved_orders":schedule_unknown_members,
        "scope":"declared cumulative cap and original historical assessment; no account-conservation claim"})
    );
    Ok(())
}
