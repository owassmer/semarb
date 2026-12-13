//! Pinned, read-only verifier worker. Input is a locator, never a policy or a
//! caller's verdict. A corrupt prefix ends the process instead of being skipped.
use super::ExecutionJournal;
use crate::economic::EconomicDecision;
use crate::economic::policy::{successor, ImmediateCommand};
use intake::admission::{Certificate, PROTOCOL};
use intake::execution::{DecisionKey, Manifest};
use serde_json::{json, Value};
use std::{
    io::{BufRead, Write},
    path::Path,
};

pub(super) struct Approval {
    pub(super) standing: Option<std::sync::Arc<successor::Standing>>,
    pub(super) commands: Vec<ImmediateCommand>,
    pub(super) arm: crate::settlement::arm::PublicArm,
    pub(super) manifest: Manifest,
    pub(super) certificate: Value,
    pub(super) sources: intake::admission::Sources,
    pub(super) horizon_ns: u64,
    pub(super) treatment: [u8; 32],
    pub(super) start_ns: u64,
    pub(super) mass: exact::num::Q,
}

impl Approval {
    pub(super) fn opens_trial(&self)->bool {
        self.commands.iter().all(|c| matches!(c,ImmediateCommand::Submit))
    }
}

/// Called only after byte equality with the independently rebuilt decision.
/// This is not a decoder for an untrusted client's claimed decision JSON.
pub(super) fn checked(
    d: &EconomicDecision,
    key: &DecisionKey,
    cursor: &crate::persistence::DecisionCursor,
    feedback:&super::Feedback,
) -> Result<Option<Approval>, String> {
    if !d.admitted {
        return Ok(None);
    }
    if d.cut != key.cut
        || d.selected.is_empty()
        || !d.selected_declarations.is_empty()
        || d.failure.is_some()
        || !d.admission_reasons.is_empty()
    {
        return Err("inconsistent admission".into());
    }
    let value = d.outcome_json();
    let m: Manifest =
        serde_json::from_value(value["execution"].clone()).map_err(|e| e.to_string())?;
    m.validate()?;
    let c: Certificate =
        serde_json::from_value(value["certificate"].clone()).map_err(|e| e.to_string())?;
    if m.legs.len() != d.selected.len()
        || c.wires.len() != m.legs.len()
        || m.legs
            .iter()
            .zip(&d.selected)
            .any(|(l, o)| l.id != o.id || l.origin != o.origin || l.account != o.account)
    {
        return Err("unbound executable roster".into());
    }
    let active = d.activation.as_ref().ok_or("no physical action certificate")?;
    active.identified.check()?;
    let current = cursor.verified_view(key.cut)?;
    let clock = cursor.verified_clock(key.cut)?;
    if active.successor() {
        successor::verify(current,feedback,d,active,key,clock)?;
        let transfer=&active.identified.transport;
        return Ok(Some(Approval {
            standing:None,commands:active.commands.clone(),
            horizon_ns:transfer.horizon,start_ns:transfer.start,mass:transfer.mass.clone(),
            treatment:active.treatment,arm:active.arm.clone(),manifest:m,
            certificate:value["certificate"].clone(),sources:c.sources,
        }));
    }
    let p = d
        .intervention
        .as_ref()
        .ok_or("no replayed intervention")?
        .release
        .as_ref()
        .map_err(Clone::clone)?;
    proposer::growth::verify_recovery(
        &p.policy.model,
        &p.solution.right_censored,
        &p.solution,
        &p.policy.maximum_gap,
    )
    .map_err(|e| e.to_string())?;
    active.verify_policy(p, current, clock)?;
    let bound = &active.identified.bound;
    if !active.identified.beats_hold()
        || intake::forecast::number(&c.lower)? != bound.positive_lower
        || intake::forecast::number(&c.relative_lower)? != bound.relative_lower
        || m.deadline_monotonic_ns > active.identified.transport.deadline
    {
        return Err("missing paired improvement over holding".into());
    }
    use crate::settlement::arm::Instruction;
    let arm = active.arm.recorded(key)?;
    let choice = p.program(active.program)?;
    if choice.instructions.len() != d.selected.len()
        || choice.instructions.iter().zip(&d.selected).any(|(i, o)| {
            i.native_id != o.id
                || i.origin != o.origin
                || i.account != o.account
                || i.listing != view::scoped_key(o.listing.id())
                || i.buy != (o.side == exact::schema::Side::Buy)
                || i.quantity != o.quantity
                || i.maximum_debit != o.worst_debit
                || i.limit != o.limit_price
        })
    {
        return Err("policy and actual economic selection differ".into());
    }
    let public = choice
        .instructions
        .iter()
        .map(|i| Instruction {
            origin: i.origin.clone(),
            listing: i.listing.clone(),
            buy: i.buy,
            quantity: i.quantity.clone(),
            limit: i.limit.clone(),
            condition: i.condition.clone(),
            reduce_only: i.reduce_only,
            book_seq: i.book_seq,
        })
        .collect::<Vec<_>>();
    if !arm.matches(&public) || c != active.certificate || c.sources.tape != key.tape
        || c.sources.program != active.program || c.sources.realization != arm.realization()
        || c.sources.prefix(Some(c.run_seq),Some(c.word_seq),key.cut)? != m.prefix {
        return Err("different public arm".into());
    }
    // The pinned worker independently reconstructed this complete input
    // when it replayed the decision. Never substitute another ordinal map.
    let wires = crate::economic::release::Valuation::encode(
        &active.input,
        current,
        choice,
        &m.prefix,
        m.deadline_monotonic_ns,
    )?;
    if !wires
        .iter()
        .map(|b| tape::blob::sha256_bytes(b))
        .eq(m.legs.iter().map(|l| l.wire_sha256))
        || wires
            .iter()
            .zip(&c.wires)
            .any(|(raw, v)| !matches!(serde_json::to_vec(v),Ok(bytes) if &bytes==raw))
    {
        return Err("arm wire mismatch".into());
    }
    let transport = &active.identified.transport;
    Ok(Some(Approval {
        standing:active.standing(key,p,&d.selected)?,
        commands:active.commands.clone(),
        horizon_ns: transport.horizon,
        treatment: active.treatment,
        start_ns: transport.start,
        mass: transport.mass.clone(),
        arm,
        manifest: m,
        certificate: value["certificate"].clone(),
        sources: c.sources,
    }))
}

fn line(writer: &mut impl Write, value: &Value) -> Result<(), String> {
    serde_json::to_writer(&mut *writer, value).map_err(|e| e.to_string())?;
    writer
        .write_all(b"\n")
        .and_then(|_| writer.flush())
        .map_err(|e| e.to_string())
}

pub fn serve(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let (hash, _) = tape::sha256::hash_file(&exe).map_err(|e| e.to_string())?;
    let mut journal = ExecutionJournal::open(tape, archive, blobs)?;
    let mut input = std::io::stdin().lock();
    let mut output = std::io::stdout().lock();
    line(&mut output, &json!({"ready":PROTOCOL,"binary_sha256":hash}))?;
    let mut request = Vec::new();
    loop {
        request.clear();
        if input
            .read_until(b'\n', &mut request)
            .map_err(|e| e.to_string())?
            == 0
        {
            return Ok(());
        }
        if request.pop() != Some(b'\n') {
            return Err("truncated admission request".into());
        }
        if let Ok(cut) = serde_json::from_slice::<u64>(&request) {
            journal.advance_prefix(cut)?;
            line(&mut output, &json!(cut))?;
            continue;
        }
        let key: DecisionKey = serde_json::from_slice(&request).map_err(|e| e.to_string())?;
        line(&mut output, &journal.verify_request(&key)?)?;
    }
}
