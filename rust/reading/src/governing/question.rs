//! Compare the *question's* induced guard with the offered native claim.
//! Only after locating the entire operand from text do we compare against
//! the independently decoded threshold and the exact interval endpoints.
use crate::{
    formula::{Bindings, Statement, ValueExpr},
    rules::{order, Comparison},
};
use exact::{
    num::Q,
    payout::{End, Interval},
    schema::ParamValue,
};
use serde_json::{json, Value};
use std::ops::Range;
use view::{scoped_key, Listing};

pub struct Guard<'a> {
    pub operand: Range<usize>,
    pub subject: &'a str,
    pub context: (&'a str, &'a str),
    pub comparison: Comparison,
    pub cells: [bool; 3],
}
pub fn derive<'a>(text: &'a str, strike: &Q) -> Result<Guard<'a>, String> {
    let reading = order::read_inside(text, 0..text.len()).ok_or("no unique measured order")?;
    let [k] = reading.limits.as_slice() else {
        return Err("not a single threshold".into());
    };
    let op = k.order.ok_or("missing comparison")?;
    if &k.value != strike {
        return Err(format!(
            "operand differs at {}..{}",
            k.span.start, k.span.end
        ));
    }
    let context = (&text[..k.span.start], &text[k.span.end..]);
    // Evaluate a separating set for the ordered pair, including equality.
    // A calendar, previous observation or second endpoint is never inferred
    // from the number of times a digit string occurs in the question.
    let bit = |value| ValueExpr::Const { value };
    let guard = Statement::Predicate(op.select(
        ValueExpr::Input {
            name: reading.subject.into(),
        },
        bit(k.value.clone()),
        bit(Q::one()),
        bit(Q::zero()),
    ));
    let mut cells = [false; 3];
    for (i, x) in [strike.sub(&Q::one()), strike.clone(), strike.add(&Q::one())]
        .into_iter()
        .enumerate()
    {
        cells[i] =
            guard.evaluate(&Bindings::from([(reading.subject.to_owned(), x)]))? == Some(Q::one());
    }
    Ok(Guard {
        operand: k.span.clone(),
        subject: reading.subject,
        context,
        comparison: op,
        cells,
    })
}
fn term<'a>(listing: &'a Listing, name: &[u8]) -> Result<&'a ParamValue, String> {
    let mut values = listing
        .params
        .iter()
        .filter(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == name)
        .map(|p| &p.value);
    let first = values
        .next()
        .ok_or_else(|| format!("missing {}", String::from_utf8_lossy(name)))?;
    if values.any(|v| v != first) {
        return Err("competing declarations".into());
    }
    Ok(first)
}
pub(super) fn orientation(listing: &Listing) -> Result<bool, String> {
    let ParamValue::Quantity { quantity } = term(listing, b"side")? else {
        return Err("missing native orientation".into());
    };
    match (quantity.id().registry(), quantity.id().code()) {
        (b"side", b"YES") => Ok(true),
        (b"side", b"NO") => Ok(false),
        _ => Err("unbound orientation".into()),
    }
}
fn inspect(listing: &Listing, pays: &Interval) -> Result<Value, String> {
    let ParamValue::Inline { source, text } = term(listing, b"question")? else {
        return Err("question has no source".into());
    };
    let positive = orientation(listing)?;
    let (strike, native) = match (&pays.low, &pays.high) {
        (End::Unbounded, End::Open { value }) => (value, [true, false, false]),
        (End::Unbounded, End::Closed { value }) => (value, [true, true, false]),
        (End::Closed { value }, End::Unbounded) => (value, [false, true, true]),
        (End::Open { value }, End::Unbounded) => (value, [false, false, true]),
        _ => return Err("native region is not one ray".into()),
    };
    let raw = std::str::from_utf8(text.bytes()).map_err(|e| e.to_string())?;
    let g = derive(raw, strike)?;
    let cells = g.cells.map(|x| x == positive);
    let separating: Vec<_> = (0..3).filter(|&i| cells[i] != native[i]).collect();
    Ok(
        json!({"source":scoped_key(source.id()),"digest":view::source::sha256_digest(text.bytes()).bytes(),"text":raw,"operand":[g.operand.start,g.operand.end],"subject":g.subject,"native":native,"question":cells,"separating":separating}),
    )
}
/// An ordinal contrast, not a currency conversion, calendar equivalence,
/// forecast, eligibility decision or exclusion of discretionary outcomes.
pub fn audit(listing: &Listing, pays: &Interval) -> Value {
    match inspect(listing, pays) {
        Ok(v) => v,
        Err(reason) => json!({"error":reason}),
    }
}
