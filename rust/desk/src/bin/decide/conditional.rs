//! Bind conditional entries to the exact market snapshot used to fund them.
//! Replay restores only the physical cell address from the WAL. The price,
//! epoch, source, clock and dependency order come from the replayed market.
use super::{reaction, validity_ns, Made};
use desk::hot_path::market::{Bindings, Dependency, Input, Publication};
use desk::outcome::menu::{book_liveness_map, book_observed_ns};
use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use view::{Act, DecisionRef, GuardSource, Market, OrderRequest};

#[derive(Serialize, Deserialize)]
struct Address {
    run: u64,
    slot: u32,
    stream: Option<u64>,
    sequence: u64,
}

impl Address {
    fn from_input(d: &Dependency) -> Self {
        Self {
            run: d.publication.run,
            slot: d.publication.slot,
            stream: d.publication.stream_id,
            sequence: d.sequence,
        }
    }

    fn replay(
        &self,
        market: &Market,
        source: &GuardSource,
        decision: &DecisionRef,
        age: u64,
    ) -> Result<Dependency, String> {
        let (receipt, stamp, input) = match source {
            GuardSource::Book { origin, listing } => {
                let book = market.book(origin, listing).ok_or("missing cited depth")?;
                if (book.stream_id != 0).then_some(book.stream_id) != self.stream {
                    return Err("cited book has a different stream".into());
                }
                (book.cut, book.updated_at, Input::Book { epoch: book.epoch })
            }
            GuardSource::Stream { party, quantity } => {
                let tick = reaction::measurement(market, party, quantity)?;
                (
                    tick.cut,
                    tick.stamp,
                    Input::series(tick.stream_label.clone(), tick.valid_at.as_ref())?,
                )
            }
        };
        Ok(Dependency {
            source: source.clone(),
            publication: Publication {
                run: self.run,
                slot: self.slot,
                stream_id: self.stream,
                generation: decision.cut,
                version: decision.menu,
                cut: receipt.checked_add(1).ok_or("market receipt overflow")?,
                stamp,
            },
            sequence: self.sequence,
            input,
            max_age_ns: age,
        })
    }
}

// Cancellations remain immediately dispatchable. Every entry in the
// conditional portfolio has already competed in the same funding rows.
fn entries(made: &Made) -> impl Iterator<Item = &OrderRequest> {
    made.requests
        .iter()
        .filter(|r| matches!(r.act, Act::Enter { .. } | Act::RfqQuote { .. }))
}

fn dependencies(
    made: &Made,
    liveness: &BTreeMap<(String, u64), u64>,
    mut lookup: impl FnMut(&GuardSource, &DecisionRef, u64) -> Result<Dependency, String>,
) -> Result<Vec<Dependency>, String> {
    let mut inputs: Vec<Dependency> = Vec::new();
    let observed = made.record["evidence"]["market"]["monotonic_ns"].as_u64();
    for request in entries(made) {
        let decision = request.decision.as_ref().ok_or("entry missing decision")?;
        let age = validity_ns(!matches!(request.act, Act::Enter { immediate: false, .. }));
        let mut require = |source: &GuardSource| -> Result<(), String> {
            if let Some(d) = inputs.iter_mut().find(|d| d.source == *source) {
                d.max_age_ns = d.max_age_ns.min(age);
                return Ok(());
            }
            let input = lookup(source, decision, age)?;
            // The decision cut and chain are custody's. Market receipts
            // may run ahead independently but must already have been seen.
            if observed.is_some_and(|end| input.publication.stamp.monotonic_ns > end)
                || (observed.is_none() && input.publication.cut > decision.cut)
            {
                return Err("entry trigger changed during valuation".into());
            }
            inputs.push(input);
            Ok(())
        };
        for guard in &request.guards {
            require(&guard.source)?;
        }
        if let Act::Enter {
            listing,
            immediate: true,
            ..
        } = &request.act
        {
            require(&GuardSource::Book {
                origin: request.origin.clone(),
                listing: listing.clone(),
            })?;
        }
    }
    // Combine the base windows before translating from the stream clock to
    // the raw publication clock. A shared depth/guard must use the tighter one.
    for input in &mut inputs {
        bind_freshness(input, liveness, observed)?;
    }
    Ok(inputs)
}

fn bind_freshness(
    input: &mut Dependency,
    liveness: &BTreeMap<(String, u64), u64>,
    cut_ns: Option<u64>,
) -> Result<(), String> {
    let GuardSource::Book { origin, .. } = &input.source else {
        return Ok(());
    };
    let Some(stream) = input.publication.stream_id else {
        return Ok(());
    };
    let raw = input.publication.stamp.monotonic_ns;
    let observed = book_observed_ns(liveness, origin, stream, raw);
    if cut_ns.is_some_and(|cut| observed > cut) {
        return Err("book continuity observed after valuation".into());
    }
    // Keep the original stamp for the cell identity check at exercise.
    // The request's absolute grant still caps every later publication.
    let deadline = observed.checked_add(input.max_age_ns).ok_or("book deadline overflow")?;
    input.max_age_ns = deadline.checked_sub(raw).ok_or("book clock regressed")?;
    Ok(())
}

fn commit(made: &mut Made, inputs: &[Dependency], grants: &[Value]) -> Result<(), String> {
    let authorizations = made.record["authorizations"]
        .as_array_mut()
        .ok_or("missing grants")?;
    let mut replacement = grants.iter();
    for (request, grant) in made.requests.iter().zip(authorizations) {
        if matches!(request.act, Act::Enter { .. } | Act::RfqQuote { .. }) {
            *grant = replacement
                .next()
                .ok_or("missing conditional grant")?
                .clone();
        }
    }
    if replacement.next().is_some() {
        return Err("unassigned conditional grant".into());
    }
    let addresses: Vec<_> = inputs.iter().map(Address::from_input).collect();
    made.record["market_cells"] = json!(addresses);
    Ok(())
}

pub(super) fn prepare(
    made: &mut Made,
    market: &mut intake::markets::Markets,
    snapshot: &mut reaction::Snapshot,
) -> Result<(), String> {
    let orders: Vec<_> = entries(made).cloned().collect();
    if orders.is_empty() {
        return Ok(());
    }
    let inputs = dependencies(made, &snapshot.liveness, |source, decision, age| {
        snapshot
            .priced(source, decision.cut, decision.menu, age)
            .map_err(str::to_owned)
    })?;
    let plan = reaction::Plan::prepare(snapshot, orders, &inputs, market)?;
    commit(made, &inputs, plan.authorizations())?;
    made.requests
        .retain(|r| !matches!(r.act, Act::Enter { .. } | Act::RfqQuote { .. }));
    made.plan = Some(plan);
    Ok(())
}

pub(super) fn replay(made: &mut Made, market: &Market, cells: &Value) -> Result<(), String> {
    let addresses: Vec<Address> =
        serde_json::from_value(cells.clone()).map_err(|e| e.to_string())?;
    let mut addresses = addresses.iter();
    let inputs = dependencies(made, &book_liveness_map(market), |source, decision, age| {
        addresses
            .next()
            .ok_or("missing market citation")?
            .replay(market, source, decision, age)
    })?;
    if addresses.next().is_some() || inputs.is_empty() {
        return Err("unconsumed conditional citations".into());
    }
    let mut bindings = Bindings::new();
    let mut grants = Vec::new();
    for order in entries(made) {
        bindings.bind(order, &inputs)?;
        grants.push(bindings.authorization(&order.client_order_id)?.0);
    }
    commit(made, &inputs, &grants)
}
