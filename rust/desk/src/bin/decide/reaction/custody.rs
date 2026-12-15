//! A durable decision supersedes its predecessor. Only custody's response
//! to its exact ordered templates can arm any of the new alternatives.
use super::{template, Activation, Handle, Plan};
use intake::execution::GrantReady;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::atomic::Ordering,
    time::Duration,
};
use tape::submission::Submitter;
use view::{Act, OrderRequest};

#[derive(serde::Serialize)]
struct Prepare<'a> {
    kind: &'static str,
    seq: u64,
    requests: &'a [Vec<u8>],
}

pub(super) fn membership(
    cut: u64,
    seq: u64,
    orders: &[OrderRequest],
    ack: &GrantReady,
) -> Result<BTreeMap<u64, bool>, String> {
    if ack.seq != seq
        || ack.through <= seq
        || seq < cut
        || usize::try_from(ack.orders).map_err(|_| "custody order count overflow")? != orders.len()
    {
        return Err("custody readiness cites another decision or prefix".into());
    }
    let mut ready: BTreeSet<_> = ack.ready.iter().collect();
    if ready.len() != ack.ready.len() || ready.len() + ack.failed.len() != orders.len() {
        return Err("custody readiness has inconsistent membership".into());
    }
    let mut columns = BTreeMap::new();
    let mut failed = BTreeSet::new();
    for order in orders {
        let decision = order.decision.as_ref().ok_or("order without a decision")?;
        let id = &order.client_order_id;
        let admitted = ready.remove(id);
        if decision.cut != cut
            || ack.failed.contains_key(id) == admitted
            || (!admitted && !failed.insert(id))
        {
            return Err("unknown or repeated custody order".into());
        }
        if columns
            .insert(decision.alternative, admitted)
            .is_some_and(|previous| previous != admitted)
        {
            return Err("partial custody readiness for a single alternative".into());
        }
    }
    if !ready.is_empty() || failed.len() != ack.failed.len() {
        return Err("custody readiness includes a foreign order".into());
    }
    Ok(columns)
}

impl Handle {
    pub(crate) fn prepare_grant(
        &self,
        recorded: &str,
        requests: &[OrderRequest],
        plan: Option<&Plan>,
        decisions: &Submitter,
        orders: &Submitter,
        timeout: Duration,
    ) -> Result<GrantReady, String> {
        let (kind, value) = recorded.split_once(':').ok_or("missing decision receipt")?;
        if kind != "recorded" {
            return Err("unexpected decision receipt".into());
        }
        let seq = value.parse().map_err(|_| "invalid decision sequence")?;
        let cancels;
        let templates = match plan {
            Some(plan) => &plan.templates,
            None => {
                if requests
                    .iter()
                    .any(|order| !matches!(order.act, Act::Cancel { .. }))
                {
                    return Err("entry without a prepared policy".into());
                }
                cancels = requests.iter().map(|order| template(order, &[])).collect();
                &cancels
            }
        };
        let bytes = serde_json::to_vec(&Prepare {
            kind: "prepare_grant",
            seq,
            requests: templates,
        })
        .map_err(|e| e.to_string())?;
        let receipt = decisions
            .send_within(&bytes, timeout)
            .map_err(|e| e.to_string())?;
        let ack =
            serde_json::from_str(&receipt).map_err(|e| format!("invalid grant receipt: {e}"))?;
        self.arm(seq, requests, plan, &ack, orders)?;
        Ok(ack)
    }

    pub(super) fn arm(
        &self,
        seq: u64,
        requests: &[OrderRequest],
        plan: Option<&Plan>,
        ack: &GrantReady,
        orders: &Submitter,
    ) -> Result<(), String> {
        let cut = self.current.load(Ordering::Acquire);
        let columns = membership(cut, seq, requests, ack)?;
        let Some(plan) = plan else { return Ok(()) };
        if plan.cut != cut {
            return Err("superseded conditional grant".into());
        }
        let mut withdrawn = Vec::new();
        for (region, column) in plan.columns.iter().enumerate() {
            if !columns
                .get(column)
                .ok_or("custody omitted a priced alternative")?
            {
                withdrawn.push(region);
            }
        }
        let mut sockets = Vec::with_capacity(requests.len());
        let mut remaining = 0;
        for request in requests {
            let reference = request.decision.as_ref().ok_or("missing grant reference")?;
            if columns[&reference.alternative] && !matches!(request.act, Act::Cancel { .. }) {
                sockets.push(Some(orders.prepare().map_err(|e| e.to_string())?));
                remaining += 1;
            } else {
                sockets.push(None);
            }
        }
        if sockets.iter().flatten().any(|socket| socket.expired()) {
            return Err("prepared order connection expired before activation".into());
        }
        plan.activate
            .try_send(Activation {
                seq,
                boundary: self.feed.reserved(),
                sockets,
                remaining,
                withdrawn,
            })
            .map_err(|_| "reaction policy retired before custody readiness".to_string())
    }
}
