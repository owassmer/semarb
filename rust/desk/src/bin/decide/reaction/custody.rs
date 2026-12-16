//! A durable decision supersedes its predecessor. Only custody's response
//! to its exact ordered templates can arm any of the new alternatives.
use super::{advance_write, authorized, template, Activation, Handle, Plan};
use intake::execution::GrantReady;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::atomic::Ordering,
    time::Duration,
};
use tape::{
    clock,
    submission::{PreparedSubmission, Submitter, WriteFailure, Writing},
};
use view::encoding::GrantTrigger;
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

struct Cancel {
    slot: usize,
    started: u64,
    write: Result<Writing, WriteFailure>,
}

pub(crate) struct Prepared {
    pub(crate) ack: GrantReady,
    pub(crate) unavailable: BTreeMap<u64, String>,
    cancels: Vec<Cancel>,
}

impl Prepared {
    /// Start every cancellation before waiting on any reply. Even partial
    /// IPC frames finish before a venue can delay another cancellation.
    pub(crate) fn collect(
        &mut self,
        handle: &Handle,
        orders: &[OrderRequest],
    ) -> Vec<serde_json::Value> {
        let mut partial: Vec<_> = (0..self.cancels.len()).collect();
        while !partial.is_empty() {
            partial.retain(|&index| {
                let cancel = &mut self.cancels[index];
                !advance_write(&mut cancel.write, &orders[cancel.slot], self.ack.seq, &handle.current)
            });
        }
        let pending: Vec<_> = self
            .cancels
            .drain(..)
            .map(|cancel| {
                let order = &orders[cancel.slot];
                let reply = cancel
                    .write
                    .and_then(|frame| frame.finish(|| authorized(order, self.ack.seq, &handle.current)));
                (order, cancel.started, reply)
            })
            .collect();
        pending
            .into_iter()
            .map(|(order, started, pending)| {
                let reply = match pending {
                    Ok(reply) => reply.finish().map_err(|error| error.to_string()),
                    Err(reason) => Err(format!("{reason:?}")),
                };
                serde_json::json!({
                    "id": order.client_order_id,
                    "deadline_ns": order.deadline_monotonic_ns,
                    "submission_started_ns": started,
                    "capture_reply_ns": clock::now().monotonic_ns,
                    "reply": reply,
                })
            })
            .collect()
    }
}

impl Handle {
    pub(crate) fn prepare_grant(
        &self,
        publication: super::Publication,
        requests: &[OrderRequest],
        plan: Option<&Plan>,
        decisions: &Submitter,
        orders: &Submitter,
        timeout: Duration,
    ) -> Result<Prepared, String> {
        let seq = publication.seq;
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
        let pending = decisions.begin(&bytes).map_err(|e| e.to_string())?;
        // Establish IPC while custody resolves the grant. No bytes can
        // leave these sockets until the whole alternative is authorized.
        let sockets = (0..requests.len()).map(|_| orders.prepare()).collect::<Vec<_>>();
        let receipt = pending.finish_within(timeout).map_err(|e| e.to_string())?;
        let ack =
            serde_json::from_str(&receipt).map_err(|e| format!("invalid grant receipt: {e}"))?;
        self.arm(publication, requests, plan, ack, sockets, orders)
    }

    pub(super) fn arm(
        &self,
        publication: super::Publication,
        requests: &[OrderRequest],
        plan: Option<&Plan>,
        ack: GrantReady,
        connections: Vec<std::io::Result<PreparedSubmission>>,
        orders: &Submitter,
    ) -> Result<Prepared, String> {
        let super::Publication { cut, seq, policy, payload } = publication;
        if ack.binding.owner.run != self.feed.run() {
            return Err("foreign policy writer".into());
        }
        if ack.binding.policy != policy {
            return Err("custody prepared a different issuance".into());
        }
        ack.binding.verify(payload)?;
        if self.current.load(Ordering::Acquire) != seq {
            return Err("superseded custody sequence".into());
        }
        let columns = membership(cut, seq, requests, &ack)?;
        if plan.is_some_and(|plan| plan.cut != cut) {
            return Err("superseded conditional grant".into());
        }
        let mut prepared = Prepared {
            ack,
            unavailable: BTreeMap::new(),
            cancels: Vec::new(),
        };
        let mut connections = connections.into_iter();
        let mut sockets = Vec::with_capacity(requests.len());
        for request in requests {
            let column = request
                .decision
                .as_ref()
                .ok_or("missing grant reference")?
                .alternative;
            let socket = if columns[&column] && !prepared.unavailable.contains_key(&column) {
                // Preflight can outlive the local socket deadline. Only
                // reuse a connection with a live reservation.
                let connection = match connections.next() {
                    Some(Ok(socket)) if !socket.expired() => Ok(socket),
                    Some(Ok(_) | Err(_)) | None => orders.prepare(),
                };
                match connection {
                    Ok(socket) => Some(socket),
                    Err(error) => {
                        prepared.unavailable.insert(column, error.to_string());
                        None
                    }
                }
            } else {
                None
            };
            sockets.push((column, socket));
        }
        for (column, socket) in &sockets {
            if socket.as_ref().is_some_and(|socket| socket.expired()) {
                prepared
                    .unavailable
                    .insert(*column, "prepared socket expired".into());
            }
        }
        let mut remaining = 0;
        let mut entries = Vec::with_capacity(sockets.len());
        for (slot, (column, socket)) in sockets.into_iter().enumerate() {
            let order = &requests[slot];
            let mut entry = None;
            if let Some(socket) = socket.filter(|_| !prepared.unavailable.contains_key(&column)) {
                if matches!(order.act, Act::Cancel { .. }) {
                    let mut bytes = Vec::new();
                    GrantTrigger::write(&mut bytes, seq, slot, order.deadline_monotonic_ns, &[]);
                    let started = clock::now().monotonic_ns;
                    let write = socket.start(bytes, || authorized(order, seq, &self.current));
                    prepared.cancels.push(Cancel {
                        slot,
                        started,
                        write,
                    });
                } else {
                    entry = Some(socket);
                    remaining += 1;
                }
            }
            entries.push(entry);
        }
        if let Some(plan) = plan {
            let mut withdrawn = Vec::new();
            for (region, column) in plan.columns.iter().enumerate() {
                if !*columns
                    .get(column)
                    .ok_or("custody omitted a priced alternative")?
                    || prepared.unavailable.contains_key(column)
                {
                    withdrawn.push(region);
                }
            }
            if plan
                .activate
                .try_send(Activation {
                    seq,
                    boundary: self.feed.reserved(),
                    sockets: entries,
                    remaining,
                    withdrawn,
                })
                .is_err()
            {
                for &column in &plan.columns {
                    if columns[&column] {
                        prepared.unavailable.entry(column).or_insert_with(|| {
                            "reaction policy retired before custody readiness".into()
                        });
                    }
                }
            }
        }
        Ok(prepared)
    }
}
