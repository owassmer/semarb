//! A nonempty decision is staged. Only custody's durable acceptance of its
//! exact ordered templates can replace a serving portfolio.
use super::{advance_write, authorized, template, Handle, Plan};
use intake::execution::GrantReady;
use std::collections::{BTreeMap, BTreeSet};
use tape::{
    clock,
    submission::{PreparedSubmission, Submitter, Unrecorded, WriteFailure, Writing},
};
use view::encoding::GrantTrigger;
use view::{Act, OrderRequest};

#[derive(serde::Serialize)]
struct Prepare<'a> {
    kind: &'static str,
    seq: u64,
    requests: &'a [Vec<u8>],
    #[serde(skip_serializing_if = "Option::is_none")]
    triggers: Option<&'a [Vec<u8>]>,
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
                !advance_write(
                    &mut cancel.write,
                    &orders[cancel.slot],
                    self.ack.seq,
                    &handle.current,
                )
            });
        }
        let pending: Vec<_> = self
            .cancels
            .drain(..)
            .map(|cancel| {
                let order = &orders[cancel.slot];
                let reply = cancel.write.and_then(|frame| {
                    frame.finish(|| authorized(order, self.ack.seq, &handle.current))
                });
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
            triggers: plan.map(|p| p.dependencies.as_slice()),
        })
        .map_err(|e| e.to_string())?;
        let expiry = requests
            .iter()
            .map(|r| r.deadline_monotonic_ns)
            .max()
            .ok_or("empty preparation")?;
        if self.staged != seq || clock::now().monotonic_ns >= expiry {
            return Err("stale preparation".into());
        }
        // Only immediate cancels travel from decide; guarded entries are watched
        // and dispatched in-process inside EXEC (`capture::orders::reactor`).
        let cancel_count = requests
            .iter()
            .filter(|order| matches!(order.act, Act::Cancel { .. }))
            .count();
        let sockets = (0..cancel_count)
            .map(|_| orders.prepare())
            .collect::<std::io::Result<Vec<_>>>()
            .map_err(|e| e.to_string())?;
        // Lost replies are ambiguous. Ask for the exact same activation
        // receipt, without recording another decision or changing deadlines.
        let ack = 'receipt: loop {
            if clock::now().monotonic_ns >= expiry {
                return Err("preparation expired before custody acknowledgement".into());
            }
            let mut pending = decisions.begin(&bytes).map_err(|e| e.to_string())?;
            loop {
                match pending.ready() {
                    Ok(true) => break,
                    Ok(false) if clock::now().monotonic_ns < expiry => std::thread::yield_now(),
                    Ok(false) => return Err("preparation expired awaiting custody".into()),
                    Err(_) => continue 'receipt,
                }
            }
            match pending.reply() {
                Ok(receipt) => {
                    break serde_json::from_str(&receipt)
                        .map_err(|e| format!("invalid grant receipt: {e}"))?
                }
                Err(Unrecorded::Refused(reason)) => return Err(reason),
                Err(Unrecorded::Unanswered(_)) => continue,
            }
        };
        self.arm(publication, requests, plan, ack, sockets, orders)
    }

    pub(super) fn arm(
        &self,
        publication: super::Publication,
        requests: &[OrderRequest],
        plan: Option<&Plan>,
        ack: GrantReady,
        connections: Vec<PreparedSubmission>,
        orders: &Submitter,
    ) -> Result<Prepared, String> {
        let super::Publication {
            cut,
            seq,
            policy,
            payload,
        } = publication;
        if ack.binding.owner.run != self.feed.run() {
            return Err("foreign policy writer".into());
        }
        if ack.binding.policy != policy {
            return Err("custody prepared a different issuance".into());
        }
        ack.binding.verify_for_scope(&self.scope, payload)?;
        let columns = membership(cut, seq, requests, &ack)?;
        if plan.is_some_and(|plan| plan.cut != cut) {
            return Err("superseded conditional grant".into());
        }
        if ack.ready.is_empty() {
            return Err("custody activated no orders".into());
        }
        self.activate(publication)?;
        let mut prepared = Prepared {
            ack,
            unavailable: BTreeMap::new(),
            cancels: Vec::new(),
        };
        let mut connections = connections.into_iter();
        for (slot, order) in requests.iter().enumerate() {
            if !matches!(order.act, Act::Cancel { .. }) {
                continue;
            }
            let column = order
                .decision
                .as_ref()
                .ok_or("missing grant reference")?
                .alternative;
            if !columns[&column] || prepared.unavailable.contains_key(&column) {
                continue;
            }
            let connection = match connections.next() {
                Some(socket) if !socket.expired() => Ok(socket),
                Some(_) | None => orders.prepare(),
            };
            match connection {
                Ok(socket) => {
                    let mut bytes = Vec::new();
                    GrantTrigger::write(&mut bytes, seq, slot, order.deadline_monotonic_ns, &[]);
                    let started = clock::now().monotonic_ns;
                    let write = socket.start(bytes, || authorized(order, seq, &self.current));
                    prepared.cancels.push(Cancel {
                        slot,
                        started,
                        write,
                    });
                }
                Err(error) => {
                    prepared.unavailable.insert(column, error.to_string());
                }
            }
        }
        Ok(prepared)
    }
}
