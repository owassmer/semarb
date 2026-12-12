//! Decision and execution lineage. A decision is identified by its tape origin,
//! physical receipt, evidence cut and verified payload. An ordinal in its complete
//! ordered selection identifies one instruction, not the time its reply arrived.
//! The keeper's client/order/trade identifiers are scoped separately.

use crate::economic::{
    reserve::{Basket, Reservations},
    SelectedOrder,
};
use crate::persistence::{DecisionCursor, ReplayReport};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use tape::blob::sha256_bytes;
use tape::record::{
    encode_envelope, EconomicBlobRef, Envelope, Record, ECONOMIC_BLOB_SCHEMA,
    ECONOMIC_INLINE_SCHEMA,
};
use view::{ReserveKey, View};

mod journal;
pub use journal::{
    Boundary, Depth, Execution, ExecutionJournal, FillReceipt, Observation, ReceiptTime, Recovery,
};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct DecisionKey {
    tape: [u8; 32],
    seq: u64,
    cut: u64,
    sha256: [u8; 32],
}

/// Digest of the entire basket *before* adding the self-referential links.
/// Order of legs, account, deadline, native body and reserve bounds all matter.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Link {
    schema: u32,
    decision: DecisionKey,
    basket: [u8; 32],
    prefix: String,
    leg: usize,
}

struct Selection {
    key: DecisionKey,
    orders: Vec<SelectedOrder>,
    admitted: bool,
}

struct BasketWires {
    id: [u8; 32],
    wires: Vec<Vec<u8>>,
}

fn basket_id(
    key: &DecisionKey,
    prefix: &str,
    orders: &[SelectedOrder],
    wires: &[Vec<u8>],
) -> Result<[u8; 32], String> {
    if prefix.is_empty() || orders.is_empty() || orders.len() != wires.len() {
        return Err("empty or incomplete execution basket".into());
    }
    let roster: Vec<_> = orders
        .iter()
        .zip(wires)
        .map(|(o, w)| (&o.origin, &o.account, &o.id, sha256_bytes(w)))
        .collect();
    Ok(sha256_bytes(
        &serde_json::to_vec(&("economic-basket-v1", key, prefix, roster))
            .map_err(|e| e.to_string())?,
    ))
}

impl Selection {
    fn reconstruct(&self, view: &View, prefix: &str, deadline: u64) -> Result<BasketWires, String> {
        if view.cut_u64() != self.key.cut || !self.admitted || deadline == 0 {
            return Err("execution lacks a source-admitted decision".into());
        }
        let mut wires = Vec::new();
        for (leg, order) in self.orders.iter().enumerate() {
            let listing = view
                .listing(&order.listing)
                .ok_or("missing selected claim")?;
            let asset = crate::economic::quote_asset(&listing).ok_or("missing settlement asset")?;
            wires.push(crate::economic::reserve::bind_wire(
                view,
                &asset,
                order,
                format!("{prefix}-{leg}"),
                deadline,
            )?);
        }
        Ok(BasketWires {
            id: basket_id(&self.key, prefix, &self.orders, &wires)?,
            wires,
        })
    }
}

/// Only the replay auditor can provide this pre-send capability. A mutable
/// EconomicDecision with an edited display verdict cannot be substituted.
pub(crate) struct Recorded<'a> {
    selection: &'a Selection,
}
impl Recorded<'_> {
    pub(crate) fn bind(&self, b: &Basket<'_>, wires: &mut [Vec<u8>]) -> Result<(), String> {
        if !self.selection.admitted || self.selection.orders != b.orders {
            return Err("basket differs from recorded selection".into());
        }
        let key = &self.selection.key;
        let basket = basket_id(key, b.id_prefix, b.orders, wires)?;
        for (leg, wire) in wires.iter_mut().enumerate() {
            let mut v: Value = serde_json::from_slice(wire).map_err(|e| e.to_string())?;
            v["economic_decision"] = json!(Link {
                schema: 1,
                decision: key.clone(),
                basket,
                prefix: b.id_prefix.into(),
                leg
            });
            v["evidence_seqs"] = json!([key.seq]);
            *wire = serde_json::to_vec(&v).map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

struct Batch {
    id: [u8; 32],
    wires: Vec<Vec<u8>>,
    sent: BTreeMap<usize, ReserveKey>,
}

pub(crate) struct DecisionAudit {
    cursor: DecisionCursor,
    pub(crate) report: ReplayReport,
    next: u64,
    tape: Option<[u8; 32]>,
    decisions: BTreeMap<u64, Selection>,
    batches: BTreeMap<u64, Batch>,
    clients: BTreeSet<ReserveKey>,
    prepared: BTreeSet<u64>,
    leg_by_client: BTreeMap<ReserveKey, (u64, usize)>,
}

impl DecisionAudit {
    pub(crate) fn new(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Self {
        Self {
            cursor: DecisionCursor::new(tape, archive, blobs),
            report: ReplayReport::default(),
            next: 0,
            tape: None,
            decisions: BTreeMap::new(),
            batches: BTreeMap::new(),
            clients: BTreeSet::new(),
            prepared: BTreeSet::new(),
            leg_by_client: BTreeMap::new(),
        }
    }

    pub(crate) fn observe(&mut self, env: &Envelope) -> Result<(), String> {
        let seq = env.seq.0;
        if seq != self.next {
            return Err(format!(
                "replay evidence is missing at {}; saw {seq}",
                self.next
            ));
        }
        self.next = seq.checked_add(1).ok_or("execution sequence overflow")?;
        if seq == 0 {
            self.tape = Some(sha256_bytes(
                &encode_envelope(env).map_err(|e| e.to_string())?,
            ));
        }
        match &env.record {
            Record::EconomicDecision {
                cut,
                schema,
                payload,
            } => {
                if cut.0 == 0 || cut.0 > seq {
                    return Err("decision does not precede its own receipt".into());
                }
                let d = self.cursor.replay(&env.record, cut.0, seq)?;
                let sha256 = match *schema {
                    ECONOMIC_INLINE_SCHEMA => sha256_bytes(payload),
                    ECONOMIC_BLOB_SCHEMA => {
                        EconomicBlobRef::decode(payload)
                            .map_err(|e| e.to_string())?
                            .sha256
                    }
                    _ => return Err("unsupported economic decision schema".into()),
                };
                let key = DecisionKey {
                    tape: self.tape.ok_or("missing tape origin")?,
                    seq,
                    cut: cut.0,
                    sha256,
                };
                let admitted = d.admitted
                    && d.failure.is_none()
                    && d.admission_reasons.is_empty()
                    && d.selected_declarations.is_empty();
                self.decisions.insert(
                    seq,
                    Selection {
                        key,
                        orders: d.selected,
                        admitted,
                    },
                );
                self.report.decisions += 1;
                self.report.matched += 1;
                self.report.last_evidence_cut = Some(cut.0);
                self.report.last_decision_seq = Some(seq);
            }
            Record::OrderIntent {
                client_order_id,
                origin,
                account,
                asset,
                worst_debit,
                worst_loss,
                deadline_monotonic_ns,
                payload,
            } => {
                let client = (origin.clone(), account.clone(), client_order_id.clone());
                if client_order_id.is_empty() || !self.clients.insert(client.clone()) {
                    return Err(format!("duplicate or empty WAL identity at {seq}"));
                }
                // A native keeper/custody order with no decision citation is never
                // silently matched to the nearest decision. It remains unattributed.
                if payload.is_empty() {
                    return Ok(());
                }
                let meta: Value = serde_json::from_slice(payload)
                    .map_err(|e| format!("order WAL at {seq}: {e}"))?;
                let Some(raw) = meta.get("economic_decision") else {
                    return Ok(());
                };
                let link: Link = serde_json::from_value(raw.clone())
                    .map_err(|e| format!("order link at {seq}: {e}"))?;
                let id = link.decision.seq;
                let selection = self
                    .decisions
                    .get(&id)
                    .ok_or("order cites no preceding durable decision")?;
                if link.schema != 1
                    || selection.key != link.decision
                    || !selection.admitted
                    || id >= seq
                {
                    return Err("foreign or unapproved decision citation".into());
                }
                let order = selection.orders.get(link.leg).ok_or("leg outside basket")?;
                if order.origin != *origin
                    || order.account != *account
                    || format!("{}-{}", link.prefix, link.leg) != *client_order_id
                {
                    return Err("foreign order identity".into());
                }
                if let std::collections::btree_map::Entry::Vacant(entry) = self.batches.entry(id) {
                    let expected = selection.reconstruct(
                        self.cursor.at(selection.key.cut)?,
                        &link.prefix,
                        *deadline_monotonic_ns,
                    )?;
                    entry.insert(Batch {
                        id: expected.id,
                        wires: expected.wires,
                        sent: BTreeMap::new(),
                    });
                }
                let batch = self
                    .batches
                    .get_mut(&id)
                    .ok_or("missing reconstructed basket")?;
                let proposed = json!({"client_order_id":client_order_id,"origin":origin,"asset":asset,"worst_debit":worst_debit,"worst_loss":worst_loss,"deadline_monotonic_ns":deadline_monotonic_ns,
                    "method":meta["method"],"target":meta["target"],"body":meta["body"]});
                if batch.id != link.basket
                    || batch.wires[link.leg]
                        != serde_json::to_vec(&proposed).map_err(|e| e.to_string())?
                    || batch.sent.insert(link.leg, client.clone()).is_some()
                {
                    return Err("basket replay differs from durable wire terms".into());
                }
                self.leg_by_client.insert(client, (id, link.leg));
            }
            Record::Began { .. }
            | Record::Stopped { .. }
            | Record::Frame { .. }
            | Record::Forecast { .. }
            | Record::OrderOutcome { .. }
            | Record::Word { .. } => {}
        }
        Ok(())
    }

    fn prepare(
        &mut self,
        seq: u64,
        prefix: &str,
        deadline: u64,
    ) -> Result<Reservations<'_>, String> {
        let selection = self.decisions.get(&seq).ok_or("no recorded decision")?;
        if !selection.admitted
            || self.next != seq.checked_add(1).ok_or("sequence overflow")?
            || selection.key.cut != seq
            || self.batches.contains_key(&seq)
            || !self.prepared.insert(seq)
        {
            return Err("decision not admitted, already used, or superseded".into());
        }
        let b = Basket {
            orders: &selection.orders,
            id_prefix: prefix,
            deadline_monotonic_ns: deadline,
        };
        Reservations::recorded(
            self.cursor.at(selection.key.cut)?,
            &b,
            &Recorded { selection },
        )
    }
}
