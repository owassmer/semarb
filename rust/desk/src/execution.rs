//! Decision and execution lineage. A decision is identified by its tape origin,
//! physical receipt, evidence cut and verified payload. An ordinal in its complete
//! ordered selection identifies one instruction, not the time its reply arrived.
//! The keeper's client/order/trade identifiers are scoped separately.

use crate::economic::{
    reserve::{Basket, Reservations},
    SelectedOrder,
};
use crate::persistence::{DecisionCursor, ReplayReport};
use intake::execution::{DecisionKey, Leg, Link, Manifest};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use tape::blob::sha256_bytes;
use tape::record::{
    encode_envelope, EconomicBlobRef, Envelope, Record, ECONOMIC_BLOB_SCHEMA,
    ECONOMIC_INLINE_SCHEMA,
};
use view::{ReserveKey, View};

#[cfg(test)]
mod ignition;
mod journal;
mod scheduler;
pub mod live;
pub(crate) use journal::Feedback;
pub mod worker;
pub use journal::{
    Boundary, Depth, Execution, ExecutionJournal, FillReceipt, Observation, ReceiptTime, Recovery,
    ReleaseTrial,
};

struct Selection {
    key: DecisionKey,
    orders: Vec<SelectedOrder>,
    admitted: bool,
    approval: Option<worker::Approval>,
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
    let first: Value = serde_json::from_slice(&wires[0]).map_err(|e| e.to_string())?;
    Manifest {
        schema: 1,
        prefix: prefix.to_owned(),
        deadline_monotonic_ns: first["deadline_monotonic_ns"]
            .as_u64()
            .ok_or("unbound wire deadline")?,
        legs: orders
            .iter()
            .zip(wires)
            .map(|(o, w)| Leg {
                id: o.id.clone(),
                origin: o.origin.clone(),
                account: o.account.clone(),
                wire_sha256: sha256_bytes(w),
            })
            .collect(),
    }
    .basket_id(key)
}

impl Selection {
    fn reconstruct(&self, view: &View, prefix: &str, deadline: u64) -> Result<BasketWires, String> {
        if view.cut_u64() != self.key.cut || !self.admitted || deadline == 0 {
            return Err("execution lacks a source-admitted decision".into());
        }
        if let Some(a) = &self.approval {
            if a.manifest.prefix != prefix || a.manifest.deadline_monotonic_ns != deadline {
                return Err("changed committed prefix or lease".into());
            }
            let raw = a.certificate["wires"]
                .as_array()
                .ok_or("missing checked roster")?;
            let wires = raw
                .iter()
                .map(|v| serde_json::to_vec(v).map_err(|e| e.to_string()))
                .collect::<Result<Vec<_>, _>>()?;
            let id = basket_id(&self.key, prefix, &self.orders, &wires)?;
            if id != a.manifest.basket_id(&self.key)? {
                return Err("policy roster differs from verified execution".into());
            }
            return Ok(BasketWires { id, wires });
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
    pub(crate) fn wire(&self, leg: usize, order: &SelectedOrder) -> Result<Vec<u8>, String> {
        let a = self
            .selection
            .approval
            .as_ref()
            .ok_or("unverified basket")?;
        let raw = a.certificate["wires"]
            .get(leg)
            .ok_or("unknown committed wire")?;
        if self.selection.orders.get(leg) != Some(order) {
            return Err("unverified native order".into());
        }
        let bytes = serde_json::to_vec(raw).map_err(|e| e.to_string())?;
        if a.manifest
            .legs
            .get(leg)
            .is_none_or(|l| l.wire_sha256 != sha256_bytes(&bytes))
        {
            return Err("wire digest changed".into());
        }
        Ok(bytes)
    }

    /// An old model-relative approval cannot outlive a dependency change.
    /// This checks the read-only reconstructed roster, never a caller flag.
    pub(crate) fn check_current(&self, view: &View, leg: usize) -> Result<(), String> {
        let a = self
            .selection
            .approval
            .as_ref()
            .ok_or("missing replayed policy authority")?;
        intake::admission::verify(view, &self.selection.key, &a.manifest, &a.certificate, leg)
    }

    /// The boolean denotes a matching independent economic approval, not
    /// merely that the serialization succeeded. Bare identity drills never
    /// get a growth credential.
    pub(crate) fn bind(&self, b: &Basket<'_>, wires: &mut [Vec<u8>]) -> Result<bool, String> {
        if !self.selection.admitted || self.selection.orders != b.orders {
            return Err("basket differs from recorded selection".into());
        }
        let key = &self.selection.key;
        let basket = basket_id(key, b.id_prefix, b.orders, wires)?;
        if let Some(a) = &self.selection.approval {
            if a.manifest.basket_id(key)? != basket
                || b.id_prefix != a.manifest.prefix
                || b.deadline_monotonic_ns != a.manifest.deadline_monotonic_ns
            {
                return Err("reservation differs from verified policy".into());
            }
        }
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
        Ok(self.selection.approval.is_some())
    }
}

struct Batch {
    id: [u8; 32],
    wires: Vec<Vec<u8>>,
    sent: BTreeMap<usize, ReserveKey>,
}

fn check_lease(env: &Envelope, deadline: u64) -> Result<(), String> {
    if env.stamp.monotonic_ns >= deadline {
        return Err("expired decision at WAL".into());
    }
    Ok(())
}

impl Batch {
    /// Match the economic content of the WAL, not the JSON object order or
    /// optional custody-only liquidity evidence appended to that record.
    fn consume(
        &mut self,
        selection: &Selection,
        link: &Link,
        env: &Envelope,
        meta: &Value,
    ) -> Result<ReserveKey, String> {
        let Record::OrderIntent {
            client_order_id,
            origin,
            account,
            asset,
            worst_debit,
            worst_loss,
            deadline_monotonic_ns,
            ..
        } = &env.record
        else {
            return Err("expected durable intent".into());
        };
        let order = selection.orders.get(link.leg).ok_or("leg outside basket")?;
        if link.decision != selection.key
            || !selection.admitted
            || link.schema != 1
            || link.decision.cut > link.decision.seq
            || link.decision.seq >= env.seq.0
            || order.origin != *origin
            || order.account != *account
            || format!("{}-{}", link.prefix, link.leg) != *client_order_id
            || link.leg != self.sent.len()
        {
            return Err("stale, reordered or foreign order identity".into());
        }
        let proposed = json!({"client_order_id":client_order_id,"origin":origin,"asset":asset,"worst_debit":worst_debit,"worst_loss":worst_loss,"deadline_monotonic_ns":deadline_monotonic_ns,
            "method":meta["method"],"target":meta["target"],"body":meta["body"]});
        if self.id != link.basket
            || self.wires.get(link.leg)
                != Some(&serde_json::to_vec(&proposed).map_err(|e| e.to_string())?)
        {
            return Err("basket replay differs from durable wire terms".into());
        }
        let key = (origin.clone(), account.clone(), client_order_id.clone());
        self.sent.insert(link.leg, key.clone());
        Ok(key)
    }
}

/// Exercise the real encoder, link and reconstruction on a recorded book.
/// This control conditions on the *selection*; it does not assert economic
/// admission or provide a way to mint the capability in a release binary.
#[cfg(test)]
pub(crate) fn check_basket_identity(view: &View, orders: Vec<SelectedOrder>) {
    let seq = view.cut_u64();
    let s = Selection {
        key: DecisionKey {
            seq,
            cut: seq,
            tape: [21; 32],
            sha256: [22; 32],
        },
        orders,
        admitted: true,
        approval: None,
    };
    let b = Basket {
        orders: &s.orders,
        id_prefix: "control",
        deadline_monotonic_ns: 1000,
    };
    let w = s.reconstruct(view, b.id_prefix, 1000).unwrap();
    let mut outbound = w.wires.clone();
    assert!(
        !Recorded { selection: &s }.bind(&b, &mut outbound).unwrap(),
        "conditional identity is not a paid authority"
    );
    let mut batch = Batch {
        id: w.id,
        wires: w.wires,
        sent: BTreeMap::new(),
    };
    let attempt = |i: usize, change: &str, batch: &mut Batch| {
        let mut m: Value = serde_json::from_slice(&outbound[i]).unwrap();
        let mut link: Link = serde_json::from_value(m["economic_decision"].clone()).unwrap();
        match change {
            "body" => m["body"]["quantity"] = json!("123.45"),
            "stale" => link.decision.cut -= 1,
            "leg" => link.leg += 1,
            "basket" => link.basket[0] ^= 1,
            _ => {}
        }
        let payload = serde_json::to_vec(&m).unwrap();
        let field = |key: &str| m[key].as_str().unwrap().to_string();
        let env = Envelope {
            seq: tape::record::Seq(seq + 1 + u64::try_from(i).unwrap()),
            stamp: tape::clock::Stamp {
                monotonic_ns: if change == "expired" { 1000 } else { 999 },
                wall_ns: 0,
            },
            record: Record::OrderIntent {
                origin: field("origin"),
                client_order_id: field("client_order_id"),
                account: if change == "account" {
                    "other".into()
                } else {
                    s.orders[i].account.clone()
                },
                asset: field("asset"),
                worst_debit: field("worst_debit"),
                worst_loss: field("worst_loss"),
                deadline_monotonic_ns: 1000,
                payload,
            },
        };
        check_lease(&env, b.deadline_monotonic_ns)?;
        batch.consume(&s, &link, &env, &m)
    };
    assert!(attempt(1, "reverse", &mut batch).is_err());
    for attack in ["stale", "body", "basket", "leg", "account", "expired"] {
        assert!(attempt(0, attack, &mut batch).is_err());
    }
    assert!(batch.sent.is_empty());
    for i in 0..s.orders.len() {
        assert!(attempt(i, "original", &mut batch).is_ok());
        assert!(attempt(i, "replay", &mut batch).is_err());
    }
}

enum Preparation<'a> {
    Ready(Reservations<'a>),
    Reprice(String),
}

pub(crate) struct DecisionAudit {
    cursor: DecisionCursor,
    current: Option<u64>,
    reservation_input: Option<std::sync::Arc<crate::economic::EconomicInput>>,
    pub(crate) report: ReplayReport,
    next: u64,
    tape: Option<[u8; 32]>,
    decisions: BTreeMap<u64, Selection>,
    batches: BTreeMap<u64, Batch>,
    clients: BTreeSet<ReserveKey>,
    prepared: BTreeSet<u64>,
    leg_by_client: BTreeMap<ReserveKey, (u64, usize)>,
    invalidated: BTreeSet<ReserveKey>,
    refused: BTreeSet<ReserveKey>,
    attempted: BTreeSet<ReserveKey>,
}

impl DecisionAudit {
    pub(crate) fn new(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Self {
        Self {
            cursor: DecisionCursor::new(tape, archive, blobs),
            current: None,
            reservation_input: None,
            report: ReplayReport::default(),
            next: 0,
            tape: None,
            decisions: BTreeMap::new(),
            batches: BTreeMap::new(),
            clients: BTreeSet::new(),
            prepared: BTreeSet::new(),
            leg_by_client: BTreeMap::new(),
            invalidated: BTreeSet::new(),
            refused: BTreeSet::new(),
            attempted: BTreeSet::new(),
        }
    }

    pub(crate) fn observe(&mut self, env: &Envelope, feedback: &Feedback) -> Result<(), String> {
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
                let d = self.cursor.replay(&env.record, cut.0, seq, feedback)?;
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
                let approval = worker::checked(&d, &key, &self.cursor, feedback)?;
                self.decisions.insert(
                    seq,
                    Selection {
                        key,
                        orders: d.selected,
                        admitted,
                        approval,
                    },
                );
                self.reservation_input = d.activation.as_ref().map(|a| std::sync::Arc::clone(&a.input));
                self.current = Some(seq);
                self.report.decisions += 1;
                self.report.matched += 1;
                self.report.last_evidence_cut = Some(cut.0);
                self.report.last_decision_seq = Some(seq);
            }
            Record::OrderIntent {
                client_order_id,
                origin,
                account,
                deadline_monotonic_ns,
                payload,
                ..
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
                if self.current != Some(id) {
                    return Err("superseded decision citation".into());
                }
                // Reconstruct exactly the pre-WAL prefix. Delayed receipts do
                // not require market-wide silence. Changes to used resources,
                // including already spent siblings, are bound to this leg.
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
                let client = batch.consume(selection, &link, env, &meta)?;
                // Reconstruct at decision.cut first, then advance exactly once to
                // the WAL. A new affected receipt during fsync invalidates the
                // dispatch but does not make a genuine refused intent a forgery.
                // A torn tail gives no proof of refusal: leave the reserve open.
                let at = self.cursor.at(seq)?;
                let depth = at
                    .current_utc()
                    .ok_or("missing order receipt clock")
                    .and_then(|clock| {
                        let mut claim = intake::liquidity::admit_wire_liquidity(
                            at,
                            origin,
                            &meta["body"],
                            &clock,
                        )
                        .map_err(|_| "unavailable wire depth")?;
                        let original = meta["liquidity"]["cut"]
                            .as_u64()
                            .filter(|s| *s > id && *s <= seq)
                            .ok_or("unbound liquidity cut")?;
                        if claim.evidence_seqs.iter().any(|s| s.0 >= original) {
                            return Err("liquidity evidence follows claim");
                        }
                        claim.reservation.cut = original;
                        if claim.encoded().map_err(|_| "invalid depth binding")?
                            != meta["liquidity"]
                        {
                            return Err("wire and depth differ");
                        }
                        Ok(())
                    });
                if depth.is_err()
                    || check_lease(env, *deadline_monotonic_ns).is_err()
                    || (Recorded { selection })
                        .check_current(at, link.leg)
                        .is_err()
                {
                    self.invalidated.insert(client.clone());
                }
                self.leg_by_client.insert(client, (id, link.leg));
            }
            Record::Began { .. } | Record::Stopped { .. } | Record::Word { .. } => {
                self.current = None
            }
            Record::OrderOutcome {
                origin,
                account,
                client_order_id,
                status,
                ..
            } => {
                let key = (origin.clone(), account.clone(), client_order_id.clone());
                if self.leg_by_client.contains_key(&key) {
                    if *status == tape::record::DispatchStatus::PreSendRefused {
                        if self.attempted.contains(&key) || !self.refused.insert(key.clone()) {
                            return Err("conflicting pre-send refusal".into());
                        }
                        self.invalidated.remove(&key);
                    } else {
                        if self.invalidated.contains(&key)
                            || self.refused.contains(&key)
                            || !self.attempted.insert(key)
                        {
                            return Err("dispatched stale, refused or duplicate leg".into());
                        }
                    }
                }
            }
            Record::Frame {
                origin, channel, ..
            } if origin == "capture" && channel == intake::transport::CHANNEL => {
                let t = intake::transport::decode(env)?;
                let key = (t.origin, t.account, t.client_order_id);
                if self.leg_by_client.contains_key(&key) && !self.attempted.contains(&key) {
                    return Err("transport without valid dispatch".into());
                }
            }
            Record::Frame { .. } | Record::Forecast { .. } => {}
        }
        Ok(())
    }

    /// An invalid WAL still forbids dispatch of that leg and the rest of its
    /// basket. Other decisions can proceed only with the exposure accounted
    /// for by the current keeper fold. Admission charges every open reserve.
    fn blocked(&self, view: &View, decision: u64) -> bool {
        self.invalidated.iter().any(|key| {
            self.leg_by_client.get(key).is_none_or(|(id, _)| *id == decision)
                || (!view.open_reserves().contains_key(key) && view.capital_release(key).is_none())
        })
    }

    /// A quote or keeper revision between decision and WAL is an ordinary
    /// reprice. A repeated reservation or a malformed receipt is a fault.
    fn prepare<'a>(
        &'a mut self,
        current: &View,
        seq: u64,
        prefix: &str,
        deadline: u64,
    ) -> Result<Preparation<'a>, String> {
        let selection = self.decisions.get(&seq).ok_or("no recorded decision")?;
        if !selection.admitted
            || self.blocked(current, seq)
            || self.current != Some(seq)
            || self.next != current.cut_u64()
            || self.batches.contains_key(&seq)
            || self.prepared.contains(&seq)
        {
            return Err("decision not admitted, already used, or superseded".into());
        }
        let b = Basket {
            orders: &selection.orders,
            id_prefix: prefix,
            deadline_monotonic_ns: deadline,
        };
        let recorded = Recorded { selection };
        if let Err(reason) = recorded.check_current(current, 0) {
            self.prepared.insert(seq);
            return Ok(Preparation::Reprice(reason));
        }
        let input = self.reservation_input.as_deref().ok_or("missing verified reservation inventory")?;
        let plans = Reservations::recorded(self.cursor.at(selection.key.cut)?, &b, &recorded, input)?;
        self.prepared.insert(seq);
        Ok(Preparation::Ready(plans))
    }
}
