//! The order auditor: every recorded admission, derived again from the recording.
//!
//! The order thread admits an order on one reading of the world state and writes that reading
//! into the order's intent ([`Reading`]). The auditor runs behind, on the tape: it folds the
//! recording to the reading's cut with a fold of its own and runs the same [`admit`] on what
//! the intent recorded. A verdict the order thread reached and the recording does not support
//! is a [`Verdict::Contradicted`], and whoever runs the auditor stops the desk on it.
//!
//! It reads the tape's files (or their archive), never the live fold, so it costs the order
//! path nothing and is independent of it.

use std::io;
use std::path::Path;

use intake::Fold;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use tape::blob::BlobStore;
use tape::record::{Envelope, Record, Seq};
use tape::store::TapeReader;

use super::{admit, Local};
use crate::applier::Undecoded;

/// The reading an order was admitted on, as its intent records it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Reading {
    /// The world state's cut: it held every receipt before this sequence.
    pub cut: u64,
    /// The order thread's clocks when it asked.
    pub wall_ns: u64,
    pub monotonic_ns: u64,
    /// The host the order was sent to.
    pub host: String,
    /// The client id of the broker session to that host, for an order sent over one.
    pub broker_client: Option<u32>,
}

/// What the recording says of one order intent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The recording at the intent's cut admits the order as the intent states it.
    Supported,
    /// It does not: the reason `admit` refuses, or the field on which the two differ.
    Contradicted(String),
    /// The intent records no reading. It was written before readings were recorded.
    Unrecorded,
}

/// One audited intent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub intent: Seq,
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub verdict: Verdict,
}

/// Two readers of one tape: `scan` finds the next intent, and `fold` trails it, advanced only
/// as far as each intent's own cut. Intents are written by one thread, each admitted at a cut
/// past the one before it, so the fold never has to go back.
pub struct Auditor {
    scan: TapeReader,
    replay: TapeReader,
    fold: Fold,
    undecoded: Undecoded,
}

impl Auditor {
    /// Audit the tape in `dir`, reading pruned files from `archive` when one is given.
    pub fn open(dir: &Path, archive: Option<&Path>, blobs: BlobStore) -> io::Result<Self> {
        let open = || match archive {
            Some(archive) => TapeReader::open_with_archive(dir, archive),
            None => TapeReader::open(dir),
        };
        Ok(Self {
            scan: open()?,
            replay: open()?,
            fold: Fold::with_blob_store(blobs),
            undecoded: Undecoded::default(),
        })
    }

    /// The sequence the scan will read next: every intent before it has been judged.
    pub fn scanned(&self) -> Seq {
        self.scan.next_seq()
    }

    /// Read the tape forward to its next order intent and judge it. `None` at the tape's
    /// present end; call again when the tape has grown.
    pub fn judge_next(&mut self) -> Result<Option<Finding>, String> {
        loop {
            let Some(env) = self
                .scan
                .read_next()
                .map_err(|err| format!("scan the tape at {:?}: {err}", self.scan.next_seq()))?
            else {
                return Ok(None);
            };
            if matches!(env.record, Record::OrderIntent { .. }) {
                return self.judge(&env).map(Some);
            }
        }
    }

    fn judge(&mut self, env: &Envelope) -> Result<Finding, String> {
        let Record::OrderIntent {
            client_order_id,
            origin,
            account,
            asset,
            worst_debit,
            worst_loss,
            deadline_monotonic_ns,
            payload,
        } = &env.record
        else {
            return Err(format!("{:?} is not an order intent", env.seq));
        };
        let finding = |verdict| Finding {
            intent: env.seq,
            origin: origin.clone(),
            account: account.clone(),
            client_order_id: client_order_id.clone(),
            verdict,
        };
        let meta: Value = match serde_json::from_slice(payload) {
            Ok(meta) => meta,
            Err(_) => return Ok(finding(Verdict::Unrecorded)),
        };
        let Some(recorded) = meta.get("admitted") else {
            return Ok(finding(Verdict::Unrecorded));
        };
        let reading: Reading = match serde_json::from_value(recorded.clone()) {
            Ok(reading) => reading,
            Err(err) => {
                return Ok(finding(Verdict::Contradicted(format!(
                    "the recorded reading is not a reading: {err}"
                ))))
            }
        };
        if reading.cut > env.seq.0 || reading.cut < self.replay.next_seq().0 {
            return Ok(finding(Verdict::Contradicted(format!(
                "admitted at cut {}, outside {}..={}",
                reading.cut,
                self.replay.next_seq().0,
                env.seq.0
            ))));
        }
        while self.replay.next_seq().0 < reading.cut {
            let at = self.replay.next_seq();
            let before = self
                .replay
                .read_next()
                .map_err(|err| format!("replay the tape at {at:?}: {err}"))?
                .ok_or_else(|| format!("the tape ends at {at:?}, before cut {}", reading.cut))?;
            let refused = self.fold.take(&before).decode_error;
            self.undecoded.note(&before, refused.as_ref());
        }
        let view = self.fold.view();
        if view.cut_u64() != reading.cut {
            return Err(format!(
                "the replay is at cut {}, not {}",
                view.cut_u64(),
                reading.cut
            ));
        }
        // The request as the intent holds it. The declared bounds, asset, deadline and wire
        // body are the intent's own fields; nothing here is taken from a later record.
        let mut request = json!({
            "client_order_id": client_order_id,
            "origin": origin,
            "method": meta["method"],
            "target": meta["target"],
            "worst_debit": worst_debit,
            "worst_loss": worst_loss,
            "asset": asset,
            "deadline_monotonic_ns": deadline_monotonic_ns,
        });
        for carried in ["body", "cancel_client_order_id", "post_cancel_encumbrance"] {
            if let Some(value) = meta.get(carried).filter(|value| !value.is_null()) {
                request[carried] = value.clone();
            }
        }
        let local = Local {
            wall_ns: reading.wall_ns,
            monotonic_ns: reading.monotonic_ns,
            host: Some(reading.host.clone()),
            credential_account: account.clone(),
            credentialed: true,
            sessions: reading
                .broker_client
                .map(|client| (reading.host.clone(), (account.clone(), client)))
                .into_iter()
                .collect(),
        };
        let verdict = match (admit(view, &request, &local), self.undecoded.of(origin)) {
            (Err(refusal), _) => Verdict::Contradicted(refusal.reason),
            // A new order is not admitted on a state that lacks one of its origin's receipts.
            (Ok(admitted), Some(refused)) if !admitted.cancel => Verdict::Contradicted(format!(
                "undecoded_receipt {} on {}: {}",
                refused.seq.0, refused.channel, refused.reason
            )),
            (Ok(admitted), _) => {
                let recorded = meta.get("liquidity").filter(|value| !value.is_null());
                let reserved = admitted
                    .liquidity
                    .as_ref()
                    .map(|checked| checked.encoded())
                    .transpose();
                match reserved {
                    Err(reason) => Verdict::Contradicted(reason),
                    Ok(_) if admitted.account != *account => Verdict::Contradicted(format!(
                        "the recording resolves account {:?}",
                        admitted.account
                    )),
                    Ok(_) if admitted.host != reading.host => Verdict::Contradicted(format!(
                        "the recording resolves host {:?}",
                        admitted.host
                    )),
                    Ok(reserved) if reserved.as_ref() != recorded => Verdict::Contradicted(
                        "the recording reserves other displayed depth".to_owned(),
                    ),
                    Ok(_) => Verdict::Supported,
                }
            }
        };
        Ok(finding(verdict))
    }
}
