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
//!
//! An order that cites the decision it comes from ([`view::DecisionRef`]) cites the state the
//! decision was made on by its cut and the bus chain's digest through that cut. The auditor's
//! fold publishes as capture's does ([`intake::bus::Publisher`]), so it has the tape's own chain
//! at that cut, and a decision that cites another is a contradiction.

use std::io;
use std::path::{Path, PathBuf};

use exact::decimal::{read as read_decimal, Exponents};
use exact::name::{Asset, Scoped};
use exact::num::Q;
use intake::bus::Publisher;
use intake::execution::Cited;
use intake::Fold;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use tape::blob::BlobStore;
use tape::record::{Envelope, Record, Seq};
use tape::store::TapeReader;

use super::{admit_with_overlay, note_pending_outcome, Local, PendingIntent};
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
    /// The intent was recovered from the durable custody `write_ahead` log after an abrupt crash
    /// dropped transient market records behind it (`reading.cut > tape_seq` and
    /// `reading.cut <= original_seq` as certified by `RetentionRecord::CustodyRecovered`).
    /// Non-halting: the pre-crash cut cannot be replayed because those transient frames never
    /// reached disk, while the original sequence bound is verified against retention metadata.
    CrashRecovered,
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
    fold: Publisher,
    undecoded: Undecoded,
    pending_tape: Vec<PendingIntent>,
    last_non_guard_cut: u64,
    guard_cancel_jumped: bool,
    dir: PathBuf,
    archive: Option<PathBuf>,
    blobs: BlobStore,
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
            fold: Publisher::new(Fold::with_blob_store(blobs.clone())),
            undecoded: Undecoded::default(),
            pending_tape: Vec::new(),
            last_non_guard_cut: 0,
            guard_cancel_jumped: false,
            dir: dir.to_owned(),
            archive: archive.map(Path::to_owned),
            blobs,
        })
    }

    /// Fold the replay forward until it holds every receipt before `cut`.
    fn replay_to(&mut self, cut: u64) -> Result<(), String> {
        while self.replay.next_seq().0 < cut {
            let at = self.replay.next_seq();
            let before = self
                .replay
                .read_next()
                .map_err(|err| format!("replay the tape at {at:?}: {err}"))?
                .ok_or_else(|| format!("the tape ends at {at:?}, before cut {cut}"))?;
            let published = self
                .fold
                .take(&before)
                .map_err(|err| format!("fold {at:?}: {err}"))?;
            self.undecoded
                .note(&before, published.step.decode_error.as_ref());
        }
        Ok(())
    }

    /// The tape's chain through every receipt before `cut`: the replay's own where it has not
    /// passed `cut`, else a fold of the tape from its first record to `cut`.
    fn chain_at(&mut self, cut: u64) -> Result<[u8; 32], String> {
        if self.replay.next_seq().0 <= cut {
            self.replay_to(cut)?;
            return Ok(self.fold.chain());
        }
        let mut reader = match &self.archive {
            Some(archive) => TapeReader::open_with_archive(&self.dir, archive),
            None => TapeReader::open(&self.dir),
        }
        .map_err(|err| format!("open the tape again for cut {cut}: {err}"))?;
        let mut publisher = Publisher::new(Fold::with_blob_store(self.blobs.clone()));
        while reader.next_seq().0 < cut {
            let at = reader.next_seq();
            let record = reader
                .read_next()
                .map_err(|err| format!("refold the tape at {at:?}: {err}"))?
                .ok_or_else(|| format!("the tape ends at {at:?}, before cut {cut}"))?;
            publisher
                .take(&record)
                .map_err(|err| format!("refold {at:?}: {err}"))?;
        }
        Ok(publisher.chain())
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
            match &env.record {
                Record::OrderOutcome {
                    origin,
                    account,
                    client_order_id,
                    status,
                    ..
                } => {
                    note_pending_outcome(
                        &mut self.pending_tape,
                        origin,
                        account,
                        client_order_id,
                        *status,
                    );
                }
                Record::OrderIntent { .. } => {
                    let finding = self.judge(&env)?;
                    self.record_pending_intent(&env);
                    let retain_cut = if self.guard_cancel_jumped {
                        self.last_non_guard_cut
                    } else {
                        self.replay.next_seq().0
                    };
                    self.pending_tape.retain(|intent| intent.seq >= retain_cut);
                    return Ok(Some(finding));
                }
                Record::Began { .. }
                | Record::Frame { .. }
                | Record::Forecast { .. }
                | Record::EconomicDecision { .. }
                | Record::Word { .. }
                | Record::Stopped { .. } => {}
            }
        }
    }

    fn record_pending_intent(&mut self, env: &Envelope) {
        let Record::OrderIntent {
            client_order_id,
            origin,
            account,
            asset,
            worst_debit,
            payload,
            ..
        } = &env.record
        else {
            return;
        };
        let debit = read_decimal(worst_debit.as_bytes(), Exponents::None);
        let (mut listing_code, mut liquidity) = (None, None);
        if let Ok(meta) = serde_json::from_slice::<Value>(payload) {
            if let Some(body) = meta.get("body") {
                if let Ok(wire) =
                    codec::order_wire::decode_order_wire(origin, body, self.fold.folded())
                {
                    listing_code = Some(wire.listing_code);
                }
            }
            if let Some(v) = meta.get("liquidity").filter(|v| !v.is_null()) {
                if let Ok(r) =
                    codec::liquidity::decode_reservation(v, &self.fold.folded().view, env.seq.0)
                {
                    liquidity = Some(r);
                }
            }
        }
        let (released, worst_debit) = match debit {
            Some(q) if q.is_positive() => (false, q),
            Some(q) => (true, q),
            None => (true, Q::zero()),
        };
        self.pending_tape.push(PendingIntent {
            seq: env.seq.0,
            origin: origin.clone(),
            account: account.clone(),
            client_order_id: client_order_id.clone(),
            asset: Asset::of(Scoped::of(b"asset", asset.as_bytes())),
            worst_debit,
            listing_code,
            liquidity,
            released,
            acted: false,
        });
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
        let is_guard_cancel = meta.get("guard_cancel").and_then(Value::as_bool) == Some(true);
        if reading.cut > env.seq.0 {
            let orig = self
                .scan
                .custody_original_seq(env.seq)
                .map_err(|err| format!("read custody recovery record at {:?}: {err}", env.seq))?;
            if orig.is_some_and(|o| reading.cut <= o.0) {
                return Ok(finding(Verdict::CrashRecovered));
            }
            return Ok(finding(Verdict::Contradicted(format!(
                "admitted at cut {}, outside {}..={}",
                reading.cut,
                self.replay.next_seq().0,
                env.seq.0
            ))));
        }
        let backward_ok = self.guard_cancel_jumped && reading.cut >= self.last_non_guard_cut;
        if reading.cut < self.replay.next_seq().0 && !backward_ok {
            return Ok(finding(Verdict::Contradicted(format!(
                "admitted at cut {}, outside {}..={}",
                reading.cut,
                self.replay.next_seq().0,
                env.seq.0
            ))));
        }
        // The decision the order cites was made on the state the tape holds at its cut.
        if let Some(cited) = meta.get("decision").filter(|value| !value.is_null()) {
            let cited: Cited = match serde_json::from_value(cited.clone()) {
                Ok(cited) => cited,
                Err(err) => {
                    return Ok(finding(Verdict::Contradicted(format!(
                        "the cited decision is not a decision: {err}"
                    ))))
                }
            };
            if cited.cut > reading.cut {
                return Ok(finding(Verdict::Contradicted(format!(
                    "the decision cites cut {}, after the admitted cut {}",
                    cited.cut, reading.cut
                ))));
            }
            let chain = self.chain_at(cited.cut)?;
            if chain != cited.chain {
                return Ok(finding(Verdict::Contradicted(format!(
                    "the decision cites chain {} at cut {}; the tape's chain there is {}",
                    hex(&cited.chain),
                    cited.cut,
                    hex(&chain)
                ))));
            }
        }
        let temp_replay = if reading.cut < self.replay.next_seq().0 {
            let mut reader = match &self.archive {
                Some(archive) => TapeReader::open_with_archive(&self.dir, archive),
                None => TapeReader::open(&self.dir),
            }
            .map_err(|err| format!("open the tape again for cut {}: {err}", reading.cut))?;
            let mut publisher = Publisher::new(Fold::with_blob_store(self.blobs.clone()));
            let mut undecoded = Undecoded::default();
            while reader.next_seq().0 < reading.cut {
                let at = reader.next_seq();
                let record = reader
                    .read_next()
                    .map_err(|err| format!("refold the tape at {at:?}: {err}"))?
                    .ok_or_else(|| format!("the tape ends at {at:?}, before cut {}", reading.cut))?;
                let published = publisher
                    .take(&record)
                    .map_err(|err| format!("refold {at:?}: {err}"))?;
                undecoded.note(&record, published.step.decode_error.as_ref());
            }
            Some((publisher, undecoded))
        } else {
            self.replay_to(reading.cut)?;
            None
        };
        let (folded, undecoded) = match temp_replay.as_ref() {
            Some((publisher, undecoded)) => (publisher.folded(), undecoded),
            None => (self.fold.folded(), &self.undecoded),
        };
        let view = &folded.view;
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
            "account": account,
            "method": meta["method"],
            "target": meta["target"],
            "worst_debit": worst_debit,
            "worst_loss": worst_loss,
            "asset": asset,
            "deadline_monotonic_ns": deadline_monotonic_ns,
        });
        for carried in [
            "body",
            "cancel_client_order_id",
            "post_cancel_encumbrance",
            "decision",
        ] {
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
        let overlay: Vec<PendingIntent> = self
            .pending_tape
            .iter()
            .filter(|intent| intent.seq >= reading.cut && intent.seq < env.seq.0)
            .cloned()
            .collect();
        let verdict = match (
            admit_with_overlay(folded, &overlay, &request, &local),
            undecoded.of(origin),
        ) {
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
        if is_guard_cancel {
            self.guard_cancel_jumped = true;
        } else {
            self.last_non_guard_cut = self.last_non_guard_cut.max(reading.cut);
            if self.last_non_guard_cut >= self.replay.next_seq().0 {
                self.guard_cancel_jumped = false;
            }
        }
        Ok(finding(verdict))
    }
}

fn hex(bytes: &[u8; 32]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}
