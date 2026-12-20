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
use intake::execution::Cited;
use intake::Fold;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use tape::blob::BlobStore;
use tape::record::{Envelope, Record, Seq};
use tape::store::TapeReader;

use super::{admit_with_overlay_and_cell, note_pending_outcome, Local, PendingIntent};
use crate::applier::Undecoded;

mod releases;
use releases::{Releases, Review};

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
    /// Plane 2 shared-memory book cell witness recorded for taking orders admitted on Plane 1
    /// Custody (`None` for cancels, passive `post_only` orders, and legacy full-fold intents).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cell_witness: Option<intake::liquidity::CellWitness>,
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
    build: Option<[u8; 32]>,
    releases: Releases,
    replay: TapeReader,
    replay_peeked: Option<Envelope>,
    replay_cursor: u64,
    fold: Fold,
    undecoded: Undecoded,
    dispatch_gaps: Undecoded,
    grants: crate::grants::AuthorizedGrants,
    decisions: crate::grants::TapeChain,
    pending_tape: Vec<PendingIntent>,
    last_non_guard_cut: u64,
    guard_cancel_jumped: bool,
    dir: PathBuf,
    archive: Option<PathBuf>,
    blobs: BlobStore,
}

impl Auditor {
    /// Audit the tape in `dir` on ONE canonical `Fold`, reading pruned files from `archive` when given.
    pub fn open(dir: &Path, archive: Option<&Path>, blobs: BlobStore) -> io::Result<Self> {
        let open = || match archive {
            Some(archive) => TapeReader::open_with_archive(dir, archive),
            None => TapeReader::open(dir),
        };
        let fold = Fold::with_blob_store(blobs.clone());
        Ok(Self {
            scan: open()?,
            build: None,
            releases: Releases::Single,
            replay: open()?,
            replay_peeked: None,
            replay_cursor: 0,
            fold,
            undecoded: Undecoded::default(),
            dispatch_gaps: Undecoded::default(),
            grants: crate::grants::AuthorizedGrants::default(),
            decisions: crate::grants::TapeChain::default(),
            pending_tape: Vec::new(),
            last_non_guard_cut: 0,
            guard_cancel_jumped: false,
            dir: dir.to_owned(),
            archive: archive.map(Path::to_owned),
            blobs,
        })
    }

    /// Audit the tape's permanent/custody stream (skipping pruned rolling `seg_*.zst`).
    pub fn open_custody(dir: &Path, archive: Option<&Path>, blobs: BlobStore) -> io::Result<Self> {
        let open = || TapeReader::open_at_custody_with_archive(dir, archive, Seq(0));
        let fold = Fold::with_blob_store(blobs.clone());
        Ok(Self {
            scan: open()?,
            build: None,
            releases: Releases::Single,
            replay: open()?,
            replay_peeked: None,
            replay_cursor: 0,
            fold,
            undecoded: Undecoded::default(),
            dispatch_gaps: Undecoded::default(),
            grants: crate::grants::AuthorizedGrants::default(),
            decisions: crate::grants::TapeChain::default(),
            pending_tape: Vec::new(),
            last_non_guard_cut: 0,
            guard_cancel_jumped: false,
            dir: dir.to_owned(),
            archive: archive.map(Path::to_owned),
            blobs,
        })
    }

    /// Dispatch through the installed release pairs. A subprocess has no
    /// authority over the stop file and only reads its own capture's orders.
    pub fn bind_releases(&mut self, root: Option<PathBuf>, controls_stop: bool) -> Result<(), String> {
        self.releases = Releases::open(root, controls_stop)?;
        Ok(())
    }

    /// Fold the replay forward until it holds every receipt before `cut`.
    fn replay_to(&mut self, cut: u64) -> Result<(), String> {
        while self.replay_cursor < cut {
            let before = match self.replay_peeked.take() {
                Some(env) => env,
                None => {
                    let at = self.replay.next_seq();
                    match self
                        .replay
                        .read_next()
                        .map_err(|err| format!("replay the tape at {at:?}: {err}"))?
                    {
                        Some(env) => env,
                        None => {
                            return Err(format!("the tape ends at {at:?}, before cut {cut}"));
                        }
                    }
                }
            };
            if before.seq.0 >= cut {
                self.replay_peeked = Some(before);
                break;
            }
            let at = before.seq;
            let outcome = self.fold.take(&before);
            self.undecoded
                .note(&before, outcome.decode_error.as_ref());
            self.replay_cursor = at.0 + 1;
        }
        self.replay_cursor = self.replay_cursor.max(cut);
        Ok(())
    }

    /// A decision cites both sparse publishers, independently of the auditor's
    /// own custody or full replay. Reconstruct their exact heads from the tape.
    fn chain_at(&mut self, cut: u64) -> Result<[u8; 32], String> {
        self.decisions.at(&self.dir, self.archive.as_deref(), cut)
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
            if matches!(env.record, Record::Began { .. }) {
                self.grants = crate::grants::AuthorizedGrants::default();
            }
            if matches!(env.record, Record::Began { .. } | Record::OrderOutcome { .. }) {
                self.dispatch_gaps.note(&env, super::uncertain_dispatch(&env).as_ref());
            }
            if let Record::OrderIntent { origin, account, client_order_id, .. } = &env.record {
                let review = self.releases.review(
                    self.build, &self.dir, self.archive.as_deref(), self.blobs.root(),
                    false, &env,
                );
                let recorded = match review {
                    Ok(Review::Here) => None,
                    Ok(Review::OtherBuild) => continue,
                    Ok(Review::Recorded(verdict)) => Some(verdict),
                    Err(reason) => Some(Verdict::Contradicted(reason)),
                };
                if let Some(verdict) = recorded {
                    return Ok(Some(Finding {
                        intent: env.seq,
                        origin: origin.clone(),
                        account: account.clone(),
                        client_order_id: client_order_id.clone(),
                        verdict,
                    }));
                }
            }
            match &env.record {
                Record::EconomicDecision { .. } => {
                    self.grants.apply_recorded(&env.record)?;
                }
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
                    let mut finding = self.judge(&env)?;
                    if let Err(reason) = self.record_pending_intent(&env) {
                        finding.verdict = Verdict::Contradicted(reason.to_owned());
                    }
                    let retain_cut = if self.guard_cancel_jumped {
                        self.last_non_guard_cut
                    } else {
                        self.replay_cursor
                    };
                    self.pending_tape.retain(|intent| intent.seq >= retain_cut);
                    return Ok(Some(finding));
                }
                Record::Began { binary_sha256, .. } => {
                    self.build = Some(*binary_sha256);
                }
                Record::Frame { .. }
                | Record::Forecast { .. }
                | Record::Word { .. }
                | Record::Stopped { .. } => {}
            }
        }
    }

    fn record_pending_intent(&mut self, env: &Envelope) -> Result<(), &'static str> {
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
            return Err("missing pending order");
        };
        let worst_debit = read_decimal(worst_debit.as_bytes(), Exponents::None)
            .filter(|value| !value.is_negative())
            .ok_or("invalid pending order debit")?;
        let (mut listing_code, mut position, mut liquidity) = (None, None, None);
        if let Ok(meta) = serde_json::from_slice::<Value>(payload) {
            if let Some(body) = meta.get("body") {
                if let Ok(wire) =
                    codec::order_wire::decode_order_wire(origin, body, self.fold.folded())
                {
                    position = wire.position_commitment();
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
        // An instruction that reserves no cash can still commit inventory or depth.
        let released = listing_code.is_none() && worst_debit.is_zero();
        self.pending_tape.push(PendingIntent {
            seq: env.seq.0,
            origin: origin.clone(),
            account: account.clone(),
            client_order_id: client_order_id.clone(),
            asset: Asset::of(Scoped::of(b"asset", asset.as_bytes())),
            worst_debit,
            listing_code,
            position,
            liquidity,
            released,
            acted: false,
        });
        Ok(())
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
        if meta.get("decision").is_none_or(Value::is_null)
            && (self.grants.names(client_order_id) || meta.get("authorized_request").is_some())
        {
            return Ok(finding(Verdict::Contradicted("missing decision citation".into())));
        }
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
                self.replay_cursor,
                env.seq.0
            ))));
        }
        let backward_ok = self.guard_cancel_jumped && reading.cut >= self.last_non_guard_cut;
        if reading.cut < self.replay_cursor && !backward_ok {
            return Ok(finding(Verdict::Contradicted(format!(
                "admitted at cut {}, outside {}..={}",
                reading.cut,
                self.replay_cursor,
                env.seq.0
            ))));
        }
        // The decision the order cites was made on the state the tape holds at its cut.
        let mut authorized = None;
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
            let Ok(bytes) = serde_json::from_value::<Vec<u8>>(meta["authorized_request"].clone()) else {
                return Ok(finding(Verdict::Contradicted("missing authorized request".into())));
            };
            let Ok(order) = view::encoding::decode_all::<view::OrderRequest>(&bytes) else {
                return Ok(finding(Verdict::Contradicted("invalid authorized request".into())));
            };
            if order.client_order_id != *client_order_id
                || order.origin != *origin
                || order.deadline_monotonic_ns != *deadline_monotonic_ns
                || order.decision.as_ref().is_none_or(|d| {
                    d.cut != cited.cut
                        || d.menu != cited.menu
                        || d.chain != cited.chain
                        || d.alternative != cited.alternative
                })
            {
                return Ok(finding(Verdict::Contradicted("decision citation changed".into())));
            }
            if let Err(reason) = self.grants.consume(&order, env.stamp.monotonic_ns) {
                return Ok(finding(Verdict::Contradicted(reason.into())));
            }
            authorized = Some(order);
        }
        let temp_replay = if reading.cut < self.replay_cursor {
            let mut reader = match &self.archive {
                Some(archive) => TapeReader::open_with_archive(&self.dir, archive),
                None => TapeReader::open(&self.dir),
            }
            .map_err(|err| format!("open the tape again for cut {}: {err}", reading.cut))?;
            let mut fold = Fold::with_blob_store(self.blobs.clone());
            let mut undecoded = Undecoded::default();
            let mut cursor = 0u64;
            while cursor < reading.cut {
                let at = reader.next_seq();
                let Some(record) = reader
                    .read_next()
                    .map_err(|err| format!("refold the tape at {at:?}: {err}"))?
                else {
                    return Err(format!("the tape ends at {at:?}, before cut {}", reading.cut));
                };
                if record.seq.0 >= reading.cut {
                    break;
                }
                let seq = record.seq;
                let outcome = fold.take(&record);
                undecoded.note(&record, outcome.decode_error.as_ref());
                cursor = seq.0 + 1;
            }
            Some((fold, undecoded))
        } else {
            self.replay_to(reading.cut)?;
            None
        };
        let (folded, undecoded) = match temp_replay.as_ref() {
            Some((fold, undecoded)) => (fold.folded(), undecoded),
            None => (self.fold.folded(), &self.undecoded),
        };
        // Both replays above took every receipt below the admitted cut and none after it. Capture's
        // exact fold publishes no step for a frame of the market alone, so the view stands one past
        // the last receipt that had a step: at the admitted cut, or before it where the receipts
        // between were the market's. Never past it.
        if folded.view.cut_u64() > reading.cut {
            return Err(format!(
                "the replay is at cut {}, past the admitted cut {}",
                folded.view.cut_u64(),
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
            host: Some(reading.host.as_str().into()),
            credential_account: account.as_str().into(),
            credentialed: true,
            sessions: std::sync::Arc::new(reading
                .broker_client
                .map(|client| (reading.host.clone(), (account.clone(), client)))
                .into_iter()
                .collect()),
        };
        if let Some(order) = authorized {
            // The grant covers the request, not whatever a serializer happened
            // to put in the WAL. Rebuild it on the original terms and account.
            // For a contingent sequential child, verify its parent's confirmed
            // terminal fill on tape at `reading.cut` and derive the exact scaled
            // child quantity via `view::scale_contingent_quantity`.
            let effective = if let Some(parent) = &order.contingent {
                let Some(view::ParentFillOutcome::Terminal { filled: tape_filled }) =
                    folded.view.confirmed_parent_outcome(
                        &parent.origin,
                        parent.account.as_deref(),
                        &parent.client_order_id,
                    )
                else {
                    return Ok(finding(Verdict::Contradicted(
                        "contingent parent has no confirmed terminal fill".into(),
                    )));
                };
                if !tape_filled.is_positive() {
                    return Ok(finding(Verdict::Contradicted(
                        "contingent parent filled zero quantity".into(),
                    )));
                }
                let claimed = match meta.get("contingent_parent_filled").and_then(Value::as_str) {
                    Some(raw) => match view::parse_q_ratio(raw) {
                        Some(q) => q,
                        None => {
                            return Ok(finding(Verdict::Contradicted(
                                "invalid contingent_parent_filled".into(),
                            )))
                        }
                    },
                    None => parent.parent_quantity.clone(),
                };
                if !claimed.is_positive()
                    || matches!(claimed.compare(&tape_filled), exact::num::Cmp::Greater)
                {
                    return Ok(finding(Verdict::Contradicted(
                        "contingent_parent_filled exceeds tape fill".into(),
                    )));
                }
                let mut scaled = order.clone();
                let view::Act::Enter {
                    quantity,
                    immediate: true,
                    post_only: false,
                    ..
                } = &mut scaled.act
                else {
                    return Ok(finding(Verdict::Contradicted(
                        "contingent child must be immediate Enter".into(),
                    )));
                };
                let Some(expected_qty) = view::scale_contingent_quantity(
                    quantity,
                    &parent.parent_quantity,
                    &claimed,
                    &parent.child_lot,
                ) else {
                    return Ok(finding(Verdict::Contradicted(
                        "contingent scaled quantity is zero".into(),
                    )));
                };
                *quantity = expected_qty;
                scaled
            } else {
                order
            };
            let prepared = match super::prepare_request_bytes(folded, &effective, &local) {
                Ok(prepared) => prepared,
                Err(e) => return Ok(finding(Verdict::Contradicted(e.reason))),
            };
            let body: Value = if prepared.body_bytes.is_empty() {
                Value::Null
            } else {
                serde_json::from_slice(&prepared.body_bytes).map_err(|e| e.to_string())?
            };
            if meta["method"] != prepared.method || meta["target"] != prepared.target
                || body != meta["body"] || prepared.worst_debit != *worst_debit
                || prepared.worst_loss != *worst_loss || prepared.asset != *asset
                || prepared.cancel_client_order_id.as_deref() != meta["cancel_client_order_id"].as_str()
            {
                return Ok(finding(Verdict::Contradicted("wire differs from granted request".into())));
            }
        }
        let overlay: Vec<PendingIntent> = self
            .pending_tape
            .iter()
            .filter(|intent| intent.seq >= reading.cut && intent.seq < env.seq.0)
            .cloned()
            .collect();
        let verdict = match (
            admit_with_overlay_and_cell(folded, &overlay, &request, &local, None),
            self.dispatch_gaps.of(origin).or_else(|| undecoded.of(origin)),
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
            if self.last_non_guard_cut >= self.replay_cursor {
                self.guard_cancel_jumped = false;
            }
        }
        Ok(finding(verdict))
    }
}

fn hex(bytes: &[u8; 32]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[cfg(test)]
mod custody_lane_tests {
    use super::*;
    use tape::record::Direction;
    use tape::retention::StorageClass;
    use tape::store::{TapeConfig, TapeWriter};

    #[test]
    fn custody_auditor_and_tape_chain_skip_rolling_market_segments_with_exact_parity() {
        let dir = std::env::temp_dir().join(format!("semarb-w62-audit-custody-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("create tape");
        let run = 42u64;
        let began = writer
            .append_with_class(
                Record::Began {
                    run_id: run,
                    monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(),
                    binary_sha256: [0; 32],
                },
                StorageClass::Custody,
            )
            .expect("began");
        // Seed declared codecs so `intake::Session::reads` classifies Kalshi `ws/v2`
        // `orderbook_delta` strictly as `Place::one(Plane::Market)` (matching live capture).
        let sources_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        for frame in intake::provenance::load_scoped_bundle(&sources_dir, |_| false)
            .expect("load sources bundle")
            .frames
        {
            if frame.origin == "kalshi" || frame.origin == intake::provenance::DOCUMENT_ORIGIN {
                writer
                    .append_with_class(
                        Record::Frame {
                            stream_id: 99,
                            origin: frame.origin,
                            channel: frame.channel,
                            account: String::new(),
                            direction: Direction::In,
                            kind: 200,
                            payload: frame.payload,
                        },
                        StorageClass::Permanent,
                    )
                    .expect("declaration bundle frame");
            }
        }
        // Write rolling market-only frames (`seg_*.zst`) interleaved between permanent records.
        for i in 0..8u64 {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 7,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 0,
                        payload: format!(
                            "{{\"type\":\"orderbook_delta\",\"sid\":1,\"seq\":{},\"msg\":{{\"market_ticker\":\"KXW62\",\"price_dollars\":\"0.5000\",\"delta_fp\":\"1.00\",\"side\":\"yes\"}}}}",
                            i + 1
                        )
                        .into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("rolling market frame");
        }
        let ledger_rec = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 0,
                    payload: br#"{"type":"market_lifecycle_v2","sid":2,"seq":1,"msg":{"market_ticker":"KXW62","event_type":"activated"}}"#.to_vec(),
                },
                StorageClass::Permanent,
            )
            .expect("ledger frame");
        let after_rolling = writer
            .append_with_class(
                Record::Began {
                    run_id: run + 1,
                    monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(),
                    binary_sha256: [0; 32],
                },
                StorageClass::Custody,
            )
            .expect("second began");
        writer.close("done").expect("close");

        // Reference chain via `applier::step_chain` over permanent records (matching live ONE-`View`).
        let blobs = BlobStore::for_tape_dir(&dir);
        let codecs = codec::declared().expect("declared codecs");
        let mut full_reader = TapeReader::open(&dir).expect("open full");
        let mut running_chain = [0u8; 32];
        let mut expected_at_ledger = [0u8; 32];
        let mut expected_at_end = [0u8; 32];
        while let Some(env) = full_reader.read_next().expect("read full") {
            if crate::applier::is_permanent_record(&codecs, &env) {
                running_chain = crate::applier::step_chain(&running_chain, &env).expect("step_chain");
            }
            if env.seq == ledger_rec.seq {
                expected_at_ledger = running_chain;
            }
            if env.seq == after_rolling.seq {
                expected_at_end = running_chain;
            }
        }
        assert_ne!(expected_at_end, [0u8; 32]);

        // Physically remove all rolling `seg_*.zst` files: `TapeChain::at` and `Auditor::open_custody`
        // MUST NEVER open rolling segments and must reproduce the exact chain digests!
        let mut removed_segs = 0usize;
        for entry in std::fs::read_dir(&dir).expect("read_dir") {
            let path = entry.expect("entry").path();
            if path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|name| name.split('_').next() == Some("seg"))
            {
                std::fs::remove_file(&path).expect("remove rolling seg");
                removed_segs += 1;
            }
        }
        assert!(removed_segs > 0, "expected rolling seg_*.zst to exist before removal");

        let mut chain = crate::grants::TapeChain::default();
        assert_eq!(
            chain.at(&dir, None, ledger_rec.seq.0 + 1).expect("chain at ledger"),
            expected_at_ledger
        );
        assert_eq!(
            chain.at(&dir, None, after_rolling.seq.0 + 1).expect("chain at end"),
            expected_at_end
        );
        // Rewind to earlier cut also matches with zero rolling segments on disk.
        assert_eq!(
            chain.at(&dir, None, began.seq.0 + 1).expect("rewind chain"),
            chain.at(&dir, None, began.seq.0 + 1).expect("repeat chain")
        );
        // Adversarial: future cut past tape end (remember `writer.close` wrote `Stopped` at
        // `after_rolling.seq.0 + 1`, so exclusive end is `after_rolling.seq.0 + 2`) still fails closed.
        assert!(chain.at(&dir, None, after_rolling.seq.0 + 3).is_err());

        // `Auditor::open_custody` opens and scans cleanly to EOF with zero rolling segments on disk.
        let mut auditor = Auditor::open_custody(&dir, None, blobs).expect("open_custody");
        assert!(auditor.judge_next().expect("judge_next").is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
