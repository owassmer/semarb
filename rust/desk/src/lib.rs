//! The desk: key-less tape follower, optional learned state stepper, rulebook reader, and decision
//! engine.
//!
//! Security boundary: `desk` never links `wire` or `capture` and holds no venue keys or sockets.
//! Live following and historical replay both execute `Desk::step_one`, running the identical
//! `intake::Fold` (+ optional `latent::Latent::step`) transition record by record. Inspection
//! commands (`count`, `streams`, `books`, `reconcile`, `rulebooks`) open in view-only mode via
//! [`Desk::open_view_only`] so zero neural steps are wasted when no latent read is requested.

pub mod decide;
pub mod economic;
pub mod persistence;
pub mod settlement;
pub mod shadow;

pub use proposer;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use exact::num::Mag;
use intake::Fold;
use latent::{Latent, LatentError, LatentState};
use serde_json::Value;
use tape::blob::BlobStore;
use tape::record::{Direction, Record};
use tape::store::TapeReader;
use view::{Stamp, View};

#[derive(Debug)]
pub enum DeskError {
    Tape(io::Error),
    Latent(LatentError),
}

impl fmt::Display for DeskError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeskError::Tape(err) => write!(f, "tape read error: {err}"),
            DeskError::Latent(err) => write!(f, "latent step error: {err}"),
        }
    }
}

impl std::error::Error for DeskError {}

/// One declared capture stream announced in `capture:runtime/streams`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredStream {
    pub origin: String,
    pub channel: String,
    pub kind: String,
    pub required: bool,
}

/// Live record and frame counts folded by the desk.
#[derive(Debug, Default, Clone)]
pub struct DeskCounts {
    pub records: u64,
    pub economic_decisions: u64,
    pub events: u64,
    pub decode_errors: u64,
    pub stepped: u64,
    pub by_origin: BTreeMap<String, u64>,
    pub by_channel: BTreeMap<(String, String), u64>,
    pub decode_error_counts: BTreeMap<(String, String, String), u64>,
    pub decode_error_samples: BTreeMap<(String, String, String), String>,
    pub declared_streams: BTreeMap<u64, DeclaredStream>,
    pub subscribed_streams: BTreeSet<u64>,
    pub answered_streams: BTreeSet<u64>,
}

impl DeskCounts {
    /// Count of declared streams required to answer before promotion.
    pub fn streams_declared(&self) -> usize {
        self.declared_streams
            .values()
            .filter(|d| d.required)
            .count()
    }

    /// Count of required declared streams that have answered cleanly after subscribing.
    pub fn streams_answered(&self) -> usize {
        self.declared_streams
            .iter()
            .filter(|(id, d)| d.required && self.answered_streams.contains(id))
            .count()
    }

    /// Every required declared stream that has not yet answered cleanly.
    pub fn pending_streams(&self) -> Vec<(u64, &DeclaredStream, bool)> {
        self.declared_streams
            .iter()
            .filter(|(id, d)| d.required && !self.answered_streams.contains(id))
            .map(|(id, d)| (*id, d, self.subscribed_streams.contains(id)))
            .collect()
    }
}

/// The desk following a tape through `intake::Fold` and optional `latent::Latent`.
pub struct Desk {
    reader: TapeReader,
    fold: Fold,
    latent: Option<(Latent, LatentState)>,
    counts: DeskCounts,
    stopped_reason: Option<String>,
}

impl Desk {
    /// Open a desk with both exact `View` folding and `Latent` stepping enabled.
    pub fn open(tape_dir: &Path, latent: Latent) -> Result<Self, DeskError> {
        let reader = TapeReader::open(tape_dir).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: Some((latent, LatentState::new())),
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Open a pure exact `View` desk without instantiating or stepping `Latent` weights.
    pub fn open_view_only(tape_dir: &Path) -> Result<Self, DeskError> {
        let reader = TapeReader::open(tape_dir).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Reconstruct the full timeline using SHA-256-verified archived rolling segments.
    pub fn open_view_only_with_archive(
        tape_dir: &Path,
        archive_dir: &Path,
    ) -> Result<Self, DeskError> {
        let reader =
            TapeReader::open_with_archive(tape_dir, archive_dir).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Open a pure exact `View` desk reading 100% of permanent `ledger_*` records to live EOF
    /// while capping rolling `seg_*` frames at `max_rolling` (for fast promotion readiness checks).
    pub fn open_view_only_with_rolling_limit(
        tape_dir: &Path,
        max_rolling: u64,
    ) -> Result<Self, DeskError> {
        let reader =
            TapeReader::open_with_rolling_limit(tape_dir, max_rolling).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Override the content-addressed blob directory checked during folding and lazy document loads.
    pub fn set_blob_dir(&mut self, blob_dir: PathBuf) {
        let store = BlobStore::new(blob_dir.clone());
        self.reader.set_blob_dir(blob_dir);
        self.fold.set_blob_store(store);
    }

    /// Content-addressed blob store bound to this desk.
    pub fn blob_store(&self) -> BlobStore {
        self.reader.blob_store()
    }

    /// Load venue term JSON files from `dir` directly into this desk's `View`.
    pub fn load_venue_terms_dir(&mut self, dir: &Path) -> Result<usize, String> {
        self.fold
            .load_venue_terms_dir(dir)
            .map_err(|err| err.to_string())
    }

    /// Fold (and optionally step `Latent` on) one tape record, returning `Ok(Some(seq))` or
    /// `Ok(None)` at current EOF.
    pub fn step_one(&mut self) -> Result<Option<u64>, DeskError> {
        Ok(self.step_with_events()?.map(|out| out.cut))
    }

    /// Same canonical transition, moving out the decoded events and raw receipt
    /// rather than recovering a timestamp from the view's running maximum.
    pub(crate) fn step_with_events(&mut self) -> Result<Option<intake::FoldOutcome>, DeskError> {
        self.step_observed(|_| Ok(()))
    }

    /// Let an audit cursor commit exactly the envelope about to enter the canonical fold.
    pub(crate) fn step_observed(
        &mut self,
        observe: impl FnOnce(&tape::record::Envelope) -> Result<(), DeskError>,
    ) -> Result<Option<intake::FoldOutcome>, DeskError> {
        let Some(env) = self.reader.read_next().map_err(DeskError::Tape)? else {
            return Ok(None);
        };
        observe(&env)?;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        let flow = match &env.record {
            Record::Frame {
                stream_id,
                origin,
                channel,
                direction,
                payload,
                ..
            } => {
                if origin == "capture"
                    && channel == "runtime/streams"
                    && *direction == Direction::In
                {
                    if let Ok(v) = serde_json::from_slice::<Value>(payload) {
                        if let Some(arr) = v.get("streams").and_then(Value::as_array) {
                            for item in arr {
                                if let (Some(id), Some(orig), Some(ch), Some(kind)) = (
                                    item.get("stream_id").and_then(Value::as_u64),
                                    item.get("origin").and_then(Value::as_str),
                                    item.get("channel").and_then(Value::as_str),
                                    item.get("kind").and_then(Value::as_str),
                                ) {
                                    let req =
                                        item.get("required").and_then(Value::as_bool) == Some(true);
                                    self.counts.declared_streams.insert(
                                        id,
                                        DeclaredStream {
                                            origin: orig.to_owned(),
                                            channel: ch.to_owned(),
                                            kind: kind.to_owned(),
                                            required: req,
                                        },
                                    );
                                }
                            }
                        }
                    }
                } else {
                    if *direction == Direction::Out {
                        self.counts.subscribed_streams.insert(*stream_id);
                        if let Some(ds) = self.counts.declared_streams.get_mut(stream_id) {
                            ds.required = true;
                        }
                    }
                    *self.counts.by_origin.entry(origin.clone()).or_insert(0) += 1;
                    *self
                        .counts
                        .by_channel
                        .entry((origin.clone(), channel.clone()))
                        .or_insert(0) += 1;
                }
                Some(format!("{origin}:{channel}"))
            }
            Record::Stopped { reason } => {
                self.stopped_reason = Some(reason.clone());
                None
            }
            Record::EconomicDecision { .. } => {
                self.counts.economic_decisions += 1;
                None
            }
            Record::Began { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::Word { .. } => None,
        };

        let out = self.fold.take(&env);
        self.counts.records += 1;
        self.counts.events += u64::try_from(out.events.len()).expect("len fits u64");

        if out.decode_error.is_none() {
            if let Record::Frame {
                stream_id,
                origin,
                direction: Direction::In,
                ..
            } = &env.record
            {
                if origin != "capture" {
                    if let Some(ds) = self.counts.declared_streams.get(stream_id) {
                        let needs_sub = ds.kind == "ws" || ds.kind == "brokerage";
                        if !needs_sub || self.counts.subscribed_streams.contains(stream_id) {
                            self.counts.answered_streams.insert(*stream_id);
                        }
                    }
                }
            }
        }

        if let Some(ref err) = out.decode_error {
            self.counts.decode_errors += 1;
            let key = (err.origin.clone(), err.channel.clone(), err.detail.clone());
            *self
                .counts
                .decode_error_counts
                .entry(key.clone())
                .or_insert(0) += 1;
            if let std::collections::btree_map::Entry::Vacant(vac) =
                self.counts.decode_error_samples.entry(key)
            {
                if let Record::Frame { payload, .. } = &env.record {
                    let slice = if payload.len() > 240 {
                        &payload[..240]
                    } else {
                        payload.as_slice()
                    };
                    vac.insert(String::from_utf8_lossy(slice).into_owned());
                }
            }
            if let Some((latent, state)) = &mut self.latent {
                if let Some(ref f) = flow {
                    latent
                        .step_owed(state, self.fold.view(), f)
                        .map_err(DeskError::Latent)?;
                } else {
                    state.pass(self.fold.view());
                }
            }
        } else if !out.events.is_empty() {
            if let Some((latent, state)) = &mut self.latent {
                latent
                    .step(state, self.fold.view(), stamp, flow.as_deref(), &out.events)
                    .map_err(DeskError::Latent)?;
                self.counts.stepped += 1;
            }
        } else if let Some((_, state)) = &mut self.latent {
            state.pass(self.fold.view());
        }
        Ok(Some(out))
    }

    /// Consume every record currently available on the tape, returning the count processed.
    pub fn catch_up(&mut self) -> Result<u64, DeskError> {
        let mut n = 0u64;
        while self.step_one()?.is_some() {
            n += 1;
        }
        Ok(n)
    }

    /// Consume up to `max_records` currently available records on the tape, returning the count
    /// processed (used by bounded live cut checks on high-volume tapes).
    pub fn catch_up_limit(&mut self, max_records: u64) -> Result<u64, DeskError> {
        let mut n = 0u64;
        while n < max_records && self.step_one()?.is_some() {
            n += 1;
        }
        Ok(n)
    }

    /// Bounded-RAM keeper-only reconciliation projection over the tape (`B2` inspection only;
    /// explicitly NOT a full-market or full-conservation decision, as it omits public catalogs,
    /// books, raw `AccountSourceServed` bodies, and public determinations).
    ///
    /// Keeps 100% of non-frame records, all `Direction::Out` frames, all authenticated frames
    /// (`!account.is_empty()`), all `ibkr` / `flex/statement` / `tws/v228` frames (even when
    /// `account` is blank), all `terms` (`venue/terms`, `venue/document`), and all `capture`
    /// runtime frames, skipping only explicitly enumerated unauthenticated public market/catalog
    /// frames before JSON decode and retaining strictly keeper/account/custody/term events.
    /// Returns `(total_records, skipped_public_frames)`.
    pub fn catch_up_keeper_only(&mut self) -> Result<(u64, u64), DeskError> {
        let mut total = 0u64;
        let mut skipped_public = 0u64;
        while let Some(env) = self.reader.read_next().map_err(DeskError::Tape)? {
            total += 1;
            let skip_frame = match &env.record {
                Record::Frame {
                    origin,
                    channel,
                    account,
                    direction: Direction::In,
                    payload,
                    ..
                } if account.is_empty() => is_skippable_public_catalog_frame(origin, channel, payload),
                Record::Frame { .. }
                | Record::Began { .. }
                | Record::Stopped { .. }
                | Record::Word { .. }
                | Record::OrderIntent { .. }
                | Record::OrderOutcome { .. }
                | Record::Forecast { .. }
                | Record::EconomicDecision { .. } => false,
            };
            if skip_frame {
                skipped_public += 1;
                let stamp = Stamp {
                    wall_ns: env.stamp.wall_ns,
                    monotonic_ns: env.stamp.monotonic_ns,
                };
                self.fold.view_mut().advance(env.seq.0, stamp);
                self.counts.records += 1;
                continue;
            }
            let out = self.fold.take_projected(&env, |ev| {
                matches!(
                    ev,
                    view::Event::BalanceAttested { .. }
                        | view::Event::PositionAttested { .. }
                        | view::Event::CashPosting { .. }
                        | view::Event::AccountEvidence { .. }
                        | view::Event::PositionEvidence { .. }
                        | view::Event::HistoryWindow { .. }
                        | view::Event::Fill { .. }
                        | view::Event::OrderState { .. }
                        | view::Event::AccountTerms { .. }
                        | view::Event::AccountLifecycle { .. }
                        | view::Event::VenueTermDeclared(_)
                        | view::Event::SourceServed { .. }
                        | view::Event::WordStated { .. }
                        | view::Event::OrderSubmitted { .. }
                        | view::Event::OrderDispatched { .. }
                        | view::Event::Maintenance { .. }
                )
            });
            self.counts.records += 1;
            self.counts.events += u64::try_from(out.events.len()).expect("len fits u64");
            if let Some(ref err) = out.decode_error {
                self.counts.decode_errors += 1;
                let key = (err.origin.clone(), err.channel.clone(), err.detail.clone());
                *self
                    .counts
                    .decode_error_counts
                    .entry(key)
                    .or_insert(0) += 1;
            }
        }
        Ok((total, skipped_public))
    }

    pub fn view(&self) -> &View {
        self.fold.view()
    }

    pub fn fold_mut(&mut self) -> &mut Fold {
        &mut self.fold
    }

    pub fn state(&self) -> Option<&LatentState> {
        self.latent.as_ref().map(|(_, s)| s)
    }

    pub fn latent(&self) -> Option<&Latent> {
        self.latent.as_ref().map(|(l, _)| l)
    }

    pub fn counts(&self) -> &DeskCounts {
        &self.counts
    }

    pub fn stopped_reason(&self) -> Option<&str> {
        self.stopped_reason.as_deref()
    }

    pub fn cut(&self) -> Mag {
        self.fold.view().cut()
    }
}

/// Summary of a clean public-only standing observation tape export (`desk export-public`).
#[derive(Debug, Clone)]
pub struct PublicExportSummary {
    pub source_tape_id: String,
    pub exported_records: u64,
    pub skipped_records: u64,
    pub first_orig_seq: Option<u64>,
    pub last_orig_seq: Option<u64>,
}

/// Explicit positive allowlist of unauthenticated public market-data/catalog frames that carry
/// zero keeper/account/term/custody evidence (used to skip JSON decode in `--keeper-only`).
/// Never skips `ibkr` (`flex/statement`, `tws/v228`), `terms` (`venue/terms`, `venue/document`),
/// `capture`, or any authenticated or unrecognized channel.
fn is_skippable_public_catalog_frame(origin: &str, channel: &str, payload: &[u8]) -> bool {
    if channel == "venue/terms" || origin == "governing-document" {
        return false;
    }
    if matches!(
        origin,
        "deribit" | "okx" | "kraken" | "polymarket-intl" | "cloudflare_ntp" | "ludlow" | "cftc"
    ) {
        return true;
    }
    if origin == "kalshi" && channel == "ws/v2" {
        return is_public_kalshi_ws_payload(payload);
    }
    if origin == "kalshi-margin" && channel == "ws/margin" {
        return is_public_kalshi_margin_ws_payload(payload);
    }
    matches!(
        (origin, channel),
        (
            "kalshi",
            "rest/multivariate_events"
                | "rest/events_open"
                | "rest/events_unopened"
                | "rest/events_closed"
                | "rest/events_settled"
                | "rest/markets"
                | "rest/historical_markets"
                | "rest/series"
                | "rest/incentives"
                | "rest/incentive_schedules"
                | "rest/dlp_programs"
                | "rest/rfqs"
                | "rest/mve_collections"
                | "rest/milestones"
                | "rest/structured_targets"
                | "rest/live_data_batch"
                | "rest/live_data_game_stats"
                | "rest/margin_trades"
        ) | (
            "polymarket-us",
            "ws/markets" | "rest/events_open" | "rest/events_closed" | "rest/markets" | "rest/incentives"
        ) | (
            "coinbase",
            "ws/l2" | "ws/ticker" | "ws/market_trades" | "rest/products"
        )
    ) || (origin == "kalshi"
        && channel.split_once('/').is_some_and(|(a, rest)| {
            a == "rest" && rest.split_once('/').is_some_and(|(b, _)| b == "weather")
        }))
}

fn has_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty()
        && haystack.len() >= needle.len()
        && haystack.windows(needle.len()).any(|w| w == needle)
}

/// Positive content check for Kalshi `ws/v2` frames (both SBE v1 binary and JSON): admits ONLY
/// public market-data, RFQ-creation/deletion/quote-broadcast, lifecycle, and benchmark payloads;
/// refuses every private fill, order, position, execution, or unrecognized frame.
fn is_public_kalshi_ws_payload(payload: &[u8]) -> bool {
    if payload.is_empty() {
        return false;
    }
    if payload[0] != b'{' {
        // SBE v1 header: blockLength(u16), templateId(u16), schemaId(u16), version(u16).
        if payload.len() < 8 {
            return false;
        }
        let template_id = u16::from_le_bytes([payload[2], payload[3]]);
        // Public SBE templates only (strictly excluding 3 OwnerOrderbookDelta, 6 Fill,
        // 7 MarketPosition, 19 QuoteAccepted, 20 QuoteExecuted, 25/26/27 UserOrder/BatchExecuted).
        return matches!(
            template_id,
            1 | 2 | 4 | 5 | 8 | 9 | 10 | 11 | 16 | 17 | 18 | 21 | 22 | 23 | 24
        );
    }
    // JSON `ws/v2`: strictly require a known public message type and zero private markers.
    for priv_marker in [
        b"\"type\":\"fill\"".as_slice(),
        b"\"type\":\"market_position\"".as_slice(),
        b"\"type\":\"user_order\"".as_slice(),
        b"\"type\":\"quote_accepted\"".as_slice(),
        b"\"type\":\"quote_executed\"".as_slice(),
        b"\"type\":\"batch_quote_accepted\"".as_slice(),
        b"\"type\":\"batch_quote_executed\"".as_slice(),
        b"\"type\":\"rfq_batch_executed\"".as_slice(),
        b"\"type\":\"order_group_updates\"".as_slice(),
    ] {
        if has_bytes(payload, priv_marker) {
            return false;
        }
    }
    [
        b"\"type\":\"orderbook_snapshot\"".as_slice(),
        b"\"type\":\"orderbook_delta\"".as_slice(),
        b"\"type\":\"ticker\"".as_slice(),
        b"\"type\":\"trade\"".as_slice(),
        b"\"type\":\"market_lifecycle_v2\"".as_slice(),
        b"\"type\":\"multivariate_market_lifecycle\"".as_slice(),
        b"\"type\":\"cover_market_lifecycle\"".as_slice(),
        b"\"type\":\"event_lifecycle\"".as_slice(),
        b"\"type\":\"milestone_updated\"".as_slice(),
        b"\"type\":\"cfbenchmarks_value\"".as_slice(),
        b"\"type\":\"cfbenchmarks_value_5hz\"".as_slice(),
        b"\"type\":\"pyth_value\"".as_slice(),
        b"\"type\":\"rfq_created\"".as_slice(),
        b"\"type\":\"rfq_deleted\"".as_slice(),
        b"\"type\":\"quote_created\"".as_slice(),
        b"\"type\":\"rfq_batch_created\"".as_slice(),
        b"\"type\":\"rfq_batch_deleted\"".as_slice(),
        b"\"type\":\"rfq_batch_best_quotes\"".as_slice(),
        b"\"type\":\"batch_quote_created\"".as_slice(),
    ]
    .iter()
    .any(|pat| has_bytes(payload, pat))
}

/// Positive content check for `kalshi-margin` `ws/margin` frames: strictly public SBE templates
/// (`1` snapshot, `2` delta, `4` trade, `5` ticker).
fn is_public_kalshi_margin_ws_payload(payload: &[u8]) -> bool {
    if payload.len() < 8 || payload[0] == b'{' {
        return false;
    }
    let template_id = u16::from_le_bytes([payload[2], payload[3]]);
    matches!(template_id, 1 | 2 | 4 | 5)
}

/// Strict POSITIVE-ALLOWLIST eligibility check for `export_public_tape` (fail-closed: never
/// default-public!).
///
/// Refuses every non-`Frame` record (`Word`, `OrderIntent`, `OrderOutcome`, `Forecast`,
/// `EconomicDecision`), every frame with a non-empty `account`, every `ibkr` (`flex/statement`,
/// `tws/v228`), every `ws/private` / `ws/user` / authenticated REST channel, every private SBE
/// or JSON payload, and every unrecognized channel.
pub fn is_strictly_public_frame(record: &Record) -> bool {
    let Record::Frame {
        origin,
        channel,
        account,
        direction,
        kind,
        payload,
        ..
    } = record
    else {
        return false;
    };
    if !account.is_empty() || *direction != Direction::In {
        return false;
    }
    if (*kind == 200 && channel == "venue/terms") || origin == "governing-document" {
        return true;
    }
    is_skippable_public_catalog_frame(origin, channel, payload)
}

/// Project strictly public frames from `src_dir` into a brand-new, contiguous, `TapeWriter`-sealed
/// public observation tape at `dst_dir` starting from a fresh `Record::Began` (`Seq(0)`), writing
/// exact original-sequence lineage into `dst_dir/source_seq_map.jsonl`.
///
/// When `last_segments` is `Some(n)`, reads venue terms from `ledger_00000000.zst` plus the newest
/// `n` closed `ledger_*.zst` and `seg_*.zst` files (never touching open live tails when `> 1`
/// segment exists) so live 35+ GB host tapes export in seconds with zero private exposure.
pub fn export_public_tape(
    src_dir: &Path,
    dst_dir: &Path,
    last_segments: Option<usize>,
    max_records: Option<u64>,
) -> Result<PublicExportSummary, String> {
    use std::io::Write;
    use tape::retention::StorageClass;
    use tape::segment::SegmentReader;
    use tape::store::{list_ledger_segments, list_segments, TapeConfig, TapeWriter};

    let source_tape_id = match std::fs::read_to_string(src_dir.join(".tape_id")) {
        Ok(s) => s.trim().to_owned(),
        Err(_) => "unknown".to_owned(),
    };
    let ledgers =
        list_ledger_segments(src_dir).map_err(|e| format!("list ledger segments: {e}"))?;
    let rollings = list_segments(src_dir).map_err(|e| format!("list rolling segments: {e}"))?;

    let mut chosen: Vec<(PathBuf, StorageClass, bool)> = Vec::new();
    match last_segments {
        Some(n) => {
            // Always seed venue terms from the first ledger segment (`terms/venue/*` only).
            if let Some((_, first_ledger)) = ledgers.first() {
                chosen.push((first_ledger.clone(), StorageClass::Permanent, true));
            }
            let closed_ledgers = if ledgers.len() > 1 {
                &ledgers[..ledgers.len() - 1]
            } else {
                &ledgers[..]
            };
            let l_start = if closed_ledgers.len() > n {
                closed_ledgers.len() - n
            } else {
                0
            };
            for (_, p) in &closed_ledgers[l_start..] {
                chosen.push((p.clone(), StorageClass::Permanent, false));
            }
            let closed_rollings = if rollings.len() > 1 {
                &rollings[..rollings.len() - 1]
            } else {
                &rollings[..]
            };
            let r_start = if closed_rollings.len() > n {
                closed_rollings.len() - n
            } else {
                0
            };
            for (_, p) in &closed_rollings[r_start..] {
                chosen.push((p.clone(), StorageClass::Rolling, false));
            }
        }
        None => {
            for (_, p) in &ledgers {
                chosen.push((p.clone(), StorageClass::Permanent, false));
            }
            for (_, p) in &rollings {
                chosen.push((p.clone(), StorageClass::Rolling, false));
            }
        }
    }

    let mut by_orig_seq: BTreeMap<u64, (tape::record::Envelope, StorageClass)> = BTreeMap::new();
    let mut skipped_records = 0u64;
    for (path, class, terms_only) in chosen {
        let mut sr = SegmentReader::open(&path)
            .map_err(|e| format!("open segment {}: {e}", path.display()))?;
        while let Some(env) = sr
            .next_envelope()
            .map_err(|e| format!("read segment {}: {e}", path.display()))?
        {
            if !is_strictly_public_frame(&env.record) {
                if !terms_only {
                    skipped_records += 1;
                }
                continue;
            }
            if terms_only {
                let is_term = matches!(
                    &env.record,
                    Record::Frame {
                        origin,
                        channel,
                        kind,
                        ..
                    } if (*kind == 200 && channel == "venue/terms")
                        || origin == "governing-document"
                );
                if !is_term {
                    continue;
                }
            }
            by_orig_seq.entry(env.seq.0).or_insert((env, class));
        }
    }

    let writer =
        TapeWriter::open(dst_dir, TapeConfig::unbounded()).map_err(|e| format!("open dst: {e}"))?;
    let began = writer
        .append(Record::Began {
            run_id: 1,
            monotonic_clock: "projected-public-export".to_owned(),
            binary_sha256: [0u8; 32],
        })
        .map_err(|e| format!("append Began: {e}"))?;
    let map_path = dst_dir.join("source_seq_map.jsonl");
    let map_file =
        std::fs::File::create(&map_path).map_err(|e| format!("create source_seq_map: {e}"))?;
    let mut map_out = std::io::BufWriter::new(map_file);

    let mut batch: Vec<(tape::clock::Stamp, Record, StorageClass)> = Vec::with_capacity(2048);
    let mut exported_records = 0u64;
    let mut first_orig_seq: Option<u64> = None;
    let mut last_orig_seq: Option<u64> = None;

    for (next_projected_seq, (orig_seq, (env, class))) in (began.seq.0 + 1..).zip(by_orig_seq) {
        if let Some(limit) = max_records {
            if exported_records >= limit {
                break;
            }
        }
        if first_orig_seq.is_none() {
            first_orig_seq = Some(orig_seq);
        }
        last_orig_seq = Some(orig_seq);
        let (origin, channel) = match &env.record {
            Record::Frame {
                origin, channel, ..
            } => (origin.as_str(), channel.as_str()),
            Record::Began { .. }
            | Record::Stopped { .. }
            | Record::Word { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. } => ("", ""),
        };
        let line = serde_json::json!({
            "seq": next_projected_seq,
            "source_tape_id": source_tape_id,
            "orig_seq": orig_seq,
            "wall_ns": env.stamp.wall_ns,
            "monotonic_ns": env.stamp.monotonic_ns,
            "origin": origin,
            "channel": channel,
            "storage_class": match class {
                StorageClass::Permanent => "permanent",
                StorageClass::Rolling => "rolling",
            },
        });
        writeln!(map_out, "{line}").map_err(|e| format!("write source_seq_map: {e}"))?;
        batch.push((env.stamp, env.record, class));
        exported_records += 1;
        if batch.len() >= 2048 {
            writer
                .append_batch_stamped(std::mem::take(&mut batch))
                .map_err(|e| format!("append_batch_stamped: {e}"))?;
        }
    }
    if !batch.is_empty() {
        writer
            .append_batch_stamped(batch)
            .map_err(|e| format!("append_batch_stamped tail: {e}"))?;
    }
    writer.flush().map_err(|e| format!("flush dst tape: {e}"))?;
    map_out
        .flush()
        .map_err(|e| format!("flush source_seq_map: {e}"))?;

    Ok(PublicExportSummary {
        source_tape_id,
        exported_records,
        skipped_records,
        first_orig_seq,
        last_orig_seq,
    })
}

#[cfg(test)]
mod keeper_projection_tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};
    use tape::record::{Direction, Record};
    use tape::store::{TapeConfig, TapeWriter};

    #[test]
    fn keeper_only_projection_matches_full_reconcile_while_skipping_public_mve_catalog() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("semarb-keeper-only-{nanos}"));
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("create tape");
        // 1. Authenticated Kalshi balance & fills + public MVE lifecycle chatter & book snapshot.
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "acct-1".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: br#"{"balance":1234,"portfolio_value":0}"#.to_vec(),
            })
            .expect("balance");
        writer
            .append(Record::Frame {
                stream_id: 2,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: concat!(
                    r#"{"type":"multivariate_market_lifecycle","sid":2,"seq":14,"msg":{"market_ticker":"KXMVECROSSCATEGORY-TEST-1","exchange_index":1,"open_ts":1797016334,"close_ts":1797364800,"additional_metadata":{"name":"","title":"test","yes_sub_title":"","no_sub_title":"","rules_primary":"","rules_secondary":"","can_close_early":false,"event_ticker":"KXMVECROSSCATEGORY-TEST","expected_expiration_ts":0},"event_type":"created","price_level_structure":"center_deci_edge_centi_cent"},"sending_ts_ms":1797016334767}"#,
                    "\n"
                )
                .as_bytes()
                .to_vec(),
            })
            .expect("mve");
        writer
            .append(Record::Frame {
                stream_id: 3,
                origin: "kalshi".to_owned(),
                channel: "rest/deposits".to_owned(),
                account: "acct-1".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: br#"{"deposits":[{"id":"dep-1","amount":1234,"status":"completed","created_time":"2026-12-10T00:00:00Z"}]}"#.to_vec(),
            })
            .expect("deposit");
        writer.flush().expect("flush");
        drop(writer);

        let mut full = Desk::open_view_only(&dir).expect("open full");
        full.catch_up().expect("full catch_up");

        let mut keeper = Desk::open_view_only_with_rolling_limit(&dir, 0).expect("open keeper");
        let (total_recs, skipped_pub) = keeper.catch_up_keeper_only().expect("keeper catch_up");
        assert_eq!(total_recs, 3);
        assert_eq!(total_recs, full.counts().records);
        assert_eq!(skipped_pub, 1, "must skip public multivariate_market_lifecycle");
        assert_eq!(keeper.counts().decode_errors, 0);
        assert!(
            keeper.view().listings().is_empty(),
            "keeper-only projection must NOT retain public MVE listings in RAM"
        );
        assert_eq!(full.view().listings().len(), 1);
        assert_eq!(
            keeper.view().accounts().len(),
            full.view().accounts().len()
        );
        for (k, full_l) in full.view().accounts() {
            let keep_l = keeper.view().accounts().get(k).expect("matching account");
            assert!(keep_l.attested_total_cash == full_l.attested_total_cash);
            assert!(keep_l.attested_available == full_l.attested_available);
            assert!(keep_l.postings.len() == full_l.postings.len());
            assert!(keep_l.reconcile() == full_l.reconcile());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn export_public_tape_excludes_all_private_and_custody_records_and_maps_lineage() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock")
            .as_nanos();
        let src = std::env::temp_dir().join(format!("semarb-pub-src-{nanos}"));
        let dst = std::env::temp_dir().join(format!("semarb-pub-dst-{nanos}"));
        let writer = TapeWriter::open(&src, TapeConfig::unbounded()).expect("create src");
        // Public venue term bundle frame (real capture producer format: origin=venue,
        // channel="venue/terms", kind=200): MUST export cleanly!
        let kalshi_terms_bytes =
            include_bytes!("../../../rows/sources/kalshi.json").to_vec();
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "venue/terms".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: kalshi_terms_bytes,
            })
            .expect("venue terms");
        // Public frame: must export cleanly.
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"trade","sid":1,"seq":1,"msg":{"market_ticker":"KXTEST-PUB","yes_price_dollars":"0.55","count_fp":"10.00","taker_side":"yes","trade_id":"tr-1","ts":1797060000},"sending_ts_ms":1797060000100}"#.to_vec(),
            })
            .expect("pub trade");
        // Private authenticated balance frame: MUST be excluded.
        writer
            .append(Record::Frame {
                stream_id: 2,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "secret-acct".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: br#"{"balance":99999,"portfolio_value":0}"#.to_vec(),
            })
            .expect("priv bal");
        // Adversarial blank-account private keeper channels (`flex/statement`, `tws/v228`,
        // `ws/private`, Kalshi JSON `"type":"fill"`, Kalshi SBE template 6 Fill): MUST ALL be
        // refused by positive allowlist!
        writer
            .append(Record::Frame {
                stream_id: 3,
                origin: "ibkr".to_owned(),
                channel: "flex/statement".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 0,
                payload: b"<FlexQueryResponse/>".to_vec(),
            })
            .expect("flex");
        writer
            .append(Record::Frame {
                stream_id: 4,
                origin: "ibkr".to_owned(),
                channel: "tws/v228".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 228,
                payload: vec![0, 0, 0, 1],
            })
            .expect("tws");
        writer
            .append(Record::Frame {
                stream_id: 5,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"fill","msg":{"trade_id":"priv"}}"#.to_vec(),
            })
            .expect("kalshi priv fill json");
        writer
            .append(Record::Frame {
                stream_id: 6,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 2,
                payload: vec![68, 0, 6, 0, 1, 0, 1, 0], // SBE templateId=6 (Fill)
            })
            .expect("kalshi priv fill sbe");
        writer
            .append(Record::Frame {
                stream_id: 7,
                origin: "polymarket-us".to_owned(),
                channel: "ws/private".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"heartbeat":{}}"#.to_vec(),
            })
            .expect("priv ch");
        // Custody Record::Word: MUST be excluded.
        writer
            .append(Record::Word {
                said: "test".to_owned(),
                at: "2026-12-12T00:00:00Z".to_owned(),
                given_in: "test".to_owned(),
                acting: vec!["kalshi".to_owned()],
                bound_asset: "USD".to_owned(),
                bound_loss: "50".to_owned(),
            })
            .expect("word");
        writer.flush().expect("flush");
        drop(writer);

        let sum = export_public_tape(&src, &dst, None, None).expect("export public");
        assert_eq!(sum.exported_records, 2);
        assert_eq!(sum.skipped_records, 7);
        let map_txt =
            std::fs::read_to_string(dst.join("source_seq_map.jsonl")).expect("read seq map");
        assert_eq!(map_txt.lines().count(), 2);
        assert!(has_bytes(map_txt.as_bytes(), b"\"orig_seq\":0"));
        assert!(has_bytes(map_txt.as_bytes(), b"\"seq\":1"));
        assert!(has_bytes(map_txt.as_bytes(), b"\"channel\":\"venue/terms\""));

        let mut check = Desk::open_view_only(&dst).expect("open exported");
        check.catch_up().expect("replay exported");
        assert_eq!(check.counts().decode_errors, 0);
        assert!(!check.view().venue_terms().is_empty());
        assert!(check.view().accounts().is_empty());
        assert!(check.view().word().is_none());

        let _ = std::fs::remove_dir_all(&src);
        let _ = std::fs::remove_dir_all(&dst);
    }
}
