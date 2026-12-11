//! Deterministic tape-to-view fold and per-channel record accounting.

use std::collections::BTreeMap;
use std::path::Path;

use codec::{terms, DecodeError, SessionDecoder, FRAME_KIND_HISTORY_COMPLETE};
use exact::name::{Agreement, Asset, Scoped};
use exact::num::Q;
use tape::blob::BlobStore;
use tape::record::{Direction, DispatchStatus, Envelope, Record};
use view::terms::utc_from_wall_ns;
use view::{DispatchOutcome, Event, ReconciliationWindow, Stamp, View};

/// Per-`(origin, channel)` accounting tally produced by [`Fold`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ChannelStats {
    pub frames_in: u64,
    pub frames_out: u64,
    pub events: u64,
    pub errors: u64,
    pub bytes: u64,
}

/// Complete record count summary of a folded tape prefix.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Count {
    pub records: u64,
    pub began: u64,
    pub stopped: u64,
    pub order_intents: u64,
    pub order_outcomes: u64,
    pub forecasts: u64,
    pub words: u64,
    pub economic_decisions: u64,
    pub channels: BTreeMap<(String, String), ChannelStats>,
}

/// Result of folding one tape [`Envelope`].
pub struct FoldOutcome {
    pub cut: u64,
    pub stamp: Stamp,
    pub events: Vec<Event>,
    pub decode_error: Option<DecodeError>,
}

/// The single venue-agnostic fold composing `tape` → `codec::SessionDecoder` → `view::View` + `Count`.
pub struct Fold {
    view: View,
    count: Count,
    decoder: SessionDecoder,
    history: crate::history::HistoryCompiler,
    blob_store: Option<BlobStore>,
}

impl Default for Fold {
    fn default() -> Self {
        Self::new()
    }
}

fn map_dispatch_status(status: DispatchStatus) -> DispatchOutcome {
    match status {
        DispatchStatus::PreSendRefused => DispatchOutcome::PreSendRefused,
        DispatchStatus::Accepted => DispatchOutcome::Accepted,
        DispatchStatus::VenueRejected => DispatchOutcome::VenueRejected,
        DispatchStatus::WireUncertain => DispatchOutcome::WireUncertain,
    }
}

/// Compact headers promise a body of a particular length. Keep the observed revision even
/// when that body cannot be obtained, but never let a storage assertion stand in for its bytes.
fn hydrate_source(event: &mut Event, store: Option<&BlobStore>) -> Result<(), String> {
    let Event::SourceServed {
        digest,
        body,
        body_len,
        body_stored,
        ..
    } = event
    else {
        return Ok(());
    };
    if body.is_some() || body_len.is_none() {
        return Ok(());
    }
    *body_stored = false;
    let expected_len = body_len.expect("compact header has a declared length");
    let bytes = digest.bytes();
    let mut address = [0u8; 32];
    address.copy_from_slice(bytes);
    let unavailable = |reason: &str| {
        format!(
            "governing body unavailable: sha256={} expected_bytes={expected_len} reason={reason}",
            tape::blob::digest_hex(&address)
        )
    };
    let store = store.ok_or_else(|| unavailable("archive_not_attached"))?;
    let verified = store.get_verified(&address).map_err(|error| {
        let reason = if error.kind() == std::io::ErrorKind::NotFound {
            "missing".to_owned()
        } else if error.kind() == std::io::ErrorKind::InvalidData {
            "digest_mismatch".to_owned()
        } else {
            format!("io_{:?}", error.kind())
        };
        unavailable(&reason)
    })?;
    if u64::try_from(verified.len()).map_err(|_| unavailable("length_overflow"))? != expected_len {
        return Err(unavailable("length_mismatch"));
    }
    *body = Some(verified);
    *body_stored = true;
    Ok(())
}

/// Resolve required balance-affecting genesis streams strictly from declarative
/// `VenueTermRule::CashHistoryStreams` data folded into `view` (zero hardcoded venue names).
fn required_cash_streams(
    view: &View,
    origin: &str,
    channel: &str,
    stamp: Stamp,
) -> Result<Vec<String>, DecodeError> {
    let at = utc_from_wall_ns(stamp.wall_ns);
    let Some(spec) = view.cash_history_spec(origin, &at) else {
        return Err(DecodeError::new(
            origin,
            channel,
            "missing declarative cash_history_streams term for origin",
        ));
    };
    if !spec.required_streams.iter().any(|s| s == channel)
        && spec.position_inventory_stream.as_deref() != Some(channel)
    {
        return Err(DecodeError::new(
            origin,
            channel,
            "FRAME_KIND_HISTORY_COMPLETE set on an undeclared history stream",
        ));
    }
    Ok(spec.required_streams.clone())
}

impl Fold {
    pub fn new() -> Self {
        Self {
            view: View::new(),
            count: Count::default(),
            decoder: SessionDecoder::new(),
            history: crate::history::HistoryCompiler::default(),
            blob_store: None,
        }
    }

    /// Construct a fold that verifies and retains each named governing body at its recorded cut.
    /// Storage paths do not enter the source identity or the reconstructed economic state.
    pub fn with_blob_store(blob_store: BlobStore) -> Self {
        let mut fold = Self::new();
        fold.blob_store = Some(blob_store);
        fold
    }

    /// Attach or replace the content-addressed [`BlobStore`] checked on governing headers.
    pub fn set_blob_store(&mut self, blob_store: BlobStore) {
        self.blob_store = Some(blob_store);
    }

    pub fn view(&self) -> &View {
        &self.view
    }

    pub fn view_mut(&mut self) -> &mut View {
        &mut self.view
    }

    pub fn count(&self) -> &Count {
        &self.count
    }

    /// Load declarative venue term records from raw JSON bytes directly into `self.view`.
    pub fn load_venue_terms_bytes(&mut self, bytes: &[u8]) -> Result<usize, DecodeError> {
        let evs = terms::decode_venue_terms(bytes)?;
        let n = evs.len();
        let zero_stamp = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in &evs {
            self.view.apply(0, zero_stamp, ev);
        }
        self.prepare_source_texts()?;
        Ok(n)
    }

    /// Cold source preparation for startup, archival reconstruction, or a source-acquisition
    /// worker. Ordinary record ingestion and financial admission never parse PDF documents.
    pub fn prepare_source_texts(&mut self) -> Result<usize, DecodeError> {
        let prepared = self.view.prepare_source_texts().map_err(|error|
            DecodeError::new("source-text", "prepare", error.to_string()))?;
        if prepared == 0 { return Ok(0); }
        let Some(cut) = self.view.cut_u64().checked_sub(1) else { return Ok(prepared); };
        let Some(stamp) = self.view.last_stamp() else { return Ok(prepared); };
        for event in codec::accounting::compile_pending(&self.view) { self.view.apply(cut, stamp, &event); }
        // Source preparation can establish a previously unread governing cash law. Revisit
        // its native coverage dependencies at the original observation cuts, then bind any
        // completed operation whose membership requires that coverage.
        for event in self.history.retained_inventories(&self.view) { self.view.apply(cut, stamp, &event); }
        for event in self.history.coverage(&self.view) { self.view.apply(cut, stamp, &event); }
        for event in codec::accounting::compile_pending(&self.view) { self.view.apply(cut, stamp, &event); }
        Ok(prepared)
    }

    /// Load every `*.json` venue term file in `dir` directly into `self.view`.
    pub fn load_venue_terms_dir(&mut self, dir: &Path) -> Result<usize, DecodeError> {
        let mut evs = terms::load_venue_terms_dir(dir)?;
        let mut documents = codec::accounting::archived_documents(dir, &evs);
        evs.append(&mut documents);
        let n = evs.len();
        let zero_stamp = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in &evs {
            self.view.apply(0, zero_stamp, ev);
        }
        self.prepare_source_texts()?;
        Ok(n)
    }

    /// Load venue terms from the workspace `rows/sources` directory if located.
    pub fn load_default_venue_terms(&mut self) -> Result<usize, DecodeError> {
        match terms::locate_sources_dir() {
            Some(dir) => self.load_venue_terms_dir(&dir),
            None => Ok(0),
        }
    }

    /// Fold one tape envelope into `self.view` and `self.count`, returning all emitted events.
    pub fn take(&mut self, env: &Envelope) -> FoldOutcome {
        let stamp = Stamp { wall_ns: env.stamp.wall_ns, monotonic_ns: env.stamp.monotonic_ns };
        match crate::archive::decode(env, &self.view) {
            Ok(None) => self.take_native(env),
            Ok(Some(imported)) => {
                self.view.advance(env.seq.0, stamp);
                let manifest_source = imported.manifest.version().clone();
                let mut events = vec![imported.manifest.into_event()];
                self.view.apply(env.seq.0, stamp, &events[0]);
                for event in imported.context {
                    self.view.apply(env.seq.0, stamp, &event);
                    events.push(event);
                }
                let request_error = match imported.request.as_ref() {
                    Some(request) => match self.history.request(request, &self.view, Some(&manifest_source)) {
                        Ok(recorded) => {
                            for event in recorded {
                                self.view.apply(env.seq.0, stamp, &event);
                                events.push(event);
                            }
                            None
                        }
                        Err(error) => Some(error),
                    },
                    None => None,
                };
                let mut outcome = self.take_native(&imported.native);
                events.append(&mut outcome.events);
                outcome.events = events;
                outcome.stamp = stamp;
                if request_error.is_some() { outcome.decode_error = request_error; }
                outcome
            }
            Err(error) => {
                self.count.records += 1;
                self.count.channels.entry(("capture".to_owned(), "archive/entry".to_owned())).or_default().errors += 1;
                self.view.advance(env.seq.0, stamp);
                FoldOutcome { cut: env.seq.0, stamp, events: Vec::new(), decode_error: Some(error) }
            }
        }
    }

    fn take_native(&mut self, env: &Envelope) -> FoldOutcome {
        let cut = env.seq.0;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        self.count.records += 1;
        let mut events = Vec::new();
        let mut decode_error = None;
        match self.history.request(env, &self.view, None) {
            Ok(recorded) => {
                for event in recorded {
                    self.view.apply(cut, stamp, &event);
                    events.push(event);
                }
            }
            Err(error) => decode_error = Some(error),
        }

        match &env.record {
            Record::Began { .. } => {
                self.count.began += 1;
                self.view.advance(cut, stamp);
            }
            Record::Stopped { .. } => {
                self.count.stopped += 1;
                self.view.advance(cut, stamp);
            }
            Record::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
                payload,
            } => {
                let stats = self
                    .count
                    .channels
                    .entry((origin.clone(), channel.clone()))
                    .or_default();
                stats.bytes += u64::try_from(payload.len()).expect("len fits u64");
                match direction {
                    Direction::Out => {
                        stats.frames_out += 1;
                        self.decoder
                            .observe_outbound(origin, channel, *stream_id, payload);
                        self.view.advance(cut, stamp);
                    }
                    Direction::In => {
                        stats.frames_in += 1;
                        match self
                            .decoder
                            .decode_inbound(origin, channel, account, *stream_id, payload)
                        {
                            Ok(mut decoded) => {
                                if *kind == FRAME_KIND_HISTORY_COMPLETE {
                                    // A cursor-to-EOF marker records traversal progress across every
                                    // asset posted in this frame AND every attested asset ledger
                                    // already known for `(origin, account)` (so multi-asset fill
                                    // streams and all-wallet transaction traversals cleanly cover
                                    // every currency/token wallet including zero-activity wallets).
                                    // Inception coverage additionally requires retained request
                                    // lineage and a source declaration covering the whole account.
                                    match required_cash_streams(&self.view, origin, channel, stamp)
                                    {
                                        Ok(required_streams) => {
                                            let mut seen_assets: Vec<Asset> = Vec::new();
                                            for ev in &decoded {
                                                match ev {
                                                    Event::CashPosting { asset, .. }
                                                    | Event::AccountEvidence { asset, .. }
                                                    | Event::Fill { asset, .. } => {
                                                        if !seen_assets.contains(asset) {
                                                            seen_assets.push(asset.clone());
                                                        }
                                                    }
                                                    Event::ListingDeclared { .. }
                                                    | Event::AgreementTerms { .. }
                                                    | Event::AgreementTermsRevision { .. }
                | Event::AgreementTermsObservation { .. }
                | Event::AgreementTermsHistory(_)
                                                    | Event::VenueTermDeclared(_)
                                                    | Event::BookSnapshot { .. }
                                                    | Event::BookUpdates { .. }
                                                    | Event::TradePrint { .. }
                                                    | Event::RfqSignal { .. }
                                                    | Event::Determination { .. }
                                                    | Event::SettlementFinalized { .. }
                                                    | Event::StreamTick { .. }
                                                    | Event::OfficialRelease { .. }
                                                    | Event::LifecycleSignal { .. }
                                                    | Event::ClockReading { .. }
                                                    | Event::BalanceAttested { .. }
                                                    | Event::PositionAttested { .. }
                                                    | Event::HistoryWindow { .. }
                                                    | Event::OrderState { .. }
                                                    | Event::SourceServed { .. }
                                                    | Event::PositionEvidence { .. }
                                                    | Event::AccountStatement { .. }
                                                    | Event::OrderInventory { .. }
                                                    | Event::SourceUnavailable { .. }
                                                    | Event::Maintenance { .. }
                                                    | Event::WordStated { .. }
                                                    | Event::OrderSubmitted { .. }
                                                    | Event::OrderDispatched { .. }
                                                    | Event::ForecastIssued { .. } => {}
                                                }
                                            }
                                            for ledger in self.view.accounts().values() {
                                                if ledger.origin == *origin
                                                    && ledger.account == *account
                                                    && !seen_assets.contains(&ledger.asset)
                                                {
                                                    seen_assets.push(ledger.asset.clone());
                                                }
                                            }
                                            if seen_assets.is_empty() {
                                                seen_assets.push(codec::num::usd_asset());
                                            }
                                            for asset in seen_assets {
                                                decoded.push(Event::HistoryWindow {
                                                    origin: origin.clone(),
                                                    account: account.clone(),
                                                    asset,
                                                    stream: channel.clone(),
                                                    required_streams: required_streams.clone(),
                                                    window: ReconciliationWindow::CompleteTraversal,
                                                });
                                            }
                                        }
                                        Err(err) => {
                                            stats.errors += 1;
                                            decode_error = Some(err);
                                        }
                                    }
                                }
                                let compile_accounting = decoded.iter().any(|event| {
                                    matches!(
                                        event,
                                        Event::AccountEvidence {
                                            fact: view::AccountFact::PostingInputs { .. },
                                            ..
                                        } | Event::PositionEvidence {
                                            fact: view::PositionFact::PostingInputs { .. },
                                            ..
                                        } | Event::VenueTermDeclared(_)
                                            | Event::SourceServed { .. }
                                    )
                                });
                                for event in &mut decoded {
                                    if let Err(reason) =
                                        hydrate_source(event, self.blob_store.as_ref())
                                    {
                                        stats.errors += 1;
                                        decode_error =
                                            Some(DecodeError::new(origin, channel, &reason));
                                    }
                                }
                                stats.events += u64::try_from(decoded.len()).expect("len fits u64");
                                if decoded.is_empty() {
                                    self.view.advance(cut, stamp);
                                } else {
                                    for ev in &decoded {
                                        self.view.apply(cut, stamp, ev);
                                    }
                                    if compile_accounting {
                                        let compiled =
                                            codec::accounting::compile_pending(&self.view);
                                        stats.events +=
                                            u64::try_from(compiled.len()).expect("len fits u64");
                                        for event in &compiled {
                                            self.view.apply(cut, stamp, event);
                                        }
                                        decoded.extend(compiled);
                                    }
                                    events.extend(decoded);
                                }
                            }
                            Err(err) => {
                                stats.errors += 1;
                                self.view.advance(cut, stamp);
                                decode_error = Some(err);
                            }
                        }
                    }
                }
            }
            Record::EconomicDecision { .. } => {
                self.count.economic_decisions += 1;
                self.view.advance(cut, stamp);
            }
            Record::DecisionEntropy { .. } | Record::PolicyCommitment { .. } => {
                self.view.advance(cut, stamp);
            }
            Record::Word {
                bound_asset,
                bound_loss,
                acting,
                ..
            } => {
                self.count.words += 1;
                match codec::num::parse_q_str("desk", "word", "bound_loss", bound_loss) {
                    Ok(loss_q) => {
                        let ev = Event::WordStated {
                            bound_asset: Asset::of(Scoped::of(b"asset", bound_asset.as_bytes())),
                            bound_loss: loss_q,
                            acting: acting.clone(),
                        };
                        self.view.apply(cut, stamp, &ev);
                        events.push(ev);
                    }
                    Err(err) => {
                        self.view.advance(cut, stamp);
                        decode_error = Some(err);
                    }
                }
            }
            Record::OrderIntent {
                client_order_id,
                origin,
                account,
                asset,
                worst_debit,
                worst_loss,
                payload,
                ..
            } => {
                self.count.order_intents += 1;
                let parsed_debit =
                    codec::num::parse_q_str(origin, "order_intent", "worst_debit", worst_debit);
                let parsed_loss =
                    codec::num::parse_q_str(origin, "order_intent", "worst_loss", worst_loss);
                match (parsed_debit, parsed_loss) {
                    (Ok(debit_q), Ok(loss_q)) => {
                        let ev = Event::OrderSubmitted {
                            client_order_id: client_order_id.clone(),
                            origin: origin.clone(),
                            account: account.clone(),
                            asset: Asset::of(Scoped::of(b"asset", asset.as_bytes())),
                            worst_debit: debit_q,
                            worst_loss: loss_q,
                        };
                        self.view.apply(cut, stamp, &ev);
                        events.push(ev);
                        match codec::liquidity::reservation_from_intent(payload, &self.view, cut) {
                            Ok(Some(reservation)) => {
                                if self
                                    .view
                                    .record_liquidity_reservation(
                                        (origin.clone(), account.clone(), client_order_id.clone()),
                                        reservation,
                                    )
                                    .is_err()
                                {
                                    decode_error = Some(DecodeError::new(
                                        origin,
                                        "order_intent",
                                        "conflicting durable liquidity reservation",
                                    ));
                                }
                            }
                            Ok(None) => {}
                            Err(error) => {
                                decode_error =
                                    Some(DecodeError::new(origin, "order_intent", error));
                            }
                        }
                    }
                    (Err(err), _) | (_, Err(err)) => {
                        self.view.advance(cut, stamp);
                        decode_error = Some(err);
                    }
                }
            }
            Record::OrderOutcome {
                client_order_id,
                origin,
                account,
                status,
                ..
            } => {
                self.count.order_outcomes += 1;
                let ev = Event::OrderDispatched {
                    client_order_id: client_order_id.clone(),
                    origin: origin.clone(),
                    account: account.clone(),
                    outcome: map_dispatch_status(*status),
                };
                self.view.apply(cut, stamp, &ev);
                events.push(ev);
            }
            Record::Forecast {
                cut: issued_cut,
                model_training_cut,
                listing_registry,
                listing_code,
                probabilities,
                weights_sha256,
                ..
            } => {
                self.count.forecasts += 1;
                let mut parsed: Result<Vec<Q>, DecodeError> =
                    Ok(Vec::with_capacity(probabilities.len()));
                for raw_p in probabilities {
                    match codec::num::parse_q_str("desk", "forecast", "probability", raw_p) {
                        Ok(q) => {
                            if let Ok(vec) = &mut parsed {
                                vec.push(q);
                            }
                        }
                        Err(err) => {
                            parsed = Err(err);
                            break;
                        }
                    }
                }
                match parsed {
                    Ok(probs) => {
                        let ev = Event::ForecastIssued {
                            cut: issued_cut.0,
                            model_training_cut: model_training_cut.0,
                            weights_sha256: *weights_sha256,
                            listing: Agreement::of(Scoped::of(
                                listing_registry.as_bytes(),
                                listing_code.as_bytes(),
                            )),
                            probabilities: probs,
                        };
                        self.view.apply(cut, stamp, &ev);
                        events.push(ev);
                    }
                    Err(err) => {
                        self.view.advance(cut, stamp);
                        decode_error = Some(err);
                    }
                }
            }
        }

        let mut coverage_changed = events
            .iter()
            .any(|event| matches!(event, Event::BalanceAttested { .. }
                | Event::VenueTermDeclared(_) | Event::SourceServed { .. }));
        match self.history.native_receipt(env, &self.view, decode_error.is_none()) {
            Ok(recorded) => {
                coverage_changed |= !recorded.is_empty();
                for event in recorded {
                    self.view.apply(cut, stamp, &event);
                    events.push(event);
                }
            }
            Err(error) => decode_error = Some(error),
        }
        match self.history.response(env, decode_error.is_none(), &events) {
            Ok(recorded) => {
                coverage_changed |= !recorded.is_empty();
                for event in recorded {
                    self.view.apply(cut, stamp, &event);
                    events.push(event);
                }
            }
            Err(error) => decode_error = Some(error),
        }
        if coverage_changed {
            let mut completed = false;
            for event in self.history.retained_inventories(&self.view) {
                self.view.apply(cut, stamp, &event);
                events.push(event);
                completed = true;
            }
            for event in self.history.coverage(&self.view) {
                self.view.apply(cut, stamp, &event);
                events.push(event);
                completed = true;
            }
            if completed {
                for event in codec::accounting::compile_pending(&self.view) {
                    self.view.apply(cut, stamp, &event);
                    events.push(event);
                }
            }
        }
        if decode_error.is_none() && events.iter().any(|event| {
            matches!(event, Event::AccountEvidence { .. } | Event::PositionEvidence { .. })
        }) {
            for event in codec::accounting::compile_order_closures(&self.view) {
                self.view.apply(cut, stamp, &event);
                events.push(event);
            }
        }

        FoldOutcome {
            cut,
            stamp,
            events,
            decode_error,
        }
    }
}
