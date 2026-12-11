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
    if !spec.supports_genesis_from_api || !spec.required_streams.iter().any(|s| s == channel) {
        return Err(DecodeError::new(
            origin,
            channel,
            "FRAME_KIND_HISTORY_COMPLETE set on channel that does not establish genesis coverage",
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
            blob_store: None,
        }
    }

    /// Construct a fold bound to a content-addressed [`BlobStore`] so governing SHA-256 headers
    /// confirm physical blob presence (`body_stored = true`) strictly when the immutable blob file
    /// exists on disk with exact declared length.
    pub fn with_blob_store(blob_store: BlobStore) -> Self {
        Self {
            view: View::new(),
            count: Count::default(),
            decoder: SessionDecoder::new(),
            blob_store: Some(blob_store),
        }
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
        Ok(n)
    }

    /// Load every `*.json` venue term file in `dir` directly into `self.view`.
    pub fn load_venue_terms_dir(&mut self, dir: &Path) -> Result<usize, DecodeError> {
        let evs = terms::load_venue_terms_dir(dir)?;
        let n = evs.len();
        let zero_stamp = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in &evs {
            self.view.apply(0, zero_stamp, ev);
        }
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
    /// Fold one envelope through the canonical session decoder and apply every decoded event to
    /// [`View`]. Equivalent to `self.take_projected(env, |_| true)`.
    pub fn take(&mut self, env: &Envelope) -> FoldOutcome {
        self.take_projected(env, |_| true)
    }

    /// Fold one envelope through the exact same canonical session decoder, cut/stamp advancement,
    /// decode-error accounting, and returned `events` vector as [`Self::take`], applying only the
    /// events accepted by `keep` into [`View`] (advancing the cut even when no event is kept).
    pub fn take_projected<F>(&mut self, env: &Envelope, mut keep: F) -> FoldOutcome
    where
        F: FnMut(&Event) -> bool,
    {
        let cut = env.seq.0;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        self.count.records += 1;
        let mut events = Vec::new();
        let mut decode_error = None;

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
                                    // A complete cursor-to-EOF pass starting at page 1 establishes
                                    // this stream's coverage of `CompleteFromGenesis` across every
                                    // asset posted in this frame AND every attested asset ledger
                                    // already known for `(origin, account)` (so multi-asset fill
                                    // streams and all-wallet transaction traversals cleanly cover
                                    // every currency/token wallet including zero-activity wallets).
                                    match required_cash_streams(&self.view, origin, channel, stamp)
                                    {
                                        Ok(required_streams) => {
                                            let mut seen_assets: Vec<Asset> = Vec::new();
                                            for ev in &decoded {
                                                match ev {
                                                    Event::CashPosting { asset, .. }
                                                    | Event::Fill { asset, .. } => {
                                                        if !seen_assets.contains(asset) {
                                                            seen_assets.push(asset.clone());
                                                        }
                                                    }
                                                    Event::ListingDeclared { .. }
                                                    | Event::AgreementTerms { .. }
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
                                                    window:
                                                        ReconciliationWindow::CompleteFromGenesis,
                                                });
                                            }
                                        }
                                        Err(err) => {
                                            stats.errors += 1;
                                            decode_error = Some(err);
                                        }
                                    }
                                }
                                if let Some(store) = &self.blob_store {
                                    for ev in &mut decoded {
                                        if let Event::SourceServed {
                                            digest,
                                            body,
                                            body_len,
                                            body_stored,
                                            ..
                                        } = ev
                                        {
                                            if body.is_none() && !*body_stored {
                                                let bytes = digest.bytes();
                                                if bytes.len() == 32 {
                                                    let mut arr = [0u8; 32];
                                                    arr.copy_from_slice(bytes);
                                                    if store.has_blob(&arr, *body_len) {
                                                        *body_stored = true;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                stats.events += u64::try_from(decoded.len()).expect("len fits u64");
                                let mut applied_any = false;
                                for ev in &decoded {
                                    if keep(ev) {
                                        self.view.apply(cut, stamp, ev);
                                        applied_any = true;
                                    }
                                }
                                if !applied_any {
                                    self.view.advance(cut, stamp);
                                }
                                events = decoded;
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
                        if keep(&ev) {
                            self.view.apply(cut, stamp, &ev);
                        } else {
                            self.view.advance(cut, stamp);
                        }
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
                        if keep(&ev) {
                            self.view.apply(cut, stamp, &ev);
                        } else {
                            self.view.advance(cut, stamp);
                        }
                        events.push(ev);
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
                if keep(&ev) {
                    self.view.apply(cut, stamp, &ev);
                } else {
                    self.view.advance(cut, stamp);
                }
                events.push(ev);
            }
            Record::Forecast {
                cut: issued_cut,
                model_training_cut,
                listing_registry,
                listing_code,
                probabilities,
                ..
            } => {
                self.count.forecasts += 1;
                let mut parsed: Result<Vec<Q>, DecodeError> = Ok(Vec::with_capacity(probabilities.len()));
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
                            listing: Agreement::of(Scoped::of(
                                listing_registry.as_bytes(),
                                listing_code.as_bytes(),
                            )),
                            probabilities: probs,
                        };
                        if keep(&ev) {
                            self.view.apply(cut, stamp, &ev);
                        } else {
                            self.view.advance(cut, stamp);
                        }
                        events.push(ev);
                    }
                    Err(err) => {
                        self.view.advance(cut, stamp);
                        decode_error = Some(err);
                    }
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use tape::clock::Stamp;
    use tape::record::{Direction, Envelope, Record, Seq};

    #[test]
    fn take_projected_matches_take_pointwise_and_advances_cut_when_filtered() {
        let mut full = Fold::new();
        let mut proj = Fold::new();
        let st = Stamp {
            wall_ns: 1_765_480_000_000_000_000,
            monotonic_ns: 1000,
        };
        let e0 = Envelope {
            seq: Seq(0),
            stamp: st,
            record: Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events_open".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: br#"{"events":[{"event_ticker":"KXBTC15M-1","series_ticker":"KXBTC15M","markets":[{"ticker":"KXBTC15M-1-A","status":"active"},{"ticker":"KXOTHER-1-B","status":"active"}]}]}"#.to_vec(),
            },
        };
        let e1 = Envelope {
            seq: Seq(1),
            stamp: st,
            record: Record::Frame {
                stream_id: 2,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"ticker","sid":1,"seq":1,"msg":{"market_ticker":"KXOTHER-1-B","yes_bid_dollars":"0.40","yes_bid_size_fp":"10","yes_ask_dollars":"0.45","yes_ask_size_fp":"10"}}"#.to_vec(),
            },
        };

        let out_f0 = full.take(&e0);
        let out_p0 = proj.take_projected(&e0, |ev| match ev {
            Event::ListingDeclared { listing, .. } => listing.id().code() == b"KXBTC15M-1-A",
            Event::AgreementTerms { .. }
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
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. }
            | Event::CashPosting { .. }
            | Event::Fill { .. } => false,
        });
        assert_eq!(out_f0.events.len(), out_p0.events.len());
        assert_eq!(out_f0.cut, out_p0.cut);
        assert_eq!(proj.view().listings().len(), 1);
        assert_eq!(full.view().listings().len(), 2);

        let out_f1 = full.take(&e1);
        let out_p1 = proj.take_projected(&e1, |_| false);
        assert_eq!(out_f1.events.len(), out_p1.events.len());
        assert!(proj.view().cut() == full.view().cut());
        assert!(proj.view().cut() == exact::num::Mag::from_u64(2));
        assert_eq!(proj.view().top_quotes().len(), 0);
        assert_eq!(full.view().top_quotes().len(), 1);
        assert_eq!(full.count().records, proj.count().records);
    }
}
