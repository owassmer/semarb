//! Typed venue and primary-source wire decoders emitting canonical [`view::Event`]s.
//!
//! Every channel is matched whole by `(origin, channel)` with zero prefix or regex proxies, zero
//! floating-point parsing (`serde_json/arbitrary_precision`), and zero silent numeric defaults.

pub mod accounting;
pub mod codecs;
pub mod coinbase;
pub mod delivery;
pub mod global_discovery;
pub mod gzip;
pub mod ibkr;
pub mod ibkr_public;
pub mod kalshi;
pub mod kalshi_margin_sbe;
pub mod kalshi_sbe;
pub mod liquidity;
pub mod message;
pub mod num;
pub mod order_wire;
pub mod pmus;
pub mod provenance;
pub mod relay;
pub mod release;
pub mod sources;
pub mod superseded;
pub mod terms;

use std::fmt;
use std::sync::Arc;

use view::Event;

pub use codecs::{declared, declared_frame, CaptureRecord, Codecs, Reader, StatedBy, DECLARATIONS};

/// Frame `kind` value marking the final page of a complete cursor-to-EOF history traversal
/// starting from page 1 (`eof == true` / empty cursor). This diagnostic alone establishes no
/// inception coverage; the source law and recorded request/response lineage are also required.
/// Chosen in the high private range (`0x8001`) so it is strictly disjoint from WebSocket frames
/// (`1`), NTP (`4`), TWS (`228`), and HTTP status codes (`100..=599`).
pub const FRAME_KIND_HISTORY_COMPLETE: u16 = 0x8001;

/// Explicit decoding error reported when a wire payload violates its venue's grammar or schema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodeError {
    pub origin: String,
    pub channel: String,
    pub detail: String,
}

impl DecodeError {
    pub fn new(
        origin: impl Into<String>,
        channel: impl Into<String>,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            origin: origin.into(),
            channel: channel.into(),
            detail: detail.into(),
        }
    }
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}: {}", self.origin, self.channel, self.detail)
    }
}

impl std::error::Error for DecodeError {}

// Stateful and stateless protocol decoders must both bind the original keeper bytes.
// Never retain a reconstructed event in place of its source frame.
fn with_account_sources(
    origin: &str,
    channel: &str,
    account: &str,
    payload: &[u8],
    mut events: Vec<Event>,
) -> Vec<Event> {
    if events.iter().any(|event| {
        matches!(
            event,
            Event::BalanceAttested { .. }
                | Event::AccountEvidence {
                    fact: view::AccountFact::PostingInputs { .. }
                        | view::AccountFact::OrderFeeInputs(_)
                        | view::AccountFact::SettlementClaim(_),
                    ..
                }
                | Event::PositionEvidence {
                    fact: view::PositionFact::PostingInputs { .. },
                    ..
                }
        )
    }) {
        accounting::retain_native_sources(origin, channel, account, payload, &mut events);
    }
    events
}

/// Unified stateful protocol session decoder for all origins and channels.
///
/// Encapsulates protocol-level handle-to-instrument bindings (`req_id`, `sid`, FIX `MDReqID`, etc.)
/// and positional orderbook state strictly inside `codec` so `intake::Fold` and `view::View` remain
/// 100% venue-agnostic and bit-identical between live capture and cold tape replay.
#[derive(Default)]
pub struct SessionDecoder {
    /// Origin-to-codec bindings of the run being read ([`Codecs`]). Shared, so per-stream
    /// decoders of one run read one map.
    codecs: Arc<Codecs>,
    tws_v228: ibkr::IbkrSessionFold,
    /// Per-stream Kalshi `ws/v2` `use_yes_price` subscription flag captured strictly from
    /// outbound `Direction::Out` `cmd == "subscribe"` frames (defaults to `false` = NO-price mode).
    kalshi_use_yes_price: std::collections::BTreeMap<u64, bool>,
    kalshi_books: std::collections::BTreeMap<u64, (u64, u64)>,
    kalshi_removed: std::collections::BTreeMap<u64, std::collections::BTreeSet<String>>,
    /// The first change to the declaration grammar that the run's declarations predate, by its
    /// place in [`superseded::CHANGES`], as the row of the run's recorder binary states it
    /// ([`Codecs::declarations_as_of`]); none for a run whose declarations are written in this
    /// build's grammar.
    declarations_before: Option<usize>,
}

impl SessionDecoder {
    pub fn take_reportable(&mut self) -> Option<delivery::ReportablePrint> {
        self.tws_v228.reportable.take()
    }
    /// A terminal reply withdraws the same scoped quote as a client cancellation.
    pub fn take_retired_subscription(
        &mut self,
    ) -> Option<(exact::name::Agreement, exact::schema::BookExtent)> {
        self.tws_v228.retired_subscription.take()
    }
    /// A decoder that learns its bindings from the tape: the declarations recorded in each run,
    /// or, for runs from before declarations named codecs, the recorder record ([`Self::began`]).
    pub fn new() -> Self {
        Self::default()
    }

    /// A decoder bound to stated codecs from the start: those of the bundle a recorder loaded,
    /// or the checked-in declarations for standalone fixtures ([`declared`]).
    pub fn with_codecs(codecs: Arc<Codecs>) -> Self {
        Self {
            codecs,
            ..Self::default()
        }
    }

    pub fn codecs(&self) -> &Arc<Codecs> {
        &self.codecs
    }

    /// Take the origin bindings `stated` holds, as a declaration read ahead of this session's
    /// frames would.
    pub fn extend_codecs(&mut self, stated: &Codecs) {
        Arc::make_mut(&mut self.codecs).extend(stated);
    }

    /// A run began under the recorder binary with this digest. Where a record states what that
    /// binary wrote, those bindings govern the run; the run's own declarations add to them, each
    /// read in this build's grammar from the grammar that binary wrote it in.
    pub fn began(&mut self, recorder_sha256: &[u8; 32]) -> Result<(), DecodeError> {
        if let Some(recorded) = Codecs::recorded(recorder_sha256)? {
            self.codecs = Arc::new(recorded);
        }
        self.declarations_before = Codecs::declarations_as_of(recorder_sha256)?;
        Ok(())
    }

    /// Correlate native requests to their own tape coordinates. Without
    /// these coordinates a stateless decoding cannot issue keeper reports.
    pub fn receipt_context(&mut self,run:Option<(u64,u64)>,seq:u64,stamp:view::Stamp){
        self.tws_v228.reports.at(run,seq,stamp);
    }
    /// The keeper stream this receipt retired, if any, then the reports it completed. The fold
    /// retires the stream in the view before it publishes the reports.
    pub fn keeper_deliveries(&mut self)->(Option<(&'static str,u64)>,Vec<view::state::keeper::Delivery>){
        let (retired,deliveries)=self.tws_v228.reports.take();
        (retired.map(|stream|("ibkr",stream)),deliveries)
    }
    /// Observe any outbound (`Direction::Out`) wire frame to update protocol session bindings
    /// (e.g., request-scoped `req_id -> contract` subscriptions and Kalshi `use_yes_price` mode).
    pub fn observe_outbound(
        &mut self,
        origin: &str,
        channel: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Vec<(exact::name::Agreement, exact::schema::BookExtent)> {
        let reader = self.codecs.reader(origin, channel).map(|(reader, _)| reader);
        if reader == Ok(Reader::Ibkr(ibkr::Reader::Tws)) {
            return self
                .tws_v228
                .on_outbound(stream_id, payload)
                .into_iter()
                .collect();
        } else if reader == Ok(Reader::Kalshi(kalshi::Reader::Ws)) {
            if let Ok(val) = serde_json::from_slice::<serde_json::Value>(payload) {
                let params = &val["params"];
                let command = val["cmd"].as_str();
                let action = params["action"].as_str();
                let tickers = params["market_tickers"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(serde_json::Value::as_str)
                    .chain(params["market_ticker"].as_str());
                if command == Some("update_subscription") && action == Some("delete_markets") {
                    let removed = self.kalshi_removed.entry(stream_id).or_default();
                    return tickers
                        .map(|ticker| {
                            removed.insert(ticker.to_owned());
                            (kalshi::listing(ticker), exact::schema::BookExtent::Full)
                        })
                        .collect();
                }
                if (command == Some("subscribe")
                    && params["channels"]
                        .as_array()
                        .is_some_and(|channels| channels.iter().any(|ch| ch == "orderbook_delta")))
                    || (command == Some("update_subscription") && action == Some("add_markets"))
                {
                    if let Some(removed) = self.kalshi_removed.get_mut(&stream_id) {
                        for ticker in tickers {
                            removed.remove(ticker);
                        }
                    }
                }
                if val.get("cmd").and_then(serde_json::Value::as_str) == Some("subscribe") {
                    if let Some(flag) = val
                        .get("params")
                        .and_then(|p| p.get("use_yes_price"))
                        .and_then(serde_json::Value::as_bool)
                    {
                        self.kalshi_use_yes_price.insert(stream_id, flag);
                    }
                }
            }
        }
        Vec::new()
    }

    /// What reads an inbound frame under the bindings in force for it: the binding its declaration
    /// states for its channel (none for a source declaration, which the declaration grammar reads,
    /// and none for a channel no declaration binds, which its decode refuses), and whether its venue
    /// sends it alike to everyone who asks ([`Codecs::broadcast`]), judged through that binding. A
    /// declaration is judged as its recorder wrote it, read in this build's grammar
    /// ([`Codecs::public_declaration`]); one that does not read so is not public.
    pub fn statement(
        &self,
        origin: &str,
        channel: &str,
        kind: u16,
        payload: &[u8],
    ) -> Result<(Option<StatedBy>, bool), DecodeError> {
        if channel == DECLARATIONS {
            let public = match self.declarations_before {
                Some(first) => match superseded::read_now(payload, first) {
                    Ok(read) => Codecs::public_declaration(kind, &read),
                    Err(_) => false,
                },
                None => Codecs::public_declaration(kind, payload),
            };
            return Ok((None, public));
        }
        let Ok((grammar, reader)) = self.codecs.binding(origin, channel) else {
            return Ok((None, false));
        };
        let public = self.codecs.admitted(origin, grammar, kind, payload)?;
        Ok((
            Some(StatedBy {
                origin: origin.to_owned(),
                grammar: grammar.to_owned(),
                reader: reader.name(),
            }),
            public,
        ))
    }

    /// Decode one inbound (`Direction::In`) wire frame using session-level protocol state where
    /// applicable and stateless decoding otherwise.
    pub fn decode_inbound(
        &mut self,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Result<Vec<Event>, DecodeError> {
        self.decode_receipt(origin, channel, account, stream_id, payload)
            .map(|(events, _)| events)
    }

    /// Return print metadata only after the complete frame decoded successfully.
    pub fn decode_receipt(
        &mut self,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Result<(Vec<Event>, Option<delivery::TradeDelivery>), DecodeError> {
        self.decode_receipt_with(origin, channel, account, stream_id, payload, None)
    }

    /// [`Self::decode_receipt`], taking a decode already made off this thread
    /// ([`Predecoded`]) where it was made through the bindings in force now. It is the same
    /// value this thread would compute: a frame that reads alone decodes through its bindings
    /// and its bytes and nothing else.
    pub fn decode_receipt_with(
        &mut self,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
        predecoded: Option<Predecoded>,
    ) -> Result<(Vec<Event>, Option<delivery::TradeDelivery>), DecodeError> {
        self.tws_v228.reportable = None;
        self.tws_v228.retired_subscription = None;
        if channel == DECLARATIONS {
            let read_now;
            let declaration = if let Some(first) = self.declarations_before {
                read_now = superseded::read_now(payload, first)?;
                read_now.as_slice()
            } else {
                payload
            };
            let events = terms::decode_venue_terms(declaration)?;
            Arc::make_mut(&mut self.codecs).declare(declaration)?;
            return Ok((events, None));
        }
        let (reader, parameter) = self.codecs.reader(origin, channel)?;
        if reader == Reader::Ibkr(ibkr::Reader::Tws) {
            let events = self
                .tws_v228
                .decode_inbound(channel, account, stream_id, payload)?;
            return Ok((
                with_account_sources(origin, channel, account, payload, events),
                None,
            ));
        }
        if reader == Reader::Kalshi(kalshi::Reader::Ws) {
            let use_yes_price = matches!(self.kalshi_use_yes_price.get(&stream_id), Some(true));
            let mut trade = None;
            let mut events = kalshi::read(
                kalshi::Reader::Ws,
                parameter,
                channel,
                account,
                stream_id,
                payload,
                use_yes_price,
                &mut trade,
            )?;
            // A fill the session states is a fill: its principal's inputs and the position it
            // moves are stated with it here, as they are for every other Kalshi reply
            // (`Codecs::decode`). Without them the desk's own fill, which arrives here first,
            // left its principal with no term and its position unposted until REST next listed it.
            kalshi::record_fill_positions(&mut events);
            return Ok((
                self.codecs
                    .relayed(origin, with_account_sources(origin, channel, account, payload, events)),
                trade,
            ));
        }
        if let Some(made) = predecoded {
            if Arc::ptr_eq(&made.codecs, &self.codecs) && self.codecs.reads_alone(origin, channel)
            {
                return made.decoded.map(|events| (events, None));
            }
        }
        self.codecs
            .decode(origin, channel, account, stream_id, payload)
            .map(|events| (events, None))
    }
}

/// A frame decoded off the thread that folds it, through the bindings it was handed with.
/// The fold takes it only while those are still the bindings in force (the same [`Codecs`],
/// by identity); otherwise it decodes the frame itself.
pub struct Predecoded {
    codecs: Arc<Codecs>,
    decoded: Result<Vec<Event>, DecodeError>,
}

impl Predecoded {
    /// The frame's events through `codecs`, if the frame reads alone
    /// ([`Codecs::reads_alone`]); `None` for a frame only the folding thread can decode.
    pub fn of(
        codecs: &Arc<Codecs>,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Option<Predecoded> {
        codecs.reads_alone(origin, channel).then(|| Predecoded {
            codecs: Arc::clone(codecs),
            decoded: codecs.decode(origin, channel, account, stream_id, payload),
        })
    }
}

/// Classify whether an inbound wire frame is strictly pure transient market data eligible for
/// rolling retention (`true`), or must be stored permanently on the unpruned ledger (`false`).
///
/// Uses a zero-`Q` fast-path on high-rate streaming WebSocket frames so hot market-data loops never
/// spend CPU allocating rationals just to route storage class, while failing closed to `Permanent`
/// for every mixed, account/custody, lifecycle, determination, settlement, error, or unrecognized
/// frame with its exact original bytes and identity intact.
pub fn frame_is_rolling_market_data(
    codecs: &Codecs,
    origin: &str,
    channel: &str,
    account: &str,
    kind: u16,
    payload: &[u8],
) -> bool {
    if kind == FRAME_KIND_HISTORY_COMPLETE {
        return false;
    }
    if channel == "tws/v228" {
        return ibkr::is_rolling_v228_frame(payload);
    }
    // Pure transient public REST snapshots (open RFQ snapshots, active incentive snapshots,
    // public margin trade prints) carry zero permanent accounting state when their decoded events
    // are all non-permanent. (Settlement-relevant StreamTicks such as rest/weather/*,
    // rest/live_data_*, and rest/margin_funding_historical stay directly on the permanent ledger.)
    // High-frequency non-executable global price-discovery quote polls (Deribit options/futures,
    // OKX spot/swap tickers & mark prices, Kraken spot tickers) route cleanly to rolling
    // `SACOL001` segments so permanent `ledger_*` stays focused on custody/governing/account state.
    if matches!(codecs.reader(origin, channel), Ok((reader, _)) if reader.is_discovery_quote()) {
        return true;
    }
    if matches!(
        channel,
        "rest/rfqs" | "rest/incentives" | "rest/margin_trades"
    ) {
        return match codecs.decode(origin, channel, account, 0, payload) {
            Ok(events) => events.iter().all(|ev| !ev.is_permanent()),
            Err(_) => false,
        };
    }
    let is_streaming_ws = channel.split_once('/').is_some_and(|(pfx, _)| pfx == "ws");
    if !is_streaming_ws {
        return false;
    }
    if let Some(fast) = fast_ws_is_rolling(channel, payload) {
        return fast;
    }
    match codecs.decode(origin, channel, account, 0, payload) {
        Ok(events) => events.iter().all(|ev| !ev.is_permanent()),
        Err(_) => false,
    }
}

/// Zero-allocation helper: check if raw JSON bytes contain an exact ASCII byte slice.
fn bytes_contain(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

/// Zero-allocation helper: extract the string literal value for a JSON key `"key":"val"` (or
/// `"key": "val"`) from raw JSON bytes without allocating a DOM tree.
fn scan_json_str_field<'a>(payload: &'a [u8], key: &[u8]) -> Option<&'a [u8]> {
    let n = payload.len();
    let klen = key.len();
    let mut i = 0usize;
    while i + klen + 3 < n {
        if payload[i] == b'"'
            && &payload[i + 1..i + 1 + klen] == key
            && payload[i + 1 + klen] == b'"'
        {
            let mut j = i + klen + 2;
            while j < n && matches!(payload[j], b' ' | b'\t' | b'\r' | b'\n') {
                j += 1;
            }
            if j < n && payload[j] == b':' {
                j += 1;
                while j < n && matches!(payload[j], b' ' | b'\t' | b'\r' | b'\n') {
                    j += 1;
                }
                if j < n && payload[j] == b'"' {
                    let start = j + 1;
                    let mut end = start;
                    while end < n && payload[end] != b'"' {
                        if payload[end] == b'\\' {
                            return None;
                        }
                        end += 1;
                    }
                    if end < n {
                        return Some(&payload[start..end]);
                    }
                }
            }
        }
        i += 1;
    }
    None
}

/// Zero-allocation, fail-closed rolling-eligibility classifier for high-rate JSON WebSocket frames.
///
/// Executes in tens of nanoseconds with zero heap allocations on hot market-data ticks, returning
/// `Some(true)` ONLY for strictly verified transient L2/top/trade/heartbeat/public-RFQ frames,
/// `Some(false)` for known permanent/error frames, and `None` to fall back to canonical
/// `decode_frame` verification.
fn fast_ws_is_rolling(channel: &str, payload: &[u8]) -> Option<bool> {
    if !payload.is_empty() && payload[0] != b'{' {
        if channel == "ws/margin" {
            return kalshi_margin_sbe::is_rolling_margin_sbe_frame(payload);
        }
        return kalshi_sbe::is_rolling_sbe_frame(payload);
    }
    if bytes_contain(payload, b"\"error\"") {
        return Some(false);
    }
    // Check explicit control/ack message types BEFORE scanning `"channel"` so envelopes like
    // `{"type":"subscribed","msg":{"channel":"ticker","sid":1}}` never match nested `"channel"`
    // as a rolling market-data feed.
    if let Some(ty) = scan_json_str_field(payload, b"type") {
        if matches!(
            ty,
            b"error"
                | b"subscribed"
                | b"unsubscribed"
                | b"ok"
                | b"list_subscriptions"
                | b"cfbenchmarks_value_indexlist"
                | b"cfbenchmarks_value_5hz_indexlist"
                | b"pyth_value_underlying_list"
                | b"ebattle_scores_matchlist"
        ) {
            return Some(false);
        }
    }
    // Check Coinbase `"channel":"..."` first (since Coinbase messages also have `"type":"snapshot"`
    // inside nested `events[]`).
    if let Some(ch) = scan_json_str_field(payload, b"channel") {
        if !bytes_contain(payload, b"\"type\":\"error\"")
            && !bytes_contain(payload, b"\"type\": \"error\"")
        {
            return match ch {
                b"l2_data" | b"ticker" | b"market_trades" | b"heartbeats" => Some(true),
                b"subscriptions" | b"status" | b"user" | b"futures_balance_summary" | b"error" => {
                    Some(false)
                }
                _ => None,
            };
        }
        return Some(false);
    }
    // Kalshi (Predictions & Margin) top-level `"type":"..."` messages.
    if let Some(ty) = scan_json_str_field(payload, b"type") {
        return match ty {
            b"orderbook_snapshot"
            | b"orderbook_delta"
            | b"ticker"
            | b"trade"
            | b"rfq_created"
            | b"rfq_deleted"
            | b"quote_created"
            | b"rfq_batch_created"
            | b"rfq_batch_deleted"
            | b"rfq_batch_best_quotes"
            | b"batch_quote_created" => Some(true),
            b"error"
            | b"subscribed"
            | b"unsubscribed"
            | b"ok"
            | b"list_subscriptions"
            | b"cfbenchmarks_value_indexlist"
            | b"cfbenchmarks_value_5hz_indexlist"
            | b"pyth_value_underlying_list"
            | b"ebattle_scores_matchlist"
            | b"market_lifecycle_v2"
            | b"multivariate_market_lifecycle"
            | b"cover_market_lifecycle"
            | b"event_lifecycle"
            | b"corporate_actions"
            | b"exchange_status"
            | b"milestone_updated"
            | b"cfbenchmarks_value"
            | b"cfbenchmarks_value_5hz"
            | b"pyth_value"
            | b"ebattle_scores"
            | b"fill"
            | b"market_position"
            | b"user_order"
            | b"quote_accepted"
            | b"quote_executed"
            | b"batch_quote_accepted"
            | b"batch_quote_executed"
            | b"rfq_batch_executed"
            | b"order_group_updates" => Some(false),
            _ => None,
        };
    }
    // PMUS `marketData` / `trade` / `rfqEvent` / `heartbeat` frames.
    if bytes_contain(payload, b"\"marketData\"") {
        if bytes_contain(payload, b"MARKET_STATE_SUSPENDED")
            || bytes_contain(payload, b"MARKET_STATE_HALTED")
            || bytes_contain(payload, b"MARKET_STATE_CLOSED")
            || bytes_contain(payload, b"MARKET_STATE_EXPIRED")
            || bytes_contain(payload, b"MARKET_STATE_TERMINATED")
            || bytes_contain(payload, b"settlementPrice")
        {
            return Some(false);
        }
        return Some(true);
    }
    if bytes_contain(payload, b"\"marketDataLite\"") {
        return Some(true);
    }
    if channel == "ws/markets" && bytes_contain(payload, b"\"trade\"") {
        return Some(true);
    }
    if bytes_contain(payload, b"\"rfqEvent\"") {
        if bytes_contain(payload, b"\"rfqCreated\"")
            || bytes_contain(payload, b"\"rfqClosed\"")
            || bytes_contain(payload, b"\"rfqExpired\"")
            || bytes_contain(payload, b"\"rfqCanceled\"")
            || bytes_contain(payload, b"\"quoteCreated\"")
            || bytes_contain(payload, b"\"rfqQuoteCreated\"")
            || bytes_contain(payload, b"\"rfqTrade\"")
        {
            return Some(true);
        }
        return Some(false);
    }
    if bytes_contain(payload, b"\"subscription\"") || bytes_contain(payload, b"\"subscribed\"") {
        return Some(false);
    }
    if bytes_contain(payload, b"\"heartbeat\"") {
        return Some(true);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::num::parse_q_str;
    use exact::num::Q;
    use exact::schema::{BookExtent, Side};
    use view::LevelOp;

    fn q(s: &str) -> Q {
        parse_q_str("test", "test", "q", s).expect("valid decimal")
    }

    #[test]
    fn history_complete_frame_kind_is_disjoint_from_protocol_kinds() {
        assert_ne!(FRAME_KIND_HISTORY_COMPLETE, 0);
        assert_ne!(FRAME_KIND_HISTORY_COMPLETE, 1); // WebSocket
        assert_ne!(FRAME_KIND_HISTORY_COMPLETE, 4); // NTP v4
        assert_ne!(FRAME_KIND_HISTORY_COMPLETE, 228); // IBKR TWS v228
        assert!(
            !(100..=599).contains(&FRAME_KIND_HISTORY_COMPLETE),
            "must not collide with HTTP status codes"
        );
    }

    #[test]
    fn kalshi_ws_lifecycle_milestone_and_cfb_decode_without_drops() {
        // event_lifecycle links event -> series
        let ev_frame = br#"{"type":"event_lifecycle","sid":5,"seq":8,"msg":{"event_ticker":"KXQUICK-26DEC09","series_ticker":"KXQUICK","collateral_return_type":"MECNET"}}"#;
        let evs = declared_frame("kalshi", "ws/v2", "", 1, ev_frame).expect("event_lifecycle");
        assert!(matches!(evs.as_slice(), [Event::AgreementTerms { .. }]));

        // milestone_updated with real measured score emits StreamTick with true score (never ts!),
        // and pure status milestone emits LifecycleSignal.
        let ms_score_frame = br#"{"type":"milestone_updated","sid":5,"seq":11,"msg":{"milestone_id":"m-1","last_updated_ts_us":1796140552100001,"milestone":{"category":"Sports","details":{"home_score":24}}}}"#;
        let ms_score =
            declared_frame("kalshi", "ws/v2", "", 1, ms_score_frame).expect("milestone score");
        assert!(matches!(
            ms_score.as_slice(),
            [Event::StreamTick { stream_label, value, valid_at: Some(_), .. }]
            if stream_label == "Sports" && *value == q("24")
        ));
        let ms_frame = br#"{"type":"milestone_updated","sid":5,"seq":12,"msg":{"milestone_id":"m-2","last_updated_ts_us":1796140552100001,"milestone":{"category":"Sports"}}}"#;
        let ms = declared_frame("kalshi", "ws/v2", "", 1, ms_frame).expect("milestone_updated");
        assert!(matches!(
            ms.as_slice(),
            [Event::LifecycleSignal { detail, effective_at: Some(_), .. }] if detail == "Sports"
        ));

        // market_lifecycle_v2 determined -> preliminary Determination using settlement_value
        let det_frame = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"determined","market_ticker":"KXBTC-1","result":"yes","settlement_value":"1.0000"}}"#;
        let det = declared_frame("kalshi", "ws/v2", "", 1, det_frame).expect("determined");
        assert!(matches!(
            det.as_slice(),
            [Event::Determination { preliminary: true, value, .. }] if *value == q("1.0000")
        ));

        // market_lifecycle_v2 settled -> the market finalized at settled_ts, and the determination
        // already stated settled (no settlement_value on a settled message, per the AsyncAPI).
        let set_frame = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"settled","market_ticker":"KXBTC-1","settled_ts":1796155200}}"#;
        let set = declared_frame("kalshi", "ws/v2", "", 1, set_frame).expect("settled");
        assert!(matches!(
            set.as_slice(),
            [
                Event::LifecycleSignal { kind: view::LifecycleKind::Finalized, effective_at: Some(_), .. },
                Event::SettlementFinalized { .. }
            ]
        ));

        // market_lifecycle_v2 deactivated / activated -> the venue's pause and resumption, and no
        // declaration of the listing, which such a message states nothing of.
        let off_frame = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"deactivated","market_ticker":"KXBTC-1","is_deactivated":true}}"#;
        let off = declared_frame("kalshi", "ws/v2", "", 1, off_frame).expect("deactivated");
        assert!(matches!(
            off.as_slice(),
            [Event::LifecycleSignal { kind: view::LifecycleKind::Halted, detail, .. }] if detail == "deactivated"
        ));
        let on_frame = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"activated","market_ticker":"KXBTC-1","is_deactivated":false}}"#;
        let on = declared_frame("kalshi", "ws/v2", "", 1, on_frame).expect("activated");
        assert!(matches!(
            on.as_slice(),
            [Event::LifecycleSignal { kind: view::LifecycleKind::Activated, .. }]
        ));

        // cfbenchmarks_value uses value_usd and source_ts_ms -> orthogonal StreamTick
        let cfb_frame = br#"{"type":"cfbenchmarks_value","msg":{"index_id":"BRTI","value_usd":"94123.45","source_ts_ms":1796155200500}}"#;
        let cfb = declared_frame("kalshi", "ws/v2", "", 1, cfb_frame).expect("cfb");
        assert!(matches!(
            cfb.as_slice(),
            [Event::StreamTick { value, valid_at: Some(_), .. }] if *value == q("94123.45")
        ));

        // WS error frame must fail explicitly rather than silently dropping
        let err_frame = br#"{"type":"error","msg":{"code":6,"msg":"Already subscribed"}}"#;
        assert!(declared_frame("kalshi", "ws/v2", "", 1, err_frame).is_err());
    }

    #[test]
    fn kalshi_orders_respect_action_and_side_and_pmus_short_side_inverts() {
        // Kalshi buy NO == sell YES outcome (`Side::Sell`), sell NO == buy YES outcome (`Side::Buy`);
        // both state their canonical YES-book limit (`yes_price_dollars`, 0.60) so OrderState,
        // OrderEntered, matches_limit, held_orders, and resting_orders share one price coordinate.
        let k_orders = br#"{"orders":[
            {"order_id":"o1","ticker":"KX-1","action":"buy","side":"no","yes_price_dollars":"0.60","no_price_dollars":"0.40","initial_count_fp":"5","fill_count_fp":"0","status":"resting"},
            {"order_id":"o2","ticker":"KX-1","action":"sell","side":"no","yes_price_dollars":"0.60","no_price_dollars":"0.40","initial_count_fp":"5","fill_count_fp":"2","status":"executed"}
        ]}"#;
        let evs = declared_frame("kalshi", "rest/orders", "k", 0, k_orders).expect("kalshi orders");
        assert_eq!(evs.len(), 2);
        assert!(matches!(
            &evs[0],
            Event::OrderState { side: Side::Sell, limit, filled: Some(f), terminal: false, .. }
            if *limit == q("0.60") && *f == Q::zero()
        ));
        assert!(matches!(
            &evs[1],
            Event::OrderState { side: Side::Buy, limit, filled: Some(f), terminal: true, .. }
            if *limit == q("0.60") && *f == q("2")
        ));

        // PMUS BUY_SHORT == Side::Sell, SELL_SHORT == Side::Buy, and WS error fails loudly
        let pmus_orders = br#"{"orders":[
            {"id":"p1","marketSlug":"slug-1","intent":"ORDER_INTENT_BUY_SHORT","price":{"value":"0.35"},"quantity":"10","state":"ORDER_STATE_NEW"},
            {"id":"p2","marketSlug":"slug-1","intent":"ORDER_INTENT_SELL_SHORT","price":{"value":"0.40"},"quantity":"10","cumQuantity":"10","state":"ORDER_STATE_FILLED"}
        ]}"#;
        let pevs =
            declared_frame("polymarket-us", "rest/orders", "p", 0, pmus_orders).expect("pmus orders");
        assert_eq!(pevs.len(), 2);
        assert!(matches!(
            &pevs[0],
            Event::OrderState {
                side: Side::Sell,
                filled: None,
                terminal: false,
                ..
            }
        ));
        assert!(matches!(
            &pevs[1],
            Event::OrderState { side: Side::Buy, filled: Some(f), terminal: true, .. }
            if *f == q("10")
        ));

        let pmus_trade = br#"{"trade":{"marketSlug":"slug-1","price":{"value":"0.52"},"quantity":"4","tradeId":"t1","side":"ORDER_SIDE_BUY"}}"#;
        let tevs = declared_frame("polymarket-us", "ws/markets", "", 2, pmus_trade).expect("trade");
        assert!(matches!(
            tevs.as_slice(),
            [Event::TradePrint { side: Some(Side::Buy), price, qty, .. }]
            if *price == q("0.52") && *qty == q("4")
        ));

        let pmus_err = br#"{"error":{"code":400,"message":"bad request"}}"#;
        assert!(declared_frame("polymarket-us", "ws/markets", "", 2, pmus_err).is_err());
    }

    #[test]
    fn coinbase_l2_batch_and_size_in_quote_and_ibkr_cancel_summary_work() {
        let l2 = br#"{"channel":"l2_data","sequence_num":42,"events":[{"type":"update","product_id":"BTC-USD","updates":[
            {"side":"bid","price_level":"94000.00","new_quantity":"1.25"},
            {"side":"offer","price_level":"94001.00","new_quantity":"0"}
        ]}]}"#;
        let evs = declared_frame("coinbase", "ws/advanced", "", 9, l2).expect("coinbase l2");
        assert_eq!(evs.len(), 1);
        let Event::BookUpdates {
            stream_id,
            updates,
            sequence,
            ..
        } = &evs[0]
        else {
            panic!("expected atomic BookUpdates batch");
        };
        assert_eq!(*stream_id, 9);
        assert_eq!(*sequence, Some(42));
        assert_eq!(updates.len(), 2);
        assert_eq!(updates[0].op, LevelOp::SetLevel);
        assert!(updates[0].side == Side::Buy);
        assert_eq!(updates[1].op, LevelOp::SetLevel);
        assert!(updates[1].side == Side::Sell);
        assert!(updates[1].qty.is_zero());

        // size_in_quote converts quote size / price to base qty and emits -commission posting
        // alongside position posting/inputs and private documentary provenance.
        let fills = br#"{"fills":[{"trade_id":"t9","order_id":"o9","product_id":"BTC-USD","side":"BUY","price":"100000.00","size":"50.00","size_in_quote":true,"commission":"0.25","trade_time":"2026-12-09T20:00:00Z"}]}"#;
        let fevs = declared_frame("coinbase", "rest/fills", "cb", 0, fills).expect("cb fills");
        assert!(fevs.iter().any(|e| matches!(
            e,
            Event::CashPosting { amount, .. } if *amount == q("-0.25")
        )));
        assert!(fevs.iter().any(|e| matches!(
            e,
            Event::Fill { qty, fee, .. } if *qty == q("0.0005") && *fee == q("0.25")
        )));
        assert!(fevs.iter().any(|e| matches!(
            e,
            Event::PositionEvidence { fact: view::PositionFact::PostingInputs { posting }, .. }
                if posting.kind == "execution_position"
        )));
        assert!(fevs
            .iter()
            .any(|e| matches!(e, Event::AccountSourceServed { .. })));

        // Coinbase ticker emits Top extent with real bid/ask sizes
        let ticker = br#"{"channel":"ticker","sequence_num":43,"events":[{"type":"update","tickers":[{"product_id":"BTC-USD","best_bid":"94000","best_bid_quantity":"0.5","best_ask":"94001","best_ask_quantity":"0.75"}]}]}"#;
        let tevs = declared_frame("coinbase", "ws/advanced", "", 9, ticker).expect("cb ticker");
        assert!(matches!(
            tevs.as_slice(),
            [Event::BookSnapshot { extent: BookExtent::Top, bids, asks, .. }]
            if bids[0].qty == q("0.5") && asks[0].qty == q("0.75")
        ));

        // IBKR CancelAccountSummary encodes msg_id 263 + field 1 varint req_id
        let cancel = ibkr::encode_cancel_account_summary(7);
        assert_eq!(cancel, vec![0, 0, 1, 7, 0x08, 7]);
        assert!(declared_frame("ibkr", "tws/v228", "U1", 0, &[0, 0, 3, 231]).is_err());

        // NTP rejects stratum 0 / invalid mode and accepts valid Mode=4 Stratum=3
        let mut bad_ntp = [0u8; 48];
        assert!(declared_frame("cloudflare_ntp", "ntp/v4", "", 0, &bad_ntp).is_err());
        bad_ntp[0] = 0x24; // LI=0, VN=4, Mode=4 (Server)
        bad_ntp[1] = 3; // Stratum 3
        let secs: u32 = 2_208_988_800 + 1_796_000_000;
        bad_ntp[40..44].copy_from_slice(&secs.to_be_bytes());
        bad_ntp[44..48].copy_from_slice(&0x8000_0000u32.to_be_bytes()); // +0.5s
        let ntp = declared_frame("cloudflare_ntp", "ntp/v4", "", 0, &bad_ntp).expect("valid ntp");
        assert!(matches!(ntp.as_slice(), [Event::ClockReading { .. }]));

        // Live PMUS WS trade frame carries `quantity` as a `{value, currency}` object and `taker.side`
        let pmus_tr = br#"{"requestId":"tr-sub-1","subscriptionType":"SUBSCRIPTION_TYPE_TRADE","trade":{"marketSlug":"tec-mls-winner-2026-11-07-stl","price":{"value":"0.1000","currency":"USD"},"quantity":{"value":"5.0000","currency":"USD"},"tradeTime":"2026-12-10T01:06:44.450587083Z","maker":{"side":"ORDER_SIDE_BUY"},"taker":{"side":"ORDER_SIDE_SELL"},"id":"E7S9RMRG7688","state":"TRADE_STATE_NEW"}}"#;
        let pmus_ev =
            declared_frame("polymarket-us", "ws/markets", "", 1, pmus_tr).expect("pmus ws trade");
        assert!(matches!(
            pmus_ev.as_slice(),
            [Event::TradePrint { side: Some(Side::Sell), price, qty, trade_id, .. }]
            if *price == q("0.1000") && *qty == q("5.0000") && trade_id == "E7S9RMRG7688"
        ));
    }

    #[test]
    fn mixed_channel_classification_keeps_permanent_and_error_frames_out_of_rolling_store() {
        // Pure L2 / ticker / trade on WS channels -> rolling-eligible
        let k_delta = br#"{"type":"orderbook_delta","sid":1,"seq":2,"msg":{"market_ticker":"KX-1","price_dollars":"0.45","delta_fp":"10","side":"yes"}}"#;
        assert!(frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "", 1, k_delta
        ));
        let cb_l2 = br#"{"channel":"l2_data","sequence_num":42,"events":[{"type":"update","product_id":"BTC-USD","updates":[{"side":"bid","price_level":"94000.00","new_quantity":"1.25"}]}]}"#;
        assert!(frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "coinbase",
            "ws/advanced",
            "",
            1,
            cb_l2
        ));
        let pmus_tr = br#"{"requestId":"tr-sub-1","subscriptionType":"SUBSCRIPTION_TYPE_TRADE","trade":{"marketSlug":"tec-mls-winner-2026-11-07-stl","price":{"value":"0.1000","currency":"USD"},"quantity":{"value":"5.0000","currency":"USD"},"tradeTime":"2026-12-10T01:06:44.450587083Z","maker":{"side":"ORDER_SIDE_BUY"},"taker":{"side":"ORDER_SIDE_SELL"},"id":"E7S9RMRG7688","state":"TRADE_STATE_NEW"}}"#;
        assert!(frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "polymarket-us",
            "ws/markets",
            "",
            1,
            pmus_tr
        ));

        // Permanent domain events arriving on the SAME WS channel -> MUST stay permanent!
        let k_lifecycle = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"determined","market_ticker":"KXBTC-1","result":"yes","settlement_value":"1.0000"}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi",
            "ws/v2",
            "",
            1,
            k_lifecycle
        ));
        let k_cfb = br#"{"type":"cfbenchmarks_value","msg":{"index_id":"BRTI","value_usd":"94123.45","source_ts_ms":1796155200500}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "", 1, k_cfb
        ));
        let k_ev = br#"{"type":"event_lifecycle","sid":5,"seq":8,"msg":{"event_ticker":"KXQUICK-26DEC09","series_ticker":"KXQUICK","collateral_return_type":"MECNET"}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "", 1, k_ev
        ));
        // Error / unrecognized WS frames -> fail-closed Permanent!
        let k_err = br#"{"type":"error","msg":{"code":6,"msg":"Already subscribed"}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "", 1, k_err
        ));
        // REST / account / series / IBKR / NTP / history-complete -> ALWAYS Permanent!
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi",
            "rest/series",
            "",
            200,
            b"{}"
        ));
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi",
            "ws/v2",
            "",
            FRAME_KIND_HISTORY_COMPLETE,
            k_delta
        ));
    }

    #[test]
    fn expanded_kalshi_pmus_coinbase_and_ibkr_codecs_decode_cleanly_with_correct_rolling_classes() {
        // Kalshi: incentives, positions, historical_cutoff, subaccount_balances, account_limits,
        // WS fill, market_position, user_order, communications RFQ/quote, pyth_value
        let k_inc = br#"{"incentive_programs":[{"id":"p1","market_ticker":"KX-1","period_reward":900000,"target_size_fp":"1000","discount_factor_bps":5000}]}"#;
        let evs = declared_frame("kalshi", "rest/incentives", "", 0, k_inc).expect("k incentives");
        assert_eq!(evs.len(), 1);

        let k_pos = br#"{"market_positions":[{"ticker":"KX-1","position_fp":"12.5","market_exposure_dollars":"5.00","realized_pnl_dollars":"1.25"}]}"#;
        let evs = declared_frame("kalshi", "rest/positions", "k", 0, k_pos).expect("k positions");
        assert!(matches!(
            evs.as_slice(),
            [Event::PositionAttested { qty, .. }] if *qty == q("12.5")
        ));

        let k_cut = br#"{"market_settled_ts":"2026-12-01T00:00:00Z","trades_created_ts":"2026-12-01T00:00:00Z"}"#;
        assert_eq!(
            declared_frame("kalshi", "rest/historical_cutoff", "k", 0, k_cut)
                .expect("cutoff")
                .len(),
            1
        );

        let k_sub = br#"{"subaccount_balances":[{"subaccount_number":0,"balance":"22.6911"},{"subaccount_number":1,"balance":"5.0000"}]}"#;
        let evs = declared_frame("kalshi", "rest/subaccount_balances", "k", 0, k_sub).expect("sub");
        let balances: Vec<_> = evs
            .iter()
            .filter_map(|event| {
                if let Event::BalanceAttested {
                    account,
                    total_cash,
                    ..
                } = event
                {
                    Some((account.as_str(), total_cash.clone()))
                } else {
                    None
                }
            })
            .collect();
        assert!(balances == vec![("k", Some(q("22.6911"))), ("k:sub:1", Some(q("5.0000")))]);
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::AccountSourceServed { .. }))
                .count(),
            1
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::SourceServed { .. }))
                .count(),
            0
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::AccountEvidence { .. }))
                .count(),
            2
        );

        let k_lim = br#"{"read_limit":20,"write_limit":10}"#;
        assert_eq!(
            declared_frame("kalshi", "rest/account_limits", "k", 0, k_lim)
                .expect("limits")
                .len(),
            1
        );

        let k_rfq = br#"{"type":"rfq_created","msg":{"id":"rfq-1","market_ticker":"KX-1","contracts_fp":"50","target_cost_dollars":"25.00"}}"#;
        assert!(frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "k", 1, k_rfq
        ));
        let k_qexec = br#"{"type":"quote_executed","msg":{"quote_id":"q-1","rfq_id":"rfq-1","market_ticker":"KX-1"}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "k", 1, k_qexec
        ));
        let k_pyth = br#"{"type":"pyth_value","msg":{"underlying_ticker":"BTC","value_usd":"95000.50","source_ts_ms":1796155200500}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi", "ws/v2", "k", 1, k_pyth
        ));

        // PMUS: private WS (rfqCreated rolling vs orderSubscriptionUpdate & positionSubscription permanent)
        let p_rfq = br#"{"rfqEvent":{"rfqCreated":{"rfq":{"id":"r1","symbol":"slug-1","qtyDecimal":"10"}}}}"#;
        assert!(frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "polymarket-us",
            "ws/private",
            "p",
            1,
            p_rfq
        ));
        let p_pos = br#"{"positionSubscription":{"marketSlug":"slug-1","afterPosition":{"netPositionDecimal":"5.50","cost":{"value":"2.75"}}}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "polymarket-us",
            "ws/private",
            "p",
            1,
            p_pos
        ));
        let evs = declared_frame("polymarket-us", "ws/private", "p", 1, p_pos).expect("p pos");
        assert!(matches!(
            evs.as_slice(),
            [Event::PositionAttested { qty, .. }] if *qty == q("5.50")
        ));
        let p_halt = br#"{"marketData":{"marketSlug":"slug-1","bids":[],"offers":[],"state":"MARKET_STATE_HALTED"}}"#;
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "polymarket-us",
            "ws/markets",
            "p",
            1,
            p_halt
        ));
        let evs = declared_frame("polymarket-us", "ws/markets", "p", 1, p_halt).expect("p halt");
        assert_eq!(evs.len(), 2);

        // Coinbase: cfm_positions, cfm_margin_window HTTP 403, ws/advanced market_trades, ws/user
        let cb_pos = br#"{"positions":[{"product_id":"BIP-20DEC30-CDE","side":"SHORT","number_of_contracts":"2","avg_entry_price":"95000","unrealized_pnl":"-12.50"}]}"#;
        let evs = declared_frame("coinbase", "rest/cfm_positions", "cb", 0, cb_pos).expect("cb pos");
        assert!(matches!(
            evs.as_slice(),
            [Event::PositionAttested { account, qty, realized_pnl: None,
                unrealized_pnl: Some(pnl), .. },
             Event::PositionEvidence { account: whole,
                fact: view::PositionFact::WholeInventory { listings }, .. }]
                if account == "cb:fcm" && *qty == q("-2") && *pnl == q("-12.50")
                    && whole == "cb:fcm" && listings.len() == 1
        ));
        let cb_403 =
            br#"{"error":"PERMISSION_DENIED","code":7,"message":"unspecified margin profile"}"#;
        assert_eq!(
            declared_frame("coinbase", "rest/cfm_margin_window", "cb", 0, cb_403)
                .expect("cb 403")
                .len(),
            1
        );
        let cb_tr = br#"{"channel":"market_trades","sequence_num":7,"events":[{"type":"update","trades":[{"trade_id":"t1","product_id":"BIP-20DEC30-CDE","price":"95000","size":"1","side":"BUY"}]}]}"#;
        assert!(frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "coinbase",
            "ws/advanced",
            "cb",
            1,
            cb_tr
        ));
        let cb_ufcm = br#"{"channel":"futures_balance_summary","events":[{"fcm_balance_summary":{"total_usd_balance":"100.00","cbi_usd_balance":"75.00","cfm_usd_balance":"25.00","futures_buying_power":"80.00"}}]}"#;
        let evs = declared_frame("coinbase", "ws/user", "cb", 1, cb_ufcm).expect("cb user fcm");
        assert!(evs.iter().any(|event| matches!(event,
            Event::BalanceAttested { account, total_cash: Some(total), available: Some(power), .. }
                if account == "cb:fcm" && *total == q("25.00") && *power == q("80.00")
        )));
        assert!(evs.iter().any(|event| matches!(event,
            Event::AccountTerms { origin, account, .. } if origin == "coinbase" && account == "cb:fcm"
        )));
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::BalanceAttested { .. }))
                .count(),
            1
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::AccountSourceServed { .. }))
                .count(),
            1
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::SourceServed { .. }))
                .count(),
            0
        );
        assert!(evs.iter().any(|event| matches!(event,
            Event::AccountEvidence { account, fact: view::AccountFact::AttestationSource { .. }, .. }
                if account == "cb:fcm"
        )));
        assert!(evs.iter().any(|event| matches!(event,
            Event::AccountEvidence { account, asset, fact: view::AccountFact::Recourse {
                account: liable, asset: other, .. }, .. }
                if account == "cb" && liable == "cb:fcm" && asset == other && asset == &num::usd_asset()
        )));

        // IBKR: atomic multi-leg BAG ComboLegSpec protobuf round-trip
        let bag_req = ibkr::Request::PlaceOrder {
            order_id: 77,
            contract: ibkr::ContractSpec {
                symbol: Some("XSP".to_owned()),
                sec_type: Some("BAG".to_owned()),
                exchange: Some("SMART".to_owned()),
                currency: Some("USD".to_owned()),
                combo_legs: vec![
                    ibkr::ComboLegSpec {
                        con_id: 1001,
                        ratio: 1,
                        action: "BUY".to_owned(),
                        exchange: "SMART".to_owned(),
                        open_close: 0,
                    },
                    ibkr::ComboLegSpec {
                        con_id: 1002,
                        ratio: 1,
                        action: "SELL".to_owned(),
                        exchange: "SMART".to_owned(),
                        open_close: 0,
                    },
                ],
                ..ibkr::ContractSpec::default()
            },
            action: ibkr::OrderAction::Buy,
            order_type: "LMT".to_owned(),
            total_quantity_decimal: "1".to_owned(),
            limit_price_decimal: Some("0.5".to_owned()),
            tif: "DAY".to_owned(),
            account: None,
            order_ref: Some("bag-test".to_owned()),
            what_if: true,
        };
        let wire_bytes = bag_req.to_v228_payload().expect("encode bag");
        let decoded_req = ibkr::decode_sent_v228(&wire_bytes).expect("decode bag");
        assert_eq!(decoded_req, bag_req);
    }

    #[test]
    fn kalshi_live_cfbenchmarks_stringified_data_order_groups_and_limits() {
        let cfb_live = br#"{"type":"cfbenchmarks_value_5hz","sid":2,"msg":{"data":"{\"type\":\"value\",\"time\":1796953996000,\"id\":\"NEARUSD_RTI\",\"value\":\"2.6253\"}"}}"#;
        let evs = declared_frame("kalshi", "ws/v2", "k", 1, cfb_live).expect("cfb live");
        assert!(matches!(
            evs.as_slice(),
            [Event::StreamTick { stream_label, value, .. }]
                if stream_label == "NEARUSD_RTI" && *value == q("2.6253")
        ));
        assert!(
            !frame_is_rolling_market_data(&declared().expect("checked-in declarations"),"kalshi", "ws/v2", "k", 1, cfb_live),
            "CF Benchmarks benchmark ticks must remain permanent payout-relevant observations"
        );

        let cfb_bad = br#"{"type":"cfbenchmarks_value","sid":2,"msg":{"data":"{broken"}}"#;
        assert!(
            declared_frame("kalshi", "ws/v2", "k", 1, cfb_bad).is_err(),
            "malformed stringified data JSON must fail explicitly"
        );

        let empty_groups = br#"{}"#;
        assert!(
            declared_frame("kalshi", "rest/order_groups", "k", 0, empty_groups)
                .expect("empty order_groups")
                .is_empty()
        );

        let limits = br#"{"grants":[],"read":{"bucket_capacity":600,"refill_rate":200},"usage_tier":"basic","write":{"bucket_capacity":100,"refill_rate":100}}"#;
        let limit_evs =
            declared_frame("kalshi", "rest/account_limits", "k", 0, limits).expect("live limits");
        assert!(matches!(
            limit_evs.as_slice(),
            [Event::AccountTerms { account, params, .. }] if account == "k" && params.len() >= 4
        ));
    }

    #[test]
    fn kalshi_push_market_lossless_constituting_terms_stated_underlying_and_non_leakage_invariance()
    {
        use exact::schema::ParamValue;
        use view::StatedValue;

        // 1. Real-shaped settled numeric Kalshi market (KXDOGE15M with 7-digit yes_sub_title vs
        //    truncated floor_strike, custom_strike.round_digits, timing fields, and unseen future
        //    constituting field).
        let open_market = serde_json::json!({
            "markets": [{
                "ticker": "KXDOGE15M-26DEC110315-15",
                "event_ticker": "KXDOGE15M-26DEC110315",
                "market_type": "binary",
                "title": "Dogecoin price up in next 15 mins?",
                "subtitle": "15-minute window",
                "yes_sub_title": "Price to beat: $0.1681234",
                "no_sub_title": "Below $0.1681234",
                "rules_primary": "If the final average is at or above $0.1681234, YES resolves.",
                "rules_secondary": "Fallback rules apply on feed outage.",
                "early_close_condition": "Closes early if resolved prior to expiration.",
                "strike_type": "greater_or_equal",
                "functional_strike": "avg_60s >= 0.1681234",
                "floor_strike": 0.1681,
                "custom_strike": {
                    "round_digits": 7,
                    "benchmark": "CF_DOGEUSD_RTI"
                },
                "tick_size": 1,
                "price_level_structure": "linear_cent",
                "response_price_units": "usd_cent",
                "can_close_early": true,
                "settlement_timer_seconds": 300,
                "created_time": "2026-12-11T03:00:00Z",
                "open_time": "2026-12-11T03:00:00Z",
                "close_time": "2026-12-11T03:15:00Z",
                "expiration_time": "2026-12-11T03:20:00Z",
                "expected_expiration_time": "2026-12-11T03:16:00Z",
                "latest_expiration_time": "2026-12-18T03:15:00Z",
                "occurrence_datetime": "2026-12-11T03:15:00Z",
                "future_constituting_clause_2027": "preserved-losslessly",
                "status": "active",
                "yes_bid_dollars": "0.4800",
                "yes_ask_dollars": "0.5200",
                "volume_fp": "120.00",
                "open_interest_fp": "50.00",
                "updated_time": "2026-12-11T03:05:00Z"
            }]
        });

        let mut settled_market = open_market.clone();
        let obj = settled_market["markets"][0]
            .as_object_mut()
            .expect("market obj");
        obj.insert("status".to_owned(), serde_json::json!("finalized"));
        obj.insert("result".to_owned(), serde_json::json!("yes"));
        obj.insert(
            "settlement_value_dollars".to_owned(),
            serde_json::json!("1.0000"),
        );
        obj.insert(
            "settlement_ts".to_owned(),
            serde_json::json!("2026-12-11T03:16:02Z"),
        );
        obj.insert(
            "expiration_value".to_owned(),
            serde_json::json!("0.1682450"),
        );
        obj.insert("yes_bid_dollars".to_owned(), serde_json::json!("0.9900"));
        obj.insert("yes_ask_dollars".to_owned(), serde_json::json!("1.0000"));
        obj.insert("volume_fp".to_owned(), serde_json::json!("9999.00"));
        obj.insert("open_interest_fp".to_owned(), serde_json::json!("0.00"));
        obj.insert(
            "liquidity_dollars".to_owned(),
            serde_json::json!("12345.67"),
        );
        obj.insert(
            "updated_time".to_owned(),
            serde_json::json!("2026-12-11T03:16:05Z"),
        );

        let open_evs = declared_frame(
            "kalshi",
            "rest/markets",
            "",
            0,
            open_market.to_string().as_bytes(),
        )
        .expect("decode open market");
        let settled_evs = declared_frame(
            "kalshi",
            "rest/markets",
            "",
            0,
            settled_market.to_string().as_bytes(),
        )
        .expect("decode settled market");

        let open_decl = open_evs
            .iter()
            .find_map(|ev| {
                if let Event::ListingDeclared { params, .. } = ev {
                    Some(params)
                } else {
                    None
                }
            })
            .expect("open ListingDeclared");
        let settled_decl = settled_evs
            .iter()
            .find_map(|ev| {
                if let Event::ListingDeclared { params, .. } = ev {
                    Some(params)
                } else {
                    None
                }
            })
            .expect("settled ListingDeclared");

        // Adversarial non-leakage invariance control: mutating live quotes, volume, OI, status,
        // result, settlement_value_dollars, and expiration_value MUST leave ListingDeclared
        // constituting terms bit-identical!
        assert!(
            open_decl == settled_decl,
            "ListingDeclared params must be strictly invariant to live quotes/status/outcomes"
        );

        // Positive lossless constituting-term controls:
        let has_inline = |name: &[u8], expected: &str| {
            open_decl.iter().any(|p| {
                p.quantity.id().code() == name
                    && matches!(&p.value, ParamValue::Inline { text, .. } if text.bytes() == expected.as_bytes())
            })
        };
        assert!(has_inline(b"title", "Dogecoin price up in next 15 mins?"));
        assert!(has_inline(b"yes_sub_title", "Price to beat: $0.1681234"));
        assert!(has_inline(b"no_sub_title", "Below $0.1681234"));
        assert!(has_inline(
            b"early_close_condition",
            "Closes early if resolved prior to expiration."
        ));
        assert!(has_inline(b"functional_strike", "avg_60s >= 0.1681234"));
        assert!(has_inline(b"custom_strike.benchmark", "CF_DOGEUSD_RTI"));
        assert!(has_inline(
            b"future_constituting_clause_2027",
            "preserved-losslessly"
        ));
        assert!(open_decl.iter().any(|p| {
            p.quantity.id().code() == b"custom_strike.round_digits"
                && matches!(&p.value, ParamValue::Scalar { value } if *value == q("7"))
        }));
        assert!(open_decl.iter().any(|p| {
            p.quantity.id().code() == b"settlement_timer_seconds"
                && matches!(&p.value, ParamValue::Scalar { value } if *value == q("300"))
        }));
        assert!(open_decl.iter().any(|p| {
            p.quantity.id().code() == b"occurrence_datetime"
                && matches!(&p.value, ParamValue::Instant { .. })
        }));
        assert!(open_decl.iter().any(|p| {
            p.quantity.id().code() == b"expected_expiration_time"
                && matches!(&p.value, ParamValue::Instant { .. })
        }));

        // Numeric expiration_value attaches to Event::Determination.stated_underlying (exact Q + verbatim text).
        let num_det = settled_evs
            .iter()
            .find_map(|ev| {
                if let Event::Determination {
                    value,
                    preliminary,
                    stated_underlying,
                    ..
                } = ev
                {
                    Some((value, *preliminary, stated_underlying))
                } else {
                    None
                }
            })
            .expect("settled numeric Determination");
        assert!(*num_det.0 == q("1"));
        assert!(!num_det.1);
        assert!(
            *num_det.2
                == Some(StatedValue {
                    text: "0.1682450".to_owned(),
                    value: Some(q("0.168245")),
                })
        );

        // 2. Categorical non-numeric expiration_value (sports / team name): verbatim text kept,
        //    exact value = None (zero fabricated parse error or zero-default!).
        let sports_market = serde_json::json!({
            "markets": [{
                "ticker": "KXNCAAMBGAME-26MAR20DUKE-DUKE",
                "event_ticker": "KXNCAAMBGAME-26MAR20DUKE",
                "title": "Will Duke win?",
                "status": "finalized",
                "result": "yes",
                "settlement_value_dollars": "1.0000",
                "expiration_value": "Duke Blue Devils"
            }]
        });
        let sports_evs = declared_frame(
            "kalshi",
            "rest/markets",
            "",
            0,
            sports_market.to_string().as_bytes(),
        )
        .expect("decode categorical settled market");
        let cat_det = sports_evs
            .iter()
            .find_map(|ev| {
                if let Event::Determination {
                    stated_underlying, ..
                } = ev
                {
                    Some(stated_underlying)
                } else {
                    None
                }
            })
            .expect("categorical Determination");
        assert!(
            *cat_det
                == Some(StatedValue {
                    text: "Duke Blue Devils".to_owned(),
                    value: None,
                })
        );

        // 3. View finality + stated_underlying enrichment control:
        //    a final settlement arriving before `expiration_value` gets enriched without losing
        //    finality or falsely marking disputed, while a conflicting value still marks disputed.
        let mut view = view::Folded::default();
        let (listing, det_unit) = settled_evs
            .iter()
            .find_map(|ev| {
                if let Event::Determination { listing, unit, .. } = ev {
                    Some((listing.clone(), unit.clone()))
                } else {
                    None
                }
            })
            .expect("listing");
        let bare_final = Event::Determination {
            listing: listing.clone(),
            value: q("1"),
            unit: det_unit.clone(),
            basis: None,
            label: "yes".to_owned(),
            preliminary: false,
            stated_underlying: None,
        };
        let stamp = view::Stamp {
            wall_ns: 100,
            monotonic_ns: 100,
        };
        view.apply(1, stamp, &bare_final);
        for ev in &settled_evs {
            view.apply(2, stamp, ev);
        }
        let fix = view.payout_fix(&listing).expect("payout fix");
        assert!(!fix.preliminary);
        assert!(!fix.disputed);
        assert!(
            fix.stated_underlying
                == Some(StatedValue {
                    text: "0.1682450".to_owned(),
                    value: Some(q("0.168245")),
                })
        );

        // Conflicting final determination still marks disputed.
        let conflict = Event::Determination {
            listing: listing.clone(),
            value: q("0"),
            unit: det_unit,
            basis: None,
            label: "no".to_owned(),
            preliminary: false,
            stated_underlying: None,
        };
        view.apply(3, stamp, &conflict);
        assert!(view.payout_fix(&listing).expect("fix").disputed);
    }

    #[test]
    fn kalshi_push_market_emits_lifecycle_signal_for_null_payout_finalized_markets() {
        use view::LifecycleKind;

        // Real-shaped examples from Kalshi's settled tier (69 markets with null settlement_value_dollars):
        // INX-24OCT25-T6174.99 (result="no") and KXDOGE-25DEC0517-T0.2349999 (result="").
        let payload = serde_json::json!({
            "markets": [
                {
                    "ticker": "INX-24OCT25-T6174.99",
                    "event_ticker": "INX-24OCT25",
                    "title": "S&P 500 above 6174.99?",
                    "status": "finalized",
                    "result": "no",
                    "settlement_value_dollars": null,
                    "settlement_ts": "2024-10-25T20:15:00Z"
                },
                {
                    "ticker": "KXDOGE-25DEC0517-T0.2349999",
                    "event_ticker": "KXDOGE-25DEC0517",
                    "title": "Dogecoin above $0.2349999?",
                    "status": "finalized",
                    "result": "",
                    "settlement_value_dollars": null,
                    "settlement_ts": "2025-12-05T22:05:00Z"
                }
            ]
        });

        let evs = declared_frame(
            "kalshi",
            "rest/events_settled",
            "",
            0,
            payload.to_string().as_bytes(),
        )
        .expect("decode null-payout finalized markets");

        let mut view = view::Folded::default();
        let stamp = view::Stamp {
            wall_ns: 1_796_980_000_000_000_000,
            monotonic_ns: 1_000,
        };
        for (i, ev) in evs.iter().enumerate() {
            view.apply(u64::try_from(i).expect("idx"), stamp, ev);
        }

        // Neither emits a fabricated Determination when settlement_value_dollars is null,
        // while BOTH reach View as LifecycleKind::Finalized with exact result & settlement_ts!
        let inx = exact::name::Agreement::of(exact::name::Scoped::of(
            b"kalshi market",
            b"INX-24OCT25-T6174.99",
        ));
        let doge = exact::name::Agreement::of(exact::name::Scoped::of(
            b"kalshi market",
            b"KXDOGE-25DEC0517-T0.2349999",
        ));
        assert!(view.payout_fix(&inx).is_none());
        assert!(view.payout_fix(&doge).is_none());

        let inx_recs = view
            .lifecycle_signals()
            .get(&view::scoped_key(inx.id()))
            .expect("INX lifecycle");
        assert_eq!(inx_recs.len(), 1);
        assert_eq!(inx_recs[0].kind, LifecycleKind::Finalized);
        assert_eq!(inx_recs[0].detail, "no");
        assert!(inx_recs[0].effective_at.is_some());

        let doge_recs = view
            .lifecycle_signals()
            .get(&view::scoped_key(doge.id()))
            .expect("DOGE lifecycle");
        assert_eq!(doge_recs.len(), 1);
        assert_eq!(doge_recs[0].kind, LifecycleKind::Finalized);
        assert_eq!(doge_recs[0].detail, "");
        assert!(doge_recs[0].effective_at.is_some());
    }

    #[test]
    fn decodes_new_kalshi_predictions_and_margin_endpoints_and_manifest_provenance() {
        // 1. Validate both updated kalshi.json and new kalshi-margin.json load & verify provenance!
        let kalshi_json = std::fs::read(
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/sources/kalshi.json"),
        )
        .expect("read kalshi.json");
        let k_terms = terms::decode_venue_terms(&kalshi_json).expect("decode kalshi.json");
        assert!(!k_terms.is_empty());

        let margin_json = std::fs::read(
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/sources/kalshi-margin.json"),
        )
        .expect("read kalshi-margin.json");
        let m_terms = terms::decode_venue_terms(&margin_json).expect("decode kalshi-margin.json");
        assert!(m_terms.len() >= 3);

        // 2. MVE collections
        let mve_evs = declared_frame(
            "kalshi",
            "rest/mve_collections",
            "",
            0,
            br#"{"multivariate_contracts":[{"collection_ticker":"KXMVE-NFL-1","allowed_leg_misses":2,"title":"NFL SGP","associated_event_tickers":["KXNFLGAME-1","KXNFLTOTAL-1"],"is_unordered":true}]}"#,
        )
        .expect("mve_collections");
        assert_eq!(mve_evs.len(), 1);
        assert!(matches!(mve_evs[0], Event::AgreementTerms { .. }));

        // 3. Series & event fee changes
        let sfc = declared_frame(
            "kalshi",
            "rest/series_fee_changes",
            "",
            0,
            br#"{"series_fee_change_arr":[{"id":"fc-1","series_ticker":"KXB200WS","fee_type":"quadratic_with_maker_fees","fee_multiplier":1,"scheduled_ts":"2026-09-03T18:35:23Z"}]}"#,
        )
        .expect("series_fee_changes");
        assert_eq!(sfc.len(), 1);
        let efc = declared_frame(
            "kalshi",
            "rest/event_fee_changes",
            "",
            0,
            br#"{"cursor":"","event_fee_changes":[]}"#,
        )
        .expect("event_fee_changes");
        assert!(efc.is_empty());

        // 4. Milestones, structured_targets, weather index, incentive_schedules, dlp_programs
        let ms = declared_frame(
            "kalshi",
            "rest/milestones",
            "",
            0,
            br#"{"milestones":[{"id":"m1","type":"political_race","category":"Elections","title":"Test","primary_event_tickers":["EV-1"],"start_date":"2026-01-01T00:00:00Z"}]}"#,
        )
        .expect("milestones");
        assert_eq!(ms.len(), 1);
        let st = declared_frame(
            "kalshi",
            "rest/structured_targets",
            "",
            0,
            br#"{"structured_targets":[{"id":"st1","name":"Target 1","type":"person","details":{"country_code":"US"}}]}"#,
        )
        .expect("structured_targets");
        assert_eq!(st.len(), 1);
        let wx_pay = br#"{"city":"nyc","config_version":"nyc-v1","timeseries":[{"contributors":8,"status":"normal","t":1796935860000,"v":47.98}]}"#;
        let wx = declared_frame("kalshi", "rest/weather/nyc", "", 0, wx_pay).expect("weather");
        assert_eq!(wx.len(), 1);
        assert!(matches!(wx[0], Event::StreamTick { .. }));
        // Settlement-relevant weather StreamTicks fail closed to Permanent storage.
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi",
            "rest/weather/nyc",
            "",
            200,
            wx_pay
        ));
        let inc = declared_frame(
            "kalshi",
            "rest/incentive_schedules",
            "",
            0,
            br#"{"schedules":[{"event_ticker":"CONTROLS-2028","reward":1000000,"discount_factor_bps":5000,"ends":"2027-01-01T05:00:00Z"}]}"#,
        )
        .expect("incentive_schedules");
        assert_eq!(inc.len(), 1);
        let dlp = declared_frame(
            "kalshi",
            "rest/dlp_programs",
            "",
            0,
            br#"{"bidding_periods":[],"incentivized_series":[]}"#,
        )
        .expect("dlp_programs");
        assert!(dlp.is_empty());

        // 5. Kalshi Margin REST & JSON WS channels
        let mm = declared_frame(
            "kalshi-margin",
            "rest/margin_markets",
            "",
            1,
            br#"{"markets":[{"ticker":"KXAAPLPERP","title":"AAPL","asset_class":"Equities","underlying_ticker":"AAPL","contract_size":"0.020000","tick_size":"0.0001","minimum_quantity":"0.01","bid":"6.7805","bid_size_fp":"3276.00","ask":"6.7816","ask_size_fp":"3782.45","reference_price":{"price":"6.7800","ts_ms":1797022456000},"status":"active"}]}"#,
        )
        .expect("margin_markets");
        assert_eq!(mm.len(), 3); // ListingDeclared + Top snapshot + reference_mark
        let mrp = declared_frame(
            "kalshi-margin",
            "rest/margin_risk_parameters",
            "",
            0,
            br#"{"initial_margin_multiplier":{"KXAAPLPERP":1.3}}"#,
        )
        .expect("margin_risk_parameters");
        assert_eq!(mrp.len(), 1);
        let mfh = declared_frame(
            "kalshi-margin",
            "rest/margin_funding_historical",
            "",
            0,
            br#"{"funding_rates":[{"market_ticker":"KXBRENTFUTURE","funding_rate":-0.000347,"funding_time":"2026-12-11T19:30:00Z","mark_price":"0.8408"}]}"#,
        )
        .expect("margin_funding_historical");
        assert_eq!(mfh.len(), 2);
        let mes = declared_frame(
            "kalshi-margin",
            "rest/margin_exchange_status",
            "",
            0,
            br#"{"exchange_active":true,"trading_active":false}"#,
        )
        .expect("margin_exchange_status");
        assert!(matches!(
            &mes[0],
            Event::Maintenance { origin, active } if origin == "kalshi-margin" && *active
        ));
        let mws = declared_frame(
            "kalshi-margin",
            "ws/margin",
            "",
            2,
            br#"{"type":"market_lifecycle_v2","msg":{"market_ticker":"KXAAPLPERP","event_type":"halted"}}"#,
        )
        .expect("margin ws lifecycle");
        assert!(matches!(
            &mws[0],
            Event::LifecycleSignal {
                kind: view::LifecycleKind::Halted,
                ..
            }
        ));

        // Adversarial controls: malformed weather channel fails closed, WS error fails closed,
        // and the exact 713-byte real Ashburn tape frame (Seq 175 of ashburn_20261211T1912Z_sealed,
        // SHA-256 9daa0f7b7925e1e1f670c5da0113dcd54a8f06268d0a73821494cc0c9decbb1d) MUST decode
        // to ListingDeclared (permanent) AND stay on the permanent ledger (never rolling) so
        // ledger-only declaration planning is 100% complete!
        assert!(declared_frame("kalshi", "rest/weather/nyc", "", 0, b"{}").is_err());
        assert!(declared_frame(
            "kalshi-margin",
            "ws/margin",
            "",
            2,
            br#"{"type":"error","msg":{"code":11}}"#
        )
        .is_err());
        let seq175_real_frame = concat!(
            r#"{"type":"multivariate_market_lifecycle","sid":2,"seq":14,"msg":{"market_ticker":"KXMVECROSSCATEGORY-S2026K5APFCXCY5MQOCSX-JEMBR77ZZ","exchange_index":1,"open_ts":1797016334,"close_ts":1797364800,"additional_metadata":{"name":"","title":"no 1st Half: Both Teams To Score,yes Manchester City,yes Manchester United,yes Over 1.5 goals scored,yes Barcelona,no Tie,yes Real Madrid,no 1st Half: Both Teams To Score,yes Tie","yes_sub_title":"","no_sub_title":"","rules_primary":"","rules_secondary":"","can_close_early":false,"event_ticker":"KXMVECROSSCATEGORY-S2026K5APFCXCY5MQOCSX","expected_expiration_ts":0},"event_type":"created","price_level_structure":"center_deci_edge_centi_cent"},"sending_ts_ms":1797016334767}"#,
            "\n"
        )
        .as_bytes();
        assert_eq!(seq175_real_frame.len(), 713);
        let seq175_events =
            declared_frame("kalshi", "ws/v2", "", 1, seq175_real_frame).expect("seq 175 decode");
        assert!(seq175_events
            .iter()
            .any(|ev| matches!(ev, Event::ListingDeclared { .. }) && ev.is_permanent()));
        assert!(!frame_is_rolling_market_data(
            &declared().expect("checked-in declarations"),
            "kalshi",
            "ws/v2",
            "",
            1,
            seq175_real_frame,
        ));
    }

    #[test]
    fn kalshi_session_decoder_respects_use_yes_price_subscription_on_real_fixture() {
        let fixture_raw = include_bytes!(
            "../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
        );
        let wrap: serde_json::Value =
            serde_json::from_slice(fixture_raw).expect("valid kalshi fixture json");
        let payload =
            serde_json::to_vec(wrap.get("payload").expect("payload")).expect("payload bytes");

        // 1. With outbound subscribe setting `use_yes_price: true` on stream 7, NO levels
        //    [0.9990 .. 0.3300] are already in YES-price space => best YES bid = 0.32, best ask = 0.33!
        let mut sess = SessionDecoder::with_codecs(declared().expect("checked-in declarations"));
        sess.observe_outbound(
            "kalshi",
            "ws/v2",
            7,
            br#"{"id":1,"cmd":"subscribe","params":{"channels":["orderbook_delta"],"market_tickers":["KXBTC15M-26DEC071715-15"],"use_yes_price":true}}"#,
        );
        let evs = sess
            .decode_inbound("kalshi", "ws/v2", "", 7, &payload)
            .expect("decode yes-price snapshot");
        let [Event::BookSnapshot { bids, asks, .. }] = evs.as_slice() else {
            panic!("expected BookSnapshot");
        };
        assert!(bids.iter().any(|l| l.price == q("0.32")));
        assert!(asks.iter().any(|l| l.price == q("0.33")));
        assert!(
            !asks.iter().any(|l| l.price == q("0.001")),
            "use_yes_price=true must NOT invert 0.999 into a bogus 0.001 ask"
        );

        // 2. Default stream (no `use_yes_price: true`) preserves Kalshi's published NO-price
        //    inversion (`1 - no_px`) on a separate stream_id 8!
        let evs_default = sess
            .decode_inbound("kalshi", "ws/v2", "", 8, &payload)
            .expect("decode default no-price snapshot");
        let [Event::BookSnapshot {
            asks: default_asks, ..
        }] = evs_default.as_slice()
        else {
            panic!("expected default BookSnapshot");
        };
        assert!(default_asks.iter().any(|l| l.price == q("0.001")));
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_record!(SessionDecoder { codecs, tws_v228, kalshi_use_yes_price, kalshi_books, kalshi_removed, declarations_before });
