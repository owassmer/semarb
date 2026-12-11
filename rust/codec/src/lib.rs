//! Typed venue and primary-source wire decoders emitting canonical [`view::Event`]s.
//!
//! Every channel is matched whole by `(origin, channel)` with zero prefix or regex proxies, zero
//! floating-point parsing (`serde_json/arbitrary_precision`), and zero silent numeric defaults.

pub mod accounting;
pub mod coinbase;
pub mod gzip;
pub mod ibkr;
pub mod ibkr_flex;
mod issuer;
pub mod kalshi;
pub mod kalshi_sbe;
pub mod liquidity;
#[cfg(feature = "test-fixtures")]
mod loopback_fixture;
pub mod num;
pub mod order_wire;
pub mod pmus;
pub mod provenance;
pub mod sources;
pub mod terms;

use std::fmt;

use view::Event;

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

/// Decode one inbound wire frame from `(origin, channel, account, stream_id)` into canonical
/// domain events.
pub fn decode_frame(
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    if origin == provenance::DOCUMENT_ORIGIN {
        if channel.is_empty() {
            return Err(DecodeError::new(
                origin,
                channel,
                "missing archived document identity",
            ));
        }
        return Ok(vec![
            view::RetainedSourceDocument::from_bytes(
                exact::name::Source::of(exact::name::Scoped::of(
                    origin.as_bytes(),
                    channel.as_bytes(),
                )),
                payload.to_vec(),
            )
            .into_event(),
        ]);
    }
    if channel == "venue/terms" {
        return terms::decode_venue_terms(payload);
    }
    if channel == "http/governing_root" {
        return sources::decode_governing_root_summary(origin, channel, payload);
    }
    if origin == "capture" && channel == "runtime/streams" {
        return Ok(Vec::new());
    }
    let mut events = match origin {
        #[cfg(feature = "test-fixtures")]
        "loopback-test-issuer" => loopback_fixture::decode(channel, payload),
        "kalshi" => kalshi::decode(channel, account, stream_id, payload).map(|mut events| {
            kalshi::record_fill_positions(&mut events);
            events
        }),
        "polymarket-us" => pmus::decode(channel, account, stream_id, payload),
        "coinbase" => coinbase::decode(channel, account, stream_id, payload),
        "ibkr" => ibkr::decode(channel, account, payload),
        "cloudflare_ntp" | "nws" | "bls" | "sec_edgar" | "issuer" | "issuer_document" => {
            sources::decode(origin, channel, payload)
        }
        other => Err(DecodeError::new(
            other,
            channel,
            format!("unrecognized origin {other:?}"),
        )),
    }?;
    if events.iter().any(|event| {
        matches!(
            event,
            Event::BalanceAttested { .. }
                | Event::OrderState { .. }
                | Event::Determination { .. }
                | Event::AccountEvidence {
                    fact: view::AccountFact::PostingInputs { .. }
                        | view::AccountFact::BalanceComponent { .. }
                        | view::AccountFact::BalanceComponentInventory { .. }
                        | view::AccountFact::ValueAttestation { .. }
                        | view::AccountFact::NativeAccountScope { .. }
                        | view::AccountFact::CustodyMovement { .. }
                        | view::AccountFact::ExecutionFeeAssessment { .. }
                        | view::AccountFact::FeePostingInputs { .. }
                        | view::AccountFact::QuotedTrade { .. }
                        | view::AccountFact::MarketPositionStatement { .. }
                        | view::AccountFact::QuoteOrderCommitment { .. }
                        | view::AccountFact::QuoteExecution { .. }
                        | view::AccountFact::OrderCashLeg { .. }
                        | view::AccountFact::WalletTradePosting { .. },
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
    Ok(events)
}

/// Unified stateful protocol session decoder for all origins and channels.
///
/// Encapsulates protocol-level handle-to-instrument bindings (`req_id`, `sid`, FIX `MDReqID`, etc.)
/// and positional orderbook state strictly inside `codec` so `intake::Fold` and `view::View` remain
/// 100% venue-agnostic and bit-identical between live capture and cold tape replay.
#[derive(Default)]
pub struct SessionDecoder {
    tws_v228: ibkr::IbkrSessionFold,
}

impl SessionDecoder {
    pub fn new() -> Self {
        Self::default()
    }

    /// Observe any outbound (`Direction::Out`) wire frame to update protocol session bindings
    /// (e.g., request-scoped `req_id -> contract` subscriptions).
    pub fn observe_outbound(
        &mut self,
        _origin: &str,
        channel: &str,
        stream_id: u64,
        payload: &[u8],
    ) {
        if channel == "tws/v228" {
            self.tws_v228.on_outbound(stream_id, payload);
        }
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
        if channel == "tws/v228" {
            let mut events = self
                .tws_v228
                .decode_inbound(channel, account, stream_id, payload)?;
            accounting::retain_native_sources(origin, channel, account, payload, &mut events);
            return Ok(events);
        }
        decode_frame(origin, channel, account, stream_id, payload)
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
    // Pure transient public REST snapshots (open RFQ snapshots, active incentive snapshots)
    // carry zero permanent accounting state when their decoded events are all non-permanent.
    if matches!(channel, "rest/rfqs" | "rest/incentives") {
        return match decode_frame(origin, channel, account, 0, payload) {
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
    match decode_frame(origin, channel, account, 0, payload) {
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
    // Kalshi top-level `"type":"..."` messages.
    if let Some(ty) = scan_json_str_field(payload, b"type") {
        if ty == b"multivariate_market_lifecycle" {
            // High-rate ephemeral synthetic MVE combo chatter (`created` / `close_date_updated`)
            // flows to rolling storage (still 100% recorded & pinnable on demand), while every
            // actual determination or settlement stays on the permanent ledger.
            if bytes_contain(payload, b"\"determined\"")
                || bytes_contain(payload, b"\"settled\"")
                || bytes_contain(payload, b"\"determination_ts\"")
                || bytes_contain(payload, b"\"settlement_value\"")
            {
                return Some(false);
            }
            return Some(true);
        }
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
            | b"cover_market_lifecycle"
            | b"event_lifecycle"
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
            || bytes_contain(payload, b"MARKET_STATE_EXPIRED")
            || bytes_contain(payload, b"MARKET_STATE_TERMINATED")
        {
            return Some(false);
        }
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

    fn retained_payload(
        events: &[Event],
        origin: &str,
        channel: &str,
        account: &str,
        payload: &[u8],
    ) -> exact::schema::SourceVersion {
        let document = accounting::native_document(origin, channel, account, payload);
        let source = document.version().clone();
        let expected = document.into_event();
        assert_eq!(events.iter().filter(|event| **event == expected).count(), 1);
        source
    }

    fn original_order_states<'a>(
        events: &'a [Event],
        origin: &str,
        channel: &str,
        account: &str,
        payload: &[u8],
    ) -> Vec<&'a Event> {
        let source = retained_payload(events, origin, channel, account, payload);
        let states: Vec<_> = events
            .iter()
            .filter(|event| matches!(event, Event::OrderState { .. }))
            .collect();
        for state in &states {
            let Event::OrderState {
                order_id,
                client_order_id,
                terminal,
                filled,
                ..
            } = state
            else {
                unreachable!("selected native order state");
            };
            assert_eq!(
                events
                    .iter()
                    .filter(|event| matches!(event,
                Event::AccountEvidence {
                    origin: stated_origin, account: stated_account,
                    fact: view::AccountFact::OrderStatement {
                        order_id: stated_order, client_order_id: stated_client,
                        terminal: stated_terminal, executed_quantity, source: stated_source,
                    }, ..
                } if stated_origin == origin && stated_account == account
                    && stated_order == order_id && stated_client == client_order_id
                    && stated_terminal == terminal
                    && *executed_quantity == filled.as_ref().map(|quantity| quantity.amount.clone())
                    && *stated_source == source))
                    .count(),
                1
            );
        }
        assert_eq!(
            events.len(),
            states.len() * 2 + 1,
            "one original order, one source-bound statement per row, and the original body"
        );
        states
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
        let evs = decode_frame("kalshi", "ws/v2", "", 1, ev_frame).expect("event_lifecycle");
        assert!(matches!(evs.as_slice(), [Event::AgreementTerms { .. }]));

        // milestone_updated with real measured score emits StreamTick with true score (never ts!),
        // and pure status milestone emits LifecycleSignal.
        let ms_score_frame = br#"{"type":"milestone_updated","sid":5,"seq":11,"msg":{"milestone_id":"m-1","last_updated_ts_us":1796140552100001,"milestone":{"category":"Sports","details":{"home_score":24}}}}"#;
        let ms_score =
            decode_frame("kalshi", "ws/v2", "", 1, ms_score_frame).expect("milestone score");
        assert!(matches!(
            ms_score.as_slice(),
            [Event::StreamTick { stream_label, value, valid_at: Some(_), .. }]
            if stream_label == "Sports" && *value == q("24")
        ));
        let ms_frame = br#"{"type":"milestone_updated","sid":5,"seq":12,"msg":{"milestone_id":"m-2","last_updated_ts_us":1796140552100001,"milestone":{"category":"Sports"}}}"#;
        let ms = decode_frame("kalshi", "ws/v2", "", 1, ms_frame).expect("milestone_updated");
        assert!(matches!(
            ms.as_slice(),
            [Event::LifecycleSignal { detail, effective_at: Some(_), .. }] if detail == "Sports"
        ));

        // market_lifecycle_v2 determined -> preliminary Determination using settlement_value
        let det_frame = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"determined","market_ticker":"KXBTC-1","result":"yes","settlement_value":"1.0000"}}"#;
        let det = decode_frame("kalshi", "ws/v2", "", 1, det_frame).expect("determined");
        retained_payload(&det, "kalshi", "ws/v2", "", det_frame);
        assert!(matches!(
            det.as_slice(),
            [Event::Determination { preliminary: true, value, .. }, Event::SourceServed { .. }]
                if *value == q("1.0000")
        ));

        // market_lifecycle_v2 settled -> SettlementFinalized
        let set_frame = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"settled","market_ticker":"KXBTC-1","settled_ts":1796155200}}"#;
        let set = decode_frame("kalshi", "ws/v2", "", 1, set_frame).expect("settled");
        assert!(matches!(
            set.as_slice(),
            [Event::SettlementFinalized { .. }]
        ));

        // cfbenchmarks_value uses value_usd and source_ts_ms -> orthogonal StreamTick
        let cfb_frame = br#"{"type":"cfbenchmarks_value","msg":{"index_id":"BRTI","value_usd":"94123.45","source_ts_ms":1796155200500}}"#;
        let cfb = decode_frame("kalshi", "ws/v2", "", 1, cfb_frame).expect("cfb");
        assert!(matches!(
            cfb.as_slice(),
            [Event::StreamTick { value, valid_at: Some(_), .. }] if *value == q("94123.45")
        ));

        // WS error frame must fail explicitly rather than silently dropping
        let err_frame = br#"{"type":"error","msg":{"code":6,"msg":"Already subscribed"}}"#;
        assert!(decode_frame("kalshi", "ws/v2", "", 1, err_frame).is_err());
    }

    #[test]
    fn kalshi_orders_respect_action_and_side_and_pmus_short_side_inverts() {
        // Kalshi buy NO == sell YES outcome (NO price 0.40); sell NO == buy YES outcome (YES price 0.60)
        let k_orders = br#"{"orders":[
            {"order_id":"o1","ticker":"KX-1","action":"buy","side":"no","yes_price_dollars":"0.60","no_price_dollars":"0.40","initial_count_fp":"5","fill_count_fp":"0","status":"resting"},
            {"order_id":"o2","ticker":"KX-1","action":"sell","side":"no","yes_price_dollars":"0.60","no_price_dollars":"0.40","initial_count_fp":"5","fill_count_fp":"2","status":"executed"}
        ]}"#;
        let evs = decode_frame("kalshi", "rest/orders", "k", 0, k_orders).expect("kalshi orders");
        let states = original_order_states(&evs, "kalshi", "rest/orders", "k", k_orders);
        assert_eq!(states.len(), 2);
        assert!(matches!(
            states[0],
            Event::OrderState { side: Side::Sell, limit, filled: Some(f), terminal: false, .. }
            if *limit == q("0.40") && f.amount == Q::zero()
        ));
        assert!(matches!(
            states[1],
            Event::OrderState { side: Side::Buy, limit, filled: Some(f), terminal: true, .. }
            if *limit == q("0.60") && f.amount == q("2")
        ));

        // PMUS BUY_SHORT == Side::Sell, SELL_SHORT == Side::Buy, and WS error fails loudly
        let pmus_orders = br#"{"orders":[
            {"id":"p1","marketSlug":"slug-1","intent":"ORDER_INTENT_BUY_SHORT","price":{"value":"0.35"},"quantity":"10","state":"ORDER_STATE_NEW"},
            {"id":"p2","marketSlug":"slug-1","intent":"ORDER_INTENT_SELL_SHORT","price":{"value":"0.40"},"quantity":"10","cumQuantity":"10","state":"ORDER_STATE_FILLED"}
        ]}"#;
        let pevs =
            decode_frame("polymarket-us", "rest/orders", "p", 0, pmus_orders).expect("pmus orders");
        let states = original_order_states(&pevs, "polymarket-us", "rest/orders", "p", pmus_orders);
        assert_eq!(states.len(), 2);
        assert!(matches!(
            states[0],
            Event::OrderState {
                side: Side::Sell,
                filled: None,
                terminal: false,
                ..
            }
        ));
        assert!(matches!(
            states[1],
            Event::OrderState { side: Side::Buy, filled: Some(f), terminal: true, .. }
            if f.amount == q("10")
        ));

        let pmus_trade = br#"{"trade":{"marketSlug":"slug-1","price":{"value":"0.52"},"quantity":"4","tradeId":"t1","side":"ORDER_SIDE_BUY"}}"#;
        let tevs = decode_frame("polymarket-us", "ws/markets", "", 2, pmus_trade).expect("trade");
        assert!(matches!(
            tevs.as_slice(),
            [Event::TradePrint { side: Some(Side::Buy), price, qty, .. }]
            if *price == q("0.52") && *qty == q("4")
        ));

        let pmus_err = br#"{"error":{"code":400,"message":"bad request"}}"#;
        assert!(decode_frame("polymarket-us", "ws/markets", "", 2, pmus_err).is_err());
    }

    #[test]
    fn coinbase_l2_batch_and_size_in_quote_and_ibkr_cancel_summary_work() {
        let l2 = br#"{"channel":"l2_data","sequence_num":42,"events":[{"type":"update","product_id":"BTC-USD","updates":[
            {"side":"bid","price_level":"94000.00","new_quantity":"1.25"},
            {"side":"offer","price_level":"94001.00","new_quantity":"0"}
        ]}]}"#;
        let evs = decode_frame("coinbase", "ws/advanced", "", 9, l2).expect("coinbase l2");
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

        // A quote-sized fill preserves the native quote budget and displayed price. The rounded
        // price is not an issuer statement of base quantity; the commission posts exactly once.
        let fills = br#"{"fills":[{"trade_id":"t9","order_id":"o9","product_id":"BTC-USD","side":"BUY","price":"100000.00","size":"50.00","size_in_quote":true,"commission":"0.25","trade_time":"2026-12-09T20:00:00Z"}]}"#;
        let fevs = decode_frame("coinbase", "rest/fills", "cb", 0, fills).expect("cb fills");
        let source = retained_payload(&fevs, "coinbase", "rest/fills", "cb", fills);
        let [
            Event::AccountEvidence {
                fact: view::AccountFact::QuoteExecution { execution },
                ..
            },
            Event::AccountEvidence {
                fact: view::AccountFact::OrderCashLeg { leg },
                ..
            },
            Event::CashPosting {
                amount, posting_id, ..
            },
            Event::SourceServed { .. },
            Event::AccountEvidence {
                fact:
                    view::AccountFact::OccurrenceSource {
                        occurrence_id: execution_id,
                        record_id: execution_record,
                        source: execution_source,
                    },
                ..
            },
            Event::AccountEvidence {
                fact:
                    view::AccountFact::OccurrenceSource {
                        occurrence_id: leg_id,
                        record_id: leg_record,
                        source: leg_source,
                    },
                ..
            },
        ] = fevs.as_slice()
        else {
            panic!("complete native quote execution and commission evidence");
        };
        assert_eq!(execution.record_id, "t9");
        assert_eq!(execution.order_id, "o9");
        assert!(execution.price == q("100000.00") && execution.quote_size == q("50.00"));
        assert_eq!(leg.record_id, execution.record_id);
        assert_eq!(leg.order_id, execution.order_id);
        assert!(matches!(leg.kind, view::OrderCashLegKind::Commission));
        assert!(amount == &q("-0.25") && posting_id == "cb_fee:t9");
        assert_eq!(*execution_id, execution.occurrence_id);
        assert_eq!(*leg_id, leg.occurrence_id);
        assert!(execution_record == &execution.record_id && leg_record == &leg.record_id);
        assert!(execution_source == &source && leg_source == &source);

        // Coinbase ticker emits Top extent with real bid/ask sizes
        let ticker = br#"{"channel":"ticker","sequence_num":43,"events":[{"type":"update","tickers":[{"product_id":"BTC-USD","best_bid":"94000","best_bid_quantity":"0.5","best_ask":"94001","best_ask_quantity":"0.75"}]}]}"#;
        let tevs = decode_frame("coinbase", "ws/advanced", "", 9, ticker).expect("cb ticker");
        assert!(matches!(
            tevs.as_slice(),
            [Event::BookSnapshot { extent: BookExtent::Top, bids, asks, .. }]
            if bids[0].qty == q("0.5") && asks[0].qty == q("0.75")
        ));

        // IBKR CancelAccountSummary encodes msg_id 263 + field 1 varint req_id
        let cancel = ibkr::encode_cancel_account_summary(7);
        assert_eq!(cancel, vec![0, 0, 1, 7, 0x08, 7]);
        assert!(decode_frame("ibkr", "tws/v228", "U1", 0, &[0, 0, 3, 231]).is_err());

        // NTP rejects stratum 0 / invalid mode and accepts valid Mode=4 Stratum=3
        let mut bad_ntp = [0u8; 48];
        assert!(decode_frame("cloudflare_ntp", "udp/123", "", 0, &bad_ntp).is_err());
        bad_ntp[0] = 0x24; // LI=0, VN=4, Mode=4 (Server)
        bad_ntp[1] = 3; // Stratum 3
        let secs: u32 = 2_208_988_800 + 1_796_000_000;
        bad_ntp[40..44].copy_from_slice(&secs.to_be_bytes());
        bad_ntp[44..48].copy_from_slice(&0x8000_0000u32.to_be_bytes()); // +0.5s
        let ntp = decode_frame("cloudflare_ntp", "udp/123", "", 0, &bad_ntp).expect("valid ntp");
        assert!(matches!(ntp.as_slice(), [Event::ClockReading { .. }]));

        // Live PMUS WS trade frame carries `quantity` as a `{value, currency}` object and `taker.side`
        let pmus_tr = br#"{"requestId":"tr-sub-1","subscriptionType":"SUBSCRIPTION_TYPE_TRADE","trade":{"marketSlug":"tec-mls-winner-2026-11-07-stl","price":{"value":"0.1000","currency":"USD"},"quantity":{"value":"5.0000","currency":"USD"},"tradeTime":"2026-12-10T01:06:44.450587083Z","maker":{"side":"ORDER_SIDE_BUY"},"taker":{"side":"ORDER_SIDE_SELL"},"id":"E7S9RMRG7688","state":"TRADE_STATE_NEW"}}"#;
        let pmus_ev =
            decode_frame("polymarket-us", "ws/markets", "", 1, pmus_tr).expect("pmus ws trade");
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
            "kalshi", "ws/v2", "", 1, k_delta
        ));
        let cb_l2 = br#"{"channel":"l2_data","sequence_num":42,"events":[{"type":"update","product_id":"BTC-USD","updates":[{"side":"bid","price_level":"94000.00","new_quantity":"1.25"}]}]}"#;
        assert!(frame_is_rolling_market_data(
            "coinbase",
            "ws/advanced",
            "",
            1,
            cb_l2
        ));
        let pmus_tr = br#"{"requestId":"tr-sub-1","subscriptionType":"SUBSCRIPTION_TYPE_TRADE","trade":{"marketSlug":"tec-mls-winner-2026-11-07-stl","price":{"value":"0.1000","currency":"USD"},"quantity":{"value":"5.0000","currency":"USD"},"tradeTime":"2026-12-10T01:06:44.450587083Z","maker":{"side":"ORDER_SIDE_BUY"},"taker":{"side":"ORDER_SIDE_SELL"},"id":"E7S9RMRG7688","state":"TRADE_STATE_NEW"}}"#;
        assert!(frame_is_rolling_market_data(
            "polymarket-us",
            "ws/markets",
            "",
            1,
            pmus_tr
        ));

        // Permanent domain events arriving on the SAME WS channel -> MUST stay permanent!
        let k_lifecycle = br#"{"type":"market_lifecycle_v2","msg":{"event_type":"determined","market_ticker":"KXBTC-1","result":"yes","settlement_value":"1.0000"}}"#;
        assert!(!frame_is_rolling_market_data(
            "kalshi",
            "ws/v2",
            "",
            1,
            k_lifecycle
        ));
        let k_cfb = br#"{"type":"cfbenchmarks_value","msg":{"index_id":"BRTI","value_usd":"94123.45","source_ts_ms":1796155200500}}"#;
        assert!(!frame_is_rolling_market_data(
            "kalshi", "ws/v2", "", 1, k_cfb
        ));
        let k_ev = br#"{"type":"event_lifecycle","sid":5,"seq":8,"msg":{"event_ticker":"KXQUICK-26DEC09","series_ticker":"KXQUICK","collateral_return_type":"MECNET"}}"#;
        assert!(!frame_is_rolling_market_data(
            "kalshi", "ws/v2", "", 1, k_ev
        ));
        // Error / unrecognized WS frames -> fail-closed Permanent!
        let k_err = br#"{"type":"error","msg":{"code":6,"msg":"Already subscribed"}}"#;
        assert!(!frame_is_rolling_market_data(
            "kalshi", "ws/v2", "", 1, k_err
        ));
        // REST / account / series / IBKR / NTP / history-complete -> ALWAYS Permanent!
        assert!(!frame_is_rolling_market_data(
            "kalshi",
            "rest/series",
            "",
            200,
            b"{}"
        ));
        assert!(!frame_is_rolling_market_data(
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
        let evs = decode_frame("kalshi", "rest/incentives", "", 0, k_inc).expect("k incentives");
        assert_eq!(evs.len(), 1);

        let k_pos = br#"{"market_positions":[{"ticker":"KX-1","position_fp":"12.5","market_exposure_dollars":"5.00","realized_pnl_dollars":"1.25"}]}"#;
        let evs = decode_frame("kalshi", "rest/positions", "k", 0, k_pos).expect("k positions");
        assert!(matches!(
            evs.as_slice(),
            [Event::PositionAttested { qty, .. }] if *qty == q("12.5")
        ));

        let k_cut = br#"{"market_settled_ts":"2026-12-01T00:00:00Z","trades_created_ts":"2026-12-01T00:00:00Z"}"#;
        assert_eq!(
            decode_frame("kalshi", "rest/historical_cutoff", "k", 0, k_cut)
                .expect("cutoff")
                .len(),
            1
        );

        // Native components are scoped by both subaccount and exchange. They are not two
        // independent attestations of the aggregate account balance.
        let k_sub = br#"{"subaccount_balances":[{"subaccount_number":0,"exchange_index":0,"balance":"22.6911"},{"subaccount_number":1,"exchange_index":3,"balance":"5.0000"}]}"#;
        let evs = decode_frame("kalshi", "rest/subaccount_balances", "k", 0, k_sub).expect("sub");
        let source = retained_payload(&evs, "kalshi", "rest/subaccount_balances", "k", k_sub);
        let components: Vec<_> = evs
            .iter()
            .filter_map(|event| {
                if let Event::AccountEvidence {
                    origin,
                    account,
                    fact: view::AccountFact::BalanceComponent { component },
                    ..
                } = event
                {
                    assert_eq!(origin, "kalshi");
                    assert_eq!(account, "k");
                    Some(component.as_ref())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(components.len(), 2);
        for (component, subaccount, exchange, amount) in [
            (components[0], "k/0", "0", q("22.6911")),
            (components[1], "k/1", "3", q("5.0000")),
        ] {
            assert_eq!(
                component
                    .subaccount
                    .as_ref()
                    .expect("original subaccount")
                    .id()
                    .code(),
                subaccount.as_bytes()
            );
            assert_eq!(component.exchange.id().code(), exchange.as_bytes());
            assert!(component.amount == amount);
            assert_eq!(
                evs.iter()
                    .filter(|event| matches!(event,
                Event::AccountEvidence { fact: view::AccountFact::OccurrenceSource {
                    occurrence_id, record_id, source: stated_source,
                }, .. } if *occurrence_id == component.occurrence_id
                    && record_id == &component.record_id && *stated_source == source))
                    .count(),
                1
            );
        }
        let inventories: Vec<_> = evs
            .iter()
            .filter_map(|event| {
                if let Event::AccountEvidence {
                    fact: view::AccountFact::BalanceComponentInventory { inventory },
                    ..
                } = event
                {
                    Some(inventory)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(inventories.len(), 1);
        assert_eq!(
            inventories[0].members,
            components
                .iter()
                .map(|component| component.occurrence_id)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event,
            Event::AccountEvidence { fact: view::AccountFact::OccurrenceSource {
                occurrence_id, record_id, source: stated_source,
            }, .. } if *occurrence_id == inventories[0].occurrence_id
                && record_id == &inventories[0].record_id && *stated_source == source))
                .count(),
            1
        );
        assert_eq!(
            evs.len(),
            7,
            "two components, one inventory, their three bindings and original body"
        );
        assert!(
            !evs.iter()
                .any(|event| matches!(event, Event::BalanceAttested { .. }))
        );
        let missing_exchange =
            br#"{"subaccount_balances":[{"subaccount_number":0,"balance":"22.6911"}]}"#;
        assert!(
            decode_frame(
                "kalshi",
                "rest/subaccount_balances",
                "k",
                0,
                missing_exchange
            )
            .is_err()
        );

        let k_lim = br#"{"read_limit":20,"write_limit":10}"#;
        assert_eq!(
            decode_frame("kalshi", "rest/account_limits", "k", 0, k_lim)
                .expect("limits")
                .len(),
            1
        );

        let k_rfq = br#"{"type":"rfq_created","msg":{"id":"rfq-1","market_ticker":"KX-1","contracts_fp":"50","target_cost_dollars":"25.00"}}"#;
        assert!(frame_is_rolling_market_data(
            "kalshi", "ws/v2", "k", 1, k_rfq
        ));
        let k_qexec = br#"{"type":"quote_executed","msg":{"quote_id":"q-1","rfq_id":"rfq-1","market_ticker":"KX-1"}}"#;
        assert!(!frame_is_rolling_market_data(
            "kalshi", "ws/v2", "k", 1, k_qexec
        ));
        let k_pyth = br#"{"type":"pyth_value","msg":{"underlying_ticker":"BTC","value_usd":"95000.50","source_ts_ms":1796155200500}}"#;
        assert!(!frame_is_rolling_market_data(
            "kalshi", "ws/v2", "k", 1, k_pyth
        ));

        // PMUS: private WS (rfqCreated rolling vs orderSubscriptionUpdate & positionSubscription permanent)
        let p_rfq = br#"{"rfqEvent":{"rfqCreated":{"rfq":{"id":"r1","symbol":"slug-1","qtyDecimal":"10"}}}}"#;
        assert!(frame_is_rolling_market_data(
            "polymarket-us",
            "ws/private",
            "p",
            1,
            p_rfq
        ));
        let p_pos = br#"{"positionSubscription":{"marketSlug":"slug-1","afterPosition":{"netPositionDecimal":"5.50","cost":{"value":"2.75"}}}}"#;
        assert!(!frame_is_rolling_market_data(
            "polymarket-us",
            "ws/private",
            "p",
            1,
            p_pos
        ));
        let evs = decode_frame("polymarket-us", "ws/private", "p", 1, p_pos).expect("p pos");
        assert!(matches!(
            evs.as_slice(),
            [Event::PositionAttested { qty, .. }] if *qty == q("5.50")
        ));
        let p_halt = br#"{"marketData":{"marketSlug":"slug-1","bids":[],"offers":[],"state":"MARKET_STATE_HALTED"}}"#;
        assert!(!frame_is_rolling_market_data(
            "polymarket-us",
            "ws/markets",
            "p",
            1,
            p_halt
        ));
        let evs = decode_frame("polymarket-us", "ws/markets", "p", 1, p_halt).expect("p halt");
        assert_eq!(evs.len(), 2);

        // Coinbase: cfm_positions, cfm_margin_window HTTP 403, ws/advanced market_trades, ws/user
        let cb_pos = br#"{"positions":[{"product_id":"BIP-20DEC30-CDE","side":"SHORT","number_of_contracts":"2","avg_entry_price":"95000","unrealized_pnl":"-12.50"}]}"#;
        let evs = decode_frame("coinbase", "rest/cfm_positions", "cb", 0, cb_pos).expect("cb pos");
        assert!(matches!(
            evs.as_slice(),
            [Event::PositionAttested { account, qty, realized_pnl: None,
                unrealized_pnl: Some(pnl), .. }]
                if account == "cb:fcm" && *qty == q("-2") && *pnl == q("-12.50")
        ));
        let cb_403 =
            br#"{"error":"PERMISSION_DENIED","code":7,"message":"unspecified margin profile"}"#;
        assert_eq!(
            decode_frame("coinbase", "rest/cfm_margin_window", "cb", 0, cb_403)
                .expect("cb 403")
                .len(),
            1
        );
        let cb_tr = br#"{"channel":"market_trades","sequence_num":7,"events":[{"type":"update","trades":[{"trade_id":"t1","product_id":"BIP-20DEC30-CDE","price":"95000","size":"1","side":"BUY"}]}]}"#;
        assert!(frame_is_rolling_market_data(
            "coinbase",
            "ws/advanced",
            "cb",
            1,
            cb_tr
        ));
        let cb_ufcm = br#"{"channel":"futures_balance_summary","events":[{"fcm_balance_summary":{"total_usd_balance":"100.00","futures_buying_power":"80.00"}}]}"#;
        let evs = decode_frame("coinbase", "ws/user", "cb", 1, cb_ufcm).expect("cb user fcm");
        assert!(evs.iter().any(|event| matches!(event,
            Event::BalanceAttested { account, total_cash: Some(total), available: Some(available), .. }
                if account == "cb:fcm" && *total == q("100.00") && *available == q("80.00")
        )));
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::BalanceAttested { .. }))
                .count(),
            1
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::SourceServed { .. }))
                .count(),
            1
        );
        assert_eq!(
            evs.iter()
                .filter(|event| matches!(event, Event::AccountEvidence { .. }))
                .count(),
            1
        );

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
        let evs = decode_frame("kalshi", "ws/v2", "k", 1, cfb_live).expect("cfb live");
        assert!(matches!(
            evs.as_slice(),
            [Event::StreamTick { stream_label, value, .. }]
                if stream_label == "NEARUSD_RTI" && *value == q("2.6253")
        ));
        assert!(
            !frame_is_rolling_market_data("kalshi", "ws/v2", "k", 1, cfb_live),
            "CF Benchmarks benchmark ticks must remain permanent payout-relevant observations"
        );

        let cfb_bad = br#"{"type":"cfbenchmarks_value","sid":2,"msg":{"data":"{broken"}}"#;
        assert!(
            decode_frame("kalshi", "ws/v2", "k", 1, cfb_bad).is_err(),
            "malformed stringified data JSON must fail explicitly"
        );

        let empty_groups = br#"{}"#;
        assert!(
            decode_frame("kalshi", "rest/order_groups", "k", 0, empty_groups)
                .expect("empty order_groups")
                .is_empty()
        );

        let limits = br#"{"grants":[],"read":{"bucket_capacity":600,"refill_rate":200},"usage_tier":"basic","write":{"bucket_capacity":100,"refill_rate":100}}"#;
        let limit_evs =
            decode_frame("kalshi", "rest/account_limits", "k", 0, limits).expect("live limits");
        assert!(matches!(
            limit_evs.as_slice(),
            [Event::AgreementTerms { params, .. }] if params.len() >= 4
        ));
    }

    #[test]
    fn kalshi_push_market_lossless_constituting_terms_stated_underlying_and_non_leakage_invariance()
    {
        use exact::schema::ParamValue;
        use view::{StatedValue, View};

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

        let open_evs = decode_frame(
            "kalshi",
            "rest/markets",
            "",
            0,
            open_market.to_string().as_bytes(),
        )
        .expect("decode open market");
        let settled_evs = decode_frame(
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
        let sports_evs = decode_frame(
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
        let mut view = View::new();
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
        use view::{LifecycleKind, View};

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

        let evs = decode_frame(
            "kalshi",
            "rest/events_settled",
            "",
            0,
            payload.to_string().as_bytes(),
        )
        .expect("decode null-payout finalized markets");

        let mut view = View::new();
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
}
