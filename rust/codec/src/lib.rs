//! Typed venue and primary-source wire decoders emitting canonical [`view::Event`]s.
//!
//! Every channel is matched whole by `(origin, channel)` with zero prefix or regex proxies, zero
//! floating-point parsing (`serde_json/arbitrary_precision`), and zero silent numeric defaults.

pub mod coinbase;
pub mod gzip;
pub mod ibkr;
pub mod kalshi;
pub mod num;
pub mod order_wire;
pub mod pmus;
pub mod sources;
pub mod terms;

use std::fmt;

use view::Event;

/// Frame `kind` value marking the final page of a complete cursor-to-EOF history traversal
/// starting from page 1 (`eof == true` / empty cursor), establishing genesis history coverage.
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
    if channel == "venue/terms" {
        return terms::decode_venue_terms(payload);
    }
    match origin {
        "kalshi" => kalshi::decode(channel, account, stream_id, payload),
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
    }
}

/// Classify whether an inbound wire frame is strictly pure transient market data eligible for
/// rolling retention (`true`), or must be stored permanently on the unpruned ledger (`false`).
///
/// Uses the single canonical [`decode_frame`] parser and [`view::Event::is_permanent`] so mixed
/// WebSocket channels (e.g. Kalshi `ws/v2` carrying both `orderbook_delta` and
/// `market_lifecycle_v2`/`cfbenchmarks_value`/`milestone_updated`, or PMUS `ws/markets` carrying
/// `EVENT_TIER_1` settlement candidates) route every permanent, mixed, history-completion, or
/// unrecognized/error frame to permanent storage with its exact original bytes and identity.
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
    let is_market_ws = matches!(
        (origin, channel),
        ("kalshi", "ws/v2") | ("polymarket-us", "ws/markets") | ("coinbase", "ws/advanced")
    );
    if !is_market_ws {
        return false;
    }
    match decode_frame(origin, channel, account, 0, payload) {
        Ok(events) => events.iter().all(|ev| !ev.is_permanent()),
        Err(_) => false,
    }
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
        assert!(matches!(
            det.as_slice(),
            [Event::Determination { preliminary: true, value, .. }] if *value == q("1.0000")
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
        assert_eq!(evs.len(), 2);
        assert!(matches!(
            &evs[0],
            Event::OrderState { side: Side::Sell, limit, filled: Some(f), terminal: false, .. }
            if *limit == q("0.40") && *f == Q::zero()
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
        let pevs = decode_frame("polymarket-us", "rest/orders", "p", 0, pmus_orders)
            .expect("pmus orders");
        assert_eq!(pevs.len(), 2);
        assert!(matches!(
            &pevs[0],
            Event::OrderState { side: Side::Sell, filled: None, terminal: false, .. }
        ));
        assert!(matches!(
            &pevs[1],
            Event::OrderState { side: Side::Buy, filled: Some(f), terminal: true, .. }
            if *f == q("10")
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

        // size_in_quote converts quote size / price to base qty and emits -commission posting
        let fills = br#"{"fills":[{"trade_id":"t9","order_id":"o9","product_id":"BTC-USD","side":"BUY","price":"100000.00","size":"50.00","size_in_quote":true,"commission":"0.25","trade_time":"2026-12-09T20:00:00Z"}]}"#;
        let fevs = decode_frame("coinbase", "rest/fills", "cb", 0, fills).expect("cb fills");
        assert_eq!(fevs.len(), 2);
        assert!(matches!(
            &fevs[0],
            Event::CashPosting { amount, .. } if *amount == q("-0.25")
        ));
        assert!(matches!(
            &fevs[1],
            Event::Fill { qty, fee, .. } if *qty == q("0.0005") && *fee == q("0.25")
        ));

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
        let pmus_ev = decode_frame("polymarket-us", "ws/markets", "", 1, pmus_tr).expect("pmus ws trade");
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
        assert!(frame_is_rolling_market_data("kalshi", "ws/v2", "", 1, k_delta));
        let cb_l2 = br#"{"channel":"l2_data","sequence_num":42,"events":[{"type":"update","product_id":"BTC-USD","updates":[{"side":"bid","price_level":"94000.00","new_quantity":"1.25"}]}]}"#;
        assert!(frame_is_rolling_market_data("coinbase", "ws/advanced", "", 1, cb_l2));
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
        assert!(!frame_is_rolling_market_data("kalshi", "ws/v2", "", 1, k_lifecycle));
        let k_cfb = br#"{"type":"cfbenchmarks_value","msg":{"index_id":"BRTI","value_usd":"94123.45","source_ts_ms":1796155200500}}"#;
        assert!(!frame_is_rolling_market_data("kalshi", "ws/v2", "", 1, k_cfb));
        let k_ev = br#"{"type":"event_lifecycle","sid":5,"seq":8,"msg":{"event_ticker":"KXQUICK-26DEC09","series_ticker":"KXQUICK","collateral_return_type":"MECNET"}}"#;
        assert!(!frame_is_rolling_market_data("kalshi", "ws/v2", "", 1, k_ev));
        // Error / unrecognized WS frames -> fail-closed Permanent!
        let k_err = br#"{"type":"error","msg":{"code":6,"msg":"Already subscribed"}}"#;
        assert!(!frame_is_rolling_market_data("kalshi", "ws/v2", "", 1, k_err));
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
}
