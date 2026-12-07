//! Exhaustive verification of every session grammar in `codec` against:
//! 1. All 75 real captured venue fixtures in `/Users/owenwassmer/dev/semarb/rows/evidence/fixtures/`.
//! 2. Typed request-form encoding and documented venue bound refusals.
//! 3. Explicit failing controls (duplicate JSON keys including Unicode escapes, unknown enum
//!    variants, absent PMUS finality staying `None`, truncated SBE/TWS frames, unknown IDs).

use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use serde_json::Value;

use codec::catalog_sources::{self, CmeFtpRequest, ForecastExRequest, ForecastExSide};
use codec::coinbase_rest_v3::{self, ProductType};
use codec::coinbase_ws_advanced::{
    self, ChannelSpec as CbChannel, EventKind, MessageKind as CbKind,
};
use codec::ibkr_tws::{self, ContractSpec, InboundKind as TwsKind, MarketDataType};
use codec::json::{parse_object, JsonFault};
use codec::kalshi_rest_v2::{self, StatusFilter};
use codec::kalshi_ws_sbe_v1::{self, Template as SbeTemplate};
use codec::kalshi_ws_v2::{
    self, ChannelSpec as KChannel, IndexSelection, LifecycleEventType, MessageKind as KKind, Shard,
    UpdateAction, UpdateIntervalMs, UserFilter,
};
use codec::pmus_rest_retail::{self, RetailMarketStatus, SettlementProjection};
use codec::pmus_ws_retail::{
    self, MarketSlugScope, MarketState, MarketsSubscription, MessageKind as PmusKind,
    PrivateSubscription, RfqVariant, SettlementCalculationMethod,
};
use codec::{Refusal, SourceInstant};

fn fixtures_root() -> PathBuf {
    // Primary repo fixtures path (shared across worktrees).
    let primary = Path::new("/Users/owenwassmer/dev/semarb/rows/evidence/fixtures");
    assert!(
        primary.is_dir(),
        "expected real fixtures directory at {}",
        primary.display()
    );
    primary.to_path_buf()
}

fn load_fixture_json(rel: &str) -> Value {
    let path = fixtures_root().join(rel);
    let raw = fs::read_to_string(&path).expect("fixture file readable");
    serde_json::from_str(&raw).expect("fixture wrapper valid JSON")
}

fn payload_bytes(wrapper: &Value) -> Vec<u8> {
    let payload = wrapper.get("payload").expect("wrapper has payload");
    serde_json::to_vec(payload).expect("re-serialize payload")
}

fn payload_b64_bytes(wrapper: &Value) -> Vec<u8> {
    let b64 = wrapper
        .get("payload_b64")
        .and_then(Value::as_str)
        .expect("wrapper has payload_b64");
    STANDARD.decode(b64).expect("valid base64 payload")
}

#[test]
fn all_75_real_venue_fixtures_decode_cleanly() {
    let root = fixtures_root();
    let mut files = Vec::new();
    for venue in ["coinbase", "ibkr", "kalshi", "polymarket-us"] {
        for entry in fs::read_dir(root.join(venue)).expect("read venue fixture dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|e| e.to_str()) == Some("json") {
                let rel = path
                    .strip_prefix(&root)
                    .expect("strip prefix")
                    .to_string_lossy()
                    .into_owned();
                files.push(rel);
            }
        }
    }
    files.sort();
    assert_eq!(files.len(), 75, "expected all 75 real captured fixtures");

    for rel in &files {
        let w = load_fixture_json(rel);
        match rel.as_str() {
            // --- Coinbase (11 fixtures) ---
            "coinbase/rest_product_cde_future.json" => {
                let p = coinbase_rest_v3::decode_product(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.product_id, "BIP-20DEC30-CDE");
                assert_eq!(p.product_type, ProductType::Future);
                assert_eq!(p.contract_code.as_deref(), Some("BIP"));
                assert_eq!(p.contract_root_unit.as_deref(), Some("BTC"));
                assert_eq!(p.future_venue.as_deref(), Some("cde"));
            }
            "coinbase/rest_product_spot.json" => {
                let p = coinbase_rest_v3::decode_product(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.product_id, "BTC-USD");
                assert_eq!(p.product_type, ProductType::Spot);
                assert_eq!(p.contract_code, None);
            }
            "coinbase/ws_heartbeat.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.sequence_num, Some(31));
                assert_eq!(
                    p.kind,
                    CbKind::Heartbeats {
                        heartbeat_counter: Some(81_304)
                    }
                );
            }
            "coinbase/ws_l2_snapshot_cde.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                let CbKind::L2Data {
                    event_kind: Some(EventKind::Snapshot),
                    update_count,
                } = p.kind
                else {
                    panic!("unexpected {rel}: {:?}", p.kind);
                };
                assert!(update_count > 0);
                assert_eq!(p.subject_keys[0].key, "BIP-20DEC30-CDE");
            }
            "coinbase/ws_l2_update_cde.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert!(matches!(
                    p.kind,
                    CbKind::L2Data {
                        event_kind: Some(EventKind::Update),
                        ..
                    }
                ));
            }
            "coinbase/ws_market_trades_snapshot.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert!(matches!(
                    p.kind,
                    CbKind::MarketTrades {
                        event_kind: Some(EventKind::Snapshot),
                        ..
                    }
                ));
            }
            "coinbase/ws_market_trades_update.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.sequence_num, Some(20));
                assert!(matches!(
                    p.kind,
                    CbKind::MarketTrades {
                        event_kind: Some(EventKind::Update),
                        trade_count: 2
                    }
                ));
            }
            "coinbase/ws_status.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.sequence_num, Some(1));
                assert_eq!(
                    p.kind,
                    CbKind::Status {
                        event_kind: Some(EventKind::Snapshot)
                    }
                );
                assert_eq!(p.subject_keys[0].key, "BTC-USD");
            }
            "coinbase/ws_subscriptions_ack.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.sequence_num, Some(0));
                assert_eq!(
                    p.kind,
                    CbKind::Subscriptions {
                        channels: vec!["heartbeats".to_owned()]
                    }
                );
            }
            "coinbase/ws_ticker_batch.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.sequence_num, Some(7));
                assert_eq!(
                    p.kind,
                    CbKind::TickerBatch {
                        event_kind: Some(EventKind::Snapshot)
                    }
                );
            }
            "coinbase/ws_ticker_update.json" => {
                let p = coinbase_ws_advanced::decode(&payload_bytes(&w)).expect(rel);
                assert_eq!(p.sequence_num, Some(15));
                assert_eq!(
                    p.kind,
                    CbKind::Ticker {
                        event_kind: Some(EventKind::Update)
                    }
                );
            }

            // --- IBKR & External Catalogs (18 fixtures) ---
            "ibkr/cme_ftp_event_contract_row.json" => {
                let r =
                    catalog_sources::decode_cme_event_contract_json(&payload_bytes(&w)).expect(rel);
                assert_eq!(r.exchange, "CBT");
                assert_eq!(r.pf_code, "ECD10");
                assert_eq!(r.gbx_id, "42281364");
            }
            "ibkr/forecastex_s3_daily_pair_row.json" => {
                let r =
                    catalog_sources::decode_forecastex_pair_json(&payload_bytes(&w)).expect(rel);
                assert_eq!(r.pair_id, "E4NY0SKJPGNC");
                assert_eq!(r.event_contract, "UHLAX_120526_65");
            }
            "ibkr/forecastex_s3_daily_price_row.json" => {
                let r = catalog_sources::decode_forecastex_daily_price_json(&payload_bytes(&w))
                    .expect(rel);
                assert_eq!(r.event_contract, "ACD_1226_432.0");
                assert_eq!(r.subtype, ForecastExSide::Yes);
            }
            "ibkr/tws_v187_handshake.json" => {
                let h = ibkr_tws::decode_handshake(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(h.server_version, 187);
            }
            "ibkr/tws_v228_handshake.json" => {
                let h = ibkr_tws::decode_handshake(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(h.server_version, 228);
            }
            "ibkr/tws_v187_frame_0.json" => {
                let p = ibkr_tws::decode_v187_text(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 15);
                assert_eq!(
                    p.kind,
                    TwsKind::ManagedAccounts {
                        accounts: vec!["DUR416015".to_owned()]
                    }
                );
            }
            "ibkr/tws_v187_frame_1.json" => {
                let p = ibkr_tws::decode_v187_text(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 9);
                assert_eq!(p.kind, TwsKind::NextValidId { order_id: 1 });
            }
            "ibkr/tws_v187_frame_2.json" => {
                let p = ibkr_tws::decode_v187_text(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 4);
                assert!(matches!(
                    p.kind,
                    TwsKind::ErrorMessage {
                        id: Some(-1),
                        error_code: Some(2104),
                        ..
                    }
                ));
            }
            "ibkr/tws_v228_frame_0.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 15);
                assert_eq!(
                    p.kind,
                    TwsKind::ManagedAccounts {
                        accounts: vec!["DUR416015".to_owned()]
                    }
                );
            }
            "ibkr/tws_v228_frame_1.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 9);
                assert_eq!(p.kind, TwsKind::NextValidId { order_id: 1 });
            }
            "ibkr/tws_v228_frame_2.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 4);
                assert!(matches!(
                    p.source_instant,
                    Some(SourceInstant::UnixMillis(_))
                ));
                assert!(matches!(
                    p.kind,
                    TwsKind::ErrorMessage {
                        id: Some(-1),
                        error_code: Some(2104),
                        ..
                    }
                ));
            }
            "ibkr/tws_v228_mdt_live.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 58);
                assert!(matches!(
                    p.kind,
                    TwsKind::MarketDataType {
                        market_data_type: MarketDataType::Live,
                        ..
                    }
                ));
            }
            "ibkr/tws_v228_mdt_delayed.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 58);
                assert!(matches!(
                    p.kind,
                    TwsKind::MarketDataType {
                        market_data_type: MarketDataType::Delayed,
                        ..
                    }
                ));
            }
            "ibkr/tws_v228_mkt_depth.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 12);
                assert_eq!(p.source_instant, None);
            }
            "ibkr/tws_v228_open_order_whatif.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 5);
                assert!(matches!(p.kind, TwsKind::OpenOrder { .. }));
            }
            "ibkr/tws_v228_tick_price.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 1);
                assert_eq!(p.source_instant, None);
            }
            "ibkr/tws_v228_tick_size.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 2);
                assert_eq!(p.source_instant, None);
            }
            "ibkr/tws_v228_tick_string.json" => {
                let p = ibkr_tws::decode_v228(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.canonical_id, 46);
                assert_eq!(
                    p.source_instant,
                    Some(SourceInstant::UnixSeconds(1_796_612_486))
                );
            }

            // --- Kalshi (29 fixtures: 24 JSON WS, 4 SBE binary, 1 REST) ---
            "kalshi/rest_market_catalog.json" => {
                let m = kalshi_rest_v2::decode_market(&payload_bytes(&w)).expect(rel);
                assert!(!m.ticker.is_empty());
                assert!(!m.pull_references.is_empty());
            }
            "kalshi/sbe_cfbenchmarks_5hz.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.template, SbeTemplate::CfBenchmarksValue5Hz);
                assert_eq!(p.sid, 2);
                assert_eq!(p.seq, Some(1));
            }
            "kalshi/sbe_orderbook_delta.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.template, SbeTemplate::OrderbookDelta);
                assert_eq!(p.sid, 3);
                assert_eq!(p.seq, Some(9));
            }
            "kalshi/sbe_orderbook_snapshot.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.template, SbeTemplate::OrderbookSnapshot);
                assert_eq!(p.sid, 3);
                assert_eq!(p.seq, Some(1));
            }
            "kalshi/sbe_trade.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.template, SbeTemplate::Trade);
                assert_eq!(p.sid, 1);
                assert_eq!(p.seq, Some(1));
                assert!(matches!(
                    p.source_instant,
                    Some(SourceInstant::UnixMillis(_))
                ));
            }
            rel_k if rel_k.starts_with("kalshi/") => {
                let p = kalshi_ws_v2::decode(&payload_bytes(&w)).expect(rel_k);
                match rel_k {
                    "kalshi/ticker_update.json" => {
                        assert_eq!(p.kind, KKind::Ticker);
                        assert_eq!(p.seq, None, "Kalshi ticker carries no seq");
                    }
                    "kalshi/lifecycle_determined_binary.json"
                    | "kalshi/lifecycle_determined_scalar_fractional.json"
                    | "kalshi/lifecycle_determined_scalar_unit.json" => {
                        assert_eq!(
                            p.kind,
                            KKind::MarketLifecycleV2 {
                                event_type: LifecycleEventType::Determined
                            }
                        );
                        assert!(matches!(
                            p.source_instant,
                            Some(SourceInstant::UnixSeconds(_))
                        ));
                    }
                    "kalshi/lifecycle_milestone_updated.json" => {
                        assert!(matches!(p.kind, KKind::MilestoneUpdated { .. }));
                        assert!(matches!(
                            p.source_instant,
                            Some(SourceInstant::UnixMicros(_))
                        ));
                    }
                    "kalshi/comm_rfq_created.json" => {
                        assert!(matches!(p.kind, KKind::RfqCreated { .. }));
                        assert!(!p.pull_references.is_empty());
                    }
                    "kalshi/ws_subscribed_ack.json" => {
                        assert_eq!(p.sid, Some(1));
                        assert_eq!(
                            p.kind,
                            KKind::Subscribed {
                                cmd_id: Some(1),
                                channel: "orderbook_delta".to_owned()
                            }
                        );
                    }
                    _ => {
                        assert!(p.sid.is_some(), "{rel_k} should carry sid");
                    }
                }
            }

            // --- Polymarket US (17 fixtures: 12 WS, 5 REST) ---
            "polymarket-us/rest_market_slug_open.json" => {
                let m = pmus_rest_retail::decode_market_slug(&payload_bytes(&w)).expect(rel);
                assert_eq!(m.status, Some(RetailMarketStatus::Open));
                assert!(m.contract_terms_url.is_some());
            }
            "polymarket-us/rest_market_slug_resolved.json" => {
                let m = pmus_rest_retail::decode_market_slug(&payload_bytes(&w)).expect(rel);
                assert_eq!(m.status, Some(RetailMarketStatus::Resolved));
                assert_eq!(m.asset_symbol.as_deref(), Some("btc"));
            }
            "polymarket-us/rest_settlement_resolved.json" => {
                let s = pmus_rest_retail::decode_settlement(200, &payload_bytes(&w)).expect(rel);
                assert_eq!(
                    s,
                    SettlementProjection::Resolved {
                        slug: "cpc-btc-updown-15m-2026-12-07-0045z".to_owned(),
                        settlement_decimal: "0".to_owned(),
                    }
                );
            }
            "polymarket-us/rest_settlement_fractional.json" => {
                let s = pmus_rest_retail::decode_settlement(200, &payload_bytes(&w)).expect(rel);
                assert_eq!(
                    s,
                    SettlementProjection::Resolved {
                        slug: "aec-ufc-israde-shamag-2026-12-05".to_owned(),
                        settlement_decimal: "0.57".to_owned(),
                    }
                );
            }
            "polymarket-us/rest_settlement_unsettled_404.json" => {
                let s = pmus_rest_retail::decode_settlement(404, &payload_bytes(&w)).expect(rel);
                assert!(matches!(
                    s,
                    SettlementProjection::UnsettledNotFound { code: 5, .. }
                ));
            }
            rel_p if rel_p.starts_with("polymarket-us/") => {
                let p = pmus_ws_retail::decode(&payload_bytes(&w)).expect(rel_p);
                match rel_p {
                    "polymarket-us/book_error_envelope.json" => {
                        assert!(matches!(p.kind, PmusKind::Error { .. }));
                    }
                    "polymarket-us/book_closed_tier1.json" => {
                        let PmusKind::MarketData {
                            state: Some(MarketState::Closed),
                            settlement_method: Some(SettlementCalculationMethod::EventTier1),
                            settlement_preliminary,
                            ..
                        } = p.kind
                        else {
                            panic!("unexpected {rel_p}: {:?}", p.kind);
                        };
                        // CRITICAL: absent field MUST remain `None`, never `Some(false)`.
                        assert_eq!(settlement_preliminary, None);
                    }
                    "polymarket-us/book_expired_tier1_binary.json"
                    | "polymarket-us/book_expired_tier1_fractional.json" => {
                        let PmusKind::MarketData {
                            state: Some(MarketState::Expired),
                            settlement_method: Some(SettlementCalculationMethod::EventTier1),
                            settlement_preliminary: None,
                            ..
                        } = p.kind
                        else {
                            panic!("unexpected {rel_p}: {:?}", p.kind);
                        };
                    }
                    "polymarket-us/book_expired_tier2_mtm.json" => {
                        let PmusKind::MarketData {
                            state: Some(MarketState::Expired),
                            settlement_method: Some(SettlementCalculationMethod::EventTier4),
                            settlement_preliminary: None,
                            ..
                        } = p.kind
                        else {
                            panic!("unexpected {rel_p}: {:?}", p.kind);
                        };
                    }
                    "polymarket-us/rfq_created.json" => {
                        assert!(matches!(
                            p.kind,
                            PmusKind::RfqEvent(RfqVariant::RfqCreated { .. })
                        ));
                        assert!(!p.pull_references.is_empty());
                    }
                    "polymarket-us/rfq_closed.json" => {
                        assert!(matches!(
                            p.kind,
                            PmusKind::RfqEvent(RfqVariant::RfqClosed { .. })
                        ));
                        assert!(!p.pull_references.is_empty());
                    }
                    "polymarket-us/rfq_trade.json" => {
                        assert!(matches!(
                            p.kind,
                            PmusKind::RfqEvent(RfqVariant::RfqTrade { .. })
                        ));
                    }
                    "polymarket-us/trade_public.json" => {
                        assert!(matches!(p.kind, PmusKind::Trade { .. }));
                    }
                    _ => {
                        assert!(matches!(p.kind, PmusKind::MarketData { .. }));
                    }
                }
            }
            other => panic!("unhandled fixture {other}"),
        }
    }
}

#[test]
fn request_forms_encode_and_refuse_documented_bound_violations() {
    let one = NonZeroU64::new(1).expect("1 != 0");

    // Kalshi communications shard bounds: factor in 1..=100, key < factor.
    assert!(Shard::new(0, 0).is_err());
    assert!(Shard::new(101, 0).is_err());
    assert!(Shard::new(10, 10).is_err());
    let sh = Shard::new(100, 0).expect("valid shard");
    let comm_bytes = kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::Communications {
            shard: Some(sh),
            user_filter: UserFilter::AllUsers,
        },
    }
    .to_json_bytes()
    .expect("valid comm subscribe");
    let comm_obj = parse_object(&comm_bytes).expect("valid json");
    let params = comm_obj.req_obj("params").expect("params");
    assert_eq!(params.req_u64("shard_factor"), Ok(100));
    assert_eq!(params.req_u64("shard_key"), Ok(0));

    // Kalshi orderbook_delta refuses empty market list.
    assert!(kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::OrderbookDelta {
            market_tickers: Vec::new(),
            update_interval_ms: UpdateIntervalMs::Ms100,
        },
    }
    .to_json_bytes()
    .is_err());

    // Kalshi update_subscription indexlist & add_markets.
    let upd_bytes = kalshi_ws_v2::Request::UpdateSubscription {
        id: one,
        sid: 7,
        action: UpdateAction::IndexList,
    }
    .to_json_bytes()
    .expect("indexlist");
    assert_eq!(
        parse_object(&upd_bytes)
            .expect("json")
            .req_obj("params")
            .expect("params")
            .req_str("action"),
        Ok("indexlist")
    );

    // Kalshi CFB 5Hz all indices.
    let cfb_bytes = kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::CfBenchmarksValue5Hz {
            indices: IndexSelection::All,
        },
    }
    .to_json_bytes()
    .expect("cfb5hz");
    assert!(std::str::from_utf8(&cfb_bytes)
        .expect("utf8")
        .contains("cfbenchmarks_value_5hz"));

    // Kalshi REST signing path omits query string while target carries it.
    let get = kalshi_rest_v2::Request::Markets {
        status: Some(StatusFilter::Open),
        tickers: Some(vec!["KXBTC15M-1".to_owned(), "KXBTC15M-2".to_owned()]),
        event_ticker: None,
        series_ticker: None,
        limit: 100,
        cursor: None,
    }
    .to_http_get()
    .expect("valid kalshi rest");
    assert_eq!(get.path, "/trade-api/v2/markets");
    assert!(get.target().contains("tickers=KXBTC15M-1%2CKXBTC15M-2"));

    // PMUS MARKET_DATA refuses > 100 explicit slugs.
    let too_many: Vec<String> = (0..101).map(|i| format!("slug-{i}")).collect();
    assert!(pmus_ws_retail::Request::SubscribeMarkets {
        request_id: "sub-1".to_owned(),
        subscription: MarketsSubscription::MarketData {
            slugs: MarketSlugScope::Explicit(too_many),
            responses_debounced: true,
        },
    }
    .to_json_bytes()
    .is_err());

    // PMUS Private RFQ subscribe.
    let pmus_priv = pmus_ws_retail::Request::SubscribePrivate {
        request_id: "rfq-1".to_owned(),
        subscription: PrivateSubscription::Rfq,
    }
    .to_json_bytes()
    .expect("valid pmus private");
    assert!(std::str::from_utf8(&pmus_priv)
        .expect("utf8")
        .contains("SUBSCRIPTION_TYPE_RFQ"));

    // Coinbase level2 refuses > 25 products per session.
    let cb_26: Vec<String> = (0..26).map(|i| format!("P{i}-USD")).collect();
    assert!(coinbase_ws_advanced::Request::Subscribe {
        channel: CbChannel::Level2 { product_ids: cb_26 },
    }
    .to_json_bytes(None)
    .is_err());

    // Coinbase private user channel refuses missing JWT.
    assert!(coinbase_ws_advanced::Request::Subscribe {
        channel: CbChannel::FuturesBalanceSummary,
    }
    .to_json_bytes(None)
    .is_err());

    // IBKR handshake and v228 StartApi / ReqMktData (empty contract refused).
    let hs = ibkr_tws::encode_handshake(226, 228, true).expect("handshake");
    assert_eq!(&hs[..4], b"API\0");
    assert_eq!(&hs[8..], b"v226..228 +PACEAPI");
    assert!(ibkr_tws::Request::ReqMktData {
        req_id: 1,
        contract: ContractSpec::default(),
        generic_tick_list: "233".to_owned(),
        snapshot: false,
    }
    .to_v228_payload()
    .is_err());
    let start_api = ibkr_tws::Request::StartApi {
        client_id: 42,
        optional_capabilities: String::new(),
    }
    .to_v228_payload()
    .expect("startApi");
    assert_eq!(&start_api[..4], &271u32.to_be_bytes());

    // Catalog requests validate YYYYMMDD dates.
    assert!(ForecastExRequest::DailyPrices {
        date_yyyymmdd: "2026-12-06".to_owned()
    }
    .to_http_get()
    .is_err());
    assert_eq!(
        CmeFtpRequest::EventContractsCsv {
            date_yyyymmdd: "20261204".to_owned()
        }
        .remote_path()
        .expect("cme path"),
        "/fprf/csv/CME.EventContracts.20261204.csv"
    );
}

#[test]
fn negative_controls_fail_for_their_stated_reasons() {
    // 1. Duplicate JSON keys (including escaped `\u0074ype` colliding with `type`) MUST be refused.
    let dup = br#"{"type":"ticker","\u0074ype":"trade","msg":{}}"#;
    assert_eq!(
        kalshi_ws_v2::decode(dup),
        Err(Refusal::Json(JsonFault::DuplicateKey("type".to_owned())))
    );

    // 2. Unknown closed-enum variants MUST be refused, never mapped to a catch-all.
    let unknown_kalshi = br#"{"type":"invented_channel_msg","sid":1,"seq":1,"msg":{}}"#;
    assert_eq!(
        kalshi_ws_v2::decode(unknown_kalshi),
        Err(Refusal::UnknownVariant {
            field: "type",
            value: "invented_channel_msg".to_owned()
        })
    );
    let unknown_cb = br#"{"channel":"invented_cb","sequence_num":0,"events":[]}"#;
    assert_eq!(
        coinbase_ws_advanced::decode(unknown_cb),
        Err(Refusal::UnknownVariant {
            field: "channel",
            value: "invented_cb".to_owned()
        })
    );
    let unknown_pmus = br#"{"requestId":"x","unknownEnvelope":{}}"#;
    assert!(matches!(
        pmus_ws_retail::decode(unknown_pmus),
        Err(Refusal::UnknownVariant {
            field: "pmus_ws_retail.envelope",
            ..
        })
    ));

    // 3. Kalshi SBE wrong schema version & truncated payload MUST be refused.
    let mut bad_sbe = vec![0u8; 40];
    bad_sbe[0..2].copy_from_slice(&32u16.to_le_bytes());
    bad_sbe[2..4].copy_from_slice(&4u16.to_le_bytes());
    bad_sbe[4..6].copy_from_slice(&2u16.to_le_bytes()); // wrong schemaId = 2
    bad_sbe[6..8].copy_from_slice(&1u16.to_le_bytes());
    assert!(matches!(
        kalshi_ws_sbe_v1::decode(&bad_sbe),
        Err(Refusal::BadFraming {
            part: "sbe_header",
            ..
        })
    ));
    assert!(matches!(
        kalshi_ws_sbe_v1::decode(&[1, 2, 3]),
        Err(Refusal::Truncated {
            part: "sbe_header",
            ..
        })
    ));

    // 4. IBKR TWS unknown canonical ID & truncated header MUST be refused.
    let unknown_tws = 999u32.to_be_bytes();
    assert_eq!(
        ibkr_tws::decode_v228(&unknown_tws),
        Err(Refusal::UnknownVariant {
            field: "tws.canonicalMsgId",
            value: "799".to_owned()
        })
    );
    assert!(matches!(
        ibkr_tws::decode_v228(&[0, 0]),
        Err(Refusal::Truncated {
            part: "tws_v228_wire_msg_id",
            ..
        })
    ));

    // 5. Sierra's exact decimal-token witness: `0.1` and `0.10000000000000001` MUST NOT collapse
    //    through IEEE-754 f64; verbatim wire tokens survive intact into `req_number_string`.
    let d1 = codec::json::parse_object(br#"{"settlement": 0.1, "slug": "a"}"#).expect("d1");
    let d2 = codec::json::parse_object(br#"{"settlement": 0.10000000000000001, "slug": "a"}"#)
        .expect("d2");
    assert_eq!(d1.req_number_string("settlement").expect("s1"), "0.1");
    assert_eq!(
        d2.req_number_string("settlement").expect("s2"),
        "0.10000000000000001"
    );
    assert_ne!(d1, d2);
    // Exact settlement projection also preserves full wire precision without f64 rounding.
    let s_exact = pmus_rest_retail::decode_settlement(
        200,
        br#"{"slug":"x","settlement":0.10000000000000001}"#,
    )
    .expect("exact settlement");
    assert_eq!(
        s_exact,
        SettlementProjection::Resolved {
            slug: "x".to_owned(),
            settlement_decimal: "0.10000000000000001".to_owned(),
        }
    );
    // Strict RFC 8259 syntax controls: leading zero, lone surrogate, trailing garbage refused.
    assert!(matches!(
        codec::json::parse_object(br#"{"n": 01}"#),
        Err(Refusal::Json(JsonFault::Syntax(_)))
    ));
    assert!(matches!(
        codec::json::parse_object(br#"{"s": "\uD800"}"#),
        Err(Refusal::Json(JsonFault::Syntax(_)))
    ));
    assert!(matches!(
        codec::json::parse_object(br#"{"a": 1} trailing"#),
        Err(Refusal::Json(JsonFault::Syntax(_)))
    ));
}
