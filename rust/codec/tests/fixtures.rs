//! Exhaustive verification of every session grammar in `codec` against:
//! 1. All 119 real captured fixtures in `rows/evidence/fixtures/` projected directly into the
//!    canonical `exact::tree::Tree` via `exact::tree::Builder` (zero duplicate tree type, zero
//!    `decoded_wire_fields` fallbacks on all 26 binary fixtures!).
//! 2. All 75 top-level + new catalog/WS typed session grammar projections (`kalshi_ws_v2::PythValue`).
//! 3. Unified `Request::to_http()` / `Request::to_v228_payload()` forms (reads, previews, and
//!    log-writing order/quote encoders carrying `NormalizedOperationKind` & `writes_log`).
//! 4. ForecastEx S3 XML `<Key>` parser, CME FTP `NLST` selector, HTTP response trees, and explicit
//!    failing controls (duplicate JSON keys, truncated SBE/TWS/NTP frames, unknown closed variants).

use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use exact::name::Text;
use exact::tree::{Kind, Reading, Segment, Tree};
use serde_json::Value;

use codec::catalog_sources::{self, CmeFtpRequest, ForecastExRequest, ForecastExSide};
use codec::coinbase_rest_v3::{
    self, OrderConfiguration as CbOrderConfig, OrderSide as CbOrderSide, ProductType,
};
use codec::coinbase_ws_advanced::{
    self, ChannelSpec as CbChannel, EventKind, MessageKind as CbKind,
};
use codec::ibkr_tws::{
    self, ContractSpec, InboundKind as TwsKind, MarketDataType, OrderAction as TwsOrderAction,
};
use codec::json::{parse_object, JsonFault};
use codec::kalshi_rest_v2::{
    self, OrderAction as KOrderAction, OrderSide as KOrderSide, StatusFilter,
    TimeInForce as KTimeInForce,
};
use codec::kalshi_ws_sbe_v1::{self, Template as SbeTemplate};
use codec::kalshi_ws_v2::{
    self, ChannelSpec as KChannel, LifecycleEventType, MessageKind as KKind, Shard, UpdateAction,
    UpdateIntervalMs, UserFilter,
};
use codec::pmus_rest_retail::{
    self, OrderIntent as PmusIntent, OrderType as PmusOrderType, RetailMarketStatus,
    SettlementProjection, TimeInForce as PmusTif,
};
use codec::pmus_ws_retail::{
    self, MarketSlugScope, MarketState, MarketsSubscription, MessageKind as PmusKind,
    PrivateSubscription, RfqVariant, SettlementCalculationMethod,
};
use codec::primary_sources;
use codec::tree::{http_response_to_tree, parse_json_into, parse_json_tree, tree_contains_refused};
use codec::{
    parse_query, project_encoding_tree, project_wire_tree, target_with_query_updates,
    NormalizedOperationKind, Refusal, SourceInstant, WireEncoding,
};

fn fixtures_root() -> PathBuf {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures");
    assert!(
        path.is_dir(),
        "expected real fixtures directory at {}",
        path.display()
    );
    path
}

fn collect_json_files(dir: &Path, root: &Path, out: &mut Vec<String>) {
    for entry in fs::read_dir(dir).expect("read fixture dir") {
        let path = entry.expect("dir entry").path();
        if path.is_dir() {
            collect_json_files(&path, root, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("json") {
            let rel = path
                .strip_prefix(root)
                .expect("strip prefix")
                .to_string_lossy()
                .into_owned();
            out.push(rel);
        }
    }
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

fn key_seg(name: &str) -> Segment {
    Segment::Key {
        name: Text::from_bytes(name.as_bytes()),
    }
}

fn read_str<'a>(tree: &'a Tree, keys: &[&str]) -> &'a str {
    let path: Vec<Segment> = keys.iter().map(|k| key_seg(k)).collect();
    match tree.read(tree.root(), &path) {
        Reading::Node { index } => {
            let raw = tree.bytes(index).expect("expected text/number token bytes");
            std::str::from_utf8(raw).expect("valid utf8 token")
        }
        other @ (Reading::Absent | Reading::Refused | Reading::Misplaced) => {
            panic!("expected Node at {:?}, got {:?}", keys, kind_tag(other))
        }
    }
}

fn kind_tag(r: Reading) -> &'static str {
    match r {
        Reading::Node { .. } => "Node",
        Reading::Absent => "Absent",
        Reading::Refused => "Refused",
        Reading::Misplaced => "Misplaced",
    }
}

#[test]
fn all_119_fixtures_project_cleanly_into_exact_tree() {
    let root = fixtures_root();
    let mut files = Vec::new();
    collect_json_files(&root, &root, &mut files);
    files.sort();
    assert_eq!(files.len(), 119, "expected all 119 archived fixtures");

    let mut binary_checked = 0usize;
    let mut json_checked = 0usize;

    for rel in &files {
        let w = load_fixture_json(rel);
        let enc = w
            .get("encoding")
            .and_then(Value::as_str)
            .expect("fixture has encoding");
        let tree = match enc {
            "json" => {
                json_checked += 1;
                project_wire_tree("json", &payload_bytes(&w))
            }
            "sbe" => {
                binary_checked += 1;
                project_wire_tree("sbe", &payload_b64_bytes(&w))
            }
            "tws_proto" | "tws_text" => {
                binary_checked += 1;
                project_wire_tree(enc, &payload_b64_bytes(&w))
            }
            "binary" => {
                binary_checked += 1;
                let ch = w
                    .get("channel")
                    .and_then(Value::as_str)
                    .expect("binary fixture has channel");
                assert_eq!(ch, "ntp/v4", "unexpected binary channel {ch} in {rel}");
                project_wire_tree("ntp_v4", &payload_b64_bytes(&w))
            }
            other => panic!("unexpected fixture encoding `{other}` in {rel}"),
        };

        assert!(
            !tree_contains_refused(&tree),
            "fixture {rel} ({enc}) produced a Refused node in exact::tree::Tree"
        );
        assert!(
            tree.kind(tree.root()) == Some(Kind::Object),
            "fixture {rel} root should be Object"
        );

        // Spot-verify raw-byte decoding on key binary fixtures (proving ZERO decoded_wire_fields reliance).
        match rel.as_str() {
            "kalshi/catalog/sbe_pyth_value.json" => {
                assert_eq!(read_str(&tree, &["templateId"]), "34");
                assert_eq!(read_str(&tree, &["sid"]), "4");
                assert_eq!(read_str(&tree, &["seq"]), "42");
                assert_eq!(read_str(&tree, &["sourceTsMs"]), "1710000000100");
                assert!(!read_str(&tree, &["publishTsMs"]).is_empty());
            }
            "kalshi/sbe_orderbook_snapshot.json" => {
                assert_eq!(read_str(&tree, &["templateId"]), "1");
                assert!(!read_str(&tree, &["market_ticker"]).is_empty());
            }
            "kalshi/sbe_cfbenchmarks_5hz.json" => {
                assert_eq!(read_str(&tree, &["templateId"]), "33");
                assert!(!read_str(&tree, &["index_name"]).is_empty());
            }
            "ibkr/account/tws_v228_account_summary.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "63");
                assert_eq!(read_str(&tree, &["account"]), "DUR416015");
                assert_eq!(read_str(&tree, &["tag"]), "AvailableFunds");
                assert_eq!(read_str(&tree, &["value"]), "1000000.00");
                assert_eq!(read_str(&tree, &["currency"]), "USD");
            }
            "ibkr/account/tws_v228_account_value.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "6");
                assert_eq!(read_str(&tree, &["key"]), "NetLiquidation");
                assert_eq!(read_str(&tree, &["account"]), "DUR416015");
            }
            "ibkr/account/tws_v228_order_status.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "3");
                assert_eq!(read_str(&tree, &["orderId"]), "101");
                assert_eq!(read_str(&tree, &["status"]), "Submitted");
                assert_eq!(read_str(&tree, &["remaining"]), "5");
            }
            "ibkr/account/tws_v228_execution_details.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "11");
                assert_eq!(read_str(&tree, &["account"]), "DUR416015");
                assert!(!read_str(&tree, &["execId"]).is_empty());
            }
            "ibkr/account/tws_v228_position.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "61");
                assert_eq!(read_str(&tree, &["account"]), "DUR416015");
                assert_eq!(read_str(&tree, &["conId"]), "751234567");
                assert_eq!(read_str(&tree, &["symbol"]), "CFBTC");
            }
            "ibkr/tws_v228_open_order_whatif.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "5");
                assert_eq!(read_str(&tree, &["order", "account"]), "DUR416015");
                assert_eq!(
                    read_str(&tree, &["whatIfSummary", "status"]),
                    "PreSubmitted"
                );
                assert_eq!(
                    read_str(&tree, &["whatIfSummary", "commissionAndFees"]),
                    "0.1"
                );
            }
            "ibkr/tws_v228_mkt_depth.json" => {
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "12");
                assert_eq!(read_str(&tree, &["marketDepthData", "price"]), "0.53");
                assert_eq!(read_str(&tree, &["marketDepthData", "size"]), "900");
            }
            "ntp/cloudflare_ntpv4_reply.json" => {
                assert_eq!(read_str(&tree, &["version"]), "4");
                assert_eq!(read_str(&tree, &["mode"]), "4");
                assert_eq!(read_str(&tree, &["raw_len"]), "48");
            }
            "kalshi/catalog/ws_pyth_value.json" => {
                let p = kalshi_ws_v2::decode(&payload_bytes(&w)).expect(rel);
                assert!(matches!(p.kind, KKind::PythValue { .. }));
            }
            _ => {}
        }
    }

    assert_eq!(
        binary_checked, 26,
        "expected all 26 binary fixtures decoded from raw bytes"
    );
    assert_eq!(json_checked, 93, "expected all 93 JSON fixtures decoded");
}

#[test]
fn all_75_top_level_venue_fixtures_decode_typed_grammars() {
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
    assert_eq!(
        files.len(),
        75,
        "expected all 75 top-level captured fixtures"
    );

    for rel in &files {
        let w = load_fixture_json(rel);
        match rel.as_str() {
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
                        assert_eq!(p.seq, None);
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
fn unified_request_forms_encode_and_refuse_bound_violations() {
    let one = NonZeroU64::new(1).expect("1 != 0");

    // Kalshi communications shard modular invariants (no compile-time factor ceiling) + PythValue channel.
    assert!(Shard::new(0, 0).is_err());
    assert!(Shard::new(10, 10).is_err());
    assert!(Shard::new(200, 0).is_ok());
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

    let pyth_bytes = kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::PythValue { symbols: None },
    }
    .to_json_bytes()
    .expect("pyth_value subscribe");
    assert!(std::str::from_utf8(&pyth_bytes)
        .expect("utf8")
        .contains("pyth_value"));

    assert!(kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::OrderbookDelta {
            market_tickers: Vec::new(),
            update_interval_ms: UpdateIntervalMs::Ms100,
        },
    }
    .to_json_bytes()
    .is_err());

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

    // Kalshi unified REST v2: reads + V2 /portfolio/events/orders* writes.
    let k_get = kalshi_rest_v2::Request::Markets {
        status: Some(StatusFilter::Open),
        tickers: Some(vec!["KXBTC15M-1".to_owned(), "KXBTC15M-2".to_owned()]),
        event_ticker: None,
        series_ticker: None,
        limit: 100,
        cursor: None,
    }
    .to_http()
    .expect("valid kalshi rest");
    assert_eq!(k_get.op, NormalizedOperationKind::Read);
    assert!(!k_get.writes_log);
    assert_eq!(k_get.path, "/trade-api/v2/markets");
    assert!(k_get.target().contains("tickers=KXBTC15M-1%2CKXBTC15M-2"));

    let k_create = kalshi_rest_v2::Request::CreateOrderV2 {
        ticker: "KXBTC15M-TEST".to_owned(),
        client_order_id: "cid-1".to_owned(),
        side: KOrderSide::Yes,
        action: KOrderAction::Buy,
        count_fp: "5.00".to_owned(),
        price_dollars: "0.5300".to_owned(),
        time_in_force: KTimeInForce::GoodTillCanceled,
        post_only: true,
        reduce_only: false,
        expiration_ts: None,
    }
    .to_http()
    .expect("valid kalshi V2 create");
    assert_eq!(k_create.op, NormalizedOperationKind::CreateOrder);
    assert!(k_create.writes_log);
    assert!(!k_create.retry_on_indeterminate_write);
    assert_eq!(k_create.method, "POST");
    assert_eq!(k_create.path, "/trade-api/v2/portfolio/events/orders");

    let k_cancel = kalshi_rest_v2::Request::CancelOrderV2 {
        order_id: "ord-9".to_owned(),
    }
    .to_http()
    .expect("valid kalshi V2 cancel");
    assert_eq!(k_cancel.op, NormalizedOperationKind::CancelOrder);
    assert!(k_cancel.writes_log);
    assert!(!k_cancel.retry_on_indeterminate_write);
    assert_eq!(k_cancel.method, "DELETE");
    assert_eq!(k_cancel.path, "/trade-api/v2/portfolio/events/orders/ord-9");

    // PMUS unified REST: corrected /v1/account/balances & /v1/orders/open + PreviewOrder vs CreateOrder.
    let pmus_bal = pmus_rest_retail::Request::AccountBalances
        .to_http()
        .expect("pmus balances");
    assert_eq!(pmus_bal.path, "/v1/account/balances");
    assert!(!pmus_bal.writes_log);

    let pmus_open = pmus_rest_retail::Request::OrdersOpen
        .to_http()
        .expect("pmus orders open");
    assert_eq!(pmus_open.path, "/v1/orders/open");

    let pmus_preview = pmus_rest_retail::Request::PreviewOrder {
        market_slug: "cpc-btc-updown-15m".to_owned(),
        intent: PmusIntent::BuyLong,
        order_type: PmusOrderType::Limit,
        price_dollars: "0.49".to_owned(),
        quantity: "5".to_owned(),
        tif: PmusTif::GoodTillCancel,
        post_only: true,
        reduce_only: false,
    }
    .to_http()
    .expect("pmus preview");
    assert_eq!(pmus_preview.op, NormalizedOperationKind::PreviewMargin);
    assert!(!pmus_preview.writes_log);
    assert_eq!(pmus_preview.path, "/v1/orders/preview");

    let pmus_create = pmus_rest_retail::Request::CreateOrder {
        market_slug: "cpc-btc-updown-15m".to_owned(),
        intent: PmusIntent::BuyLong,
        order_type: PmusOrderType::Limit,
        price_dollars: "0.49".to_owned(),
        quantity: "5".to_owned(),
        tif: PmusTif::GoodTillCancel,
        post_only: true,
        reduce_only: true,
    }
    .to_http()
    .expect("pmus create");
    assert_eq!(pmus_create.op, NormalizedOperationKind::CreateOrder);
    assert!(pmus_create.writes_log);
    assert!(!pmus_create.retry_on_indeterminate_write);
    assert_eq!(pmus_create.path, "/v1/orders");
    assert!(std::str::from_utf8(&pmus_create.body)
        .expect("utf8")
        .contains("\"reduceOnly\":true"));

    // PMUS WS data-driven bounds: wire encoder accepts >100 when unbounded, refuses when plan cap set.
    let too_many: Vec<String> = (0..101).map(|i| format!("slug-{i}")).collect();
    let pmus_sub = pmus_ws_retail::Request::SubscribeMarkets {
        request_id: "sub-1".to_owned(),
        subscription: MarketsSubscription::MarketData {
            slugs: MarketSlugScope::Explicit(too_many),
            responses_debounced: true,
        },
    };
    assert!(pmus_sub.to_json_bytes().is_ok());
    assert!(pmus_sub
        .to_json_bytes_bounded(Some(pmus_ws_retail::MAX_SLUGS_PER_SUB))
        .is_err());

    let pmus_priv = pmus_ws_retail::Request::SubscribePrivate {
        request_id: "rfq-1".to_owned(),
        subscription: PrivateSubscription::Rfq,
    }
    .to_json_bytes()
    .expect("valid pmus private");
    assert!(std::str::from_utf8(&pmus_priv)
        .expect("utf8")
        .contains("SUBSCRIPTION_TYPE_RFQ"));

    // Coinbase unified REST + WS bounds.
    let cb_create = coinbase_rest_v3::Request::CreateOrder {
        client_order_id: "cb-1".to_owned(),
        product_id: "BIP-20DEC30-CDE".to_owned(),
        side: CbOrderSide::Buy,
        configuration: CbOrderConfig::LimitGtc {
            base_size: "1".to_owned(),
            limit_price: "50000.00".to_owned(),
            post_only: true,
        },
    }
    .to_http()
    .expect("cb create");
    assert_eq!(cb_create.op, NormalizedOperationKind::CreateOrder);
    assert!(cb_create.writes_log);
    assert!(!cb_create.retry_on_indeterminate_write);

    let cb_preview = coinbase_rest_v3::Request::PreviewOrder {
        product_id: "BIP-20DEC30-CDE".to_owned(),
        side: CbOrderSide::Buy,
        configuration: CbOrderConfig::LimitGtc {
            base_size: "1".to_owned(),
            limit_price: "50000.00".to_owned(),
            post_only: true,
        },
    }
    .to_http()
    .expect("cb preview");
    assert_eq!(cb_preview.op, NormalizedOperationKind::PreviewMargin);
    assert!(!cb_preview.writes_log);

    let cb_26: Vec<String> = (0..26).map(|i| format!("P{i}-USD")).collect();
    let cb_sub = coinbase_ws_advanced::Request::Subscribe {
        channel: CbChannel::Level2 { product_ids: cb_26 },
    };
    assert!(cb_sub.to_json_bytes(None).is_ok());
    assert!(cb_sub
        .to_json_bytes_bounded(
            None,
            Some(coinbase_ws_advanced::MAX_LEVEL2_PRODUCTS_PER_SESSION)
        )
        .is_err());
    assert!(coinbase_ws_advanced::Request::Subscribe {
        channel: CbChannel::FuturesBalanceSummary,
    }
    .to_json_bytes(None)
    .is_err());

    // IBKR unified TWS requests: whatIf vs live order + exact decimal strike validation.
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

    let bad_contract = ContractSpec {
        symbol: Some("XSP".to_owned()),
        sec_type: Some("OPT".to_owned()),
        strike: Some("not-a-decimal".to_owned()),
        ..Default::default()
    };
    assert!(ibkr_tws::Request::ReqMktData {
        req_id: 2,
        contract: bad_contract,
        generic_tick_list: String::new(),
        snapshot: false,
    }
    .to_v228_payload()
    .is_err());

    let good_contract = ContractSpec {
        con_id: Some(751_234_567),
        exchange: Some("FORECASTX".to_owned()),
        ..Default::default()
    };
    let whatif_req = ibkr_tws::Request::PlaceOrder {
        order_id: 10,
        contract: good_contract.clone(),
        action: TwsOrderAction::Buy,
        order_type: "LMT".to_owned(),
        total_quantity_decimal: "5".to_owned(),
        limit_price_decimal: Some("0.47".to_owned()),
        tif: "GTC".to_owned(),
        account: Some("DUR416015".to_owned()),
        what_if: true,
    };
    assert_eq!(
        whatif_req.operation_kind(),
        NormalizedOperationKind::PreviewMargin
    );
    assert!(!whatif_req.operation_kind().writes_log());
    assert!(whatif_req.to_v228_payload().is_ok());

    let live_ibkr_req = ibkr_tws::Request::PlaceOrder {
        order_id: 11,
        contract: good_contract,
        action: TwsOrderAction::Buy,
        order_type: "LMT".to_owned(),
        total_quantity_decimal: "5".to_owned(),
        limit_price_decimal: Some("0.47".to_owned()),
        tif: "GTC".to_owned(),
        account: Some("DUR416015".to_owned()),
        what_if: false,
    };
    assert_eq!(
        live_ibkr_req.operation_kind(),
        NormalizedOperationKind::CreateOrder
    );
    assert!(live_ibkr_req.operation_kind().writes_log());
    assert!(live_ibkr_req.to_v228_payload().is_ok());

    let start_api = ibkr_tws::Request::StartApi {
        client_id: 42,
        optional_capabilities: String::new(),
    }
    .to_v228_payload()
    .expect("startApi");
    assert_eq!(&start_api[..4], &271u32.to_be_bytes());

    // ForecastEx S3 XML parser & CME FTP NLST selector (zero regex).
    assert!(ForecastExRequest::DailyPrices {
        date_yyyymmdd: "2026-12-06".to_owned()
    }
    .to_http()
    .is_err());
    let s3_xml = br#"<ListBucketResult><IsTruncated>true</IsTruncated><NextContinuationToken>tok-2</NextContinuationToken><Contents><Key>daily_pairs/20261207.csv</Key></Contents><Contents><Key>product_filings/COMCO.pdf</Key></Contents></ListBucketResult>"#;
    let s3_list = catalog_sources::parse_s3_list_bucket_xml(s3_xml).expect("valid s3 xml");
    assert!(s3_list.is_truncated);
    assert_eq!(s3_list.next_continuation_token.as_deref(), Some("tok-2"));
    assert_eq!(
        s3_list.keys,
        vec![
            "daily_pairs/20261207.csv".to_owned(),
            "product_filings/COMCO.pdf".to_owned()
        ]
    );

    let nlst =
        b"CME.EventContracts.20261204.csv\r\nCME.EventContracts.20261207.csv\r\nREADME.txt\r\n";
    let entries = catalog_sources::parse_ftp_nlst_entries(nlst).expect("nlst");
    assert_eq!(
        catalog_sources::select_latest_cme_event_contracts(&entries).as_deref(),
        Some("CME.EventContracts.20261207.csv")
    );
    assert_eq!(
        CmeFtpRequest::EventContractsCsv {
            date_yyyymmdd: "20261204".to_owned()
        }
        .remote_path()
        .expect("cme path"),
        "/fprf/csv/CME.EventContracts.20261204.csv"
    );

    // HTTP response tree & CSV row tree feed exact::tree::Builder directly.
    let http_tree = http_response_to_tree(
        200,
        &[
            ("Content-Type".to_owned(), "application/json".to_owned()),
            ("X-Custom".to_owned(), "a".to_owned()),
            ("x-custom".to_owned(), "b".to_owned()),
        ],
        |b| parse_json_into(br#"{"price":"0.10000000000000001"}"#, b),
    );
    assert!(!tree_contains_refused(&http_tree));
    assert_eq!(read_str(&http_tree, &["status"]), "200");
    assert_eq!(
        read_str(&http_tree, &["headers", "content-type"]),
        "application/json"
    );
    assert_eq!(
        read_str(&http_tree, &["body", "price"]),
        "0.10000000000000001"
    );

    let doc_tree = primary_sources::project_http_document_tree(
        200,
        &[("Content-Type".to_owned(), "application/pdf".to_owned())],
        b"%PDF-1.7 opaque binary \xff\xfe",
        Some("0123456789abcdef"),
    );
    assert!(!tree_contains_refused(&doc_tree));
    assert_eq!(read_str(&doc_tree, &["body", "sha256"]), "0123456789abcdef");

    let csv_tree = catalog_sources::csv_row_to_tree(
        &["pair_id".to_owned(), "side".to_owned()],
        &["P1".to_owned(), "YES".to_owned()],
    );
    assert_eq!(read_str(&csv_tree, &["pair_id"]), "P1");

    // Complete MECE WireEncoding projection across Csv, S3ListXml, FtpNlst, OpaqueDocument +
    // zero-regex URL query updater + unbounded iterative JSON depth (>300 levels).
    let csv_doc_tree = project_encoding_tree(WireEncoding::Csv, b"a,b\n1,2\n3,4\n");
    assert!(!tree_contains_refused(&csv_doc_tree));
    let xml_doc_tree = project_encoding_tree(WireEncoding::S3ListXml, s3_xml);
    assert!(!tree_contains_refused(&xml_doc_tree));
    let nlst_doc_tree = project_encoding_tree(WireEncoding::FtpNlst, nlst);
    assert!(!tree_contains_refused(&nlst_doc_tree));
    let opaque_tree = project_encoding_tree(WireEncoding::OpaqueDocument, b"\xff\xfe\x00pdf");
    assert!(!tree_contains_refused(&opaque_tree));
    assert_eq!(read_str(&opaque_tree, &["byteLength"]), "6");

    let updated = target_with_query_updates(
        "/v3/products?product_type=FUTURE&limit=250&offset=500",
        &[("offset", "750".to_owned())],
    );
    assert_eq!(
        updated,
        "/v3/products?product_type=FUTURE&limit=250&offset=750"
    );
    assert_eq!(
        parse_query(&updated),
        vec![
            ("product_type".to_owned(), "FUTURE".to_owned()),
            ("limit".to_owned(), "250".to_owned()),
            ("offset".to_owned(), "750".to_owned()),
        ]
    );

    let mut deep_json = String::new();
    for _ in 0..320 {
        deep_json.push('[');
    }
    deep_json.push('1');
    for _ in 0..320 {
        deep_json.push(']');
    }
    assert!(codec::json::parse_value(deep_json.as_bytes()).is_ok());
    let deep_tree = parse_json_tree(deep_json.as_bytes());
    assert!(!tree_contains_refused(&deep_tree));
}

#[test]
fn negative_controls_fail_for_their_stated_reasons() {
    // 1. Duplicate JSON keys (including escaped `\u0074ype` colliding with `type`) MUST be refused
    //    both in `codec::json` and in `codec::tree::parse_json_tree` (`exact::tree::Kind::Refused`).
    let dup = br#"{"type":"ticker","\u0074ype":"trade","msg":{}}"#;
    assert_eq!(
        kalshi_ws_v2::decode(dup),
        Err(Refusal::Json(JsonFault::DuplicateKey("type".to_owned())))
    );
    let dup_tree = parse_json_tree(dup);
    assert!(dup_tree.kind(dup_tree.root()) == Some(Kind::Refused));
    assert!(tree_contains_refused(&dup_tree));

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
    bad_sbe[4..6].copy_from_slice(&2u16.to_le_bytes());
    bad_sbe[6..8].copy_from_slice(&1u16.to_le_bytes());
    assert!(matches!(
        kalshi_ws_sbe_v1::decode(&bad_sbe),
        Err(Refusal::BadFraming {
            part: "sbe_header",
            ..
        })
    ));
    assert!(tree_contains_refused(&project_wire_tree("sbe", &[1, 2, 3])));

    // 4. IBKR TWS unknown canonical ID & truncated frames MUST be refused.
    let unknown_tws = 999u32.to_be_bytes();
    assert_eq!(
        ibkr_tws::decode_v228(&unknown_tws),
        Err(Refusal::UnknownVariant {
            field: "tws.canonicalMsgId",
            value: "799".to_owned()
        })
    );
    assert!(tree_contains_refused(&project_wire_tree(
        "tws_proto",
        &unknown_tws
    )));
    assert!(tree_contains_refused(&project_wire_tree(
        "tws_proto",
        &[0, 0]
    )));
    assert!(tree_contains_refused(&project_wire_tree(
        "ntp_v4", &[0u8; 12]
    )));

    // 5. Exact decimal-token preservation: `0.1` and `0.10000000000000001` survive verbatim into
    //    both `codec::json` and `exact::tree::Tree`.
    let d1 = parse_object(br#"{"settlement": 0.1, "slug": "a"}"#).expect("d1");
    let d2 = parse_object(br#"{"settlement": 0.10000000000000001, "slug": "a"}"#).expect("d2");
    assert_eq!(d1.req_number_string("settlement").expect("s1"), "0.1");
    assert_eq!(
        d2.req_number_string("settlement").expect("s2"),
        "0.10000000000000001"
    );
    assert_ne!(d1, d2);
    let t1 = parse_json_tree(br#"{"settlement": 0.1}"#);
    let t2 = parse_json_tree(br#"{"settlement": 0.10000000000000001}"#);
    assert_eq!(read_str(&t1, &["settlement"]), "0.1");
    assert_eq!(read_str(&t2, &["settlement"]), "0.10000000000000001");
    assert!(t1 != t2);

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

    // 6. Strict RFC 8259 syntax controls refused in both `json` and `exact::tree::Tree`.
    for bad in [
        br#"{"n": 01}"#.as_slice(),
        br#"{"s": "\uD800"}"#.as_slice(),
        br#"{"a": 1} trailing"#.as_slice(),
    ] {
        assert!(matches!(
            parse_object(bad),
            Err(Refusal::Json(JsonFault::Syntax(_)))
        ));
        let bad_tree = parse_json_tree(bad);
        assert!(bad_tree.kind(bad_tree.root()) == Some(Kind::Refused));
    }
}
