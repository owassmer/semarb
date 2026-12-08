//! Exhaustive verification of every session grammar in `codec` against:
//! 1. Every archived fixture in `rows/evidence/fixtures/`, read by the grammar its channel's
//!    description states in `rows/compiled/pure.json`, found by the channel's whole name, into
//!    the canonical `exact::tree::Node` value type.
//! 2. Every top-level venue fixture through its typed session grammar projection.
//! 3. Unified `Request::to_http()` / `Request::to_v228_payload()` forms (reads, previews, and
//!    log-writing order/quote encoders carrying `NormalizedOperationKind` & `writes_log`).
//! 4. The S3 bucket listing, the publishers' CSV files as archived, the CME FTP `NLST` selector,
//!    HTTP response trees, and explicit failing controls (duplicate JSON keys, truncated
//!    SBE/TWS/NTP frames, unknown closed variants).

use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use exact::text::Text;
use exact::tree::{held_under, Held, Node, Segment};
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
use codec::rows_description::LoadedCatalog;
use codec::tree::{
    http_response_node, node_has_duplicate_keys, parse_json_node, slice_ibkr_datetime_node,
    slice_iso_date_node, slice_rfc3339_node,
};
use codec::{
    aws_s3, parse_query, percent_decode, project_grammar_node, target_with_query_updates,
    NormalizedOperationKind, Refusal, SourceInstant,
};

fn catalog() -> LoadedCatalog {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/compiled/pure.json");
    let bytes = fs::read(&path).expect("rows/compiled/pure.json is in the tree");
    LoadedCatalog::from_json_bytes(&bytes).expect("the compiled catalog is in force")
}

/// The bytes of a publisher's document as archived, found by its key in the sources manifest.
fn source_document(doc_key: &str) -> Vec<u8> {
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/sources");
    let manifest: Value =
        serde_json::from_slice(&fs::read(sources.join("manifest.json")).expect("manifest"))
            .expect("manifest is JSON");
    let documents = manifest["documents"].as_array().expect("documents");
    let Some(document) = documents.iter().find(|d| d["doc_key"] == doc_key) else {
        panic!("the manifest has no document {doc_key}");
    };
    fs::read(sources.join(document["file"].as_str().expect("file"))).expect("document bytes")
}

/// The token at `path` under `root`.
fn token_at<'a>(root: &'a Node, path: &[Segment]) -> &'a [u8] {
    match root.follow(path) {
        Some(Node::Text { bytes } | Node::Number { bytes }) => bytes.bytes(),
        Some(Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null) | None => {
            panic!("expected a token")
        }
    }
}

/// The grammar a fixture's channel is written in: its reader, found by the channel's whole name.
fn grammar_of(catalog: &LoadedCatalog, w: &Value) -> String {
    let origin = w["origin"].as_str().expect("a fixture states its origin");
    let channel = w["channel"].as_str().expect("a fixture states its channel");
    match catalog.received_channel(origin, channel) {
        Some(meta) => meta.grammar.clone(),
        None => panic!("the catalog holds no channel {origin} | {channel}"),
    }
}

/// Every value a JSON document holds under a member of this name, at any depth.
fn under_key<'a>(document: &'a Value, key: &str) -> Vec<&'a Value> {
    fn walk<'a>(value: &'a Value, key: &str, out: &mut Vec<&'a Value>) {
        match value {
            Value::Object(members) => {
                for (name, held) in members {
                    if name.as_str() == key {
                        out.push(held);
                    }
                    walk(held, key, out);
                }
            }
            Value::Array(items) => {
                for item in items {
                    walk(item, key, out);
                }
            }
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
    let mut out = Vec::new();
    walk(document, key, &mut out);
    out
}

/// Every text a JSON document holds as a value, at any depth.
fn texts_in(document: &Value) -> Vec<&str> {
    fn walk<'a>(value: &'a Value, out: &mut Vec<&'a str>) {
        match value {
            Value::Object(members) => {
                for held in members.values() {
                    walk(held, out);
                }
            }
            Value::Array(items) => {
                for item in items {
                    walk(item, out);
                }
            }
            Value::String(text) => out.push(text),
            Value::Null | Value::Bool(_) | Value::Number(_) => {}
        }
    }
    let mut out = Vec::new();
    walk(document, &mut out);
    out
}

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

fn read_str<'a>(root: &'a Node, keys: &[&str]) -> &'a str {
    let path: Vec<Segment> = keys.iter().map(|k| key_seg(k)).collect();
    match root.follow(&path) {
        Some(node) => match node {
            Node::Text { bytes } | Node::Number { bytes } => {
                std::str::from_utf8(bytes.bytes()).expect("valid utf8 token")
            }
            Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null => {
                panic!("expected text/number token at {:?}", keys)
            }
        },
        None => panic!("expected Node at {:?}, got None", keys),
    }
}

fn nodes_equal(a: &Node, b: &Node) -> bool {
    match (a, b) {
        (Node::Object { members: ma }, Node::Object { members: mb }) => {
            ma.len() == mb.len()
                && ma
                    .iter()
                    .zip(mb.iter())
                    .all(|(x, y)| x.key == y.key && nodes_equal(&x.value, &y.value))
        }
        (Node::Array { items: ia }, Node::Array { items: ib }) => {
            ia.len() == ib.len() && ia.iter().zip(ib.iter()).all(|(x, y)| nodes_equal(x, y))
        }
        (Node::Text { bytes: ba }, Node::Text { bytes: bb })
        | (Node::Number { bytes: ba }, Node::Number { bytes: bb }) => ba == bb,
        (Node::Flag { value: va }, Node::Flag { value: vb }) => va == vb,
        (Node::Null, Node::Null) => true,
        _ => false,
    }
}

#[test]
fn every_fixture_projects_cleanly_into_exact_tree() {
    let root = fixtures_root();
    let mut files = Vec::new();
    collect_json_files(&root, &root, &mut files);
    files.sort();
    // The count is of the tree as committed, so that a walk that finds fewer is seen.
    assert_eq!(files.len(), 119, "expected all 119 archived fixtures");

    let mut binary_checked = 0usize;
    let mut json_checked = 0usize;

    let catalog = catalog();
    for rel in &files {
        let w = load_fixture_json(rel);
        let origin = w["origin"].as_str().expect("a fixture states its origin");
        let channel = w["channel"].as_str().expect("a fixture states its channel");
        // The reader is the grammar the channel's description states, found by the channel's
        // whole name. A fixture of a channel the catalog does not hold has no reader.
        let Some(meta) = catalog.received_channel(origin, channel) else {
            panic!("fixture {rel}: the catalog holds no channel {origin} | {channel}");
        };
        let bytes = if w.get("payload_b64").is_some() {
            binary_checked += 1;
            payload_b64_bytes(&w)
        } else {
            json_checked += 1;
            payload_bytes(&w)
        };
        // A unit that is the first its session received is the reply to the session's opening,
        // read by that place, which the fixture states, and by nothing in its bytes.
        let first_received = w.get("received_unit").and_then(|n| n.as_u64()) == Some(1);
        let read = if first_received {
            codec::project_handshake_node(&meta.grammar, &bytes)
        } else {
            project_grammar_node(&meta.grammar, &bytes)
        };
        let tree = match read {
            Ok(n) => n,
            Err(e) => panic!(
                "fixture {rel} is not of its channel's grammar {}: {e}",
                meta.grammar
            ),
        };

        assert!(
            !node_has_duplicate_keys(&tree),
            "fixture {rel} contained duplicate object keys"
        );
        assert!(
            matches!(tree, Node::Object { .. } | Node::Array { .. }),
            "fixture {rel}: a frame's root is an object or an array (Pyth Hermes replies with an array)"
        );

        // Spot-verify raw-byte decoding on key binary fixtures (proving ZERO decoded_wire_fields reliance).
        match rel.as_str() {
            "kalshi/catalog/sbe_pyth_value.json" => {
                // The frame's first 24 bytes, read by hand: block length 57, template 34,
                // schema 1, version 1, then `sid` 2 and `seq` 1, each eight bytes little-endian.
                assert_eq!(read_str(&tree, &["templateId"]), "34");
                assert_eq!(read_str(&tree, &["sid"]), "2");
                assert_eq!(read_str(&tree, &["seq"]), "1");
                assert!(!read_str(&tree, &["sourceTsMs"]).is_empty());
            }
            "kalshi/sbe_orderbook_snapshot.json" => {
                assert_eq!(read_str(&tree, &["templateId"]), "1");
                assert!(!read_str(&tree, &["marketTicker"]).is_empty());
            }
            "kalshi/sbe_cfbenchmarks_5hz.json" => {
                assert_eq!(read_str(&tree, &["templateId"]), "33");
                assert!(!read_str(&tree, &["indexId"]).is_empty());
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
                // The account and the execution's identifier are members of the frame's
                // `execution` message, and the tree holds them where the frame does.
                assert_eq!(read_str(&tree, &["canonicalMsgId"]), "11");
                assert_eq!(read_str(&tree, &["execution", "account"]), "DUR416015");
                assert!(!read_str(&tree, &["execution", "execId"]).is_empty());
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
            }
            "kalshi/catalog/ws_pyth_value.json" => {
                let p = kalshi_ws_v2::decode(&payload_bytes(&w)).expect(rel);
                assert!(matches!(p.kind, KKind::PythValue { .. }));
            }
            _ => {}
        }
    }

    assert_eq!(
        (binary_checked, json_checked),
        (27, 92),
        "the 119 fixtures are 27 of raw bytes and 92 of JSON"
    );

    // What a fixture establishes under the descriptions in force is the count's question, and
    // the count is `intake`'s, on the tape. Here a fixture is held to its codec alone.

    // Spot-check exact verbatim tokens on Coinbase, ForecastEx, and NWS + ForecastEx CSV & S3 XML & CME FTP via project_grammar_node!
    let cb_l2 = load_fixture_json("coinbase/ws_l2_update_cde.json");
    let cb_node =
        project_grammar_node(coinbase_ws_advanced::GRAMMAR_PUBLIC, &payload_bytes(&cb_l2))
            .expect("cb_l2 node");
    assert_eq!(read_str(&cb_node, &["timestamp", "year"]), "2026");
    assert_eq!(read_str(&cb_node, &["timestamp", "month"]), "12");
    assert_eq!(read_str(&cb_node, &["timestamp", "day"]), "07");
    assert_eq!(read_str(&cb_node, &["timestamp", "hour"]), "03");
    assert_eq!(read_str(&cb_node, &["timestamp", "minute"]), "20");
    assert_eq!(read_str(&cb_node, &["timestamp", "second"]), "40.253275681");
    assert_eq!(read_str(&cb_node, &["timestamp", "offsetDirection"]), "Z");
    // `Z` writes universal time, and the frame states no offset hours or minutes.
    assert!(cb_node
        .follow(&[key_seg("timestamp"), key_seg("offsetHours")])
        .is_none());
    assert!(cb_node
        .follow(&[key_seg("timestamp"), key_seg("offsetMinutes")])
        .is_none());

    // ForecastEx's pairs file for 6 December as published, read whole by its grammar. Its first
    // row's `pair_time` is `2026-12-05T16:15:17.204388944-06:00`.
    let fx_pairs = project_grammar_node(
        catalog_sources::GRAMMAR_FORECASTEX_S3,
        &source_document("forecastex_s3_pairs_20261206"),
    )
    .expect("the pairs file");
    let first_pair_time = |key: &str| {
        token_at(
            &fx_pairs,
            &[
                key_seg("rows"),
                Segment::Position { position: 0 },
                key_seg("pair_time"),
                key_seg(key),
            ],
        )
        .to_vec()
    };
    assert_eq!(first_pair_time("second"), b"17.204388944");
    assert_eq!(first_pair_time("offsetDirection"), b"-");
    assert_eq!(first_pair_time("offsetHours"), b"06");
    assert_eq!(first_pair_time("offsetMinutes"), b"00");

    let fx_csv = b"event_contract,subtype,date,expiration_date,settlement_price\nACD_1226_432.0,YES,2026-12-07,2026-12-31T17:00:00-06:00,0.45\n";
    let fx_csv_node =
        project_grammar_node(catalog_sources::GRAMMAR_FORECASTEX_S3, fx_csv).expect("fx csv node");
    match fx_csv_node.follow(&[
        key_seg("rows"),
        Segment::Position { position: 0 },
        key_seg("expiration_date"),
        key_seg("offsetDirection"),
    ]) {
        Some(Node::Text { bytes }) => assert_eq!(bytes.bytes(), b"-"),
        Some(
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null,
        )
        | None => panic!("expected ForecastEx CSV sliced offsetDirection text token"),
    }

    let fx_xml = b"<ListBucketResult><IsTruncated>false</IsTruncated><Contents><Key>prices/daily_prices_20261207.csv</Key></Contents></ListBucketResult>";
    let fx_listing = project_grammar_node(aws_s3::GRAMMAR_LIST_OBJECTS_V2, fx_xml)
        .expect("the bucket's listing");
    assert_eq!(
        token_at(
            &fx_listing,
            &[
                key_seg("Contents"),
                Segment::Position { position: 0 },
                key_seg("Key")
            ]
        ),
        b"prices/daily_prices_20261207.csv"
    );
    // An FTP transfer is read with the command that opened it, and by no other route.
    let _cme_nlst = codec::project_transfer_node(
        catalog_sources::GRAMMAR_CME_FTP,
        "NLST",
        "/fprf/csv",
        b"CME.EventContracts.20261207.csv\r\n",
    )
    .expect("cme nlst node");
    let csv = b"Exch,PFCode,GBX_ID,Period,CallPut\nCBT,ECD10,42281364,20261207,C\n";
    let _cme_csv = codec::project_transfer_node(
        catalog_sources::GRAMMAR_CME_FTP,
        "RETR",
        "/fprf/csv/CME.EventContracts.20261207.csv",
        csv,
    )
    .expect("cme csv node");
    assert!(project_grammar_node(catalog_sources::GRAMMAR_CME_FTP, csv).is_err());
    assert!(codec::project_transfer_node(
        catalog_sources::GRAMMAR_CME_FTP,
        "RETR",
        "/fprf/csv/cmeg.fut.prf.csv.zip",
        csv,
    )
    .is_err());

    let nws_obs = load_fixture_json("sources/nws_knyc_observation.json");
    let nws_node = project_grammar_node(primary_sources::GRAMMAR_NWS_API, &payload_bytes(&nws_obs))
        .expect("nws node");
    assert_eq!(
        read_str(&nws_node, &["properties", "timestamp", "offsetDirection"]),
        "+"
    );

    // Pure compute-nothing slicing proof: syntactically valid RFC 3339 with leap second `:60` or
    // calendar-invalid day `02-30` slices verbatim into tokens so `exact` judges calendar ranges;
    // empty string `""` or syntactically malformed date-time returns `Err(Refusal::BadFraming)`
    // (whole-frame refusal, zero partial trees).
    assert!(matches!(
        project_grammar_node(
            coinbase_ws_advanced::GRAMMAR_PUBLIC,
            br#"{"channel":"heartbeats","timestamp":""}"#,
        ),
        Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            ..
        })
    ));
    let leap_sliced =
        slice_rfc3339_node("2026-02-30T23:59:60.0000000001Z").expect("leap syntax slices");
    assert_eq!(read_str(&leap_sliced, &["day"]), "30");
    assert_eq!(read_str(&leap_sliced, &["second"]), "60.0000000001");
    assert!(matches!(
        slice_rfc3339_node("not-a-timestamp"),
        Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            ..
        })
    ));

    let iso_d = slice_iso_date_node("0000-02-29").expect("iso date slices");
    assert_eq!(read_str(&iso_d, &["year"]), "0000");
    assert_eq!(read_str(&iso_d, &["day"]), "29");

    let ibkr_dt =
        slice_ibkr_datetime_node("20261207  14:20:05 America/New_York").expect("ibkr dt slices");
    assert_eq!(read_str(&ibkr_dt, &["year"]), "2026");
    assert_eq!(read_str(&ibkr_dt, &["second"]), "05");
    assert_eq!(read_str(&ibkr_dt, &["zone"]), "America/New_York");
}

#[test]
fn every_top_level_venue_fixture_decodes_typed_grammars() {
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
        74,
        "expected all 74 top-level captured fixtures"
    );

    let catalog = catalog();
    for rel in &files {
        let w = load_fixture_json(rel);
        // A fixture's typed reader is its channel's grammar, found by the channel's whole name.
        let grammar = grammar_of(&catalog, &w);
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
            "ibkr/tws_v187_handshake.json" | "ibkr/tws_v228_handshake.json" => {
                ibkr_tws::project_handshake_node(&payload_b64_bytes(&w)).expect(rel);
                // By its place alone: the same bytes later in a session are no unit of the
                // grammar's.
                assert!(
                    ibkr_tws::project_node(&payload_b64_bytes(&w)).is_err(),
                    "{rel}"
                );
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
                // The fixture is the reply as Kalshi sent it: a page of two markets.
                let page = kalshi_rest_v2::decode_markets_page(&payload_bytes(&w)).expect(rel);
                assert_eq!(page.markets.len(), 2);
                for m in &page.markets {
                    assert!(!m.ticker.is_empty());
                    assert!(!m.pull_references.is_empty());
                }
            }
            "kalshi/sbe_cfbenchmarks_5hz.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.template, SbeTemplate::CfBenchmarksValue5Hz);
                assert_eq!(p.sid, 2);
                assert_eq!(p.seq, Some(1));
            }
            "kalshi/sbe_orderbook_delta.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                // By hand from the frame's header: `sid` 1, `seq` 4.
                assert_eq!(p.template, SbeTemplate::OrderbookDelta);
                assert_eq!(p.sid, 1);
                assert_eq!(p.seq, Some(4));
            }
            "kalshi/sbe_orderbook_delta_no.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                assert_eq!(p.template, SbeTemplate::OrderbookDelta);
            }
            "kalshi/sbe_orderbook_snapshot.json" => {
                let p = kalshi_ws_sbe_v1::decode(&payload_b64_bytes(&w)).expect(rel);
                // By hand from the frame's header: `sid` 1, `seq` 1.
                assert_eq!(p.template, SbeTemplate::OrderbookSnapshot);
                assert_eq!(p.sid, 1);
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
            rel_k if grammar == kalshi_ws_v2::GRAMMAR => {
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
            rel_p
                if grammar == pmus_ws_retail::GRAMMAR_MARKETS
                    || grammar == pmus_ws_retail::GRAMMAR_PRIVATE =>
            {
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

/// The publishers' CSV files as archived, read a row at a time by the typed row readers the
/// recorder uses: ForecastEx's prices and pairs for 6 December and CME's event contracts for
/// 4 December. The expected values are the files' first data rows as written.
#[test]
fn the_publishers_csv_files_read_row_by_row() {
    let first_row = |doc_key: &str| {
        let bytes = source_document(doc_key);
        let text = std::str::from_utf8(&bytes).expect("a CSV file is UTF-8");
        let mut lines = text.lines();
        let headers =
            catalog_sources::parse_csv_line(lines.next().expect("a header")).expect("header");
        catalog_sources::csv_row_map(&headers, lines.next().expect("a first row"))
            .expect("first row")
    };
    let price = catalog_sources::project_forecastex_daily_price(&first_row(
        "forecastex_s3_prices_20261206",
    ))
    .expect("a daily price row");
    assert_eq!(price.event_contract, "ACD_1226_432.0");
    assert_eq!(price.subtype, ForecastExSide::Yes);
    assert_eq!(price.settlement_price.as_deref(), Some("0.06"));
    let pair = catalog_sources::project_forecastex_pair(&first_row("forecastex_s3_pairs_20261206"))
        .expect("a pair row");
    assert_eq!(pair.pair_id, "E4NY0SKJPGNC");
    assert_eq!(pair.event_contract, "UHLAX_120526_65");
    assert_eq!(pair.quantity, "100");
    let contract =
        catalog_sources::project_cme_event_contract(&first_row("cme_ftp_event_contracts_20261204"))
            .expect("an event contract row");
    assert_eq!(contract.exchange, "CBT");
    assert_eq!(contract.pf_code, "ECD10");
    assert_eq!(contract.gbx_id, "42281364");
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
        channel: KChannel::PythValue {
            underlying_tickers: Some(vec!["all".to_owned()]),
        },
    }
    .to_json_bytes()
    .expect("pyth_value subscribe");
    let pyth: Value = serde_json::from_slice(&pyth_bytes).expect("json");
    assert_eq!(
        under_key(&pyth, "channels"),
        [&serde_json::json!(["pyth_value"])]
    );
    assert_eq!(
        under_key(&pyth, "underlying_tickers"),
        [&serde_json::json!(["all"])]
    );

    assert!(kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::OrderbookDelta {
            market_tickers: Vec::new(),
            update_interval_ms: UpdateIntervalMs::Ms100,
            use_yes_price: true,
        },
    }
    .to_json_bytes()
    .is_err());

    let ob_yes = kalshi_ws_v2::Request::Subscribe {
        id: one,
        channel: KChannel::OrderbookDelta {
            market_tickers: vec!["KXBTC15M-TEST".to_owned()],
            update_interval_ms: UpdateIntervalMs::Ms0,
            use_yes_price: true,
        },
    }
    .to_json_bytes()
    .expect("orderbook_delta subscribe");
    assert_eq!(
        parse_object(&ob_yes)
            .expect("json")
            .req_obj("params")
            .expect("params")
            .req_bool("use_yes_price"),
        Ok(true)
    );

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
    let k_query = parse_query(&k_get.target()).expect("the target's query");
    assert!(k_query.contains(&("tickers".to_owned(), "KXBTC15M-1,KXBTC15M-2".to_owned())));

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
    let pmus_body: Value = serde_json::from_slice(&pmus_create.body).expect("json");
    assert_eq!(under_key(&pmus_body, "reduceOnly"), [&Value::Bool(true)]);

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
    let pmus_priv: Value = serde_json::from_slice(&pmus_priv).expect("json");
    assert!(texts_in(&pmus_priv).contains(&"SUBSCRIPTION_TYPE_RFQ"));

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

    // The S3 bucket listing and the CME FTP NLST selector.
    assert!(ForecastExRequest::DailyPrices {
        date_yyyymmdd: "2026-12-06".to_owned()
    }
    .to_http()
    .is_err());
    let s3_xml = br#"<ListBucketResult><IsTruncated>true</IsTruncated><NextContinuationToken>tok-2</NextContinuationToken><Contents><Key>daily_pairs/20261207.csv</Key></Contents><Contents><Key>product_filings/COMCO.pdf</Key></Contents></ListBucketResult>"#;
    let s3_list = aws_s3::listing(s3_xml).expect("a listing");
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

    // HTTP response tree & CSV row tree build exact::tree::Node directly.
    let http_tree = http_response_node(
        200,
        &[
            ("Content-Type".to_owned(), "application/json".to_owned()),
            ("X-Custom".to_owned(), "a".to_owned()),
            ("x-custom".to_owned(), "b".to_owned()),
        ],
        parse_json_node(br#"{"price":"0.10000000000000001"}"#).expect("http body json"),
    );
    assert_eq!(read_str(&http_tree, &["status"]), "200");
    assert_eq!(
        read_str(&http_tree, &["headers", "content-type"]),
        "application/json"
    );
    assert_eq!(
        read_str(&http_tree, &["body", "price"]),
        "0.10000000000000001"
    );

    let doc_tree = primary_sources::project_http_document_node(
        200,
        &[("Content-Type".to_owned(), "application/pdf".to_owned())],
        b"%PDF-1.7 opaque binary \xff\xfe",
        Some("0123456789abcdef"),
    );
    assert_eq!(read_str(&doc_tree, &["body", "sha256"]), "0123456789abcdef");

    let csv_tree = catalog_sources::csv_row_to_node(
        &["pair_id".to_owned(), "side".to_owned()],
        &["P1".to_owned(), "YES".to_owned()],
    )
    .expect("csv row node");
    assert_eq!(read_str(&csv_tree, &["pair_id"]), "P1");

    // Each document reader, the URL query updater, and JSON nested past 300 levels.
    let _csv_doc_tree = catalog_sources::project_csv_node(b"a,b\n1,2\n3,4\n").expect("csv doc");
    let _xml_doc_tree = aws_s3::project_list_objects_v2_node(s3_xml).expect("s3 listing");
    let _nlst_doc_tree = catalog_sources::project_ftp_nlst_node(nlst).expect("ftp nlst doc");
    let opaque_tree = primary_sources::project_opaque_bytes_node(b"\xff\xfe\x00pdf");
    assert_eq!(read_str(&opaque_tree, &["byteLength"]), "6");

    let updated = target_with_query_updates(
        "/v3/products?product_type=FUTURE&limit=250&offset=500",
        &[("offset", "750".to_owned())],
    )
    .expect("valid query update");
    assert_eq!(
        updated,
        "/v3/products?product_type=FUTURE&limit=250&offset=750"
    );
    assert_eq!(
        parse_query(&updated).expect("valid query"),
        vec![
            ("product_type".to_owned(), "FUTURE".to_owned()),
            ("limit".to_owned(), "250".to_owned()),
            ("offset".to_owned(), "750".to_owned()),
        ]
    );
    assert_eq!(percent_decode("BTC%2DUSD"), Ok("BTC-USD".to_owned()));

    // Coinbase live production nested `pagination` object (`has_next` + `next_cursor`).
    let cb_nested_page = coinbase_rest_v3::decode_products_page(
        br#"{
            "products": [{"product_id": "BIP-20DEC30-CDE", "product_type": "FUTURE"}],
            "num_products": 1,
            "pagination": {"prev_cursor": "", "next_cursor": "cursor-p2", "has_next": true, "has_prev": false}
        }"#,
    )
    .expect("coinbase nested pagination page");
    assert_eq!(cb_nested_page.products.len(), 1);
    assert_eq!(cb_nested_page.has_next, Some(true));
    assert_eq!(cb_nested_page.cursor.as_deref(), Some("cursor-p2"));

    let mut deep_json = String::new();
    for _ in 0..320 {
        deep_json.push('[');
    }
    deep_json.push('1');
    for _ in 0..320 {
        deep_json.push(']');
    }
    assert!(codec::json::parse_value(deep_json.as_bytes()).is_ok());
    let _deep_tree = parse_json_node(deep_json.as_bytes()).expect("deep json node");
}

#[test]
fn negative_controls_fail_for_their_stated_reasons() {
    // 1. Duplicate JSON keys (including escaped `\u0074ype` colliding with `type`):
    //    - `codec::json` refuses the object with `DuplicateKey("type")`;
    //    - `exact::tree::Node` (§2) preserves both members as written so `held_under` reports
    //      `Held::Twice` and `follow(&[Key("type")])` returns `None`, while sibling keys remain
    //      addressable via `follow`.
    let dup = br#"{"type":"ticker","\u0074ype":"trade","msg":{"ok":"1"}}"#;
    assert_eq!(
        kalshi_ws_v2::decode(dup),
        Err(Refusal::Json(JsonFault::DuplicateKey("type".to_owned())))
    );
    let dup_tree = parse_json_node(dup).expect("duplicate-key JSON builds whole Node per §2");
    assert!(node_has_duplicate_keys(&dup_tree));
    match &dup_tree {
        Node::Object { members } => {
            assert!(matches!(held_under(members, b"type"), Held::Twice));
        }
        Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => panic!("expected Object root"),
    }
    assert!(dup_tree.follow(&[key_seg("type")]).is_none());
    assert_eq!(read_str(&dup_tree, &["msg", "ok"]), "1");

    // 1b. Strict percent_decode refuses invalid UTF-8 and malformed `%` escapes (zero fallback).
    assert_eq!(percent_decode("%FF%FE"), Err(Refusal::InvalidUtf8));
    assert!(matches!(
        percent_decode("abc%2"),
        Err(Refusal::BadFraming {
            part: "percent_encoding",
            ..
        })
    ));
    assert!(matches!(
        percent_decode("abc%ZZ"),
        Err(Refusal::BadFraming {
            part: "percent_encoding",
            ..
        })
    ));
    assert_eq!(
        parse_query("/v1/markets?cursor=%FF%FE"),
        Err(Refusal::InvalidUtf8)
    );
    assert_eq!(
        target_with_query_updates("/v1/markets?cursor=%FF%FE", &[("limit", "10".to_owned())]),
        Err(Refusal::InvalidUtf8)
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
    bad_sbe[4..6].copy_from_slice(&2u16.to_le_bytes());
    bad_sbe[6..8].copy_from_slice(&1u16.to_le_bytes());
    assert!(matches!(
        kalshi_ws_sbe_v1::decode(&bad_sbe),
        Err(Refusal::BadFraming {
            part: "sbe_header",
            ..
        })
    ));
    assert!(kalshi_ws_sbe_v1::project_node(&[1, 2, 3]).is_err());

    // 4. IBKR TWS unknown canonical ID & truncated frames MUST be refused.
    let unknown_tws = 999u32.to_be_bytes();
    assert_eq!(
        ibkr_tws::decode_v228(&unknown_tws),
        Err(Refusal::UnknownVariant {
            field: "tws.canonicalMsgId",
            value: "799".to_owned()
        })
    );
    assert!(matches!(
        ibkr_tws::project_node(&unknown_tws),
        Err(Refusal::UnknownVariant {
            field: "tws.canonicalMsgId",
            ref value,
        }) if value == "799"
    ));
    assert!(ibkr_tws::project_node(&[0, 0]).is_err());
    assert!(primary_sources::project_ntp_v4_node(&[0u8; 12]).is_err());

    // 5. Exact decimal-token preservation: `0.1` and `0.10000000000000001` survive verbatim into
    //    both `codec::json` and `exact::tree::Node`.
    let d1 = parse_object(br#"{"settlement": 0.1, "slug": "a"}"#).expect("d1");
    let d2 = parse_object(br#"{"settlement": 0.10000000000000001, "slug": "a"}"#).expect("d2");
    assert_eq!(d1.req_number_string("settlement").expect("s1"), "0.1");
    assert_eq!(
        d2.req_number_string("settlement").expect("s2"),
        "0.10000000000000001"
    );
    assert_ne!(d1, d2);
    let t1 = parse_json_node(br#"{"settlement": 0.1}"#).expect("t1");
    let t2 = parse_json_node(br#"{"settlement": 0.10000000000000001}"#).expect("t2");
    assert_eq!(read_str(&t1, &["settlement"]), "0.1");
    assert_eq!(read_str(&t2, &["settlement"]), "0.10000000000000001");
    assert!(!nodes_equal(&t1, &t2));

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

    // 6. Strict RFC 8259 syntax controls refused in both `json` and `exact::tree::Node`.
    for bad in [
        br#"{"n": 01}"#.as_slice(),
        br#"{"s": "\uD800"}"#.as_slice(),
        br#"{"a": 1} trailing"#.as_slice(),
    ] {
        assert!(matches!(
            parse_object(bad),
            Err(Refusal::Json(JsonFault::Syntax(_)))
        ));
        assert!(matches!(
            parse_json_node(bad),
            Err(Refusal::Json(JsonFault::Syntax(_)))
        ));
    }

    // 7. Contradictory Coinbase nested `pagination.has_next` vs top-level `has_next` MUST refuse
    //    (zero silent preference!).
    let cb_conflict = br#"{
        "products": [{"product_id": "BIP-20DEC30-CDE", "product_type": "FUTURE"}],
        "has_next": false,
        "pagination": {"has_next": true, "next_cursor": "c2"}
    }"#;
    assert!(matches!(
        coinbase_rest_v3::decode_products_page(cb_conflict),
        Err(Refusal::BadFraming {
            part: "pagination.has_next",
            ..
        })
    ));

    // 8. Whole-frame refusal controls: non-finite IEEE-754 floats in TWS protobuf (`NaN`/`Inf`),
    //    malformed integer in TWS v187 `NextValidId`, truncated SBE `PythValue`, and undersized
    //    SBE `OrderbookSnapshot` repeating group MUST fail whole-frame (zero partial trees).
    for non_finite in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        // Canonical msg_id 1 (TickPrice) => wire_id 201, field 1 (reqId=7), field 3 (price=fixed64).
        let mut frame = 201u32.to_be_bytes().to_vec();
        frame.extend_from_slice(&[0x08, 0x07, 0x19]);
        frame.extend_from_slice(&non_finite.to_le_bytes());
        assert!(matches!(
            ibkr_tws::project_node(&frame),
            Err(Refusal::BadFraming {
                part: "tws_fixed64",
                ..
            })
        ));
    }
    assert!(matches!(
        ibkr_tws::project_node(b"9\x001\x00not_an_int\x00"),
        Err(Refusal::BadFieldType {
            field: "tws.orderId",
            ..
        })
    ));
    let mut trunc_pyth = vec![0u8; 40];
    trunc_pyth[0..2].copy_from_slice(&32u16.to_le_bytes()); // blockLength=32 < 56
    trunc_pyth[2..4].copy_from_slice(&34u16.to_le_bytes()); // templateId=34 PythValue
    trunc_pyth[4..6].copy_from_slice(&1u16.to_le_bytes());
    trunc_pyth[6..8].copy_from_slice(&1u16.to_le_bytes());
    assert!(matches!(
        kalshi_ws_sbe_v1::project_node(&trunc_pyth),
        Err(Refusal::Truncated {
            part: "sbe_pyth_fixed_block",
            ..
        })
    ));
    let mut bad_ob_group = vec![0u8; 8 + 57];
    bad_ob_group[0..2].copy_from_slice(&57u16.to_le_bytes()); // blockLength=57 (OrderbookSnapshot)
    bad_ob_group[2..4].copy_from_slice(&1u16.to_le_bytes()); // templateId=1 OrderbookSnapshot
    bad_ob_group[4..6].copy_from_slice(&1u16.to_le_bytes());
    bad_ob_group[6..8].copy_from_slice(&1u16.to_le_bytes());
    // yesLevels group header: gbl=4 (< 10), gcnt=1, plus 4 payload bytes.
    bad_ob_group.extend_from_slice(&4u16.to_le_bytes());
    bad_ob_group.extend_from_slice(&1u32.to_le_bytes());
    bad_ob_group.extend_from_slice(&[0u8; 4]);
    assert!(matches!(
        kalshi_ws_sbe_v1::project_node(&bad_ob_group),
        Err(Refusal::BadFraming {
            part: "sbe_group_block_length",
            ..
        })
    ));

    // 9. RFC 3339 universal (`Z`) omits offsetHours/offsetMinutes (zero invented `"00"`), while
    //    explicit `+05:30` / `-04:00` keeps them verbatim.
    let z_dt = codec::tree::slice_rfc3339_node("2026-12-07T22:00:31.746Z").expect("valid Z");
    assert!(matches!(
        z_dt.follow(&[Segment::Key {
            name: Text::from_bytes(b"offsetDirection")
        }]),
        Some(Node::Text { bytes }) if bytes.is(b"Z")
    ));
    assert!(z_dt
        .follow(&[Segment::Key {
            name: Text::from_bytes(b"offsetHours")
        }])
        .is_none());
    assert!(z_dt
        .follow(&[Segment::Key {
            name: Text::from_bytes(b"offsetMinutes")
        }])
        .is_none());
    let off_dt =
        codec::tree::slice_rfc3339_node("2026-12-07T17:00:31-05:00").expect("valid offset");
    assert!(matches!(
        off_dt.follow(&[Segment::Key {
            name: Text::from_bytes(b"offsetHours")
        }]),
        Some(Node::Text { bytes }) if bytes.is(b"05")
    ));
    assert!(matches!(
        off_dt.follow(&[Segment::Key {
            name: Text::from_bytes(b"offsetMinutes")
        }]),
        Some(Node::Text { bytes }) if bytes.is(b"00")
    ));

    // 10. HTTP exchange tree (`{request: {record, method, path, query, body?}, status, headers,
    //     body}`) holds the sent record's number first in `request`, as a numeral with no
    //     padding, and holds a key the query repeats once, with every value it was given in the
    //     order they came (OpenAPI's exploded form writes a list as its key repeated): nothing
    //     written is dropped and no key is held twice.
    let exch = codec::tree::http_exchange_node(
        41,
        "GET",
        "/trade-api/v2/markets/KXBTC-TEST?status=open&ticker=A&ticker=B",
        None,
        200,
        &[("Content-Type".to_owned(), "application/json".to_owned())],
        Some(Node::Object {
            members: Vec::new(),
        }),
    )
    .expect("valid exchange node");
    let Some(Node::Object {
        members: request_members,
    }) = exch.follow(&[Segment::Key {
        name: Text::from_bytes(b"request"),
    }])
    else {
        panic!("expected request object");
    };
    assert!(request_members[0].key.is(b"record"));
    assert!(matches!(
        &request_members[0].value,
        Node::Number { bytes } if bytes.is(b"41")
    ));
    assert!(matches!(
        exch.follow(&[
            Segment::Key {
                name: Text::from_bytes(b"request")
            },
            Segment::Key {
                name: Text::from_bytes(b"path")
            },
            Segment::Position { position: 3 },
        ]),
        Some(Node::Text { bytes }) if bytes.is(b"KXBTC-TEST")
    ));
    let Some(Node::Object {
        members: query_members,
    }) = exch.follow(&[
        Segment::Key {
            name: Text::from_bytes(b"request"),
        },
        Segment::Key {
            name: Text::from_bytes(b"query"),
        },
    ])
    else {
        panic!("expected request.query object");
    };
    let Held::Once {
        value: Node::Array { items: tickers },
    } = held_under(query_members, b"ticker")
    else {
        panic!("the repeated key is held once, as the list of its values");
    };
    let tickers: Vec<&[u8]> = tickers
        .iter()
        .map(|item| match item {
            Node::Text { bytes } => bytes.bytes(),
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("a query value is text"),
        })
        .collect();
    assert_eq!(tickers, [b"A".as_slice(), b"B".as_slice()]);
    assert!(matches!(
        held_under(query_members, b"status"),
        Held::Once {
            value: Node::Array { items }
        } if items.len() == 1
    ));
}
