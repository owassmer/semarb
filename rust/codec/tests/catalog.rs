//! The catalog compiled from the publishers' schemas alone, read by `codec::rows_description`
//! and held by `exact::evidence::in_force`.
//!
//! `rows/compiled/pure.json` is what `rows/compile_schemas.py --mode pure` writes: every
//! channel's telling and every row's shape, from each publisher's own schema, with no departure
//! and no meaning. Loading it is the claim that the reader resolves every label to a place, that
//! every description is a row, and that the set is one a frame has one reading under.
//!
//! (This file makes an `Arrived` outside `intake` because the builder of the exchange tree and
//! the compiler of its shape are both here, and this is what holds them together.)

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use codec::rows_description::LoadedCatalog;
use exact::evidence::{Arrived, BootClock, Establishes, Flow, Projected, Reading, Stamp, Writer};
use exact::history::{KeeperEntry, Written};
use exact::num::{Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use exact::schema::PostingTarget;
use exact::text::Text;
use exact::tree::{Member, Node, Segment};

/// The writer of a record nothing here reads by: the run that began at a tape's first place, on
/// one clock of one boot of a host.
fn a_writer() -> Writer {
    Writer {
        run: Mag::from_u64(0),
        clock: BootClock {
            host: Text::from_bytes(b"a host"),
            boot: Text::from_bytes(b"a boot"),
            clock: Text::from_bytes(b"a clock"),
        },
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn catalog() -> LoadedCatalog {
    let path = root().join("rows/compiled/pure.json");
    let bytes = fs::read(&path).expect("rows/compiled/pure.json is in the tree");
    match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    }
}

/// The catalog the desk reads: the publishers' schemas with the departures their own captured
/// messages prove (`rows/compile_schemas.py --mode full`).
fn full_catalog() -> LoadedCatalog {
    let path = root().join("rows/compiled/full.json");
    let bytes = fs::read(&path).expect("rows/compiled/full.json is in the tree");
    match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    }
}

/// The bytes of a publisher's document as archived, found by its key in the sources manifest.
fn source_document(doc_key: &str) -> Vec<u8> {
    let sources = root().join("rows/evidence/sources");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(sources.join("manifest.json")).expect("manifest"))
            .expect("manifest is JSON");
    let documents = manifest["documents"].as_array().expect("documents");
    let Some(document) = documents.iter().find(|d| d["doc_key"] == doc_key) else {
        panic!("the manifest has no document {doc_key}");
    };
    fs::read(sources.join(document["file"].as_str().expect("file"))).expect("document bytes")
}

/// What a reply establishes when it arrives on `channel` beside its request: the body is read
/// by the grammar the channel's description states, and the exchange tree is built as `intake`
/// builds it.
fn reply(
    catalog: &LoadedCatalog,
    origin: &str,
    channel: &str,
    target: &str,
    headers: &[(String, String)],
    body: Node,
    with_record: bool,
) -> Establishes {
    let mut node = exchange(target, headers, body);
    if !with_record {
        if let Node::Object { members } = &mut node {
            for m in members.iter_mut() {
                if m.key.is(b"request") {
                    if let Node::Object { members: rm } = &mut m.value {
                        rm.retain(|x| !x.key.is(b"record"));
                    }
                }
            }
        }
    }
    received(catalog, origin, channel, node, Opt::None)
}

/// The exchange tree of a reply beside its request, as `intake` builds it.
fn exchange(target: &str, headers: &[(String, String)], body: Node) -> Node {
    codec::tree::http_exchange_node(41, "GET", target, None, 200, headers, Some(body))
        .expect("an exchange")
}

/// What an exchange received on `channel` establishes, its request signed by the key whose
/// credential is `credential`, where one signed it.
fn received(
    catalog: &LoadedCatalog,
    origin: &str,
    channel: &str,
    node: Node,
    credential: Opt<Text>,
) -> Establishes {
    catalog.establishes(&Arrived::from_delivered(
        Mag::from_u64(42),
        Flow::Received {
            origin: Text::from_bytes(origin.as_bytes()),
            channel: Text::from_bytes(channel.as_bytes()),
        },
        // Nothing here reads when the record happened or which run wrote it.
        Stamp {
            wall_ns: Mag::from_u64(0),
            monotonic_ns: Mag::from_u64(0),
        },
        a_writer(),
        Opt::None,
        credential,
        Projected::Tree { root: node },
    ))
}

/// What a request the desk sent on `channel` establishes, its tree built as framing builds a sent
/// request's: the act read against what the desk sends on the channel.
fn sent(catalog: &LoadedCatalog, origin: &str, channel: &str, target: &str) -> Establishes {
    let node = codec::tree::http_request_node(43, "GET", target, None).expect("a request");
    catalog.establishes(&Arrived::from_delivered(
        Mag::from_u64(43),
        Flow::Sent {
            origin: Text::from_bytes(origin.as_bytes()),
            channel: Text::from_bytes(channel.as_bytes()),
        },
        // Nothing here reads when the record happened or which run wrote it, and nobody signed
        // it.
        Stamp {
            wall_ns: Mag::from_u64(0),
            monotonic_ns: Mag::from_u64(0),
        },
        a_writer(),
        Opt::None,
        Opt::None,
        Projected::Tree { root: node },
    ))
}

/// What a message the desk sent on a stream's channel establishes, its bytes read in the grammar
/// the channel's sent description states.
fn sent_frame(catalog: &LoadedCatalog, origin: &str, channel: &str, bytes: &[u8]) -> Establishes {
    let Some(meta) = catalog.sent_channel(origin, channel) else {
        panic!("the catalog describes nothing the desk sends on {origin} | {channel}");
    };
    let node = match codec::project_grammar_node(&meta.grammar, bytes) {
        Ok(node) => node,
        Err(err) => panic!("not of the grammar {}: {err}", meta.grammar),
    };
    catalog.establishes(&Arrived::from_delivered(
        Mag::from_u64(44),
        Flow::Sent {
            origin: Text::from_bytes(origin.as_bytes()),
            channel: Text::from_bytes(channel.as_bytes()),
        },
        // Nothing here reads when the record happened or which run wrote it, and nobody signed
        // it.
        Stamp {
            wall_ns: Mag::from_u64(0),
            monotonic_ns: Mag::from_u64(0),
        },
        a_writer(),
        Opt::None,
        Opt::None,
        Projected::Tree { root: node },
    ))
}

/// The body of a reply on `channel`, read by the grammar its description states.
fn body_of(catalog: &LoadedCatalog, origin: &str, channel: &str, bytes: &[u8]) -> Node {
    let Some(meta) = catalog.received_channel(origin, channel) else {
        panic!("the catalog holds no channel {origin} | {channel}");
    };
    match codec::project_grammar_node(&meta.grammar, bytes) {
        Ok(node) => node,
        Err(err) => panic!("not of the grammar {}: {err}", meta.grammar),
    }
}

fn said(result: &Establishes) -> String {
    match result {
        Establishes::What { .. } => "as described".to_owned(),
        Establishes::NotAsDescribed { of, place } => {
            let which = match of {
                Reading::Codec => "codec".to_owned(),
                Reading::Channel => "channel".to_owned(),
                Reading::Row { index } => format!("row {index}"),
                Reading::Statement => "statement".to_owned(),
            };
            let path: Vec<String> = place
                .iter()
                .map(|segment| match segment {
                    Segment::Key { name } => String::from_utf8_lossy(name.bytes()).into_owned(),
                    Segment::Position { position } => position.to_string(),
                })
                .collect();
            format!("not as described, of {which}, at {}", path.join("."))
        }
    }
}

/// Every channel is served where its publisher's documents place it, each place resting on its
/// passages; no channel of Kalshi's is served at Kalshi's demo, which is another exchange
/// instance; and the channels no archived document places yet are these, by name, so that one
/// more is seen.
#[test]
fn every_channel_is_served_where_its_publisher_places_it() {
    let catalog = catalog();
    let mut nowhere: Vec<String> = catalog
        .channels
        .iter()
        .filter(|meta| meta.servers.is_empty() && meta.flow_kind == "received")
        .map(|meta| meta.channel.clone())
        .collect();
    nowhere.sort();
    assert_eq!(
        nowhere,
        vec![
            "api.dataengine.chain.link/api/v1/reports",
            "bison/reply",
            "cmegroup/fprf-ftp",
            "coinbase/advanced-trade/ws/user",
            "forecastex-public-data.s3.amazonaws.com",
            "forecastex/public-s3/pairs",
            "forecastex/public-s3/prices",
            "hermes.pyth.network/v2/price_feeds",
            "kalshi.predictions.sbe.v1",
            "kalshi.predictions.sbe.v1;use_yes_price=true",
            "ntp/v4",
        ]
    );
    for meta in &catalog.channels {
        for server in &meta.servers {
            assert!(
                !server.by.is_empty() && !server.port_by.is_empty(),
                "{}: {server:?}",
                meta.channel
            );
            for demo in ["demo-api.kalshi.co", "external-api.demo.kalshi.co"] {
                assert_ne!(server.host.as_str(), demo, "{}", meta.channel);
            }
        }
    }
    let kalshi_ws: Vec<String> = catalog
        .channels
        .iter()
        .filter(|meta| meta.channel == "kalshi/trade-api/ws/v2" && meta.flow_kind == "received")
        .flat_map(|meta| {
            meta.servers
                .iter()
                .map(|s| format!("{}://{}:{}{}", s.scheme, s.host, s.port, s.base_path))
        })
        .collect();
    assert_eq!(
        kalshi_ws,
        vec![
            "wss://external-api-ws.kalshi.com:443/trade-api/ws/v2",
            "wss://api.elections.kalshi.com:443/trade-api/ws/v2",
        ]
    );
}

#[test]
fn the_catalog_compiled_from_schemas_alone_is_in_force() {
    let catalog = catalog();
    // The counts are of the tree as committed, so that a catalog that lost a channel or a row
    // is seen: what 167 channels' origins send; what the desk sends on 163 of them (each
    // request as its operation states it, every operation of the archived API documents at
    // every server they state, and every stream's commands and subscriptions, Coinbase's
    // subscribe and unsubscribe each its own row); and 442 rows.
    let flows = |kind: &str| {
        catalog
            .channels
            .iter()
            .filter(|meta| meta.flow_kind == kind)
            .count()
    };
    // Kalshi's demo is another exchange instance, so none of its 24 places is a channel of
    // Kalshi's.
    // TWS's requests are a sent flow of its own: the account read's four.
    assert_eq!((flows("received"), flows("sent")), (147, 144));
    assert_eq!(catalog.channels.len(), 291);
    assert_eq!(catalog.rows.len(), 446);
    // The channels whose sent side is not yet described, by name: no stream on them can be
    // read, and that is stated here so that it is seen when it changes.
    let mut unsent: Vec<&str> = catalog
        .channels
        .iter()
        .filter(|meta| meta.flow_kind == "received")
        .filter(|meta| {
            let origin = meta
                .origin
                .as_deref()
                .expect("a received flow names its origin");
            catalog.sent_channel(origin, &meta.channel).is_none()
        })
        .map(|meta| meta.channel.as_str())
        .collect();
    unsent.sort_unstable();
    assert_eq!(
        unsent,
        [
            "bison/reply",
            "forecastex/public-s3/pairs",
            "forecastex/public-s3/prices"
        ]
    );
}

/// What `codec::encode` writes for a subscription, its act stated as a tree, is what the desk sends
/// on its channel, read against the commands the venue's documents state: Kalshi's subscribe
/// (`cmd`), PMUS's market-data subscribe (transcribed from its WebSocket page) and Coinbase's level2
/// subscribe. The control is Kalshi's subscribe with a member its documents do not state: written
/// as it is, and not as described, at its row.
#[test]
fn a_stream_s_subscription_is_as_its_documents_state_it() {
    let catalog = catalog();
    let written = |grammar: &str, act: &[u8]| -> Vec<u8> {
        let act = codec::tree::parse_json_node(act).expect("an act's tree");
        match codec::encode::unit(codec::transport::ws::TRANSPORT, grammar, &act) {
            Ok(codec::encode::Unit::Text(text)) => text.into_bytes(),
            other => panic!("a subscribe is written as a text message: {other:?}"),
        }
    };
    let kalshi = written(
        codec::kalshi_ws_v2::GRAMMAR,
        br#"{"id":1,"cmd":"subscribe","params":{"channels":["orderbook_delta"],"market_tickers":["KXBTC15M-TEST"],"use_yes_price":true}}"#,
    );
    let pmus = written(
        codec::pmus_ws_retail::GRAMMAR_MARKETS,
        br#"{"subscribe":{"requestId":"md-sub-1","subscriptionType":"SUBSCRIPTION_TYPE_MARKET_DATA","marketSlugs":["market-slug-1"],"responsesDebounced":false}}"#,
    );
    let coinbase = written(
        codec::coinbase_ws_advanced::GRAMMAR_PUBLIC,
        br#"{"type":"subscribe","product_ids":["BTC-USD"],"channel":"level2"}"#,
    );
    for (origin, channel, bytes) in [
        (
            "kalshi",
            "kalshi/trade-api/ws/v2;use_yes_price=true",
            &kalshi,
        ),
        ("polymarket-us", "polymarket-us/v1/ws/markets", &pmus),
        ("coinbase", "coinbase/advanced-trade/ws/public", &coinbase),
    ] {
        let result = sent_frame(&catalog, origin, channel, bytes);
        assert!(
            matches!(result, Establishes::What { .. }),
            "{channel}: {}",
            said(&result)
        );
    }
    let extra = written(
        codec::kalshi_ws_v2::GRAMMAR,
        br#"{"id":1,"cmd":"subscribe","params":{"channels":["orderbook_delta"],"market_tickers":["KXBTC15M-TEST"],"use_yes_price":true},"undocumented":1}"#,
    );
    let result = sent_frame(
        &catalog,
        "kalshi",
        "kalshi/trade-api/ws/v2;use_yes_price=true",
        &extra,
    );
    assert!(
        matches!(
            result,
            Establishes::NotAsDescribed {
                of: Reading::Row { .. },
                ..
            }
        ),
        "{}",
        said(&result)
    );
}

/// The date-time strings a grammar's projection slices are stated once, in `codec`, and the row
/// compiler's copy of them for each API (`rows/schema_sources.json`, `apis`), from which every
/// generated reply row's sliced places are computed, is that statement: equal path for path and
/// grammar for grammar, in order.
#[test]
fn the_compiler_slices_what_the_codec_slices() {
    let sources: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/schema_sources.json")).expect("the sources"),
    )
    .expect("the sources are JSON");
    let apis = sources["apis"].as_array().expect("apis");
    assert!(!apis.is_empty());
    for api in apis {
        let grammar = api["grammar"].as_str().expect("a grammar");
        let Some(table) = codec::http_body_date_time_paths(grammar) else {
            panic!("{grammar} is no grammar an HTTP body is read in");
        };
        let codec_paths: Vec<(String, &str)> = table
            .iter()
            .map(|(steps, dt)| {
                let path: Vec<String> = steps
                    .iter()
                    .map(|step| match step {
                        codec::tree::SliceStep::Key(key) => {
                            String::from_utf8(key.to_vec()).expect("a key is UTF-8")
                        }
                        codec::tree::SliceStep::EachElement => "*".to_owned(),
                    })
                    .collect();
                let named = match dt {
                    codec::tree::DateTimeGrammar::Rfc3339 => "rfc3339",
                    codec::tree::DateTimeGrammar::IsoDate => "iso_date",
                    codec::tree::DateTimeGrammar::IbkrDateTime => "ibkr_datetime",
                };
                (path.join("."), named)
            })
            .collect();
        let stated: Vec<(String, &str)> = api["slicedDateTimes"]
            .as_array()
            .expect("slicedDateTimes")
            .iter()
            .map(|entry| {
                (
                    entry["path"].as_str().expect("a path").to_owned(),
                    entry["grammar"].as_str().expect("a grammar"),
                )
            })
            .collect();
        assert_eq!(stated, codec_paths, "{grammar}");
    }
}

/// What the desk sends is read against the request its operation states, and against nothing
/// else: a request for Kalshi's markets holding query keys `GetMarkets` states, with a status of
/// its enum and a limit written as a numeral, is as described. The controls are the same request
/// with a key the operation does not state, and with a status outside its enum: each is not as
/// described, at its row.
#[test]
fn a_request_is_as_its_operation_states_it_and_no_more() {
    let catalog = catalog();
    let channel = "api.elections.kalshi.com/trade-api/v2/markets";
    let stated = sent(
        &catalog,
        "kalshi",
        channel,
        "/trade-api/v2/markets?status=open&limit=100",
    );
    assert!(
        matches!(stated, Establishes::What { .. }),
        "{}",
        said(&stated)
    );
    for target in [
        "/trade-api/v2/markets?status=open&limit=100&bogus=1",
        "/trade-api/v2/markets?status=pending&limit=100",
    ] {
        let refused = sent(&catalog, "kalshi", channel, target);
        assert!(
            matches!(
                refused,
                Establishes::NotAsDescribed {
                    of: Reading::Row { .. },
                    ..
                }
            ),
            "{target}: {}",
            said(&refused)
        );
    }
}

/// The exchange tree `codec::tree::http_exchange_node` builds is the message its endpoint's
/// compiled row describes: a real Kalshi `/markets` reply, beside its request, fits. The
/// control takes `record` out of `request`, and the frame is then not as its row describes:
/// the member is always there. Under the venue-wide name the recorder once opened Kalshi's REST
/// stream under, which no description is of, the same reply is not as described, at the
/// channel.
#[test]
fn an_exchange_tree_is_as_its_endpoint_s_row_describes() {
    let catalog = catalog();
    let fx = fs::read(root().join("rows/evidence/fixtures/kalshi/rest_market_catalog.json"))
        .expect("fixture");
    let w: serde_json::Value = serde_json::from_slice(&fx).expect("json");
    let payload = serde_json::to_vec(&w["payload"]).expect("payload");
    let ex = &w["http_exchange"];
    let headers: Vec<(String, String)> = ex["headers"]
        .as_array()
        .expect("headers")
        .iter()
        .map(|p| {
            (
                p[0].as_str().expect("k").to_owned(),
                p[1].as_str().expect("v").to_owned(),
            )
        })
        .collect();
    let target = ex["target"].as_str().expect("target");
    let channel = "api.elections.kalshi.com/trade-api/v2/markets";
    let body = || body_of(&catalog, "kalshi", channel, &payload);
    let fits = reply(&catalog, "kalshi", channel, target, &headers, body(), true);
    assert!(matches!(fits, Establishes::What { .. }), "{}", said(&fits));
    assert!(matches!(
        reply(&catalog, "kalshi", channel, target, &headers, body(), false),
        Establishes::NotAsDescribed {
            of: Reading::Row { .. },
            ..
        }
    ));
    assert!(catalog
        .received_channel("kalshi", "kalshi/trade-api/v2")
        .is_none());
    assert!(matches!(
        reply(
            &catalog,
            "kalshi",
            "kalshi/trade-api/v2",
            target,
            &headers,
            body(),
            true
        ),
        Establishes::NotAsDescribed {
            of: Reading::Channel,
            ..
        }
    ));
}

/// PMUS's reply of its balances as captured writes null for `lastUpdated`, which the schema states
/// as a date-time string. Under the catalog compiled from the schemas alone it is not as described,
/// at the row: that is the departure, and the control. Under the catalog the desk reads, with the
/// departure the capture proves (`rows/schema_departures.json`), it is as described. (Its eight
/// members the schema does not state are no departure: the schema's objects are open, as OpenAPI
/// 3.0's are unless they say otherwise.)
#[test]
fn pmus_s_balances_depart_from_its_schema_as_its_capture_proves() {
    let fx = fs::read(
        root().join("rows/evidence/fixtures/polymarket-us/account/rest_account_balances.json"),
    )
    .expect("fixture");
    let w: serde_json::Value = serde_json::from_slice(&fx).expect("json");
    let payload = serde_json::to_vec(&w["payload"]).expect("payload");
    let channel = "api.polymarket.us/v1/account/balances";
    let target = "/v1/account/balances";
    let pure = catalog();
    let body = body_of(&pure, "polymarket-us", channel, &payload);
    let departs = reply(&pure, "polymarket-us", channel, target, &[], body, true);
    assert!(
        matches!(
            departs,
            Establishes::NotAsDescribed {
                of: Reading::Row { .. },
                ..
            }
        ),
        "{}",
        said(&departs)
    );
    let full = full_catalog();
    let body = body_of(&full, "polymarket-us", channel, &payload);
    let fits = reply(&full, "polymarket-us", channel, target, &[], body, true);
    assert!(matches!(fits, Establishes::What { .. }), "{}", said(&fits));
}

/// PMUS's account capture of 5 December 2026 (`rows/evidence/captures/20261205T073848Z`, each
/// reply as its manifest records the read that fetched it): every PMUS reply in it is as described
/// under the catalog the desk reads, and under the publishers' schemas alone every one but the
/// balance reply, whose null `lastUpdated` is its one departure. PMUS's documents leave their
/// objects open (OpenAPI 3.0: `additionalProperties` defaults to true), so the 71 pages of
/// activities, whose trades, resolutions and balance changes carry members the portfolio document
/// does not state, are as it describes them.
#[test]
fn pmus_s_account_capture_is_as_its_documents_describe_it() {
    let full = full_catalog();
    let pure = catalog();
    let mut read = 0;
    let mut failed: Vec<String> = Vec::new();
    for captured in pmus_capture() {
        for (name, catalog) in [("full", &full), ("pure", &pure)] {
            let body = body_of(catalog, "polymarket-us", &captured.channel, &captured.bytes);
            let got = reply(
                catalog,
                "polymarket-us",
                &captured.channel,
                &captured.target,
                &[],
                body,
                true,
            );
            let departs =
                name == "pure" && captured.channel == "api.polymarket.us/v1/account/balances";
            if matches!(got, Establishes::What { .. }) == departs {
                let mut why = said(&got);
                why.truncate(300);
                failed.push(format!("{name} {}: {why}", captured.file));
            }
        }
        read += 1;
    }
    assert_eq!(read, 74, "the capture's PMUS replies");
    let first: Vec<&String> = failed.iter().take(5).collect();
    assert!(
        failed.is_empty(),
        "{} replies, the first: {first:#?}",
        failed.len()
    );
}

/// Every request the desk may send states whether its frames must be authenticated, by the
/// operation's own terms: Kalshi's balance read must be (its document requires its three headers),
/// its markets read and PMUS's gateway markets read need not, and NWS's reads need not, since the
/// scheme NWS names besides an optional key is a User-Agent its document says identifies the
/// application. The writers name PMUS's channels as the keeper of the accounts their keys act for.
/// (The reader takes both members with the effect contract's next form; until then they are held
/// here, in the compiled JSON.)
#[test]
fn every_request_states_whether_it_is_authenticated() {
    let json: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/compiled/full.json")).expect("full.json"),
    )
    .expect("the catalog is JSON");
    let mut stated: BTreeMap<String, bool> = BTreeMap::new();
    for row in json["rows"].as_array().expect("rows") {
        if row["request"].is_null() {
            continue;
        }
        let code = row["rowId"]["code"]
            .as_str()
            .expect("a row's code")
            .to_owned();
        let Some(authenticated) = row["request"]["authenticated"].as_bool() else {
            panic!("{code} states no authentication");
        };
        stated.insert(code, authenticated);
    }
    assert_eq!(stated.len(), 105, "requests");
    assert_eq!(
        stated
            .values()
            .filter(|authenticated| **authenticated)
            .count(),
        48,
        "authenticated requests"
    );
    for (row, expected) in [
        ("kalshi_rest_get_balance.GetBalance.request", true),
        ("kalshi_rest_get_order.GetOrder.request", true),
        ("kalshi_rest_get_markets.GetMarkets.request", false),
        (
            "pmus_portfolio_openapi.AccountService_GetAccountBalances.request",
            true,
        ),
        (
            "pmus_markets_openapi.MarketService_GetMarkets.request",
            false,
        ),
        ("nws_api_openapi.point.request", false),
    ] {
        assert_eq!(stated.get(row), Some(&expected), "{row}");
    }
    let writers = json["writers"].as_array().expect("writers");
    let pmus = writers
        .iter()
        .find(|writer| writer["registry"] == "polymarket-us credential")
        .expect("PMUS's keeper");
    assert_eq!(pmus["kind"], "keeper");
    assert_eq!(pmus["party"]["code"], "polymarket-us");
    assert!(
        !pmus["by"].as_array().expect("by").is_empty(),
        "the keeper's passages"
    );
}

/// One PMUS reply of the 5 December capture: its file, the channel and target of the read that
/// fetched it as the capture's manifest records the read, and its body.
struct Captured {
    file: String,
    channel: String,
    target: String,
    bytes: Vec<u8>,
}

/// Every PMUS reply of PMUS's account capture of 5 December 2026
/// (`rows/evidence/captures/20261205T073848Z`), in the manifest's order.
fn pmus_capture() -> Vec<Captured> {
    let capture = root().join("rows/evidence/captures/20261205T073848Z");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(capture.join("manifest.json")).expect("manifest"))
            .expect("the manifest is JSON");
    let mut replies = Vec::new();
    for entry in manifest["entries"].as_array().expect("entries") {
        let file = entry["file"].as_str().expect("file");
        if Path::new(file).parent() != Some(Path::new("pmus")) {
            continue;
        }
        let path = entry["path"].as_str().expect("path");
        let params = entry["params"].as_object().expect("params");
        let query: Vec<String> = params
            .iter()
            .map(|(key, value)| {
                let value = value.as_str().expect("a query value is a text");
                format!(
                    "{}={}",
                    codec::percent_encode(key),
                    codec::percent_encode(value)
                )
            })
            .collect();
        let target = if query.is_empty() {
            path.to_owned()
        } else {
            format!("{path}?{}", query.join("&"))
        };
        replies.push(Captured {
            file: file.to_owned(),
            channel: format!("api.polymarket.us{path}"),
            target,
            bytes: fs::read(capture.join(file)).expect("a reply's body"),
        });
    }
    replies
}

/// The credential the tie's replies are read under: the lowercase-hex SPKI digest of a key this
/// test states. The capture records no key, so the account its replies name is this statement, the
/// same in every reply; the law held is the account's, whichever key names it.
const PMUS_KEY: &str = "4e1c2d7a90b35f68c1d0e2a7b9f4c3d5e6a7b8c9d0e1f2a3b4c5d6e7f8091a2b";

/// What the keeper of an account writes across replies, each entry counted once under the key it
/// is filed by: the postings to the balance by key, the attestations by what they project, the
/// accounts named, and each key written with two amounts.
struct Kept {
    postings: BTreeMap<FiledUnder, Q>,
    attested: BTreeMap<String, Q>,
    accounts: BTreeMap<String, usize>,
    conflicts: Vec<String>,
}

/// The key an entry is filed under: its registry and its code, each whole.
type FiledUnder = (String, String);

fn utf8(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Read one captured reply under the catalog the desk reads, signed by the test's key, and keep
/// what PMUS's keeper writes in it.
fn keep(kept: &mut Kept, catalog: &LoadedCatalog, captured: &Captured) {
    let body = body_of(catalog, "polymarket-us", &captured.channel, &captured.bytes);
    let got = received(
        catalog,
        "polymarket-us",
        &captured.channel,
        exchange(&captured.target, &[], body),
        Opt::Some {
            value: Text::from_bytes(PMUS_KEY.as_bytes()),
        },
    );
    let Establishes::What { assertions } = got else {
        panic!("{}: {}", captured.file, said(&got));
    };
    for assertion in &assertions {
        let occurrence = assertion.occurrence();
        let Written::Keeper { account, entry } = &occurrence.written else {
            continue;
        };
        let named = format!(
            "{}|{}",
            utf8(account.id().registry()),
            utf8(account.id().code())
        );
        *kept.accounts.entry(named).or_insert(0) += 1;
        let key: FiledUnder = (
            utf8(occurrence.key.id.registry()),
            utf8(occurrence.key.id.code()),
        );
        // A balance change is revised in place as its status moves, so it is filed at the time PMUS
        // last updated it, the coordinate a later revision supersedes an earlier one by.
        if key.0 == "polymarket-us balance change" {
            assert!(
                matches!(occurrence.key.at_utc, Opt::Some { .. }),
                "a balance change is filed at the time PMUS last updated it"
            );
        }
        match entry {
            KeeperEntry::Posting {
                amount,
                target: PostingTarget::Balance,
                ..
            } => match kept.postings.get(&key) {
                Some(held) if held != amount => kept.conflicts.push(format!("{} {}", key.0, key.1)),
                Some(_) => {}
                None => {
                    kept.postings.insert(key, amount.clone());
                }
            },
            KeeperEntry::Attestation {
                projection, value, ..
            } => {
                kept.attested
                    .insert(utf8(projection.id().code()), value.clone());
            }
            KeeperEntry::Posting { .. } | KeeperEntry::Entitlement { .. } => {}
        }
    }
}

/// PMUS's account, read from its own replies, ties to its own balance to the last digit it
/// states. Across the 74 replies of the 5 December capture, read as signed by one key, the
/// keeper's postings are each trade's notional and its commission apart (1,258 of each), each
/// resolution's settlement (154), and each balance change (6, the pending deposit by its
/// advance), and they sum to the balance PMUS attests, 155.4499, with nothing left over. Buying
/// power and the withdrawable cash are attested as their own projections. A replay books
/// nothing twice, since each entry is filed under its key. The control is the reading by status
/// alone, which leaves the pending deposit's advance out: the balance is then exactly 10 above
/// the postings.
#[test]
fn pmus_s_account_ties_to_its_own_balance() {
    let catalog = full_catalog();
    let replies = pmus_capture();
    let mut kept = Kept {
        postings: BTreeMap::new(),
        attested: BTreeMap::new(),
        accounts: BTreeMap::new(),
        conflicts: Vec::new(),
    };
    for captured in &replies {
        keep(&mut kept, &catalog, captured);
    }
    let once = kept.postings.len();
    for captured in &replies {
        keep(&mut kept, &catalog, captured);
    }
    assert_eq!(kept.postings.len(), once, "a replay booked a posting twice");
    let first: Vec<&String> = kept.conflicts.iter().take(5).collect();
    assert!(
        kept.conflicts.is_empty(),
        "{} keys written with two amounts, the first: {first:?}",
        kept.conflicts.len()
    );
    let accounts: Vec<&String> = kept.accounts.keys().collect();
    assert_eq!(
        accounts,
        vec![&format!("polymarket-us credential|{PMUS_KEY}")],
        "the one account the key names"
    );
    let mut by_registry: BTreeMap<&str, usize> = BTreeMap::new();
    for (registry, _) in kept.postings.keys() {
        *by_registry.entry(registry.as_str()).or_insert(0) += 1;
    }
    let counted: Vec<(&str, usize)> = by_registry.into_iter().collect();
    assert_eq!(
        counted,
        vec![
            ("polymarket-us balance change", 6),
            ("polymarket-us execution", 1258),
            ("polymarket-us execution fee", 1258),
            ("polymarket-us resolution", 154),
        ]
    );
    let balance = kept.attested.get("balance").expect("the balance attested");
    let stated = Q::from_u64_ratio(
        Sign::Pos,
        1_554_499,
        PosMag::from_u64(10_000).expect("positive"),
    );
    assert!(*balance == stated, "PMUS attests 155.4499");
    for projection in ["buying power", "withdrawable"] {
        assert!(
            kept.attested.contains_key(projection),
            "{projection} attested apart"
        );
    }
    let posted = kept
        .postings
        .values()
        .fold(Q::zero(), |sum, amount| sum.add(amount));
    assert!(
        balance.sub(&posted).is_zero(),
        "the postings miss the attested balance"
    );
    let changes: Vec<&String> = kept
        .postings
        .keys()
        .filter(|(registry, _)| registry == "polymarket-us balance change")
        .map(|(_, code)| code)
        .collect();
    let pending: FiledUnder = (
        "polymarket-us balance change".to_owned(),
        "12:E3RJW2YG001R".to_owned(),
    );
    let Some(advance) = kept.postings.get(&pending) else {
        panic!("the pending deposit's advance, among {changes:?}");
    };
    let by_status_alone = posted.sub(advance);
    assert!(
        balance
            .sub(&by_status_alone)
            .sub(&Q::from_u64(10))
            .is_zero(),
        "without its advance the balance is 10 above the postings"
    );
}

/// The sample reply of Amazon's ListObjectsV2 reference ("Using a continuation token"), as the
/// ForecastEx bucket's listing: it is as the row compiled from that reference describes. The
/// control adds an element the API does not name, and the reply is then not as described, at
/// the row.
#[test]
fn the_bucket_listing_is_as_its_row_describes() {
    let catalog = catalog();
    let sample: &[u8] = b"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<ListBucketResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\"><Name>bucket</Name><Prefix></Prefix><NextContinuationToken>1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM=</NextContinuationToken><KeyCount>1000</KeyCount><MaxKeys>1000</MaxKeys><IsTruncated>true</IsTruncated><Contents><Key>happyface.jpg</Key><LastModified>2014-11-21T19:40:05.000Z</LastModified><ETag>&quot;70ee1738b6b21e2c8a43f3a5ab0eee71&quot;</ETag><Size>11</Size><StorageClass>STANDARD</StorageClass></Contents></ListBucketResult>";
    let channel = "forecastex-public-data.s3.amazonaws.com";
    let target = "/?list-type=2&prefix=prices/";
    let fits = reply(
        &catalog,
        "forecastex",
        channel,
        target,
        &[],
        body_of(&catalog, "forecastex", channel, sample),
        true,
    );
    assert!(matches!(fits, Establishes::What { .. }), "{}", said(&fits));
    let mut extra = body_of(&catalog, "forecastex", channel, sample);
    if let Node::Object { members } = &mut extra {
        members.push(Member {
            key: Text::from_bytes(b"Bogus"),
            value: Node::Text {
                bytes: Text::from_bytes(b"x"),
            },
        });
    }
    assert!(matches!(
        reply(&catalog, "forecastex", channel, target, &[], extra, true),
        Establishes::NotAsDescribed {
            of: Reading::Row { .. },
            ..
        }
    ));
}

/// Coinbase's product list as archived from the venue itself (ten spot products, and every
/// futures product), read against the row compiled from Coinbase's published schema for the
/// endpoint. This measures the publisher's schema against the publisher's wire, and the wire
/// departs from it. Coinbase writes `null` where its schema states an object and does not say
/// `nullable`: on a spot product the whole `fcm_trading_session_details`, and on a futures
/// product its `maintenance`. The fit stops at the first place it fails.
#[test]
fn coinbase_s_product_list_departs_from_its_published_schema() {
    let catalog = catalog();
    let channel = "api.coinbase.com/api/v3/brokerage/market/products";
    for (doc_key, target, departs_at) in [
        (
            "coinbase_rest_spot_products_sample",
            "/api/v3/brokerage/market/products?product_type=SPOT&limit=10",
            "body.products.0.fcm_trading_session_details",
        ),
        (
            "coinbase_rest_future_products",
            "/api/v3/brokerage/market/products?product_type=FUTURE&limit=1000",
            "body.products.0.fcm_trading_session_details.maintenance",
        ),
    ] {
        let body = body_of(&catalog, "coinbase", channel, &source_document(doc_key));
        let result = reply(&catalog, "coinbase", channel, target, &[], body, true);
        let row = catalog
            .row_index(
                "coinbase_rest_list_public_products.RetailBrokerageApi_GetPublicProducts.200",
            )
            .expect("the product list's row");
        assert_eq!(
            said(&result),
            format!("not as described, of row {row}, at {departs_at}"),
            "{doc_key}"
        );
    }
}

/// A page of PMUS's activities written with `count` copies of one activity.
fn activities_page(
    page: &serde_json::Value,
    activity: &serde_json::Value,
    count: usize,
) -> Vec<u8> {
    let mut written = page.clone();
    written["activities"] = serde_json::Value::Array(vec![activity.clone(); count]);
    serde_json::to_vec(&written).expect("a page is written")
}

/// A page as wide as its writer makes it is read whole on a small stack: PMUS's first page of
/// activities with its first activity, a balance change, written 20,000 times. Every walk across
/// the list recurses by halves, fitting each activity and giving each its entries in turn, so the
/// page is read on a 2 MB thread, where a walk that recursed once an activity would overflow it,
/// and gives 20,000 times what the one activity gives alone.
#[test]
fn a_page_as_wide_as_its_writer_makes_it_is_read_on_a_small_stack() {
    const WIDE: usize = 20_000;
    let catalog = full_catalog();
    let first = pmus_capture()
        .into_iter()
        .find(|captured| captured.file == "pmus/portfolio_activities_p001.json")
        .expect("the capture's first page of activities");
    let page: serde_json::Value = serde_json::from_slice(&first.bytes).expect("a page is JSON");
    let activity = page["activities"][0].clone();
    let one = activities_page(&page, &activity, 1);
    let wide = activities_page(&page, &activity, WIDE);
    let given = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let read = |bytes: &[u8]| {
                let body = body_of(&catalog, "polymarket-us", &first.channel, bytes);
                let got = received(
                    &catalog,
                    "polymarket-us",
                    &first.channel,
                    exchange(&first.target, &[], body),
                    Opt::Some {
                        value: Text::from_bytes(PMUS_KEY.as_bytes()),
                    },
                );
                match got {
                    Establishes::What { assertions } => assertions.len(),
                    Establishes::NotAsDescribed { .. } => panic!("{}", said(&got)),
                }
            };
            (read(&one), read(&wide))
        })
        .expect("a thread starts")
        .join()
        .expect("the page is read on a 2 MB stack");
    assert!(given.0 > 0, "the balance change gives an entry");
    assert_eq!(given.1, WIDE * given.0);
}
