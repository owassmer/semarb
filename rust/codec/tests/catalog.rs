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

use base64::{engine::general_purpose::STANDARD, Engine};
use codec::rows_description::{Asked, LoadedCatalog};
use exact::amount::Rounding;
use exact::cumulative::{cumulative, Cumulative};
use exact::evidence::{Arrived, BootClock, Establishes, Flow, Projected, Reading, Stamp, Writer};
use exact::history::{
    BookExtent, DeskEntry, ExerciseEntry, KeeperEntry, Side, VenueEntry, Written,
};
use exact::name::{Agreement, Asset, Protocol, Role};
use exact::num::{Int, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{Param, ParamValue, PostingTarget};
use exact::terms::Terms;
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
        Opt::Some {
            value: Mag::from_u64(1),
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
        Opt::Some {
            value: Mag::from_u64(1),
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
        Opt::Some {
            value: Mag::from_u64(1),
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
            "forecastex-public-data.s3.amazonaws.com",
            "forecastex/public-s3/pairs",
            "forecastex/public-s3/prices",
            "hermes.pyth.network/v2/price_feeds",
            "kalshi.predictions.sbe.v1",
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

/// Kalshi's two production hosts are one exchange instance, each serving the same operations, so
/// each operation is one channel, named by the host its documents state first and served at both:
/// the desk asks each read once, at the host the run names.
#[test]
fn each_kalshi_operation_is_one_channel_served_at_both_of_its_hosts() {
    let catalog = catalog();
    let mut flows = 0;
    for meta in &catalog.channels {
        let http = meta.servers.iter().any(|server| server.scheme == "https");
        if meta.origin.as_deref() != Some("kalshi") || !http {
            continue;
        }
        flows += 1;
        let hosts: Vec<&str> = meta
            .servers
            .iter()
            .map(|server| server.host.as_str())
            .collect();
        assert_eq!(
            hosts,
            vec!["external-api.kalshi.com", "api.elections.kalshi.com"],
            "{}",
            meta.channel
        );
        assert_eq!(
            meta.channel.split('/').next(),
            Some("external-api.kalshi.com"),
            "{}",
            meta.channel
        );
    }
    // Every operation of Kalshi's OpenAPI document, at its 125 path templates, each a channel the
    // desk reads and one it sends on.
    assert_eq!(flows, 250);
}

/// Kalshi's socket: one channel, served at both of its production servers, whose connections each
/// carry every message of it.
const SOCKET: &str = "kalshi/trade-api/ws/v2";

/// Kalshi's socket is compiled whole from the AsyncAPI document Kalshi serves: every message Kalshi
/// sends on it is a row told by its `type`, and every command the desk sends a row told by its
/// `cmd`, the subscribe one step deeper by the channel it names and the update by its action, so
/// each channel's subscribe states what that channel takes. The counts are of the document as
/// archived, so that a message it adds is seen.
#[test]
fn kalshi_s_socket_is_every_message_its_document_states() {
    let json: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/compiled/full.json")).expect("full.json"),
    )
    .expect("the catalog is JSON");
    let telling = |kind: &str| -> serde_json::Value {
        json["channels"]
            .as_array()
            .expect("channels")
            .iter()
            .find(|ch| ch["flow"]["kind"] == kind && ch["flow"]["channel"] == SOCKET)
            .expect("the socket's flow")["telling"]
            .clone()
    };
    let received = telling("received");
    assert_eq!(received["path"], serde_json::json!([{"key": "type"}]));
    assert_eq!(received["kinds"].as_array().expect("kinds").len(), 39);
    let sent = telling("sent");
    assert_eq!(sent["path"], serde_json::json!([{"key": "cmd"}]));
    let told = |command: &str| -> serde_json::Value {
        sent["kinds"]
            .as_array()
            .expect("kinds")
            .iter()
            .find(|kind| kind["token"]["value"] == command)
            .expect("a command")["telling"]
            .clone()
    };
    let subscribe = told("subscribe");
    assert_eq!(
        subscribe["path"],
        serde_json::json!([{"key": "params"}, {"key": "channels"}, {"position": 0}])
    );
    let subscribes = subscribe["kinds"].as_array().expect("kinds");
    assert_eq!(subscribes.len(), 15);
    for kind in subscribes {
        let channel = kind["token"]["value"].as_str().expect("a channel");
        assert_eq!(
            kind["telling"]["row"],
            format!("kalshi.ws_v2.command.subscribe.{channel}")
        );
    }
    let update = told("update_subscription");
    assert_eq!(
        update["path"],
        serde_json::json!([{"key": "params"}, {"key": "action"}])
    );
    assert_eq!(update["kinds"].as_array().expect("kinds").len(), 12);
    for command in ["unsubscribe", "list_subscriptions"] {
        assert_eq!(
            told(command)["row"],
            format!("kalshi.ws_v2.command.{command}")
        );
    }
}

#[test]
fn the_catalog_compiled_from_schemas_alone_is_in_force() {
    let catalog = catalog();
    // The inventory includes the publisher's exact replies, status classes and default
    // replies, including operations whose normal reply uses an unreadable media type.
    let flows = |kind: &str| {
        catalog
            .channels
            .iter()
            .filter(|meta| meta.flow_kind == kind)
            .count()
    };
    // Kalshi's demo is another exchange instance, so none of its places is a channel of Kalshi's,
    // and its two production hosts are one instance, so each of the 125 path templates its
    // OpenAPI document states is one channel served at both. Its socket is one channel, and its binary feed
    // one more, the desk's commands sent on both.
    // TWS's requests are a sent flow of its own: the account read's four.
    assert_eq!((flows("received"), flows("sent")), (320, 317));
    assert_eq!(catalog.channels.len(), 637);
    // Kalshi's socket compiled whole from its AsyncAPI document: 39 kinds of message it sends and
    // 29 commands the desk does, in place of the rows transcribed from its pages and the commands
    // of two scales; and Kalshi's REST compiled whole from its OpenAPI document, every one of its
    // 147 operations in both directions; its market lifecycle told one step deeper, by the event
    // each message is of, eight rows in place of one.
    assert_eq!(catalog.rows.len(), 1594);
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
        match codec::encode::unit(
            codec::transport::ws::TRANSPORT,
            &codec::Grammar::named(grammar),
            &act,
        ) {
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
        ("kalshi", SOCKET, &kalshi),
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
    let result = sent_frame(&catalog, "kalshi", SOCKET, &extra);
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

/// One change of a level a Kalshi book frame establishes, and the key it is filed under.
struct LevelRead {
    side: Side,
    price: Q,
    by: Q,
    registry: String,
    key: String,
}

fn level_change(got: &Establishes) -> LevelRead {
    let Establishes::What { assertions } = got else {
        panic!("{}", said(got));
    };
    let mut found: Vec<LevelRead> = Vec::new();
    for assertion in assertions {
        let occurrence = assertion.occurrence();
        if let Written::Venue {
            listing: _,
            entry:
                VenueEntry::LevelChange {
                    protocol: _,
                    side,
                    price,
                    by,
                },
        } = &occurrence.written
        {
            found.push(LevelRead {
                side: *side,
                price: price.clone(),
                by: by.clone(),
                registry: utf8(occurrence.key.id.registry()),
                key: utf8(occurrence.key.id.code()),
            });
        }
    }
    assert_eq!(found.len(), 1, "one change of a level");
    found.remove(0)
}

/// A Kalshi book delta files its change under one key whose price part is the price's value,
/// however the frame writes it: a no-side delta at the yes price 0.37, written 0.3700 or 0.37, is
/// one change of one level by one amount under one key, so the same change delivered on the
/// socket's two connections (each a stream of the one channel) is one entry. The control is the
/// same delta at the price 0.63, a change of another level under another key.
#[test]
fn a_book_change_is_one_entry_under_one_key_however_its_price_is_written() {
    let catalog = full_catalog();
    let fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/evidence/fixtures/kalshi/orderbook_delta_no.json"))
            .expect("the fixture"),
    )
    .expect("the fixture is JSON");
    let payload = |price: &str| -> Vec<u8> {
        let mut frame = fixture["payload"].clone();
        frame["msg"]["price_dollars"] = serde_json::Value::from(price);
        serde_json::to_vec(&frame).expect("a frame")
    };
    let read = |bytes: &[u8]| -> LevelRead {
        let grammar = match catalog.received_channel("kalshi", SOCKET) {
            Some(meta) => &meta.grammar,
            None => panic!("the catalog holds no channel kalshi | {SOCKET}"),
        };
        let node = codec::project_grammar_node(grammar, bytes).expect("a frame of Kalshi's socket");
        level_change(&received(&catalog, "kalshi", SOCKET, node, Opt::None))
    };
    let change = read(&payload("0.3700"));
    let yes_price = Q::from_u64_ratio(Sign::Pos, 37, PosMag::from_u64(100).expect("not zero"));
    assert!(change.price == yes_price, "the price is the yes price");
    assert!(matches!(change.side, Side::Sell), "a no-side level sells");
    let shorter = read(&payload("0.37"));
    assert!(
        shorter.side == change.side && shorter.price == change.price && shorter.by == change.by,
        "written shorter: another entry"
    );
    assert_eq!(
        (&shorter.registry, &shorter.key),
        (&change.registry, &change.key),
        "written shorter: another key"
    );
    let other = read(&payload("0.6300"));
    assert!(
        other.price != change.price,
        "another price is another level"
    );
    assert_ne!(other.key, change.key, "another level is another key");
}

/// Kalshi's socket subscribes its book on the yes scale, the one representation Kalshi says will
/// stay (its AsyncAPI document's migration plan for use_yes_price): the book's subscribe states
/// use_yes_price true, always, so one that states false or leaves the flag out is not as
/// described. Its CF Benchmarks subscribes state the token for every index, ["all"], always: one
/// that leaves it out, or names an index, is not as described.
#[test]
fn kalshi_s_book_is_asked_on_the_yes_scale_and_its_index_feeds_for_every_index() {
    let catalog = full_catalog();
    let subscribe = |params: &str| -> Vec<u8> {
        let act = format!(r#"{{"id":1,"cmd":"subscribe","params":{{{params}}}}}"#);
        let tree = codec::tree::parse_json_node(act.as_bytes()).expect("an act's tree");
        match codec::encode::unit(
            codec::transport::ws::TRANSPORT,
            &codec::Grammar::named(codec::kalshi_ws_v2::GRAMMAR),
            &tree,
        ) {
            Ok(codec::encode::Unit::Text(text)) => text.into_bytes(),
            other => panic!("a subscribe is written as a text message: {other:?}"),
        }
    };
    let book = r#""channels":["orderbook_delta"],"market_tickers":["KXBTC15M-TEST"]"#;
    let index = r#""channels":["cfbenchmarks_value"]"#;
    for (holds, fails) in [
        (
            format!(r#"{book},"use_yes_price":true"#),
            [format!(r#"{book},"use_yes_price":false"#), book.to_owned()],
        ),
        (
            format!(r#"{index},"index_ids":["all"]"#),
            [index.to_owned(), format!(r#"{index},"index_ids":["BRTI"]"#)],
        ),
    ] {
        let result = sent_frame(&catalog, "kalshi", SOCKET, &subscribe(&holds));
        assert!(
            matches!(result, Establishes::What { .. }),
            "{holds}: {}",
            said(&result)
        );
        for params in fails {
            let result = sent_frame(&catalog, "kalshi", SOCKET, &subscribe(&params));
            assert!(
                matches!(
                    result,
                    Establishes::NotAsDescribed {
                        of: Reading::Row { .. },
                        ..
                    }
                ),
                "{params}: {}",
                said(&result)
            );
        }
    }
}

/// The date-time strings a grammar's projection slices are stated once. Where an API's entry
/// (`apis` in `rows/sources/<origin>.json`) still states them, `codec`'s own table for its grammar
/// is that statement: equal path for path and grammar for grammar, in order. Where it states none,
/// the compiler finds them in the schemas' formats, the catalog states them, and `codec` holds no
/// table of its own for that grammar.
#[test]
fn the_compiler_slices_what_the_codec_slices() {
    let mut files: Vec<std::path::PathBuf> = fs::read_dir(root().join("rows/sources"))
        .expect("the sources")
        .map(|entry| entry.expect("a sources file").path())
        .collect();
    files.sort();
    let mut apis: Vec<serde_json::Value> = Vec::new();
    for file in &files {
        let sources: serde_json::Value =
            serde_json::from_slice(&fs::read(file).expect("a sources file"))
                .expect("the sources are JSON");
        if let Some(stated) = sources["apis"].as_array() {
            apis.extend(stated.iter().cloned());
        }
    }
    assert!(!apis.is_empty());
    for api in &apis {
        let grammar = api["grammar"].as_str().expect("a grammar");
        if api.get("slicedDateTimes").is_none() {
            assert!(
                codec::http_body_date_time_paths(grammar).is_none(),
                "{grammar}: its places come from the catalog, and codec holds no table of them"
            );
            continue;
        }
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
    let channel = "external-api.kalshi.com/trade-api/v2/markets";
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

/// What a Kalshi create the desk sends asks, read as admission reads an act: one create of
/// Kalshi's order, on its market and side, with the terms the order is asked to have, typed as a
/// listing's parameters are. An ask taken immediate-or-cancel, which may open a position, cannot
/// rest, and so stays whatever pauses trading, asks those five terms. Kalshi's create requires
/// time_in_force, and the desk always states it: the control leaves it out, and the frame asks
/// nothing a law can read.
#[test]
fn a_kalshi_create_asks_its_order_s_terms() {
    let catalog = full_catalog();
    let channel = "external-api.kalshi.com/trade-api/v2/portfolio/events/orders";
    let Some(meta) = catalog.sent_channel("kalshi", channel) else {
        panic!("the catalog describes nothing the desk sends on kalshi | {channel}");
    };
    let grammar = meta.grammar.clone();
    let descriptions = catalog.descriptions();
    let asked = |body: &serde_json::Value| {
        let bytes = serde_json::to_vec(body).expect("a body");
        let node = match codec::project_grammar_node(&grammar, &bytes) {
            Ok(node) => node,
            Err(err) => panic!("not of the grammar {grammar}: {err}"),
        };
        let mut request = codec::tree::http_request_node(
            45,
            "POST",
            "/trade-api/v2/portfolio/events/orders",
            Some(node),
        )
        .expect("a request");
        // An act's frame is the request as instructed: the record number it is sent as is the
        // custodian's to carry, so the frame leaves it out.
        if let Node::Object { members } = &mut request {
            members.retain(|member| !member.key.is(b"record"));
        }
        exact::evidence::asks(
            descriptions,
            &Flow::Sent {
                origin: Text::from_bytes(b"kalshi"),
                channel: Text::from_bytes(channel.as_bytes()),
            },
            &Opt::Some {
                value: Text::from_bytes(b"a kalshi key"),
            },
            &request,
        )
    };
    let mut body = serde_json::json!({
        "ticker": "KXBTC15M-26DEC090315-15",
        "client_order_id": "5f0c8a7e2b1d4c6f9a3e0b7d1c2f4a6e8b0d2c4f6a8e0b2d4c6f8a0e2b4d6c8f",
        "side": "ask",
        "count": "3.00",
        "price": "0.4100",
        "time_in_force": "immediate_or_cancel",
        "self_trade_prevention_type": "taker_at_cross",
        "post_only": false,
        "cancel_order_on_pause": false,
        "reduce_only": false,
        "subaccount": 0
    });
    let Some(DeskEntry::Requested { side, terms, .. }) = asked(&body) else {
        panic!("a create the desk sends asks a step of Kalshi's order");
    };
    assert!(
        matches!(side, Opt::Some { value: Side::Sell }),
        "an ask sells YES"
    );
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    let said: Vec<(String, String, String)> = terms
        .iter()
        .map(|param| {
            let value = match &param.value {
                ParamValue::Quantity { quantity } => format!(
                    "{}: {}",
                    text(quantity.id().registry()),
                    text(quantity.id().code())
                ),
                ParamValue::Flag { value } => format!("{value}"),
                ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Agreement { .. }
                | ParamValue::Source { .. }
                | ParamValue::Inline { .. }
                | ParamValue::Legs { .. } => panic!("a create's term is a quantity or a flag"),
            };
            (
                text(param.quantity.id().registry()),
                text(param.quantity.id().code()),
                value,
            )
        })
        .collect();
    let term = |code: &str, value: &str| ("term".to_owned(), code.to_owned(), value.to_owned());
    assert_eq!(
        said,
        vec![
            term("time in force", "kalshi time in force: immediate_or_cancel"),
            term(
                "self trade prevention",
                "kalshi self trade prevention: taker_at_cross"
            ),
            term("reduce only", "false"),
            term("post only", "false"),
            term("cancel order on pause", "false"),
        ],
        "the create's terms"
    );

    body.as_object_mut()
        .expect("the body is an object")
        .remove("time_in_force");
    assert!(
        asked(&body).is_none(),
        "a create that leaves out its time in force asks nothing"
    );
}

/// A listing's term by its name in the registry of terms, where its venue says it.
fn term<'a>(params: &'a [Param], name: &str) -> Option<&'a ParamValue> {
    params
        .iter()
        .find(|param| {
            param.quantity.id().registry() == b"term"
                && param.quantity.id().code() == name.as_bytes()
        })
        .map(|param| &param.value)
}

/// Whether a term is the name of a quantity in this registry, with this code.
fn names(value: Option<&ParamValue>, registry: &str, code: &str) -> bool {
    match value {
        Some(ParamValue::Quantity { quantity }) => {
            quantity.id().registry() == registry.as_bytes()
                && quantity.id().code() == code.as_bytes()
        }
        Some(
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Agreement { .. }
            | ParamValue::Source { .. }
            | ParamValue::Inline { .. }
            | ParamValue::Legs { .. },
        )
        | None => false,
    }
}

/// Whether a term names this agreement.
fn under(value: Option<&ParamValue>, code: &str) -> bool {
    match value {
        Some(ParamValue::Agreement { agreement }) => agreement.id().code() == code.as_bytes(),
        Some(
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Quantity { .. }
            | ParamValue::Source { .. }
            | ParamValue::Inline { .. }
            | ParamValue::Legs { .. },
        )
        | None => false,
    }
}

/// Kalshi's events reply states each event's own terms, and the terms of each market nested in
/// it, as the venue's listing terms, each under its own key at the venue's own update time. The
/// live capture's two events are each stated whole: KXNEXTNATOSECGEN-99 mutually exclusive, its
/// collateral returned MECNET, under its series; KXELONMARS-99 neither. A real KXBTC15M market,
/// read nested in the captured NATO event (two captures put together), states the event it names
/// itself, not the one it is nested in, its type, strike, notional value, times and settlement
/// terms, and nothing its object leaves out (no cap strike, no settlement floor). An event that
/// overrides its series' fee states the override under the names its series states its own fee
/// by, since Kalshi's override "takes precedence over the series-level fee for this event's
/// markets": with the precedence the terms state, the event's term stands wherever a market's
/// terms are gathered. The controls drop the event's "mutually exclusive" term from its output, and
/// the term is no longer said; and name the override apart from the series' fee, and the
/// event's terms no longer state a fee formula.
#[test]
fn kalshi_s_events_state_their_terms_and_their_markets_terms() {
    let catalog = full_catalog();
    let channel = "external-api.kalshi.com/trade-api/v2/events";
    let fixture = |name: &str| -> serde_json::Value {
        let path = root()
            .join("rows/evidence/fixtures/kalshi/catalog")
            .join(name);
        serde_json::from_slice(&fs::read(path).expect("a fixture")).expect("JSON")
    };
    type Stated = (String, String, Vec<Param>);
    let stated_of = |payload: &serde_json::Value, target: &str| -> Vec<Stated> {
        let bytes = serde_json::to_vec(payload).expect("a payload");
        let body = body_of(&catalog, "kalshi", channel, &bytes);
        let got = received(
            &catalog,
            "kalshi",
            channel,
            exchange(target, &[], body),
            Opt::None,
        );
        let Establishes::What { assertions } = got else {
            panic!("{}", said(&got));
        };
        let mut stated = Vec::new();
        for assertion in &assertions {
            let occurrence = assertion.occurrence();
            let Written::Venue { listing, entry } = &occurrence.written else {
                continue;
            };
            let params = match entry {
                VenueEntry::AgreementTerms { params } => params,
                VenueEntry::ListingTerms {
                    params,
                    legs: _,
                    trading_state,
                } => {
                    assert!(matches!(trading_state, Opt::None), "no state of trading");
                    params
                }
                VenueEntry::BookSnapshot { .. }
                | VenueEntry::BookHidden { .. }
                | VenueEntry::LevelNow { .. }
                | VenueEntry::LevelChange { .. }
                | VenueEntry::RowInserted { .. }
                | VenueEntry::RowUpdated { .. }
                | VenueEntry::RowDeleted { .. }
                | VenueEntry::RowsReset { .. }
                | VenueEntry::Trade { .. }
                | VenueEntry::Fill { .. }
                | VenueEntry::InterestStep { .. }
                | VenueEntry::InterestState { .. }
                | VenueEntry::Alias { .. }
                | VenueEntry::Refusal { .. }
                | VenueEntry::Attestation { .. } => continue,
            };
            assert!(
                matches!(occurrence.key.at_utc, Opt::Some { .. }),
                "terms are filed at the venue's own update time"
            );
            stated.push((
                utf8(occurrence.key.id.registry()),
                utf8(listing.id().code()),
                params.clone(),
            ));
        }
        stated
    };

    let events = fixture("rest_events_list.json");
    let stated = stated_of(
        &events["payload"],
        "/trade-api/v2/events?limit=2&status=open",
    );
    assert_eq!(stated.len(), 2, "each event's terms, once");
    let (registry, listing, params) = &stated[1];
    assert_eq!(
        (registry.as_str(), listing.as_str()),
        ("kalshi event terms", "KXNEXTNATOSECGEN-99")
    );
    assert!(term(params, "mutually exclusive") == Some(&ParamValue::Flag { value: true }));
    assert!(names(
        term(params, "collateral return"),
        "kalshi collateral return",
        "MECNET"
    ));
    assert!(under(term(params, "series"), "KXNEXTNATOSECGEN"));
    assert_eq!(params.len(), 3, "no fee override is said");
    let (_, listing, params) = &stated[0];
    assert_eq!(listing, "KXELONMARS-99");
    assert!(term(params, "mutually exclusive") == Some(&ParamValue::Flag { value: false }));
    assert!(names(
        term(params, "collateral return"),
        "kalshi collateral return",
        ""
    ));

    let mut overridden = events["payload"].clone();
    let nato = overridden["events"][1].clone();
    overridden["events"] = serde_json::json!([nato]);
    overridden["events"][0]["fee_type_override"] = serde_json::json!("quadratic_with_maker_fees");
    overridden["events"][0]["fee_multiplier_override"] = serde_json::json!(0.5);
    let stated = stated_of(&overridden, "/trade-api/v2/events?limit=1&status=open");
    assert_eq!(stated.len(), 1, "the event's terms, once");
    let (_, _, params) = &stated[0];
    assert!(
        names(
            term(params, "fee formula"),
            "kalshi fee type",
            "quadratic_with_maker_fees"
        ),
        "the event's fee formula, under the name its series states its own by"
    );
    assert!(
        term(params, "fee multiplier")
            == Some(&ParamValue::Scalar {
                value: q(Sign::Pos, 1, 2)
            }),
        "the event's fee multiplier, under the name its series states its own by"
    );
    assert_eq!(
        params.len(),
        5,
        "the override is said with the event's terms"
    );

    let market = fixture("rest_market_binary_strike.json")["payload"]["markets"][0].clone();
    let mut nested = events["payload"].clone();
    let nato = nested["events"][1].clone();
    nested["events"] = serde_json::json!([nato]);
    nested["events"][0]["markets"] = serde_json::json!([market]);
    let stated = stated_of(
        &nested,
        "/trade-api/v2/events?limit=1&status=open&with_nested_markets=true",
    );
    assert_eq!(stated.len(), 2, "the event's terms and its market's");
    let Some((_, _, params)) = stated
        .iter()
        .find(|(registry, _, _)| registry == "kalshi market terms")
    else {
        panic!("the nested market's terms are stated");
    };
    assert_eq!(stated[1].1, "KXBTC15M-26DEC071730-30");
    assert!(
        under(term(params, "event"), "KXBTC15M-26DEC071730"),
        "a market names its own event"
    );
    assert!(names(
        term(params, "market type"),
        "kalshi market type",
        "binary"
    ));
    assert!(names(
        term(params, "strike type"),
        "kalshi strike type",
        "greater_or_equal"
    ));
    assert!(
        term(params, "floor strike")
            == Some(&ParamValue::Scalar {
                value: q(Sign::Pos, 4_766_016, 100)
            })
    );
    assert!(
        term(params, "notional value")
            == Some(&ParamValue::Scalar {
                value: q(Sign::Pos, 1, 1)
            })
    );
    assert!(
        term(params, "settlement timer")
            == Some(&ParamValue::Scalar {
                value: q(Sign::Pos, 1, 1)
            })
    );
    assert!(term(params, "can close early") == Some(&ParamValue::Flag { value: true }));
    assert!(names(
        term(params, "settlement bounds"),
        "kalshi settlement bounds",
        "default"
    ));
    assert!(names(
        term(params, "price level structure"),
        "kalshi price level structure",
        "tapered_deci_cent"
    ));
    for instant in [
        "open time",
        "close time",
        "expected expiration",
        "latest expiration",
    ] {
        assert!(
            matches!(term(params, instant), Some(ParamValue::Instant { .. })),
            "{instant}"
        );
    }
    assert!(
        term(params, "cap strike").is_none(),
        "no cap strike is said"
    );
    assert!(
        term(params, "settlement floor").is_none(),
        "no settlement floor is said"
    );
    let stated_market = &nested["events"][0]["markets"][0];
    for (name, field) in [
        ("primary rules", "rules_primary"),
        ("secondary rules", "rules_secondary"),
    ] {
        let Some(ParamValue::Inline { source, text }) = term(params, name) else {
            panic!("the market publishes {name}");
        };
        assert_eq!(source.id().registry(), b"kalshi market rule descriptions");
        assert_eq!(
            text.bytes(),
            stated_market[field].as_str().unwrap().as_bytes()
        );
    }
    assert_eq!(params.len(), 15, "the market's terms, each once");
}

/// PMUS's events reply states, for each market nested in an event, the market's own terms and its
/// event's, each under its own key at the venue's own update time. The live capture of 9 December
/// 2026 is PMUS's year-end Bitcoin price range ladder: 28 crypto buckets, each of type RANGE, which
/// PMUS defines as a "Ladder of mutually exclusive buckets that tile the price line. Exactly one
/// leg pays." So every bucket states its event mutually exclusive and collectively exhaustive, and
/// nothing else of it, and all 28 say it alike. An interior bucket states its event, its type and
/// asset class, its bounds, its tick, its least order, its fee coefficient, its index and its
/// settlement instant, and no strike and no window start, which a ladder does not have. The
/// controls turn one bucket's type to ABOVE_BELOW, which PMUS defines as a ladder of independent
/// instruments: that bucket states its event not mutually exclusive and says nothing of
/// exhaustiveness, and the event's terms at its one key are no longer alike; and another bucket's
/// asset class to COMMODITY, outside the crypto families PMUS's definitions are of: it states
/// nothing of its event.
#[test]
fn pmus_s_events_state_their_markets_terms_and_whether_exactly_one_pays() {
    let catalog = full_catalog();
    let channel = "gateway.polymarket.us/v1/events";
    let path =
        root().join("rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json");
    let fixture: serde_json::Value =
        serde_json::from_slice(&fs::read(path).expect("a fixture")).expect("JSON");
    type Stated = (String, String, Vec<Param>);
    let stated_of = |payload: &serde_json::Value| -> Vec<Stated> {
        let bytes = serde_json::to_vec(payload).expect("a payload");
        let body = body_of(&catalog, "polymarket-us", channel, &bytes);
        let got = received(
            &catalog,
            "polymarket-us",
            channel,
            exchange(
                "/v1/events?limit=1&active=true&closed=false&tagSlug=bitcoin-neg-risk",
                &[],
                body,
            ),
            Opt::None,
        );
        let Establishes::What { assertions } = got else {
            panic!("{}", said(&got));
        };
        let mut stated = Vec::new();
        for assertion in &assertions {
            let occurrence = assertion.occurrence();
            let Written::Venue { listing, entry } = &occurrence.written else {
                continue;
            };
            let params = match entry {
                VenueEntry::AgreementTerms { params } => params,
                VenueEntry::ListingTerms {
                    params,
                    legs: _,
                    trading_state,
                } => {
                    assert!(matches!(trading_state, Opt::None), "no state of trading");
                    params
                }
                VenueEntry::BookSnapshot { .. }
                | VenueEntry::BookHidden { .. }
                | VenueEntry::LevelNow { .. }
                | VenueEntry::LevelChange { .. }
                | VenueEntry::RowInserted { .. }
                | VenueEntry::RowUpdated { .. }
                | VenueEntry::RowDeleted { .. }
                | VenueEntry::RowsReset { .. }
                | VenueEntry::Trade { .. }
                | VenueEntry::Fill { .. }
                | VenueEntry::InterestStep { .. }
                | VenueEntry::InterestState { .. }
                | VenueEntry::Alias { .. }
                | VenueEntry::Refusal { .. }
                | VenueEntry::Attestation { .. } => continue,
            };
            assert!(
                matches!(occurrence.key.at_utc, Opt::Some { .. }),
                "terms are filed at the venue's own update time"
            );
            stated.push((
                utf8(occurrence.key.id.registry()),
                utf8(listing.id().code()),
                params.clone(),
            ));
        }
        stated
    };
    let of = |stated: &[Stated], registry: &str| -> Vec<Stated> {
        stated
            .iter()
            .filter(|(r, _, _)| r == registry)
            .cloned()
            .collect()
    };

    let stated = stated_of(&fixture["payload"]);
    let events = of(&stated, "polymarket-us event terms");
    let markets = of(&stated, "polymarket-us market terms");
    assert_eq!(markets.len(), 28, "each bucket's terms, once");
    assert_eq!(events.len(), 28, "each bucket states its event's terms");
    for (_, listing, params) in &events {
        assert_eq!(listing, "btc-pricerange-yr-12-31-2026");
        assert!(term(params, "mutually exclusive") == Some(&ParamValue::Flag { value: true }));
        assert!(term(params, "collectively exhaustive") == Some(&ParamValue::Flag { value: true }));
        assert_eq!(params.len(), 2, "the event's terms, each once");
    }
    assert!(
        events.windows(2).all(|pair| pair[0] == pair[1]),
        "every bucket states its event's terms alike"
    );

    let Some((_, _, params)) = markets
        .iter()
        .find(|(_, listing, _)| listing == "cpc-btc-pricerange-yr-12-31-2026-47500")
    else {
        panic!("the interior bucket's terms are stated");
    };
    assert!(
        under(term(params, "event"), "btc-pricerange-yr-12-31-2026"),
        "a market names the event it is listed in"
    );
    assert!(names(
        term(params, "market type"),
        "polymarket-us asset price market type",
        "ASSET_PRICE_MARKET_TYPE_RANGE"
    ));
    assert!(names(
        term(params, "asset class"),
        "polymarket-us asset class",
        "ASSET_CLASS_CRYPTO"
    ));
    assert!(names(
        term(params, "range kind"),
        "polymarket-us asset price range kind",
        "ASSET_PRICE_RANGE_KIND_INTERIOR"
    ));
    assert!(
        term(params, "range lower")
            == Some(&ParamValue::Scalar {
                value: q(Sign::Pos, 45_000, 1)
            })
    );
    assert!(
        term(params, "range upper")
            == Some(&ParamValue::Scalar {
                value: q(Sign::Pos, 4_999_999, 100)
            })
    );
    for (name, value) in [
        ("tick", q(Sign::Pos, 1, 100)),
        ("minimum order quantity", q(Sign::Pos, 1, 100)),
        ("least fill", q(Sign::Pos, 1, 100)),
        ("fee coefficient", q(Sign::Pos, 11, 100)),
    ] {
        assert!(
            term(params, name) == Some(&ParamValue::Scalar { value }),
            "{name}"
        );
    }
    assert!(names(
        term(params, "settlement index"),
        "polymarket-us index symbol",
        "BRTI"
    ));
    assert!(matches!(
        term(params, "window end"),
        Some(ParamValue::Instant { .. })
    ));
    assert!(
        term(params, "window start").is_none(),
        "a ladder has no window start"
    );
    assert!(term(params, "strike").is_none(), "a range has no strike");
    assert!(matches!(
        term(params, "product kind"),
        Some(ParamValue::Quantity { quantity }) if quantity.id().code() == b"straight"
    ));
    assert_eq!(params.len(), 14, "the market's terms, each once");

    let mut control = fixture["payload"].clone();
    control["events"][0]["markets"][0]["assetPriceTerms"]["marketType"] =
        serde_json::json!("ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW");
    let events = of(&stated_of(&control), "polymarket-us event terms");
    assert_eq!(
        events.len(),
        28,
        "each bucket states its event's terms once"
    );
    let independent: Vec<&Stated> = events
        .iter()
        .filter(|(_, _, params)| {
            term(params, "mutually exclusive") == Some(&ParamValue::Flag { value: false })
        })
        .collect();
    assert_eq!(
        independent.len(),
        1,
        "a bucket of independent instruments states its event not mutually exclusive"
    );
    assert!(
        term(&independent[0].2, "collectively exhaustive").is_none(),
        "and says nothing of exhaustiveness"
    );
    assert_eq!(independent[0].2.len(), 1);
    assert!(
        !events.windows(2).all(|pair| pair[0] == pair[1]),
        "the event's terms at its one key are no longer alike"
    );

    let mut control = fixture["payload"].clone();
    control["events"][0]["markets"][1]["assetPriceTerms"]["asset"]["assetClass"] =
        serde_json::json!("ASSET_CLASS_COMMODITY");
    let stated = stated_of(&control);
    assert_eq!(
        of(&stated, "polymarket-us event terms").len(),
        27,
        "a bucket outside the crypto families states nothing of its event"
    );
    assert_eq!(of(&stated, "polymarket-us market terms").len(), 28);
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
    let channel = "external-api.kalshi.com/trade-api/v2/markets";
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
/// and so must every command on Kalshi's socket (its connection is authenticated at the
/// handshake); its markets read and PMUS's gateway markets and events reads need not, and NWS's
/// reads need not, since the
/// scheme NWS names besides an optional key is a User-Agent its document says identifies the
/// application, and BLS's series read need not, since its page states what unregistered users
/// may query. The writers name PMUS's channels as the keeper of the accounts their keys act for.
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
    assert_eq!(stated.len(), 300, "requests");
    assert_eq!(
        stated
            .values()
            .filter(|authenticated| **authenticated)
            .count(),
        144,
        "authenticated requests"
    );
    for (row, expected) in [
        ("kalshi_openapi.GetBalance.request", true),
        ("kalshi_openapi.GetOrder.request", true),
        ("kalshi_openapi.GetDeposits.request", true),
        ("kalshi_openapi.CreateOrderV2.request", true),
        ("kalshi_openapi.CancelOrderV2.request", true),
        ("kalshi_openapi.GetMarkets.request", false),
        (
            "pmus_portfolio_openapi.AccountService_GetAccountBalances.request",
            true,
        ),
        (
            "pmus_markets_openapi.MarketService_GetMarkets.request",
            false,
        ),
        ("pmus_events_openapi.EventsService_GetEvents.request", false),
        ("nws_api_openapi.point.request", false),
        ("bls.request.bls_api_v2_timeseries_data", false),
        (
            "pmus_orders_openapi.OrdersService_CreateOrder.request",
            true,
        ),
        (
            "pmus_orders_openapi.OrdersService_CancelOrder.request",
            true,
        ),
        ("kalshi.ws_v2.command.subscribe.orderbook_delta", true),
        ("coinbase.ws.command.subscribe.heartbeats", false),
        ("coinbase.ws.command.subscribe.level2", false),
        ("coinbase.ws_user.command.subscribe.user", true),
        (
            "coinbase.ws_user.command.subscribe.futures_balance_summary",
            true,
        ),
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

/// The parameters a fill of the desk's own PMUS order on a straight is charged under, each taken
/// from an entry the catalog establishes, as admission takes them: the order's entry, which PMUS's
/// API create states of every order it makes (its own term "order entry"), and the listing's
/// product kind, which PMUS's events reply states of every market it lists ("product kind").
fn pmus_desk_straight_terms(catalog: &LoadedCatalog) -> Vec<Param> {
    let orders = "api.polymarket.us/v1/orders";
    let Some(meta) = catalog.sent_channel("polymarket-us", orders) else {
        panic!("the catalog describes nothing the desk sends on polymarket-us | {orders}");
    };
    let body = serde_json::json!({
        "marketSlug": "cpc-btc-updown-15m-2026-12-03-1300z",
        "type": "ORDER_TYPE_LIMIT",
        "intent": "ORDER_INTENT_BUY_LONG",
        "price": {"value": "0.62", "currency": "USD"},
        "quantity": 10,
        "tif": "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
        "participateDontInitiate": false,
        "manualOrderIndicator": "MANUAL_ORDER_INDICATOR_AUTOMATIC"
    });
    let bytes = serde_json::to_vec(&body).expect("a body");
    let node = match codec::project_grammar_node(&meta.grammar, &bytes) {
        Ok(node) => node,
        Err(err) => panic!("not of the grammar {}: {err}", meta.grammar),
    };
    let mut request =
        codec::tree::http_request_node(45, "POST", "/v1/orders", Some(node)).expect("a request");
    // An act's frame is the request as instructed: the record it is sent as is the custodian's.
    if let Node::Object { members } = &mut request {
        members.retain(|member| !member.key.is(b"record"));
    }
    let Some(DeskEntry::Requested { terms: asked, .. }) = exact::evidence::asks(
        catalog.descriptions(),
        &Flow::Sent {
            origin: Text::from_bytes(b"polymarket-us"),
            channel: Text::from_bytes(orders.as_bytes()),
        },
        &Opt::Some {
            value: Text::from_bytes(PMUS_KEY.as_bytes()),
        },
        &request,
    ) else {
        panic!("the desk's PMUS create asks its order's terms");
    };
    let Some(entry) = asked
        .into_iter()
        .find(|param| param.quantity.id().code() == b"order entry")
    else {
        panic!("PMUS's API create states its order's entry");
    };

    let events = "gateway.polymarket.us/v1/events";
    let fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(
            root()
                .join("rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json"),
        )
        .expect("a fixture"),
    )
    .expect("JSON");
    let bytes = serde_json::to_vec(&fixture["payload"]).expect("a payload");
    let got = received(
        catalog,
        "polymarket-us",
        events,
        exchange(
            "/v1/events?limit=1&active=true&closed=false&tagSlug=bitcoin-neg-risk",
            &[],
            body_of(catalog, "polymarket-us", events, &bytes),
        ),
        Opt::None,
    );
    let Establishes::What { assertions } = got else {
        panic!("{}", said(&got));
    };
    let kind = assertions
        .iter()
        .find_map(|assertion| match &assertion.occurrence().written {
            Written::Venue {
                entry: VenueEntry::ListingTerms { params, .. },
                ..
            } => params
                .iter()
                .find(|param| param.quantity.id().code() == b"product kind")
                .cloned(),
            Written::Publisher { .. }
            | Written::Power { .. }
            | Written::Venue { .. }
            | Written::Rail { .. }
            | Written::Keeper { .. }
            | Written::Issuer { .. }
            | Written::Parties { .. } => None,
        });
    let Some(kind) = kind else {
        panic!("PMUS's events reply states each market's product kind");
    };
    vec![entry, kind]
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

/// PMUS's fills are on the view as fills, each charged what PMUS charged it by the catalog's own
/// order terms. Each trade of the 5 December capture states a fill: the account's own execution,
/// the order it filled, its role (taker where the account was the aggressor), its price on the
/// YES book and its quantity, under the order protocol PMUS's own book statement names. A fill's
/// charge is its exact fee by the term in force (0.0695 x C x p x (1 - p) for an API taker,
/// nothing for a maker below Tier 2) through the order's fold: a buy rounds to the cent, half to
/// even, the exact fee each price has gathered in the order, a sale each fill's own, and either is
/// cut to what is left under the banker's rounding of the order's cumulative exact fee. All 1,258
/// fills of 650 orders, 244 taker, each of an order the API entered: no order was charged more
/// than the rounding of its cumulative exact fee, the bound funding reads; the fold gives every fill
/// its charge, in a sequence its timestamps allow; and against each fill's own rounding, PMUS cut
/// four (each to hold an order to its cap) and raised three (each a buy's second fill at a price,
/// rounded with the first), which its page's "only reduce" leaves unsaid.
#[test]
fn pmus_s_fills_are_charged_through_the_order_s_fold() {
    let catalog = full_catalog();
    let terms = catalog.terms();

    let frame: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/evidence/fixtures/polymarket-us/book_open_no_settlement.json"))
            .expect("a book frame"),
    )
    .expect("JSON");
    let channel = "polymarket-us/v1/ws/markets";
    let bytes = serde_json::to_vec(&frame["payload"]).expect("a payload");
    let book = received(
        &catalog,
        "polymarket-us",
        channel,
        body_of(&catalog, "polymarket-us", channel, &bytes),
        Opt::None,
    );
    let Establishes::What { assertions } = book else {
        panic!("{}", said(&book));
    };
    let mut protocol: Option<Protocol> = None;
    for assertion in &assertions {
        if let Written::Venue {
            entry: VenueEntry::BookSnapshot { protocol: of, .. },
            ..
        } = &assertion.occurrence().written
        {
            protocol = Some(of.clone());
        }
    }
    let protocol = protocol.expect("PMUS's book names its order protocol");

    let replies = pmus_capture();
    let mut stated: BTreeMap<String, (Q, String, String)> = BTreeMap::new();
    for captured in &replies {
        if captured.channel != "api.polymarket.us/v1/portfolio/activities" {
            continue;
        }
        let page: serde_json::Value =
            serde_json::from_slice(&captured.bytes).expect("a page is JSON");
        for activity in page["activities"].as_array().expect("activities") {
            let trade = &activity["trade"];
            if trade.is_null() {
                continue;
            }
            let mine = if trade["isAggressor"].as_bool().expect("a flag") {
                &trade["aggressorExecution"]
            } else {
                &trade["passiveExecution"]
            };
            assert!(
                trade["comboLegDetails"]
                    .as_array()
                    .is_some_and(|legs| legs.is_empty()),
                "every trade of the capture is of a straight"
            );
            let text = |value: &serde_json::Value| value.as_str().expect("a string").to_owned();
            stated.insert(
                text(&mine["id"]),
                (
                    decimal(&text(&mine["commissionNotionalCollected"]["value"])),
                    instant_key(&text(&mine["transactTime"])),
                    text(&mine["order"]["manualOrderIndicator"]),
                ),
            );
        }
    }

    // Each fill as the catalog establishes it, and the cash each of the account's executions moved
    // before its fee, as its keeper posting states it (the fold's revenue).
    let mut found: Vec<(String, String, Role, Q, Q)> = Vec::new();
    let mut revenue_of: BTreeMap<String, Q> = BTreeMap::new();
    for captured in &replies {
        let body = body_of(
            &catalog,
            "polymarket-us",
            &captured.channel,
            &captured.bytes,
        );
        let got = received(
            &catalog,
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
            match &occurrence.written {
                Written::Keeper {
                    entry: KeeperEntry::Posting { amount, .. },
                    ..
                } if occurrence.key.id.registry() == b"polymarket-us execution" => {
                    revenue_of.insert(utf8(occurrence.key.id.code()), amount.clone());
                }
                Written::Venue {
                    entry:
                        VenueEntry::Fill {
                            interest,
                            liquidity_role,
                            trade_id,
                            price,
                            qty,
                            ..
                        },
                    ..
                } => {
                    let role = match liquidity_role {
                        Opt::Some { value } => value.clone(),
                        Opt::None => panic!("the fill {} states its role", utf8(trade_id.code())),
                    };
                    found.push((
                        utf8(interest.id().code()),
                        utf8(trade_id.code()),
                        role,
                        qty.clone(),
                        price.clone(),
                    ));
                }
                Written::Publisher { .. }
                | Written::Power { .. }
                | Written::Venue { .. }
                | Written::Rail { .. }
                | Written::Keeper { .. }
                | Written::Issuer { .. }
                | Written::Parties { .. } => {}
            }
        }
    }
    let mut orders: BTreeMap<String, Vec<FillSeen>> = BTreeMap::new();
    let mut automatic: BTreeMap<String, Vec<FillSeen>> = BTreeMap::new();
    let mut takers = 0;
    for (order, id, role, qty, price) in found {
        let (charged, at, indicator) = stated[&id].clone();
        let Some(revenue) = revenue_of.get(&format!("{}:{id}", id.len())) else {
            panic!("the execution {id} posts the cash it moved");
        };
        if role.id().code() == b"taker" {
            takers += 1;
        }
        let fill = FillSeen {
            role,
            qty,
            price,
            revenue: revenue.clone(),
            charged,
            at,
        };
        if indicator == "MANUAL_ORDER_INDICATOR_AUTOMATIC" {
            automatic
                .entry(order.clone())
                .or_default()
                .push(fill.clone());
        }
        orders.entry(order).or_default().push(fill);
    }
    let fills: usize = orders.values().map(Vec::len).sum();
    let automatic_fills: usize = automatic.values().map(Vec::len).sum();
    assert_eq!(
        (fills, takers, orders.len(), automatic_fills),
        (1258, 244, 650, 1258),
        "every trade of the account is a fill, of an order the API entered"
    );

    let cent = decimal("0.01");
    let quantum = PosQ::unit_fraction(PosMag::from_u64(100).expect("a hundred is more than zero"));
    // The parameters each fill's charge is in force under, as the catalog establishes them: its
    // order placed through PMUS's API (the capture's orders are the earlier desk's own, every one an
    // automated order PMUS states so, as the API's create states of every order it makes), and its
    // listing a straight (no trade of the capture has a combo's legs).
    let straight = pmus_desk_straight_terms(&catalog);
    // And the account's maker rebate tier, which PMUS states only through an API our key does not
    // reach, as its own fills establish it: of the tiers PMUS states, the one under which the
    // order's fold gives every fill what PMUS charged it, a maker's rebate being credited at its
    // fill. Exactly one does: Tier 1, under which a straight's maker fill is charged nothing.
    let maker_tier = exact::description::Code {
        registry: Text::from_bytes(b"term"),
        code: Text::from_bytes(b"maker rebate tier"),
    };
    let Opt::Some { value: tiers } = terms.term_value_params(&maker_tier) else {
        panic!("PMUS states its maker rebate tiers");
    };
    let cent_grid = decimal("0.01");
    let under = |tier: &Param| -> Vec<Param> {
        let mut with = straight.clone();
        with.push(tier.clone());
        with
    };
    let reproducing: Vec<Param> = tiers
        .iter()
        .filter(|tier| {
            fills_reproduced(terms, &protocol, &orders, &under(tier), &cent_grid) == 1258
        })
        .cloned()
        .collect();
    let [tier] = reproducing.as_slice() else {
        panic!("exactly one stated maker tier reproduces the account's fills");
    };
    assert!(
        matches!(&tier.value, ParamValue::Quantity { quantity } if quantity.id().code() == b"1"),
        "the account made at Tier 1"
    );
    let in_force = under(tier);
    let exact_of = |fill: &FillSeen| match terms.fill_charge(
        &protocol,
        &fill.role,
        &fill.qty,
        &fill.price,
        &in_force,
    ) {
        Opt::Some { value } => value,
        Opt::None => panic!("the terms fix a charge on every fill"),
    };

    // The cap funding's bound reads: no order is charged more than the rounding of its cumulative
    // exact fee.
    let mut at_cap = 0;
    for (order, order_fills) in &orders {
        let exact = order_fills
            .iter()
            .fold(Q::zero(), |sum, fill| sum.add(&exact_of(fill)));
        let charged = order_fills
            .iter()
            .fold(Q::zero(), |sum, fill| sum.add(&fill.charged));
        let cap = match terms.fold_cap(&protocol, &exact) {
            Opt::Some { value } => value,
            Opt::None => panic!("PMUS's order fold states its cap"),
        };
        match cap.sub(&charged) {
            Q::Zero => at_cap += 1,
            Q::Of {
                sign: Sign::Pos, ..
            } => {}
            Q::Of {
                sign: Sign::Neg, ..
            } => panic!("{order} was charged more than the rounding of its cumulative exact fee"),
        }
    }
    assert_eq!(at_cap, 645, "orders charged exactly that rounding");

    // The fold gives every fill its charge.
    let reproduced = fills_reproduced(terms, &protocol, &orders, &in_force, &cent);
    let unreproduced: Vec<&str> = orders
        .iter()
        .filter(|(_, order_fills)| {
            !sequences(order_fills).iter().any(|sequence| {
                let stated: Vec<Q> = sequence.iter().map(|fill| fill.charged.clone()).collect();
                charged_through(terms, &protocol, sequence, &in_force, &cent) == stated
            })
        })
        .map(|(order, _)| order.as_str())
        .collect();
    assert!(
        unreproduced.is_empty(),
        "orders the fold misses: {unreproduced:?}"
    );
    assert_eq!(reproduced, 1258);

    // Each fill against its own rounded exact fee: PMUS cut four below it, each to hold its order to
    // the cap, and raised three above it, each a buy's fill rounded with an earlier one at its price;
    // the fold gives all seven.
    let (mut cut, mut above) = (0, 0);
    for fill in orders.values().flatten() {
        match Rounding::HalfEven
            .apply(&quantum, &exact_of(fill))
            .sub(&fill.charged)
        {
            Q::Zero => {}
            Q::Of {
                sign: Sign::Pos, ..
            } => cut += 1,
            Q::Of {
                sign: Sign::Neg, ..
            } => above += 1,
        }
    }
    assert_eq!((cut, above), (4, 3));
}

/// PMUS's order book read states a market's whole book ("Get full market order book and stats"),
/// each level a price and the contracts at it, under PMUS's order protocol, at the instant of the
/// book's last update (`transactTime`, "Server timestamp of update" in PMUS's shared message
/// reference), filed apart from the socket's statement of its top levels, since the two state
/// different extents. The read of 9 December 2026 at 16:58:10 UTC states 8 bids from 792.10 at
/// 0.19 and 14 offers from 0.10 at 0.20, as of 16:57:21.705825970 UTC.
#[test]
fn a_pmus_book_read_is_its_market_s_whole_book_at_its_last_update() {
    let catalog = full_catalog();
    let fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(
            root().join("rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json"),
        )
        .expect("a fixture"),
    )
    .expect("JSON");
    let channel = "gateway.polymarket.us/v1/markets/{slug}/book";
    let bytes = serde_json::to_vec(&fixture["payload"]).expect("a payload");
    let body = body_of(&catalog, "polymarket-us", channel, &bytes);
    let got = received(
        &catalog,
        "polymarket-us",
        channel,
        exchange(
            "/v1/markets/cpc-btc-pricerange-yr-12-31-2026-47500/book",
            &[],
            body,
        ),
        Opt::None,
    );
    let Establishes::What { assertions } = got else {
        panic!("{}", said(&got));
    };
    assert_eq!(assertions.len(), 1, "a book read establishes one entry");
    let occurrence = assertions[0].occurrence();
    let Written::Venue {
        listing,
        entry:
            VenueEntry::BookSnapshot {
                protocol,
                bids,
                asks,
                extent,
            },
    } = &occurrence.written
    else {
        panic!("the entry is not a venue's book");
    };
    assert_eq!(
        listing.id().code(),
        b"cpc-btc-pricerange-yr-12-31-2026-47500"
    );
    assert_eq!(protocol.id().code(), b"polymarket-us order");
    assert!(
        *extent == BookExtent::Whole,
        "PMUS states its book read whole"
    );
    assert_eq!((bids.len(), asks.len()), (8, 14));
    assert!(bids[0].price == decimal("0.19") && bids[0].qty == decimal("792.1"));
    assert!(asks[0].price == decimal("0.2") && asks[0].qty == decimal("0.1"));
    assert_eq!(occurrence.key.id.registry(), b"polymarket-us book read");
    assert!(
        matches!(occurrence.key.seq, Opt::None),
        "a read numbers no deliveries"
    );
    assert!(
        matches!(&occurrence.key.at_utc, Opt::Some { value } if *value.ticks_ns() == Int::of(Sign::Pos, Mag::from_u64(1_796_835_441_705_825_970))),
        "the read is filed at the instant of the book's last update"
    );
}

/// Each list of table values in a message the desk sends states how its elements are asked, so
/// the desk knows how many requests an act makes and against which limit, and a list of other
/// values may state it too. Kalshi's book subscribe names its markets together, one subscription
/// a connection of at most 500,000 markets, and its CF Benchmarks subscribes their indices
/// together; IBKR's account summary tags together, one comma separated list in one request,
/// against a limit of two active summaries; and every list in an HTTP query together, as part of
/// one request's target. No other list states it.
#[test]
fn every_list_the_desk_sends_states_how_its_elements_are_asked() {
    let catalog = full_catalog();
    for (row, place, asked) in [
        (
            "kalshi.ws_v2.command.subscribe.orderbook_delta",
            "params.market_tickers",
            Asked::Together,
        ),
        (
            "kalshi.ws_v2.command.subscribe.cfbenchmarks_value",
            "params.index_ids",
            Asked::Together,
        ),
        (
            "kalshi.ws_v2.command.subscribe.cfbenchmarks_value_5hz",
            "params.index_ids",
            Asked::Together,
        ),
        (
            "ibkr.tws_proto.req_account_summary",
            "tags",
            Asked::Together,
        ),
        (
            "pmus_portfolio_openapi.PortfolioService_GetActivities.request",
            "query.types",
            Asked::Together,
        ),
        (
            "pmus_markets_openapi.MarketService_GetMarkets.request",
            "query.sportsMarketTypes",
            Asked::Together,
        ),
        (
            "coinbase_advanced_openapi.RetailBrokerageApi_GetFills.request",
            "query.order_types",
            Asked::Together,
        ),
        (
            "coinbase_advanced_openapi.RetailBrokerageApi_GetFills.request",
            "query.product_types",
            Asked::Together,
        ),
    ] {
        assert_eq!(catalog.asked(row, place), Some(asked), "{row} {place}");
    }
    let stated: usize = catalog.rows.iter().map(|row| row.asked.len()).sum();
    assert_eq!(
        stated, 12,
        "every list of table values the desk sends, and the lists that state it besides"
    );
}

/// The credential Kalshi's replies are read under: the lowercase-hex SPKI digest of a key this
/// test states. The captures record no key, so the member their replies name is this statement.
const KALSHI_KEY: &str = "7b2e9c1d4f6a8b0c3e5d7f9a1b3c5e7d9f0a2b4c6d8e0f1a3b5c7d9e1f2a4b6c";

/// The instant Kalshi's window opens, 2026-12-03T09:56:26Z: the retired recorder's first reading
/// of Kalshi's balance, 100.31 (`data/equity_history.jsonl`, its first line). No reply of Kalshi's
/// states the balance then, so the opening is that record's, named as such.
const KALSHI_WINDOW_OPENS: i64 = 1_796_291_786;

fn q(sign: Sign, numerator: u64, denominator: u64) -> Q {
    Q::from_u64_ratio(
        sign,
        numerator,
        PosMag::from_u64(denominator).expect("positive"),
    )
}

/// A fixed-point dollar text with at most four places, in ten-thousandths.
fn ten_thousandths(text: &str) -> i64 {
    let (whole, places) = match text.split_once('.') {
        Some(parts) => parts,
        None => (text, ""),
    };
    let padded = format!("{places:0<4}");
    whole.parse::<i64>().expect("whole dollars") * 10_000
        + padded.parse::<i64>().expect("four places")
}

/// Kalshi attests the account's balance at the instant it says the balance was last updated, its
/// reply's `updated_ts`, so a read after a fill is a later statement under the account's key and
/// not a second reading of one instant. The two retained reads of 5 December 2026 each give one
/// attestation of $22.6911, at 1796454048 and 1796456444 seconds past the epoch, which keyed at no
/// instant were one statement made twice.
#[test]
fn kalshi_attests_a_balance_at_the_instant_it_was_last_updated() {
    let catalog = full_catalog();
    let signed = || Opt::Some {
        value: Text::from_bytes(KALSHI_KEY.as_bytes()),
    };
    let mut attested: Vec<(Q, Int)> = Vec::new();
    for captured in &kalshi_capture() {
        if captured.channel != "external-api.kalshi.com/trade-api/v2/portfolio/balance" {
            continue;
        }
        let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
        let node = exchange(&captured.target, &[], body);
        let got = received(&catalog, "kalshi", &captured.channel, node, signed());
        let Establishes::What { assertions } = got else {
            panic!("{}: {}", captured.file, said(&got));
        };
        for assertion in &assertions {
            let occurrence = assertion.occurrence();
            if let Written::Keeper {
                entry: KeeperEntry::Attestation { value, .. },
                ..
            } = &occurrence.written
            {
                let at = match &occurrence.key.at_utc {
                    Opt::Some { value } => value.ticks_ns().clone(),
                    Opt::None => panic!("{}: a balance is attested at its update", captured.file),
                };
                attested.push((value.clone(), at));
            }
        }
    }
    let second = |seconds: u64| {
        Int::of(
            Sign::Pos,
            Mag::from_u64(seconds).mul(&Mag::from_u64(1_000_000_000)),
        )
    };
    assert!(
        attested
            == vec![
                (decimal("22.6911"), second(1_796_454_048)),
                (decimal("22.6911"), second(1_796_456_444)),
            ]
    );
}

/// The desk's own order goes by two names, the one the desk gave it at its act and the one Kalshi
/// gave it, and Kalshi states both: its reply to a create pairs its order id with the client order
/// id the create asked under, and every order its orders reads state carries both. Each pair is
/// filed under each name, so a fill, which names only Kalshi's order id, is found under the act's
/// name, and two names on one side for one on the other disagree under that name's key. On the
/// capture of 5 December 2026 the orders reads it holds name the orders of 198 of its 208 fills,
/// each by a client order id that is not empty. The other ten fills' orders are on pages of the
/// lists the capture did not take: no list or single read of it states them. The executed orders
/// alone name 196, since the order whose two fills came to 10.37 of 11 was canceled.
#[test]
fn the_desk_s_order_goes_by_its_own_name_and_by_kalshi_s() {
    let catalog = full_catalog();
    let signed = || Opt::Some {
        value: Text::from_bytes(KALSHI_KEY.as_bytes()),
    };
    // Each alias established: its key's registry, its listing, the desk's name, Kalshi's name.
    let aliases_of = |got: Establishes| -> Vec<(String, String, String, String)> {
        let Establishes::What { assertions } = got else {
            panic!("{}", said(&got));
        };
        let mut out = Vec::new();
        for assertion in &assertions {
            let occurrence = assertion.occurrence();
            if let Written::Venue {
                listing,
                entry: VenueEntry::Alias { interest, alias },
            } = &occurrence.written
            {
                out.push((
                    utf8(occurrence.key.id.registry()),
                    utf8(listing.id().code()),
                    utf8(interest.id().code()),
                    utf8(alias.id().code()),
                ));
            }
        }
        out
    };

    let channel = "external-api.kalshi.com/trade-api/v2/portfolio/events/orders";
    let grammar = match catalog.sent_channel("kalshi", channel) {
        Some(meta) => meta.grammar.clone(),
        None => panic!("the catalog describes nothing the desk sends on kalshi | {channel}"),
    };
    let market = "KXBTC15M-26DEC090315-15";
    let client = "5f0c8a7e2b1d4c6f9a3e0b7d1c2f4a6e8b0d2c4f6a8e0b2d4c6f8a0e2b4d6c8f";
    let order = "3b23c1c7-f4ef-4f0d-8b9a-9e53c61f1a0d";
    let asked = serde_json::json!({
        "ticker": market,
        "client_order_id": client,
        "side": "ask",
        "count": "3.00",
        "price": "0.4100",
        "time_in_force": "immediate_or_cancel",
        "self_trade_prevention_type": "taker_at_cross",
        "post_only": false,
        "cancel_order_on_pause": false,
        "reduce_only": false,
        "subaccount": 0
    });
    let request_body =
        match codec::project_grammar_node(&grammar, &serde_json::to_vec(&asked).expect("a body")) {
            Ok(node) => node,
            Err(err) => panic!("not of the grammar {grammar}: {err}"),
        };
    let replied = serde_json::json!({
        "order_id": order,
        "client_order_id": client,
        "fill_count": "3.00",
        "remaining_count": "0.00",
        "average_fill_price": "0.4100",
        "average_fee_paid": "0.0170",
        "ts_ms": 1_796_900_000_123_u64
    });
    let reply_body = body_of(
        &catalog,
        "kalshi",
        channel,
        &serde_json::to_vec(&replied).expect("a body"),
    );
    let node = codec::tree::http_exchange_node(
        46,
        "POST",
        "/trade-api/v2/portfolio/events/orders",
        Some(request_body),
        201,
        &[],
        Some(reply_body),
    )
    .expect("an exchange");
    let pair = |registry: &str| {
        (
            registry.to_owned(),
            market.to_owned(),
            client.to_owned(),
            order.to_owned(),
        )
    };
    assert_eq!(
        aliases_of(received(&catalog, "kalshi", channel, node, signed())),
        vec![
            pair("kalshi order alias"),
            pair("kalshi client order alias")
        ]
    );

    let dir = root().join("rows/evidence/captures/20261205T0700Z");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).expect("manifest"))
            .expect("the manifest is JSON");
    // Kalshi's order id to the desk's name, as the orders reads among these files state them.
    let named_by = |files: &[&str]| -> BTreeMap<String, String> {
        let mut named = BTreeMap::new();
        for entry in manifest["entries"].as_array().expect("entries") {
            let file = entry["file"].as_str().expect("file");
            if !files.contains(&file) {
                continue;
            }
            let path = entry["path"].as_str().expect("path");
            let channel = format!("external-api.kalshi.com{path}");
            let bytes = fs::read(dir.join(file)).expect("an orders read");
            let target = captured_target(path, entry["params"].as_object().expect("params"));
            let body = body_of(&catalog, "kalshi", &channel, &bytes);
            let node = exchange(&target, &[], body);
            for (registry, _, interest, alias) in
                aliases_of(received(&catalog, "kalshi", &channel, node, signed()))
            {
                if registry == "kalshi order alias" {
                    named.insert(alias, interest);
                }
            }
        }
        named
    };
    let mut fills: BTreeMap<String, String> = BTreeMap::new();
    for captured in &kalshi_capture() {
        if captured.channel != "external-api.kalshi.com/trade-api/v2/portfolio/fills" {
            continue;
        }
        let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
        let node = exchange(&captured.target, &[], body);
        let got = received(&catalog, "kalshi", &captured.channel, node, signed());
        let Establishes::What { assertions } = got else {
            panic!("{}: {}", captured.file, said(&got));
        };
        for assertion in &assertions {
            if let Written::Venue {
                entry:
                    VenueEntry::Fill {
                        interest, trade_id, ..
                    },
                ..
            } = &assertion.occurrence().written
            {
                fills.insert(utf8(trade_id.code()), utf8(interest.id().code()));
            }
        }
    }
    let reached = |named: &BTreeMap<String, String>| {
        fills
            .values()
            .filter(|order| named.contains_key(*order))
            .count()
    };
    let every = named_by(&[
        "kalshi/portfolio_orders_executed_p1.json",
        "kalshi/portfolio_orders_canceled_p1.json",
        "kalshi/portfolio_orders_canceled_p2.json",
        "kalshi/portfolio_orders_resting_p1.json",
    ]);
    assert_eq!(fills.len(), 208);
    assert_eq!(reached(&every), 198);
    assert!(every.values().all(|desk_s| !desk_s.is_empty()));
    let executed = named_by(&["kalshi/portfolio_orders_executed_p1.json"]);
    assert_eq!(reached(&executed), 196);
}

/// A Kalshi create draws on the account whose balance Kalshi attests: the create names the
/// subaccount it trades under by number, and the balance reply names it by the subaccount its
/// request asked or, asking none, by the default its breakdown proves; under one credential both
/// are one account, so admission finds the balance an act's debit is funded from. The control
/// sends the create under another subaccount, which is another account.
#[test]
fn a_kalshi_create_draws_on_the_account_its_balance_is_attested_for() {
    let catalog = full_catalog();
    let signed = || Opt::Some {
        value: Text::from_bytes(KALSHI_KEY.as_bytes()),
    };
    let mut attested: Vec<Agreement> = Vec::new();
    for captured in &kalshi_capture() {
        if captured.channel != "external-api.kalshi.com/trade-api/v2/portfolio/balance" {
            continue;
        }
        let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
        let node = exchange(&captured.target, &[], body);
        let got = received(&catalog, "kalshi", &captured.channel, node, signed());
        let Establishes::What { assertions } = got else {
            panic!("{}: {}", captured.file, said(&got));
        };
        for assertion in &assertions {
            if let Written::Keeper {
                account,
                entry: KeeperEntry::Attestation { .. },
            } = &assertion.occurrence().written
            {
                attested.push(account.clone());
            }
        }
    }
    assert!(!attested.is_empty(), "the captures attest a balance");

    let channel = "external-api.kalshi.com/trade-api/v2/portfolio/events/orders";
    let Some(meta) = catalog.sent_channel("kalshi", channel) else {
        panic!("the catalog describes nothing the desk sends on kalshi | {channel}");
    };
    let grammar = meta.grammar.clone();
    let descriptions = catalog.descriptions();
    let account_of = |subaccount: u64| -> Agreement {
        let body = serde_json::json!({
            "ticker": "KXBTC15M-26DEC090315-15",
            "client_order_id": "5f0c8a7e2b1d4c6f9a3e0b7d1c2f4a6e8b0d2c4f6a8e0b2d4c6f8a0e2b4d6c8f",
            "side": "bid",
            "count": "3.00",
            "price": "0.4100",
            "time_in_force": "immediate_or_cancel",
            "self_trade_prevention_type": "taker_at_cross",
            "post_only": false,
            "cancel_order_on_pause": false,
            "reduce_only": false,
            "subaccount": subaccount
        });
        let bytes = serde_json::to_vec(&body).expect("a body");
        let node = match codec::project_grammar_node(&grammar, &bytes) {
            Ok(node) => node,
            Err(err) => panic!("not of the grammar {grammar}: {err}"),
        };
        let mut request = codec::tree::http_request_node(
            45,
            "POST",
            "/trade-api/v2/portfolio/events/orders",
            Some(node),
        )
        .expect("a request");
        if let Node::Object { members } = &mut request {
            members.retain(|member| !member.key.is(b"record"));
        }
        let asked = exact::evidence::asks(
            descriptions,
            &Flow::Sent {
                origin: Text::from_bytes(b"kalshi"),
                channel: Text::from_bytes(channel.as_bytes()),
            },
            &signed(),
            &request,
        );
        let Some(DeskEntry::Requested {
            account: Opt::Some { value },
            ..
        }) = asked
        else {
            panic!("a create the desk sends asks under an account");
        };
        value
    };
    let shown = |account: &Agreement| {
        format!(
            "{}: {}",
            String::from_utf8_lossy(account.id().registry()),
            String::from_utf8_lossy(account.id().code())
        )
    };
    let trades_under = account_of(0);
    for account in &attested {
        assert!(
            *account == trades_under,
            "the create trades under {} and the balance is attested for {}",
            shown(&trades_under),
            shown(account)
        );
    }
    assert!(
        attested.iter().all(|account| *account != account_of(1)),
        "another subaccount is another account"
    );
}

/// Every reply of Kalshi's own record of the account in the two captures of 5 December 2026:
/// the india capture's balance, fills and settlements (`20261205T0700Z`), and the later capture's
/// balance and deposits (`20261205T073848Z`), each beside the request its manifest records.
fn kalshi_capture() -> Vec<Captured> {
    let record = [
        "/trade-api/v2/portfolio/balance",
        "/trade-api/v2/portfolio/fills",
        "/trade-api/v2/portfolio/settlements",
        "/trade-api/v2/portfolio/deposits",
    ];
    let mut replies = Vec::new();
    for capture in ["20261205T0700Z", "20261205T073848Z"] {
        let dir = root().join("rows/evidence/captures").join(capture);
        let manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join("manifest.json")).expect("manifest"))
                .expect("the manifest is JSON");
        for entry in manifest["entries"].as_array().expect("entries") {
            let file = entry["file"].as_str().expect("file");
            let path = entry["path"].as_str().expect("path");
            if Path::new(file).parent() != Some(Path::new("kalshi")) || !record.contains(&path) {
                continue;
            }
            let params = entry["params"].as_object().expect("params");
            let query: Vec<String> = params
                .iter()
                .map(|(key, value)| {
                    let value = match value {
                        serde_json::Value::String(text) => text.clone(),
                        serde_json::Value::Number(number) => number.to_string(),
                        serde_json::Value::Null
                        | serde_json::Value::Bool(_)
                        | serde_json::Value::Array(_)
                        | serde_json::Value::Object(_) => {
                            panic!("a query value is a text or a number")
                        }
                    };
                    format!(
                        "{}={}",
                        codec::percent_encode(key),
                        codec::percent_encode(&value)
                    )
                })
                .collect();
            let target = if query.is_empty() {
                path.to_owned()
            } else {
                format!("{path}?{}", query.join("&"))
            };
            replies.push(Captured {
                file: format!("{capture}/{file}"),
                channel: format!("external-api.kalshi.com{path}"),
                target,
                bytes: fs::read(dir.join(file)).expect("a reply's body"),
            });
        }
    }
    replies
}

/// The account, registry and code an entry is filed under.
type FiledIn = (String, String, String);

/// What Kalshi's keeper writes across replies, each entry counted once under the account and the
/// key it is filed by: the postings to the balance, each account's attested balance, and each key
/// written with two contents.
struct KalshiKept {
    postings: BTreeMap<FiledIn, Q>,
    balances: BTreeMap<String, Q>,
    conflicts: Vec<String>,
}

impl KalshiKept {
    fn sum(&self, registry: &str) -> Q {
        self.postings
            .iter()
            .filter(|((_, filed, _), _)| filed == registry)
            .fold(Q::zero(), |sum, (_, amount)| sum.add(amount))
    }

    fn accounts_of(&self, registry: &str) -> Vec<&String> {
        let mut accounts: Vec<&String> = self
            .postings
            .keys()
            .filter(|(_, filed, _)| filed == registry)
            .map(|(account, _, _)| account)
            .collect();
        accounts.dedup();
        accounts
    }
}

/// Read one captured reply under the catalog the desk reads, signed by the test's key, and keep
/// what Kalshi's keeper writes in it.
fn keep_kalshi(kept: &mut KalshiKept, catalog: &LoadedCatalog, captured: &Captured) {
    let body = body_of(catalog, "kalshi", &captured.channel, &captured.bytes);
    let got = received(
        catalog,
        "kalshi",
        &captured.channel,
        exchange(&captured.target, &[], body),
        Opt::Some {
            value: Text::from_bytes(KALSHI_KEY.as_bytes()),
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
        match entry {
            KeeperEntry::Posting {
                amount,
                target: PostingTarget::Balance,
                ..
            } => {
                let key: FiledIn = (
                    named,
                    utf8(occurrence.key.id.registry()),
                    utf8(occurrence.key.id.code()),
                );
                match kept.postings.get(&key) {
                    Some(held) if held != amount => {
                        kept.conflicts.push(format!("{} {}", key.1, key.2));
                    }
                    Some(_) => {}
                    None => {
                        kept.postings.insert(key, amount.clone());
                    }
                }
            }
            KeeperEntry::Attestation {
                projection, value, ..
            } if utf8(projection.id().code()) == "balance" => match kept.balances.get(&named) {
                Some(held) if held != value => kept.conflicts.push(format!("balance of {named}")),
                Some(_) => {}
                None => {
                    kept.balances.insert(named, value.clone());
                }
            },
            KeeperEntry::Posting { .. }
            | KeeperEntry::Attestation { .. }
            | KeeperEntry::Entitlement { .. } => {}
        }
    }
}

/// Kalshi fixes each settled market's payout, as the member's settlements read states it: what
/// one YES contract is paid, in dollars per contract, at the instant the market was settled and
/// payouts were processed, so the fix is final, with its result as Kalshi labels it and its basis
/// unsaid, filed as the power over the market (Kalshi's, under its rulebook) writing it. On the 89
/// settlements of 3 December 2026 each gives one fix: 20 markets paid $1.0000 a YES contract and
/// resolved yes, 69 paid $0.0000 and resolved no, a payout of zero being stated and not left out;
/// KXETH15M-26DEC031515-15, the market of the desk's order filled 10.37 of 11, paid $1 at
/// 20:15:04.157402 UTC.
#[test]
fn kalshi_fixes_each_settled_market_s_payout() {
    let catalog = full_catalog();
    let mut fixes: BTreeMap<String, (Q, bool, String)> = BTreeMap::new();
    let channel = "external-api.kalshi.com/trade-api/v2/portfolio/settlements";
    for captured in kalshi_capture().iter().filter(|c| c.channel == channel) {
        let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
        let got = received(
            &catalog,
            "kalshi",
            &captured.channel,
            exchange(&captured.target, &[], body),
            Opt::Some {
                value: Text::from_bytes(KALSHI_KEY.as_bytes()),
            },
        );
        let Establishes::What { assertions } = got else {
            panic!("{}: {}", captured.file, said(&got));
        };
        for assertion in &assertions {
            let occurrence = assertion.occurrence();
            let Written::Power {
                agreement,
                entry:
                    ExerciseEntry::Fix {
                        value,
                        basis,
                        preliminary,
                        result_label,
                        ..
                    },
                ..
            } = &occurrence.written
            else {
                continue;
            };
            assert_eq!(
                utf8(occurrence.key.id.registry()),
                "kalshi settlement value"
            );
            assert_eq!(utf8(agreement.id().registry()), "kalshi market");
            assert!(matches!(basis, Opt::None), "no basis is stated");
            let Opt::Some {
                value: is_preliminary,
            } = preliminary
            else {
                panic!("a settlement says its payout was processed");
            };
            let Opt::Some { value: label } = result_label else {
                panic!("a settlement states its market's result");
            };
            fixes.insert(
                utf8(agreement.id().code()),
                (value.clone(), !*is_preliminary, utf8(label.bytes())),
            );
        }
    }
    assert_eq!(fixes.len(), 89, "a fix for each settled market");
    assert!(
        fixes.values().all(|(_, final_, _)| *final_),
        "each is final"
    );
    let one = q(Sign::Pos, 1, 1);
    let paid: Vec<&String> = fixes
        .iter()
        .filter(|(_, (value, _, label))| *value == one && label == "yes")
        .map(|(market, _)| market)
        .collect();
    let nothing = fixes
        .values()
        .filter(|(value, _, label)| value.is_zero() && label == "no")
        .count();
    assert_eq!(
        (paid.len(), nothing),
        (20, 69),
        "paid $1 and yes, or $0 and no"
    );
    assert!(paid.contains(&&"KXETH15M-26DEC031515-15".to_owned()));
}

/// Kalshi's account, read from Kalshi's own replies, ties over its window to the balance Kalshi
/// attests, to the last digit it states. Each fill buys its outcome side at that side's price
/// (Kalshi's fills page: buy-yes and sell-no produce `yes`, buy-no and sell-yes produce `no`) and
/// pays its fee; each settlement pays the revenue Kalshi states and redeems each YES and NO pair
/// held in its market at $1; each applied deposit is credited. Over the 208 fills, 89
/// settlements and the window's one deposit, trading before fees is -69.0272 and fees are
/// -13.5917, as the bankroll audit of 7 December has them, and from the opening of 100.31 the
/// postings reach the 22.6911 Kalshi attests at 07:00 and 07:40 on 5 December, with nothing left
/// over. The account is the member's one subaccount: every fill names subaccount 0, the balance
/// read with no subaccount is subaccount 0's by Kalshi's default for an unrestricted key (its
/// reply carries the member-wide breakdown, which Kalshi omits for a restricted one), and that
/// breakdown sums to the subaccount's balance; the settlements and deposits, read with no
/// subaccount, are the member's. A replay books nothing twice. The control leaves the pair
/// redemptions out: the balance is then exactly 534.37 above the postings. Two things no reply
/// here states: the opening balance (the retired recorder's) and when a pair's dollar is credited
/// (at its settlement here; at the fill that makes it, if Kalshi nets positions as they form), which
/// moves no total over a window whose markets have all settled.
#[test]
fn kalshi_s_account_ties_over_its_window() {
    let catalog = full_catalog();
    let replies = kalshi_capture();
    let mut kept = KalshiKept {
        postings: BTreeMap::new(),
        balances: BTreeMap::new(),
        conflicts: Vec::new(),
    };
    for captured in &replies {
        keep_kalshi(&mut kept, &catalog, captured);
    }
    let once = kept.postings.len();
    for captured in &replies {
        keep_kalshi(&mut kept, &catalog, captured);
    }
    assert_eq!(kept.postings.len(), once, "a replay booked a posting twice");
    assert!(
        kept.conflicts.is_empty(),
        "keys written with two contents: {:?}",
        kept.conflicts
    );
    let mut by_registry: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, registry, _) in kept.postings.keys() {
        *by_registry.entry(registry.as_str()).or_insert(0) += 1;
    }
    let counted: Vec<(&str, usize)> = by_registry.into_iter().collect();
    assert_eq!(
        counted,
        vec![
            ("kalshi deposit", 12),
            ("kalshi fill", 208),
            ("kalshi fill fee", 208),
            ("kalshi pair redemption", 89),
            ("kalshi settlement", 89),
        ]
    );
    let member = format!("kalshi credential|{KALSHI_KEY}");
    for registry in [
        "kalshi settlement",
        "kalshi pair redemption",
        "kalshi deposit",
    ] {
        assert_eq!(
            kept.accounts_of(registry),
            vec![&member],
            "{registry}: the member's, read across its subaccounts"
        );
    }
    let filled = kept.accounts_of("kalshi fill");
    assert_eq!(filled.len(), 1, "every fill names one subaccount");
    assert_eq!(kept.accounts_of("kalshi fill fee"), filled);
    let subaccount = filled[0].clone();
    assert_eq!(
        subaccount.split('|').next(),
        Some("kalshi subaccount"),
        "a fill is its subaccount's"
    );
    let attested: Vec<&String> = kept.balances.keys().collect();
    assert_eq!(
        attested,
        vec![&subaccount],
        "the balance read with no subaccount names the subaccount every fill names"
    );
    let balance = kept.balances[&subaccount].clone();
    assert!(
        balance == q(Sign::Pos, 226_911, 10_000),
        "Kalshi attests 22.6911"
    );
    let reply: serde_json::Value = serde_json::from_slice(
        &fs::read(
            root().join("rows/evidence/captures/20261205T073848Z/kalshi/portfolio_balance.json"),
        )
        .expect("the balance reply"),
    )
    .expect("JSON");
    let breakdown: i64 = reply["balance_breakdown"]
        .as_array()
        .expect("the member-wide breakdown")
        .iter()
        .map(|shard| ten_thousandths(shard["balance"].as_str().expect("a shard's balance")))
        .sum();
    assert_eq!(
        breakdown,
        ten_thousandths(reply["balance_dollars"].as_str().expect("balance_dollars")),
        "the member's cash across its subaccounts is the one subaccount's"
    );
    let gross = kept
        .sum("kalshi fill")
        .add(&kept.sum("kalshi settlement"))
        .add(&kept.sum("kalshi pair redemption"));
    assert!(
        gross.sub(&q(Sign::Neg, 690_272, 10_000)).is_zero(),
        "trading before fees is -69.0272"
    );
    let fees = kept.sum("kalshi fill fee");
    assert!(
        fees.sub(&q(Sign::Neg, 135_917, 10_000)).is_zero(),
        "fees are -13.5917"
    );
    let deposits: serde_json::Value = serde_json::from_slice(
        &fs::read(
            root().join("rows/evidence/captures/20261205T073848Z/kalshi/portfolio_deposits.json"),
        )
        .expect("the deposits reply"),
    )
    .expect("JSON");
    let in_window: Vec<String> = deposits["deposits"]
        .as_array()
        .expect("deposits")
        .iter()
        .filter(|deposit| deposit["created_ts"].as_i64().expect("created_ts") > KALSHI_WINDOW_OPENS)
        .map(|deposit| {
            let id = deposit["id"].as_str().expect("id");
            format!("{}:{id}", id.len())
        })
        .collect();
    assert_eq!(in_window.len(), 1, "one deposit after the window opens");
    let deposited = kept
        .postings
        .iter()
        .filter(|((_, registry, code), _)| registry == "kalshi deposit" && in_window.contains(code))
        .fold(Q::zero(), |sum, (_, amount)| sum.add(amount));
    assert!(
        deposited == q(Sign::Pos, 5, 1),
        "the window's deposit is 5.00"
    );
    let opening = q(Sign::Pos, 10_031, 100);
    let reached = opening.add(&gross).add(&fees).add(&deposited);
    assert!(
        balance.sub(&reached).is_zero(),
        "the postings miss the attested balance"
    );
    let without_pairs = reached.sub(&kept.sum("kalshi pair redemption"));
    assert!(
        balance
            .sub(&without_pairs)
            .sub(&q(Sign::Pos, 53_437, 100))
            .is_zero(),
        "without the pair redemptions the balance is 534.37 above the postings"
    );
}

/// Kalshi's order the order path is accepted on is filled by exactly the fills Kalshi states of
/// it. Read under the catalog the desk reads, the 5 December capture's order replies state the
/// order canceled, a terminal state of Kalshi's order protocol by its own terms, with 10.37
/// filled; its fills replies state each fill of the order under its fill id, and they sum to
/// 10.37. The control leaves a fill out: the law then states the difference.
#[test]
fn kalshi_s_accepted_order_is_filled_by_its_fills() {
    let catalog = full_catalog();
    let accepted = "01a23d7e-e0d8-7025-a35a-7ed277960096";
    let signed = || Opt::Some {
        value: Text::from_bytes(KALSHI_KEY.as_bytes()),
    };
    let mut fills: BTreeMap<String, Q> = BTreeMap::new();
    for captured in &kalshi_capture() {
        let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
        let node = exchange(&captured.target, &[], body);
        let got = received(&catalog, "kalshi", &captured.channel, node, signed());
        let Establishes::What { assertions } = got else {
            panic!("{}: {}", captured.file, said(&got));
        };
        for assertion in &assertions {
            if let Written::Venue {
                entry:
                    VenueEntry::Fill {
                        interest,
                        trade_id,
                        qty,
                        ..
                    },
                ..
            } = &assertion.occurrence().written
            {
                if names_order(&utf8(interest.id().code()), accepted) {
                    fills.insert(utf8(trade_id.code()), qty.clone());
                }
            }
        }
    }
    let dir = root().join("rows/evidence/captures/20261205T0700Z");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).expect("manifest"))
            .expect("the manifest is JSON");
    let mut stated: Vec<(Opt<Q>, Opt<bool>)> = Vec::new();
    for entry in manifest["entries"].as_array().expect("entries") {
        let file = entry["file"].as_str().expect("file");
        let path = entry["path"].as_str().expect("path");
        let segments: Vec<&str> = path.split('/').collect();
        let channel = match segments.as_slice() {
            ["", "trade-api", "v2", "portfolio", "orders"] => {
                format!("external-api.kalshi.com{path}")
            }
            ["", "trade-api", "v2", "portfolio", "orders", _] => {
                "external-api.kalshi.com/trade-api/v2/portfolio/orders/{order_id}".to_owned()
            }
            _ => continue,
        };
        let bytes = fs::read(dir.join(file)).expect("a reply's body");
        let target = captured_target(path, entry["params"].as_object().expect("params"));
        let body = body_of(&catalog, "kalshi", &channel, &bytes);
        let got = received(
            &catalog,
            "kalshi",
            &channel,
            exchange(&target, &[], body),
            signed(),
        );
        let Establishes::What { assertions } = got else {
            panic!("{file}: {}", said(&got));
        };
        for assertion in &assertions {
            if let Written::Venue {
                entry:
                    VenueEntry::InterestState {
                        interest,
                        protocol,
                        state,
                        fields,
                        ..
                    },
                ..
            } = &assertion.occurrence().written
            {
                if names_order(&utf8(interest.id().code()), accepted) {
                    let filled = match fields
                        .iter()
                        .find(|named| utf8(named.quantity.id().code()) == "filled")
                    {
                        Some(named) => Opt::Some {
                            value: named.value.clone(),
                        },
                        None => Opt::None,
                    };
                    stated.push((filled, catalog.terms().terminal(protocol, state)));
                }
            }
        }
    }
    assert!(!stated.is_empty(), "the order is stated");
    let quantities: Vec<Q> = fills.values().cloned().collect();
    assert_eq!(quantities.len(), 2, "two fills of the order, each once");
    for (filled, terminal) in &stated {
        let Opt::Some { value: true } = terminal else {
            panic!("canceled is terminal in Kalshi's order protocol");
        };
        let got = cumulative(filled, true, &quantities);
        assert!(
            got == Cumulative::Agrees {
                filled: q(Sign::Pos, 1037, 100),
                fills: 2
            },
            "10.37 is its fills' sum"
        );
    }
    let short = cumulative(&stated[0].0, true, &quantities[..1]);
    assert!(
        matches!(short, Cumulative::Differs { .. }),
        "a fill left out is a difference"
    );
}

/// A request's target as a captured manifest records it: its path, and its query from the
/// parameters, each a text or a number.
fn captured_target(path: &str, params: &serde_json::Map<String, serde_json::Value>) -> String {
    let query: Vec<String> = params
        .iter()
        .map(|(key, value)| {
            let value = match value {
                serde_json::Value::String(text) => text.clone(),
                serde_json::Value::Number(number) => number.to_string(),
                serde_json::Value::Null
                | serde_json::Value::Bool(_)
                | serde_json::Value::Array(_)
                | serde_json::Value::Object(_) => panic!("a query value is a text or a number"),
            };
            format!(
                "{}={}",
                codec::percent_encode(key),
                codec::percent_encode(&value)
            )
        })
        .collect();
    if query.is_empty() {
        path.to_owned()
    } else {
        format!("{path}?{}", query.join("&"))
    }
}

/// What a venue states of an order: its interest and state, and its named numbers in order.
type OrderStated = (String, Vec<(String, Q)>);

/// An order's id as the name of an interest holds it: the id, or the id after its length.
fn names_order(code: &str, order: &str) -> bool {
    code == order || code == format!("{}:{order}", order.len())
}

/// Kalshi states where each of the member's orders stands, and the two routes that read an order
/// agree on it. Every order reply of the 5 December capture is read under the catalog the desk
/// reads: the executed, canceled and resting pages, and three orders read by their ids. Each
/// order is stated once, under its id at Kalshi's update time, in a state of Kalshi's order
/// protocol, for the subaccount it names, with its filled and remaining counts, its fill cost
/// and its fees. The order the order path is accepted on, canceled with 10.37 of 11 filled, is
/// stated so: canceled, 10.37 filled, none remaining, 5.3924 paid, no fees; and read again by its
/// id, it is stated the same, under the same key. A replay states nothing twice.
#[test]
fn kalshi_states_where_each_order_stands() {
    let catalog = full_catalog();
    let dir = root().join("rows/evidence/captures/20261205T0700Z");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).expect("manifest"))
            .expect("the manifest is JSON");
    let mut replies = Vec::new();
    let mut listed: BTreeMap<String, ()> = BTreeMap::new();
    for entry in manifest["entries"].as_array().expect("entries") {
        let file = entry["file"].as_str().expect("file");
        let path = entry["path"].as_str().expect("path");
        let segments: Vec<&str> = path.split('/').collect();
        let channel = match segments.as_slice() {
            ["", "trade-api", "v2", "portfolio", "orders"] => {
                format!("external-api.kalshi.com{path}")
            }
            ["", "trade-api", "v2", "portfolio", "orders", _] => {
                "external-api.kalshi.com/trade-api/v2/portfolio/orders/{order_id}".to_owned()
            }
            _ => continue,
        };
        let bytes = fs::read(dir.join(file)).expect("a reply's body");
        let body: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
        for order in body["orders"].as_array().into_iter().flatten() {
            listed.insert(
                order["order_id"]
                    .as_str()
                    .expect("an order's id")
                    .to_owned(),
                (),
            );
        }
        let params = entry["params"].as_object().expect("params");
        replies.push(Captured {
            file: file.to_owned(),
            channel,
            target: captured_target(path, params),
            bytes,
        });
    }
    assert_eq!(replies.len(), 7, "four pages and three orders read by id");
    let mut stated: BTreeMap<(String, String), OrderStated> = BTreeMap::new();
    let mut conflicts: Vec<String> = Vec::new();
    for _ in 0..2 {
        for captured in &replies {
            let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
            let got = received(
                &catalog,
                "kalshi",
                &captured.channel,
                exchange(&captured.target, &[], body),
                Opt::Some {
                    value: Text::from_bytes(KALSHI_KEY.as_bytes()),
                },
            );
            let Establishes::What { assertions } = got else {
                panic!("{}: {}", captured.file, said(&got));
            };
            for assertion in &assertions {
                let occurrence = assertion.occurrence();
                let Written::Venue {
                    listing: _,
                    entry:
                        VenueEntry::InterestState {
                            interest,
                            protocol,
                            state,
                            account,
                            fields,
                        },
                } = &occurrence.written
                else {
                    continue;
                };
                assert_eq!(utf8(protocol.id().code()), "kalshi order");
                assert!(matches!(account, Opt::Some { .. }), "an order's subaccount");
                assert!(
                    matches!(occurrence.key.at_utc, Opt::Some { .. }),
                    "an order's state is filed at Kalshi's update time"
                );
                let key = (
                    utf8(occurrence.key.id.code()),
                    utf8(occurrence.key.id.registry()),
                );
                let content = (
                    format!("{}|{}", utf8(interest.id().code()), utf8(state.id().code())),
                    fields
                        .iter()
                        .map(|named| (utf8(named.quantity.id().code()), named.value.clone()))
                        .collect::<Vec<_>>(),
                );
                match stated.get(&key) {
                    Some(held) if *held != content => conflicts.push(key.0.clone()),
                    Some(_) => {}
                    None => {
                        stated.insert(key, content);
                    }
                }
            }
        }
    }
    assert!(
        conflicts.is_empty(),
        "orders stated two ways: {conflicts:?}"
    );
    assert_eq!(
        stated.len(),
        listed.len(),
        "each order stated once, under its id at its update time"
    );
    let accepted = "01a23d7e-e0d8-7025-a35a-7ed277960096";
    let found: Vec<&OrderStated> = stated
        .values()
        .filter(|(named, _)| {
            let (order, _) = named.split_once('|').expect("order and state");
            names_order(order, accepted)
        })
        .collect();
    assert_eq!(
        found.len(),
        1,
        "the accepted order, stated once by both its routes"
    );
    let (named, fields) = found[0];
    assert_eq!(
        named.split_once('|').map(|(_, state)| state),
        Some("canceled")
    );
    let expected = [
        ("filled", q(Sign::Pos, 1037, 100)),
        ("remaining", Q::zero()),
        ("fill cost", q(Sign::Pos, 53_924, 10_000)),
        ("fees", Q::zero()),
    ];
    assert_eq!(fields.len(), expected.len());
    for ((quantity, value), (want, amount)) in fields.iter().zip(expected.iter()) {
        assert_eq!(quantity, want);
        assert!(*value == *amount, "{quantity}");
    }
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

/// The sealed 2026-12-09 Coinbase account capture returned this JSON at record 112.
#[test]
fn coinbase_answers_a_forbidden_margin_window_with_its_default_error() {
    let catalog = full_catalog();
    let channel = "api.coinbase.com/api/v3/brokerage/cfm/intraday/current_margin_window";
    let body = body_of(
        &catalog,
        "coinbase",
        channel,
        br#"{"error":"PERMISSION_DENIED","error_details":"unspecified margin profile type","message":"unspecified margin profile type"}"#,
    );
    let exchange = codec::tree::http_exchange_node(
        111,
        "GET",
        "/api/v3/brokerage/cfm/intraday/current_margin_window",
        None,
        403,
        &[],
        Some(body),
    )
    .unwrap();
    let result = received(&catalog, "coinbase", channel, exchange, Opt::None);
    assert!(matches!(result, Establishes::What { assertions } if assertions.is_empty()));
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
    let full = full_catalog();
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
            .row_index("coinbase_advanced_openapi.RetailBrokerageApi_GetPublicProducts.200")
            .expect("the product list's row");
        assert_eq!(
            said(&result),
            format!("not as described, of row {row}, at {departs_at}"),
            "{doc_key}"
        );
        let bytes = source_document(doc_key);
        let count = serde_json::from_slice::<serde_json::Value>(&bytes).unwrap()["products"]
            .as_array()
            .unwrap()
            .len();
        let body = body_of(&full, "coinbase", channel, &bytes);
        let result = reply(&full, "coinbase", channel, target, &[], body, true);
        let Establishes::What { assertions } = result else {
            panic!("{doc_key}: {}", said(&result))
        };
        assert_eq!(assertions.len(), count);
        assert!(assertions.iter().all(|assertion| matches!(
            assertion.occurrence().written,
            Written::Venue {
                entry: VenueEntry::ListingTerms { .. },
                ..
            }
        )));
    }
}

#[test]
fn ibkr_states_monetary_account_values_beside_other_account_tags() {
    let catalog = full_catalog();
    let path = root().join("rows/evidence/fixtures/ibkr/account/tws_v228_account_summary.json");
    let fixture: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let channel = "ibkr/tws-api";
    let raw = STANDARD
        .decode(fixture["payload_b64"].as_str().unwrap())
        .unwrap();
    let frame = body_of(&catalog, "ibkr", channel, &raw);
    let got = received(&catalog, "ibkr", channel, frame.clone(), Opt::None);
    let Establishes::What { assertions } = got else {
        panic!("{}", said(&got))
    };
    let [assertion] = assertions.as_slice() else {
        panic!("one available-funds attestation")
    };
    let Written::Keeper {
        entry:
            KeeperEntry::Attestation {
                projection,
                asset,
                value,
                ..
            },
        ..
    } = &assertion.occurrence().written
    else {
        panic!("keeper attestation")
    };
    assert!(projection.id().code() == b"available funds");
    assert!(asset.id().code() == b"USD");
    assert!(*value == Q::from_u64_ratio(Sign::Pos, 1_000_000, PosMag::one()));

    let Node::Object { mut members } = frame else {
        panic!("a TWS account summary object")
    };
    for (name, text) in [
        (b"tag".as_slice(), b"AccountType".as_slice()),
        (b"value", b"INDIVIDUAL"),
        (b"currency", b""),
    ] {
        members.iter_mut().find(|m| m.key.is(name)).unwrap().value = Node::Text {
            bytes: Text::from_bytes(text),
        };
    }
    let got = received(
        &catalog,
        "ibkr",
        channel,
        Node::Object { members },
        Opt::None,
    );
    assert!(
        matches!(&got, Establishes::What { assertions } if assertions.is_empty()),
        "{}",
        said(&got)
    );
}

#[test]
fn ibkr_states_the_end_of_initial_position_and_summary_transmissions() {
    let catalog = full_catalog();
    let channel = "ibkr/tws-api";
    for wire in [&[0, 0, 1, 6][..], &[0, 0, 1, 8, 8, 7][..]] {
        let body = body_of(&catalog, "ibkr", channel, wire);
        let got = received(&catalog, "ibkr", channel, body, Opt::None);
        assert!(matches!(got, Establishes::What { .. }), "{}", said(&got));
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

/// Kalshi pages its markets and its events by a cursor, as its own documents state it: the first
/// request leaves the cursor out, each later one takes it from the previous reply's body, and the
/// list has ended where the returned cursor is empty. Its series list, one reply whole, states
/// none.
#[test]
fn kalshi_s_lists_page_by_the_cursor_their_replies_return() {
    use codec::rows_description::{Ends, Takes, TakesFrom};
    let catalog = full_catalog();
    let keys =
        |words: &[&str]| -> Vec<String> { words.iter().map(|word| (*word).to_owned()).collect() };
    for (request, reply) in [
        (
            "kalshi_openapi.GetMarkets.request",
            "kalshi_openapi.GetMarkets.200",
        ),
        (
            "kalshi_openapi.GetEvents.request",
            "kalshi_openapi.GetEvents.200",
        ),
    ] {
        let stated = [Takes {
            path: keys(&["query", "cursor"]),
            from: TakesFrom::Cursor {
                row: reply.to_owned(),
                path: keys(&["body", "cursor"]),
                ends: Ends::Empty,
            },
        }];
        assert_eq!(catalog.takes(request), &stated, "{request}");
    }
    assert!(catalog
        .takes("kalshi_openapi.GetSeriesList.request")
        .is_empty());
}

/// Dollars or contracts as Kalshi writes them, a decimal string.
fn decimal(written: &str) -> Q {
    let (whole, fraction) = match written.split_once('.') {
        Some(parts) => parts,
        None => (written, ""),
    };
    let places = u32::try_from(fraction.len()).expect("a few places");
    let scale = 10u64.pow(places);
    let whole: u64 = whole.parse().expect("whole units");
    let fraction: u64 = if fraction.is_empty() {
        0
    } else {
        fraction.parse().expect("a fraction")
    };
    Q::from_ratio(
        Sign::Pos,
        Mag::from_u64(whole * scale + fraction),
        PosMag::from_u64(scale).expect("not zero"),
    )
}

/// A fill's created_time as a key that orders as the instants do: Kalshi trims trailing zeros
/// from the fraction of a second, so the fraction is written out to nanoseconds.
fn instant_key(created: &str) -> String {
    let (seconds, fraction) = match created.split_once('.') {
        Some((seconds, rest)) => match rest.split_once('Z') {
            Some((digits, _)) => (seconds.to_owned(), digits.to_owned()),
            None => panic!("a created_time ends at its zone: {created}"),
        },
        None => match created.split_once('Z') {
            Some((seconds, _)) => (seconds.to_owned(), String::new()),
            None => panic!("a created_time ends at its zone: {created}"),
        },
    };
    format!("{seconds}.{fraction:0<9}")
}

/// What the fee test reads of one fill: its role, quantity and price as the catalog establishes
/// them, and from its own reply the revenue of the side it bought, the fee charged and its time.
#[derive(Clone)]
struct FillSeen {
    role: Role,
    qty: Q,
    price: Q,
    revenue: Q,
    charged: Q,
    at: String,
}

/// Every order of these, each once.
fn orderings(items: &[FillSeen]) -> Vec<Vec<FillSeen>> {
    if items.len() < 2 {
        return vec![items.to_vec()];
    }
    let mut out = Vec::new();
    for i in 0..items.len() {
        let mut rest = items.to_vec();
        let first = rest.remove(i);
        for mut tail in orderings(&rest) {
            tail.insert(0, first.clone());
            out.push(tail);
        }
    }
    out
}

/// Every sequence of an order's fills its timestamps allow: fills that share one are taken in
/// every order among themselves, since Kalshi's reply does not state theirs.
fn sequences(fills: &[FillSeen]) -> Vec<Vec<FillSeen>> {
    let mut sorted = fills.to_vec();
    sorted.sort_by(|a, b| a.at.cmp(&b.at));
    let mut groups: Vec<Vec<FillSeen>> = Vec::new();
    for fill in sorted {
        let joins = match groups.last() {
            Some(group) => group[0].at == fill.at,
            None => false,
        };
        if joins {
            groups.last_mut().expect("a group").push(fill);
        } else {
            groups.push(vec![fill]);
        }
    }
    let mut out: Vec<Vec<FillSeen>> = vec![Vec::new()];
    for group in groups {
        let mut next = Vec::new();
        for done in &out {
            for ordering in orderings(&group) {
                let mut sequence = done.clone();
                sequence.extend(ordering);
                next.push(sequence);
            }
        }
        out = next;
    }
    out
}

/// The charge on each fill of one sequence of an order's fills under the catalog's terms: its
/// trade charge on a listing of these terms, through the order protocol's fold on this grid, the
/// order's amounts carried from fill to fill and each price's from fill to fill at that price.
fn charged_through(
    terms: &Terms,
    protocol: &Protocol,
    sequence: &[FillSeen],
    listing: &[Param],
    grid: &Q,
) -> Vec<Q> {
    let mut state = terms.fold_start(protocol);
    let mut at_prices: Vec<(Q, Vec<Q>)> = Vec::new();
    let mut charges = Vec::new();
    for fill in sequence {
        let pay = match terms.fill_charge(protocol, &fill.role, &fill.qty, &fill.price, listing) {
            Opt::Some { value } => value,
            Opt::None => panic!("the terms fix a charge on the fill"),
        };
        let place = at_prices.iter().position(|(price, _)| *price == fill.price);
        let at_price = match place {
            Some(i) => at_prices[i].1.clone(),
            None => terms.fold_start_at_price(protocol),
        };
        match terms.fold_fill(protocol, &pay, &fill.revenue, grid, &state, &at_price) {
            Opt::Some { value } => {
                charges.push(value.charge);
                state = value.state;
                match place {
                    Some(i) => at_prices[i].1 = value.per_price,
                    None => at_prices.push((fill.price.clone(), value.per_price)),
                }
            }
            Opt::None => panic!("the amounts carried are the fold's"),
        }
    }
    charges
}

/// How many fills are charged what Kalshi charged them: each order's, where some sequence its
/// timestamps allow gives every fill of it the fee Kalshi stated.
fn fills_reproduced(
    terms: &Terms,
    protocol: &Protocol,
    orders: &BTreeMap<String, Vec<FillSeen>>,
    listing: &[Param],
    grid: &Q,
) -> usize {
    let mut count = 0;
    for fills in orders.values() {
        let reproduces = sequences(fills).iter().any(|sequence| {
            let stated: Vec<Q> = sequence.iter().map(|fill| fill.charged.clone()).collect();
            charged_through(terms, protocol, sequence, listing, grid) == stated
        });
        if reproduces {
            count += fills.len();
        }
    }
    count
}

/// Every fee Kalshi charged the account in the retained capture of 3 December 2026 is what the
/// catalog's own Kalshi order terms charge, read through the catalog the desk reads: each fill's
/// trade charge by its series' fee formula and multiplier (the fee schedule's taker formula,
/// M x 0.07 x C x P x (1 - P), rounded up to $0.000001; nothing for a maker on a quadratic
/// series), through the order's fee accumulator on a direct member's $0.0001 grid (Kalshi's Fee
/// Rounding page). Every name comes from an entry the catalog establishes: the series' terms from
/// Kalshi's own series list (a series of fee formula quadratic at multiplier 1), the order
/// protocol from the capture's orders reply, each fill's role from its own reply. All 208 fills of
/// 179 orders, 120 taker and 88 maker, are charged to the micro-dollar what Kalshi charged them,
/// each order in a sequence its timestamps allow: 13 orders have fills sharing a timestamp, whose
/// sequence Kalshi's reply does not state. That their series were of fee formula quadratic at
/// multiplier 1 that day is what the fills' own charges show. The control: on a non-direct
/// member's $0.01 grid, 67 of the 208 are. The grid is the one the order terms state for the
/// account's dollars, and every fill's count is a whole number of the least fill they state, a
/// hundredth of a contract; of a tenth, 188 are.
#[test]
fn kalshi_s_series_name_their_contract_terms_and_its_filing_as_documents_by_their_urls() {
    let catalog = full_catalog();
    let channel = "external-api.kalshi.com/trade-api/v2/series";
    let fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"))
            .expect("the series list"),
    )
    .expect("JSON");
    let bytes = serde_json::to_vec(&fixture["payload"]).expect("a payload");
    let body = body_of(&catalog, "kalshi", channel, &bytes);
    let got = received(
        &catalog,
        "kalshi",
        channel,
        exchange("/trade-api/v2/series", &[], body),
        Opt::None,
    );
    let Establishes::What { assertions } = got else {
        panic!("{}", said(&got));
    };
    let source = |params: &[Param], name: &str| -> Option<(Vec<u8>, Vec<u8>)> {
        match term(params, name) {
            Some(ParamValue::Source { source }) => {
                Some((source.id().registry().to_vec(), source.id().code().to_vec()))
            }
            Some(_) | None => None,
        }
    };
    let stated = fixture["payload"]["series"]
        .as_array()
        .expect("the series list holds series");
    let mut checked = 0;
    for series in stated {
        let ticker = series["ticker"].as_str().expect("a series' ticker");
        let params = assertions
            .iter()
            .find_map(|assertion| match &assertion.occurrence().written {
                Written::Venue {
                    listing,
                    entry: VenueEntry::AgreementTerms { params },
                } if listing.id().code() == ticker.as_bytes() => Some(params.clone()),
                Written::Venue { .. }
                | Written::Publisher { .. }
                | Written::Power { .. }
                | Written::Rail { .. }
                | Written::Keeper { .. }
                | Written::Issuer { .. }
                | Written::Parties { .. } => None,
            })
            .expect("each series states its terms");
        for (field, name) in [
            ("contract_terms_url", "contract terms"),
            ("contract_url", "contract filing"),
        ] {
            let url = series[field]
                .as_str()
                .expect("Kalshi's Series requires each URL");
            assert_eq!(
                source(&params, name),
                Some((b"url".to_vec(), url.as_bytes().to_vec())),
                "{ticker}'s {name} is the document its {field} names, by the URL whole"
            );
            checked += 1;
        }
    }
    assert!(checked > 0, "the series list names documents");
}

#[test]
fn kalshi_s_fills_are_charged_by_their_series_fee_through_the_order_s_fold() {
    let catalog = full_catalog();
    let terms = catalog.terms();

    let channel = "external-api.kalshi.com/trade-api/v2/series";
    let fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(root().join("rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"))
            .expect("the series list"),
    )
    .expect("JSON");
    let bytes = serde_json::to_vec(&fixture["payload"]).expect("a payload");
    let body = body_of(&catalog, "kalshi", channel, &bytes);
    let got = received(
        &catalog,
        "kalshi",
        channel,
        exchange("/trade-api/v2/series", &[], body),
        Opt::None,
    );
    let Establishes::What { assertions } = got else {
        panic!("{}", said(&got));
    };
    let mut series: Vec<Param> = Vec::new();
    for assertion in &assertions {
        if let Written::Venue {
            listing,
            entry: VenueEntry::AgreementTerms { params },
        } = &assertion.occurrence().written
        {
            if listing.id().code() == b"KXACMAGOTY" {
                series = params.clone();
            }
        }
    }
    assert!(names(
        term(&series, "fee formula"),
        "kalshi fee type",
        "quadratic"
    ));
    assert!(
        term(&series, "fee multiplier")
            == Some(&ParamValue::Scalar {
                value: Q::from_u64(1)
            })
    );

    let signed = || Opt::Some {
        value: Text::from_bytes(KALSHI_KEY.as_bytes()),
    };
    let dir = root().join("rows/evidence/captures/20261205T0700Z");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).expect("manifest"))
            .expect("the manifest is JSON");
    let mut protocol: Option<Protocol> = None;
    for entry in manifest["entries"].as_array().expect("entries") {
        if entry["file"].as_str() != Some("kalshi/portfolio_orders_executed_p1.json") {
            continue;
        }
        let path = entry["path"].as_str().expect("path");
        let channel = format!("external-api.kalshi.com{path}");
        let bytes = fs::read(dir.join("kalshi/portfolio_orders_executed_p1.json")).expect("orders");
        let target = captured_target(path, entry["params"].as_object().expect("params"));
        let body = body_of(&catalog, "kalshi", &channel, &bytes);
        let got = received(
            &catalog,
            "kalshi",
            &channel,
            exchange(&target, &[], body),
            signed(),
        );
        let Establishes::What { assertions } = got else {
            panic!("{}", said(&got));
        };
        for assertion in &assertions {
            if let Written::Venue {
                entry: VenueEntry::InterestState { protocol: of, .. },
                ..
            } = &assertion.occurrence().written
            {
                protocol = Some(of.clone());
            }
        }
    }
    let protocol = protocol.expect("the orders reply states its orders' protocol");

    let mut replies: BTreeMap<String, serde_json::Value> = BTreeMap::new();
    for page in ["portfolio_fills_p1.json", "portfolio_fills_p2.json"] {
        let reply: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join("kalshi").join(page)).expect("fills"))
                .expect("a page is JSON");
        for fill in reply["fills"].as_array().expect("fills") {
            let id = fill["fill_id"].as_str().expect("a fill id").to_owned();
            replies.insert(id, fill.clone());
        }
    }
    let mut usd: Option<Asset> = None;
    let mut seen: BTreeMap<String, (String, FillSeen)> = BTreeMap::new();
    for captured in &kalshi_capture() {
        let body = body_of(&catalog, "kalshi", &captured.channel, &captured.bytes);
        let node = exchange(&captured.target, &[], body);
        let got = received(&catalog, "kalshi", &captured.channel, node, signed());
        let Establishes::What { assertions } = got else {
            panic!("{}: {}", captured.file, said(&got));
        };
        for assertion in &assertions {
            if let Written::Keeper {
                entry: KeeperEntry::Posting { asset, .. },
                ..
            } = &assertion.occurrence().written
            {
                if asset.id().code() == b"USD" {
                    usd = Some(asset.clone());
                }
            }
            if let Written::Venue {
                entry:
                    VenueEntry::Fill {
                        interest,
                        liquidity_role,
                        trade_id,
                        price,
                        qty,
                        ..
                    },
                ..
            } = &assertion.occurrence().written
            {
                let id = utf8(trade_id.code());
                let reply = &replies[&id];
                let role = match liquidity_role {
                    Opt::Some { value } => value.clone(),
                    Opt::None => panic!("the fill {id} states its role"),
                };
                let text = |name: &str| reply[name].as_str().expect("a string").to_owned();
                let bought_at = match text("outcome_side").as_str() {
                    "yes" => price.clone(),
                    "no" => decimal(&text("no_price_dollars")),
                    other => panic!("an outcome side is yes or no, not {other}"),
                };
                let fill = FillSeen {
                    role,
                    qty: qty.clone(),
                    price: price.clone(),
                    revenue: qty.mul(&bought_at).neg(),
                    charged: decimal(&text("fee_cost")),
                    at: instant_key(&text("created_time")),
                };
                seen.insert(id, (utf8(interest.id().code()), fill));
            }
        }
    }
    let mut orders: BTreeMap<String, Vec<FillSeen>> = BTreeMap::new();
    let mut takers = 0;
    for (order, fill) in seen.values() {
        if fill.role.id().code() == b"taker" {
            takers += 1;
        }
        orders.entry(order.clone()).or_default().push(fill.clone());
    }
    assert_eq!((seen.len(), takers, orders.len()), (208, 120, 179));
    let usd = usd.expect("the account's postings are in dollars");
    let direct = match terms.balance_precision(&protocol, &usd) {
        Opt::Some { value } => value.to_q(),
        Opt::None => panic!("the order terms state the precision of the account's dollars"),
    };
    assert!(direct == decimal("0.0001"));
    assert_eq!(
        fills_reproduced(terms, &protocol, &orders, &series, &direct),
        208
    );
    let least = match terms.least_fill(&protocol, &[]) {
        Opt::Some { value } => value,
        Opt::None => panic!("the order terms state the least fill"),
    };
    assert!(least.to_q() == decimal("0.01"));
    let whole_numbers_of = |quantum: &PosQ| {
        orders
            .values()
            .flatten()
            .filter(|fill| fill.qty.over(Sign::Pos, quantum).floored().part == Part::Whole)
            .count()
    };
    assert_eq!(whole_numbers_of(&least), 208);
    let tenth = PosQ::unit_fraction(PosMag::from_u64(10).expect("ten is more than zero"));
    assert_eq!(whole_numbers_of(&tenth), 188);
    let non_direct = decimal("0.01");
    assert_eq!(
        fills_reproduced(terms, &protocol, &orders, &series, &non_direct),
        67
    );
}

/// What a unit held is paid when Kalshi settles a market, read through the catalog's terms: a
/// contract bought, YES, is paid the value Kalshi fixes as the payout of a single yes contract,
/// and one sold, which holds NO, the market's notional value less it; both under the market's own
/// provision "settlement". On the captured KXBTC15M market, its notional value $1: fixed at $1, a
/// buy is paid $1 and a sale nothing; fixed at $0.25, a buy $0.25 and a sale $0.75. The control:
/// without the market's terms, a sale's payout is not shown, since its notional value is unsaid.
#[test]
fn kalshi_pays_each_side_of_a_market_from_its_fixed_payout() {
    use exact::terms::FixedUnder;
    let catalog = full_catalog();
    let terms = catalog.terms();

    let dir = root().join("rows/evidence/captures/20261205T0700Z");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).expect("manifest"))
            .expect("the manifest is JSON");
    let mut protocol: Option<Protocol> = None;
    for entry in manifest["entries"].as_array().expect("entries") {
        if entry["file"].as_str() != Some("kalshi/portfolio_orders_executed_p1.json") {
            continue;
        }
        let path = entry["path"].as_str().expect("path");
        let channel = format!("external-api.kalshi.com{path}");
        let bytes = fs::read(dir.join("kalshi/portfolio_orders_executed_p1.json")).expect("orders");
        let target = captured_target(path, entry["params"].as_object().expect("params"));
        let body = body_of(&catalog, "kalshi", &channel, &bytes);
        let got = received(
            &catalog,
            "kalshi",
            &channel,
            exchange(&target, &[], body),
            Opt::Some {
                value: Text::from_bytes(KALSHI_KEY.as_bytes()),
            },
        );
        let Establishes::What { assertions } = got else {
            panic!("{}", said(&got));
        };
        for assertion in &assertions {
            if let Written::Venue {
                entry: VenueEntry::InterestState { protocol: of, .. },
                ..
            } = &assertion.occurrence().written
            {
                protocol = Some(of.clone());
            }
        }
    }
    let protocol = protocol.expect("the orders reply states its orders' protocol");

    let fixture = |name: &str| -> serde_json::Value {
        let path = root()
            .join("rows/evidence/fixtures/kalshi/catalog")
            .join(name);
        serde_json::from_slice(&fs::read(path).expect("a fixture")).expect("JSON")
    };
    let channel = "external-api.kalshi.com/trade-api/v2/events";
    let market = fixture("rest_market_binary_strike.json")["payload"]["markets"][0].clone();
    let mut nested = fixture("rest_events_list.json")["payload"].clone();
    let event = nested["events"][1].clone();
    nested["events"] = serde_json::json!([event]);
    nested["events"][0]["markets"] = serde_json::json!([market]);
    let bytes = serde_json::to_vec(&nested).expect("a payload");
    let body = body_of(&catalog, "kalshi", channel, &bytes);
    let got = received(
        &catalog,
        "kalshi",
        channel,
        exchange(
            "/trade-api/v2/events?limit=1&status=open&with_nested_markets=true",
            &[],
            body,
        ),
        Opt::None,
    );
    let Establishes::What { assertions } = got else {
        panic!("{}", said(&got));
    };
    let mut market_terms: Option<Vec<Param>> = None;
    for assertion in &assertions {
        let occurrence = assertion.occurrence();
        if let Written::Venue {
            entry: VenueEntry::ListingTerms { params, .. },
            ..
        } = &occurrence.written
        {
            if occurrence.key.id.registry() == b"kalshi market terms" {
                market_terms = Some(params.clone());
            }
        }
    }
    let params = market_terms.expect("the nested market's terms are stated");

    let settlement = Opt::Some {
        value: FixedUnder {
            source: Text::from_bytes(b"kalshi market"),
            locator: Text::from_bytes(b"settlement"),
        },
    };
    assert!(terms.fixed_under(&protocol, Side::Buy) == settlement);
    assert!(terms.fixed_under(&protocol, Side::Sell) == settlement);
    let quarter = Q::from_u64(1).over(Sign::Pos, &PosQ::whole(PosMag::from_u64(4).expect("4")));
    let three_quarters = Q::from_u64(1).sub(&quarter);
    let paid =
        |side: Side, fixed: &Q, listing: &[Param]| terms.paid(&protocol, side, fixed, listing);
    assert!(paid(Side::Buy, &Q::one(), &params) == Opt::Some { value: Q::one() });
    assert!(paid(Side::Sell, &Q::one(), &params) == Opt::Some { value: Q::zero() });
    assert!(
        paid(Side::Buy, &quarter, &params)
            == Opt::Some {
                value: quarter.clone()
            }
    );
    assert!(
        paid(Side::Sell, &quarter, &params)
            == Opt::Some {
                value: three_quarters
            },
        "a sale holds NO, paid the notional value less the payout of YES"
    );
    assert!(
        paid(Side::Sell, &quarter, &[]) == Opt::None,
        "without the market's notional value, a sale's payout is not shown"
    );
}

/// A page of Kalshi's markets, as its reply states it: the selection its request asked (its query
/// with the cursor left out, ordered by key, so the same selection asked in two orders is one),
/// the cursor it asked and the cursor it returned, and that the list ended where the returned
/// cursor is empty.
#[test]
fn a_page_states_its_selection_and_both_its_cursors() {
    let catalog = full_catalog();
    let channel = "external-api.kalshi.com/trade-api/v2/markets";
    let page = |target: &str, returned: &str| {
        let body = Node::Object {
            members: vec![
                Member {
                    key: Text::from_bytes(b"markets"),
                    value: Node::Array { items: Vec::new() },
                },
                Member {
                    key: Text::from_bytes(b"cursor"),
                    value: Node::Text {
                        bytes: Text::from_bytes(returned.as_bytes()),
                    },
                },
            ],
        };
        let arrived = Arrived::from_delivered(
            Mag::from_u64(42),
            Flow::Received {
                origin: Text::from_bytes(b"kalshi"),
                channel: Text::from_bytes(channel.as_bytes()),
            },
            Opt::Some {
                value: Mag::from_u64(1),
            },
            Stamp {
                wall_ns: Mag::from_u64(0),
                monotonic_ns: Mag::from_u64(0),
            },
            a_writer(),
            Opt::None,
            Opt::None,
            Projected::Tree {
                root: exchange(target, &[], body),
            },
        );
        assert!(
            matches!(catalog.establishes(&arrived), Establishes::What { .. }),
            "{target}: {}",
            said(&catalog.establishes(&arrived))
        );
        catalog
            .descriptions()
            .page_of(&arrived)
            .expect("a page of a paged list")
    };
    let first = page("/trade-api/v2/markets?status=open&mve_filter=exclude", "c1");
    let last = page(
        "/trade-api/v2/markets?mve_filter=exclude&cursor=c1&status=open",
        "",
    );
    let text = |written: &str| Opt::Some {
        value: Text::from_bytes(written.as_bytes()),
    };
    assert!(first.asked == Opt::None, "the first page asks no cursor");
    assert!(first.returned == text("c1"));
    assert!(
        !first.ended,
        "a list goes on past a cursor that is not empty"
    );
    assert!(
        last.asked == text("c1"),
        "the next page asks the cursor returned"
    );
    assert!(
        last.ended,
        "the list has ended where the returned cursor is empty"
    );
    assert!(
        first.scope == last.scope,
        "one selection asked in two orders is one"
    );
}
