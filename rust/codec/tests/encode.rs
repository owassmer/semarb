//! Every act the catalog describes, written by `codec::encode` and read back by `codec::framing`
//! from the bytes its transport puts on the tape, is the act, and is as its row describes.
//!
//! The acts are made from the rows of `rows/compiled/full.json`, the catalog the desk reads. For
//! each flow of what the desk sends, and each row its telling leads to, the witness holds every
//! member the row states (each one that may be left out too), the first token of each table, the
//! token the channel's telling gives the row at each place it tells by, and, where a place holds
//! no token of a table, a value that needs every escape the writers know: a text with a space, a
//! slash, `?`, `&`, `=`, `#`, `%`, a quote, a backslash and a letter outside ASCII; the numeral 1,
//! written as the place states; and `true`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use codec::encode::{self, Unit};
use codec::framing::{Read, Stream};
use codec::rows_description::LoadedCatalog;
use codec::transport;
use codec::tree::{member, node_number_bytes, node_text, parse_json_node, same_tree};
use exact::evidence::{Arrived, BootClock, Establishes, Flow, Projected, Reading, Stamp, Writer};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::{Node, Segment};
use serde_json::Value;

/// A text that needs every escape: the URI's reserved characters, `%`, the space, JSON's quote
/// and backslash, and a letter outside ASCII.
const STRESS: &str = "a b/c?d&e=f#g%h\"i\\j\u{e9}";

/// The record a sent unit's first part is given here.
const RECORD: u64 = 1;

/// Which tree a witness is: the unit the custodian sends, which leaves out the tape's record and
/// holds the number the custodian counts on its connection (a command's sequence); or the tree
/// framing reads back, which holds besides the tape's record, which framing writes.
#[derive(Clone, Copy)]
enum Side {
    Sent,
    Read,
}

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

/// The catalog the desk reads, loaded, and as JSON for its shapes and tellings.
fn full() -> (LoadedCatalog, Value) {
    let path = root().join("rows/compiled/full.json");
    let bytes = fs::read(&path).expect("rows/compiled/full.json is in the tree");
    let loaded = match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    };
    let json: Value = serde_json::from_slice(&bytes).expect("the catalog is JSON");
    (loaded, json)
}

/// A place in a tree, as a telling states it: each step a key, or an item's position.
type Place = Vec<String>;

/// The places a channel's telling tells by on the way to `row`, each with its token.
fn routes(
    telling: &Value,
    row: &str,
    so_far: &[(Place, Value)],
    found: &mut Vec<Vec<(Place, Value)>>,
) {
    match telling["kind"].as_str() {
        Some("row") => {
            if telling["row"].as_str() == Some(row) {
                found.push(so_far.to_vec());
            }
        }
        Some("byToken") => {
            let place: Place = telling["path"]
                .as_array()
                .expect("a telling's path")
                .iter()
                .map(
                    |step| match (step["key"].as_str(), step["position"].as_u64()) {
                        (Some(key), _) => key.to_owned(),
                        (None, Some(position)) => position.to_string(),
                        (None, None) => panic!("a telling steps by key or by position"),
                    },
                )
                .collect();
            for kind in telling["kinds"].as_array().expect("a telling's kinds") {
                let mut next = so_far.to_vec();
                next.push((place.clone(), kind["token"].clone()));
                routes(&kind["telling"], row, &next, found);
            }
        }
        other => panic!("a telling of kind {other:?}"),
    }
}

/// Every row a telling leads to, once each, in the order the telling states them.
fn rows_of(telling: &Value, found: &mut Vec<String>) {
    match telling["kind"].as_str() {
        Some("row") => {
            let row = telling["row"].as_str().expect("a row").to_owned();
            if !found.contains(&row) {
                found.push(row);
            }
        }
        Some("byToken") => {
            for kind in telling["kinds"].as_array().expect("a telling's kinds") {
                rows_of(&kind["telling"], found);
            }
        }
        other => panic!("a telling of kind {other:?}"),
    }
}

fn token_node(token: &Value) -> Node {
    let written = || token["value"].as_str().expect("a token's value");
    match token["kind"].as_str() {
        Some("text") => node_text(written().as_bytes()),
        Some("number") => node_number_bytes(written().as_bytes()),
        Some("flag") => Node::Flag {
            value: token["value"].as_bool().expect("a flag token's value"),
        },
        other => panic!("a token of kind {other:?}"),
    }
}

/// A tree a shape describes, with the tokens `told` gives at their places: the act, or the tree
/// framing reads back (`side`).
fn witness(shape: &Value, side: Side, at: &mut Place, told: &[(Place, Value)]) -> Node {
    if let Some((_, token)) = told.iter().find(|(place, _)| place == at) {
        return token_node(token);
    }
    match shape["kind"].as_str() {
        Some("object") => Node::Object {
            members: shape["members"]
                .as_array()
                .expect("an object's members")
                .iter()
                .filter_map(|m| {
                    let key = m["key"].as_str().expect("a member's key");
                    if m["kind"].as_str() == Some("carries") {
                        return match m["coordinate"]["kind"].as_str() {
                            Some("record") => match side {
                                Side::Sent => None,
                                Side::Read => Some(member(
                                    key.as_bytes(),
                                    node_number_bytes(RECORD.to_string().as_bytes()),
                                )),
                            },
                            Some("sequence") => {
                                Some(member(key.as_bytes(), node_number_bytes(b"1")))
                            }
                            // The instant a unit departs, as the custodian writes an NTP
                            // timestamp: 0xEEC3993B seconds since 1900, 9 December 2026, with no
                            // fraction (RFC 5905 section 6).
                            Some("departure") => Some(member(
                                key.as_bytes(),
                                node_number_bytes(b"17204763480167546880"),
                            )),
                            other => panic!("a carried place of coordinate {other:?}"),
                        };
                    }
                    at.push(key.to_owned());
                    let value = witness(&m["shape"], side, at, told);
                    at.pop();
                    Some(member(key.as_bytes(), value))
                })
                .collect(),
        },
        Some("tuple") => Node::Array {
            items: shape["parts"]
                .as_array()
                .expect("a tuple's parts")
                .iter()
                .enumerate()
                .map(|(position, part)| {
                    at.push(position.to_string());
                    let item = witness(part, side, at, told);
                    at.pop();
                    item
                })
                .collect(),
        },
        Some("list") => {
            at.push("0".to_owned());
            let item = witness(&shape["element"]["shape"], side, at, told);
            at.pop();
            Node::Array { items: vec![item] }
        }
        // A token read by a table is its table's first; one read without a table (a key, a
        // number) is a value in the form its reading is written in.
        Some("token") => match shape["read"]["table"].as_array() {
            Some(table) => token_node(&table[0]["token"]),
            None => match shape["read"]["written"].as_str() {
                Some("number") => node_number_bytes(b"1"),
                Some("text") => node_text(b"1"),
                other => panic!("a token read without a table, written as {other:?}"),
            },
        },
        Some("notHeld") => match shape["form"]["kind"].as_str() {
            Some("text") | Some("any") => node_text(STRESS.as_bytes()),
            Some("numeral") => match shape["form"]["written"].as_str() {
                Some("number") => node_number_bytes(b"1"),
                Some("text") => node_text(b"1"),
                other => panic!("a numeral written as {other:?}"),
            },
            Some("flag") => Node::Flag { value: true },
            other => panic!("a form of kind {other:?}"),
        },
        Some("telling") => panic!("the place {at:?} is told by no token on the way to its row"),
        other => panic!("a shape of kind {other:?}"),
    }
}

/// The transport a stream on a channel is over, by what its channel's units are.
fn transport_of(
    catalog: &LoadedCatalog,
    origin: &str,
    channel: &str,
    grammar: &str,
) -> &'static str {
    let received = catalog
        .received_channel(origin, channel)
        .expect("a channel the desk sends on is one its origin sends on");
    if received.http_exchange {
        return transport::http1::TRANSPORT;
    }
    match grammar {
        codec::primary_sources::GRAMMAR_NTP_V4 => transport::ntp::TRANSPORT,
        codec::catalog_sources::GRAMMAR_CME_FTP => transport::ftp::TRANSPORT,
        codec::ibkr_tws::SENT_GRAMMAR => transport::tws::TRANSPORT,
        codec::kalshi_ws_v2::GRAMMAR
        | codec::pmus_ws_retail::GRAMMAR_MARKETS
        | codec::pmus_ws_retail::GRAMMAR_PRIVATE
        | codec::coinbase_ws_advanced::GRAMMAR_PUBLIC
        | codec::coinbase_ws_advanced::GRAMMAR_USER => transport::ws::TRANSPORT,
        other => panic!("no transport carries what the desk sends in {other}"),
    }
}

/// A request written here by hand, its members but the tape's place given as JSON text: the unit
/// the custodian sends, or the tree framing reads back, which holds the record framing writes.
fn request(side: Side, members: &str) -> Node {
    let text = match side {
        Side::Sent => format!("{{{members}}}"),
        Side::Read => format!("{{\"record\":{RECORD},{members}}}"),
    };
    parse_json_node(text.as_bytes()).expect("JSON")
}

/// The frames a unit is on the tape, as each transport records what it writes: an HTTP request
/// with its own fields after `Host`, then the fields of its head that are the transport's.
fn frames(unit: &Unit) -> Vec<(u8, Vec<u8>)> {
    match unit {
        Unit::Http {
            method,
            target,
            fields,
            body,
        } => {
            let mut bytes =
                format!("{method} {target} HTTP/1.1\r\nHost: origin.test\r\n").into_bytes();
            for (name, value) in fields {
                bytes.extend_from_slice(format!("{name}: {value}\r\n").as_bytes());
            }
            bytes.extend_from_slice(b"Accept-Encoding: gzip, deflate\r\n");
            if let Some(body) = body {
                bytes.extend_from_slice(format!("Content-Length: {}\r\n", body.len()).as_bytes());
            }
            bytes.extend_from_slice(b"\r\n");
            if let Some(body) = body {
                bytes.extend_from_slice(body);
            }
            vec![
                (transport::http1::REQUEST_PART, bytes),
                (transport::http1::REQUEST_END, Vec::new()),
            ]
        }
        Unit::Text(text) => vec![
            (transport::ws::MESSAGE_PART, text.as_bytes().to_vec()),
            (transport::ws::MESSAGE_END, vec![transport::ws::OPCODE_TEXT]),
        ],
        Unit::Datagram(datagram) => vec![
            (transport::ntp::CLIENT_DATAGRAM, datagram.clone()),
            (transport::ntp::CLIENT_DATAGRAM_END, Vec::new()),
        ],
        Unit::Command(line) => vec![
            (
                transport::ftp::TRANSFER_COMMAND_PART,
                format!("{line}\r\n").into_bytes(),
            ),
            (transport::ftp::TRANSFER_COMMAND_END, Vec::new()),
        ],
        Unit::Session(payload) => vec![
            (transport::tws::UNIT_PART, payload.clone()),
            (transport::tws::UNIT_END, Vec::new()),
        ],
    }
}

/// The tree framing reads of a unit the desk sent on a stream.
fn read_back(stream: &mut Stream, unit: &Unit) -> Result<Node, String> {
    let mut whole = None;
    for (kind, bytes) in frames(unit) {
        match stream.sent(RECORD, kind, &bytes) {
            Read::Part => {}
            Read::Whole { tree, .. } => {
                whole = Some(tree.map_err(|err| format!("not read: {err}"))?)
            }
            Read::Transport { .. } => {
                return Err(format!("frame kind {kind} read as the transport's"))
            }
            Read::Malformed { .. } => return Err(format!("frame kind {kind} read as malformed")),
        }
    }
    whole.ok_or_else(|| "no unit is whole at the unit's end".to_owned())
}

/// What a unit the desk sent on `channel` establishes, read against what the desk sends there.
fn establishes(catalog: &LoadedCatalog, origin: &str, channel: &str, tree: Node) -> Establishes {
    catalog.establishes(&Arrived::from_delivered(
        Mag::from_u64(RECORD),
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
        Projected::Tree { root: tree },
    ))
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

/// Write an act on a channel, read it back from the frames its transport records, and say what it
/// establishes: the tree read, or why it was not written or not read back as itself. `make` gives
/// the unit's tree as the channel's row describes it: the act; the unit the custodian sends, with
/// the number it counts; and the tree framing reads back, with what framing writes at each place
/// the row carries.
fn write_and_read(
    catalog: &LoadedCatalog,
    origin: &str,
    channel: &str,
    grammar: &str,
    make: &dyn Fn(Side) -> Node,
) -> Result<Establishes, String> {
    let transport_name = transport_of(catalog, origin, channel, grammar);
    let witness = make(Side::Read);
    let sent = make(Side::Sent);
    // The grammar the catalog states for what the desk sends there, with its date-time places.
    let described = match catalog.sent_channel(origin, channel) {
        Some(meta) => meta.grammar.clone(),
        None => return Err(format!("the catalog sends nothing on {origin} | {channel}")),
    };
    assert_eq!(described.name(), grammar, "the channel's sent grammar");
    let unit = encode::unit(transport_name, &described, &sent)
        .map_err(|err| format!("not written: {err}"))?;
    // A request states its body's media type, and only where it has a body.
    if let Unit::Http { fields, body, .. } = &unit {
        let stated: Vec<(&str, &str)> = fields
            .iter()
            .map(|(name, value)| (name.as_str(), value.as_str()))
            .collect();
        let owed: &[(&str, &str)] = match body {
            Some(_) => &[("Content-Type", encode::HTTP_BODY_MEDIA_TYPE)],
            None => &[],
        };
        if stated != owed {
            return Err(format!("states the fields {stated:?}"));
        }
    }
    let mut stream = Stream::of(catalog, origin, channel, transport_name)
        .map_err(|err| format!("no reader: {err}"))?;
    let tree = read_back(&mut stream, &unit)?;
    if !same_tree(&tree, &witness) {
        return Err("read back as another tree".to_owned());
    }
    Ok(establishes(catalog, origin, channel, tree))
}

/// One row a flow of what the desk sends leads to, with the tokens its telling gives on the way.
struct SentRow {
    origin: String,
    channel: String,
    grammar: String,
    row: String,
    told: Vec<(Place, Value)>,
}

/// Every flow of what the desk sends, with the rows its telling leads to and the tokens on the way.
fn sent_rows(json: &Value) -> Vec<SentRow> {
    let mut found = Vec::new();
    for channel in json["channels"].as_array().expect("channels") {
        if channel["flow"]["kind"].as_str() != Some("sent") {
            continue;
        }
        let origin = channel["flow"]["origin"]
            .as_str()
            .expect("an origin")
            .to_owned();
        let name = channel["flow"]["channel"]
            .as_str()
            .expect("a channel")
            .to_owned();
        let grammar = channel["grammar"].as_str().expect("a grammar").to_owned();
        let mut rows = Vec::new();
        rows_of(&channel["telling"], &mut rows);
        for row in rows {
            let mut ways = Vec::new();
            routes(&channel["telling"], &row, &[], &mut ways);
            let told = ways
                .into_iter()
                .next()
                .expect("a way to each row it leads to");
            found.push(SentRow {
                origin: origin.clone(),
                channel: name.clone(),
                grammar: grammar.clone(),
                row,
                told,
            });
        }
    }
    found
}

fn shapes(json: &Value) -> BTreeMap<String, Value> {
    json["rows"]
        .as_array()
        .expect("rows")
        .iter()
        .map(|row| {
            (
                row["rowId"]["code"]
                    .as_str()
                    .expect("a row's code")
                    .to_owned(),
                row["group"]["shape"].clone(),
            )
        })
        .collect()
}

/// The act of every row of every flow of what the desk sends, as its row describes it, is written
/// for its transport and read back from the frames the transport records as exactly itself, and
/// as its row describes it. The count is of the catalog as committed, so that a flow or a row that
/// went missing is seen.
#[test]
fn every_act_the_catalog_describes_is_written_and_read_back_as_itself() {
    let (catalog, json) = full();
    let shapes = shapes(&json);
    let mut failures = Vec::new();
    let mut written = 0usize;
    for SentRow {
        origin,
        channel,
        grammar,
        row,
        told,
    } in sent_rows(&json)
    {
        let shape = shapes
            .get(&row)
            .expect("a telling leads to a row the catalog holds");
        let make = |side| witness(shape, side, &mut Vec::new(), &told);
        match write_and_read(&catalog, &origin, &channel, &grammar, &make) {
            Ok(Establishes::What { .. }) => written += 1,
            Ok(result) => failures.push(format!("{origin} | {channel} | {row}: {}", said(&result))),
            Err(why) => failures.push(format!("{origin} | {channel} | {row}: {why}")),
        }
    }
    assert!(
        failures.is_empty(),
        "{} acts failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // The flows of what the desk sends, and the rows their tellings lead to (Coinbase's subscribe
    // and unsubscribe each its own row on both of its sockets; every operation of Kalshi's OpenAPI
    // document, each path template one channel served at both of its production hosts, its demo
    // being another exchange instance; Kalshi's socket compiled whole from its
    // AsyncAPI document, 29 commands on each of its two channels, a subscribe for each of its
    // fifteen channels and an update for each of twelve actions; TWS's four account reads, as
    // IBKR's protobuf frames, the summary's tags a list; PMUS's four events reads): 334 acts.
    assert_eq!(written, 334, "acts written and read back");
}

/// The tape's place is the tape's: an act that holds `record` is not written.
#[test]
fn an_act_holding_its_record_is_not_written() {
    let act = parse_json_node(
        br#"{"record":1,"method":"GET","path":["trade-api","v2","markets"],"query":{}}"#,
    )
    .expect("JSON");
    let refused = encode::unit(
        transport::http1::TRANSPORT,
        &codec::Grammar::named(codec::kalshi_rest_v2::GRAMMAR),
        &act,
    );
    assert!(
        matches!(
            refused,
            Err(codec::Refusal::BadFraming {
                part: "request.record",
                ..
            })
        ),
        "{refused:?}"
    );
}

/// The writer writes what the act holds, and the row decides whether the act is one the desk may
/// send: Kalshi's markets read with a query key `GetMarkets` does not state is written and read
/// back as itself, and is not as described, at its row. The same read without that key is. And a
/// read of another page size than the one the row states the desk asks (1000, the most Kalshi
/// serves) is not as described either.
#[test]
fn an_act_is_written_as_it_is_and_held_to_its_row() {
    let (catalog, _) = full();
    let channel = "external-api.kalshi.com/trade-api/v2/markets";
    let grammar = codec::kalshi_rest_v2::GRAMMAR;
    let stated = |side| {
        request(
            side,
            r#""method":"GET","path":["trade-api","v2","markets"],"query":{"status":["open"],"limit":["1000"],"mve_filter":["exclude"]}"#,
        )
    };
    let result = write_and_read(&catalog, "kalshi", channel, grammar, &stated).expect("written");
    assert!(
        matches!(result, Establishes::What { .. }),
        "{}",
        said(&result)
    );
    let unstated = |side| {
        request(
            side,
            r#""method":"GET","path":["trade-api","v2","markets"],"query":{"status":["open"],"limit":["1000"],"mve_filter":["exclude"],"bogus":["1"]}"#,
        )
    };
    let result = write_and_read(&catalog, "kalshi", channel, grammar, &unstated).expect("written");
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
    let smaller = |side| {
        request(
            side,
            r#""method":"GET","path":["trade-api","v2","markets"],"query":{"status":["open"],"limit":["100"],"mve_filter":["exclude"]}"#,
        )
    };
    let result = write_and_read(&catalog, "kalshi", channel, grammar, &smaller).expect("written");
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
