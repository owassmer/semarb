//! What the custodian's live run carries of the desk's recording set, read from the run's own
//! records as the desk reads them, on the connections the run states it opens: owed until an
//! instruction of it is admitted; carried while it awaits its tie and its use; an exchange carried
//! until the view says what came of it, and for the rest of the run once it obtained its fact; a
//! subscription carried on each connection while the stream it went on there is open; every lapse
//! owed again at once; one exchange at a time on each connection; every list asked page after page
//! to its end; and every row that waits on names asked with the names the records give.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use codec::transport::{http1, ws, BodyEnd, Endpoints};
use desk::carried::{Carried, Connection, Owed, Wanted};
use exact::evidence::{BootClock, Descriptions};
use exact::instruct::{
    custody_to, instruction_to, Attempt, Claim, Connection as Via, Custody, Deadline, Instruction,
    Intent, Returned, Wait, Why as Withheld, Withhold,
};
use exact::num::Mag;
use exact::opt::Opt;
use exact::terms::Terms;
use exact::text::Text;
use exact::tree::Node;
use exact::view::{Desk as Channels, Lapse, Outcome, View, Writers};
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use intake::recording::{self, Act, Opens};
use intake::{sink, statement};
use tape::directory::{Delivery, Reader};
use tape::receipt::{self, Clock, Receipt, Settings};
use tape::record::{Digest, Frame, Run, Stamp, StreamId, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-carried-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

/// A clock that moves on by a microsecond each time it is read, on both of its readings.
fn clock() -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || {
        let tick = ticks.fetch_add(1, Ordering::SeqCst);
        Stamp {
            wall_ns: 1_800_000_000_000_000_000 + tick * 1_000,
            monotonic_ns: 5_000_000 + tick * 1_000,
        }
    })
}

fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "a test's clock".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 64 << 10,
        mark_every: Duration::from_secs(3_600),
        hold_bytes: 64 << 20,
        feeds: 0,
    }
}

fn catalog() -> Vec<u8> {
    fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap()
}

fn view(descriptions: Descriptions, writers: Writers, terms: Terms) -> View {
    let channels = Channels {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(descriptions, writers, terms, channels).unwrap()
}

const KALSHI: &str = "kalshi";

/// The public identifier of the key the test's acts go under.
const KEY: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn wanted(act: &Act) -> Wanted {
    Wanted {
        origin: KALSHI.to_owned(),
        credential: Some(KEY.to_owned()),
        act: act.clone(),
    }
}

fn public(act: &Act) -> Wanted {
    Wanted {
        origin: KALSHI.to_owned(),
        credential: None,
        act: act.clone(),
    }
}

/// The run's first connection to a server, by the host and port it connects to.
fn first_to(server: &str) -> Connection {
    Connection {
        server: server.to_owned(),
        ordinal: 0,
    }
}

/// The desk's instruction of an act owed, in its scope, to be committed by reading `last` of the
/// test's clock. Distinct deadlines make distinct instructions of one act.
fn instruction_of(owed: &Owed, last: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(&owed.wanted.origin),
            channel: text(&owed.wanted.act.channel),
            credential: match &owed.wanted.credential {
                Some(key) => Opt::Some { value: text(key) },
                None => Opt::None,
            },
            connection: Via {
                server: text(&owed.connection.server),
                ordinal: Mag::from_u64(owed.connection.ordinal),
            },
            frame: owed.wanted.act.frame.clone(),
        },
        claim: Claim::Informs,
        deadline: Deadline {
            clock: BootClock {
                host: text("host"),
                boot: text("boot"),
                clock: text("a test's clock"),
            },
            last: Mag::from_u64(last),
        },
    };
    statement::bytes_of(&instruction_to(&instruction))
}

/// A reading of the test's clock far ahead.
const LAST: u64 = 1_000_000_000_000;

/// The desk instructs an act owed and the custodian ties it: its instruction's bytes.
fn instruct(
    receipt: &Receipt,
    clock: &Clock,
    carried: &mut Carried,
    owed: &Owed,
    last: u64,
) -> Vec<u8> {
    let bytes = instruction_of(owed, last);
    receipt.state(INSTRUCTS_ON, bytes.clone(), clock()).unwrap();
    carried.instructed(statement::identity(&bytes), owed);
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&bytes), Opt::None),
            clock(),
        )
        .unwrap();
    bytes
}

/// The custodian's statement that it used an act's right by entering its write on a stream, which
/// returned whole.
fn attempted(receipt: &Receipt, clock: &Clock, instruction: &[u8], stream: StreamId) {
    let before = clock().monotonic_ns;
    let after = clock().monotonic_ns;
    let attempt = Custody::Attempt {
        attempt: Attempt {
            instruction: statement::identity(instruction),
            stream: Mag::from_u64(stream.0 .0),
            before: Mag::from_u64(before),
            returned: Returned::Whole {
                after: Mag::from_u64(after),
            },
        },
    };
    receipt
        .state(
            SENDS_ON,
            statement::bytes_of(&custody_to(&attempt)),
            clock(),
        )
        .unwrap();
}

/// The custodian's statement that it used an act's right without a write.
fn withheld(receipt: &Receipt, clock: &Clock, instruction: &[u8]) {
    let withhold = Custody::Withhold {
        withhold: Withhold {
            instruction: statement::identity(instruction),
            why: Withheld::Unready {
                reason: Text::from_bytes(b"the connection was not made"),
            },
        },
    };
    receipt
        .state(
            SENDS_ON,
            statement::bytes_of(&custody_to(&withhold)),
            clock(),
        )
        .unwrap();
}

/// The custodian's statements of what its run carries: Kalshi under a key or none, and each of
/// these connections to these channels.
fn carrying(
    receipt: &Receipt,
    clock: &Clock,
    key: Option<&str>,
    connections: &[(&str, &Connection)],
) {
    receipt
        .state(SENDS_ON, sink::holding(KALSHI, key), clock())
        .unwrap();
    for (channel, connection) in connections {
        receipt
            .state(
                SENDS_ON,
                sink::opening(KALSHI, channel, &connection.server, connection.ordinal),
                clock(),
            )
            .unwrap();
    }
}

/// The desk's reading of the tape: every record written since it last read, through its fold, into
/// what the run carries.
struct Reading {
    reader: Reader,
    fold: Fold,
}

impl Reading {
    fn of(directory: &Path, catalog: &[u8]) -> Reading {
        Reading {
            reader: Reader::open(directory),
            fold: Fold::of_catalog(catalog, view).unwrap(),
        }
    }

    fn read_on(&mut self, receipt: &Receipt, carried: &mut Carried) {
        receipt.sync().unwrap();
        loop {
            match self.reader.next_delivered().unwrap() {
                Delivery::Record(delivered) => {
                    let took = self.fold.take(&delivered).unwrap();
                    carried.took(&delivered.record.what, &took, self.fold.view());
                }
                Delivery::Marked { .. } => {}
                Delivery::End(_) => return,
            }
        }
    }
}

/// Of Kalshi's recording set under its key, a subscription (a channel of its socket) and an
/// exchange (a read of its HTTP API).
fn a_subscription_and_an_exchange(catalog: &[u8]) -> (Act, Act) {
    let set = recording::of(catalog, KALSHI, true).unwrap();
    let subscription = set
        .acts
        .iter()
        .find(|act| act.opens == Opens::Subscription)
        .expect("Kalshi's set under its key holds a subscription")
        .clone();
    // An exchange over HTTP: one on a channel the catalog serves by HTTP/1.1. (A command on the
    // socket that lists its subscriptions is an exchange too, on the socket's stream.)
    let json: serde_json::Value = serde_json::from_slice(catalog).unwrap();
    let over_http: Vec<String> = json["channels"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|channel| {
            channel["flow"]["kind"] == "sent"
                && channel["servers"][0]["transport"] == http1::TRANSPORT
        })
        .map(|channel| channel["flow"]["channel"].as_str().unwrap().to_owned())
        .collect();
    let exchange = set
        .acts
        .iter()
        .find(|act| act.opens == Opens::Exchange && over_http.contains(&act.channel))
        .expect("Kalshi's set under its key holds an exchange over HTTP")
        .clone();
    (subscription, exchange)
}

/// The acts owed, each by its row and the connection it is owed on, in order.
fn owed_now(carried: &mut Carried) -> Vec<(String, Connection)> {
    let mut owed: Vec<(String, Connection)> = carried
        .owed()
        .into_iter()
        .map(|owed| (owed.wanted.act.row.clone(), owed.connection))
        .collect();
    owed.sort();
    owed
}

/// The act owed of a row on a connection.
fn owed_of(carried: &mut Carried, row: &str, connection: &Connection) -> Owed {
    carried
        .owed()
        .into_iter()
        .find(|owed| owed.wanted.act.row == row && owed.connection == *connection)
        .expect("the act is owed on the connection")
}

/// Nothing is owed before the run states a connection of an act's channel. Then the subscription
/// is owed on each of the two connections the run opens to its socket, and the exchange on one of
/// the two it opens for its read, the first it stated. Each is carried from its instruction: while
/// it awaits its tie and its use, then the exchange while its outcome is awaited, and the
/// subscription on each connection while that connection's stream is open. One socket's stream
/// ends, and the subscription is owed again on that connection alone, at once; instructed again
/// there and withheld, it is owed there again at once. The exchange is never owed again.
#[test]
fn a_run_carries_an_exchange_once_used_and_a_subscription_on_each_connection_while_its_stream_is_open(
) {
    let directory = scratch("carried");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let (subscription, exchange) = a_subscription_and_an_exchange(&catalog);
    let mut carried = Carried::default();
    carried.want(vec![wanted(&subscription), wanted(&exchange)]);
    assert!(
        carried.owed().is_empty(),
        "nothing is owed on a channel the run opens no connection to"
    );

    let mut reading = Reading::of(&directory, &catalog);
    let (socket_a, socket_b) = (
        first_to("external-api-ws.kalshi.com:443"),
        first_to("api.elections.kalshi.com:443"),
    );
    let (http_c, http_d) = (
        first_to("external-api.kalshi.com:443"),
        first_to("api.elections.kalshi.com:443"),
    );
    carrying(
        &receipt,
        &clock,
        Some(KEY),
        &[
            (&subscription.channel, &socket_a),
            (&subscription.channel, &socket_b),
            (&exchange.channel, &http_c),
            (&exchange.channel, &http_d),
        ],
    );
    reading.read_on(&receipt, &mut carried);
    let mut expected = vec![
        (exchange.row.clone(), http_c.clone()),
        (subscription.row.clone(), socket_a.clone()),
        (subscription.row.clone(), socket_b.clone()),
    ];
    expected.sort();
    assert_eq!(
        owed_now(&mut carried),
        expected,
        "the subscription on each connection, the exchange on the first"
    );

    let subscribe_a = owed_of(&mut carried, &subscription.row, &socket_a);
    let subscribe_b = owed_of(&mut carried, &subscription.row, &socket_b);
    let read = owed_of(&mut carried, &exchange.row, &http_c);
    let subscribe_a = instruct(&receipt, &clock, &mut carried, &subscribe_a, LAST);
    let subscribe_b = instruct(&receipt, &clock, &mut carried, &subscribe_b, LAST);
    let read = instruct(&receipt, &clock, &mut carried, &read, LAST);
    assert!(carried.owed().is_empty(), "an act instructed is carried");
    reading.read_on(&receipt, &mut carried);
    assert!(carried.owed().is_empty(), "an act admitted is carried");

    let stream_a = receipt
        .open(KALSHI, &subscription.channel, ws::TRANSPORT, "a", clock())
        .unwrap();
    let stream_b = receipt
        .open(KALSHI, &subscription.channel, ws::TRANSPORT, "b", clock())
        .unwrap();
    let connection = receipt
        .open(KALSHI, &exchange.channel, http1::TRANSPORT, "c", clock())
        .unwrap();
    attempted(&receipt, &clock, &subscribe_a, stream_a.name());
    attempted(&receipt, &clock, &subscribe_b, stream_b.name());
    attempted(&receipt, &clock, &read, connection.name());
    reading.read_on(&receipt, &mut carried);
    assert!(carried.owed().is_empty(), "every write went whole");

    // Socket A's stream ends: the subscription is owed again there alone, at once.
    stream_a.end(Why::Origin, clock()).unwrap();
    reading.read_on(&receipt, &mut carried);
    assert_eq!(
        owed_now(&mut carried),
        vec![(subscription.row.clone(), socket_a.clone())],
        "only the subscription on the connection whose stream ended is owed, at once"
    );

    // Instructed again there and withheld, it is owed there again at once.
    let again = owed_of(&mut carried, &subscription.row, &socket_a);
    let resubscribe = instruct(&receipt, &clock, &mut carried, &again, LAST + 1);
    withheld(&receipt, &clock, &resubscribe);
    reading.read_on(&receipt, &mut carried);
    assert_eq!(
        owed_now(&mut carried),
        vec![(subscription.row.clone(), socket_a.clone())]
    );

    stream_b.end(Why::Desk, clock()).unwrap();
    connection.end(Why::Desk, clock()).unwrap();
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// An exchange is asked on one connection: the first the run stated, while it has lapsed on none.
/// Withheld there, it is owed at once on the other connection, the one it has lapsed on least, so
/// a read the run cannot carry on one connection is asked on another; and once its write went
/// whole there, it is owed on neither.
#[test]
fn an_exchange_that_lapses_on_one_connection_is_asked_on_another() {
    let directory = scratch("exchange");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let (_, exchange) = a_subscription_and_an_exchange(&catalog);
    let mut carried = Carried::default();
    carried.want(vec![wanted(&exchange)]);
    let mut reading = Reading::of(&directory, &catalog);
    let (http_c, http_d) = (
        first_to("external-api.kalshi.com:443"),
        first_to("api.elections.kalshi.com:443"),
    );
    carrying(
        &receipt,
        &clock,
        Some(KEY),
        &[(&exchange.channel, &http_c), (&exchange.channel, &http_d)],
    );
    reading.read_on(&receipt, &mut carried);
    assert_eq!(
        owed_now(&mut carried),
        vec![(exchange.row.clone(), http_c.clone())]
    );

    let on_c = owed_of(&mut carried, &exchange.row, &http_c);
    let on_c = instruct(&receipt, &clock, &mut carried, &on_c, LAST);
    withheld(&receipt, &clock, &on_c);
    reading.read_on(&receipt, &mut carried);
    assert_eq!(
        owed_now(&mut carried),
        vec![(exchange.row.clone(), http_d.clone())],
        "a read withheld on one connection is asked on the other, at once"
    );

    let on_d = owed_of(&mut carried, &exchange.row, &http_d);
    let on_d = instruct(&receipt, &clock, &mut carried, &on_d, LAST + 1);
    let stream = receipt
        .open(KALSHI, &exchange.channel, http1::TRANSPORT, "d", clock())
        .unwrap();
    attempted(&receipt, &clock, &on_d, stream.name());
    reading.read_on(&receipt, &mut carried);
    assert!(
        carried.owed().is_empty(),
        "an exchange whose write went whole on one connection is owed on neither"
    );

    stream.end(Why::Desk, clock()).unwrap();
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// The request row that asks Kalshi's markets, and the channel they are read on.
const MARKETS: &str = "kalshi_rest_get_markets.GetMarkets.request";
const MARKETS_CHANNEL: &str = "external-api.kalshi.com/trade-api/v2/markets";

fn frame(kind: u8, bytes: &[u8]) -> Frame {
    Frame {
        kind,
        bytes: bytes.to_vec(),
    }
}

/// One exchange of Kalshi's API on a stream of its own: the request of this target on this
/// channel, then `between` (given the stream, where the custodian states its use), then a reply
/// of this status and body.
fn an_exchange(
    receipt: &Receipt,
    clock: &Clock,
    channel: &str,
    target: &str,
    status: &str,
    body: &[u8],
    between: impl FnOnce(StreamId),
) {
    let stream = receipt
        .open(
            KALSHI,
            channel,
            http1::TRANSPORT,
            "https://external-api.kalshi.com",
            clock(),
        )
        .unwrap();
    let addresses = Endpoints {
        local: "10.0.0.2:50000".to_owned(),
        peer: "104.18.0.1:443".to_owned(),
    };
    stream
        .received(frame(http1::ADDRESSES, &addresses.encode()), clock())
        .unwrap();
    let request = format!("GET {target} HTTP/1.1\r\nHost: external-api.kalshi.com\r\n\r\n");
    stream
        .sent(frame(http1::REQUEST_PART, request.as_bytes()), clock())
        .unwrap();
    stream
        .sent(frame(http1::REQUEST_END, b""), clock())
        .unwrap();
    between(stream.name());
    let head = format!(
        "HTTP/1.1 {status}\r\nContent-Length: {}\r\n\r\n",
        body.len()
    );
    stream
        .received(frame(http1::RESPONSE_HEAD_PART, head.as_bytes()), clock())
        .unwrap();
    stream
        .received(frame(http1::RESPONSE_HEAD_END, b""), clock())
        .unwrap();
    stream
        .received(frame(http1::BODY_PART, body), clock())
        .unwrap();
    let end = BodyEnd::StatedLength(u64::try_from(body.len()).unwrap()).encode();
    stream
        .received(frame(http1::BODY_END, &end), clock())
        .unwrap();
    stream.end(Why::Origin, clock()).unwrap();
}

/// The query an act asks, member by member in the order its frame holds them, each with the one
/// text it holds.
fn query_of(act: &Act) -> Vec<(String, String)> {
    let Node::Object { members } = &act.frame else {
        panic!("a request's frame is an object");
    };
    let query = members
        .iter()
        .find(|member| member.key.bytes() == b"query")
        .expect("a request of Kalshi's API asks a query");
    let Node::Object { members } = &query.value else {
        panic!("a query is an object");
    };
    members
        .iter()
        .map(|member| {
            let Node::Array { items } = &member.value else {
                panic!("a member of a query holds a list");
            };
            let [Node::Text { bytes }] = items.as_slice() else {
                panic!("of one text");
            };
            (
                String::from_utf8(member.key.bytes().to_vec()).unwrap(),
                String::from_utf8(bytes.bytes().to_vec()).unwrap(),
            )
        })
        .collect()
}

/// The act of a recording set that asks Kalshi's markets of a status that are no combination.
fn markets_of(set: &recording::Recording, status: &str) -> Act {
    let holds = |act: &&Act| {
        let query = query_of(act);
        query.contains(&("status".to_owned(), status.to_owned()))
            && query.contains(&("mve_filter".to_owned(), "exclude".to_owned()))
    };
    set.acts
        .iter()
        .filter(|act| act.row == MARKETS)
        .find(holds)
        .expect("Kalshi's public set asks its markets of each status that are no combination")
        .clone()
}

/// The target an act of Kalshi's markets asks: its query in the order its frame holds it.
fn target_of(act: &Act) -> String {
    let query: Vec<String> = query_of(act)
        .into_iter()
        .map(|(key, value)| format!("{key}={value}"))
        .collect();
    format!("/trade-api/v2/markets?{}", query.join("&"))
}

/// The cursor an act asks, where it asks one.
fn cursor_of(act: &Act) -> Option<String> {
    query_of(act)
        .into_iter()
        .find(|(key, _)| key == "cursor")
        .map(|(_, value)| value)
}

/// The desk instructs the one exchange owed on the markets connection, and Kalshi answers it on a
/// stream of its own with this status and body: the act it asked.
fn ask_the_next(
    receipt: &Receipt,
    clock: &Clock,
    carried: &mut Carried,
    reading: &mut Reading,
    http: &Connection,
    last: u64,
    (status, body): (&str, &[u8]),
) -> Act {
    let owed: Vec<Owed> = carried
        .owed()
        .into_iter()
        .filter(|owed| owed.connection == *http)
        .collect();
    assert_eq!(owed.len(), 1, "one exchange at a time on a connection");
    let owed = owed.into_iter().next().unwrap();
    let asked = instruct(receipt, clock, carried, &owed, last);
    an_exchange(
        receipt,
        clock,
        MARKETS_CHANNEL,
        &target_of(&owed.wanted.act),
        status,
        body,
        |stream| attempted(receipt, clock, &asked, stream),
    );
    reading.read_on(receipt, carried);
    owed.wanted.act
}

fn a_page(cursor: &str) -> Vec<u8> {
    format!("{{\"markets\":[],\"cursor\":\"{cursor}\"}}").into_bytes()
}

/// Every list is asked page after page to its end, one exchange at a time on its connection, in
/// the order each became owed: Kalshi's open markets and its settled markets are each asked their
/// first page; each returning a cursor makes the next request of its selection with that cursor
/// owed; a page returning an empty cursor ends its list, which the view then holds whole, and no
/// page past it is asked.
#[test]
fn every_list_is_asked_page_after_page_to_its_end() {
    let directory = scratch("paged");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, false).unwrap();
    let open = markets_of(&set, "open");
    let settled = markets_of(&set, "settled");
    let paged = open
        .paged
        .clone()
        .expect("Kalshi's markets are paged by a cursor");
    let mut carried = Carried::default();
    carried.want(vec![public(&open), public(&settled)]);
    let mut reading = Reading::of(&directory, &catalog);
    let http = first_to("external-api.kalshi.com:443");
    carrying(&receipt, &clock, None, &[(MARKETS_CHANNEL, &http)]);
    reading.read_on(&receipt, &mut carried);

    let first = ask_the_next(
        &receipt,
        &clock,
        &mut carried,
        &mut reading,
        &http,
        LAST,
        ("200 OK", &a_page("c1")),
    );
    assert!(
        first == open,
        "the open markets' first page is asked first, as it was owed first"
    );
    let second = ask_the_next(
        &receipt,
        &clock,
        &mut carried,
        &mut reading,
        &http,
        LAST + 1,
        ("200 OK", &a_page("s1")),
    );
    assert!(second == settled, "then the settled markets' first page");
    let third = ask_the_next(
        &receipt,
        &clock,
        &mut carried,
        &mut reading,
        &http,
        LAST + 2,
        ("200 OK", &a_page("")),
    );
    assert_eq!(
        cursor_of(&third).as_deref(),
        Some("c1"),
        "then the open markets' next page, asking the cursor their first page returned"
    );
    let view = reading.fold.view();
    let page = view
        .pages()
        .last()
        .expect("the view holds the list's pages");
    assert!(
        page.ended,
        "the list ends where the returned cursor is empty"
    );
    assert!(
        matches!(
            view.coverage(paged.reply, &page.selection),
            Opt::Some { .. }
        ),
        "the view holds the open list whole"
    );
    let fourth = ask_the_next(
        &receipt,
        &clock,
        &mut carried,
        &mut reading,
        &http,
        LAST + 3,
        ("200 OK", &a_page("")),
    );
    assert_eq!(
        cursor_of(&fourth).as_deref(),
        Some("s1"),
        "and the settled markets' next page: every list is read whole"
    );
    assert!(
        carried.owed().is_empty(),
        "no page past either list's end is asked"
    );

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// A request of a page whose answer gives no page is owed again at once: Kalshi answers the request
/// of the open markets' second page with 429, which states no wait; the request is owed again at
/// once (what a venue's budget makes it wait for is the custodian's to hold). Asked again and
/// answered with its page, it is carried, and the list is whole.
#[test]
fn a_request_of_a_page_answered_without_its_page_is_owed_again_at_once() {
    let directory = scratch("lapse");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, false).unwrap();
    let open = markets_of(&set, "open");
    let mut carried = Carried::default();
    carried.want(vec![public(&open)]);
    let mut reading = Reading::of(&directory, &catalog);
    let http = first_to("external-api.kalshi.com:443");
    carrying(&receipt, &clock, None, &[(MARKETS_CHANNEL, &http)]);
    reading.read_on(&receipt, &mut carried);
    ask_the_next(
        &receipt,
        &clock,
        &mut carried,
        &mut reading,
        &http,
        LAST,
        ("200 OK", &a_page("c1")),
    );

    // Asked, and answered with 429: no page is filed, and the request is owed again at once.
    let owed = carried.owed();
    assert_eq!(owed.len(), 1);
    let asked = instruct(&receipt, &clock, &mut carried, &owed[0], LAST + 1);
    an_exchange(
        &receipt,
        &clock,
        MARKETS_CHANNEL,
        &target_of(&owed[0].wanted.act),
        "429 Too Many Requests",
        b"{\"error\":{\"code\":\"too_many_requests\",\"message\":\"too many requests\"}}",
        |stream| attempted(&receipt, &clock, &asked, stream),
    );
    reading.read_on(&receipt, &mut carried);
    match reading.fold.view().outcome(&statement::identity(&asked)) {
        Opt::Some {
            value:
                Outcome::Lapsed {
                    lapse: Lapse::Answered { answered },
                },
        } => {
            assert!(answered.status == Mag::from_u64(429));
            assert!(
                answered.wait == Wait::Unstated,
                "Kalshi's 429 states no Retry-After"
            );
        }
        Opt::Some { .. } | Opt::None => {
            panic!("the view says the 429 answered the request without its page")
        }
    }
    let again = carried.owed();
    assert_eq!(again.len(), 1);
    assert_eq!(
        cursor_of(&again[0].wanted.act).as_deref(),
        Some("c1"),
        "the request whose answer gave no page is owed again at once"
    );

    // Asked again, and answered with its page: carried, and the list is whole.
    let asked = instruct(&receipt, &clock, &mut carried, &again[0], LAST + 2);
    an_exchange(
        &receipt,
        &clock,
        MARKETS_CHANNEL,
        &target_of(&again[0].wanted.act),
        "200 OK",
        &a_page(""),
        |stream| attempted(&receipt, &clock, &asked, stream),
    );
    reading.read_on(&receipt, &mut carried);
    assert!(
        matches!(
            reading.fold.view().outcome(&statement::identity(&asked)),
            Opt::Some {
                value: Outcome::Obtained { .. }
            }
        ),
        "the view says the answer gave the page the request asked"
    );
    assert!(
        carried.owed().is_empty(),
        "a request answered with its page is carried"
    );
    let view = reading.fold.view();
    let page = view
        .pages()
        .last()
        .expect("the view holds the list's pages");
    let paged = open.paged.clone().expect("paged");
    assert!(
        matches!(
            view.coverage(paged.reply, &page.selection),
            Opt::Some { .. }
        ),
        "the list is whole"
    );

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// A request whose answer refuses it as the client's error is refused in the view, and its list
/// starts over: Kalshi answers the open markets' second page with 400, which is about the request,
/// not about anything the venue changed; the list's first page is owed again at once.
#[test]
fn a_request_of_a_page_refused_starts_its_list_over() {
    let directory = scratch("refused");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, false).unwrap();
    let open = markets_of(&set, "open");
    let mut carried = Carried::default();
    carried.want(vec![public(&open)]);
    let mut reading = Reading::of(&directory, &catalog);
    let http = first_to("external-api.kalshi.com:443");
    carrying(&receipt, &clock, None, &[(MARKETS_CHANNEL, &http)]);
    reading.read_on(&receipt, &mut carried);
    ask_the_next(
        &receipt,
        &clock,
        &mut carried,
        &mut reading,
        &http,
        LAST,
        ("200 OK", &a_page("c1")),
    );
    let owed = carried.owed();
    assert_eq!(owed.len(), 1);
    let asked = instruct(&receipt, &clock, &mut carried, &owed[0], LAST + 1);
    an_exchange(
        &receipt,
        &clock,
        MARKETS_CHANNEL,
        &target_of(&owed[0].wanted.act),
        "400 Bad Request",
        b"{\"error\":{\"code\":\"bad_request\",\"message\":\"bad request\"}}",
        |stream| attempted(&receipt, &clock, &asked, stream),
    );
    reading.read_on(&receipt, &mut carried);
    match reading.fold.view().outcome(&statement::identity(&asked)) {
        Opt::Some {
            value: Outcome::Refused { status, .. },
        } => assert!(status == Mag::from_u64(400)),
        Opt::Some { .. } | Opt::None => panic!("the view says the 400 refused the request"),
    }
    let again = carried.owed();
    assert_eq!(again.len(), 1);
    assert!(
        again[0].wanted.act == open,
        "the list's first page is owed again at once"
    );

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// The channel Kalshi's events are read on, the row of its book subscription, and the channel it
/// is asked on.
const EVENTS_CHANNEL: &str = "external-api.kalshi.com/trade-api/v2/events";
const BOOKS: &str = "kalshi.ws_v2.command.subscribe.orderbook_delta";
const SOCKET: &str = "kalshi/trade-api/ws/v2";

/// A capture of Kalshi's API, as the catalog's tests keep it.
fn fixture(name: &str) -> serde_json::Value {
    let path = format!(
        "{}/../../rows/evidence/fixtures/kalshi/catalog/{name}",
        env!("CARGO_MANIFEST_DIR")
    );
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

/// The markets a subscribe's frame names, and whether it asks the yes scale.
fn subscribed(act: &Act) -> (Vec<Vec<u8>>, bool) {
    let Node::Object { members } = &act.frame else {
        panic!("a command is an object");
    };
    let params = members
        .iter()
        .find(|member| member.key.bytes() == b"params")
        .expect("a subscribe has params");
    let Node::Object { members: params } = &params.value else {
        panic!("params are an object");
    };
    let named = |key: &[u8]| {
        params
            .iter()
            .find(|member| member.key.bytes() == key)
            .map(|member| &member.value)
    };
    let Some(Node::Array { items }) = named(b"market_tickers") else {
        panic!("the subscription names its markets");
    };
    let tickers = items
        .iter()
        .map(|item| match item {
            Node::Text { bytes } => bytes.bytes().to_vec(),
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("a ticker is text"),
        })
        .collect();
    (
        tickers,
        matches!(named(b"use_yes_price"), Some(Node::Flag { value: true })),
    )
}

/// A row whose frame waits on names is asked with the names the records give: Kalshi's book
/// subscription, whose markets its meaning reads as keys of "kalshi market", waits for names in
/// that registry; a page of Kalshi's open events names three markets in two events, and the
/// subscription is asked, on the yes scale, naming all three in one act (a list asked together),
/// owed on the socket's connection. The batch after it waits for the venue's answer to this one.
#[test]
fn the_names_a_page_gives_fill_the_rows_that_wait_on_them() {
    let directory = scratch("fill");
    let catalog = catalog();
    let read = recording::Catalog::of(&catalog).unwrap();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, true).unwrap();
    let books = set
        .waiting
        .iter()
        .find(|waiting| waiting.row == BOOKS)
        .expect("the book subscription waits on names");
    assert_eq!(
        books.registries.iter().cloned().collect::<Vec<String>>(),
        vec!["kalshi market".to_owned()],
        "on names of Kalshi's markets"
    );
    let mut carried = Carried::default();
    carried.waits(KALSHI, Some(KEY), set.waiting.clone());
    let mut reading = Reading::of(&directory, &catalog);
    let socket = first_to("external-api-ws.kalshi.com:443");
    carrying(&receipt, &clock, Some(KEY), &[(SOCKET, &socket)]);

    let events = fixture("rest_events_list.json");
    let market = fixture("rest_market_binary_strike.json")["payload"]["markets"][0].clone();
    let listed = |ticker: &str, event: &str| {
        let mut one = market.clone();
        one["ticker"] = serde_json::json!(ticker);
        one["event_ticker"] = serde_json::json!(event);
        one
    };
    let mut page = events["payload"].clone();
    page["events"][0]["markets"] = serde_json::json!([listed("ONE-A", "ONE")]);
    page["events"][1]["markets"] =
        serde_json::json!([listed("TWO-A", "TWO"), listed("TWO-B", "TWO")]);
    page["cursor"] = serde_json::json!("");
    an_exchange(
        &receipt,
        &clock,
        EVENTS_CHANNEL,
        "/trade-api/v2/events?limit=200&status=open&with_nested_markets=true",
        "200 OK",
        &serde_json::to_vec(&page).unwrap(),
        |_| {},
    );
    reading.read_on(&receipt, &mut carried);
    let said = carried.fill(&read).unwrap();
    assert!(
        said.iter()
            .any(|filled| filled.row == BOOKS && filled.names == 3),
        "the book subscription is asked with three names: {said:?}"
    );
    let owed: Vec<Owed> = carried
        .owed()
        .into_iter()
        .filter(|owed| owed.wanted.act.row == BOOKS)
        .collect();
    assert_eq!(owed.len(), 1, "in one act, on the socket's connection");
    assert_eq!(owed[0].connection, socket);
    let (tickers, yes) = subscribed(&owed[0].wanted.act);
    assert_eq!(
        tickers,
        vec![b"ONE-A".to_vec(), b"TWO-A".to_vec(), b"TWO-B".to_vec()],
        "every market the page names, in the order the records gave them"
    );
    assert!(yes, "on the yes scale");

    // A page naming another market: the next batch waits for Kalshi's answer to this one.
    page["events"][0]["markets"] = serde_json::json!([listed("THREE-A", "THREE")]);
    page["events"][1]["markets"] = serde_json::json!([]);
    an_exchange(
        &receipt,
        &clock,
        EVENTS_CHANNEL,
        "/trade-api/v2/events?limit=200&status=closed&with_nested_markets=true",
        "200 OK",
        &serde_json::to_vec(&page).unwrap(),
        |_| {},
    );
    reading.read_on(&receipt, &mut carried);
    let said = carried.fill(&read).unwrap();
    assert!(
        said.iter().all(|filled| filled.row != BOOKS),
        "the batch after it waits for the venue's answer: {said:?}"
    );

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}
