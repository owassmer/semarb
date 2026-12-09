//! What the custodian's live run carries of the desk's recording set, read from the run's own
//! records as the desk reads them, on the connections the run states it opens: owed until an
//! instruction of it is admitted; carried while it awaits its tie and its use; an exchange carried
//! for the rest of the run once its write went whole on one connection; a subscription carried on
//! each connection while the stream it went on there is open, and owed again there once that
//! stream ends, after a wait that doubles with each lapse in a row.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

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

/// The run's first connection to a server, by the host and port it connects to.
fn first_to(server: &str) -> Connection {
    Connection {
        server: server.to_owned(),
        ordinal: 0,
    }
}

/// An act owed on a connection.
fn owed_on(act: &Act, connection: &Connection) -> Owed {
    Owed {
        wanted: wanted(act),
        connection: connection.clone(),
    }
}

/// The desk's instruction of an act of the set under the test's key, on a connection, to be
/// committed by reading `last` of the test's clock. Distinct deadlines make distinct instructions
/// of one act.
fn instruction(act: &Act, connection: &Connection, last: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(KALSHI),
            channel: text(&act.channel),
            credential: Opt::Some { value: text(KEY) },
            connection: Via {
                server: text(&connection.server),
                ordinal: Mag::from_u64(connection.ordinal),
            },
            frame: act.frame.clone(),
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

/// The custodian's statements of what its run carries: Kalshi under the test's key, and each of
/// these connections to these channels.
fn carrying(receipt: &Receipt, clock: &Clock, connections: &[(&str, &Connection)]) {
    receipt
        .state(SENDS_ON, sink::holding(KALSHI, Some(KEY)), clock())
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
/// what the run carries, at the instant `now`.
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

    fn read_on(&mut self, receipt: &Receipt, carried: &mut Carried, now: Instant) {
        receipt.sync().unwrap();
        loop {
            match self.reader.next_delivered().unwrap() {
                Delivery::Record(delivered) => {
                    let took = self.fold.take(&delivered).unwrap();
                    carried.took(&delivered.record.what, &took, self.fold.view(), now);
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

/// The acts owed, each by its row and the connection it is owed on.
fn owed_now(carried: &Carried, now: Instant) -> Vec<(String, Connection)> {
    carried
        .owed(now)
        .into_iter()
        .map(|owed| (owed.wanted.act.row.clone(), owed.connection))
        .collect()
}

/// Nothing is owed before the run states a connection of an act's channel. Then the subscription
/// is owed on each of the two connections the run opens to its socket, and the exchange on one of
/// the two it opens for its read, the first it stated. Each is carried from its instruction: while
/// it awaits its tie and its use, then the exchange for good once its write went whole, and the
/// subscription on each connection while that connection's stream is open. One socket's stream
/// ends, and the subscription is owed again on that connection alone, after a second, its first
/// lapse; instructed again there and withheld, it lapses again and waits two seconds. The exchange
/// is never owed again, on either connection.
#[test]
fn a_run_carries_an_exchange_once_asked_and_a_subscription_on_each_connection_while_its_stream_is_open(
) {
    let directory = scratch("carried");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let (subscription, exchange) = a_subscription_and_an_exchange(&catalog);
    let mut carried = Carried::default();
    carried.want(vec![wanted(&subscription), wanted(&exchange)]);
    let start = Instant::now();
    assert!(
        carried.owed(start).is_empty(),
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
        &[
            (&subscription.channel, &socket_a),
            (&subscription.channel, &socket_b),
            (&exchange.channel, &http_c),
            (&exchange.channel, &http_d),
        ],
    );
    reading.read_on(&receipt, &mut carried, start);
    let mut owed = owed_now(&carried, start);
    owed.sort();
    let mut expected = vec![
        (exchange.row.clone(), http_c.clone()),
        (subscription.row.clone(), socket_a.clone()),
        (subscription.row.clone(), socket_b.clone()),
    ];
    expected.sort();
    assert_eq!(
        owed, expected,
        "the subscription on each connection, the exchange on the first"
    );

    let subscribe_a = instruction(&subscription, &socket_a, LAST);
    let subscribe_b = instruction(&subscription, &socket_b, LAST);
    let read = instruction(&exchange, &http_c, LAST);
    for (bytes, act, connection) in [
        (&subscribe_a, &subscription, &socket_a),
        (&subscribe_b, &subscription, &socket_b),
        (&read, &exchange, &http_c),
    ] {
        receipt.state(INSTRUCTS_ON, bytes.clone(), clock()).unwrap();
        carried.instructed(statement::identity(bytes), &owed_on(act, connection));
    }
    assert!(
        carried.owed(start).is_empty(),
        "an act instructed is carried"
    );
    reading.read_on(&receipt, &mut carried, start);
    assert!(carried.owed(start).is_empty(), "an act admitted is carried");

    for bytes in [&subscribe_a, &subscribe_b, &read] {
        receipt
            .state(
                SENDS_ON,
                sink::tie(statement::identity(bytes), Opt::None),
                clock(),
            )
            .unwrap();
    }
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
    reading.read_on(&receipt, &mut carried, start);
    assert!(carried.owed(start).is_empty(), "every write went whole");

    // Socket A's stream ends: the subscription is owed again there alone, after its first lapse's
    // wait.
    stream_a.end(Why::Origin, clock()).unwrap();
    reading.read_on(&receipt, &mut carried, start);
    assert!(
        carried.owed(start).is_empty(),
        "a lapse waits before it is owed"
    );
    assert_eq!(
        owed_now(&carried, start + Duration::from_secs(1)),
        vec![(subscription.row.clone(), socket_a.clone())],
        "only the subscription on the connection whose stream ended is owed"
    );

    // Instructed again there and withheld, it lapses a second time in a row: twice the wait.
    let again = start + Duration::from_secs(1);
    let resubscribe = instruction(&subscription, &socket_a, LAST + 1);
    receipt
        .state(INSTRUCTS_ON, resubscribe.clone(), clock())
        .unwrap();
    carried.instructed(
        statement::identity(&resubscribe),
        &owed_on(&subscription, &socket_a),
    );
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&resubscribe), Opt::None),
            clock(),
        )
        .unwrap();
    withheld(&receipt, &clock, &resubscribe);
    reading.read_on(&receipt, &mut carried, again);
    assert!(carried.owed(again + Duration::from_secs(1)).is_empty());
    assert_eq!(
        owed_now(&carried, again + Duration::from_secs(2)),
        vec![(subscription.row.clone(), socket_a.clone())]
    );

    stream_b.end(Why::Desk, clock()).unwrap();
    connection.end(Why::Desk, clock()).unwrap();
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// An exchange is asked on one connection: the first the run stated, while it has lapsed on none.
/// Withheld there, it is owed next on the other connection, the one it has lapsed on least, so a
/// read the run cannot carry on one connection is asked on another; and once its write went whole
/// there, it is owed on neither.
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
        &[(&exchange.channel, &http_c), (&exchange.channel, &http_d)],
    );
    let start = Instant::now();
    reading.read_on(&receipt, &mut carried, start);
    assert_eq!(
        owed_now(&carried, start),
        vec![(exchange.row.clone(), http_c.clone())]
    );

    let on_c = instruction(&exchange, &http_c, LAST);
    receipt.state(INSTRUCTS_ON, on_c.clone(), clock()).unwrap();
    carried.instructed(statement::identity(&on_c), &owed_on(&exchange, &http_c));
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&on_c), Opt::None),
            clock(),
        )
        .unwrap();
    withheld(&receipt, &clock, &on_c);
    reading.read_on(&receipt, &mut carried, start);
    assert_eq!(
        owed_now(&carried, start + Duration::from_secs(1)),
        vec![(exchange.row.clone(), http_d.clone())],
        "a read withheld on one connection is asked on the other"
    );

    let on_d = instruction(&exchange, &http_d, LAST + 1);
    receipt.state(INSTRUCTS_ON, on_d.clone(), clock()).unwrap();
    carried.instructed(statement::identity(&on_d), &owed_on(&exchange, &http_d));
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&on_d), Opt::None),
            clock(),
        )
        .unwrap();
    let stream = receipt
        .open(KALSHI, &exchange.channel, http1::TRANSPORT, "d", clock())
        .unwrap();
    attempted(&receipt, &clock, &on_d, stream.name());
    let later = start + Duration::from_secs(1);
    reading.read_on(&receipt, &mut carried, later);
    assert!(
        carried.owed(later + Duration::from_secs(600)).is_empty(),
        "an exchange answered on one connection is owed on neither"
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

/// One page of Kalshi's markets, on a stream of its own: the request of this target, answered
/// with no markets and this cursor.
fn a_page(receipt: &Receipt, clock: &Clock, target: &str, cursor: &str) {
    let body = format!("{{\"markets\":[],\"cursor\":\"{cursor}\"}}");
    an_exchange(
        receipt,
        clock,
        MARKETS_CHANNEL,
        target,
        "200 OK",
        body.as_bytes(),
        |_| {},
    );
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

/// The target of an act of Kalshi's markets: its query in the order its frame holds it, with a
/// cursor after it where one is given.
fn target_of(act: &Act, cursor: Option<&str>) -> String {
    let mut query: Vec<String> = query_of(act)
        .into_iter()
        .map(|(key, value)| format!("{key}={value}"))
        .collect();
    if let Some(cursor) = cursor {
        query.push(format!("cursor={cursor}"));
    }
    format!("/trade-api/v2/markets?{}", query.join("&"))
}

/// The queries of the acts owed now.
fn asking(carried: &Carried, now: Instant) -> Vec<Vec<(String, String)>> {
    carried
        .owed(now)
        .iter()
        .map(|owed| query_of(&owed.wanted.act))
        .collect()
}

/// A list the desk reads whole is asked page after page: Kalshi's open markets that are no
/// combination, whose first page returns a cursor, make the next request of the same selection
/// with that cursor, owed on the connection the run states for the list's channel. The next page,
/// returning an empty cursor, ends the list: the view holds it whole, and no page past it is
/// asked. A list the desk does not read whole, the settled markets, is read to its first page
/// alone.
#[test]
fn a_list_the_desk_reads_whole_is_asked_page_after_page_to_its_end() {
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
    let public = |act: &Act| Wanted {
        origin: KALSHI.to_owned(),
        credential: None,
        act: act.clone(),
    };
    let mut carried = Carried::default();
    carried.want(vec![public(&open), public(&settled)]);
    let mut reading = Reading::of(&directory, &catalog);
    let http = first_to("external-api.kalshi.com:443");
    receipt
        .state(SENDS_ON, sink::holding(KALSHI, None), clock())
        .unwrap();
    receipt
        .state(
            SENDS_ON,
            sink::opening(KALSHI, MARKETS_CHANNEL, &http.server, http.ordinal),
            clock(),
        )
        .unwrap();
    let start = Instant::now();
    reading.read_on(&receipt, &mut carried, start);

    // Each list's first page, each returning a cursor.
    a_page(&receipt, &clock, &target_of(&open, None), "c1");
    a_page(&receipt, &clock, &target_of(&settled, None), "s1");
    reading.read_on(&receipt, &mut carried, start);
    let mut next = query_of(&open);
    next.push(("cursor".to_owned(), "c1".to_owned()));
    let owed_next: Vec<Owed> = carried
        .owed(start)
        .into_iter()
        .filter(|owed| query_of(&owed.wanted.act) == next)
        .collect();
    assert_eq!(
        owed_next.len(),
        1,
        "the open markets' next page is owed, asking the cursor their first page returned"
    );
    assert_eq!(
        owed_next[0].connection, http,
        "on the connection the run states for the list's channel"
    );
    assert!(
        asking(&carried, start)
            .iter()
            .all(|query| !query.contains(&("cursor".to_owned(), "s1".to_owned()))),
        "the settled markets are read to their first page alone"
    );

    // The next page, returning an empty cursor, ends the list.
    a_page(&receipt, &clock, &target_of(&open, Some("c1")), "");
    reading.read_on(&receipt, &mut carried, start);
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
        "the view holds the list whole"
    );
    assert!(
        matches!(view.going_on(paged.reply, &page.selection), Opt::None),
        "the list goes on from no cursor"
    );
    assert!(
        asking(&carried, start).iter().all(|query| query
            .iter()
            .all(|(key, value)| key != "cursor" || value == "c1")),
        "no page past the end is asked"
    );

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// The desk's instruction of a public act, under no key, on a connection, to be committed by
/// reading `last` of the test's clock.
fn public_instruction(act: &Act, connection: &Connection, last: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(KALSHI),
            channel: text(&act.channel),
            credential: Opt::None,
            connection: Via {
                server: text(&connection.server),
                ordinal: Mag::from_u64(connection.ordinal),
            },
            frame: act.frame.clone(),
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

/// A request of a page whose reply files no page lapses: Kalshi answers the request of the open
/// markets' second page with 429, and the request is owed again after a second. Asked again and
/// answered with its page, it is carried, and the list is whole.
#[test]
fn a_request_of_a_page_answered_without_its_page_is_asked_again() {
    let directory = scratch("lapse");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, false).unwrap();
    let open = markets_of(&set, "open");
    let mut carried = Carried::default();
    carried.want(vec![Wanted {
        origin: KALSHI.to_owned(),
        credential: None,
        act: open.clone(),
    }]);
    let mut reading = Reading::of(&directory, &catalog);
    let http = first_to("external-api.kalshi.com:443");
    receipt
        .state(SENDS_ON, sink::holding(KALSHI, None), clock())
        .unwrap();
    receipt
        .state(
            SENDS_ON,
            sink::opening(KALSHI, MARKETS_CHANNEL, &http.server, http.ordinal),
            clock(),
        )
        .unwrap();
    a_page(&receipt, &clock, &target_of(&open, None), "c1");
    let start = Instant::now();
    reading.read_on(&receipt, &mut carried, start);
    let mut second = query_of(&open);
    second.push(("cursor".to_owned(), "c1".to_owned()));
    let next = carried
        .owed(start)
        .into_iter()
        .find(|owed| query_of(&owed.wanted.act) == second)
        .expect("the second page is owed");

    // Asked, and answered with 429: no page is filed, and the request lapses.
    let asked = public_instruction(&next.wanted.act, &http, LAST);
    receipt.state(INSTRUCTS_ON, asked.clone(), clock()).unwrap();
    carried.instructed(statement::identity(&asked), &next);
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&asked), Opt::None),
            clock(),
        )
        .unwrap();
    an_exchange(
        &receipt,
        &clock,
        MARKETS_CHANNEL,
        &target_of(&open, Some("c1")),
        "429 Too Many Requests",
        b"{\"error\":{\"code\":\"too_many_requests\",\"message\":\"too many requests\"}}",
        |stream| attempted(&receipt, &clock, &asked, stream),
    );
    reading.read_on(&receipt, &mut carried, start);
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
    let owes_second = |carried: &Carried, now: Instant| {
        carried
            .owed(now)
            .iter()
            .any(|owed| query_of(&owed.wanted.act) == second)
    };
    assert!(
        !owes_second(&carried, start),
        "a lapse waits before it is owed again"
    );
    assert!(
        owes_second(&carried, start + Duration::from_secs(1)),
        "the request whose reply filed no page is owed again"
    );

    // Asked again, and answered with its page: carried, and the list is whole.
    let again = start + Duration::from_secs(1);
    let asked = public_instruction(&next.wanted.act, &http, LAST + 1);
    receipt.state(INSTRUCTS_ON, asked.clone(), clock()).unwrap();
    carried.instructed(statement::identity(&asked), &next);
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&asked), Opt::None),
            clock(),
        )
        .unwrap();
    an_exchange(
        &receipt,
        &clock,
        MARKETS_CHANNEL,
        &target_of(&open, Some("c1")),
        "200 OK",
        b"{\"markets\":[],\"cursor\":\"\"}",
        |stream| attempted(&receipt, &clock, &asked, stream),
    );
    reading.read_on(&receipt, &mut carried, again);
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
        !owes_second(&carried, again + Duration::from_secs(600)),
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

/// A request whose reply refuses it as the client's error has that outcome in the view: Kalshi
/// answers the open markets' second page with 400, which is about the request, not about
/// anything the venue changed.
#[test]
fn a_request_answered_with_a_client_error_is_refused() {
    let directory = scratch("refused");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, false).unwrap();
    let open = markets_of(&set, "open");
    let mut carried = Carried::default();
    carried.want(vec![Wanted {
        origin: KALSHI.to_owned(),
        credential: None,
        act: open.clone(),
    }]);
    let mut reading = Reading::of(&directory, &catalog);
    let http = first_to("external-api.kalshi.com:443");
    receipt
        .state(SENDS_ON, sink::holding(KALSHI, None), clock())
        .unwrap();
    receipt
        .state(
            SENDS_ON,
            sink::opening(KALSHI, MARKETS_CHANNEL, &http.server, http.ordinal),
            clock(),
        )
        .unwrap();
    a_page(&receipt, &clock, &target_of(&open, None), "c1");
    let start = Instant::now();
    reading.read_on(&receipt, &mut carried, start);
    let mut second = query_of(&open);
    second.push(("cursor".to_owned(), "c1".to_owned()));
    let next = carried
        .owed(start)
        .into_iter()
        .find(|owed| query_of(&owed.wanted.act) == second)
        .expect("the second page is owed");
    let asked = public_instruction(&next.wanted.act, &http, LAST);
    receipt.state(INSTRUCTS_ON, asked.clone(), clock()).unwrap();
    carried.instructed(statement::identity(&asked), &next);
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&asked), Opt::None),
            clock(),
        )
        .unwrap();
    an_exchange(
        &receipt,
        &clock,
        MARKETS_CHANNEL,
        &target_of(&open, Some("c1")),
        "400 Bad Request",
        b"{\"error\":{\"code\":\"bad_request\",\"message\":\"bad request\"}}",
        |stream| attempted(&receipt, &clock, &asked, stream),
    );
    reading.read_on(&receipt, &mut carried, start);
    match reading.fold.view().outcome(&statement::identity(&asked)) {
        Opt::Some {
            value: Outcome::Refused { status, .. },
        } => assert!(status == Mag::from_u64(400)),
        Opt::Some { .. } | Opt::None => panic!("the view says the 400 refused the request"),
    }

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// The channel Kalshi's events are read on, and the row of its book subscription.
const EVENTS_CHANNEL: &str = "external-api.kalshi.com/trade-api/v2/events";
const BOOKS: &str = "kalshi.ws_v2.command.subscribe.orderbook_delta";

/// A capture of Kalshi's API, as the catalog's tests keep it.
fn fixture(name: &str) -> serde_json::Value {
    let path = format!(
        "{}/../../rows/evidence/fixtures/kalshi/catalog/{name}",
        env!("CARGO_MANIFEST_DIR")
    );
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

/// The books the decision reads are those of every market of every event that lists more than
/// one: from a page of Kalshi's open events, the keeper asks in one batch the books of the two
/// markets of the event that lists two, and not the book of the market of the event that lists
/// one; the batch after it waits for Kalshi's answer. The subscription it asks names those two
/// markets, on the yes scale.
#[test]
fn the_books_asked_are_those_of_every_market_of_an_event_that_lists_more_than_one() {
    let directory = scratch("books");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let mut carried = Carried::default();
    let mut reading = Reading::of(&directory, &catalog);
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
    let start = Instant::now();
    reading.read_on(&receipt, &mut carried, start);
    let batch = carried.books(start).expect("a batch of books is due");
    assert_eq!(
        batch,
        vec![b"TWO-A".to_vec(), b"TWO-B".to_vec()],
        "the markets of the event that lists two, and only those"
    );
    assert!(
        carried.books(start).is_none(),
        "the batch after it waits for Kalshi's answer"
    );

    let tickers: Vec<Node> = batch
        .iter()
        .map(|market| Node::Text {
            bytes: Text::from_bytes(market),
        })
        .collect();
    let asked = recording::of_row_given(
        &catalog,
        KALSHI,
        true,
        BOOKS,
        &[("params.market_tickers", tickers)],
    )
    .unwrap();
    let act = asked
        .acts
        .iter()
        .find(|act| act.channel == "kalshi/trade-api/ws/v2")
        .expect("the book subscription is asked on Kalshi's socket");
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
    let tickers: Vec<&[u8]> = items
        .iter()
        .map(|item| match item {
            Node::Text { bytes } => bytes.bytes(),
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("a ticker is text"),
        })
        .collect();
    assert_eq!(tickers, vec![&b"TWO-A"[..], &b"TWO-B"[..]]);
    assert!(
        matches!(named(b"use_yes_price"), Some(Node::Flag { value: true })),
        "on the yes scale"
    );

    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}
