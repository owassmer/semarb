//! The door and the count, on tapes written as the custodian writes them: a tape with a channel
//! nobody reads refused by name, each channel once; an HTTP exchange read from its parts to its
//! two flows and through the view; the desk's acts read by the kernel's own form, with the names
//! and the clocks the door gives them; the tape's own holds as custody; and every record filed
//! exactly once.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use codec::framing::SetUp;
use codec::rows_description::LoadedCatalog;
use codec::transport::{http1, BodyEnd, Endpoints};
use exact::evidence::{BootClock, Flow};
use exact::instruct::{custody_to, instruction_from, Attempt, Custody as Stated, Returned, Tie};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{writers, Desk, View};
use intake::count::{Against, Count, FlowName, Going, NotCounted};
use intake::door::{Custody, Door, NotOfItsGrammar, Passed, Refused, INSTRUCTS_ON, SENDS_ON};
use intake::statement;
use tape::directory::{Delivery, Reader};
use tape::encoding::Fault;
use tape::receipt::{self, Clock, Held, Settings, HELD};
use tape::record::{Digest, Frame, Run, Stamp, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-intake-{}-{name}", std::process::id()));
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

/// The clock this test's run names, by its host, its boot and the clock's name.
fn the_run_s_clock() -> BootClock {
    BootClock {
        host: Text::from_bytes(b"host"),
        boot: Text::from_bytes(b"boot"),
        clock: Text::from_bytes(b"a test's clock"),
    }
}

fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(20),
        hold_bytes: 64 << 20,
        feeds: 0,
    }
}

const PMUS: &str = "polymarket-us";
const BALANCES: &str = "pmus/v1/account/balances";
const ENDPOINT: &str = "https://api.polymarket.us";

/// The compiled catalog's bytes, as committed.
fn compiled() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/pure.json");
    fs::read(path).unwrap()
}

/// The compiled catalog with what the desk sends on PMUS's balances described as what the origin
/// sends there is: the channel's received description again, as sent, spoken by the desk under
/// the code the catalog's sent flows give it. The compiled catalog describes no act of the desk's
/// yet.
fn with_balances_sent() -> Vec<u8> {
    let mut catalog: serde_json::Value = serde_json::from_slice(&compiled()).unwrap();
    let channels = catalog["channels"].as_array_mut().unwrap();
    let received = channels
        .iter()
        .find(|channel| {
            channel["flow"]["kind"] == "received"
                && channel["flow"]["origin"] == PMUS
                && channel["flow"]["channel"] == BALANCES
        })
        .unwrap()
        .clone();
    let mut sent = received;
    sent["flow"]["kind"] = serde_json::Value::from("sent");
    sent["party"]["code"] = serde_json::Value::from("desk");
    channels.push(sent);
    serde_json::to_vec(&catalog).unwrap()
}

fn catalog(bytes: &[u8]) -> LoadedCatalog {
    LoadedCatalog::from_json_bytes(bytes).unwrap()
}

/// The view of the empty prefix under a catalog's descriptions, with no writer stated.
fn view(bytes: &[u8]) -> View {
    View::under(
        catalog(bytes).into_descriptions(),
        writers(Vec::new()).unwrap(),
    )
}

/// The view of the empty prefix of a desk whose channels are the door's.
fn desk_view(bytes: &[u8]) -> View {
    let desk = Desk {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(
        catalog(bytes).into_descriptions(),
        writers(Vec::new()).unwrap(),
        desk,
    )
    .unwrap()
}

/// PMUS's reply of its balances as archived: the bytes of the fixture's payload.
fn archived_balances() -> Vec<u8> {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/evidence/fixtures/polymarket-us/account/rest_account_balances.json"
    );
    let wrapper: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    serde_json::to_vec(&wrapper["payload"]).unwrap()
}

fn frame(kind: u8, bytes: &[u8]) -> Frame {
    Frame {
        kind,
        bytes: bytes.to_vec(),
    }
}

/// What the door passes of each record of a tape, read from its first.
fn passed(directory: &Path, catalog: LoadedCatalog) -> Vec<Result<Passed, Refused>> {
    let mut door = Door::new(catalog);
    let mut reader = Reader::open(directory);
    let mut out = Vec::new();
    loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(delivered) => out.push(door.take(&delivered)),
            Delivery::Marked { .. } => {}
            Delivery::End(_) => return out,
        }
    }
}

/// A tape with a channel nobody reads is not counted. Its set-up is refused, naming each such
/// channel once, however many streams of it the tape holds and whatever is on them. Here the
/// compiled catalog, which describes what origins send and no act of the desk's, so two streams
/// on PMUS's balances are one refusal of its sent flow; a channel the catalog does not hold; a
/// transport that is none of the codec's; and a statement on a channel that is neither the
/// desk's, the custodian's nor the tape's own.
#[test]
fn a_tape_with_a_channel_nobody_reads_is_refused_naming_each_channel_once() {
    let directory = scratch("refused");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let first = receipt
        .open(PMUS, BALANCES, http1::TRANSPORT, ENDPOINT, clock())
        .unwrap();
    let second = receipt
        .open(PMUS, BALANCES, http1::TRANSPORT, ENDPOINT, clock())
        .unwrap();
    let unknown = receipt
        .open(PMUS, "no such channel", http1::TRANSPORT, ENDPOINT, clock())
        .unwrap();
    let pigeon = receipt
        .open(PMUS, BALANCES, "carrier pigeon", "a loft", clock())
        .unwrap();
    let request = b"GET /v1/account/balances HTTP/1.1\r\n\r\n";
    first
        .sent(frame(http1::REQUEST_PART, request), clock())
        .unwrap();
    second
        .sent(frame(http1::REQUEST_PART, request), clock())
        .unwrap();
    receipt
        .state("elsewhere", b"anything".to_vec(), clock())
        .unwrap();
    let (first_name, unknown_name, pigeon_name) = (first.name(), unknown.name(), pigeon.name());
    for stream in [first, second, unknown, pigeon] {
        stream.end(Why::Desk, clock()).unwrap();
    }
    tape.close().unwrap();
    let compiled = compiled();
    let refused = match Count::of(&directory, catalog(&compiled), view(&compiled)) {
        Err(NotCounted::SetUp(refused)) => refused,
        Err(NotCounted::Tape(error)) => panic!("the tape could not be read: {error}"),
        Ok(_) => panic!("a tape with channels nobody reads was counted"),
    };
    assert_eq!(
        refused,
        [
            Refused::Stream {
                stream: first_name,
                set_up: SetUp::Sent {
                    origin: PMUS.to_owned(),
                    channel: BALANCES.to_owned()
                }
            },
            Refused::Stream {
                stream: unknown_name,
                set_up: SetUp::Received {
                    origin: PMUS.to_owned(),
                    channel: "no such channel".to_owned()
                }
            },
            Refused::Stream {
                stream: pigeon_name,
                set_up: SetUp::Transport {
                    transport: "carrier pigeon".to_owned()
                }
            },
            Refused::Statement {
                channel: "elsewhere".to_owned()
            },
        ]
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// An HTTP exchange is read from its parts: the request the desk sent is whole at its end, and
/// the response that answers it completes the exchange. Each reaches the view as a frame of its
/// own flow, a tree its codec read, and the response is read against a row: its channel's
/// telling reaches the row from the response's status. Every record is filed once. The reply is
/// PMUS's own, of its balances, as archived. (The request is told by the received channel's
/// telling here, which reads a status a request has not; the request side's own rows are
/// compiled from the publishers' documents.)
#[test]
fn an_exchange_reaches_the_view_as_its_two_flows_and_every_record_is_filed_once() {
    let directory = scratch("exchange");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let stream = receipt
        .open(PMUS, BALANCES, http1::TRANSPORT, ENDPOINT, clock())
        .unwrap();
    let addresses = Endpoints {
        local: "10.0.0.2:50000".to_owned(),
        peer: "104.18.0.1:443".to_owned(),
    };
    stream
        .received(frame(http1::ADDRESSES, &addresses.encode()), clock())
        .unwrap();
    let request = b"GET /v1/account/balances HTTP/1.1\r\nHost: api.polymarket.us\r\n\r\n";
    stream
        .sent(frame(http1::REQUEST_PART, request), clock())
        .unwrap();
    stream
        .sent(frame(http1::REQUEST_END, b""), clock())
        .unwrap();
    let body = archived_balances();
    let head = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
        body.len()
    );
    stream
        .received(frame(http1::RESPONSE_HEAD_PART, head.as_bytes()), clock())
        .unwrap();
    stream
        .received(frame(http1::RESPONSE_HEAD_END, b""), clock())
        .unwrap();
    let (front, back) = body.split_at(body.len() / 2);
    for part in [front, back] {
        stream
            .received(frame(http1::BODY_PART, part), clock())
            .unwrap();
    }
    let length = u64::try_from(body.len()).unwrap();
    let end = BodyEnd::StatedLength(length).encode();
    stream
        .received(frame(http1::BODY_END, &end), clock())
        .unwrap();
    stream.end(Why::Origin, clock()).unwrap();
    tape.close().unwrap();
    let with_sent = with_balances_sent();
    let count = Count::of(&directory, catalog(&with_sent), view(&with_sent)).unwrap();
    // The writer's beginning, the opening, eight frames, the end and the writer's stop.
    assert_eq!(count.records, 12);
    assert_eq!(count.filed(), count.records);
    let flow = |going| FlowName {
        going,
        origin: PMUS.to_owned(),
        channel: BALANCES.to_owned(),
    };
    for going in [Going::Sent, Going::Received] {
        let of = &count.flows[&flow(going)];
        assert_eq!(of.frames, 1, "{going:?}");
        assert!(
            !of.owed.contains_key(&Against::Codec),
            "{going:?}: {:?}",
            of.owed
        );
    }
    let response = &count.flows[&flow(Going::Received)];
    assert!(
        response
            .owed
            .keys()
            .all(|against| matches!(against, Against::Row(_))),
        "{:?}",
        response.owed
    );
    // The request's one part; the response's head, its head's end and two parts of its body.
    assert_eq!(count.parts[&flow(Going::Sent)], 1);
    assert_eq!(count.parts[&flow(Going::Received)], 4);
    let addressed = &count.transport[&(
        http1::TRANSPORT.to_owned(),
        Going::Received,
        http1::ADDRESSES,
    )];
    assert_eq!((addressed.frames, addressed.not_of_its_form), (1, 0));
    let custody = &count.custody;
    assert_eq!(
        (
            custody.began,
            custody.opened,
            custody.ended.origin,
            custody.stopped
        ),
        (1, 1, 1, 1)
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// A statement on the desk's channel or the custodian's is read by the kernel's own form, on its
/// writer's clock: bytes of that form arrive as a tree, and bytes that are not arrive as a frame
/// not of its grammar, with the fault. An instruction is called by the SHA-256 of its bytes,
/// which the door gives beside it. So the desk's instruction to fetch, by a deadline on the clock
/// its record is read on, is admitted; the custodian's tie of it under that name makes it
/// eligible; and its attempt, judged at a reading within the deadline, is the use the right
/// permits. A statement on the desk's channel that is no instruction is owed against the
/// kernel's form. The tape's own statement of a hold is custody, with how long the hand-over
/// waited.
#[test]
fn the_desk_s_acts_pass_the_door_with_their_names_and_their_clocks() {
    let directory = scratch("statements");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    // The first instruction: a fetch that costs at most 0 USD, resting on the law of work that
    // costs nothing, to be committed by reading 1,000,000,000,000 of the run's clock. In the
    // kernel's form of an instruction, written as the tree it is.
    let number = |digits: &str| Node::Number {
        bytes: Text::from_bytes(digits.as_bytes()),
    };
    let text = |written: &str| Node::Text {
        bytes: Text::from_bytes(written.as_bytes()),
    };
    let array = |items: Vec<Node>| Node::Array { items };
    let fetch = array(vec![
        array(vec![number("0")]),
        array(vec![
            number("4"),
            number("0"),
            array(vec![text("iso4217"), text("USD")]),
            array(vec![number("0"), number("1")]),
        ]),
        array(vec![number("0")]),
        array(vec![
            array(vec![text("host"), text("boot"), text("a test's clock")]),
            number("1000000000000"),
        ]),
    ]);
    assert!(instruction_from(&fetch).is_some_and(|read| read.deadline.clock == the_run_s_clock()));
    let instruction = statement::bytes_of(&fetch);
    let identity = statement::identity(&instruction);
    receipt.state(INSTRUCTS_ON, instruction, clock()).unwrap();
    let tie = Stated::Tie {
        tie: Tie {
            instruction: identity.clone(),
            key: Opt::None,
        },
    };
    receipt
        .state(SENDS_ON, statement::bytes_of(&custody_to(&tie)), clock())
        .unwrap();
    let attempt = Stated::Attempt {
        attempt: Attempt {
            instruction: identity,
            stream: Mag::from_u64(1),
            before: Mag::from_u64(5_010_000),
            returned: Returned::Whole {
                after: Mag::from_u64(5_011_000),
            },
        },
    };
    receipt
        .state(SENDS_ON, statement::bytes_of(&custody_to(&attempt)), clock())
        .unwrap();
    let no_instruction = Node::Object {
        members: vec![Member {
            key: Text::from_bytes(b"act"),
            value: Node::Text {
                bytes: Text::from_bytes(b"fetch"),
            },
        }],
    };
    receipt
        .state(INSTRUCTS_ON, statement::bytes_of(&no_instruction), clock())
        .unwrap();
    // A tag that is none of the form's six.
    receipt.state(SENDS_ON, vec![6], clock()).unwrap();
    // The wall clock was set back during the wait; the monotonic clock went on 250 ns.
    let held = Held {
        from: Stamp {
            wall_ns: 10,
            monotonic_ns: 100,
        },
        to: Stamp {
            wall_ns: 5,
            monotonic_ns: 350,
        },
    };
    receipt.state(HELD, held.bytes(), clock()).unwrap();
    tape.close().unwrap();

    let passed = passed(&directory, catalog(&compiled()));
    assert_eq!(passed.len(), 8);
    assert!(matches!(passed[0], Ok(Passed::Custody(Custody::Began))));
    for (at, channel) in [
        (1, INSTRUCTS_ON),
        (2, SENDS_ON),
        (3, SENDS_ON),
        (4, INSTRUCTS_ON),
    ] {
        match &passed[at] {
            Ok(Passed::Arrived {
                arrived,
                not_of_its_grammar: None,
            }) => {
                assert!(matches!(
                    arrived.flow(),
                    Flow::Stated { channel: of } if of.is(channel.as_bytes())
                ));
                assert!(*arrived.clock() == the_run_s_clock());
            }
            Ok(_) | Err(_) => panic!("statement {at} arrives as its tree"),
        }
    }
    match &passed[5] {
        Ok(Passed::Arrived {
            arrived,
            not_of_its_grammar: Some(NotOfItsGrammar::Statement(Fault::Tag(6))),
        }) => {
            assert!(matches!(
                arrived.flow(),
                Flow::Stated { channel } if channel.is(SENDS_ON.as_bytes())
            ));
        }
        Ok(_) | Err(_) => panic!("bytes of no statement arrive as a frame not of its grammar"),
    }
    assert!(matches!(&passed[6], Ok(Passed::Custody(Custody::Held(taken))) if *taken == held));
    assert!(matches!(passed[7], Ok(Passed::Custody(Custody::Stopped))));

    let compiled = compiled();
    let count = Count::of(&directory, catalog(&compiled), desk_view(&compiled)).unwrap();
    assert_eq!(count.filed(), count.records);
    let stated = |channel: &str| {
        count.flows[&FlowName {
            going: Going::Stated,
            origin: String::new(),
            channel: channel.to_owned(),
        }]
            .clone()
    };
    let instructions = stated(INSTRUCTS_ON);
    assert_eq!(instructions.instructed.admitted, 1);
    assert_eq!(instructions.owed, BTreeMap::from([(Against::Statement, 1)]));
    let custody = stated(SENDS_ON);
    assert_eq!(custody.tied.eligible, 1);
    assert_eq!(custody.attempted.permitted, 1);
    assert_eq!(custody.owed, BTreeMap::from([(Against::Codec, 1)]));
    assert_eq!(count.expired, 0);
    assert_eq!((count.custody.held, count.custody.held_ns), (1, 250));
    fs::remove_dir_all(&directory).unwrap();
}

/// A hold that went on, by the monotonic clock, before it began is no hold of the tape's form,
/// and a tape that states one is not counted.
#[test]
fn a_hold_out_of_its_order_is_refused() {
    let directory = scratch("hold-order");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let backward = Held {
        from: Stamp {
            wall_ns: 10,
            monotonic_ns: 350,
        },
        to: Stamp {
            wall_ns: 20,
            monotonic_ns: 100,
        },
    };
    tape.receipt()
        .state(HELD, backward.bytes(), clock())
        .unwrap();
    tape.close().unwrap();
    let compiled = compiled();
    match Count::of(&directory, catalog(&compiled), view(&compiled)) {
        Err(NotCounted::SetUp(refused)) => {
            assert_eq!(
                refused,
                [Refused::Hold {
                    fault: Fault::Order
                }]
            );
        }
        Err(NotCounted::Tape(error)) => panic!("the tape could not be read: {error}"),
        Ok(_) => panic!("a tape with a hold out of its order was counted"),
    }
    fs::remove_dir_all(&directory).unwrap();
}
