//! The door and the count, on tapes written as the custodian writes them: a tape with a channel
//! nobody reads refused by name, each channel once; an HTTP exchange read from its parts to its
//! two flows and through the view, under the catalog the desk reads and under the publishers'
//! schemas alone; the desk's acts read by the kernel's own form, with the names and the writers
//! the door gives them, a use of the right to send counting only from the run that tied the act,
//! and the beginning of a run on a new boot expiring what waited on the boot before; the tape's
//! own holds as custody; and every record filed exactly once.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use codec::framing::SetUp;
use codec::rows_description::LoadedCatalog;
use codec::transport::{http1, BodyEnd, Endpoints};
use common::{
    a_fetch, carrying, catalog, clock, deliveries, desk_view, folded, full, opened, pure, run,
    run_on, scratch, settings, stated_on, the_run_s_clock, BALANCES, KEY, PMUS,
};
use exact::evidence::{Ends, Flow, Writer};
use exact::instruct::{
    custody_to, Attempt, Custody as Stated, Returned, Standing, Tie, TiedBy, Withhold,
};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{writers, View};
use intake::count::{Against, Count, FlowName, Going, NotCounted};
use intake::door::{
    Custody, Door, NotOfItsGrammar, Passed, Refused, DESK_SOURCE, INSTRUCTS_ON, SENDS_ON,
};
use intake::fold::{Fold, NotTaken};
use intake::statement;
use tape::encoding::Fault;
use tape::receipt::{self, Held, HELD};
use tape::record::{Digest, Frame, Stamp, What, Why};
use tape::source::{Input, Read, Source, SOURCE};

/// The writer of a tape's first run as the kernel names it: the run that began at the tape's
/// first place, stamping on the run's clock.
fn the_run_s_writer() -> Writer {
    Writer {
        run: Mag::from_u64(0),
        clock: the_run_s_clock(),
    }
}

const ENDPOINT: &str = "https://api.polymarket.us";

/// The catalog the desk reads, with what the desk sends on PMUS's balances described under
/// another channel's name, every row still reached: a catalog under which a balances stream has
/// no reader of what the desk sent.
fn without_balances_sent() -> Vec<u8> {
    let mut catalog: serde_json::Value = serde_json::from_slice(&full()).unwrap();
    let mut moved = 0;
    for channel in catalog["channels"].as_array_mut().unwrap() {
        let flow = &mut channel["flow"];
        if flow["kind"] == "sent" && flow["origin"] == PMUS && flow["channel"] == BALANCES {
            flow["channel"] = serde_json::Value::from(format!("{BALANCES}, under another name"));
            moved += 1;
        }
    }
    assert_eq!(
        moved, 1,
        "the catalog the desk reads describes what the desk sends on the balances"
    );
    serde_json::to_vec(&catalog).unwrap()
}

/// The view of the empty prefix under a catalog's descriptions and terms, with no writer stated:
/// the door's claims stand on what the door gives, whoever writes each log.
fn view(bytes: &[u8]) -> View {
    let (descriptions, _, terms) = catalog(bytes).into_view_parts();
    View::under(descriptions, writers(Vec::new()).unwrap(), terms)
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
    deliveries(directory)
        .iter()
        .map(|delivered| door.take(delivered))
        .collect()
}

/// A tape with a channel nobody reads is not counted. Its set-up is refused, naming each such
/// channel once, however many streams of it the tape holds and whatever is on them. Here the
/// catalog the desk reads with the balances' sent description moved to another name, so two streams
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
    let compiled = without_balances_sent();
    let refused = match Count::of(&directory, catalog(&compiled), view(&compiled)) {
        Err(NotCounted::SetUp(refused)) => refused,
        Err(NotCounted::Tape(error)) => panic!("the tape could not be read: {error}"),
        Err(NotCounted::Fold(not_taken)) => panic!("{not_taken}"),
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

/// A tape of one HTTP exchange on PMUS's balances, written as the custodian writes it: the
/// request the desk sent, in one part, under a key where one is named (its head carrying the
/// key's marker, as wire writes it), and PMUS's reply as archived, its head and its body in two
/// parts.
fn write_an_exchange(directory: &Path, key: Option<&str>) {
    let clock = clock();
    let (tape, _) = receipt::open(directory, &settings(), run(), clock.clone()).unwrap();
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
    // The head's marker line where the request goes under a key, and no line where it goes under
    // none.
    let marked = match key {
        Some(key) => format!(
            "X-PM-Signature: <redacted scheme=PMUS-ED25519 version=1 reusable=false wire_len=88 \
             spki_sha256={key}>\r\n"
        ),
        None => String::new(),
    };
    let request =
        format!("GET /v1/account/balances HTTP/1.1\r\nHost: api.polymarket.us\r\n{marked}\r\n");
    stream
        .sent(frame(http1::REQUEST_PART, request.as_bytes()), clock())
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
}

/// An HTTP exchange is read from its parts: the request the desk sent is whole at its end, and
/// the response that answers it completes the exchange. Each reaches the view as a frame of its
/// own flow, a tree its codec read, and the response is read against a row: its channel's
/// telling reaches the row from the response's status. Every record is filed once. The reply is
/// PMUS's own, of its balances, as archived. The request is read against its own row, the
/// request the operation states in PMUS's portfolio document. Under the catalog the desk reads
/// the reply is as described, and its row establishes nothing yet; under the publishers' schemas
/// alone it is owed against that row, since PMUS's reply carries members its own schema omits.
#[test]
fn an_exchange_reaches_the_view_as_its_two_flows_and_every_record_is_filed_once() {
    let directory = scratch("exchange");
    write_an_exchange(&directory, None);
    let full = full();
    let count = Count::of(&directory, catalog(&full), view(&full)).unwrap();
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
    assert!(response.owed.is_empty(), "{:?}", response.owed);
    assert_eq!((response.constitutive, response.reportive), (0, 0));
    let pure = pure();
    let measured = Count::of(&directory, catalog(&pure), view(&pure)).unwrap();
    let departed = &measured.flows[&flow(Going::Received)].owed;
    assert_eq!(departed.len(), 1, "{departed:?}");
    assert!(
        departed
            .iter()
            .all(|(against, owed)| matches!(against, Against::Row(_)) && *owed == 1),
        "{departed:?}"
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

/// The door gives the kernel the stream each frame came on, by the tape's name for it (the place
/// of the record that opened it), and what each record that is no frame says has ended: a
/// stream's end ends that stream, the writer's stop ends its run, and the run's beginning, a
/// stream's opening and what a stream carries beside its units end nothing. That is what the book
/// law needs to know of a run of a writer's sequence.
#[test]
fn the_door_gives_each_frame_its_stream_and_each_end_what_it_ends() {
    let directory = scratch("streams");
    write_an_exchange(&directory, None);
    let mut frames = 0;
    let mut ended: Vec<Ends> = Vec::new();
    for one in passed(&directory, catalog(&full())) {
        match one {
            Ok(Passed::Arrived { arrived, .. }) => {
                frames += 1;
                assert!(
                    matches!(arrived.stream(), Opt::Some { value } if *value == Mag::from_u64(1)),
                    "a frame of the stream opened at the tape's second place came on no stream"
                );
            }
            Ok(Passed::Carried { unframed, .. } | Passed::Custody { unframed, .. }) => {
                ended.push(unframed.ends().clone());
            }
            Err(refused) => panic!("the door refused a record: {refused:?}"),
        }
    }
    assert_eq!(frames, 2, "the request and the response");
    let stream_ends = ended
        .iter()
        .filter(|ends| {
            **ends
                == Ends::Stream {
                    stream: Mag::from_u64(1),
                }
        })
        .count();
    let run_stops = ended
        .iter()
        .filter(|ends| {
            **ends
                == Ends::Run {
                    run: Mag::from_u64(0),
                }
        })
        .count();
    let nothing = ended.iter().filter(|ends| **ends == Ends::Nothing).count();
    assert_eq!(
        (stream_ends, run_stops),
        (1, 1),
        "{} records end nothing",
        nothing
    );
    assert_eq!(
        nothing + 2,
        ended.len(),
        "a record ended something it does not"
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// The catalog states who writes each log, and the desk's view is made under it. PMUS's reply of
/// its balances to a request under a key is the keeper's own statement of the account the key acts
/// for: under the catalog's writers its statements are constitutive, and where no writer is stated
/// the same statements are only reportive.
#[test]
fn the_keeper_s_statements_are_constitutive_under_the_catalog_s_writers() {
    let directory = scratch("keeper");
    write_an_exchange(&directory, Some(KEY));
    let full = full();
    let flow = FlowName {
        going: Going::Received,
        origin: PMUS.to_owned(),
        channel: BALANCES.to_owned(),
    };
    let under_writers = Count::of(&directory, catalog(&full), desk_view(&full)).unwrap();
    let stated = &under_writers.flows[&flow];
    assert!(stated.owed.is_empty(), "{:?}", stated.owed);
    let unstated = Count::of(&directory, catalog(&full), view(&full)).unwrap();
    let reported = &unstated.flows[&flow];
    assert!(stated.constitutive > 0, "{stated:?}");
    assert_eq!(
        stated.constitutive + stated.reportive,
        reported.constitutive + reported.reportive
    );
    assert_eq!(
        reported.constitutive + stated.constitutive,
        stated.constitutive,
        "no writer stated, no statement of the keeper's is constitutive: {reported:?}"
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// The fold takes a record only at the view's cut, and neither the door nor the view moves for a
/// record before it. Given the first part of an exchange's body again, right after itself, the
/// fold takes the exchange as it takes the tape once: the same reading of the reply and the same
/// cut, with the part given again filed as a record taken already.
#[test]
fn a_record_given_again_moves_neither_the_door_nor_the_view() {
    let directory = scratch("again");
    write_an_exchange(&directory, None);
    let records = deliveries(&directory);
    let first_part = records
        .iter()
        .position(|delivered| {
            matches!(
                &delivered.record.what,
                What::Received { frame, .. } if frame.kind == http1::BODY_PART
            )
        })
        .expect("the reply's body is in parts");
    let again = records[..=first_part]
        .iter()
        .chain(std::iter::once(&records[first_part]))
        .chain(&records[first_part + 1..]);
    let full = full();
    let (once, counted) = folded(&full, &records);
    let (twice, recounted) = folded(&full, again);
    let mut expected = counted.clone();
    expected.records += 1;
    expected.not_after += 1;
    assert_eq!(recounted, expected);
    assert!(twice.view().next() == once.view().next());
    let reply = FlowName {
        going: Going::Received,
        origin: PMUS.to_owned(),
        channel: BALANCES.to_owned(),
    };
    assert_eq!(recounted.flows[&reply].frames, 1);
    assert!(recounted.flows[&reply].owed.is_empty());
    fs::remove_dir_all(&directory).unwrap();
}

/// A record past the view's cut means a record before it was never taken: the fold takes it no
/// further, nor any record after, the one it skipped included.
#[test]
fn a_record_past_the_cut_stops_the_fold() {
    let directory = scratch("ahead");
    write_an_exchange(&directory, None);
    let records = deliveries(&directory);
    let full = full();
    let mut fold = Fold::new(Door::new(catalog(&full)), desk_view(&full));
    assert!(fold.take(&records[0]).is_ok());
    assert!(matches!(
        fold.take(&records[2]),
        Err(NotTaken::Ahead { position: 2 })
    ));
    assert!(matches!(fold.take(&records[1]), Err(NotTaken::Stopped)));
    assert!(*fold.view().next() == Mag::from_u64(1));
    fs::remove_dir_all(&directory).unwrap();
}

/// A statement on the desk's channel or the custodian's is read by the kernel's own form, by its
/// writer (the run that wrote it, and that run's clock): bytes of that form arrive as a tree, and
/// bytes that are not arrive as a frame not of its grammar, with the fault. An instruction is
/// called by the SHA-256 of its bytes, which the door gives beside it. So the custodian's
/// statements that its run carries PMUS under the test's key, and opens the connection the fetch
/// names, are its run's; the desk's instruction
/// to fetch, by a deadline on the clock its record is read on, is admitted; the custodian's tie
/// of it under that name makes it eligible; and its attempt, judged at a reading within the
/// deadline and under what the run carries, is the use the right permits. A statement on the desk's channel that is no
/// instruction is owed against the kernel's form. The tape's own statement of a hold is custody,
/// with how long the hand-over waited; a writer's beginning and its stop are custody too, and
/// only the beginning begins its run.
#[test]
fn the_desk_s_acts_pass_the_door_with_their_names_and_their_clocks() {
    let directory = scratch("statements");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    // The run states what it carries: PMUS, under the test's key, on its first connection there.
    receipt.state(SENDS_ON, carrying(KEY), clock()).unwrap();
    receipt.state(SENDS_ON, opened(), clock()).unwrap();
    // The first instruction: a fetch to be committed by reading 1,000,000,000,000 of the run's
    // clock.
    let fetch = a_fetch("boot", 1_000_000_000_000);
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
        .state(
            SENDS_ON,
            statement::bytes_of(&custody_to(&attempt)),
            clock(),
        )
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

    let passed = passed(&directory, catalog(&full()));
    assert_eq!(passed.len(), 10);
    let the_run = the_run_s_writer();
    assert!(matches!(
        &passed[0],
        Ok(Passed::Custody { custody: Custody::Began, unframed })
            if unframed.begins() && *unframed.writer() == the_run
    ));
    for (at, channel) in [
        (1, SENDS_ON),
        (2, SENDS_ON),
        (3, INSTRUCTS_ON),
        (4, SENDS_ON),
        (5, SENDS_ON),
        (6, INSTRUCTS_ON),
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
                assert!(*arrived.writer() == the_run);
            }
            Ok(_) | Err(_) => panic!("statement {at} arrives as its tree"),
        }
    }
    match &passed[7] {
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
    assert!(matches!(
        &passed[8],
        Ok(Passed::Custody { custody: Custody::Held(taken), unframed })
            if *taken == held && !unframed.begins()
    ));
    assert!(matches!(
        &passed[9],
        Ok(Passed::Custody { custody: Custody::Stopped, unframed })
            if !unframed.begins() && *unframed.writer() == the_run
    ));

    let full = full();
    let count = Count::of(&directory, catalog(&full), desk_view(&full)).unwrap();
    assert_eq!(count.filed(), count.records);
    let instructions = &count.flows[&stated_on(INSTRUCTS_ON)];
    assert_eq!(instructions.instructed.admitted, 1);
    assert_eq!(instructions.owed, BTreeMap::from([(Against::Statement, 1)]));
    let custody = &count.flows[&stated_on(SENDS_ON)];
    assert_eq!(custody.holdings, 1);
    assert_eq!(custody.openings, 1);
    assert_eq!(custody.tied.eligible, 1);
    assert_eq!(custody.attempted.permitted, 1);
    assert_eq!(custody.owed, BTreeMap::from([(Against::Codec, 1)]));
    assert_eq!(count.expired, 0);
    assert_eq!((count.custody.held, count.custody.held_ns), (1, 250));
    fs::remove_dir_all(&directory).unwrap();
}

/// A use of the right to send counts only from the run that tied the act. The first run takes
/// the desk's instruction and ties it, and stops before it uses the right; the run after it, on
/// the same boot, states an attempt of the act and a withhold. Neither holds the right, so the
/// act stays eligible, bound to the run that tied it, until its deadline is over: a read's effect
/// does not outlive its sending, and no run uses the right once the run that tied it has ended.
/// The next run's beginning, on the same boot, expires nothing.
#[test]
fn a_use_counts_only_from_the_run_that_tied_the_act() {
    let directory = scratch("tying-run");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let instruction = statement::bytes_of(&a_fetch("boot", 1_000_000_000_000));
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
    tape.close().unwrap();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let attempt = Stated::Attempt {
        attempt: Attempt {
            instruction: identity.clone(),
            stream: Mag::from_u64(1),
            before: Mag::from_u64(5_010_000),
            returned: Returned::Whole {
                after: Mag::from_u64(5_011_000),
            },
        },
    };
    let withhold = Stated::Withhold {
        withhold: Withhold {
            instruction: identity.clone(),
            why: exact::instruct::Why::OutOfScope,
        },
    };
    for statement in [attempt, withhold] {
        receipt
            .state(
                SENDS_ON,
                statement::bytes_of(&custody_to(&statement)),
                clock(),
            )
            .unwrap();
    }
    tape.close().unwrap();

    let (fold, count) = folded(&full(), &deliveries(&directory));
    assert_eq!(count.filed(), count.records);
    let custody = &count.flows[&stated_on(SENDS_ON)];
    assert_eq!(custody.tied.eligible, 1);
    assert_eq!(
        (custody.attempted.no_right, custody.withheld.no_right),
        (1, 1)
    );
    assert_eq!(count.expired, 0);
    let act = fold
        .view()
        .act(&identity)
        .expect("an act is kept until its deadline is over");
    assert!(act.standing() == Standing::Eligible);
    assert!(matches!(
        act.tied(),
        Opt::Some { value: TiedBy { run, key: Opt::None, at: _, reading: _ } } if *run == Mag::from_u64(0)
    ));
    fs::remove_dir_all(&directory).unwrap();
}

/// The beginning of a run on a later boot of the host ends every clock of the boot before it, so
/// an act still awaiting a tie by a deadline on the earlier boot's clock expires at that very
/// record, which is no frame.
#[test]
fn a_run_on_a_new_boot_expires_what_waited_on_the_boot_before() {
    let directory = scratch("new-boot");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let instruction = statement::bytes_of(&a_fetch("boot", 1_000_000_000_000));
    let identity = statement::identity(&instruction);
    tape.receipt()
        .state(INSTRUCTS_ON, instruction, clock())
        .unwrap();
    tape.close().unwrap();
    let later = run_on("a later boot");
    let (tape, _) = receipt::open(&directory, &settings(), later, clock.clone()).unwrap();
    tape.close().unwrap();

    let (fold, count) = folded(&full(), &deliveries(&directory));
    assert_eq!(count.filed(), count.records);
    assert_eq!(count.flows[&stated_on(INSTRUCTS_ON)].instructed.admitted, 1);
    assert_eq!(count.expired, 1);
    assert!(fold.view().act(&identity).is_none());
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
    let full = full();
    match Count::of(&directory, catalog(&full), view(&full)) {
        Err(NotCounted::SetUp(refused)) => {
            assert_eq!(
                refused,
                [Refused::Hold {
                    fault: Fault::Order
                }]
            );
        }
        Err(NotCounted::Tape(error)) => panic!("the tape could not be read: {error}"),
        Err(NotCounted::Fold(not_taken)) => panic!("{not_taken}"),
        Ok(_) => panic!("a tape with a hold out of its order was counted"),
    }
    fs::remove_dir_all(&directory).unwrap();
}

/// A process's statement of its source is the tape's own custody, the writer's on the tape's
/// channel and a desk process's on the desk's, each given whole and counted once; one not of its
/// form is refused by name, and the tape is not counted.
#[test]
fn a_source_is_custody_and_one_not_of_its_form_is_refused() {
    let directory = scratch("source");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let custodian = Source {
        program: "capture".to_owned(),
        process: 7,
        commit: "0".repeat(40),
        clean: true,
        sources: Digest::of(b"the build's files"),
        binary: Digest::of(b"the binary"),
        inputs: vec![Input {
            name: "catalog".to_owned(),
            read: Read::Bytes(Digest::of(b"a catalog")),
        }],
    };
    let desk = Source {
        program: "desk record".to_owned(),
        process: 8,
        ..custodian.clone()
    };
    tape.receipt()
        .state(SOURCE, custodian.bytes(), clock())
        .unwrap();
    tape.receipt()
        .state(DESK_SOURCE, desk.bytes(), clock())
        .unwrap();
    tape.close().unwrap();
    let full = full();
    let count = Count::of(&directory, catalog(&full), view(&full)).unwrap();
    assert_eq!(count.filed(), count.records);
    assert_eq!(count.custody.sources, 2);
    let mut door = Door::new(catalog(&full));
    let stated: Vec<(String, Source)> = deliveries(&directory)
        .iter()
        .filter_map(|delivered| {
            if let Ok(Passed::Custody {
                custody: Custody::Source { channel, source },
                ..
            }) = door.take(delivered)
            {
                Some((channel, source))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        stated,
        vec![
            (SOURCE.to_owned(), custodian.clone()),
            (DESK_SOURCE.to_owned(), desk)
        ]
    );

    let broken = scratch("source-broken");
    let (tape, _) = receipt::open(&broken, &settings(), run(), clock.clone()).unwrap();
    let mut long = custodian.bytes();
    long.push(0);
    tape.receipt().state(DESK_SOURCE, long, clock()).unwrap();
    tape.close().unwrap();
    match Count::of(&broken, catalog(&full), view(&full)) {
        Err(NotCounted::SetUp(refused)) => assert_eq!(
            refused,
            [Refused::Source {
                channel: DESK_SOURCE.to_owned(),
                fault: Fault::Long
            }]
        ),
        Err(NotCounted::Tape(error)) => panic!("the tape could not be read: {error}"),
        Err(NotCounted::Fold(not_taken)) => panic!("{not_taken}"),
        Ok(_) => panic!("a tape with a source not of its form was counted"),
    }
    for directory in [directory, broken] {
        fs::remove_dir_all(directory).unwrap();
    }
}
