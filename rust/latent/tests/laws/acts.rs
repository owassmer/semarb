//! The desk's own records, on a desk's view the kernel judged: each moves the desk; an act moves
//! too what it asks something of; what an act asks, where it stands and how its write went enter,
//! and its identity does not; and a record the kernel says changes nothing moves nothing.

use exact::amount::ScalarExpr;
use exact::description::{
    Additional, Citation, Coordinate, Description, FlagSlot, Form, Group, ParamSlot, Part, Request,
    Shape, SideSlot, Telling, ValueSlot,
};
use exact::evidence::{
    in_force, Arrived, BootClock, Channel, Descriptions, Flow, Projected, Writer,
};
use exact::history::Side;
use exact::instruct::{
    custody_to, instruction_to, Attempt, Bound, Claim, Connection, Custody, Deadline, Holding,
    Instruction, Intent, Opening, Returned, Tie, Why, Withhold, Word,
};
use exact::num::{Mag, PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::schema::{ByteSpan, Digest};
use exact::terms::{
    in_force as terms_in_force, ChargeScope, PayWritten, ProtocolWritten, ScheduleWritten,
    StateWritten, StepEffect, StepWritten, Terms,
};
use exact::tree::{Member, Node};
use exact::view::{writers, Applied, Desk, View};
use latent::{Arrival, Latent, LatentState, Subject, What};

use crate::common;
use crate::entries::{always, code, stated, text};

const INSTRUCTIONS: &str = "the desk's instructions";
const CUSTODY: &str = "the custodian's statements";
const ORIGIN: &str = "a venue";
const LISTING: &str = "KXBTC";

fn clock() -> BootClock {
    BootClock {
        host: text("a host"),
        boot: text("a boot"),
        clock: text("CLOCK_MONOTONIC_RAW"),
    }
}

fn passage() -> Citation {
    Citation {
        source: code("source", "a venue's API"),
        version: Digest::from_bytes(&[3u8; 32]).expect("32 bytes are a digest"),
        span: ByteSpan::of(Mag::from_u64(0), Mag::from_u64(10)).expect("a span"),
    }
}

/// A request the desk sends: its method, which no law reads, and the place of its first sent part,
/// which framing writes. It asks one step of a protocol, on a listing and a side where it names
/// them, and with the terms it asks the interest to have.
fn request(
    protocol: &str,
    step: &str,
    listing: Option<&str>,
    side: Option<Side>,
    terms: Vec<ParamSlot>,
) -> Description {
    Description {
        message: Group {
            shape: Shape::Object {
                members: vec![
                    always("method", Shape::NotHeld { form: Form::Text }),
                    Part::Carries {
                        key: text("record"),
                        coordinate: Coordinate::Record,
                    },
                ],
                additional: Additional::Absent,
            },
            instants: Vec::new(),
        },
        outputs: Vec::new(),
        request: Opt::Some {
            value: Request {
                protocol: code("protocol", protocol),
                step: code(protocol, step),
                authenticated: false,
                interest: Opt::None,
                account: Opt::None,
                listing: match listing {
                    Some(listing) => Opt::Some {
                        value: stated("listing", listing),
                    },
                    None => Opt::None,
                },
                side: match side {
                    Some(side) => Opt::Some {
                        value: SideSlot::Stated { side },
                    },
                    None => Opt::None,
                },
                fields: Vec::new(),
                terms,
            },
        },
    }
}

/// The term that an order rest only as a maker, which the row states.
fn only_resting() -> ParamSlot {
    ParamSlot {
        quantity: stated("term", "post only"),
        value: ValueSlot::Flag {
            flag: FlagSlot::Stated { flag: true },
        },
    }
}

/// Four channels the desk sends on: a read of its balances, buys and sells of one listing, and
/// buys of it that ask to rest only as a maker.
fn descriptions() -> Descriptions {
    let sent = |channel: &str, row: usize| Channel {
        flow: Flow::Sent {
            origin: text(ORIGIN),
            channel: text(channel),
        },
        party: code("party", "the desk"),
        telling: Telling::Row { row },
        answers: false,
    };
    in_force(
        vec![
            sent("balances", 0),
            sent("buys", 1),
            sent("sells", 2),
            sent("buys only resting", 3),
        ],
        vec![
            request("a venue request", "GetBalances", None, None, Vec::new()),
            request(
                "a venue order",
                "CreateOrder",
                Some(LISTING),
                Some(Side::Buy),
                Vec::new(),
            ),
            request(
                "a venue order",
                "CreateOrder",
                Some(LISTING),
                Some(Side::Sell),
                Vec::new(),
            ),
            request(
                "a venue order",
                "CreateOrder",
                Some(LISTING),
                Some(Side::Buy),
                vec![only_resting()],
            ),
        ],
    )
    .expect("the descriptions are in force")
}

/// The venue's terms: a read of balances only informs and costs nothing; an order's create acts,
/// and leaves it resting.
fn the_terms() -> Terms {
    let step = |protocol: &str, name: &str, to: &str, effect: StepEffect| StepWritten {
        step: code(protocol, name),
        from: Vec::new(),
        to: vec![text(to)],
        effect,
        passages: vec![passage()],
    };
    let free = |protocol: &str, name: &str| PayWritten {
        protocol: code("protocol", protocol),
        step: code(protocol, name),
        asset: code("iso4217", "USD"),
        inputs: Vec::new(),
        amount: ScalarExpr::Const { value: Q::zero() },
        passages: vec![passage()],
    };
    terms_in_force(
        vec![
            ProtocolWritten {
                protocol: code("protocol", "a venue request"),
                states: vec![StateWritten {
                    code: text("answered"),
                    terminal: true,
                }],
                steps: vec![step(
                    "a venue request",
                    "GetBalances",
                    "answered",
                    StepEffect::Informs,
                )],
                passages: vec![passage()],
            },
            ProtocolWritten {
                protocol: code("protocol", "a venue order"),
                states: vec![StateWritten {
                    code: text("resting"),
                    terminal: false,
                }],
                steps: vec![step(
                    "a venue order",
                    "CreateOrder",
                    "resting",
                    StepEffect::Acts,
                )],
                passages: vec![passage()],
            },
        ],
        vec![ScheduleWritten {
            access: ChargeScope::Public,
            protocols: vec![
                code("protocol", "a venue request"),
                code("protocol", "a venue order"),
            ],
            passages: vec![passage()],
        }],
        vec![
            free("a venue request", "GetBalances"),
            free("a venue order", "CreateOrder"),
        ],
        Vec::new(),
    )
    .expect("the terms are a set")
}

fn a_desk_s_view() -> View {
    View::of_desk(
        descriptions(),
        writers(Vec::new()).expect("no writers is a statement of writers"),
        the_terms(),
        Desk {
            instructs_on: text(INSTRUCTIONS),
            sends_on: text(CUSTODY),
        },
    )
    .expect("no description is of the desk's channels")
}

fn digest(id: u8) -> Digest {
    Digest::from_bytes(&[id; 32]).expect("32 bytes are a digest")
}

/// An act on one of the desk's channels: the method alone, under no credential, on the run's first
/// connection to the origin's server.
fn act(channel: &str) -> Intent {
    Intent {
        origin: text(ORIGIN),
        channel: text(channel),
        credential: Opt::None,
        connection: Connection {
            server: text("an origin's server"),
            ordinal: Mag::zero(),
        },
        frame: Node::Object {
            members: vec![Member {
                key: text("method"),
                value: Node::Text {
                    bytes: text("POST"),
                },
            }],
        },
    }
}

/// An act's instruction, issued after the instruction `follows` names, to be committed by the
/// reading `last` of the run's clock.
fn instruction(channel: &str, follows: Opt<Digest>, last: u64) -> Instruction {
    Instruction {
        follows,
        act: act(channel),
        claim: Claim::Informs,
        deadline: Deadline {
            clock: clock(),
            last: Mag::from_u64(last),
        },
    }
}

/// The first instruction of an act, to be committed by reading 10,000.
fn first(channel: &str) -> Instruction {
    instruction(channel, Opt::None, 10_000)
}

/// A record of the desk's, at a place on the tape, read at `ns` by the tape's one run.
fn record(position: u64, channel: &str, ns: u64, identity: Opt<Digest>, root: Node) -> Arrived {
    Arrived::from_delivered(
        Mag::from_u64(position),
        Flow::Stated {
            channel: text(channel),
        },
        Opt::None,
        common::stamp(ns),
        Writer {
            run: Mag::from_u64(1),
            clock: clock(),
        },
        identity,
        Opt::None,
        Projected::Tree { root },
    )
}

fn instructed(position: u64, ns: u64, id: u8, instruction: &Instruction) -> Arrived {
    record(
        position,
        INSTRUCTIONS,
        ns,
        Opt::Some { value: digest(id) },
        instruction_to(instruction),
    )
}

fn custody(position: u64, ns: u64, statement: Custody) -> Arrived {
    record(position, CUSTODY, ns, Opt::None, custody_to(&statement))
}

fn holding() -> Custody {
    Custody::Holding {
        holding: Holding {
            origin: text(ORIGIN),
            credential: Opt::None,
        },
    }
}

/// The run's holding of the venue under a key.
fn keyed() -> Custody {
    Custody::Holding {
        holding: Holding {
            origin: text(ORIGIN),
            credential: Opt::Some {
                value: text("a key's public identifier"),
            },
        },
    }
}

/// The run's statement that it opens its first connection to a flow of `origin`'s.
fn opening(origin: &str) -> Custody {
    Custody::Opening {
        opening: Opening {
            origin: text(origin),
            channel: text("buys"),
            connection: Connection {
                server: text("an origin's server"),
                ordinal: Mag::zero(),
            },
        },
    }
}

/// The word the run was started on, bounding its acts' loss at `loss` dollars, the venue acting
/// under it.
fn word(loss: u64) -> Custody {
    Custody::Word {
        word: Word {
            said: text("a cap, go when ready"),
            at: text("an instant of the conversation"),
            given_in: text("a conversation"),
            bound: Bound {
                asset: code("iso4217", "USD"),
                loss: PosQ::whole(PosMag::from_u64(loss).expect("a bound is not zero")),
            },
            acting: vec![Holding {
                origin: text(ORIGIN),
                credential: Opt::None,
            }],
        },
    }
}

fn tie(id: u8) -> Custody {
    Custody::Tie {
        tie: Tie {
            instruction: digest(id),
            key: Opt::None,
        },
    }
}

fn attempt(id: u8, before: u64, returned: Returned) -> Custody {
    Custody::Attempt {
        attempt: Attempt {
            instruction: digest(id),
            stream: Mag::from_u64(3),
            before: Mag::from_u64(before),
            returned,
        },
    }
}

fn whole(after: u64) -> Returned {
    Returned::Whole {
        after: Mag::from_u64(after),
    }
}

fn withhold(id: u8, why: Why) -> Custody {
    Custody::Withhold {
        withhold: Withhold {
            instruction: digest(id),
            why,
        },
    }
}

/// Whether a subject is the listing the desk's orders name.
fn is_the_listing(subject: &Subject) -> bool {
    match subject {
        Subject::Agreement(agreement) => {
            agreement.id().registry() == b"listing" && agreement.id().code() == LISTING.as_bytes()
        }
        Subject::Source(_) | Subject::Reported { .. } | Subject::Desk => false,
    }
}

/// A desk's view and the learned state beside it, each record applied to the view and stepped.
struct Run {
    latent: Latent,
    view: Option<View>,
    state: LatentState,
}

impl Run {
    fn new() -> Run {
        Run {
            latent: Latent::new(5),
            view: Some(a_desk_s_view()),
            state: LatentState::new(),
        }
    }

    /// The record applied to the view, and what it gave stepped: which it gave, and the subjects
    /// that moved.
    fn take(&mut self, arrived: Arrived) -> (What, Vec<Subject>) {
        let flow = arrived.flow().clone();
        let stamp = arrived.stamp().clone();
        let on = clock();
        let seen = self
            .view
            .take()
            .expect("the run holds its view between records");
        match seen.apply(arrived) {
            Applied::After {
                now,
                gave,
                expired: _,
            } => {
                let arrival = Arrival {
                    flow: &flow,
                    clock: &on,
                    stamp: &stamp,
                };
                let stepped = self
                    .latent
                    .step(&mut self.state, &now, &gave, &arrival)
                    .expect("the record steps");
                self.view = Some(now);
                (stepped.what, stepped.moved)
            }
            Applied::NotAfter { .. } | Applied::Ahead { .. } => panic!("the record is the next"),
        }
    }

    /// Records taken one after another, from the tape's first place.
    fn through(records: Vec<Arrived>) -> Run {
        let mut run = Run::new();
        for arrived in records {
            run.take(arrived);
        }
        run
    }

    fn bits(&self) -> (Vec<u32>, Vec<i16>, Vec<i64>) {
        common::bits(&self.state)
    }

    fn records_of(&self, subject: &Subject) -> u64 {
        match self.state.subject(subject) {
            Some(kept) => kept.records(),
            None => 0,
        }
    }
}

/// The run's holding, a read of balances admitted at reading 100, and its tie at 500: the read is
/// eligible.
fn eligible() -> Vec<Arrived> {
    vec![
        custody(0, 50, holding()),
        instructed(1, 100, 11, &first("balances")),
        custody(2, 500, tie(11)),
    ]
}

/// Every record of the desk's moves the desk. An act whose row names a listing moves the listing
/// too, though the kernel refused it (no law yet admits an act that acts); one that names none
/// moves the desk alone.
#[test]
fn every_record_of_the_desk_s_moves_the_desk_and_an_act_moves_what_it_asks_of() {
    let mut run = Run::new();
    let desk = vec![Subject::Desk];
    assert!(run.take(custody(0, 50, holding())) == (What::Holding, desk.clone()));
    assert!(
        run.take(instructed(1, 100, 11, &first("balances"))) == (What::Instructed, desk.clone())
    );
    let (what, moved) = run.take(instructed(2, 110, 12, &first("buys")));
    assert!(what == What::Instructed);
    assert!(moved.len() == 2, "an order moved {} subjects", moved.len());
    assert!(moved.contains(&Subject::Desk));
    let listing = match moved.iter().find(|subject| is_the_listing(subject)) {
        Some(listing) => listing.clone(),
        None => panic!("an order did not move the listing it names"),
    };
    assert!(run.take(custody(3, 500, tie(11))) == (What::Tied, desk.clone()));
    let attempted = custody(4, 950, attempt(11, 900, whole(940)));
    assert!(run.take(attempted) == (What::Attempted, desk));
    assert!(run.records_of(&Subject::Desk) == 5);
    assert!(run.records_of(&listing) == 1);
}

/// The same instruction again, a tie of an act that awaited none, and a withhold by a run that
/// holds no right to send change nothing in the kernel, and move nothing here. The control: a new
/// instruction does move the desk.
#[test]
fn a_record_the_kernel_says_changes_nothing_moves_nothing() {
    let mut run = Run::through(vec![
        custody(0, 50, holding()),
        instructed(1, 100, 11, &first("balances")),
    ]);
    let before = run.bits();
    assert!(run.take(instructed(2, 110, 11, &first("balances"))) == (What::Instructed, Vec::new()));
    assert!(run.take(custody(3, 120, tie(99))) == (What::Tied, Vec::new()));
    let unready = || Why::Unready {
        reason: text("the stream ended"),
    };
    assert!(run.take(custody(4, 130, withhold(11, unready()))) == (What::Withheld, Vec::new()));
    assert!(
        run.bits() == before,
        "a record that changes nothing moved the state"
    );
    let another = instruction("balances", Opt::Some { value: digest(11) }, 10_000);
    let (_, moved) = run.take(instructed(5, 140, 12, &another));
    assert!(moved == vec![Subject::Desk]);
    assert!(
        run.bits() != before,
        "a new instruction did not move the state"
    );
}

/// What an act asks enters, and the act's identity does not: two instructions of one act that
/// differ only in the instruction each was issued after (so in their identities) give the same
/// state, to the bit. The control: a buy and a sell of the same listing give two.
#[test]
fn what_an_act_asks_enters_and_its_identity_does_not() {
    let issued = |follows: Opt<Digest>, id: u8, channel: &str| {
        Run::through(vec![instructed(
            0,
            100,
            id,
            &instruction(channel, follows, 10_000),
        )])
        .bits()
    };
    let first_buy = issued(Opt::None, 11, "buys");
    let later_buy = issued(Opt::Some { value: digest(7) }, 12, "buys");
    assert!(
        first_buy == later_buy,
        "the act's identity entered the state"
    );
    let sell = issued(Opt::None, 11, "sells");
    assert!(first_buy != sell, "a buy and a sell were not told apart");
}

/// The custodian's statements of a connection its run opens and of the word its run was started
/// on move the desk. A connection's origin enters by whether the run holds a key for it and by
/// nothing else: on two origins the run holds no key for, two openings give one state, and where
/// it holds a key for one of them, two. A word enters by its bound: two bounds give two states.
#[test]
fn a_connection_opened_and_the_word_its_run_was_started_on_move_the_desk() {
    let mut run = Run::new();
    let desk = vec![Subject::Desk];
    assert!(run.take(custody(0, 50, holding())) == (What::Holding, desk.clone()));
    assert!(run.take(custody(1, 60, opening(ORIGIN))) == (What::Opening, desk.clone()));
    assert!(run.take(custody(2, 70, word(50))) == (What::Word, desk));
    assert!(run.records_of(&Subject::Desk) == 3);
    let opened = |held: Custody, on: &str| {
        Run::through(vec![custody(0, 50, held), custody(1, 60, opening(on))]).bits()
    };
    assert!(
        opened(holding(), ORIGIN) == opened(holding(), "another venue"),
        "an origin's name entered the state"
    );
    assert!(
        opened(keyed(), ORIGIN) != opened(keyed(), "another venue"),
        "a connection the run holds a key for was not told apart"
    );
    let worded = |loss: u64| {
        Run::through(vec![custody(0, 50, holding()), custody(1, 70, word(loss))]).bits()
    };
    assert!(worded(50) != worded(500), "two bounds were not told apart");
}

/// The terms an act asks its interest to have enter, each as a listing's parameter does: a buy
/// that asks to rest only as a maker and one that asks nothing more give two states.
#[test]
fn the_terms_an_act_asks_enter() {
    let issued = |channel: &str| Run::through(vec![instructed(0, 100, 11, &first(channel))]).bits();
    assert!(
        issued("buys") != issued("buys only resting"),
        "the terms an act asks did not enter"
    );
}

/// A write entered and a write withheld leave two states, and so do two writes that took different
/// times, and a write that failed beside one that returned whole.
#[test]
fn how_the_write_went_enters() {
    let after = |statement: Custody| {
        let mut records = eligible();
        records.push(custody(3, 950, statement));
        Run::through(records).bits()
    };
    let quick = after(attempt(11, 900, whole(940)));
    let slow = after(attempt(11, 900, whole(4_900)));
    let failed = after(attempt(
        11,
        900,
        Returned::Failed {
            reason: text("the connection was reset"),
        },
    ));
    let withheld = after(withhold(
        11,
        Why::Unready {
            reason: text("the stream ended"),
        },
    ));
    assert!(quick != slow, "the write's time did not enter");
    assert!(
        quick != failed,
        "a failed write was not told from a whole one"
    );
    assert!(
        quick != withheld,
        "a write entered was not told from one withheld"
    );
    // The control: the same write, stated twice over, gives the same state.
    assert!(quick == after(attempt(11, 900, whole(940))));
}

/// How long an act's deadline has left enters, read on the record's own clock: the same act with
/// a later deadline gives another state.
#[test]
fn a_deadline_s_time_left_enters() {
    let by = |last: u64| {
        Run::through(vec![instructed(
            0,
            100,
            11,
            &instruction("balances", Opt::None, last),
        )])
        .bits()
    };
    assert!(
        by(10_000) != by(20_000_000),
        "the deadline's time left did not enter"
    );
    assert!(by(10_000) == by(10_000));
}
