//! Entries of the world's logs, each made by the kernel, for the tests of `latent`.
//!
//! Nothing outside `exact` can make a name, so no test can write an entry down. A test gets one
//! the way the desk does: a description is compiled to a row, a frame is fitted to the row, and
//! the row says what the frame establishes (`compile`, `fit`, `establish`). So every description
//! here is held to what a row is held to: each place it reads exists, and each number is of the
//! dimension its part of the entry takes. A posting's amount is an amount of the posting's
//! asset, a leg's quantity an amount of the leg's instrument, a step's field the quantity it is
//! named for.
//!
//! `six_mechanisms` gives one entry for every line of the kernel's tables of entries
//! (`exact::table`): what a publisher, the holder of a power, a venue, a keeper, an issuer and
//! the parties to an agreement can be described as writing. A rail's entry and the entries that
//! hold an agreement's terms have no line there yet, so no frame establishes one.
//!
//! `venue_entries` gives a venue's entries with the listing and the trade under codes of the
//! caller's, so a test can rename them and nothing else. `terms` gives a listing's terms, naming
//! the quantity it settles on and the instant it fixes, and `report_at` a publisher's report of a
//! quantity at a time, each with the names given, so a test can relate a listing to a report or
//! not.

use exact::amount::ScalarExpr;
use exact::decimal::Exponents;
use exact::description::{
    Additional, BasisSlot, Binding, Citation, Code, CodeSlot, Condition, CountAt, CountSlot,
    Description, DigestAt, ExerciseTemplate, ExtentSlot, FlagAt, FlagSlot, Group, Instant,
    InstantAt, IssuerTemplate, KeeperTemplate, Key, KeyAt, LegSlots, Legs, LevelSlots, Levels,
    Made, Measure, NameSlot, NamedSlot, NumberAt, NumberSlot, Output, ParamSlot, Part,
    PartiesTemplate, Presence, ProvisionSlot, ReportTemplate, Shape, SideSlot, StatedDimension,
    TargetSlot, Template, TextAt, TextSlot, UnitSlot, ValueSlot, VenueTemplate, VersionSlot,
    Written,
};
use exact::establish::{establish, Given};
use exact::evidence::{in_force, Arrived, BootClock, Channel, Flow, Projected, Writer};
use exact::fit::{fit, Fitted};
use exact::history::{BookExtent, FixBasis, Side};
use exact::instant::Precision;
use exact::num::{Mag, PosMag, PosQ};
use exact::opt::Opt;
use exact::row::compile;
use exact::schema::{ByteSpan, Digest};
use exact::terms::Terms;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{writers, Applied, LogKind, View, Writes};

pub fn text(written: &str) -> Text {
    Text::from_bytes(written.as_bytes())
}

// A frame's tree.

pub fn n_text(written: &str) -> Node {
    Node::Text {
        bytes: text(written),
    }
}

pub fn n_number(written: &str) -> Node {
    Node::Number {
        bytes: text(written),
    }
}

pub fn n_flag(value: bool) -> Node {
    Node::Flag { value }
}

pub fn n_object(members: Vec<(&str, Node)>) -> Node {
    Node::Object {
        members: members
            .into_iter()
            .map(|(key, value)| Member {
                key: text(key),
                value,
            })
            .collect(),
    }
}

pub fn n_array(items: Vec<Node>) -> Node {
    Node::Array { items }
}

// A row's shape.

pub fn object(members: Vec<Part>) -> Shape {
    Shape::Object {
        members,
        additional: Additional::Absent,
    }
}

pub fn always(key: &str, shape: Shape) -> Part {
    Part::Of {
        key: text(key),
        presence: Presence::Always,
        shape,
    }
}

pub fn token(read: Binding) -> Shape {
    Shape::Token {
        read,
        also: Vec::new(),
        unsaid: Opt::None,
    }
}

/// A writer's code for a thing, in a registry.
pub fn key(registry: &str) -> Shape {
    token(Binding::Key {
        registry: text(registry),
        written: Written::Text,
    })
}

/// A numeral written as text: its value times a scale, in a measure.
pub fn number_scaled(measure: Measure, scale: PosQ) -> Shape {
    token(Binding::Number {
        written: Written::Text,
        exponents: Exponents::None,
        scale,
        measure,
        unbound_text: false,
    })
}

pub fn number(measure: Measure) -> Shape {
    number_scaled(measure, PosQ::one())
}

/// A count of seconds from the Unix epoch, written as a number: a pure number, of which an
/// instant is made.
pub fn epoch_seconds() -> Shape {
    token(Binding::Number {
        written: Written::Number,
        exponents: Exponents::None,
        scale: PosQ::one(),
        measure: Measure::Stated {
            numerator: StatedDimension::Count,
            denominator: Opt::None,
        },
        unbound_text: false,
    })
}

pub fn count() -> Shape {
    token(Binding::Count {
        written: Written::Number,
        exponents: Exponents::None,
    })
}

pub fn flag() -> Shape {
    token(Binding::Flag)
}

/// Text its writer attached, which no law reads.
pub fn words() -> Shape {
    token(Binding::Text)
}

/// A group that makes no instant.
pub fn group(shape: Shape) -> Group {
    Group {
        shape,
        instants: Vec::new(),
    }
}

pub fn list(element: Group) -> Shape {
    Shape::List {
        element: Box::new(element),
    }
}

// Names, measures and slots.

pub fn code(registry: &str, name: &str) -> Code {
    Code {
        registry: text(registry),
        code: text(name),
    }
}

/// A name the row states.
pub fn stated(registry: &str, name: &str) -> NameSlot {
    NameSlot::Stated {
        code: code(registry, name),
    }
}

/// The name a key of the frame gives.
pub fn key_at(out: usize, at: usize) -> NameSlot {
    NameSlot::At {
        key: KeyAt { out, at },
    }
}

/// The number at a place, as it is.
pub fn the_number(out: usize, at: usize) -> NumberSlot {
    NumberSlot {
        inputs: vec![NumberAt { out, at }],
        expr: ScalarExpr::Input { name: 0 },
    }
}

/// An amount of an asset.
pub fn amount_of(asset: NameSlot) -> Measure {
    Measure::Stated {
        numerator: StatedDimension::Asset { asset },
        denominator: Opt::None,
    }
}

/// The quantity of a name, of the entry's subject.
pub fn named(quantity: NameSlot) -> Measure {
    Measure::SubjectNamed { quantity }
}

/// The unit an entry carries with a number that is an amount of an asset.
pub fn unit_of(asset: NameSlot) -> UnitSlot {
    UnitSlot {
        numerator: StatedDimension::Asset { asset },
        denominator: Opt::None,
    }
}

/// An instant of a clock, to the second, made of the count of seconds at a number's place.
pub fn seconds_at(clock: &str, number: usize) -> Instant {
    let second =
        Precision::of(PosMag::from_u64(1_000_000_000).expect("a second is not zero nanoseconds"));
    Instant {
        clock: code("clock", clock),
        precision: second.clone(),
        made: Made::Count {
            count: NumberAt { out: 0, at: number },
            step: second,
        },
    }
}

/// The instant at a place of the root's instants, where an entry is valid at one.
pub fn at_instant(at: usize) -> Opt<InstantAt> {
    Opt::Some {
        value: InstantAt { out: 0, at },
    }
}

/// A passage of a source, as an output cites what licenses it.
fn licence() -> Citation {
    Citation {
        source: Code {
            registry: text("sources"),
            code: text("a writer's documents"),
        },
        version: Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest"),
        span: ByteSpan::of(Mag::from_u64(1), Mag::from_u64(9)).expect("a span"),
    }
}

/// One entry a message gives, once, filed in a registry under the key at a place of the root's
/// keys.
pub fn output(registry: &str, key: usize, valid: Opt<InstantAt>, written: Template) -> Output {
    Output {
        changes: Opt::None,
        sequence: Opt::None,
        by: vec![licence()],
        scope: Vec::new(),
        condition: Condition::Always,
        key: Key {
            registry: text(registry),
            first: KeyAt { out: 0, at: key },
            more: Vec::new(),
            at: Opt::None,
            seq: Opt::None,
        },
        valid,
        written,
    }
}

// From a description and a frame to entries.

/// What a frame establishes under a description, or how deep into the frame the two parted.
/// The description is a row: one that is not is a defect of the test that wrote it.
pub fn established(described: Description, frame: &Node) -> Result<Vec<Given>, usize> {
    let row = compile(described).expect("the description is a row");
    match fit(&row, frame, &Opt::None) {
        Fitted::As { scope } => Ok(establish(&row, &scope).entries),
        Fitted::Not { place } => Err(place.len()),
    }
}

/// What a frame establishes under the description it is as described by.
pub fn as_described(described: Description, frame: &Node) -> Vec<Given> {
    match established(described, frame) {
        Ok(entries) => entries,
        Err(depth) => panic!("the frame is as described, and parted from its row at depth {depth}"),
    }
}

// One description and one frame for each mechanism.

fn usd() -> NameSlot {
    stated("asset", "USD")
}

fn dollars() -> StatedDimension {
    StatedDimension::Asset { asset: usd() }
}

fn per_coin() -> Opt<StatedDimension> {
    Opt::Some {
        value: StatedDimension::Asset {
            asset: stated("asset", "BTC"),
        },
    }
}

fn flag_at(at: usize) -> FlagSlot {
    FlagSlot::At {
        flag: FlagAt { out: 0, at },
    }
}

fn code_at(at: usize) -> CodeSlot {
    CodeSlot::At {
        key: KeyAt { out: 0, at },
    }
}

fn words_at(at: usize) -> TextSlot {
    TextSlot::At {
        at: TextAt { out: 0, at },
    }
}

/// Whether an agreement's outcomes exclude one another, as a parameter read from a flag.
fn exclusive() -> ParamSlot {
    ParamSlot {
        quantity: stated("term", "exclusive"),
        value: ValueSlot::Flag { flag: flag_at(0) },
    }
}

/// A publisher's reports: an index in dollars for a coin, a status code, and a scheduled
/// instant, each valid at the message's own time.
fn publisher() -> (Description, Node) {
    let reported = |registry: &str, party: &str, quantity: &str, entry: ReportTemplate| {
        output(
            registry,
            0,
            at_instant(0),
            Template::Publisher {
                party: stated("party", party),
                quantity: stated("quantity", quantity),
                entry,
            },
        )
    };
    let described = Description {
        request: Opt::None,
        message: Group {
            shape: object(vec![
                always("id", key("pub.id")),
                always(
                    "px",
                    number(Measure::Stated {
                        numerator: dollars(),
                        denominator: per_coin(),
                    }),
                ),
                always("status", key("pub.status")),
                always("ts", epoch_seconds()),
                always("expiry", epoch_seconds()),
            ]),
            instants: vec![seconds_at("publisher", 1), seconds_at("publisher", 2)],
        },
        outputs: vec![
            reported(
                "pub.number",
                "coinbase",
                "BTC-USD",
                ReportTemplate::Number {
                    value: the_number(0, 0),
                    in_unit: UnitSlot {
                        numerator: dollars(),
                        denominator: per_coin(),
                    },
                    revises: Opt::None,
                },
            ),
            reported(
                "pub.code",
                "milestone",
                "status",
                ReportTemplate::Code {
                    code: code_at(1),
                    revises: Opt::None,
                },
            ),
            reported(
                "pub.instant",
                "schedule",
                "expiry",
                ReportTemplate::Instant {
                    at: InstantAt { out: 0, at: 1 },
                    revises: Opt::None,
                },
            ),
        ],
    };
    let frame = n_object(vec![
        ("id", n_text("p1")),
        ("px", n_text("90135.25")),
        ("status", n_text("scheduled")),
        ("ts", n_number("1798070400")),
        ("expiry", n_number("1798070430")),
    ]);
    (described, frame)
}

/// The holder of a power, exercising it on a market: a payout fixed in dollars, a halt, a
/// trade busted, the terms amended, and the agreement terminated.
fn power() -> (Description, Node) {
    let exercised = |registry: &str, locator: &str, entry: ExerciseTemplate| {
        output(
            registry,
            0,
            Opt::None,
            Template::Power {
                agreement: key_at(0, 0),
                provision: ProvisionSlot {
                    source: stated("source", "kalshi.rules"),
                    locator: TextSlot::Stated {
                        stated: text(locator),
                    },
                },
                entry,
            },
        )
    };
    let described = Description {
        request: Opt::None,
        message: Group {
            shape: object(vec![
                always("mkt", key("kalshi.mkt")),
                always("val", number(amount_of(usd()))),
                always("halted", flag()),
                always("why", words()),
                always("ts", epoch_seconds()),
            ]),
            instants: vec![seconds_at("power", 1)],
        },
        outputs: vec![
            exercised(
                "power.fix",
                "rule 7.1",
                ExerciseTemplate::Fix {
                    value: the_number(0, 0),
                    in_unit: unit_of(usd()),
                    basis: Opt::Some {
                        value: BasisSlot::Stated {
                            basis: FixBasis::Nominal,
                        },
                    },
                    preliminary: Opt::Some {
                        value: FlagSlot::Stated { flag: false },
                    },
                    revises: Opt::None,
                    result_label: Opt::Some {
                        value: TextSlot::Stated {
                            stated: text("yes"),
                        },
                    },
                },
            ),
            exercised(
                "power.halt",
                "rule 8.0",
                ExerciseTemplate::Halt { halted: flag_at(0) },
            ),
            exercised(
                "power.bust",
                "rule 8.4",
                ExerciseTemplate::Bust {
                    trade_id: CodeSlot::Stated {
                        code: code("kalshi.trade", "tr-99"),
                    },
                    reason: words_at(0),
                },
            ),
            exercised(
                "power.amend",
                "rule 9.2",
                ExerciseTemplate::Amend {
                    updated_params: vec![exclusive()],
                },
            ),
            exercised(
                "power.terminate",
                "rule 9.9",
                ExerciseTemplate::Terminate {
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            ),
        ],
    };
    let frame = n_object(vec![
        ("mkt", n_text("KXBTC-15M")),
        ("val", n_text("1.00")),
        ("halted", n_flag(true)),
        ("why", n_text("clearly erroneous")),
        ("ts", n_number("1798070450")),
    ]);
    (described, frame)
}

/// A level of a book: a price and a quantity of the listing.
fn level() -> Group {
    group(Shape::Tuple {
        parts: vec![
            number(Measure::SubjectPrice),
            number(Measure::SubjectQuantity),
        ],
    })
}

/// A leg of a trade: the instrument it delivers, how much of it, and at what price of it.
fn leg() -> Group {
    group(object(vec![
        always("inst", key("asset")),
        always("sq", number(amount_of(key_at(0, 0)))),
        always(
            "px",
            number(Measure::PriceOf {
                instrument: key_at(0, 0),
            }),
        ),
    ]))
}

/// What a venue writes for a listing, every kind of it: the book whole, a level as it stands
/// and as it changed, a ranked row put in, restated and taken out, a trade with its legs, a
/// fill, a step of an interest, a refusal, the listing's terms, and the venue's own statement
/// of a quantity its logs determine.
fn venue_with(market: &str, trade: &str) -> (Description, Node) {
    let listed = |registry: &str, key: usize, entry: VenueTemplate| {
        output(
            registry,
            key,
            Opt::None,
            Template::Venue {
                listing: key_at(0, 0),
                entry,
            },
        )
    };
    let side_of = |list: usize| Levels::List {
        list,
        when: Condition::Always,
        each: LevelSlots {
            price: the_number(0, 0),
            qty: the_number(0, 1),
        },
    };
    let book = || stated("protocol", "clob");
    let ranked = || stated("protocol", "ibkr.l2");
    let buy = || SideSlot::Stated { side: Side::Buy };
    let row_at = || CountSlot::At {
        count: CountAt { out: 0, at: 0 },
    };
    let described = Description {
        request: Opt::None,
        message: group(object(vec![
            // The keys: the listing, then the trade. The numbers: a price, a quantity, a change
            // of quantity, a step's limit price, the volume the venue states.
            always("mkt", key("kalshi.mkt")),
            always("tid", key("kalshi.trade")),
            always("px", number(Measure::SubjectPrice)),
            always("qty", number(Measure::SubjectQuantity)),
            always("delta", number(Measure::SubjectQuantity)),
            always("limit", number(named(stated("quantity", "limit price")))),
            always("volume", number(named(stated("quantity", "volume")))),
            always("pos", count()),
            always("excl", flag()),
            always("why", words()),
            always("bids", list(level())),
            always("asks", list(level())),
            always("legs", list(leg())),
        ])),
        outputs: vec![
            listed(
                "v.snapshot",
                0,
                VenueTemplate::BookSnapshot {
                    protocol: book(),
                    bids: side_of(0),
                    asks: side_of(1),
                    extent: ExtentSlot::Stated {
                        extent: BookExtent::Whole,
                    },
                },
            ),
            listed(
                "v.hidden",
                0,
                VenueTemplate::BookHidden { protocol: book() },
            ),
            listed(
                "v.level",
                0,
                VenueTemplate::LevelNow {
                    protocol: book(),
                    side: buy(),
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                },
            ),
            listed(
                "v.change",
                0,
                VenueTemplate::LevelChange {
                    protocol: book(),
                    side: SideSlot::Stated { side: Side::Sell },
                    price: the_number(0, 0),
                    by: the_number(0, 2),
                },
            ),
            listed(
                "v.inserted",
                0,
                VenueTemplate::RowInserted {
                    protocol: ranked(),
                    side: buy(),
                    position: row_at(),
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                },
            ),
            listed(
                "v.updated",
                0,
                VenueTemplate::RowUpdated {
                    protocol: ranked(),
                    side: buy(),
                    position: row_at(),
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                },
            ),
            listed(
                "v.deleted",
                0,
                VenueTemplate::RowDeleted {
                    protocol: ranked(),
                    side: buy(),
                    position: row_at(),
                },
            ),
            listed(
                "v.reset",
                0,
                VenueTemplate::RowsReset { protocol: ranked() },
            ),
            listed(
                "v.trade",
                1,
                VenueTemplate::Trade {
                    protocol: book(),
                    trade_id: code_at(1),
                    aggressor_side: buy(),
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                    legs: Opt::Some {
                        value: Legs {
                            list: 2,
                            each: LegSlots {
                                instrument: key_at(0, 0),
                                signed_qty: the_number(0, 0),
                                price: Opt::Some {
                                    value: the_number(0, 1),
                                },
                            },
                        },
                    },
                },
            ),
            listed(
                "v.fill",
                1,
                VenueTemplate::Fill {
                    interest: stated("order", "ord-1"),
                    account: stated("account", "acct-1"),
                    liquidity_role: Opt::Some {
                        value: stated("role", "maker"),
                    },
                    trade_id: code_at(1),
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                    delivered_legs: Opt::None,
                    spawned_interest: Opt::None,
                },
            ),
            listed(
                "v.step",
                0,
                VenueTemplate::InterestStep {
                    interest: stated("rfq", "rfq-1"),
                    protocol: stated("protocol", "rfq"),
                    step: stated("step", "created"),
                    account: Opt::None,
                    fields: vec![NamedSlot {
                        quantity: stated("quantity", "limit price"),
                        value: the_number(0, 3),
                    }],
                    deadline: Opt::None,
                    causing_act: Opt::None,
                    spawned_interest: Opt::None,
                },
            ),
            listed(
                "v.refusal",
                0,
                VenueTemplate::Refusal {
                    causing_act: CodeSlot::Stated {
                        code: code("act", "act-7"),
                    },
                    code: TextSlot::Stated {
                        stated: text("insufficient_balance"),
                    },
                    reason: words_at(0),
                },
            ),
            listed(
                "v.terms",
                0,
                VenueTemplate::ListingTerms {
                    params: vec![exclusive()],
                    trading_state: Opt::Some {
                        value: stated("status", "online"),
                    },
                },
            ),
            listed(
                "v.attested",
                0,
                VenueTemplate::Attestation {
                    projection: stated("quantity", "volume"),
                    value: the_number(0, 4),
                },
            ),
        ],
    };
    let frame = n_object(vec![
        ("mkt", n_text(market)),
        ("tid", n_text(trade)),
        ("px", n_text("0.55")),
        ("qty", n_text("25")),
        ("delta", n_text("-10")),
        ("limit", n_text("0.54")),
        ("volume", n_text("1250")),
        ("pos", n_number("0")),
        ("excl", n_flag(true)),
        ("why", n_text("the account holds too little")),
        (
            "bids",
            n_array(vec![n_array(vec![n_text("0.54"), n_text("100")])]),
        ),
        (
            "asks",
            n_array(vec![n_array(vec![n_text("0.56"), n_text("120")])]),
        ),
        (
            "legs",
            n_array(vec![n_object(vec![
                ("inst", n_text("KXBTC-YES")),
                ("sq", n_text("25")),
                ("px", n_text("0.55")),
            ])]),
        ),
    ]);
    (described, frame)
}

/// What a venue writes for a listing, every kind of it, with the listing and its trade under the
/// codes given.
pub fn venue_entries(market: &str, trade: &str) -> Vec<Given> {
    let (described, frame) = venue_with(market, trade);
    as_described(described, &frame)
}

/// A listing's terms, as its venue states them: `underlying`, the quantity the listing settles
/// on, and `expiry`, the instant it fixes, to the second, from a count of seconds; the two in the
/// order asked for, which a statement of terms means nothing by.
pub fn terms(market: &str, quantity: &str, expiry: &str, expiry_first: bool) -> Vec<Given> {
    let (described, frame) = terms_message(market, quantity, expiry, expiry_first);
    as_described(described, &frame)
}

pub fn terms_view(market: &str, quantity: &str, expiry: &str, expiry_first: bool) -> View {
    let (description, root) = terms_message(market, quantity, expiry, expiry_first);
    let flow = Flow::Received {
        origin: text("fixture venue"),
        channel: text("terms"),
    };
    let party = code("party", "fixture venue");
    let channel = Channel {
        flow: flow.clone(),
        party: party.clone(),
        telling: exact::description::Telling::Row { row: 0 },
        answers: false,
    };
    let descriptions =
        in_force(vec![channel], vec![description]).expect("the listing declaration row");
    let authority = writers(vec![Writes {
        kind: LogKind::Venue,
        registry: text("kalshi.mkt"),
        party,
        by: vec![licence()],
    }])
    .expect("the venue writes its listings");
    let view = View::under(descriptions, authority, Terms::none());
    let arrived = Arrived::from_delivered(
        Mag::zero(),
        flow,
        Opt::Some { value: Mag::zero() },
        crate::common::stamp(1),
        Writer {
            run: Mag::zero(),
            clock: BootClock {
                host: text("fixture host"),
                boot: text("fixture boot"),
                clock: text("fixture clock"),
            },
        },
        Opt::None,
        Opt::None,
        Projected::Tree { root },
    );
    let Applied::After { now, .. } = view.apply(arrived) else {
        panic!("the declaration arrived at the view's cut");
    };
    now
}

fn terms_message(
    market: &str,
    quantity: &str,
    expiry: &str,
    expiry_first: bool,
) -> (Description, Node) {
    let underlying = ParamSlot {
        quantity: stated("term", "underlying"),
        value: ValueSlot::Quantity {
            quantity: stated("quantity", quantity),
        },
    };
    let fixes_at = ParamSlot {
        quantity: stated("term", "expiry"),
        value: ValueSlot::Instant {
            at: InstantAt { out: 0, at: 0 },
        },
    };
    let params = if expiry_first {
        vec![fixes_at, underlying]
    } else {
        vec![underlying, fixes_at]
    };
    let described = Description {
        request: Opt::None,
        message: Group {
            shape: object(vec![
                always("mkt", key("kalshi.mkt")),
                always("expiry", epoch_seconds()),
            ]),
            instants: vec![seconds_at("venue", 0)],
        },
        outputs: vec![output(
            "v.terms",
            0,
            Opt::None,
            Template::Venue {
                listing: key_at(0, 0),
                entry: VenueTemplate::ListingTerms {
                    params,
                    trading_state: Opt::None,
                },
            },
        )],
    };
    let frame = n_object(vec![("mkt", n_text(market)), ("expiry", n_number(expiry))]);
    (described, frame)
}

/// One publisher's report of a quantity, in dollars per coin, valid at the message's own time, a
/// count of seconds.
pub fn report_at(party: &str, quantity: &str, value: &str, seconds: &str) -> Vec<Given> {
    let described = Description {
        request: Opt::None,
        message: Group {
            shape: object(vec![
                always("id", key("pub.id")),
                always(
                    "px",
                    number(Measure::Stated {
                        numerator: dollars(),
                        denominator: per_coin(),
                    }),
                ),
                always("ts", epoch_seconds()),
            ]),
            instants: vec![seconds_at("publisher", 1)],
        },
        outputs: vec![output(
            "pub.number",
            0,
            at_instant(0),
            Template::Publisher {
                party: stated("party", party),
                quantity: stated("quantity", quantity),
                entry: ReportTemplate::Number {
                    value: the_number(0, 0),
                    in_unit: UnitSlot {
                        numerator: dollars(),
                        denominator: per_coin(),
                    },
                    revises: Opt::None,
                },
            },
        )],
    };
    let frame = n_object(vec![
        ("id", n_text("p1")),
        ("px", n_text(value)),
        ("ts", n_number(seconds)),
    ]);
    as_described(described, &frame)
}

/// What a keeper writes of an account in dollars: a posting to its balance, with the balance
/// it leaves, and the keeper's own statement of that balance. The posting's amount is read in
/// `posted_in`, and the description is a row where that is an amount of dollars and not
/// otherwise.
pub fn keeper(posted_in: Measure) -> Description {
    let kept = |registry: &str, key: usize, entry: KeeperTemplate| {
        output(
            registry,
            key,
            Opt::None,
            Template::Keeper {
                account: key_at(0, 0),
                entry,
            },
        )
    };
    Description {
        request: Opt::None,
        message: group(object(vec![
            always("acct", key("account")),
            always("cause", key("cause")),
            always("amt", number(posted_in)),
            always("bal", number(amount_of(usd()))),
        ])),
        outputs: vec![
            kept(
                "k.posting",
                1,
                KeeperTemplate::Posting {
                    term: ProvisionSlot {
                        source: stated("source", "fee.schedule"),
                        locator: TextSlot::Stated {
                            stated: text("section 2"),
                        },
                    },
                    cause: code_at(1),
                    asset: usd(),
                    target: TargetSlot::Balance,
                    posted: the_number(0, 0),
                    resulting_balance: Opt::Some {
                        value: the_number(0, 1),
                    },
                },
            ),
            kept(
                "k.attested",
                0,
                KeeperTemplate::Attestation {
                    projection: stated("quantity", "balance"),
                    asset: usd(),
                    valuation_basis: stated("quantity", "cash"),
                    value: the_number(0, 1),
                    in_unit: unit_of(usd()),
                    prospective_act: Opt::None,
                },
            ),
        ],
    }
}

fn keeper_frame() -> Node {
    n_object(vec![
        ("acct", n_text("ACCT-MAIN")),
        ("cause", n_text("fill-99")),
        ("amt", n_text("-0.55")),
        ("bal", n_text("154.90")),
    ])
}

/// The issuer of a source: a version issued, and a version withdrawn.
fn issuer() -> (Description, Node) {
    let version = || VersionSlot {
        source: key_at(0, 0),
        digest: DigestAt { out: 0, at: 0 },
    };
    let issued = |registry: &str, entry: IssuerTemplate| {
        output(
            registry,
            0,
            at_instant(0),
            Template::Issuer {
                source: key_at(0, 0),
                entry,
            },
        )
    };
    let described = Description {
        request: Opt::None,
        message: Group {
            shape: object(vec![
                always("src", key("source")),
                always("dig", token(Binding::Digest)),
                always("ts", epoch_seconds()),
            ]),
            instants: vec![seconds_at("issuer", 0)],
        },
        outputs: vec![
            issued(
                "iss.issued",
                IssuerTemplate::VersionIssued {
                    version: version(),
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            ),
            issued(
                "iss.withdrawn",
                IssuerTemplate::Withdrawn {
                    version: version(),
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            ),
        ],
    };
    let frame = n_object(vec![
        ("src", n_text("kalshi.rules")),
        (
            "dig",
            Node::Text {
                bytes: Text::from_bytes(&[0x3cu8; 32]),
            },
        ),
        ("ts", n_number("1798070500")),
    ]);
    (described, frame)
}

/// The parties to an agreement: a role assigned, and the agreement ended.
fn parties() -> (Description, Node) {
    let agreed = |registry: &str, entry: PartiesTemplate| {
        output(
            registry,
            0,
            at_instant(0),
            Template::Parties {
                agreement: key_at(0, 0),
                entry,
            },
        )
    };
    let described = Description {
        request: Opt::None,
        message: Group {
            shape: object(vec![
                always("ag", key("agreement")),
                always("ts", epoch_seconds()),
            ]),
            instants: vec![seconds_at("parties", 0)],
        },
        outputs: vec![
            agreed(
                "par.role",
                PartiesTemplate::RoleAssigned {
                    role: stated("role", "clearing house"),
                    party: stated("party", "OCC"),
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            ),
            agreed(
                "par.ended",
                PartiesTemplate::Ended {
                    effective_at: InstantAt { out: 0, at: 0 },
                },
            ),
        ],
    };
    let frame = n_object(vec![
        ("ag", n_text("KXBTC-15M")),
        ("ts", n_number("1798070600")),
    ]);
    (described, frame)
}

/// One entry for every line of the kernel's tables of entries, each with the mechanism that
/// writes it: 3 of a publisher, 5 of the holder of a power, 12 of a venue, 2 of a keeper, 2 of
/// an issuer and 2 of the parties to an agreement.
pub fn six_mechanisms() -> Vec<(&'static str, Given)> {
    let (publisher, publisher_frame) = publisher();
    let (power, power_frame) = power();
    let (venue, venue_frame) = venue_with("KXBTC-15M", "tr-99");
    let (issuer, issuer_frame) = issuer();
    let (parties, parties_frame) = parties();
    let mut entries: Vec<(&'static str, Given)> = Vec::new();
    for (mechanism, described, frame) in [
        ("publisher", publisher, publisher_frame),
        ("power", power, power_frame),
        ("venue", venue, venue_frame),
        ("keeper", keeper(amount_of(usd())), keeper_frame()),
        ("issuer", issuer, issuer_frame),
        ("parties", parties, parties_frame),
    ] {
        for entry in as_described(described, &frame) {
            entries.push((mechanism, entry));
        }
    }
    entries
}
