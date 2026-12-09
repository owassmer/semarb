//! What the custodian's live run carries of what the desk records the markets by, and what the run
//! is owed: the desk keeps the run carrying its whole recording set ([`intake::recording`]), from
//! the tape alone, on the connections the run states it opens.
//!
//! The set names no connection; the run states each connection it opens, and the desk asks each
//! act on the run's connections of its channel: a subscription on every one, so what the origin
//! streams is carried on each of them at once, and an exchange on one, the connection the act has
//! lapsed on least (the first the run stated, where none), so a read that cannot be carried on one
//! connection is asked next on another. An act is asked only once the run has stated a connection
//! of its channel.
//!
//! Each act on a connection is carried, owed, or not to be asked again in the run. It is carried
//! from its instruction's admission: while it awaits its tie and its use; once its write went
//! whole, an exchange for the rest of the run (it was asked and answered), and a subscription for
//! as long as the stream it went on is open. It is owed where the run has admitted no instruction
//! of it, and again where its instruction lapsed without carrying it (its deadline passed untied,
//! its tie came late, its right was withheld or its write failed, its deadline could never be
//! met) or where its subscription's stream ended.
//!
//! An act owed again waits first: not at all after a subscription that stayed open a minute or
//! more, and otherwise for a wait that doubles with each lapse in a row, from a second to ten
//! minutes, so an act the run cannot carry costs a few instructions an hour and no more. An act the
//! fold refuses is not asked again in the run, since its claim's law does not hold of it and asking
//! again would not change that.
//!
//! A list the desk reads whole (`READ_WHOLE`) is asked page after page, as its row states its
//! paging ([`intake::recording::Paged`]): once the view files a page of it, the act that asks the
//! list's next page (the act of the list's own selection, with the cursor the latest page of its
//! chain returned put at the cursor's place) joins the set, in the scope the list's first page was
//! asked in, and is owed like any other exchange, until a page at which the list ends. Where a
//! list's chain stands, and that it was read whole, is the view's to say ([`View::going_on`],
//! [`View::coverage`]), not the desk's. Every other list the set asks is read to its first page.
//! A request of a page is carried once the view files the page it asks; the reply that files none,
//! or the end of its stream first, lapses it, and it is asked again after the wait.
//!
//! The books the decision reads are those of every market of every event that lists more than
//! one, since a ticker comes only for a market that changed and most legs of an event are quiet:
//! the keeper takes each market's event from the market terms the records give, and asks the books
//! in batches ([`Carried::books`]), one at a time, each once Kalshi has answered the one before it
//! with a whole book of each of its markets, or a while has passed.

use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

use exact::evidence::selection_of;
use exact::history::{BookExtent, VenueEntry, Written};
use exact::instruct::{Intent, Returned};
use exact::num::Mag;
use exact::opt::Opt;
use exact::schema::{Digest, ParamValue};
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{Gave, Held, Judged, Verdict, View};
use intake::fold::Took;
use intake::recording::{Act, Opens, Paged};
use intake::statement;
use tape::record::What;

/// How long a subscription stays open for its end to count as no lapse.
const LIVED: Duration = Duration::from_secs(60);

/// The longest an act owed again waits.
const LONGEST: Duration = Duration::from_secs(600);

/// A connection of the live run's to a channel: the server it goes to, by the host and port it
/// connects to, and its ordinal among the run's connections to that server on the channel.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Connection {
    pub server: String,
    pub ordinal: u64,
}

/// An act of the set, by what it is apart from the connection it goes on: the origin and channel
/// it goes on, the key it goes under or none, and its frame's bytes.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Asked {
    origin: String,
    channel: String,
    credential: Option<String>,
    frame: Vec<u8>,
}

impl Asked {
    fn of(wanted: &Wanted) -> Asked {
        Asked {
            origin: wanted.origin.clone(),
            channel: wanted.act.channel.clone(),
            credential: wanted.credential.clone(),
            frame: statement::bytes_of(&wanted.act.frame),
        }
    }
}

/// An act on a connection, by what it is.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    asked: Asked,
    connection: Connection,
}

/// Why an act the view keeps has no key here.
enum Unkeyed {
    /// A name of it is not text.
    NotText,
    /// Its connection's ordinal is wider than a word.
    WideOrdinal,
}

/// A name the kernel holds as bytes, as the text it is.
fn written(text: &Text) -> Result<String, Unkeyed> {
    String::from_utf8(text.bytes().to_vec()).map_err(|_| Unkeyed::NotText)
}

impl Key {
    /// The key of an act of the recording set, in its scope, on a connection.
    fn of(wanted: &Wanted, connection: &Connection) -> Key {
        Key {
            asked: Asked::of(wanted),
            connection: connection.clone(),
        }
    }

    /// The key of an act the view keeps, where each of its names is text and its connection's
    /// ordinal fits a word.
    fn of_intent(intent: &Intent) -> Result<Key, Unkeyed> {
        let ordinal = match &intent.connection.ordinal {
            Mag::Small { value } => *value,
            Mag::Wide { .. } => return Err(Unkeyed::WideOrdinal),
        };
        Ok(Key {
            asked: Asked {
                origin: written(&intent.origin)?,
                channel: written(&intent.channel)?,
                credential: match &intent.credential {
                    Opt::Some { value } => Some(written(value)?),
                    Opt::None => None,
                },
                frame: statement::bytes_of(&intent.frame),
            },
            connection: Connection {
                server: written(&intent.connection.server)?,
                ordinal,
            },
        })
    }
}

/// An act of the recording set, in the scope it is asked under.
#[derive(Clone)]
pub struct Wanted {
    pub origin: String,
    pub credential: Option<String>,
    pub act: Act,
}

/// An act the run is owed, and the connection it is owed on.
#[derive(Clone)]
pub struct Owed {
    pub wanted: Wanted,
    pub connection: Connection,
}

/// Where an act on a connection stands in the live run.
#[derive(Clone, PartialEq, Eq)]
enum Carriage {
    /// Its instruction awaits its tie or its use.
    Awaiting { instruction: Digest },
    /// Its write went whole on this stream: a request of a page of a list, awaiting the reply
    /// that is the next whole unit the stream receives.
    Answering { stream: u64 },
    /// Its write went whole: an exchange, asked and answered in the run (a request of a page,
    /// answered with the page it asks).
    Asked,
    /// Its write went whole on this stream, which is open: a subscription, open since then.
    Open { stream: u64, since: Instant },
    /// Owed again from this instant, after the lapses counted for it.
    Lapsed { from: Instant },
    /// The fold refused its instruction: not asked again in the run.
    Refused,
}

/// What the live run carries of the recording set, and what it is owed.
#[derive(Default)]
pub struct Carried {
    /// The acts of the set, by what they are.
    wanted: BTreeMap<Asked, Wanted>,
    /// The act each instruction of the run is of, by the instruction's identity in hexadecimal.
    instructions: BTreeMap<Vec<u8>, Key>,
    /// Where each act on each connection stands.
    standing: BTreeMap<Key, Carriage>,
    /// The lapses in a row of each act on each connection.
    lapses: BTreeMap<Key, u32>,
    /// The subscriptions open on each stream, by the place of its opening.
    on_stream: BTreeMap<u64, BTreeSet<Key>>,
    /// The connections the live run has stated it opens, by origin and channel, in the order it
    /// stated them.
    connections: BTreeMap<(String, String), Vec<Connection>>,
    /// How many of the pages the view holds have been taken for the next page they ask.
    pages_seen: usize,
    /// The request of a page awaiting its reply on each stream, by the place of the stream's
    /// opening: one at a time, since a connection carries one exchange at a time.
    answering: BTreeMap<u64, Key>,
    /// The markets each event lists, by the event's code, as the market terms the records gave
    /// state them (a market names its own event).
    markets_of: BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>>,
    /// The markets whose whole book the venue has stated in the run.
    whole: BTreeSet<Vec<u8>>,
    /// The markets a batch of books has asked already.
    books_asked: BTreeSet<Vec<u8>>,
    /// The batch of books asked last and when, while Kalshi may not yet have answered it.
    books_pending: Option<(Vec<Vec<u8>>, Instant)>,
}

/// The registries of Kalshi's markets and events, as the market terms name them.
const MARKET: &[u8] = b"kalshi market";
const EVENT: &[u8] = b"kalshi event";

/// The most markets one batch of books names.
const BATCH: usize = 1_000;

/// How long a batch of books waits for Kalshi's answer before the next is asked.
const ANSWER: Duration = Duration::from_secs(10);

/// A stream's place, as a natural number the kernel holds; none past 64 bits.
fn place(stream: &Mag) -> Option<u64> {
    match stream {
        Mag::Small { value } => Some(*value),
        Mag::Wide { .. } => None,
    }
}

/// The lists the desk reads whole, each by the request row that asks it and the one value its
/// selection holds at each member named (any value at the members not named): those the funded
/// decision reads, every open event Kalshi lists with the markets listed in it, and every open
/// market of Kalshi's that is no combination of others. The loop to the first trade closes first
/// (delta's ordering of 9 December), so every other list the recording set asks (unopened, paused,
/// closed and settled listings, and Kalshi's combinations) is read to its first page alone, until a
/// law that reads it whole is stated here.
const READ_WHOLE: &[(&str, &[(&str, &str)])] = &[
    (
        "kalshi_rest_get_events.GetEvents.request",
        &[("status", "open"), ("with_nested_markets", "true")],
    ),
    (
        "kalshi_rest_get_markets.GetMarkets.request",
        &[("status", "open"), ("mve_filter", "exclude")],
    ),
];

/// Whether the list a request row asks with this selection is one the desk reads whole.
fn read_whole(row: &str, selection: &Node) -> bool {
    READ_WHOLE.iter().any(|(request, holds)| {
        *request == row
            && holds
                .iter()
                .all(|(key, value)| holds_one(selection, key, value))
    })
}

/// Whether a selection holds one value at a member: the member is there and holds that value
/// alone, as a request's query holds a value, a list of one text.
fn holds_one(selection: &Node, key: &str, value: &str) -> bool {
    match member_of(selection, key) {
        Some(Node::Array { items }) => {
            if let [Node::Text { bytes }] = items.as_slice() {
                bytes.bytes() == value.as_bytes()
            } else {
                false
            }
        }
        Some(
            Node::Object { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null,
        )
        | None => false,
    }
}

/// What an object holds under a key: none where it is no object or holds no member of the key.
fn member_of<'a>(node: &'a Node, key: &str) -> Option<&'a Node> {
    match node {
        Node::Object { members } => members
            .iter()
            .find(|member| member.key.bytes() == key.as_bytes())
            .map(|member| &member.value),
        Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => None,
    }
}

/// What a frame holds at a path of keys.
fn at<'a>(node: &'a Node, path: &[String]) -> Option<&'a Node> {
    path.iter().try_fold(node, |node, key| member_of(node, key))
}

/// The selection an act of a paged list asks, as a page of the list files it: none where its
/// frame holds no object at the place its cursor is asked under.
fn selection(act: &Act, paged: &Paged) -> Option<Node> {
    let (cursor, holder) = paged.cursor.split_last()?;
    match at(&act.frame, holder)? {
        Node::Object { members } => {
            Some(selection_of(members, &Text::from_bytes(cursor.as_bytes())))
        }
        Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => None,
    }
}

/// A frame with a value at a path of keys: the member there replaced, or put after its object's
/// other members where it holds none; none where the path passes through what is no object, or
/// through a member that is not there.
fn with_at(node: &Node, path: &[String], value: Node) -> Option<Node> {
    let Some((key, rest)) = path.split_first() else {
        return Some(value);
    };
    let Node::Object { members } = node else {
        return None;
    };
    let mut out: Vec<Member> = Vec::with_capacity(members.len() + 1);
    let mut placing = Some(value);
    for member in members {
        if member.key.bytes() == key.as_bytes() {
            if let Some(value) = placing.take() {
                out.push(Member {
                    key: member.key.clone(),
                    value: with_at(&member.value, rest, value)?,
                });
                continue;
            }
        }
        out.push(Member {
            key: member.key.clone(),
            value: member.value.clone(),
        });
    }
    if let Some(value) = placing {
        if !rest.is_empty() {
            return None;
        }
        out.push(Member {
            key: Text::from_bytes(key.as_bytes()),
            value,
        });
    }
    Some(Node::Object { members: out })
}

impl Carried {
    /// Add acts to the recording set, as the run states the scopes they are asked under.
    pub fn want(&mut self, set: Vec<Wanted>) {
        for wanted in set {
            self.wanted.insert(Asked::of(&wanted), wanted);
        }
    }

    /// Whether an act on a connection is owed now: no instruction of it is in the run, or it
    /// lapsed and its wait has passed.
    fn owes(&self, key: &Key, now: Instant) -> bool {
        match self.standing.get(key) {
            None => true,
            Some(Carriage::Lapsed { from }) => now >= *from + self.wait(key),
            Some(
                Carriage::Awaiting { .. }
                | Carriage::Answering { .. }
                | Carriage::Asked
                | Carriage::Open { .. }
                | Carriage::Refused,
            ) => false,
        }
    }

    /// The lapses in a row of an act on a connection.
    fn lapses_of(&self, key: &Key) -> u32 {
        match self.lapses.get(key) {
            Some(lapses) => *lapses,
            None => 0,
        }
    }

    /// The acts the run is owed now, each on its connection: a subscription on every connection
    /// the run has stated of its channel, and an exchange on the one it has lapsed on least, where
    /// it is carried on none.
    pub fn owed(&self, now: Instant) -> Vec<Owed> {
        let mut owed = Vec::new();
        for wanted in self.wanted.values() {
            let channel = (wanted.origin.clone(), wanted.act.channel.clone());
            let Some(connections) = self.connections.get(&channel) else {
                continue;
            };
            match wanted.act.opens {
                Opens::Subscription => {
                    for connection in connections {
                        if self.owes(&Key::of(wanted, connection), now) {
                            owed.push(Owed {
                                wanted: wanted.clone(),
                                connection: connection.clone(),
                            });
                        }
                    }
                }
                Opens::Exchange => {
                    let carried_somewhere = connections.iter().any(|connection| {
                        matches!(
                            self.standing.get(&Key::of(wanted, connection)),
                            Some(
                                Carriage::Awaiting { .. }
                                    | Carriage::Answering { .. }
                                    | Carriage::Asked
                                    | Carriage::Open { .. }
                                    | Carriage::Refused
                            )
                        )
                    });
                    if carried_somewhere {
                        continue;
                    }
                    let least = connections
                        .iter()
                        .min_by_key(|connection| self.lapses_of(&Key::of(wanted, connection)));
                    if let Some(connection) = least {
                        if self.owes(&Key::of(wanted, connection), now) {
                            owed.push(Owed {
                                wanted: wanted.clone(),
                                connection: connection.clone(),
                            });
                        }
                    }
                }
            }
        }
        owed
    }

    /// The desk instructed an act on a connection: it awaits its instruction's admission, tie and
    /// use.
    pub fn instructed(&mut self, instruction: Digest, owed: &Owed) {
        let key = Key::of(&owed.wanted, &owed.connection);
        self.instructions
            .insert(instruction.lower_hex(), key.clone());
        self.standing
            .insert(key, Carriage::Awaiting { instruction });
    }

    /// The act whose standing instruction this is, where it stands awaiting it.
    fn awaiting(&self, instruction: &Digest) -> Option<Key> {
        let key = self.instructions.get(&instruction.lower_hex())?;
        match self.standing.get(key) {
            Some(Carriage::Awaiting {
                instruction: awaited,
            }) if awaited == instruction => Some(key.clone()),
            Some(_) | None => None,
        }
    }

    /// How long an act owed again waits, after its lapses in a row.
    fn wait(&self, key: &Key) -> Duration {
        match self.lapses_of(key) {
            0 => Duration::ZERO,
            // A second after the first lapse, doubling with each, up to the longest: 2^10 seconds
            // is past it already.
            lapses => Duration::from_secs(1u64 << (lapses - 1).min(10)).min(LONGEST),
        }
    }

    /// The act lapsed without being carried: owed again once its wait has passed.
    fn lapsed(&mut self, key: Key, now: Instant) {
        let lapses = self.lapses.entry(key.clone()).or_insert(0);
        *lapses = lapses
            .checked_add(1)
            .expect("lapses are counted in 32 bits");
        self.standing.insert(key, Carriage::Lapsed { from: now });
    }

    /// What one record of the live run, as the fold took it, does to what the run carries; `view`
    /// is the fold's view after the record.
    pub fn took(&mut self, what: &What, took: &Took, view: &View, now: Instant) {
        // The next whole unit a stream receives after a request of a page is its reply: the
        // request is carried where the view filed the page it asks, and lapsed otherwise.
        if let (What::Received { stream, .. }, Took::Gave { .. }) = (what, took) {
            if let Some(key) = self.answering.remove(&stream.0 .0) {
                let pages = view.pages();
                let filed = pages
                    .get(self.pages_seen..)
                    .is_some_and(|filed| filed.iter().any(|page| self.asks(&key, page)));
                if filed {
                    self.lapses.insert(key.clone(), 0);
                    self.standing.insert(key, Carriage::Asked);
                } else {
                    self.lapsed(key, now);
                }
            }
        }
        // A stream's end lapses the request of a page awaiting its reply there, and ends every
        // subscription open on it.
        if let What::Ended { stream, .. } = what {
            if let Some(key) = self.answering.remove(&stream.0 .0) {
                self.lapsed(key, now);
            }
            if let Some(keys) = self.on_stream.remove(&stream.0 .0) {
                for key in keys {
                    let lived = matches!(
                        self.standing.get(&key),
                        Some(Carriage::Open { since, .. }) if now.duration_since(*since) >= LIVED
                    );
                    if lived {
                        self.lapses.insert(key.clone(), 0);
                        self.standing.insert(key, Carriage::Lapsed { from: now });
                    } else {
                        self.lapsed(key, now);
                    }
                }
            }
        }
        let expired: &[Digest] = match took {
            Took::Gave { expired, .. }
            | Took::Carried { expired, .. }
            | Took::Custody { expired, .. } => expired.as_slice(),
            Took::NotAfter => &[],
        };
        if let Took::Gave { gave, .. } = took {
            self.gave(gave, view, now);
        }
        for instruction in expired {
            if let Some(key) = self.awaiting(instruction) {
                self.lapsed(key, now);
            }
        }
        self.paged(view);
    }

    /// What the venue stated of its listings: the event each market's terms name, and each market
    /// whose whole book it stated.
    fn listed(&mut self, held: &[Held]) {
        for one in held {
            let Written::Venue { listing, entry } = &one.stated().occurrence().written else {
                continue;
            };
            if let VenueEntry::ListingTerms { params, .. } = entry {
                if listing.id().registry() != MARKET {
                    continue;
                }
                for param in params {
                    let ParamValue::Agreement { agreement } = &param.value else {
                        continue;
                    };
                    let names_its_event = param.quantity.id().registry() == b"term"
                        && param.quantity.id().code() == b"event"
                        && agreement.id().registry() == EVENT;
                    if names_its_event {
                        self.markets_of
                            .entry(agreement.id().code().to_vec())
                            .or_default()
                            .insert(listing.id().code().to_vec());
                    }
                }
            } else if let VenueEntry::BookSnapshot {
                extent: BookExtent::Whole,
                ..
            } = entry
            {
                self.whole.insert(listing.id().code().to_vec());
            }
        }
    }

    /// The next batch of books to ask, where one is due: the markets of every event that lists
    /// more than one, not asked yet, at most [`BATCH`] of them, once Kalshi has answered the batch
    /// before (a whole book stated for each of its markets) or [`ANSWER`] has passed since it was
    /// asked. Each market by its ticker's bytes.
    pub fn books(&mut self, now: Instant) -> Option<Vec<Vec<u8>>> {
        if let Some((markets, since)) = &self.books_pending {
            let answered = markets.iter().all(|market| self.whole.contains(market));
            if !answered && now < *since + ANSWER {
                return None;
            }
        }
        let batch: Vec<Vec<u8>> = self
            .markets_of
            .values()
            .filter(|markets| markets.len() > 1)
            .flatten()
            .filter(|market| !self.books_asked.contains(*market))
            .take(BATCH)
            .cloned()
            .collect();
        if batch.is_empty() {
            return None;
        }
        self.books_asked.extend(batch.iter().cloned());
        self.books_pending = Some((batch.clone(), now));
        Some(batch)
    }

    /// Whether an act of the set asks this page: its list's reply row and selection, and the
    /// cursor it asks (none where its frame asks none).
    fn asks(&self, key: &Key, page: &exact::evidence::Page) -> bool {
        let Some(wanted) = self.wanted.get(&key.asked) else {
            return false;
        };
        let Some(paged) = wanted.act.paged.as_ref() else {
            return false;
        };
        let cursor = match at(&wanted.act.frame, &paged.cursor) {
            Some(Node::Array { items }) => {
                let [Node::Text { bytes }] = items.as_slice() else {
                    return false;
                };
                Opt::Some {
                    value: bytes.clone(),
                }
            }
            Some(
                Node::Object { .. }
                | Node::Text { .. }
                | Node::Number { .. }
                | Node::Flag { .. }
                | Node::Null,
            ) => return false,
            None => Opt::None,
        };
        page.row == paged.reply
            && page.asked == cursor
            && selection(&wanted.act, paged).as_ref() == Some(&page.selection)
    }

    /// The next page of each list a page the view filed since the last record goes on, where the
    /// desk reads the list whole: the act that asks it joins the set, in the scope the list's
    /// first page was asked in. It is the act of the list's own selection, with the cursor the
    /// latest page of the list's chain returned put at the place its request asks the cursor at.
    fn paged(&mut self, view: &View) {
        let pages = view.pages();
        let mut next: Vec<Wanted> = Vec::new();
        while self.pages_seen < pages.len() {
            let page = &pages[self.pages_seen];
            self.pages_seen += 1;
            let Opt::Some { value: cursor } = view.going_on(page.row, &page.selection) else {
                continue;
            };
            let asking = self.wanted.values().find_map(|wanted| {
                let paged = wanted.act.paged.as_ref()?;
                let its = paged.reply == page.row
                    && selection(&wanted.act, paged).as_ref() == Some(&page.selection);
                its.then_some((wanted, paged))
            });
            let Some((wanted, paged)) = asking else {
                continue;
            };
            if !read_whole(&wanted.act.row, &page.selection) {
                continue;
            }
            let asked = Node::Array {
                items: vec![Node::Text { bytes: cursor }],
            };
            let Some(frame) = with_at(&wanted.act.frame, &paged.cursor, asked) else {
                continue;
            };
            next.push(Wanted {
                origin: wanted.origin.clone(),
                credential: wanted.credential.clone(),
                act: Act {
                    frame,
                    ..wanted.act.clone()
                },
            });
        }
        self.want(next);
    }

    /// What a frame of the desk's own channels gave the view.
    fn gave(&mut self, gave: &Gave, view: &View, now: Instant) {
        match gave {
            Gave::Instructed {
                instruction,
                judged,
            } => match judged {
                Judged::Admitted => {
                    let Some(act) = view.act(instruction) else {
                        return;
                    };
                    let Ok(key) = Key::of_intent(act.act()) else {
                        return;
                    };
                    self.instructions
                        .insert(instruction.lower_hex(), key.clone());
                    self.standing.insert(
                        key,
                        Carriage::Awaiting {
                            instruction: instruction.clone(),
                        },
                    );
                }
                Judged::Refused { why: _ } => {
                    if let Some(key) = self.awaiting(instruction) {
                        self.standing.insert(key, Carriage::Refused);
                    }
                }
                Judged::Unmeetable => {
                    if let Some(key) = self.awaiting(instruction) {
                        self.lapsed(key, now);
                    }
                }
                Judged::Again => {}
            },
            Gave::Tied { tie, verdict } => match verdict {
                Verdict::Late | Verdict::NotAwaited => {
                    if let Some(key) = self.awaiting(&tie.instruction) {
                        self.lapsed(key, now);
                    }
                }
                Verdict::Eligible { .. } => {}
            },
            Gave::Attempted { attempt, .. } => {
                let Some(key) = self.awaiting(&attempt.instruction) else {
                    return;
                };
                match &attempt.returned {
                    Returned::Whole { .. } => {
                        let subscribes = self
                            .wanted
                            .get(&key.asked)
                            .is_some_and(|wanted| wanted.act.opens == Opens::Subscription);
                        match (subscribes, place(&attempt.stream)) {
                            (true, Some(stream)) => {
                                self.on_stream
                                    .entry(stream)
                                    .or_default()
                                    .insert(key.clone());
                                self.standing
                                    .insert(key, Carriage::Open { stream, since: now });
                            }
                            (true, None) => self.lapsed(key, now),
                            (false, stream) => {
                                let pages = self
                                    .wanted
                                    .get(&key.asked)
                                    .is_some_and(|wanted| wanted.act.paged.is_some());
                                let filed = view.pages().iter().any(|page| self.asks(&key, page));
                                match (pages, filed, stream) {
                                    // A request of a page whose page the view does not yet
                                    // hold awaits its reply on its stream.
                                    (true, false, Some(stream)) => {
                                        self.answering.insert(stream, key.clone());
                                        self.standing.insert(key, Carriage::Answering { stream });
                                    }
                                    (true, false, None) | (true, true, _) | (false, _, _) => {
                                        self.lapses.insert(key.clone(), 0);
                                        self.standing.insert(key, Carriage::Asked);
                                    }
                                }
                            }
                        }
                    }
                    Returned::Failed { .. } => self.lapsed(key, now),
                }
            }
            Gave::Withheld { withhold, .. } => {
                if let Some(key) = self.awaiting(&withhold.instruction) {
                    self.lapsed(key, now);
                }
            }
            Gave::Opening { opening } => {
                let ordinal = match &opening.connection.ordinal {
                    Mag::Small { value } => *value,
                    Mag::Wide { .. } => return,
                };
                let (Ok(origin), Ok(channel), Ok(server)) = (
                    written(&opening.origin),
                    written(&opening.channel),
                    written(&opening.connection.server),
                ) else {
                    return;
                };
                let stated = self.connections.entry((origin, channel)).or_default();
                let connection = Connection { server, ordinal };
                if !stated.contains(&connection) {
                    stated.push(connection);
                }
            }
            Gave::World { held } => self.listed(held),
            Gave::Holding { .. } | Gave::Word { .. } | Gave::Owed { .. } => {}
        }
    }
}
