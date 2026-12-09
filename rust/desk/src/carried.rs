//! What the custodian's live run carries of what the desk records the markets by, and what the run
//! is owed: the desk keeps the run carrying its whole recording set ([`intake::recording`]), every
//! page of every list the set asks, and every act a record's names make derivable, from the tape
//! alone, on the connections the run states it opens.
//!
//! The set names no connection; the run states each connection it opens, and the desk asks each
//! act on the run's connections of its channel: a subscription on every one, so what the origin
//! streams is carried on each of them at once, and an exchange on one, the connection the act has
//! lapsed on least (the first the run stated, where none), so a read that cannot be carried on one
//! connection is asked next on another. An act is asked only once the run has stated a connection
//! of its channel. A connection carries one exchange at a time, as an HTTP/1.1 connection does: an
//! exchange is owed on it only once the one before it there has its outcome, so no instruction
//! waits at the custodian behind another of the same connection, and acts are owed on each
//! connection in the order they became owed.
//!
//! Each act on a connection is owed, carried, or not to be asked again in the run, and which one
//! each fact of the tape decides, never a wait the desk chose. It is carried from its
//! instruction's admission while it awaits its tie and its use; a subscription then for as long as
//! the stream it went on is open; an exchange until the view says what came of it
//! ([`View::outcome`]): obtained, carried for the rest of the run; refused, never asked again (a
//! request of a page refused starts its list over); or lapsed, owed again at once. A lapse of any
//! cause is owed again at once (its answer's status, its stream's end, its write's failure, its
//! deadline's passing, a withhold as late): what a venue's budget makes an act wait for is the
//! custodian's to hold, since the budget is the account's and every process's sends draw on it.
//! An act the fold refuses, or the custodian withholds as out of its run's scope, is not asked
//! again in the run, since asking again would not change that.
//!
//! Every list the set asks is asked page after page, as its row states its paging
//! ([`intake::recording::Paged`]): once the view files a page of it, the act that asks the list's
//! next page (the act of the list's own selection, with the value the view says the list goes on
//! from put at its paging's place, a cursor or an offset) joins the acts owed, in the scope the
//! list was asked in, until a page at which the list ends. Where a list's chain stands, and that it
//! was read whole, is the view's to say ([`View::going_on`], [`View::coverage`]), not the desk's.
//!
//! A row whose frame waits on names (a place its meaning reads as a key of a registry, as
//! [`intake::recording::Waiting`] names it) is asked with every name the records give in that
//! registry, from every entry the fold files: once per name, or, for a row whose key places read
//! several registries, once per entry that names one name in each of them together. A name is
//! given to its row once in the run. A subscription's next batch waits until the venue has stated
//! each name of the batch before on a subscription's stream, which is its answer to that batch.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::evidence::{selection_of, PageSelection};
use exact::history::{ExerciseEntry, KeeperEntry, PartiesEntry, RailEntry, VenueEntry, Written};
use exact::instruct::{Intent, Returned, Why};
use exact::num::Mag;
use exact::opt::Opt;
use exact::schema::{Digest, ParamValue};
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{Gave, Held, Judged, Outcome, Verdict, View};
use intake::fold::{NotACatalog, Took};
use intake::recording::{self, Act, Catalog, Opens, Paged, PagedBy, Waiting};
use intake::statement;
use tape::record::What;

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

/// A connection of one channel of one origin: what carries the acts owed on it, in order.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Line {
    origin: String,
    channel: String,
    connection: Connection,
}

impl Key {
    fn line(&self) -> Line {
        Line {
            origin: self.asked.origin.clone(),
            channel: self.asked.channel.clone(),
            connection: self.connection.clone(),
        }
    }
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
    /// Owed on this connection, in its line's order.
    Owed,
    /// Its instruction awaits its tie or its use.
    Awaiting { instruction: Digest },
    /// Its write went whole: an exchange whose outcome the view does not yet say.
    Used { instruction: Digest },
    /// An exchange that obtained the fact it asked: carried for the rest of the run.
    Asked,
    /// Its write went whole on this stream, which is open: a subscription.
    Open { stream: u64 },
    /// The fold refused its instruction, its request was refused, or the custodian's run does not
    /// carry it: not asked again in the run.
    Refused,
}

/// What one derivation from names asked: the row, the registries its names are in, how many names
/// (or entries' names together) it was given, and how many acts they made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Filled {
    pub row: String,
    pub registries: Vec<String>,
    pub names: usize,
    pub acts: usize,
}

impl std::fmt::Display for Filled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "asking {} with {} names in {:?}, in {} acts",
            self.row, self.names, self.registries, self.acts
        )
    }
}

/// A row whose frame waits on names, in one scope, and how far the names the records gave have
/// been given to it.
struct Fill {
    origin: String,
    credential: Option<String>,
    row: String,
    /// The registries its key places read, in order.
    registries: Vec<Vec<u8>>,
    opens: Opens,
    /// How many of the names (one registry) or of the entries' names together (several) it has
    /// been given.
    taken: usize,
    /// Of a subscription's batch, the names the venue has not yet stated on a subscription's
    /// stream, each by its registry and code.
    pending: BTreeSet<(Vec<u8>, Vec<u8>)>,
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
    /// The lapses of each act on each connection, by which an exchange is asked on the connection
    /// it has lapsed on least.
    lapses: BTreeMap<Key, u32>,
    /// The subscriptions owed on each line, in the order they became owed.
    subscriptions: BTreeMap<Line, VecDeque<Asked>>,
    /// The exchanges owed on each line, in the order they became owed.
    exchanges: BTreeMap<Line, VecDeque<Asked>>,
    /// The exchange on each line that awaits its use or its outcome: one at a time.
    busy: BTreeMap<Line, Key>,
    /// The exchanges whose write went whole and whose outcome the view does not yet say.
    used: BTreeMap<Key, Digest>,
    /// The acts owed on a channel the run has stated no connection of yet, by origin and channel.
    unplaced: BTreeMap<(String, String), Vec<Asked>>,
    /// The subscriptions open on each stream, by the place of its opening.
    on_stream: BTreeMap<u64, BTreeSet<Key>>,
    /// The connections the live run has stated it opens, by origin and channel, in the order it
    /// stated them.
    connections: BTreeMap<(String, String), Vec<Connection>>,
    /// How many of the pages the view holds have been taken for the next page they ask.
    pages_seen: usize,
    /// The first act for each paged list under its request and credential.
    lists: BTreeMap<ListKey, Asked>,
    /// The rows that wait on names, in each scope the run carries.
    fills: Vec<Fill>,
    /// The names the records gave, by registry, in the order first given, of every registry a row
    /// waits on.
    names: BTreeMap<Vec<u8>, Vec<Vec<u8>>>,
    /// Every name given, by registry and code.
    known: BTreeSet<(Vec<u8>, Vec<u8>)>,
    /// For each set of registries a row's key places read together, every entry's one name in
    /// each, in the order first given.
    together: BTreeMap<Vec<Vec<u8>>, Vec<Vec<Vec<u8>>>>,
    /// Every entry's names given together, by their registries.
    known_together: BTreeSet<(Codes, Codes)>,
}

/// Registries or codes, in order, each its bytes.
type Codes = Vec<Vec<u8>>;
type ListKey = (usize, Option<Vec<u8>>, Vec<u8>);

/// A stream's place, as a natural number the kernel holds; none past 64 bits.
fn place(stream: &Mag) -> Option<u64> {
    match stream {
        Mag::Small { value } => Some(*value),
        Mag::Wide { .. } => None,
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
/// frame holds no object at the place its paging's value is asked under.
fn list_key(scope: &PageSelection) -> ListKey {
    let credential = match &scope.credential {
        Opt::None => None,
        Opt::Some { value } => Some(value.bytes().to_vec()),
    };
    (scope.row, credential, statement::bytes_of(&scope.selection))
}

fn selection(wanted: &Wanted, paged: &Paged) -> Option<PageSelection> {
    let path: Vec<_> = paged
        .place
        .iter()
        .map(|part| Text::from_bytes(part.as_bytes()))
        .collect();
    let selection = selection_of(&wanted.act.frame, &path)?;
    let credential = match &wanted.credential {
        Some(key) => Opt::Some {
            value: Text::from_bytes(key.as_bytes()),
        },
        None => Opt::None,
    };
    Some(PageSelection {
        row: paged.reply,
        selection,
        credential,
    })
}

/// Whether an act of a paged list asks its list's first page: it asks no cursor, or an offset
/// that skips no item.
fn asks_the_first(act: &Act, paged: &Paged) -> bool {
    match paged.by {
        PagedBy::Cursor => at(&act.frame, &paged.place).is_none(),
        PagedBy::Offset => {
            let held = at(&act.frame, &paged.place);
            let one = match held {
                Some(Node::Array { items }) => items.first(),
                Some(other) => Some(other),
                None => None,
            };
            matches!(
                one,
                Some(Node::Number { bytes } | Node::Text { bytes }) if bytes.bytes() == b"0"
            )
        }
    }
}

/// The value a next page asks, written in the form the act's frame holds the value it replaces in:
/// as a list of one part where it holds one (a request's query member), text or number as that
/// part is; and as a list of one text where it holds none (a cursor, left out of the first page).
fn next_value(held: Option<&Node>, value: &Text) -> Node {
    let like = |node: &Node| match node {
        Node::Number { .. } => Node::Number {
            bytes: value.clone(),
        },
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Flag { .. }
        | Node::Null => Node::Text {
            bytes: value.clone(),
        },
    };
    match held {
        Some(Node::Array { items }) => Node::Array {
            items: vec![match items.first() {
                Some(part) => like(part),
                None => Node::Text {
                    bytes: value.clone(),
                },
            }],
        },
        Some(other) => like(other),
        None => Node::Array {
            items: vec![Node::Text {
                bytes: value.clone(),
            }],
        },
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

/// Every name an entry the fold files states, each by its registry and code: the name it is
/// written under, and every name its parts hold (an interest, an account, an agreement or another
/// named part).
fn names_of(written: &Written) -> Vec<(&[u8], &[u8])> {
    let mut out: Vec<(&[u8], &[u8])> = Vec::new();
    match written {
        Written::Publisher {
            party, quantity, ..
        } => {
            out.push((party.id().registry(), party.id().code()));
            out.push((quantity.id().registry(), quantity.id().code()));
        }
        Written::Power {
            agreement, entry, ..
        } => {
            out.push((agreement.id().registry(), agreement.id().code()));
            if let ExerciseEntry::Amend { updated_params, .. } = entry {
                param_names(updated_params, &mut out);
            }
        }
        Written::Venue { listing, entry } => {
            out.push((listing.id().registry(), listing.id().code()));
            match entry {
                VenueEntry::Fill {
                    interest,
                    account,
                    spawned_interest,
                    ..
                } => {
                    out.push((interest.id().registry(), interest.id().code()));
                    out.push((account.id().registry(), account.id().code()));
                    if let Opt::Some { value } = spawned_interest {
                        out.push((value.id().registry(), value.id().code()));
                    }
                }
                VenueEntry::InterestStep {
                    interest,
                    account,
                    spawned_interest,
                    ..
                } => {
                    out.push((interest.id().registry(), interest.id().code()));
                    if let Opt::Some { value } = account {
                        out.push((value.id().registry(), value.id().code()));
                    }
                    if let Opt::Some { value } = spawned_interest {
                        out.push((value.id().registry(), value.id().code()));
                    }
                }
                VenueEntry::InterestState {
                    interest, account, ..
                } => {
                    out.push((interest.id().registry(), interest.id().code()));
                    if let Opt::Some { value } = account {
                        out.push((value.id().registry(), value.id().code()));
                    }
                }
                VenueEntry::Alias { interest, alias } => {
                    out.push((interest.id().registry(), interest.id().code()));
                    out.push((alias.id().registry(), alias.id().code()));
                }
                VenueEntry::ListingTerms { params, .. } | VenueEntry::AgreementTerms { params } => {
                    param_names(params, &mut out)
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
                | VenueEntry::Refusal { .. }
                | VenueEntry::Attestation { .. } => {}
            }
        }
        Written::Rail {
            rail_agreement,
            entry,
        } => {
            out.push((rail_agreement.id().registry(), rail_agreement.id().code()));
            let RailEntry {
                from_account,
                to_account,
                ..
            } = entry;
            out.push((from_account.id().registry(), from_account.id().code()));
            out.push((to_account.id().registry(), to_account.id().code()));
        }
        Written::Keeper { account, entry } => {
            out.push((account.id().registry(), account.id().code()));
            match entry {
                KeeperEntry::Posting { .. }
                | KeeperEntry::Attestation { .. }
                | KeeperEntry::Entitlement { .. } => {}
            }
        }
        Written::Issuer { source, .. } => out.push((source.id().registry(), source.id().code())),
        Written::Parties { agreement, entry } => {
            out.push((agreement.id().registry(), agreement.id().code()));
            if let PartiesEntry::Begun { spec, .. } = entry {
                param_names(&spec.params, &mut out);
            }
        }
    }
    out
}

/// The names the parameters of an agreement hold: another agreement it is under, and each
/// quantity or asset a parameter names.
fn param_names<'a>(params: &'a [exact::schema::Param], out: &mut Vec<(&'a [u8], &'a [u8])>) {
    for param in params {
        match &param.value {
            ParamValue::Agreement { agreement } => {
                out.push((agreement.id().registry(), agreement.id().code()));
            }
            ParamValue::Quantity { quantity } => {
                out.push((quantity.id().registry(), quantity.id().code()));
            }
            ParamValue::Asset { asset } => out.push((asset.id().registry(), asset.id().code())),
            ParamValue::Source { source } => {
                out.push((source.id().registry(), source.id().code()));
            }
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Inline { .. }
            | ParamValue::Legs { .. } => {}
        }
    }
}

impl Carried {
    /// Add acts to the set, as the run states the scopes they are asked under: each owed at once,
    /// after every act owed before it on its connection.
    pub fn want(&mut self, set: Vec<Wanted>) {
        for wanted in set {
            let asked = Asked::of(&wanted);
            if self.wanted.contains_key(&asked) {
                continue;
            }
            if let Some(paged) = &wanted.act.paged {
                if asks_the_first(&wanted.act, paged) {
                    if let Some(chosen) = selection(&wanted, paged) {
                        self.lists
                            .entry(list_key(&chosen))
                            .or_insert_with(|| asked.clone());
                    }
                }
            }
            self.wanted.insert(asked.clone(), wanted);
            self.place(&asked, false);
        }
    }

    /// The rows that wait on names in a scope the run states it carries.
    pub fn waits(&mut self, origin: &str, credential: Option<&str>, waiting: Vec<Waiting>) {
        for one in waiting {
            let registries: Vec<Vec<u8>> = one
                .registries
                .iter()
                .map(|registry| registry.as_bytes().to_vec())
                .collect();
            for registry in &registries {
                self.names.entry(registry.clone()).or_default();
            }
            if registries.len() > 1 {
                self.together.entry(registries.clone()).or_default();
            }
            self.fills.push(Fill {
                origin: origin.to_owned(),
                credential: credential.map(str::to_owned),
                row: one.row,
                registries,
                opens: one.opens,
                taken: 0,
                pending: BTreeSet::new(),
            });
        }
    }

    /// Owe an act on its channel's connections: a subscription on each, an exchange on the one it
    /// has lapsed on least; first in its line's order where `first`, last otherwise.
    fn place(&mut self, asked: &Asked, first: bool) {
        let Some(wanted) = self.wanted.get(asked) else {
            return;
        };
        let opens = wanted.act.opens;
        let channel = (asked.origin.clone(), asked.channel.clone());
        let Some(connections) = self.connections.get(&channel).cloned() else {
            self.unplaced
                .entry(channel)
                .or_default()
                .push(asked.clone());
            return;
        };
        match opens {
            Opens::Subscription => {
                for connection in connections {
                    let key = Key {
                        asked: asked.clone(),
                        connection,
                    };
                    if !matches!(
                        self.standing.get(&key),
                        Some(
                            Carriage::Owed
                                | Carriage::Awaiting { .. }
                                | Carriage::Open { .. }
                                | Carriage::Refused
                        )
                    ) {
                        self.owe(key, first);
                    }
                }
            }
            Opens::Exchange => {
                let least = connections.iter().min_by_key(|connection| {
                    match self.lapses.get(&Key {
                        asked: asked.clone(),
                        connection: (*connection).clone(),
                    }) {
                        Some(lapses) => *lapses,
                        None => 0,
                    }
                });
                if let Some(connection) = least {
                    let key = Key {
                        asked: asked.clone(),
                        connection: connection.clone(),
                    };
                    self.owe(key, first);
                }
            }
        }
    }

    /// An act owed on a connection, in its line's order.
    fn owe(&mut self, key: Key, first: bool) {
        let subscribes = self
            .wanted
            .get(&key.asked)
            .is_some_and(|wanted| wanted.act.opens == Opens::Subscription);
        let queues = if subscribes {
            &mut self.subscriptions
        } else {
            &mut self.exchanges
        };
        let queue = queues.entry(key.line()).or_default();
        if first {
            queue.push_front(key.asked.clone());
        } else {
            queue.push_back(key.asked.clone());
        }
        self.set(key, Carriage::Owed);
    }

    /// Where an act on a connection stands now; an exchange's line is busy exactly while it
    /// awaits its use or its outcome.
    fn set(&mut self, key: Key, carriage: Carriage) {
        let exchange = self
            .wanted
            .get(&key.asked)
            .is_none_or(|wanted| wanted.act.opens == Opens::Exchange);
        if exchange {
            let line = key.line();
            match &carriage {
                Carriage::Awaiting { .. } | Carriage::Used { .. } => {
                    self.busy.insert(line, key.clone());
                }
                Carriage::Owed | Carriage::Asked | Carriage::Open { .. } | Carriage::Refused => {
                    if self.busy.get(&line) == Some(&key) {
                        self.busy.remove(&line);
                    }
                }
            }
            match &carriage {
                Carriage::Used { instruction } => {
                    self.used.insert(key.clone(), instruction.clone());
                }
                Carriage::Owed
                | Carriage::Awaiting { .. }
                | Carriage::Asked
                | Carriage::Open { .. }
                | Carriage::Refused => {
                    self.used.remove(&key);
                }
            }
        }
        self.standing.insert(key, carriage);
    }

    /// The acts the run is owed now, each on its connection: every subscription owed, and on each
    /// connection whose exchange before has its outcome, the exchange owed there first.
    pub fn owed(&mut self) -> Vec<Owed> {
        let mut owed = Vec::new();
        for (line, queue) in &self.subscriptions {
            for asked in queue {
                let key = Key {
                    asked: asked.clone(),
                    connection: line.connection.clone(),
                };
                if self.standing.get(&key) == Some(&Carriage::Owed) {
                    if let Some(wanted) = self.wanted.get(asked) {
                        owed.push(Owed {
                            wanted: wanted.clone(),
                            connection: line.connection.clone(),
                        });
                    }
                }
            }
        }
        for (line, queue) in &mut self.exchanges {
            if self.busy.contains_key(line) {
                continue;
            }
            while let Some(asked) = queue.front() {
                let key = Key {
                    asked: asked.clone(),
                    connection: line.connection.clone(),
                };
                if self.standing.get(&key) == Some(&Carriage::Owed) {
                    if let Some(wanted) = self.wanted.get(asked) {
                        owed.push(Owed {
                            wanted: wanted.clone(),
                            connection: line.connection.clone(),
                        });
                    }
                    break;
                }
                queue.pop_front();
            }
        }
        owed
    }

    /// The desk instructed an act on a connection: it awaits its instruction's admission, tie and
    /// use.
    pub fn instructed(&mut self, instruction: Digest, owed: &Owed) {
        let key = Key::of(&owed.wanted, &owed.connection);
        let line = key.line();
        let queues = if owed.wanted.act.opens == Opens::Subscription {
            &mut self.subscriptions
        } else {
            &mut self.exchanges
        };
        if let Some(queue) = queues.get_mut(&line) {
            if queue.front() == Some(&key.asked) {
                queue.pop_front();
            } else if let Some(at) = queue.iter().position(|asked| *asked == key.asked) {
                queue.remove(at);
            }
        }
        self.instructions
            .insert(instruction.lower_hex(), key.clone());
        self.set(key, Carriage::Awaiting { instruction });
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

    /// The act lapsed: owed again at once, a subscription on the connection it lapsed on, an
    /// exchange on the connection it has lapsed on least, first in its line's order.
    fn lapsed(&mut self, key: Key) {
        let lapses = self.lapses.entry(key.clone()).or_insert(0);
        *lapses = lapses
            .checked_add(1)
            .expect("lapses are counted in 32 bits");
        let subscribes = self
            .wanted
            .get(&key.asked)
            .is_some_and(|wanted| wanted.act.opens == Opens::Subscription);
        if subscribes {
            self.owe(key, true);
        } else {
            // Off its connection first, so the connection is free for whatever is owed on it.
            self.clear(&key);
            self.place(&key.asked, true);
        }
    }

    /// An exchange no longer stands on its connection: its line is free of it.
    fn clear(&mut self, key: &Key) {
        let line = key.line();
        if self.busy.get(&line) == Some(key) {
            self.busy.remove(&line);
        }
        self.used.remove(key);
        self.standing.remove(key);
    }

    /// What one record of the live run, as the fold took it, does to what the run carries; `view`
    /// is the fold's view after the record.
    pub fn took(&mut self, what: &What, took: &Took, view: &View) {
        // A stream's end ends every subscription open on it: owed again at once there.
        if let What::Ended { stream, .. } = what {
            if let Some(keys) = self.on_stream.remove(&stream.0 .0) {
                for key in keys {
                    self.lapsed(key);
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
            let streamed = match what {
                What::Received { stream, .. } => self.on_stream.contains_key(&stream.0 .0),
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Sent { .. }
                | What::Ended { .. }
                | What::Stated { .. } => false,
            };
            self.gave(gave, view, streamed);
        }
        for instruction in expired {
            if let Some(key) = self.awaiting(instruction) {
                self.lapsed(key);
            }
        }
        self.outcomes(view);
        self.paged(view);
    }

    /// What came of each exchange whose write went whole, as the view says it.
    fn outcomes(&mut self, view: &View) {
        let used: Vec<(Key, Digest)> = self
            .used
            .iter()
            .map(|(key, instruction)| (key.clone(), instruction.clone()))
            .collect();
        for (key, instruction) in used {
            if view.act(&instruction).is_none() {
                // The act left the log, its deadline over, with nothing come back to its write.
                self.lapsed(key);
                continue;
            }
            match view.outcome(&instruction) {
                Opt::None => {}
                Opt::Some { value } => match value {
                    Outcome::Obtained { .. } => {
                        self.lapses.insert(key.clone(), 0);
                        self.set(key, Carriage::Asked);
                    }
                    Outcome::Refused { .. } => self.refused(key),
                    Outcome::Lapsed { .. } => self.lapsed(key),
                },
            }
        }
    }

    /// An act whose request was refused: never asked again; and where it asked a later page of a
    /// list, the list starts over, its first page owed again at once.
    fn refused(&mut self, key: Key) {
        let first = match self.wanted.get(&key.asked) {
            Some(wanted) => match wanted.act.paged.as_ref() {
                Some(paged) if !asks_the_first(&wanted.act, paged) => selection(wanted, paged)
                    .and_then(|chosen| self.lists.get(&list_key(&chosen)).cloned()),
                Some(_) | None => None,
            },
            None => None,
        };
        self.set(key, Carriage::Refused);
        if let Some(asked) = first {
            let first_is_first = matches!(
                self.wanted.get(&asked).and_then(|wanted| wanted
                    .act
                    .paged
                    .as_ref()
                    .map(|paged| asks_the_first(&wanted.act, paged))),
                Some(true)
            );
            if first_is_first {
                let standing: Vec<Key> = self
                    .standing
                    .keys()
                    .filter(|standing| standing.asked == asked)
                    .cloned()
                    .collect();
                for key in standing {
                    self.clear(&key);
                }
                self.place(&asked, true);
            }
        }
    }

    /// The names an entry the fold filed gives the rows that wait on names: each name of a
    /// registry a row waits on, once, and for each set of registries a row reads together, the
    /// entry's one name in each, where it names exactly one in each.
    fn named(&mut self, held: &[Held], streamed: bool) {
        for one in held {
            let written = &one.stated().occurrence().written;
            let names = names_of(written);
            if streamed {
                if let Written::Venue { listing, .. } = written {
                    let name = (
                        listing.id().registry().to_vec(),
                        listing.id().code().to_vec(),
                    );
                    for fill in &mut self.fills {
                        fill.pending.remove(&name);
                    }
                }
            }
            for (registry, code) in &names {
                if let Some(given) = self.names.get_mut(*registry) {
                    let name = (registry.to_vec(), code.to_vec());
                    if !self.known.contains(&name) {
                        given.push(code.to_vec());
                        self.known.insert(name);
                    }
                }
            }
            for (registries, given) in &mut self.together {
                let mut tuple: Vec<Vec<u8>> = Vec::with_capacity(registries.len());
                for registry in registries.iter() {
                    let mut in_it = names.iter().filter(|(of, _)| *of == registry.as_slice());
                    match (in_it.next(), in_it.next()) {
                        (Some((_, code)), None) => tuple.push(code.to_vec()),
                        (Some(_), Some(_)) | (None, _) => break,
                    }
                }
                if tuple.len() == registries.len() {
                    let entry = (registries.clone(), tuple.clone());
                    if !self.known_together.contains(&entry) {
                        given.push(tuple);
                        self.known_together.insert(entry);
                    }
                }
            }
        }
    }

    /// The acts the names the records gave make derivable, each joining the acts owed in the
    /// scope its row waits in: for a row of one registry, every name it has not been given, in one
    /// derivation (a list asked together names them all in one act); for a row of several, each
    /// entry's names together. A subscription's next batch waits until the venue has stated each
    /// name of the batch before on a subscription's stream. What each derivation asked.
    pub fn fill(&mut self, catalog: &Catalog) -> Result<Vec<Filled>, NotACatalog> {
        let mut said = Vec::new();
        let mut asked: Vec<Wanted> = Vec::new();
        for fill in &mut self.fills {
            if fill.opens == Opens::Subscription && !fill.pending.is_empty() {
                continue;
            }
            match fill.registries.as_slice() {
                [registry] => {
                    let Some(names) = self.names.get(registry) else {
                        continue;
                    };
                    let Some(new) = names.get(fill.taken..) else {
                        continue;
                    };
                    if new.is_empty() {
                        continue;
                    }
                    let written = String::from_utf8_lossy(registry).into_owned();
                    let derived = recording::of_row_given(
                        catalog,
                        &fill.origin,
                        fill.credential.is_some(),
                        &fill.row,
                        &[(written.as_str(), new.to_vec())],
                    )?;
                    said.push(Filled {
                        row: fill.row.clone(),
                        registries: vec![written.clone()],
                        names: new.len(),
                        acts: derived.acts.len(),
                    });
                    if fill.opens == Opens::Subscription && !derived.acts.is_empty() {
                        fill.pending = new
                            .iter()
                            .map(|code| (registry.clone(), code.clone()))
                            .collect();
                    }
                    fill.taken = names.len();
                    asked.extend(derived.acts.into_iter().map(|act| Wanted {
                        origin: fill.origin.clone(),
                        credential: fill.credential.clone(),
                        act,
                    }));
                }
                registries => {
                    let Some(entries) = self.together.get(registries) else {
                        continue;
                    };
                    let Some(new) = entries.get(fill.taken..) else {
                        continue;
                    };
                    let written: Vec<String> = registries
                        .iter()
                        .map(|registry| String::from_utf8_lossy(registry).into_owned())
                        .collect();
                    let mut acts = 0;
                    for tuple in new {
                        let given: Vec<(&str, Vec<Vec<u8>>)> = written
                            .iter()
                            .zip(tuple)
                            .map(|(registry, code)| (registry.as_str(), vec![code.clone()]))
                            .collect();
                        let derived = recording::of_row_given(
                            catalog,
                            &fill.origin,
                            fill.credential.is_some(),
                            &fill.row,
                            &given,
                        )?;
                        acts += derived.acts.len();
                        asked.extend(derived.acts.into_iter().map(|act| Wanted {
                            origin: fill.origin.clone(),
                            credential: fill.credential.clone(),
                            act,
                        }));
                    }
                    if !new.is_empty() {
                        said.push(Filled {
                            row: fill.row.clone(),
                            registries: written.clone(),
                            names: new.len(),
                            acts,
                        });
                    }
                    fill.taken = entries.len();
                }
            }
        }
        self.want(asked);
        Ok(said)
    }

    /// The next page of each list a page the view filed since the last record goes on: the act
    /// that asks it joins the acts owed, in the scope the list was asked in. It is the act of the
    /// list's own selection, with the value the view says the list goes on from (the cursor its
    /// latest page returned, or the offset past its items) put at its paging's place.
    fn paged(&mut self, view: &View) {
        let pages = view.pages();
        let mut next: Vec<Wanted> = Vec::new();
        while self.pages_seen < pages.len() {
            let page = &pages[self.pages_seen];
            self.pages_seen += 1;
            let Opt::Some { value } = view.going_on(&page.scope) else {
                continue;
            };
            let list = list_key(&page.scope);
            let Some(wanted) = self
                .lists
                .get(&list)
                .and_then(|asked| self.wanted.get(asked))
            else {
                continue;
            };
            let Some(paged) = wanted.act.paged.as_ref() else {
                continue;
            };
            let asks = next_value(at(&wanted.act.frame, &paged.place), &value);
            let Some(frame) = with_at(&wanted.act.frame, &paged.place, asks) else {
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

    /// What a frame of the desk's own channels gave the view; `streamed` where the record came on
    /// a stream a subscription is open on.
    fn gave(&mut self, gave: &Gave, view: &View, streamed: bool) {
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
                    self.set(
                        key,
                        Carriage::Awaiting {
                            instruction: instruction.clone(),
                        },
                    );
                }
                Judged::Refused { why: _ } => {
                    if let Some(key) = self.awaiting(instruction) {
                        self.set(key, Carriage::Refused);
                    }
                }
                Judged::Unmeetable => {
                    if let Some(key) = self.awaiting(instruction) {
                        self.lapsed(key);
                    }
                }
                Judged::Again => {}
            },
            Gave::Tied { tie, verdict } => match verdict {
                Verdict::Late | Verdict::NotAwaited => {
                    if let Some(key) = self.awaiting(&tie.instruction) {
                        self.lapsed(key);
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
                                self.set(key, Carriage::Open { stream });
                            }
                            (true, None) => self.lapsed(key),
                            (false, _) => {
                                self.set(
                                    key,
                                    Carriage::Used {
                                        instruction: attempt.instruction.clone(),
                                    },
                                );
                            }
                        }
                    }
                    Returned::Failed { .. } => self.lapsed(key),
                }
            }
            Gave::Withheld { withhold, .. } => {
                if let Some(key) = self.awaiting(&withhold.instruction) {
                    match withhold.why {
                        Why::Late { .. } | Why::Unready { .. } => self.lapsed(key),
                        Why::OutOfScope => self.set(key, Carriage::Refused),
                    }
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
                let channel = (origin, channel);
                let stated = self.connections.entry(channel.clone()).or_default();
                let connection = Connection { server, ordinal };
                if stated.contains(&connection) {
                    return;
                }
                stated.push(connection.clone());
                // What was owed before the run stated a connection of its channel is owed there
                // now, and a subscription is owed on this connection too.
                if let Some(waiting) = self.unplaced.remove(&channel) {
                    for asked in waiting {
                        self.place(&asked, false);
                    }
                }
                let subscriptions: Vec<Asked> = self
                    .wanted
                    .iter()
                    .filter(|(asked, wanted)| {
                        (asked.origin.clone(), asked.channel.clone()) == channel
                            && wanted.act.opens == Opens::Subscription
                    })
                    .map(|(asked, _)| asked.clone())
                    .collect();
                for asked in subscriptions {
                    let key = Key {
                        asked,
                        connection: connection.clone(),
                    };
                    if !self.standing.contains_key(&key) {
                        self.owe(key, false);
                    }
                }
            }
            Gave::World { held } => self.named(held, streamed),
            Gave::Holding { .. } | Gave::Word { .. } | Gave::Owed { .. } => {}
        }
    }
}
