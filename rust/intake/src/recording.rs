//! What the desk records the markets by, derived from the catalog for one scope of the custodian's
//! run: every read and subscription the catalog describes on an origin that the origin's terms
//! close, whose channel is served somewhere, and that needs no value the catalog does not state.
//!
//! A scope is an origin and a key or none. Under a key the desk takes what the origin's documents
//! say must be authenticated, and under none what they say need not be, since a read signed with no
//! need draws, at some venues, on the account's own budget. Of each protocol only the steps that
//! begin an exchange and only inform are taken: those its statement gives no state to start from,
//! and whose effect asks no change of state at the origin (a request asked, a subscription opened).
//! A step from a state (one that cancels, ends or changes a subscription) is never taken, and
//! neither is one that acts, an order's creation among them, whatever schedule closes its cost.
//!
//! Each act is an exchange or a subscription, as its step's protocol states: a step that reaches
//! only terminal states is an exchange, over once it is answered; one that reaches a state that is
//! not terminal opens a subscription, which the origin keeps until a later step ends it or the
//! stream it was asked on ends.
//!
//! A read's frame is built from its row: every member the row says is always there; a member with
//! one value in its table, that value; a member with several, each in turn, one act for each; and
//! each place that carries one of the act's own coordinates left out, for whoever writes it (the
//! tape its record, the custodian its count on the connection and the instant it departs, the
//! signer its token). A list of table values
//! is asked as its row says the venue takes it: apart, each element an act of its own (a socket's
//! subscription, one act for each channel its table names), or together, every value of its table
//! in the table's order as one act (IBKR's account summary, every tag in one request). A list whose
//! row does not say how it is asked leaves the row out, since how many acts it makes, and against
//! which of the venue's limits, is the venue's to say and not the desk's to choose. A member whose
//! value the catalog does not state (a market's ticker, a cursor, a date) leaves the row out too:
//! that read waits for a value a record of the tape will give. Every row left out is named, with
//! the channel it is left out on and why, since one row can be taken on one channel and left out on
//! another.
//!
//! A row is taken once, however many ways its channel's telling leads to it: by a token at a path
//! (a command's name, or the first channel a subscribe names), by a key, or by several such steps
//! one inside another. A member that is the channel's telling is given the tokens those ways put
//! at its path, and a frame the channel would tell as another row is that row's act, not this one's.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use codec::rows_description::charge_scope;
use codec::tree::parse_json_node;
use exact::text::Text;
use exact::tree::{Member, Node};

use crate::fold::NotACatalog;

/// What an act leaves open at its origin once it is taken, as its step's protocol states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opens {
    /// An exchange: the step reaches only terminal states, so it is over once it is answered.
    Exchange,
    /// A subscription: the step reaches a state that is not terminal, which the origin keeps, and
    /// sends on, until a later step ends it or the stream it was asked on ends.
    Subscription,
}

/// How the list an act asks is paged, as its row states it (`takes`): the path of keys, in the
/// act's frame, to the place its request asks the cursor or the offset at, by which of the two,
/// and the reply row its pages are filed under, by its place among the catalog's rows, which is
/// its place among the descriptions the view reads by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Paged {
    pub place: Vec<String>,
    pub by: PagedBy,
    pub reply: usize,
}

/// What a list's request asks at its paging's place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PagedBy {
    /// A cursor, left out of the first request.
    Cursor,
    /// An offset, the first request's the one value its table states.
    Offset,
}

/// One act the desk records by: the row that describes it, the channel it goes on, its frame, what
/// it opens at its origin, and how the list it asks is paged, where its row states that.
#[derive(Clone, PartialEq, Eq)]
pub struct Act {
    pub row: String,
    pub channel: String,
    pub frame: Node,
    pub opens: Opens,
    pub paged: Option<Paged>,
}

/// A row left out on a channel, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeftOut {
    pub row: String,
    pub channel: String,
    pub why: String,
}

/// A row whose frame waits on names a record of the tape gives: every place its meaning reads as
/// a key of a registry, by registry, so that with a name in each its acts are derived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub row: String,
    pub registries: BTreeSet<String>,
    pub opens: Opens,
}

/// The recording set of one scope: the acts, each row left out on a channel, with why, and each
/// row that waits on names, once.
#[derive(Default)]
pub struct Recording {
    pub acts: Vec<Act>,
    pub left_out: Vec<LeftOut>,
    pub waiting: Vec<Waiting>,
}

impl Recording {
    fn leave(&mut self, row: &str, channel: &str, why: String) {
        self.left_out.push(LeftOut {
            row: row.to_owned(),
            channel: channel.to_owned(),
            why,
        });
    }
}

/// What the catalog leaves unsaid that a row's frame needs.
#[derive(Debug)]
enum Unstated {
    /// A member's value.
    Value,
    /// How the elements of the list at this place are asked at the venue.
    Asking(String),
    /// Its members' values make more acts in their combinations than a machine word counts.
    Uncountable,
    /// A name in this registry, which a record of the tape gives.
    Name(String),
}

impl fmt::Display for Unstated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unstated::Value => write!(f, "it needs a value the catalog does not state"),
            Unstated::Asking(place) => write!(
                f,
                "it does not say how the elements of its list at {place} are asked"
            ),
            Unstated::Uncountable => write!(
                f,
                "its members' values make more acts in their combinations than a machine word counts"
            ),
            Unstated::Name(registry) => write!(
                f,
                "it waits for a name in registry {registry:?} that a record gives"
            ),
        }
    }
}

fn member<'a>(node: &'a Node, key: &str) -> Option<&'a Node> {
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

fn as_text(node: &Node) -> Option<&str> {
    match node {
        Node::Text { bytes } => Some(
            std::str::from_utf8(bytes.bytes())
                .expect("a catalog's strings are UTF-8, as JSON's are"),
        ),
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => None,
    }
}

fn text<'a>(node: &'a Node, key: &str) -> Option<&'a str> {
    as_text(member(node, key)?)
}

fn items<'a>(node: &'a Node, key: &str) -> &'a [Node] {
    match member(node, key) {
        Some(Node::Array { items }) => items,
        Some(
            Node::Object { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null,
        )
        | None => &[],
    }
}

fn flag(node: &Node, key: &str) -> Option<bool> {
    match member(node, key)? {
        Node::Flag { value } => Some(*value),
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Null => None,
    }
}

/// A token as a catalog states it, `{kind, value}`, as the node a frame holds: a number's value as
/// the catalog writes it, as a string or as a number.
fn token(stated: &Node) -> Option<Node> {
    match text(stated, "kind")? {
        "text" => Some(Node::Text {
            bytes: Text::from_bytes(text(stated, "value")?.as_bytes()),
        }),
        "number" => match member(stated, "value")? {
            Node::Text { bytes } | Node::Number { bytes } => Some(Node::Number {
                bytes: Text::from_bytes(bytes.bytes()),
            }),
            Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null => None,
        },
        "flag" => match member(stated, "value")? {
            Node::Flag { value } => Some(Node::Flag { value: *value }),
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Null => None,
        },
        "null" => Some(Node::Null),
        _ => None,
    }
}

/// One step of a path into a frame, as a catalog writes it: a member's key, or a place in a list.
#[derive(Clone, PartialEq, Eq)]
enum Segment {
    Key(String),
    Position(usize),
}

/// What a frame holds at a place its channel tells its rows by: a token there, or a member of a key
/// there.
#[derive(Clone, PartialEq, Eq)]
enum Mark {
    Token { at: Vec<Segment>, token: Node },
    Key { at: Vec<Segment>, key: String },
}

/// One step of a catalog's path: `{key}` or `{position}`.
fn segment(step: &Node) -> Option<Segment> {
    if let Some(key) = text(step, "key") {
        return Some(Segment::Key(key.to_owned()));
    }
    match member(step, "position")? {
        Node::Number { bytes } => {
            let written = std::str::from_utf8(bytes.bytes()).expect("a JSON number is ASCII");
            match written.parse::<usize>() {
                Ok(position) => Some(Segment::Position(position)),
                Err(_) => None,
            }
        }
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Flag { .. }
        | Node::Null => None,
    }
}

/// A path one step further in.
fn within(at: &[Segment], step: Segment) -> Vec<Segment> {
    let mut deeper = at.to_vec();
    deeper.push(step);
    deeper
}

/// Every row a channel's telling leads to, each with the marks a frame holds on the way there,
/// outermost first: a row the telling leads to several ways is named once for each way.
fn routes(telling: &Node) -> Vec<(&str, Vec<Mark>)> {
    let mut found = Vec::new();
    let Some(kind) = text(telling, "kind") else {
        return found;
    };
    match kind {
        "row" => found.extend(text(telling, "row").map(|row| (row, Vec::new()))),
        "byToken" | "byKey" => {
            let Some(at) = items(telling, "path")
                .iter()
                .map(segment)
                .collect::<Option<Vec<_>>>()
            else {
                return found;
            };
            for told in items(telling, "kinds") {
                let mark = if kind == "byToken" {
                    member(told, "token")
                        .and_then(token)
                        .map(|token| Mark::Token {
                            at: at.clone(),
                            token,
                        })
                } else {
                    text(told, "key").map(|key| Mark::Key {
                        at: at.clone(),
                        key: key.to_owned(),
                    })
                };
                let (Some(mark), Some(inner)) = (mark, member(told, "telling")) else {
                    continue;
                };
                for (row, marks) in routes(inner) {
                    let mut way = vec![mark.clone()];
                    way.extend(marks);
                    found.push((row, way));
                }
            }
        }
        _ => {}
    }
    found
}

/// What a frame holds at a path, where it holds anything there.
fn found<'a>(frame: &'a Node, at: &[Segment]) -> Option<&'a Node> {
    at.iter().try_fold(frame, |node, step| match step {
        Segment::Key(key) => member(node, key),
        Segment::Position(position) => match node {
            Node::Array { items } => items.get(*position),
            Node::Object { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => None,
        },
    })
}

/// Whether a frame holds every mark of one way its channel's telling leads to a row, so that the
/// channel tells the frame as that row.
fn holds(frame: &Node, marks: &[Mark]) -> bool {
    marks.iter().all(|mark| match mark {
        Mark::Token { at, token } => found(frame, at) == Some(token),
        Mark::Key { at, key } => found(frame, at).is_some_and(|node| member(node, key).is_some()),
    })
}

/// Every combination of one value from each list, in order: refused where one list is empty, and
/// where their count passes what a machine word counts.
fn combinations(lists: Vec<Vec<Node>>) -> Result<Vec<Vec<Node>>, Unstated> {
    let mut all: Vec<Vec<Node>> = vec![Vec::new()];
    for list in lists {
        if list.is_empty() {
            return Err(Unstated::Value);
        }
        if all.len().checked_mul(list.len()).is_none() {
            return Err(Unstated::Uncountable);
        }
        all = all
            .into_iter()
            .flat_map(|before| {
                list.iter().map(move |value| {
                    let mut with = before.clone();
                    with.push(value.clone());
                    with
                })
            })
            .collect();
    }
    Ok(all)
}

/// How each list of table values in a row's frame is asked, by its dotted place: `apart` or
/// `together`, as the row states it.
fn asked_of(row: &Node) -> BTreeMap<&str, &str> {
    items(row, "asked")
        .iter()
        .filter_map(|stated| Some((text(stated, "place")?, text(stated, "elements")?)))
        .collect()
}

/// The place of a member under the place of what holds it, as a row's `asked` names places: keys
/// joined by `.` from the frame's root.
fn under(place: &str, key: &str) -> String {
    if place.is_empty() {
        key.to_owned()
    } else {
        format!("{place}.{key}")
    }
}

/// The names given for the places a row's meaning reads as keys, by registry: each name its code's
/// bytes.
pub type Given<'a> = BTreeMap<&'a str, &'a [Vec<u8>]>;

/// A name given for a key place, written as the place's read says its keys are written: as text,
/// or as a number.
fn written_as(read: &Node, name: &[u8]) -> Result<Node, Unstated> {
    match text(read, "written") {
        Some("text") => Ok(Node::Text {
            bytes: Text::from_bytes(name),
        }),
        Some("number") => Ok(Node::Number {
            bytes: Text::from_bytes(name),
        }),
        Some(_) | None => Err(Unstated::Value),
    }
}

/// The registries of every place a shape's meaning reads as a key, among the members always
/// there, the parts of a tuple and the element of a list.
fn key_registries(shape: &Node, out: &mut BTreeSet<String>) {
    match text(shape, "kind") {
        Some("object") => {
            for stated in items(shape, "members") {
                if text(stated, "kind") == Some("of") && text(stated, "presence") == Some("always")
                {
                    if let Some(inner) = member(stated, "shape") {
                        key_registries(inner, out);
                    }
                }
            }
        }
        Some("tuple") => {
            for part in items(shape, "parts") {
                key_registries(part, out);
            }
        }
        Some("list") => {
            if let Some(inner) =
                member(shape, "element").and_then(|element| member(element, "shape"))
            {
                key_registries(inner, out);
            }
        }
        Some("token") => {
            if let Some(read) = member(shape, "read") {
                if text(read, "kind") == Some("key") {
                    if let Some(registry) = text(read, "registry") {
                        out.insert(registry.to_owned());
                    }
                }
            }
        }
        Some(_) | None => {}
    }
}

/// The values a shape at a place of the frame is given, each one act's: refused where the catalog
/// does not state one. `place` names the place as a row's `asked` does, and `at` reaches it as a
/// channel's telling does, by keys and positions; a shape there that is the channel's telling is
/// given the tokens that `ways`, the ways the telling leads to the row, put at that path. `asked`
/// says how each list of table values is asked. A place the row's meaning reads as a key of a
/// registry is given the names `given` holds in that registry, and waits for one where it holds
/// none.
fn values(
    shape: &Node,
    place: &str,
    at: &[Segment],
    ways: &[Vec<Mark>],
    asked: &BTreeMap<&str, &str>,
    given: &Given<'_>,
) -> Result<Vec<Node>, Unstated> {
    match text(shape, "kind") {
        Some("object") => {
            let mut keys = Vec::new();
            let mut lists = Vec::new();
            for stated in items(shape, "members") {
                match text(stated, "kind") {
                    // The tape's own places are the tape's to fill.
                    Some("carries") => continue,
                    Some("of") => {}
                    Some(_) | None => return Err(Unstated::Value),
                }
                match text(stated, "presence") {
                    Some("always") => {}
                    Some(_) => continue,
                    None => return Err(Unstated::Value),
                }
                let key = text(stated, "key").ok_or(Unstated::Value)?;
                let inner = member(stated, "shape").ok_or(Unstated::Value)?;
                let deeper = within(at, Segment::Key(key.to_owned()));
                lists.push(values(
                    inner,
                    &under(place, key),
                    &deeper,
                    ways,
                    asked,
                    given,
                )?);
                keys.push(key);
            }
            Ok(combinations(lists)?
                .into_iter()
                .map(|chosen| Node::Object {
                    members: keys
                        .iter()
                        .zip(chosen)
                        .map(|(key, value)| Member {
                            key: Text::from_bytes(key.as_bytes()),
                            value,
                        })
                        .collect(),
                })
                .collect())
        }
        Some("token") => {
            let read = member(shape, "read").ok_or(Unstated::Value)?;
            // A key of a registry: the names a record of the tape gave in it, where given.
            if text(read, "kind") == Some("key") {
                let registry = text(read, "registry").ok_or(Unstated::Value)?;
                return match given.get(registry) {
                    Some(names) if !names.is_empty() => {
                        names.iter().map(|name| written_as(read, name)).collect()
                    }
                    Some(_) | None => Err(Unstated::Name(registry.to_owned())),
                };
            }
            items(read, "table")
                .iter()
                .map(|entry| {
                    member(entry, "token")
                        .and_then(token)
                        .ok_or(Unstated::Value)
                })
                .collect()
        }
        Some("tuple") => {
            let parts = items(shape, "parts")
                .iter()
                .enumerate()
                .map(|(position, part)| {
                    values(
                        part,
                        &under(place, &position.to_string()),
                        &within(at, Segment::Position(position)),
                        ways,
                        asked,
                        given,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(combinations(parts)?
                .into_iter()
                .map(|items| Node::Array { items })
                .collect())
        }
        Some("list") => {
            let element = member(shape, "element")
                .and_then(|element| member(element, "shape"))
                .ok_or(Unstated::Value)?;
            // A list asked apart holds one element, at its first place, which is where a channel
            // that tells its rows by an element of the list looks.
            let each = values(
                element,
                place,
                &within(at, Segment::Position(0)),
                ways,
                asked,
                given,
            )?;
            if each.is_empty() {
                return Err(Unstated::Value);
            }
            match asked.get(place) {
                Some(&"apart") => Ok(each
                    .into_iter()
                    .map(|value| Node::Array { items: vec![value] })
                    .collect()),
                Some(&"together") => Ok(vec![Node::Array { items: each }]),
                Some(_) | None => Err(Unstated::Asking(place.to_owned())),
            }
        }
        Some("telling") => {
            let mut tokens: Vec<Node> = Vec::new();
            let marked = ways.iter().flatten().filter_map(|mark| match mark {
                Mark::Token { at: path, token } if path.as_slice() == at => Some(token),
                Mark::Token { .. } | Mark::Key { .. } => None,
            });
            for token in marked {
                if !tokens.contains(token) {
                    tokens.push(token.clone());
                }
            }
            if tokens.is_empty() {
                Err(Unstated::Value)
            } else {
                Ok(tokens)
            }
        }
        // A part the row says the desk does not hold (`notHeld`) has no value the catalog states,
        // whatever its form, and neither has a shape of any kind not read above: its read waits for
        // a value a record of the tape gives.
        Some(_) | None => Err(Unstated::Value),
    }
}

/// How the list a row's request asks is paged, where its row states a cursor (`takes`): the path
/// of keys to the place its request asks the cursor at, and the place among the catalog's rows of
/// the reply row its pages are filed under. None where its row states no cursor, or names a reply
/// row the catalog does not hold.
fn paged_of(row: &Node, places: &BTreeMap<&str, usize>) -> Option<Paged> {
    items(row, "takes").iter().find_map(|takes| {
        let by = match text(takes, "kind")? {
            "cursor" => PagedBy::Cursor,
            "offset" => PagedBy::Offset,
            _ => return None,
        };
        let place = items(takes, "path")
            .iter()
            .map(|step| text(step, "key").map(str::to_owned))
            .collect::<Option<Vec<String>>>()?;
        let reply = *places.get(text(member(takes, "from")?, "row")?)?;
        Some(Paged { place, by, reply })
    })
}

/// What a request's step opens, where it begins an exchange and only informs: its protocol's
/// statement names it among those steps.
fn begins(request: &Node, beginning: &BTreeMap<(&str, &str), Opens>) -> Option<Opens> {
    let protocol = member(request, "protocol").and_then(|named| text(named, "code"))?;
    let step = member(request, "step").and_then(|named| text(named, "code"))?;
    beginning.get(&(protocol, step)).copied()
}

/// The steps of the terms' protocols that begin an exchange and only inform (stated from no state,
/// their effect `informs`), by protocol and step, with what each opens: a subscription where the
/// step reaches a state its protocol does not say is terminal, and an exchange otherwise.
fn beginning_steps(terms: &Node) -> BTreeMap<(&str, &str), Opens> {
    let mut beginning = BTreeMap::new();
    for protocol in items(terms, "protocols") {
        let Some(code) = member(protocol, "protocol").and_then(|named| text(named, "code")) else {
            continue;
        };
        let terminal: BTreeSet<&str> = items(protocol, "states")
            .iter()
            .filter(|state| flag(state, "terminal") == Some(true))
            .filter_map(|state| text(state, "code"))
            .collect();
        for step in items(protocol, "steps") {
            if !matches!(member(step, "from"), Some(Node::Array { items }) if items.is_empty()) {
                continue;
            }

            if member(step, "effect").and_then(|effect| text(effect, "kind")) != Some("informs") {
                continue;
            }
            let Some(stepped) = member(step, "step").and_then(|named| text(named, "code")) else {
                continue;
            };
            let lasting = items(step, "to")
                .iter()
                .any(|state| as_text(state).is_none_or(|state| !terminal.contains(state)));
            let opens = if lasting {
                Opens::Subscription
            } else {
                Opens::Exchange
            };
            beginning.insert((code, stepped), opens);
        }
    }
    beginning
}

/// The recording set of one scope: the acts on `origin`, under a key where `keyed`, that the
/// catalog describes, the origin's terms close, its channels are served at, and the catalog states
/// every value of.
pub fn of(catalog: &[u8], origin: &str, keyed: bool) -> Result<Recording, NotACatalog> {
    derived(&Catalog::of(catalog)?, origin, keyed, None)
}

/// A compiled catalog, read once, for deriving acts from it many times.
pub struct Catalog {
    root: Node,
}

impl Catalog {
    pub fn of(catalog: &[u8]) -> Result<Catalog, NotACatalog> {
        Ok(Catalog {
            root: parse_json_node(catalog).map_err(|refusal| NotACatalog {
                detail: format!("{refusal:?}"),
            })?,
        })
    }
}

/// The acts of one row in one scope, with names a record of the tape gave for the places its
/// meaning reads as keys of registries, by registry: each name its code's bytes. Every other
/// value, and how each list is asked, is the catalog's, as in the recording set.
pub fn of_row_given(
    catalog: &Catalog,
    origin: &str,
    keyed: bool,
    row: &str,
    given: &[(&str, Vec<Vec<u8>>)],
) -> Result<Recording, NotACatalog> {
    let given: Given<'_> = given
        .iter()
        .map(|(registry, names)| (*registry, names.as_slice()))
        .collect();
    derived(catalog, origin, keyed, Some((row, &given)))
}

/// The acts of a scope, of every row or of one row with names given for the places its meaning
/// reads as keys.
fn derived(
    catalog: &Catalog,
    origin: &str,
    keyed: bool,
    only: Option<(&str, &Given<'_>)>,
) -> Result<Recording, NotACatalog> {
    let none: Given<'_> = BTreeMap::new();
    let given = match only {
        Some((_, given)) => given,
        None => &none,
    };
    let root = &catalog.root;
    // The protocols the catalog's schedules close, and each protocol's steps that begin an
    // exchange and only inform; a catalog that states no terms closes none and begins none.
    let mut closed: BTreeSet<&str> = BTreeSet::new();
    let mut beginning: BTreeMap<(&str, &str), Opens> = BTreeMap::new();
    if let Some(terms) = member(root, "terms") {
        for schedule in items(terms, "schedules") {
            if text(schedule, "access")
                .and_then(|access| charge_scope(access.as_bytes()))
                .is_some_and(|access| access.includes(keyed))
            {
                closed.extend(
                    items(schedule, "protocols")
                        .iter()
                        .filter_map(|protocol| text(protocol, "code")),
                );
            }
        }
        beginning = beginning_steps(terms);
    }
    let rows: BTreeMap<&str, &Node> = items(root, "rows")
        .iter()
        .filter_map(|row| Some((text(member(row, "rowId")?, "code")?, row)))
        .collect();
    // Each row's place among the catalog's rows, which is its place among the descriptions the
    // view reads by: the place the pages of a list are filed under.
    let places: BTreeMap<&str, usize> = items(root, "rows")
        .iter()
        .enumerate()
        .filter_map(|(place, row)| Some((text(member(row, "rowId")?, "code")?, place)))
        .collect();
    let mut recording = Recording::default();
    for channel in items(root, "channels") {
        let Some(flow) = member(channel, "flow") else {
            continue;
        };
        if text(flow, "kind") != Some("sent") || text(flow, "origin") != Some(origin) {
            continue;
        }
        let Some(name) = text(flow, "channel") else {
            continue;
        };
        let Some(telling) = member(channel, "telling") else {
            continue;
        };
        let served = !items(channel, "servers").is_empty();
        // Each row the channel's telling leads to, once, with every way it leads there.
        let mut told: Vec<(&str, Vec<Vec<Mark>>)> = Vec::new();
        for (code, marks) in routes(telling) {
            match told.iter_mut().find(|(row, _)| *row == code) {
                Some((_, ways)) => ways.push(marks),
                None => told.push((code, vec![marks])),
            }
        }
        for (code, ways) in told {
            if let Some((wanted, _)) = only {
                if code != wanted {
                    continue;
                }
            }
            let Some(row) = rows.get(code) else {
                continue;
            };
            let Some(request) =
                member(row, "request").filter(|request| !matches!(request, Node::Null))
            else {
                continue;
            };
            let Some(opens) = begins(request, &beginning) else {
                continue;
            };
            if flag(request, "authenticated") != Some(keyed) {
                continue;
            }
            let protocol = member(request, "protocol").and_then(|named| text(named, "code"));
            if !protocol.is_some_and(|protocol| closed.contains(protocol)) {
                recording.leave(
                    code,
                    name,
                    "its origin's terms close no charge for it".to_owned(),
                );
                continue;
            }
            if !served {
                recording.leave(code, name, "its channel states no server".to_owned());
                continue;
            }
            let asked = asked_of(row);
            let shape = member(row, "group")
                .and_then(|group| member(group, "shape"))
                .ok_or(Unstated::Value);
            match shape.and_then(|shape| values(shape, "", &[], &ways, &asked, given)) {
                Ok(frames) => {
                    // A frame the channel would tell as another row is that row's, not this one's.
                    let own: Vec<Node> = frames
                        .into_iter()
                        .filter(|frame| ways.iter().any(|marks| holds(frame, marks)))
                        .collect();
                    if own.is_empty() {
                        recording.leave(
                            code,
                            name,
                            "every frame its values make is told as another row on its channel"
                                .to_owned(),
                        );
                    }
                    let paged = paged_of(row, &places);
                    recording.acts.extend(own.into_iter().map(|frame| Act {
                        row: code.to_owned(),
                        channel: name.to_owned(),
                        frame,
                        opens,
                        paged: paged.clone(),
                    }));
                }
                Err(Unstated::Name(registry)) => {
                    // A row that waits on names: every registry its key places read, once.
                    let mut registries = BTreeSet::new();
                    if let Some(shape) =
                        member(row, "group").and_then(|group| member(group, "shape"))
                    {
                        key_registries(shape, &mut registries);
                    }
                    registries.insert(registry.clone());
                    if !recording.waiting.iter().any(|waiting| waiting.row == code) {
                        recording.waiting.push(Waiting {
                            row: code.to_owned(),
                            registries,
                            opens,
                        });
                    }
                    recording.leave(code, name, Unstated::Name(registry).to_string());
                }
                Err(unstated) => recording.leave(code, name, unstated.to_string()),
            }
        }
    }
    Ok(recording)
}

/// What the custodian writes at a place an act's frame leaves out, as the place's row says the
/// place carries it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Writes {
    /// The act's number among the units its stream carries, counted from 1 on each stream: a
    /// command's id at a venue that answers a command under the number it was sent with.
    Count,
    /// The instant the unit departs, by the host's clock, as NTP's 64-bit timestamp (RFC 5905
    /// section 6).
    DepartureNtp64,
    /// The instruction's identity, the SHA-256 of its bytes, as 64 lowercase hexadecimal digits.
    IdentityLowerHex,
}

/// A place in an act's unit that the custodian writes, by the keys from the unit's root through each
/// object it is nested in, and what it writes there: Kalshi's socket command its `id` at the root,
/// and a create its client order id at `body.client_order_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carried {
    pub path: Vec<String>,
    pub writes: Writes,
}

/// Why the places of an act are not told.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Untold {
    /// The catalog describes nothing the desk sends on the act's channel.
    NoChannel,
    /// The channel's telling tells the act's frame as none of its rows.
    NoRow,
    /// The channel's telling tells the act's frame as more than one row.
    Rows(Vec<String>),
}

impl fmt::Display for Untold {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Untold::NoChannel => {
                write!(f, "the catalog describes nothing sent on the act's channel")
            }
            Untold::NoRow => write!(f, "the act's channel tells its frame as none of its rows"),
            Untold::Rows(rows) => write!(
                f,
                "the act's channel tells its frame as more than one row: {}",
                rows.join(", ")
            ),
        }
    }
}

/// One row a sent channel's telling leads to: its code, every way the telling leads to it, and the
/// places of its unit that the custodian writes.
struct Told {
    row: String,
    ways: Vec<Vec<Mark>>,
    carried: Vec<Carried>,
}

/// Whose a carried coordinate's value is.
enum Writer {
    /// The custodian's, which writes this at the place.
    Custodian(Writes),
    /// Another's: the tape writes the record, and the signer the credential's token.
    Other,
}

/// Who writes a carried coordinate, and what. None where the coordinate is the custodian's to write
/// and stated in a form it does not write.
fn writer_of(coordinate: &Node) -> Option<Writer> {
    let form = || member(coordinate, "form").and_then(|form| text(form, "kind"));
    match text(coordinate, "kind")? {
        "record" | "credential" => Some(Writer::Other),
        "sequence" => Some(Writer::Custodian(Writes::Count)),
        "departure" => match form()? {
            "ntp64" => Some(Writer::Custodian(Writes::DepartureNtp64)),
            _ => None,
        },
        "identity" => match form()? {
            "lowerHex" => Some(Writer::Custodian(Writes::IdentityLowerHex)),
            _ => None,
        },
        _ => None,
    }
}

/// The places of a row's unit that carry one of the act's coordinates the custodian writes (a
/// count, a departure or an identity), at its root or within the objects it nests. None where the
/// row states such a coordinate in a form the custodian does not write, or within a list or a tuple,
/// where its place is one of many and the custodian writes none.
fn carried_by(row: &Node) -> Option<Vec<Carried>> {
    let shape = member(row, "group").and_then(|group| member(group, "shape"))?;
    let mut carried = Vec::new();
    carried_in(shape, Some(&[]), &mut carried)?;
    Some(carried)
}

/// The places a shape carries, added to `carried`: each `carries` member of its object, and those of
/// each object an `of` member of it holds, under that member's key. `path` is the keys from the
/// unit's root to the shape, none within a list or a tuple. None where the custodian is to write a
/// coordinate in a form it does not write, or within a list or a tuple.
fn carried_in(shape: &Node, path: Option<&[String]>, carried: &mut Vec<Carried>) -> Option<()> {
    let under = |stated: &Node| -> Option<Option<Vec<String>>> {
        let key = text(stated, "key")?;
        Some(path.map(|path| {
            let mut at = path.to_vec();
            at.push(key.to_owned());
            at
        }))
    };
    for stated in items(shape, "members") {
        match text(stated, "kind") {
            Some("carries") => match writer_of(member(stated, "coordinate")?)? {
                Writer::Other => {}
                Writer::Custodian(writes) => carried.push(Carried {
                    path: under(stated)??,
                    writes,
                }),
            },
            Some("of") => {
                if let Some(inner) = member(stated, "shape") {
                    carried_in(inner, under(stated)?.as_deref(), carried)?;
                }
            }
            Some(_) | None => {}
        }
    }
    if let Some(element) = member(shape, "element") {
        carried_in(element, None, carried)?;
    }
    for part in items(shape, "parts") {
        carried_in(part, None, carried)?;
    }
    Some(())
}

/// What the custodian writes into the acts of each channel the desk sends on: for every row each
/// channel's telling leads to, the places of its unit the custodian writes, as the catalog states
/// them.
pub struct Carrying {
    channels: BTreeMap<(String, String), Vec<Told>>,
}

impl Carrying {
    /// What the custodian writes into the acts of every sent channel a compiled catalog describes.
    /// Refused where a row states a coordinate the custodian is to write in a form it does not
    /// write, or within a list or a tuple: a row never stands in the catalog ahead of its writer.
    pub fn of(catalog: &[u8]) -> Result<Carrying, NotACatalog> {
        let root = parse_json_node(catalog).map_err(|refusal| NotACatalog {
            detail: format!("{refusal:?}"),
        })?;
        let rows: BTreeMap<&str, &Node> = items(&root, "rows")
            .iter()
            .filter_map(|row| Some((text(member(row, "rowId")?, "code")?, row)))
            .collect();
        let mut channels: BTreeMap<(String, String), Vec<Told>> = BTreeMap::new();
        for channel in items(&root, "channels") {
            let Some(flow) = member(channel, "flow") else {
                continue;
            };
            if text(flow, "kind") != Some("sent") {
                continue;
            }
            let (Some(origin), Some(name), Some(telling)) = (
                text(flow, "origin"),
                text(flow, "channel"),
                member(channel, "telling"),
            ) else {
                continue;
            };
            let mut told: Vec<Told> = Vec::new();
            for (code, marks) in routes(telling) {
                if let Some(known) = told.iter_mut().find(|known| known.row == code) {
                    known.ways.push(marks);
                    continue;
                }
                let Some(row) = rows.get(code) else {
                    continue;
                };
                let carried = carried_by(row).ok_or_else(|| NotACatalog {
                    detail: format!(
                        "the row {code} states a coordinate the custodian is to write in a form, or \
                         within a list, it does not write"
                    ),
                })?;
                told.push(Told {
                    row: code.to_owned(),
                    ways: vec![marks],
                    carried,
                });
            }
            channels.insert((origin.to_owned(), name.to_owned()), told);
        }
        Ok(Carrying { channels })
    }

    /// The places the custodian writes into an act on a channel: those its row carries, its row
    /// being the one row the channel's telling tells the act's frame as.
    pub fn places(&self, origin: &str, channel: &str, frame: &Node) -> Result<&[Carried], Untold> {
        let Some(told) = self.channels.get(&(origin.to_owned(), channel.to_owned())) else {
            return Err(Untold::NoChannel);
        };
        let mut of: Vec<&Told> = told
            .iter()
            .filter(|row| row.ways.iter().any(|marks| holds(frame, marks)))
            .collect();
        match (of.pop(), of.is_empty()) {
            (Some(row), true) => Ok(&row.carried),
            (None, _) => Err(Untold::NoRow),
            (Some(row), false) => {
                let mut rows: Vec<String> = of.iter().map(|other| other.row.clone()).collect();
                rows.push(row.row.clone());
                Err(Untold::Rows(rows))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use codec::tree::parse_json_node;

    use super::{carried_by, Carried, Writes};

    /// A row whose shape is the object these members make.
    fn row(members: &str) -> exact::tree::Node {
        let json =
            format!(r#"{{"group": {{"shape": {{"kind": "object", "members": [{members}]}}}}}}"#);
        parse_json_node(json.as_bytes()).expect("the row is JSON")
    }

    const IDENTITY: &str = r#"{"kind": "identity", "form": {"kind": "lowerHex"}}"#;

    /// A place the custodian writes is told by its whole path from the unit's root, however deep in
    /// objects it sits: a create's client order id within its body, beside a command's id at the
    /// root and the record the tape writes, which is no place of the custodian's.
    #[test]
    fn a_place_within_an_object_is_told_by_its_whole_path() {
        let create = row(&format!(
            r#"{{"kind": "carries", "key": "record", "coordinate": {{"kind": "record"}}}},
               {{"kind": "carries", "key": "id", "coordinate": {{"kind": "sequence"}}}},
               {{"kind": "of", "key": "body", "presence": "always", "shape": {{"kind": "object",
                 "members": [{{"kind": "of", "key": "ticker", "presence": "always",
                                "shape": {{"kind": "token"}}}},
                             {{"kind": "carries", "key": "client_order_id",
                                "coordinate": {IDENTITY}}}]}}}}"#
        ));
        assert_eq!(
            carried_by(&create),
            Some(vec![
                Carried {
                    path: vec!["id".to_owned()],
                    writes: Writes::Count,
                },
                Carried {
                    path: vec!["body".to_owned(), "client_order_id".to_owned()],
                    writes: Writes::IdentityLowerHex,
                },
            ])
        );
    }

    /// A place the custodian would write within a list is one place of many, and the custodian
    /// writes none, so the row is refused, as a coordinate in a form it does not write is; the record
    /// within a list is the tape's and refuses nothing.
    #[test]
    fn a_place_the_custodian_writes_within_a_list_refuses_its_row() {
        let batch = row(&format!(
            r#"{{"kind": "of", "key": "orders", "presence": "always", "shape": {{"kind": "list",
                 "element": {{"kind": "object", "members": [{{"kind": "carries",
                   "key": "client_order_id", "coordinate": {IDENTITY}}}]}}}}}}"#
        ));
        assert_eq!(carried_by(&batch), None);
        let recorded = row(
            r#"{"kind": "of", "key": "orders", "presence": "always", "shape": {"kind": "list",
                 "element": {"kind": "object", "members": [{"kind": "carries",
                   "key": "record", "coordinate": {"kind": "record"}}]}}}"#,
        );
        assert_eq!(carried_by(&recorded), Some(Vec::new()));
        let unknown = row(
            r#"{"kind": "carries", "key": "id", "coordinate": {"kind": "identity",
                 "form": {"kind": "base64"}}}"#,
        );
        assert_eq!(carried_by(&unknown), None);
    }
}
