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
//! one value in its table, that value; a member with several, each in turn, one act for each; a
//! number the row leaves free, one; the tape's own places left to the tape. A list of table values
//! is asked as its row says the venue takes it: apart, each element an act of its own (a socket's
//! subscription, one act for each channel its table names), or together, every value of its table
//! in the table's order as one act (IBKR's account summary, every tag in one request). A list whose
//! row does not say how it is asked leaves the row out, since how many acts it makes, and against
//! which of the venue's limits, is the venue's to say and not the desk's to choose. A member whose
//! value the catalog does not state (a market's ticker, a cursor, a date) leaves the row out too:
//! that read waits for a value a record of the tape will give. Every row left out is named, with
//! why.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use codec::tree::parse_json_node;
use exact::text::Text;
use exact::tree::{Member, Node};

use crate::fold::NotACatalog;

/// The most acts one row gives, its members' values taken in every combination.
const MOST: usize = 64;

/// What an act leaves open at its origin once it is taken, as its step's protocol states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opens {
    /// An exchange: the step reaches only terminal states, so it is over once it is answered.
    Exchange,
    /// A subscription: the step reaches a state that is not terminal, which the origin keeps, and
    /// sends on, until a later step ends it or the stream it was asked on ends.
    Subscription,
}

/// One act the desk records by: the row that describes it, the channel it goes on, its frame, and
/// what it opens at its origin.
#[derive(Clone, PartialEq, Eq)]
pub struct Act {
    pub row: String,
    pub channel: String,
    pub frame: Node,
    pub opens: Opens,
}

/// The recording set of one scope: the acts, and each row left out with why.
#[derive(Default)]
pub struct Recording {
    pub acts: Vec<Act>,
    pub left_out: Vec<(String, String)>,
}

/// What the catalog leaves unsaid that a row's frame needs.
#[derive(Debug)]
enum Unstated {
    /// A member's value.
    Value,
    /// How the elements of the list at this place are asked at the venue.
    Asking(String),
    /// That its members' values make no more acts in their combinations than one row gives.
    Combinations,
}

impl fmt::Display for Unstated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unstated::Value => write!(f, "it needs a value the catalog does not state"),
            Unstated::Asking(place) => write!(
                f,
                "it does not say how the elements of its list at {place} are asked"
            ),
            Unstated::Combinations => write!(
                f,
                "its members' values make more than {MOST} acts in their combinations"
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

/// A token as a catalog states it, `{kind, value}`, as the node a frame holds.
fn token(stated: &Node) -> Option<Node> {
    let written = || Some(Text::from_bytes(text(stated, "value")?.as_bytes()));
    match text(stated, "kind")? {
        "text" => Some(Node::Text { bytes: written()? }),
        "number" => Some(Node::Number { bytes: written()? }),
        "flag" => {
            if let Node::Flag { value } = member(stated, "value")? {
                Some(Node::Flag { value: *value })
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Every combination of one value from each list, in order: refused where one list is empty, and
/// where there would be more than [`MOST`].
fn combinations(lists: Vec<Vec<Node>>) -> Result<Vec<Vec<Node>>, Unstated> {
    let mut all: Vec<Vec<Node>> = vec![Vec::new()];
    for list in lists {
        if list.is_empty() {
            return Err(Unstated::Value);
        }
        let count = all.len().checked_mul(list.len());
        if count.is_none_or(|count| count > MOST) {
            return Err(Unstated::Combinations);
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

/// The values a shape at a place of the frame is given, each one act's: refused where the catalog
/// does not state one. `telling` is the member that tells the row apart on its channel, and the
/// token that tells it; `asked` says how each list of table values is asked.
fn values(
    shape: &Node,
    place: &str,
    telling: Option<(&str, &Node)>,
    asked: &BTreeMap<&str, &str>,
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
                let list = match (text(inner, "kind"), telling) {
                    (Some("telling"), Some((told, value))) if told == key => {
                        vec![token(value).ok_or(Unstated::Value)?]
                    }
                    _ => values(inner, &under(place, key), None, asked)?,
                };
                keys.push(key);
                lists.push(list);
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
                .map(|(at, part)| values(part, &under(place, &at.to_string()), None, asked))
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
            let each = values(element, place, None, asked)?;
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
        Some("notHeld") => match member(shape, "form").and_then(|form| text(form, "kind")) {
            Some("numeral") => Ok(vec![Node::Number {
                bytes: Text::from_bytes(b"1"),
            }]),
            Some(_) | None => Err(Unstated::Value),
        },
        Some(_) | None => Err(Unstated::Value),
    }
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
    let root = parse_json_node(catalog).map_err(|refusal| NotACatalog {
        detail: format!("{refusal:?}"),
    })?;
    // The protocols the catalog's schedules close, and each protocol's steps that begin an
    // exchange and only inform; a catalog that states no terms closes none and begins none.
    let mut closed: BTreeSet<&str> = BTreeSet::new();
    let mut beginning: BTreeMap<(&str, &str), Opens> = BTreeMap::new();
    if let Some(terms) = member(&root, "terms") {
        for schedule in items(terms, "schedules") {
            closed.extend(
                items(schedule, "protocols")
                    .iter()
                    .filter_map(|protocol| text(protocol, "code")),
            );
        }
        beginning = beginning_steps(terms);
    }
    let rows: BTreeMap<&str, &Node> = items(&root, "rows")
        .iter()
        .filter_map(|row| Some((text(member(row, "rowId")?, "code")?, row)))
        .collect();
    let mut recording = Recording::default();
    for channel in items(&root, "channels") {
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
        // Each row the channel's telling leads to, with the member and token that tell it.
        let told: Vec<(&str, Option<(&str, &Node)>)> = match text(telling, "kind") {
            Some("row") => text(telling, "row")
                .map(|row| (row, None))
                .into_iter()
                .collect(),
            Some("byToken") => {
                let key = items(telling, "path")
                    .first()
                    .and_then(|step| text(step, "key"));
                items(telling, "kinds")
                    .iter()
                    .filter_map(|kind| {
                        let row = text(member(kind, "telling")?, "row")?;
                        Some((row, Some((key?, member(kind, "token")?))))
                    })
                    .collect()
            }
            Some(_) | None => Vec::new(),
        };
        for (code, telling) in told {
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
            let protocol = member(request, "protocol").and_then(|named| text(named, "code"));
            if !protocol.is_some_and(|protocol| closed.contains(protocol)) {
                recording.left_out.push((
                    code.to_owned(),
                    "its origin's terms close no charge for it".to_owned(),
                ));
                continue;
            }
            if flag(request, "authenticated") != Some(keyed) {
                continue;
            }
            if !served {
                recording
                    .left_out
                    .push((code.to_owned(), "its channel states no server".to_owned()));
                continue;
            }
            let asked = asked_of(row);
            let shape = member(row, "group")
                .and_then(|group| member(group, "shape"))
                .ok_or(Unstated::Value);
            match shape.and_then(|shape| values(shape, "", telling, &asked)) {
                Ok(frames) => recording.acts.extend(frames.into_iter().map(|frame| Act {
                    row: code.to_owned(),
                    channel: name.to_owned(),
                    frame,
                    opens,
                })),
                Err(unstated) => recording
                    .left_out
                    .push((code.to_owned(), unstated.to_string())),
            }
        }
    }
    Ok(recording)
}
