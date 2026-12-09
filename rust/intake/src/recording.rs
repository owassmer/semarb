//! What the desk records the markets by, derived from the catalog for one scope of the custodian's
//! run: every read and subscription the catalog describes on an origin that the origin's terms
//! close, and that needs no value the catalog does not state.
//!
//! A scope is an origin and a key or none. Under a key the desk takes what the origin's documents
//! say must be authenticated, and under none what they say need not be, since a read signed with no
//! need draws, at some venues, on the account's own budget. Of each protocol only the steps that
//! begin an exchange are taken, those its statement gives no state to start from: a request asked,
//! a subscription opened. A step from a state (one that cancels, ends or changes a subscription)
//! is never taken.
//!
//! A read's frame is built from its row: every member the row says is always there; a member with
//! one value in its table, that value; a member with several, each in turn, one act for each, so a
//! socket's subscription is one act for each channel its table names; a number the row leaves free,
//! one; the tape's own places left to the tape. A member whose value the catalog does not state (a
//! market's ticker, a cursor, a date) leaves the row out: that read waits for a value a record of
//! the tape will give, and is named among those left out.

use std::collections::{BTreeMap, BTreeSet};

use codec::tree::parse_json_node;
use exact::text::Text;
use exact::tree::{Member, Node};

use crate::fold::NotACatalog;

/// The most acts one row gives, its members' values taken in every combination.
const MOST: usize = 64;

/// One act the desk records by: the channel it goes on, and its frame.
#[derive(Clone, PartialEq, Eq)]
pub struct Act {
    pub channel: String,
    pub frame: Node,
}

/// The recording set of one scope: the acts, and each row left out with why.
#[derive(Default)]
pub struct Recording {
    pub acts: Vec<Act>,
    pub left_out: Vec<(String, &'static str)>,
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

fn text<'a>(node: &'a Node, key: &str) -> Option<&'a str> {
    match member(node, key)? {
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
    let bytes = Text::from_bytes(text(stated, "value")?.as_bytes());
    match text(stated, "kind")? {
        "text" => Some(Node::Text { bytes }),
        "number" => Some(Node::Number { bytes }),
        _ => None,
    }
}

/// Every combination of one value from each list, in order: none where one list is empty, and
/// none where there would be more than [`MOST`].
fn combinations(lists: Vec<Vec<Node>>) -> Option<Vec<Vec<Node>>> {
    let mut all: Vec<Vec<Node>> = vec![Vec::new()];
    for list in lists {
        let count = all.len().checked_mul(list.len());
        if list.is_empty() || count.is_none_or(|count| count > MOST) {
            return None;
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
    Some(all)
}

/// The values a shape is given, each one act's: none where the catalog does not state one.
/// `telling` is the member that tells the row apart on its channel, and the token that tells it.
fn values(shape: &Node, telling: Option<(&str, &Node)>) -> Option<Vec<Node>> {
    match text(shape, "kind")? {
        "object" => {
            let mut keys = Vec::new();
            let mut lists = Vec::new();
            for stated in items(shape, "members") {
                match text(stated, "kind")? {
                    // The tape's own places are the tape's to fill.
                    "carries" => continue,
                    "of" => {}
                    _ => return None,
                }
                if text(stated, "presence")? != "always" {
                    continue;
                }
                let key = text(stated, "key")?;
                let inner = member(stated, "shape")?;
                let list = match (text(inner, "kind")?, telling) {
                    ("telling", Some((told, value))) if told == key => vec![token(value)?],
                    _ => values(inner, None)?,
                };
                keys.push(key);
                lists.push(list);
            }
            let all = combinations(lists)?;
            Some(
                all.into_iter()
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
                    .collect(),
            )
        }
        "token" => {
            let read = member(shape, "read")?;
            items(read, "table")
                .iter()
                .map(|entry| token(member(entry, "token")?))
                .collect()
        }
        "tuple" => {
            let parts: Option<Vec<Vec<Node>>> = items(shape, "parts")
                .iter()
                .map(|part| values(part, None))
                .collect();
            Some(
                combinations(parts?)?
                    .into_iter()
                    .map(|items| Node::Array { items })
                    .collect(),
            )
        }
        "list" => {
            let element = member(member(shape, "element")?, "shape")?;
            Some(
                values(element, None)?
                    .into_iter()
                    .map(|value| Node::Array { items: vec![value] })
                    .collect(),
            )
        }
        "notHeld" => match text(member(shape, "form")?, "kind")? {
            "numeral" => Some(vec![Node::Number {
                bytes: Text::from_bytes(b"1"),
            }]),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a request's step begins an exchange: its protocol's statement names it among the steps
/// it gives no state to start from.
fn begins(request: &Node, beginning: &BTreeSet<(&str, &str)>) -> bool {
    let protocol = member(request, "protocol").and_then(|named| text(named, "code"));
    let step = member(request, "step").and_then(|named| text(named, "code"));
    protocol
        .zip(step)
        .is_some_and(|stated| beginning.contains(&stated))
}

/// The recording set of one scope: the acts on `origin`, under a key where `keyed`, that the
/// catalog describes, the origin's terms close, and the catalog states every value of.
pub fn of(catalog: &[u8], origin: &str, keyed: bool) -> Result<Recording, NotACatalog> {
    let root = parse_json_node(catalog).map_err(|refusal| NotACatalog {
        detail: format!("{refusal:?}"),
    })?;
    // The protocols the catalog's schedules close, and each protocol's steps that begin an
    // exchange (stated from no state); a catalog that states no terms closes none and begins none.
    let mut closed: BTreeSet<&str> = BTreeSet::new();
    let mut beginning: BTreeSet<(&str, &str)> = BTreeSet::new();
    if let Some(terms) = member(&root, "terms") {
        for schedule in items(terms, "schedules") {
            closed.extend(
                items(schedule, "protocols")
                    .iter()
                    .filter_map(|protocol| text(protocol, "code")),
            );
        }
        for protocol in items(terms, "protocols") {
            let Some(code) = member(protocol, "protocol").and_then(|named| text(named, "code"))
            else {
                continue;
            };
            for step in items(protocol, "steps") {
                // A step begins an exchange where it leaves no state: its `from` is empty.
                if !matches!(member(step, "from"), Some(Node::Array { items }) if items.is_empty())
                {
                    continue;
                }
                if let Some(stepped) = member(step, "step").and_then(|named| text(named, "code")) {
                    beginning.insert((code, stepped));
                }
            }
        }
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
            let Some(request) = member(row, "request")
                .filter(|request| !matches!(request, Node::Null) && begins(request, &beginning))
            else {
                continue;
            };
            let protocol = member(request, "protocol").and_then(|named| text(named, "code"));
            if !protocol.is_some_and(|protocol| closed.contains(protocol)) {
                recording
                    .left_out
                    .push((code.to_owned(), "its origin's terms close no charge for it"));
                continue;
            }
            if flag(request, "authenticated") != Some(keyed) {
                continue;
            }
            let shape = member(row, "group").and_then(|group| member(group, "shape"));
            match shape.and_then(|shape| values(shape, telling)) {
                Some(frames) => recording.acts.extend(frames.into_iter().map(|frame| Act {
                    channel: name.to_owned(),
                    frame,
                })),
                None => recording.left_out.push((
                    code.to_owned(),
                    "it needs a value the catalog does not state",
                )),
            }
        }
    }
    Ok(recording)
}
