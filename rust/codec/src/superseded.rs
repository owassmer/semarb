//! The declaration grammars this build has superseded, and how a declaration written in one reads
//! in this build's grammar.
//!
//! A tape's venue/terms frames are written in the declaration grammar of the build that wrote
//! them, and a later build can change that grammar: a field reshaped, a field made required. Each
//! change is stated here once, oldest first, by the commit that made it, with how a declaration
//! written before it reads after it.
//!
//! A declaration states its own grammar: every writer of this build writes, beside what it
//! declares, the name of every change its grammar carries ([`STATEMENT`], [`stated`]), whether a
//! recorder writes it from its source bundle, a tool from the checked-in declarations, or a test.
//! A later build reads it through each change it states that the declaration does not carry
//! ([`read_recorded`]), so a grammar change never leaves a recorded declaration unread, and nothing
//! about the binary that wrote it has to be looked up. A declaration naming a change this build
//! does not state was written in a later grammar than this one, and is refused by that name.
//!
//! A declaration that states no grammar was written before declarations stated theirs, so it
//! predates every change made since, and is read through every change. Of the changes made before
//! (the first four), each reads a declaration already in its later form as it is: it rewrites only
//! the form it supersedes, which no later grammar writes. So every change applied in order reads
//! each declaration a recorder wrote in any of those grammars exactly as a reading from its own
//! grammar would, and `tests/it/superseded.rs` holds that on a declaration each grammar recorded.
//!
//! Where a change leaves this build's types no form for what an earlier declaration stated, the
//! term reads without that rule, and the change says so here. A declaration is never refused whole
//! for a rule a later grammar reshaped.
//!
//! Whoever changes the declaration grammar so that a declaration already on a tape no longer
//! reads states the change here, last, with how a declaration written before it reads after it.

use serde_json::{json, Map, Value};

use crate::{DecodeError, DECLARATIONS};

/// One change to the declaration grammar.
pub struct Change {
    /// The commit that made it, or the name the change is stated under where the commit that
    /// made it states it too (a commit cannot name itself).
    pub commit: &'static str,
    /// How a declaration written before it reads after it.
    read: fn(&mut Value) -> Result<(), DecodeError>,
}

/// Every change to the declaration grammar that a recorded declaration can predate, oldest first.
pub const CHANGES: &[Change] = &[
    Change {
        commit: "46ce4c2b",
        read: measured_series_in_words,
    },
    Change {
        commit: "b569f5ff",
        read: measured_knot_at_strike,
    },
    Change {
        commit: "ws-subscribe-declared",
        read: ws_subscription_as_messages,
    },
    Change {
        commit: "history-streams",
        read: history_and_completion_by_name,
    },
    Change {
        commit: "planes",
        read: planes_as_this_build_places,
    },
    Change {
        commit: "contract-spec-members",
        read: contract_spec_members_as_this_build_states,
    },
    Change {
        commit: "conversion-quote-status",
        read: conversion_quote_status,
    },
];

/// The place in [`CHANGES`] of the change `commit` made.
pub fn change(commit: &str) -> Option<usize> {
    CHANGES.iter().position(|stated| stated.commit == commit)
}

/// The member of a declaration that states its grammar: the name of every change in [`CHANGES`]
/// the grammar of the build that wrote it carries, in order.
pub const STATEMENT: &str = "grammar_changes";

/// This build's grammar as a declaration states it: the name of every change it carries.
pub fn grammar() -> Value {
    Value::Array(
        CHANGES
            .iter()
            .map(|change| Value::String(change.commit.to_owned()))
            .collect(),
    )
}

/// A declaration document this build writes, its grammar stated ([`STATEMENT`]).
pub fn state(doc: &mut Map<String, Value>) {
    doc.insert(STATEMENT.to_owned(), grammar());
}

/// A declaration's bytes as this build writes them onto a tape: the document, its grammar stated.
pub fn stated(payload: &[u8]) -> Result<Vec<u8>, DecodeError> {
    let refused = |detail: String| DecodeError::new("terms", DECLARATIONS, detail);
    let mut doc: Value =
        serde_json::from_slice(payload).map_err(|e| refused(format!("json: {e}")))?;
    let object = doc
        .as_object_mut()
        .ok_or_else(|| refused("a declaration is a JSON object".into()))?;
    state(object);
    serde_json::to_vec(&doc).map_err(|e| refused(format!("json: {e}")))
}

/// A recorded declaration as this build's grammar reads it: read through every change of
/// [`CHANGES`] the grammar it states does not carry, in order, or through every change where it
/// states none, and without its statement. A declaration whose statement names a change this build
/// does not state was written in a later grammar, and is refused by that change's name.
pub fn read_recorded(payload: &[u8]) -> Result<Vec<u8>, DecodeError> {
    let mut doc: Value = serde_json::from_slice(payload)
        .map_err(|e| DecodeError::new("terms", DECLARATIONS, format!("json: {e}")))?;
    // A refusal names the origin the declaration states, as a refusal of its terms does.
    let origin = match doc.get("origin").and_then(Value::as_str) {
        Some(origin) => origin.to_owned(),
        None => "terms".to_owned(),
    };
    let refused = |detail: String| DecodeError::new(&origin, DECLARATIONS, detail);
    let object = doc
        .as_object_mut()
        .ok_or_else(|| refused("a declaration is a JSON object".into()))?;
    let mut carried = vec![false; CHANGES.len()];
    match object.remove(STATEMENT) {
        None => {}
        Some(Value::Array(names)) => {
            for name in &names {
                let Some(name) = name.as_str() else {
                    return Err(refused(format!("{STATEMENT} states a change as {name}, not by its name")));
                };
                let Some(at) = change(name) else {
                    return Err(refused(format!(
                        "written in a later declaration grammar than this build's: change {name}"
                    )));
                };
                carried[at] = true;
            }
        }
        Some(other @ (Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Object(_))) => {
            return Err(refused(format!("{STATEMENT} is no list of changes: {other}")));
        }
    }
    for (change, carried) in CHANGES.iter().zip(&carried) {
        if !carried {
            (change.read)(&mut doc)?;
        }
    }
    serde_json::to_vec(&doc).map_err(|e| refused(format!("json: {e}")))
}

/// Each term's rule, where the term states one.
fn rules(doc: &mut Value) -> impl Iterator<Item = &mut Map<String, Value>> {
    doc.get_mut("terms")
        .and_then(Value::as_array_mut)
        .into_iter()
        .flatten()
        .filter_map(|term| term.get_mut("rule").and_then(Value::as_object_mut))
}

/// 46ce4c2b: a measured award states what it pays on as an observation, a publisher's series and
/// the operators applied to it, each cited. Before, it named its series in words (`reference`).
/// Words are no series and cite nothing, so this build's types have no form for that award: the
/// contract reads without its measured rule, a binary that pays what the venue determines.
fn measured_series_in_words(doc: &mut Value) -> Result<(), DecodeError> {
    for rule in rules(doc) {
        let in_words = rule
            .get("measured")
            .and_then(Value::as_object)
            .is_some_and(|measured| measured.contains_key("reference"));
        if in_words {
            rule.remove("measured");
        }
    }
    Ok(())
}

/// b569f5ff: a measured award names the listing parameter its knot is bound at (`threshold`).
/// Before, the code bound every measured award's knot at the listing's `strike` ("where \"strike\"
/// was spelled in the code", as b569f5ff states), so an award written before reads with that
/// threshold.
fn measured_knot_at_strike(doc: &mut Value) -> Result<(), DecodeError> {
    for rule in rules(doc) {
        let Some(measured) = rule.get_mut("measured").and_then(Value::as_object_mut) else {
            continue;
        };
        if !measured.contains_key("threshold") {
            measured.insert("threshold".to_owned(), json!({ "from_listing": "strike" }));
        }
    }
    Ok(())
}

/// ws-subscribe-declared: a stream states how it subscribes as the venue's own messages
/// (`subscribe`, [`view::WsSubscribe`]). Before, it named one of four envelopes capture wrote
/// (`grammar`) and the channels to put in them (`global_channels`, `authed_channels`). Each of
/// those reads as the messages capture sent for it: the same members with the same values, so the
/// bytes on the socket are the same.
fn ws_subscription_as_messages(doc: &mut Value) -> Result<(), DecodeError> {
    let refused = |detail: String| DecodeError::new("terms", DECLARATIONS, detail);
    for rule in rules(doc) {
        let Some(streams) = rule.get_mut("ws_streams").and_then(Value::as_array_mut) else {
            continue;
        };
        for stream in streams {
            let Some(stream) = stream.as_object_mut() else {
                continue;
            };
            let Some(grammar) = stream.remove("grammar") else {
                continue;
            };
            let names = |stated: Option<Value>| -> Vec<Value> {
                match stated {
                    Some(Value::Array(items)) => items,
                    Some(Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Object(_)) | None => Vec::new(),
                }
            };
            let global = names(stream.remove("global_channels"));
            let authed = names(stream.remove("authed_channels"));
            let signs = matches!(
                stream.get("auth_mode").and_then(Value::as_str),
                Some("per_message_jwt" | "required_per_message_jwt")
            );
            let list = |key: &str| names(grammar.get(key).cloned());
            let word = |key: &str| -> Result<String, DecodeError> {
                grammar
                    .get(key)
                    .and_then(Value::as_str)
                    .map(str::to_owned)
                    .ok_or_else(|| refused(format!("a ws grammar states no {key}")))
            };
            let mut subscribe = Map::new();
            let mut connect = Vec::new();
            let mut symbols = Vec::new();
            match grammar.get("kind").and_then(Value::as_str) {
                Some("json_cmd_params") => {
                    let field = word("symbol_field")?;
                    let channels = list("symbol_channels");
                    if !global.is_empty() || !authed.is_empty() {
                        let mut params = Map::new();
                        let stated: Vec<Value> = if global.is_empty() {
                            authed.clone()
                        } else {
                            global.iter().cloned().chain(authed.iter().map(|name| json!({ "$authed": name }))).collect()
                        };
                        params.insert("channels".to_owned(), Value::Array(stated));
                        if let Some(extra) = grammar.get("extra_params").and_then(Value::as_object) {
                            for (key, value) in extra {
                                params.insert(key.clone(), value.clone());
                            }
                        }
                        if grammar.get("server_shard").and_then(Value::as_bool) == Some(true) {
                            params.insert("shard_factor".to_owned(), json!({ "$sharded": "$shards" }));
                            params.insert("shard_key".to_owned(), json!({ "$sharded": "$shard" }));
                        }
                        let message = json!({ "id": "$id", "cmd": "subscribe", "params": params });
                        connect.push(if global.is_empty() { json!({ "$authed": message }) } else { message });
                    }
                    if let [channel] = channels.as_slice() {
                        symbols.push(json!({ "id": "$id", "cmd": "subscribe", "params": { "channels": [channel], (field.as_str()): "$symbols" } }));
                        if grammar.get("symbol_requires_auth").and_then(Value::as_bool) == Some(true) {
                            subscribe.insert("symbols_need_auth".to_owned(), json!(true));
                        }
                        if let Some(action) = grammar.get("delete_action").and_then(Value::as_str) {
                            subscribe.insert(
                                "remove".to_owned(),
                                json!({ "id": "$id", "cmd": "update_subscription", "params": { "sid": "$sid", "action": action, (field.as_str()): "$symbols" } }),
                            );
                        }
                        subscribe.insert(
                            "numbered".to_owned(),
                            json!({
                                "id": "$.id",
                                "kind": "$.type",
                                "opened": "subscribed",
                                "opened_channel": { "at": "$.msg.channel", "is": channel },
                                "opened_number": "$.msg.sid",
                                "amended": "ok",
                                "amended_number": "$.sid",
                                "roster": format!("$.msg.{field}"),
                            }),
                        );
                    }
                    subscribe.insert("refused".to_owned(), json!({ "kind": "$.type", "kinds": ["error", "unsubscribed"] }));
                }
                Some("nested_subscribe_object") => {
                    let kind = word("type_field")?;
                    let field = word("symbol_field")?;
                    let empty = list("empty_symbol_channels");
                    let init = |channel: &Value| {
                        let mut inner = Map::new();
                        inner.insert("requestId".to_owned(), json!({ "$join": "", "parts": ["init-", "$id"] }));
                        inner.insert(kind.clone(), channel.clone());
                        if empty.contains(channel) {
                            inner.insert(field.clone(), json!([]));
                        }
                        json!({ "subscribe": inner })
                    };
                    connect.extend(global.iter().map(&init));
                    connect.extend(authed.iter().map(|channel| json!({ "$authed": init(channel) })));
                    for channel in list("symbol_channels") {
                        symbols.push(json!({ "subscribe": {
                            "requestId": { "$join": "", "parts": ["s", "$shard", "-", "$id"] },
                            (kind.as_str()): channel,
                            (field.as_str()): "$symbols",
                        } }));
                    }
                }
                Some("typed_channel_envelope") => {
                    let field = word("symbol_field")?;
                    let signed = |mut message: Value| {
                        if signs {
                            message["jwt"] = json!("$jwt");
                        }
                        message
                    };
                    let init = |channel: &Value| signed(json!({ "type": "subscribe", "channel": channel }));
                    connect.extend(global.iter().map(&init));
                    connect.extend(authed.iter().map(|channel| json!({ "$authed": init(channel) })));
                    for channel in list("symbol_channels") {
                        symbols.push(signed(json!({ "type": "subscribe", (field.as_str()): "$symbols", "channel": channel })));
                    }
                }
                Some("template") => {
                    let message = grammar.get("message").cloned().ok_or_else(|| refused("a ws template states no message".into()))?;
                    let fixed = list("fixed_topics");
                    let by_symbol = list("symbol_topics");
                    if !fixed.is_empty() {
                        connect.push(message.clone());
                        subscribe.insert("fixed_topics".to_owned(), Value::Array(fixed));
                    }
                    if !by_symbol.is_empty() {
                        symbols.push(message);
                        subscribe.insert("symbol_topics".to_owned(), Value::Array(by_symbol));
                    }
                    if let Some(keepalive) = grammar.get("keepalive") {
                        subscribe.insert("keepalive".to_owned(), keepalive.clone());
                    }
                }
                Some(other) => return Err(refused(format!("no ws grammar kind {other:?} was ever declared"))),
                None => return Err(refused("a ws grammar states no kind".into())),
            }
            if !connect.is_empty() {
                subscribe.insert("connect".to_owned(), Value::Array(connect));
            }
            if !symbols.is_empty() {
                subscribe.insert("symbols".to_owned(), Value::Array(symbols));
            }
            stream.insert("subscribe".to_owned(), Value::Object(subscribe));
        }
    }
    Ok(())
}

/// history-streams: with every account reconciled from its trading inception, a history
/// declaration no longer says whether the API reaches inception (`supports_genesis_from_api`,
/// which this build does not read), names the streams of the account's postings
/// `history_streams` (before, `required_streams`: required for inception coverage), and a walk's
/// pagination says its last page is stamped complete with `stamp_complete` (before,
/// `stamp_genesis`). The same values, under the names of what they now mean.
fn history_and_completion_by_name(doc: &mut Value) -> Result<(), DecodeError> {
    for rule in rules(doc) {
        rule.remove("supports_genesis_from_api");
        if let Some(streams) = rule.remove("required_streams") {
            rule.insert("history_streams".to_owned(), streams);
        }
        let endpoints = rule
            .get_mut("rest_endpoints")
            .and_then(Value::as_array_mut)
            .into_iter()
            .flatten();
        for endpoint in endpoints {
            let Some(pagination) = endpoint.get_mut("pagination").and_then(Value::as_object_mut)
            else {
                continue;
            };
            if let Some(stamped) = pagination.remove("stamp_genesis") {
                pagination.insert("stamp_complete".to_owned(), stamped);
            }
        }
    }
    Ok(())
}

/// contract-spec-members: a contract spec states how a venue's own records are read for what a
/// contract is: which of a product's fields are its base, its fee asset and its quote increment
/// (`exchange`), where its trading closes (`trading_close`), the currency it settles in
/// (`settlement_currency`). Those three were added to the kind after declarations were recorded,
/// and a contract spec recorded before one reads with it as this build's declaration of the same
/// origin states it in the contract spec of the same id. A member the recorded spec states keeps
/// its recorded value, a spec this build does not state reads as recorded, and no other member is
/// added (a measured award an earlier change reads away stays away).
fn contract_spec_members_as_this_build_states(doc: &mut Value) -> Result<(), DecodeError> {
    read_members(doc, "contract_spec", &["exchange", "trading_close", "settlement_currency"])
}

/// The conversion endpoint gained the status that identifies a quote in a venue reply.
/// Some writers already stated it before the grammar named this change.
fn conversion_quote_status(doc: &mut Value) -> Result<(), DecodeError> {
    read_members(doc, "conversion_endpoint", &["quote_status"])
}

/// Only supply missing wire interpretation fields from the same origin, term id and rule kind.
fn read_members(doc: &mut Value, kind: &str, members: &[&str]) -> Result<(), DecodeError> {
    let refused = |detail: String| DecodeError::new("terms", DECLARATIONS, detail);
    let Some(object) = doc.as_object_mut() else {
        return Ok(());
    };
    let Some(origin) = object.get("origin").and_then(Value::as_str).map(str::to_owned) else {
        return Ok(());
    };
    let Some(Value::Array(terms)) = object.get_mut("terms") else {
        return Ok(());
    };
    if !terms.iter().any(|term| term["rule"]["kind"].as_str() == Some(kind)) {
        return Ok(());
    }
    let mut ours = None;
    for (_, payload) in crate::codecs::SOURCES {
        let declared: Value = serde_json::from_slice(payload).map_err(|e| refused(format!("this build's declaration: {e}")))?;
        if declared.get("origin").and_then(Value::as_str) == Some(origin.as_str()) {
            ours = Some(declared);
            break;
        }
    }
    let Some(Value::Array(our_terms)) = ours.as_mut().and_then(|declared| declared.get_mut("terms")).map(Value::take) else {
        return Ok(());
    };
    for term in terms {
        let Some(id) = term.get("id").and_then(Value::as_str).map(str::to_owned) else {
            continue;
        };
        let Some(Value::Object(rule)) = term.get_mut("rule") else {
            continue;
        };
        if rule.get("kind").and_then(Value::as_str) != Some(kind) {
            continue;
        }
        let Some(Value::Object(our_rule)) = our_terms
            .iter()
            .find(|our| our.get("id").and_then(Value::as_str) == Some(id.as_str()))
            .and_then(|our| our.get("rule"))
        else {
            continue;
        };
        if our_rule.get("kind") != rule.get("kind") {
            continue;
        }
        for (member, value) in our_rule {
            if members.contains(&member.as_str()) && !rule.contains_key(member) {
                rule.insert(member.clone(), value.clone());
            }
        }
    }
    Ok(())
}

/// planes: a declaration states which plane of the desk each channel it binds sends its frames
/// to (`crate::planes`). One written before states none, and its channels go where this build's
/// declaration of the same origin sends them, a channel this build no longer binds where this
/// build sends its reader's frames (`crate::Codecs::build_planes`). A channel placed neither way
/// leaves the declaration unread, by its name.
fn planes_as_this_build_places(doc: &mut Value) -> Result<(), DecodeError> {
    let refused = |detail: String| DecodeError::new("terms", DECLARATIONS, detail);
    let Some(object) = doc.as_object_mut() else {
        return Ok(());
    };
    if object.contains_key("planes") {
        return Ok(());
    }
    let Some(Value::Object(readers)) = object.get("readers") else {
        return Ok(());
    };
    let origin = object
        .get("origin")
        .and_then(Value::as_str)
        .ok_or_else(|| refused("a declaration that binds readers names no origin".into()))?;
    let mut bound = Vec::with_capacity(readers.len());
    for (grammar, name) in readers {
        let reader = name
            .as_str()
            .and_then(crate::Reader::named)
            .ok_or_else(|| refused(format!("{grammar:?} is bound to no reader this build has: {name}")))?;
        bound.push((grammar.clone(), reader));
    }
    let (planes, unplaced) = crate::Codecs::build_planes(origin, &bound)?;
    if let Some(grammar) = unplaced.first() {
        return Err(refused(format!(
            "this build sends the frames of {origin}'s channel {grammar:?} to no plane"
        )));
    }
    let stated = serde_json::to_value(planes).map_err(|e| refused(format!("planes: {e}")))?;
    object.insert("planes".to_owned(), stated);
    Ok(())
}
