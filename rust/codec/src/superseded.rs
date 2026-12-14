//! The declaration grammars this build has superseded, and how a declaration written in one reads
//! in this build's grammar.
//!
//! A tape's venue/terms frames are written in the declaration grammar of the release that recorded
//! them, and a later release can change that grammar: a field reshaped, a field made required.
//! Each change a recorded declaration can predate is stated here once, oldest first, by the commit
//! that made it, with how a declaration written before it reads after it. A recorder binary's row
//! in `rows/recorders.json` names the first change its declarations predate
//! ([`crate::Codecs::declarations_as_of`]); a run under that binary reads each of its declarations
//! through that change and every later one, then by this build's grammar. A run under a binary no
//! row names reads its declarations as they are, in this build's grammar.
//!
//! Where a change leaves this build's types no form for what an earlier declaration stated, the
//! term reads without that rule, and the change says so here. A declaration is never refused whole
//! for a rule a later grammar reshaped.
//!
//! Whoever changes the declaration grammar so that a declaration already on a tape no longer
//! reads states the change here, and gives every recorder binary that wrote such declarations its
//! row (`recorder_census declarations` lists them).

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
];

/// The place in [`CHANGES`] of the change `commit` made.
pub fn change(commit: &str) -> Option<usize> {
    CHANGES.iter().position(|stated| stated.commit == commit)
}

/// A declaration written before change `first` of [`CHANGES`], and so before every later one, as
/// this build's grammar reads it.
pub fn read_now(payload: &[u8], first: usize) -> Result<Vec<u8>, DecodeError> {
    let refused = |detail: String| DecodeError::new("terms", DECLARATIONS, detail);
    let mut doc: Value =
        serde_json::from_slice(payload).map_err(|e| refused(format!("json: {e}")))?;
    let changes = CHANGES
        .get(first..)
        .ok_or_else(|| refused(format!("no change {first} to the declaration grammar")))?;
    for change in changes {
        (change.read)(&mut doc)?;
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
