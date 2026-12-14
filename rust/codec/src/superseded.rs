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
    /// The commit that made it.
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
