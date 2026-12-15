//! `frame_paths TAPE ORIGIN CHANNEL` counts, over every inbound frame of ORIGIN on CHANNEL in
//! TAPE, each JSON path its payloads state (arrays as `[*]`), with how many frames state it, and
//! for each leaf the kinds of token it holds and up to a few of its distinct values where it holds
//! few. It is what a declaration of the channel's records is written from: every member a venue
//! sends, and every word it writes where a declaration maps words.
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::path::Path;
use std::process::ExitCode;

use serde_json::Value;
use tape::record::{Direction, Record};
use tape::store::TapeReader;

// classified(objective_output): distinct values kept per leaf, enough to list a venue's words
const WORDS: usize = 24;

#[derive(Default)]
struct Seen {
    frames: usize,
    kinds: BTreeSet<&'static str>,
    values: BTreeSet<String>,
    more: bool,
}

fn walk(value: &Value, path: &str, out: &mut BTreeMap<String, Seen>, this: &mut BTreeSet<String>) {
    let kind = match value {
        Value::Object(members) => {
            for (name, member) in members {
                walk(member, &format!("{path}.{name}"), out, this);
            }
            "object"
        }
        Value::Array(elements) => {
            for element in elements {
                walk(element, &format!("{path}[*]"), out, this);
            }
            "array"
        }
        Value::String(_) => "string",
        Value::Number(_) => "number",
        Value::Bool(_) => "flag",
        Value::Null => "null",
    };
    let seen = out.entry(path.to_owned()).or_default();
    if this.insert(path.to_owned()) {
        seen.frames += 1;
    }
    seen.kinds.insert(kind);
    let word = match value {
        Value::String(text) => Some(text.clone()),
        Value::Bool(flag) => Some(flag.to_string()),
        Value::Number(_) | Value::Object(_) | Value::Array(_) | Value::Null => None,
    };
    if let Some(word) = word {
        if seen.values.len() < WORDS {
            seen.values.insert(word);
        } else if !seen.values.contains(&word) {
            seen.more = true;
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let [dir, origin, channel] = args.as_slice() else {
        eprintln!("usage: frame_paths TAPE ORIGIN CHANNEL");
        return ExitCode::from(2);
    };
    let mut tape = match TapeReader::open(Path::new(dir)) {
        Ok(tape) => tape,
        Err(why) => {
            eprintln!("frame_paths: {dir}: {why}");
            return ExitCode::from(1);
        }
    };
    let mut paths: BTreeMap<String, Seen> = BTreeMap::new();
    let (mut frames, mut unread) = (0usize, 0usize);
    loop {
        let env = match tape.read_next() {
            Ok(Some(env)) => env,
            Ok(None) => break,
            Err(why) => {
                eprintln!("frame_paths: read ends at {why}");
                break;
            }
        };
        let Record::Frame { origin: of, channel: on, direction: Direction::In, payload, .. } = &env.record else {
            continue;
        };
        if of != origin || on != channel {
            continue;
        }
        frames += 1;
        match serde_json::from_slice::<Value>(payload) {
            Ok(value) => walk(&value, "$", &mut paths, &mut BTreeSet::new()),
            Err(_) => unread += 1,
        }
    }
    println!("{origin} {channel}: {frames} frames, {unread} not JSON");
    for (path, seen) in &paths {
        let kinds = seen.kinds.iter().copied().collect::<Vec<_>>().join("|");
        let shown = if seen.values.len() < WORDS && !seen.values.is_empty() && seen.kinds.contains("string") {
            format!(" {:?}", seen.values)
        } else if seen.kinds.contains("flag") {
            format!(" {:?}{}", seen.values, if seen.more { " …" } else { "" })
        } else {
            String::new()
        };
        println!("{:>9} {path} {kinds}{shown}", seen.frames);
    }
    ExitCode::SUCCESS
}
