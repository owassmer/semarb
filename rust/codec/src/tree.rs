//! Canonical §2 wire-to-tree projection (`2026-12-07-evidence-statement.md` §2) feeding
//! [`exact::tree::Builder`] directly — ONE tree representation (`exact::tree::Tree`) across the
//! entire desk, with zero duplicate tree type and zero translation layer.
//!
//! Zero regex. Zero `unsafe`. Zero `as` casts. Zero artificial nesting-depth cliff (uses an
//! explicit heap frame stack).

use std::collections::BTreeSet;

pub use exact::tree::{Builder, Built, Kind, Misuse, Reading, Segment, Tree};

use crate::json::JsonFault;
use crate::Refusal;

/// Build a [`Tree`] by driving an [`exact::tree::Builder`].
///
/// If a codec closure ever leaves a malformed builder state, wraps the [`Misuse`] tag as a single
/// root `Refused` node so callers never panic.
pub fn build_tree<F: FnOnce(&mut Builder)>(emit: F) -> Tree {
    let mut builder = Builder::empty();
    emit(&mut builder);
    match builder.finish() {
        Built::Tree { tree } => tree,
        Built::Misbuilt { misuse } => {
            let reason: &[u8] = match misuse {
                Misuse::SecondRoot => b"builder_misuse:second_root",
                Misuse::ValueWithoutKey => b"builder_misuse:value_without_key",
                Misuse::KeyOutOfPlace => b"builder_misuse:key_out_of_place",
                Misuse::CloseOutOfPlace => b"builder_misuse:close_out_of_place",
                Misuse::Unfinished => b"builder_misuse:unfinished",
            };
            let mut fallback = Builder::empty();
            fallback.refused(reason);
            match fallback.finish() {
                Built::Tree { tree } => tree,
                Built::Misbuilt { .. } => unreachable!("single root refused node is always sound"),
            }
        }
    }
}

/// Returns true iff any node in `tree` is `Kind::Refused` (iterative stack, zero recursion cliff).
pub fn tree_contains_refused(tree: &Tree) -> bool {
    let mut stack = vec![tree.root()];
    while let Some(idx) = stack.pop() {
        match tree.kind(idx) {
            Some(Kind::Refused) => return true,
            Some(Kind::Object | Kind::Array) => {
                if let Some(cnt) = tree.count(idx) {
                    for pos in 0..cnt {
                        if let Some(child) = tree.child(idx, pos) {
                            stack.push(child);
                        }
                    }
                }
            }
            Some(Kind::Text | Kind::Number | Kind::Flag { .. } | Kind::Null) | None => {}
        }
    }
    false
}

/// Validate that `raw` is a syntactically valid RFC 8259 decimal string (zero regex, zero float).
pub fn validate_exact_decimal(raw: &str, field: &'static str) -> Result<(), Refusal> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return Err(Refusal::BadFieldType {
            field,
            expected: "exact decimal string",
        });
    }
    let mut pos = 0usize;
    if bytes[pos] == b'-' {
        pos += 1;
        if pos >= bytes.len() {
            return Err(Refusal::BadFieldType {
                field,
                expected: "exact decimal string",
            });
        }
    }
    match bytes.get(pos) {
        Some(b'0') => {
            pos += 1;
            if matches!(bytes.get(pos), Some(b'0'..=b'9')) {
                return Err(Refusal::BadFieldType {
                    field,
                    expected: "exact decimal string (no leading zero)",
                });
            }
        }
        Some(b'1'..=b'9') => {
            pos += 1;
            while matches!(bytes.get(pos), Some(b'0'..=b'9')) {
                pos += 1;
            }
        }
        Some(_) | None => {
            return Err(Refusal::BadFieldType {
                field,
                expected: "exact decimal string",
            });
        }
    }
    if bytes.get(pos) == Some(&b'.') {
        pos += 1;
        if !matches!(bytes.get(pos), Some(b'0'..=b'9')) {
            return Err(Refusal::BadFieldType {
                field,
                expected: "exact decimal string (fraction digits)",
            });
        }
        while matches!(bytes.get(pos), Some(b'0'..=b'9')) {
            pos += 1;
        }
    }
    if matches!(bytes.get(pos), Some(b'e' | b'E')) {
        pos += 1;
        if matches!(bytes.get(pos), Some(b'+' | b'-')) {
            pos += 1;
        }
        if !matches!(bytes.get(pos), Some(b'0'..=b'9')) {
            return Err(Refusal::BadFieldType {
                field,
                expected: "exact decimal string (exponent digits)",
            });
        }
        while matches!(bytes.get(pos), Some(b'0'..=b'9')) {
            pos += 1;
        }
    }
    if pos != bytes.len() {
        return Err(Refusal::BadFieldType {
            field,
            expected: "exact decimal string",
        });
    }
    Ok(())
}

/// Stream an HTTP response (status, headers, and a body closure) directly into [`Builder`].
///
/// Header names are lowercased into unique keys (repeated headers emit as an array) so status
/// and headers are normal tree nodes with no second place (§2).
pub fn http_response_into<F: FnOnce(&mut Builder)>(
    status: u16,
    headers: &[(String, String)],
    emit_body: F,
    builder: &mut Builder,
) {
    let mut grouped: Vec<(String, Vec<&str>)> = Vec::new();
    for (name, val) in headers {
        let lower = name.to_ascii_lowercase();
        match grouped.iter_mut().find(|(k, _)| k == &lower) {
            Some((_, vals)) => vals.push(val.as_str()),
            None => grouped.push((lower, vec![val.as_str()])),
        }
    }
    builder.open_object();
    builder.key(b"status");
    let status_str = status.to_string();
    builder.number(status_str.as_bytes());
    builder.key(b"headers");
    builder.open_object();
    for (k, vals) in grouped {
        builder.key(k.as_bytes());
        if vals.len() == 1 {
            builder.text(vals[0].as_bytes());
        } else {
            builder.open_array();
            for v in vals {
                builder.text(v.as_bytes());
            }
            builder.close();
        }
    }
    builder.close();
    builder.key(b"body");
    emit_body(builder);
    builder.close();
}

/// Build an owned [`Tree`] for an HTTP response (status, headers, and body emitter).
pub fn http_response_to_tree<F: FnOnce(&mut Builder)>(
    status: u16,
    headers: &[(String, String)],
    emit_body: F,
) -> Tree {
    build_tree(|b| http_response_into(status, headers, emit_body, b))
}

// --- Iterative RFC 8259 JSON parser (validates whole frame before streaming cleanly into Builder) -

enum ParseFrame {
    Array,
    Object { seen: BTreeSet<String> },
}

pub(crate) enum JsonEvent {
    OpenObject,
    OpenArray,
    Key(String),
    Text(String),
    Number(String),
    Flag(bool),
    Null,
    Close,
}

struct JsonScanner<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonScanner<'a> {
    fn new(src: &'a str) -> Self {
        JsonScanner {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn syntax(&self, msg: impl Into<String>) -> Refusal {
        Refusal::Json(JsonFault::Syntax(format!(
            "{} at byte {}",
            msg.into(),
            self.pos
        )))
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_string(&mut self) -> Result<String, Refusal> {
        if self.bump() != Some(b'"') {
            return Err(self.syntax("expected '\"'"));
        }
        let mut out = String::new();
        let mut chunk_start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => {
                    out.push_str(&self.src[chunk_start..self.pos]);
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    out.push_str(&self.src[chunk_start..self.pos]);
                    self.pos += 1;
                    let esc = match self.bump() {
                        Some(c) => c,
                        None => return Err(self.syntax("unterminated escape")),
                    };
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                if !self.bytes[self.pos..].starts_with(b"\\u") {
                                    return Err(self.syntax("lone high UTF-16 surrogate"));
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(self.syntax("invalid low UTF-16 surrogate"));
                                }
                                let scalar = 0x10000u32
                                    + ((u32::from(code) - 0xD800) << 10)
                                    + (u32::from(low) - 0xDC00);
                                match char::from_u32(scalar) {
                                    Some(ch) => out.push(ch),
                                    None => {
                                        return Err(self.syntax("invalid surrogate scalar"));
                                    }
                                }
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(self.syntax("lone low UTF-16 surrogate"));
                            } else {
                                match char::from_u32(u32::from(code)) {
                                    Some(ch) => out.push(ch),
                                    None => {
                                        return Err(self.syntax("invalid unicode escape"));
                                    }
                                }
                            }
                        }
                        _ => return Err(self.syntax("invalid escape sequence")),
                    }
                    chunk_start = self.pos;
                }
                0x00..=0x1F => {
                    return Err(self.syntax(format!("unescaped control byte 0x{b:02x}")));
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err(self.syntax("unterminated JSON string"))
    }

    fn parse_hex4(&mut self) -> Result<u16, Refusal> {
        let mut acc = 0u16;
        for _ in 0..4 {
            let b = match self.bump() {
                Some(b) => b,
                None => return Err(self.syntax("truncated \\uXXXX escape")),
            };
            let digit: u16 = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a') + 10,
                b'A'..=b'F' => u16::from(b - b'A') + 10,
                _ => return Err(self.syntax("non-hex digit in \\uXXXX escape")),
            };
            acc = (acc << 4) | digit;
        }
        Ok(acc)
    }

    fn parse_number(&mut self) -> Result<String, Refusal> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(self.syntax("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            Some(_) | None => return Err(self.syntax("expected digit in JSON number")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.syntax("expected fractional digit after '.'"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.syntax("expected exponent digit"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(self.src[start..self.pos].to_owned())
    }

    fn scan(mut self) -> Result<Vec<JsonEvent>, Refusal> {
        let mut events = Vec::new();
        let mut stack: Vec<ParseFrame> = Vec::new();
        let mut value_done = false;

        loop {
            if value_done {
                value_done = false;
                match stack.last_mut() {
                    None => {
                        self.skip_ws();
                        if self.pos != self.bytes.len() {
                            return Err(self.syntax("trailing characters after JSON value"));
                        }
                        return Ok(events);
                    }
                    Some(ParseFrame::Array) => {
                        self.skip_ws();
                        match self.bump() {
                            Some(b',') => continue,
                            Some(b']') => {
                                let _ = stack.pop();
                                events.push(JsonEvent::Close);
                                value_done = true;
                                continue;
                            }
                            Some(_) | None => {
                                return Err(self.syntax("expected ',' or ']' in array"));
                            }
                        }
                    }
                    Some(ParseFrame::Object { seen }) => {
                        self.skip_ws();
                        match self.bump() {
                            Some(b',') => {
                                self.skip_ws();
                                if self.peek() != Some(b'"') {
                                    return Err(self.syntax("expected string key in object"));
                                }
                                let key = self.parse_string()?;
                                if !seen.insert(key.clone()) {
                                    return Err(Refusal::Json(JsonFault::DuplicateKey(key)));
                                }
                                self.skip_ws();
                                if self.bump() != Some(b':') {
                                    return Err(self.syntax("expected ':' after object key"));
                                }
                                events.push(JsonEvent::Key(key));
                                continue;
                            }
                            Some(b'}') => {
                                let _ = stack.pop();
                                events.push(JsonEvent::Close);
                                value_done = true;
                                continue;
                            }
                            Some(_) | None => {
                                return Err(self.syntax("expected ',' or '}' in object"));
                            }
                        }
                    }
                }
            }

            self.skip_ws();
            match self.peek() {
                Some(b'{') => {
                    self.pos += 1;
                    events.push(JsonEvent::OpenObject);
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        self.pos += 1;
                        events.push(JsonEvent::Close);
                        value_done = true;
                    } else {
                        if self.peek() != Some(b'"') {
                            return Err(self.syntax("expected string key in object"));
                        }
                        let key = self.parse_string()?;
                        let mut seen = BTreeSet::new();
                        seen.insert(key.clone());
                        self.skip_ws();
                        if self.bump() != Some(b':') {
                            return Err(self.syntax("expected ':' after object key"));
                        }
                        events.push(JsonEvent::Key(key));
                        stack.push(ParseFrame::Object { seen });
                    }
                }
                Some(b'[') => {
                    self.pos += 1;
                    events.push(JsonEvent::OpenArray);
                    self.skip_ws();
                    if self.peek() == Some(b']') {
                        self.pos += 1;
                        events.push(JsonEvent::Close);
                        value_done = true;
                    } else {
                        stack.push(ParseFrame::Array);
                    }
                }
                Some(b'"') => {
                    events.push(JsonEvent::Text(self.parse_string()?));
                    value_done = true;
                }
                Some(b't') if self.bytes[self.pos..].starts_with(b"true") => {
                    self.pos += 4;
                    events.push(JsonEvent::Flag(true));
                    value_done = true;
                }
                Some(b'f') if self.bytes[self.pos..].starts_with(b"false") => {
                    self.pos += 5;
                    events.push(JsonEvent::Flag(false));
                    value_done = true;
                }
                Some(b'n') if self.bytes[self.pos..].starts_with(b"null") => {
                    self.pos += 4;
                    events.push(JsonEvent::Null);
                    value_done = true;
                }
                Some(b'-' | b'0'..=b'9') => {
                    events.push(JsonEvent::Number(self.parse_number()?));
                    value_done = true;
                }
                Some(other) => {
                    return Err(self.syntax(format!("unexpected byte 0x{other:02x}")));
                }
                None => return Err(self.syntax("unexpected end of input")),
            }
        }
    }
}

/// The single canonical iterative RFC 8259 JSON scanner shared across `codec::tree` and
/// `codec::json` (unbounded heap stack, duplicate-key refusal, verbatim decimal tokens).
pub(crate) fn scan_json_events(bytes: &[u8]) -> Result<Vec<JsonEvent>, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    JsonScanner::new(text).scan()
}

/// Strictly project UTF-8 RFC 8259 JSON bytes straight into [`exact::tree::Builder`].
///
/// Atomic on faults: if UTF-8, syntax, or duplicate-key validation fails anywhere in the value,
/// emits a single well-formed `builder.refused(reason)` with zero dangling open containers.
pub fn parse_json_into(bytes: &[u8], builder: &mut Builder) {
    match scan_json_events(bytes) {
        Ok(events) => {
            for ev in events {
                match ev {
                    JsonEvent::OpenObject => builder.open_object(),
                    JsonEvent::OpenArray => builder.open_array(),
                    JsonEvent::Key(k) => builder.key(k.as_bytes()),
                    JsonEvent::Text(s) => builder.text(s.as_bytes()),
                    JsonEvent::Number(n) => builder.number(n.as_bytes()),
                    JsonEvent::Flag(b) => builder.flag(b),
                    JsonEvent::Null => builder.null(),
                    JsonEvent::Close => builder.close(),
                }
            }
        }
        Err(refusal) => {
            let reason = refusal.to_string();
            builder.refused(reason.as_bytes());
        }
    }
}

/// Project UTF-8 RFC 8259 JSON bytes directly into an owned [`exact::tree::Tree`].
pub fn parse_json_tree(bytes: &[u8]) -> Tree {
    build_tree(|b| parse_json_into(bytes, b))
}
