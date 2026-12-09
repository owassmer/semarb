//! Canonical §2 wire-to-tree projection (`2026-12-07-evidence-statement.md` §2) constructing
//! [`exact::tree::Node`] directly as a value — ONE tree representation across the entire desk,
//! with zero duplicate tree type, zero builder misuse state, and zero translation layer.
//!
//! Zero regex. Zero `unsafe`. Zero `as` casts. Zero artificial nesting-depth cliff (uses an
//! explicit heap frame stack).

use std::collections::BTreeSet;

pub use exact::text::Text;
pub use exact::tree::{held_under, Held, Member, Node, Segment};

use crate::json::JsonFault;
use crate::Refusal;

/// Construct a [`Node::Text`] from UTF-8 or raw bytes.
pub fn node_text(bytes: &[u8]) -> Node {
    Node::Text {
        bytes: Text::from_bytes(bytes),
    }
}

/// Construct a [`Node::Number`] from verbatim exact decimal bytes.
pub fn node_number_bytes(bytes: &[u8]) -> Node {
    Node::Number {
        bytes: Text::from_bytes(bytes),
    }
}

/// Construct a [`Node::Number`] from any integer/displayable exact decimal value.
pub fn node_num(val: impl ToString) -> Node {
    let s = val.to_string();
    Node::Number {
        bytes: Text::of(s.into_bytes()),
    }
}

/// Construct a [`Node::Flag`].
pub fn node_flag(value: bool) -> Node {
    Node::Flag { value }
}

/// Construct one object [`Member`] from a byte key and [`Node`] value.
pub fn member(key: &[u8], value: Node) -> Member {
    Member {
        key: Text::from_bytes(key),
        value,
    }
}

/// The JSON text of a tree (RFC 8259): an object's members and an array's items in their order,
/// a key or a text as a string with `"` and `\` escaped and each control character written as
/// `\u00XX`, a number as the token it was read from, a flag and null as themselves. Iterative, so
/// a tree of any depth is written. [`parse_json_node`] reads back the tree written, where its
/// texts are UTF-8 and its numbers JSON numerals.
pub fn write_json_node(root: &Node) -> Vec<u8> {
    enum Step<'a> {
        Value(&'a Node),
        Key(&'a [u8]),
        Raw(&'static [u8]),
    }
    let mut out = Vec::new();
    let mut stack = vec![Step::Value(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Raw(bytes) => out.extend_from_slice(bytes),
            Step::Key(key) => {
                write_json_string(key, &mut out);
                out.push(b':');
            }
            Step::Value(node) => match node {
                Node::Object { members } => {
                    out.push(b'{');
                    stack.push(Step::Raw(b"}"));
                    for (at, m) in members.iter().enumerate().rev() {
                        stack.push(Step::Value(&m.value));
                        stack.push(Step::Key(m.key.bytes()));
                        if at > 0 {
                            stack.push(Step::Raw(b","));
                        }
                    }
                }
                Node::Array { items } => {
                    out.push(b'[');
                    stack.push(Step::Raw(b"]"));
                    for (at, item) in items.iter().enumerate().rev() {
                        stack.push(Step::Value(item));
                        if at > 0 {
                            stack.push(Step::Raw(b","));
                        }
                    }
                }
                Node::Text { bytes } => write_json_string(bytes.bytes(), &mut out),
                Node::Number { bytes } => out.extend_from_slice(bytes.bytes()),
                Node::Flag { value } => out.extend_from_slice(if *value {
                    b"true".as_slice()
                } else {
                    b"false".as_slice()
                }),
                Node::Null => out.extend_from_slice(b"null"),
            },
        }
    }
    out
}

fn write_json_string(bytes: &[u8], out: &mut Vec<u8>) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push(b'"');
    for &byte in bytes {
        match byte {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            0x00..=0x1f => {
                out.extend_from_slice(b"\\u00");
                out.push(HEX[usize::from(byte >> 4)]);
                out.push(HEX[usize::from(byte & 0x0f)]);
            }
            _ => out.push(byte),
        }
    }
    out.push(b'"');
}

/// Whether two trees are one tree: the same kind at every node, an object's members the same keys
/// in the same order, an array's items in the same order, and every token's bytes the same.
/// Iterative, so trees of any depth are compared.
pub fn same_tree(left: &Node, right: &Node) -> bool {
    let mut stack = vec![(left, right)];
    while let Some(pair) = stack.pop() {
        match pair {
            (Node::Object { members: l }, Node::Object { members: r }) => {
                if l.len() != r.len() {
                    return false;
                }
                for (a, b) in l.iter().zip(r) {
                    if a.key != b.key {
                        return false;
                    }
                    stack.push((&a.value, &b.value));
                }
            }
            (Node::Array { items: l }, Node::Array { items: r }) => {
                if l.len() != r.len() {
                    return false;
                }
                stack.extend(l.iter().zip(r));
            }
            (Node::Text { bytes: l }, Node::Text { bytes: r })
            | (Node::Number { bytes: l }, Node::Number { bytes: r }) => {
                if l != r {
                    return false;
                }
            }
            (Node::Flag { value: l }, Node::Flag { value: r }) => {
                if l != r {
                    return false;
                }
            }
            (Node::Null, Node::Null) => {}
            (
                Node::Object { .. }
                | Node::Array { .. }
                | Node::Text { .. }
                | Node::Number { .. }
                | Node::Flag { .. }
                | Node::Null,
                _,
            ) => return false,
        }
    }
    true
}

/// Returns true iff any [`Node::Object`] inside `root` holds the same key more than once
/// (iterative stack, zero recursion cliff).
pub fn node_has_duplicate_keys(root: &Node) -> bool {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Node::Object { members } => {
                let mut seen: BTreeSet<&[u8]> = BTreeSet::new();
                for m in members {
                    if !seen.insert(m.key.bytes()) {
                        return true;
                    }
                    stack.push(&m.value);
                }
            }
            Node::Array { items } => {
                for item in items {
                    stack.push(item);
                }
            }
            Node::Text { .. } | Node::Number { .. } | Node::Flag { .. } | Node::Null => {}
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

/// Build the tree of an HTTP request, the act a sent request is and the `request` of the
/// exchange its reply completes:
/// `{ record: Number, method: Text, path: Array<Text>, query: Object<Array<Text>>, body?: Node }`.
/// `record` is the tape's record number of the request's first sent part, as a decimal numeral
/// with no padding (a reply that states no identifier of its own is keyed by the request it
/// answers); `path` holds each percent-decoded non-empty path segment; `query` holds each key
/// once, with every value it was given in the order they came, since a parameter a document
/// states as a list is written as its key repeated (OpenAPI's form style, exploded) and a key held
/// twice is no message a row describes; `body` is there iff the request has a body, read by its
/// channel's sent description.
pub fn http_request_node(
    record: u64,
    method: &str,
    target: &str,
    request_body: Option<Node>,
) -> Result<Node, Refusal> {
    let (raw_path, raw_query) = match target.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (target, None),
    };
    let mut path_items = Vec::new();
    for seg in raw_path.split('/') {
        if seg.is_empty() {
            continue;
        }
        let decoded = crate::percent_decode(seg)?;
        path_items.push(node_text(decoded.as_bytes()));
    }
    let mut grouped: Vec<(String, Vec<Node>)> = Vec::new();
    if let Some(q) = raw_query {
        for (k, v) in crate::parse_query(q)? {
            let value = node_text(v.as_bytes());
            match grouped.iter_mut().find(|(key, _)| *key == k) {
                Some((_, values)) => values.push(value),
                None => grouped.push((k, vec![value])),
            }
        }
    }
    let query_members: Vec<Member> = grouped
        .into_iter()
        .map(|(k, values)| member(k.as_bytes(), Node::Array { items: values }))
        .collect();
    let mut req_members = vec![
        member(b"record", node_num(record)),
        member(b"method", node_text(method.as_bytes())),
        member(b"path", Node::Array { items: path_items }),
        member(
            b"query",
            Node::Object {
                members: query_members,
            },
        ),
    ];
    if let Some(rb) = request_body {
        req_members.push(member(b"body", rb));
    }
    Ok(Node::Object {
        members: req_members,
    })
}

/// The three-letter names of the week's days and of the months, as RFC 9110 section 5.6.7's
/// HTTP-date writes them, and the day names its obsolete rfc850-date writes whole.
const DAY_NAMES: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
const DAY_NAMES_LONG: [&str; 7] = [
    "Monday",
    "Tuesday",
    "Wednesday",
    "Thursday",
    "Friday",
    "Saturday",
    "Sunday",
];
const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];

/// Whether a token is exactly `count` ASCII digits.
fn digits_of(token: &str, count: usize) -> bool {
    token.len() == count && token.bytes().all(|byte| byte.is_ascii_digit())
}

/// A month's number, 1 to 12, by its three-letter name written whole.
fn month_number(token: &str) -> Option<usize> {
    MONTHS
        .iter()
        .position(|name| *name == token)
        .map(|place| place + 1)
}

/// A time of day as HTTP-date writes it, `HH:MM:SS`: its three numbers' digits.
fn time_of_day(token: &str) -> Option<[&str; 3]> {
    let parts: Vec<&str> = token.split(':').collect();
    match parts.as_slice() {
        [hour, minute, second]
            if digits_of(hour, 2) && digits_of(minute, 2) && digits_of(second, 2) =>
        {
            Some([hour, minute, second])
        }
        _ => None,
    }
}

/// An HTTP-date's fields as a tree: its form, its year (`year` for four digits, `yy` for the two
/// an rfc850-date writes, which a recipient reads in its own year), month, day, hour, minute and
/// second, each a number.
fn date_node(
    form: &str,
    year_key: &[u8],
    year: &str,
    month: usize,
    day: &str,
    time: [&str; 3],
) -> Node {
    let number = |digits: &str| Node::Number {
        bytes: Text::of(digits.as_bytes().to_vec()),
    };
    Node::Object {
        members: vec![
            member(b"form", node_text(form.as_bytes())),
            member(year_key, number(year)),
            member(b"month", number(&month.to_string())),
            member(b"day", number(day)),
            member(b"hour", number(time[0])),
            member(b"minute", number(time[1])),
            member(b"second", number(time[2])),
        ],
    }
}

/// Whether a token is a day's name, of these, followed by a comma.
fn day_name_with_comma(token: &str, names: &[&str]) -> bool {
    names.iter().any(|name| format!("{name},") == token)
}

/// A Retry-After field (RFC 9110 section 10.2.3): an HTTP-date sliced into its fields, in the
/// IMF-fixdate form or either obsolete form section 5.6.7 says a recipient must accept, each cut
/// at its separators and its tokens compared whole; and otherwise the field's text as written,
/// which is delay-seconds or neither form.
fn retry_after_node(value: &str) -> Node {
    let tokens: Vec<&str> = value.split(' ').collect();
    let sliced = match tokens.as_slice() {
        // IMF-fixdate: "Sun, 06 Nov 1994 08:49:37 GMT".
        [day_name, day, month, year, time, zone]
            if *zone == "GMT"
                && day_name_with_comma(day_name, &DAY_NAMES)
                && digits_of(day, 2)
                && digits_of(year, 4) =>
        {
            match (month_number(month), time_of_day(time)) {
                (Some(month), Some(time)) => {
                    Some(date_node("IMF-fixdate", b"year", year, month, day, time))
                }
                (Some(_) | None, Some(_) | None) => None,
            }
        }
        // rfc850-date: "Sunday, 06-Nov-94 08:49:37 GMT".
        [day_name, date, time, zone]
            if *zone == "GMT" && day_name_with_comma(day_name, &DAY_NAMES_LONG) =>
        {
            let parts: Vec<&str> = date.split('-').collect();
            match (parts.as_slice(), time_of_day(time)) {
                ([day, month, year], Some(time)) if digits_of(day, 2) && digits_of(year, 2) => {
                    month_number(month).map(|month| {
                        date_node("rfc850-date", b"twoDigitYear", year, month, day, time)
                    })
                }
                _ => None,
            }
        }
        // asctime-date with a one-digit day: "Sun Nov  6 08:49:37 1994".
        [day_name, month, "", day, time, year]
            if DAY_NAMES.contains(day_name) && digits_of(day, 1) && digits_of(year, 4) =>
        {
            match (month_number(month), time_of_day(time)) {
                (Some(month), Some(time)) => {
                    Some(date_node("asctime-date", b"year", year, month, day, time))
                }
                (Some(_) | None, Some(_) | None) => None,
            }
        }
        // asctime-date with a two-digit day: "Sun Nov 16 08:49:37 1994".
        [day_name, month, day, time, year]
            if DAY_NAMES.contains(day_name) && digits_of(day, 2) && digits_of(year, 4) =>
        {
            match (month_number(month), time_of_day(time)) {
                (Some(month), Some(time)) => {
                    Some(date_node("asctime-date", b"year", year, month, day, time))
                }
                (Some(_) | None, Some(_) | None) => None,
            }
        }
        _ => None,
    };
    match sliced {
        Some(node) => node,
        None => node_text(value.as_bytes()),
    }
}

/// A response header's value as the tree holds it: its text, a Retry-After sliced where it is an
/// HTTP-date, and the texts of a header written more than once as a list.
fn header_value(name: &str, vals: Vec<&str>) -> Node {
    match vals.as_slice() {
        [one] => {
            if name == "retry-after" {
                retry_after_node(one)
            } else {
                node_text(one.as_bytes())
            }
        }
        _ => Node::Array {
            items: vals.into_iter().map(|v| node_text(v.as_bytes())).collect(),
        },
    }
}

/// Build an owned [`Node`] representing a paired HTTP exchange (`request`, `status`, `headers`,
/// `body`) matching `exact::description` (§5 of the settled exchange-tree contract).
///
/// - `request`: [`http_request_node`].
/// - `status`: numeric HTTP status code.
/// - `headers`: lowercased response headers object.
/// - `body`: projected response body tree, there iff the response has content: a response
///   whose body is empty has none (RFC 9110 section 6.4), and no grammar is asked to read it.
pub fn http_exchange_node(
    record: u64,
    method: &str,
    target: &str,
    request_body: Option<Node>,
    status: u16,
    headers: &[(String, String)],
    body: Option<Node>,
) -> Result<Node, Refusal> {
    let request = http_request_node(record, method, target, request_body)?;
    let mut grouped: Vec<(String, Vec<&str>)> = Vec::new();
    for (name, val) in headers {
        let lower = name.to_ascii_lowercase();
        match grouped.iter_mut().find(|(k, _)| k == &lower) {
            Some((_, vals)) => vals.push(val.as_str()),
            None => grouped.push((lower, vec![val.as_str()])),
        }
    }
    let mut header_members = Vec::with_capacity(grouped.len());
    for (k, vals) in grouped {
        let value = header_value(&k, vals);
        header_members.push(member(k.as_bytes(), value));
    }

    let mut members = vec![
        member(b"request", request),
        member(b"status", node_num(status)),
        member(
            b"headers",
            Node::Object {
                members: header_members,
            },
        ),
    ];
    if let Some(body) = body {
        members.push(member(b"body", body));
    }
    Ok(Node::Object { members })
}

/// Build an owned [`Node`] representing an HTTP response (`status`, `headers`, `body`).
///
/// Header names are lowercased into unique keys (repeated headers emit as an array) so status
/// and headers are normal tree nodes with no second place (§2).
pub fn http_response_node(status: u16, headers: &[(String, String)], body: Node) -> Node {
    let mut grouped: Vec<(String, Vec<&str>)> = Vec::new();
    for (name, val) in headers {
        let lower = name.to_ascii_lowercase();
        match grouped.iter_mut().find(|(k, _)| k == &lower) {
            Some((_, vals)) => vals.push(val.as_str()),
            None => grouped.push((lower, vec![val.as_str()])),
        }
    }
    let mut header_members = Vec::with_capacity(grouped.len());
    for (k, vals) in grouped {
        let value = header_value(&k, vals);
        header_members.push(Member {
            key: Text::of(k.into_bytes()),
            value,
        });
    }
    Node::Object {
        members: vec![
            member(b"status", node_num(status)),
            member(
                b"headers",
                Node::Object {
                    members: header_members,
                },
            ),
            member(b"body", body),
        ],
    }
}

// --- Iterative RFC 8259 JSON scanner shared across `codec::tree` and `codec::json` ---------------

enum ParseFrame {
    Array,
    Object { seen: Option<BTreeSet<String>> },
}

pub(crate) enum JsonEvent {
    OpenObject,
    OpenArray,
    Key(String),
    Text(String),
    /// A number token as written, and whether it is an integer: the grammar's `int` with no
    /// `frac` and no `exp` part.
    Number {
        raw: String,
        integer: bool,
    },
    Flag(bool),
    Null,
    Close,
}

struct JsonScanner<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    reject_duplicate_keys: bool,
}

impl<'a> JsonScanner<'a> {
    fn new(src: &'a str, reject_duplicate_keys: bool) -> Self {
        JsonScanner {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            reject_duplicate_keys,
        }
    }

    /// Whether the next token is `token`, compared whole: the next `token.len()` bytes are it.
    fn next_is(&self, token: &[u8]) -> bool {
        self.bytes.get(self.pos..self.pos + token.len()) == Some(token)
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
                                if !self.next_is(b"\\u") {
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

    fn parse_number(&mut self) -> Result<(String, bool), Refusal> {
        let start = self.pos;
        let mut integer = true;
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
            integer = false;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.syntax("expected fractional digit after '.'"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            integer = false;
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
        Ok((self.src[start..self.pos].to_owned(), integer))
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
                                if let Some(set) = seen.as_mut() {
                                    if !set.insert(key.clone()) {
                                        return Err(Refusal::Json(JsonFault::DuplicateKey(key)));
                                    }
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
                        let seen = if self.reject_duplicate_keys {
                            let mut set = BTreeSet::new();
                            set.insert(key.clone());
                            Some(set)
                        } else {
                            None
                        };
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
                Some(b't') if self.next_is(b"true") => {
                    self.pos += 4;
                    events.push(JsonEvent::Flag(true));
                    value_done = true;
                }
                Some(b'f') if self.next_is(b"false") => {
                    self.pos += 5;
                    events.push(JsonEvent::Flag(false));
                    value_done = true;
                }
                Some(b'n') if self.next_is(b"null") => {
                    self.pos += 4;
                    events.push(JsonEvent::Null);
                    value_done = true;
                }
                Some(b'-' | b'0'..=b'9') => {
                    let (raw, integer) = self.parse_number()?;
                    events.push(JsonEvent::Number { raw, integer });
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
    JsonScanner::new(text, true).scan()
}

fn scan_json_events_preserving_dups(bytes: &[u8]) -> Result<Vec<JsonEvent>, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    JsonScanner::new(text, false).scan()
}

enum NodeBuildFrame {
    Array(Vec<Node>),
    Object {
        members: Vec<Member>,
        pending_key: Option<Text>,
    },
}

fn attach_node(
    stack: &mut [NodeBuildFrame],
    root: &mut Option<Node>,
    node: Node,
) -> Result<(), &'static str> {
    match stack.last_mut() {
        None => {
            *root = Some(node);
            Ok(())
        }
        Some(NodeBuildFrame::Array(items)) => {
            items.push(node);
            Ok(())
        }
        Some(NodeBuildFrame::Object {
            members,
            pending_key,
        }) => {
            let key = pending_key.take().ok_or("missing_key_for_object_member")?;
            members.push(Member { key, value: node });
            Ok(())
        }
    }
}

/// Project UTF-8 RFC 8259 JSON bytes directly into a whole owned [`exact::tree::Node`],
/// or return [`Refusal`] when the frame is not valid JSON.
///
/// Per `2026-12-07-evidence-statement.md` §2:
/// - Preserves every numeric token's exact bytes verbatim.
/// - Preserves member order and any duplicate object keys as written (whether a frame is the
///   message a row describes is `exact`'s question, and a key held twice is among the ways it is not).
/// - Uses an iterative heap stack (zero recursion-depth cliff).
/// - Whole-frame projection: returns `Err(Refusal)` on any UTF-8 or RFC 8259 syntax fault (no
///   partial trees).
pub fn parse_json_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let events = scan_json_events_preserving_dups(bytes)?;

    let mut stack: Vec<NodeBuildFrame> = Vec::new();
    let mut root: Option<Node> = None;

    for ev in events {
        let res = match ev {
            JsonEvent::OpenObject => {
                stack.push(NodeBuildFrame::Object {
                    members: Vec::new(),
                    pending_key: None,
                });
                Ok(())
            }
            JsonEvent::OpenArray => {
                stack.push(NodeBuildFrame::Array(Vec::new()));
                Ok(())
            }
            JsonEvent::Key(k) => match stack.last_mut() {
                Some(NodeBuildFrame::Object { pending_key, .. }) => {
                    *pending_key = Some(Text::of(k.into_bytes()));
                    Ok(())
                }
                _ => Err("unexpected_key_outside_object"),
            },
            JsonEvent::Text(s) => attach_node(
                &mut stack,
                &mut root,
                Node::Text {
                    bytes: Text::of(s.into_bytes()),
                },
            ),
            JsonEvent::Number { raw, .. } => attach_node(
                &mut stack,
                &mut root,
                Node::Number {
                    bytes: Text::of(raw.into_bytes()),
                },
            ),
            JsonEvent::Flag(value) => attach_node(&mut stack, &mut root, Node::Flag { value }),
            JsonEvent::Null => attach_node(&mut stack, &mut root, Node::Null),
            JsonEvent::Close => match stack.pop() {
                Some(NodeBuildFrame::Array(items)) => {
                    attach_node(&mut stack, &mut root, Node::Array { items })
                }
                Some(NodeBuildFrame::Object { members, .. }) => {
                    attach_node(&mut stack, &mut root, Node::Object { members })
                }
                None => Err("unmatched_close_event"),
            },
        };
        if let Err(reason) = res {
            return Err(Refusal::BadFraming {
                part: "json_tree",
                detail: reason.to_owned(),
            });
        }
    }

    match root {
        Some(node) if stack.is_empty() => Ok(node),
        _ => Err(Refusal::BadFraming {
            part: "json_tree",
            detail: "incomplete_json_event_stream".to_owned(),
        }),
    }
}

// --- Pure compute-nothing date-time grammar slicers (§3.3 & §9) ----------------------------------
//
// No calendar arithmetic or range judgment happens here: the codec slices a written date-time
// string according to its origin's own syntax separators into raw field tokens (`year`, `month`,
// `day`, `hour`, `minute`, `second`, `offsetDirection`, `offsetHours`, `offsetMinutes`) so `exact`
// proves and runs the single universal calendar arithmetic for every source.

/// One step along a codec's known formatted date-time field path inside a [`Node`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SliceStep {
    Key(&'static [u8]),
    EachElement,
}

/// One step of a place a catalog states a grammar's reader slices a date-time at: a member of an
/// object, by its key, or each element of a list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlaceStep {
    Key(Vec<u8>),
    EachElement,
}

/// A place a grammar's reader slices a date-time at, from the root of a unit it reads, and the
/// date-time grammar of the text there, as the catalog states it from the schemas' formats.
pub type DateTimePlace = (Vec<PlaceStep>, DateTimeGrammar);

/// A step of a path to a date-time, whichever way the path is held.
trait Step {
    /// The key it names, or none where it is each element of a list.
    fn key(&self) -> Option<&[u8]>;
}

impl Step for SliceStep {
    fn key(&self) -> Option<&[u8]> {
        match self {
            SliceStep::Key(key) => Some(key),
            SliceStep::EachElement => None,
        }
    }
}

impl Step for PlaceStep {
    fn key(&self) -> Option<&[u8]> {
        match self {
            PlaceStep::Key(key) => Some(key),
            PlaceStep::EachElement => None,
        }
    }
}

/// Which date-time string grammar to slice at a leaf [`Node::Text`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DateTimeGrammar {
    /// RFC 3339 timestamp: `YYYY-MM-DD[Tt]hh:mm:ss(.frac)?(Z|z|[+-]hh:mm)`.
    Rfc3339,
    /// ISO calendar date: `YYYY-MM-DD`.
    IsoDate,
    /// IBKR TWS timestamp: `YYYYMMDD  HH:MM:SS[ <tz>]` or `YYYYMMDD-HH:MM:SS`.
    IbkrDateTime,
}

fn all_ascii_digits(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(u8::is_ascii_digit)
}

/// Slice an RFC 3339 date-time token into verbatim field tokens (zero calendar arithmetic, zero regex).
///
/// Only validates wire syntax (separators, digit positions, non-empty fraction after `.`, offset
/// syntax); calendar range checks, leap seconds, and sub-nanosecond precision belong strictly to
/// `exact`'s calendar evaluator.
pub fn slice_rfc3339_node(raw: &str) -> Result<Node, Refusal> {
    let b = raw.as_bytes();
    if b.is_empty() {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "empty".to_owned(),
        });
    }
    // Minimum length: "YYYY-MM-DDThh:mm:ssZ" = 20 bytes.
    if b.len() < 20 {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "too_short".to_owned(),
        });
    }
    if b[4] != b'-' || b[7] != b'-' || !matches!(b[10], b'T' | b't') {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "date_separator".to_owned(),
        });
    }
    let year = &b[0..4];
    let month = &b[5..7];
    let day = &b[8..10];
    if !all_ascii_digits(year) || !all_ascii_digits(month) || !all_ascii_digits(day) {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "date_digits".to_owned(),
        });
    }

    let rest = &b[11..];
    let (time_part, off_dir, off_hm) = if matches!(rest.last(), Some(b'Z' | b'z')) {
        // `Z`/`z` writes universal time directly; omit offsetHours/offsetMinutes (zero
        // synthesized `"00"` tokens; matches `exact::fit` `Direction::Universal`).
        let dir = &rest[rest.len() - 1..];
        (&rest[..rest.len() - 1], dir, None)
    } else if rest.len() >= 6
        && matches!(rest[rest.len() - 6], b'+' | b'-')
        && rest[rest.len() - 3] == b':'
    {
        let dir_idx = rest.len() - 6;
        let oh = &rest[dir_idx + 1..dir_idx + 3];
        let om = &rest[dir_idx + 4..];
        if !all_ascii_digits(oh) || !all_ascii_digits(om) {
            return Err(Refusal::BadFraming {
                part: "rfc3339_syntax",
                detail: "offset_digits".to_owned(),
            });
        }
        (
            &rest[..dir_idx],
            &rest[dir_idx..dir_idx + 1],
            Some((oh, om)),
        )
    } else {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "missing_offset".to_owned(),
        });
    };

    if time_part.len() < 8 || time_part[2] != b':' || time_part[5] != b':' {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "time_separator".to_owned(),
        });
    }
    let hour = &time_part[0..2];
    let minute = &time_part[3..5];
    let sec_whole = &time_part[6..8];
    if !all_ascii_digits(hour) || !all_ascii_digits(minute) || !all_ascii_digits(sec_whole) {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "time_digits".to_owned(),
        });
    }
    let second = &time_part[6..];
    if second.len() > 2 && (second[2] != b'.' || !all_ascii_digits(&second[3..])) {
        return Err(Refusal::BadFraming {
            part: "rfc3339_syntax",
            detail: "fraction_digits".to_owned(),
        });
    }

    let mut members = vec![
        member(b"year", node_text(year)),
        member(b"month", node_text(month)),
        member(b"day", node_text(day)),
        member(b"hour", node_text(hour)),
        member(b"minute", node_text(minute)),
        member(b"second", node_text(second)),
        member(b"offsetDirection", node_text(off_dir)),
    ];
    if let Some((off_h, off_m)) = off_hm {
        members.push(member(b"offsetHours", node_text(off_h)));
        members.push(member(b"offsetMinutes", node_text(off_m)));
    }

    Ok(Node::Object { members })
}

/// Slice an ISO `YYYY-MM-DD` date token into verbatim `{year, month, day}` tokens (zero arithmetic).
pub fn slice_iso_date_node(raw: &str) -> Result<Node, Refusal> {
    let b = raw.as_bytes();
    if b.is_empty() {
        return Err(Refusal::BadFraming {
            part: "iso_date_syntax",
            detail: "empty".to_owned(),
        });
    }
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return Err(Refusal::BadFraming {
            part: "iso_date_syntax",
            detail: "format".to_owned(),
        });
    }
    let year = &b[0..4];
    let month = &b[5..7];
    let day = &b[8..10];
    if !all_ascii_digits(year) || !all_ascii_digits(month) || !all_ascii_digits(day) {
        return Err(Refusal::BadFraming {
            part: "iso_date_syntax",
            detail: "digits".to_owned(),
        });
    }
    Ok(Node::Object {
        members: vec![
            member(b"year", node_text(year)),
            member(b"month", node_text(month)),
            member(b"day", node_text(day)),
        ],
    })
}

/// Slice an IBKR TWS timestamp (`YYYYMMDD  HH:MM:SS[ <tz>]` or `YYYYMMDD-HH:MM:SS`) into verbatim
/// calendar field tokens (zero arithmetic, zero timezone conversion).
pub fn slice_ibkr_datetime_node(raw: &str) -> Result<Node, Refusal> {
    let trimmed = raw.trim();
    let b = trimmed.as_bytes();
    if b.is_empty() {
        return Err(Refusal::BadFraming {
            part: "ibkr_datetime_syntax",
            detail: "empty".to_owned(),
        });
    }
    if b.len() < 17 {
        return Err(Refusal::BadFraming {
            part: "ibkr_datetime_syntax",
            detail: "too_short".to_owned(),
        });
    }
    let year = &b[0..4];
    let month = &b[4..6];
    let day = &b[6..8];
    if !all_ascii_digits(year) || !all_ascii_digits(month) || !all_ascii_digits(day) {
        return Err(Refusal::BadFraming {
            part: "ibkr_datetime_syntax",
            detail: "date_digits".to_owned(),
        });
    }
    let mut pos = 8usize;
    if b.get(pos) == Some(&b'-') {
        pos += 1;
    } else if b.get(pos) == Some(&b' ') {
        while b.get(pos) == Some(&b' ') {
            pos += 1;
        }
    } else {
        return Err(Refusal::BadFraming {
            part: "ibkr_datetime_syntax",
            detail: "separator".to_owned(),
        });
    }
    if pos + 8 > b.len() || b[pos + 2] != b':' || b[pos + 5] != b':' {
        return Err(Refusal::BadFraming {
            part: "ibkr_datetime_syntax",
            detail: "time_separator".to_owned(),
        });
    }
    let hour = &b[pos..pos + 2];
    let minute = &b[pos + 3..pos + 5];
    let second = &b[pos + 6..pos + 8];
    if !all_ascii_digits(hour) || !all_ascii_digits(minute) || !all_ascii_digits(second) {
        return Err(Refusal::BadFraming {
            part: "ibkr_datetime_syntax",
            detail: "time_digits".to_owned(),
        });
    }
    let mut members = vec![
        member(b"year", node_text(year)),
        member(b"month", node_text(month)),
        member(b"day", node_text(day)),
        member(b"hour", node_text(hour)),
        member(b"minute", node_text(minute)),
        member(b"second", node_text(second)),
    ];
    let rest = trimmed[pos + 8..].trim();
    if !rest.is_empty() {
        members.push(member(b"zone", node_text(rest.as_bytes())));
    }
    Ok(Node::Object { members })
}

/// Apply a codec's known formatted date-time slicing rules to matching leaf [`Node::Text`] fields
/// in place (skipping absent or `Null` fields cleanly without inventing values; returning
/// [`Refusal`] if any present text field violates its date-time syntax).
pub fn slice_datetime_fields(
    root: &mut Node,
    specs: &[(&[SliceStep], DateTimeGrammar)],
) -> Result<(), Refusal> {
    for (path, grammar) in specs {
        slice_path_in_place(root, path, *grammar)?;
    }
    Ok(())
}

/// Slice the date-times at the places a catalog states for a unit's grammar, in place, as
/// [`slice_datetime_fields`] does its own table's.
pub fn slice_datetime_places(root: &mut Node, places: &[DateTimePlace]) -> Result<(), Refusal> {
    for (path, grammar) in places {
        slice_path_in_place(root, path, *grammar)?;
    }
    Ok(())
}

fn slice_path_in_place<S: Step>(
    node: &mut Node,
    path: &[S],
    grammar: DateTimeGrammar,
) -> Result<(), Refusal> {
    let Some((first, rest)) = path.split_first() else {
        if let Node::Text { bytes } = node {
            let s = std::str::from_utf8(bytes.bytes()).map_err(|_| Refusal::InvalidUtf8)?;
            *node = match grammar {
                DateTimeGrammar::Rfc3339 => slice_rfc3339_node(s)?,
                DateTimeGrammar::IsoDate => slice_iso_date_node(s)?,
                DateTimeGrammar::IbkrDateTime => slice_ibkr_datetime_node(s)?,
            };
        }
        return Ok(());
    };

    match first.key() {
        Some(key) => {
            if let Node::Object { members } = node {
                let mut matches = 0usize;
                for m in members.iter() {
                    if m.key.is(key) {
                        matches += 1;
                    }
                }
                // Preserve duplicate keys untouched so `exact` rejects them as `Held::Twice` per §2.
                if matches == 1 {
                    for m in members.iter_mut() {
                        if m.key.is(key) {
                            slice_path_in_place(&mut m.value, rest, grammar)?;
                            break;
                        }
                    }
                }
            }
        }
        None => {
            if let Node::Array { items } = node {
                for item in items.iter_mut() {
                    slice_path_in_place(item, rest, grammar)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod retry_after_tests {
    //! A Retry-After field as the tree holds it: an HTTP-date sliced in each of the three forms
    //! RFC 9110 section 5.6.7 has a recipient accept, and anything else kept as written.

    use super::{retry_after_node, Node};

    /// What a sliced field holds under a key, as written.
    fn field(node: &Node, key: &str) -> Option<String> {
        let Node::Object { members } = node else {
            return None;
        };
        members
            .iter()
            .find(|member| member.key.bytes() == key.as_bytes())
            .and_then(|member| match &member.value {
                Node::Number { bytes } | Node::Text { bytes } => {
                    Some(String::from_utf8(bytes.bytes().to_vec()).expect("ASCII"))
                }
                Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null => None,
            })
    }

    fn fields(node: &Node, keys: &[&str]) -> Vec<Option<String>> {
        keys.iter().map(|key| field(node, key)).collect()
    }

    fn written(node: &Node) -> Option<String> {
        match node {
            Node::Text { bytes } => Some(String::from_utf8(bytes.bytes().to_vec()).expect("ASCII")),
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => None,
        }
    }

    /// RFC 9110's own example date, in each form: IMF-fixdate, rfc850-date (whose two-digit year
    /// the recipient reads), and asctime-date with one-digit and two-digit days. Delay-seconds,
    /// another zone, and a day written in one digit where two are due are kept as written.
    #[test]
    fn a_retry_after_date_is_sliced_in_each_form_a_recipient_accepts() {
        let keys = [
            "form",
            "year",
            "twoDigitYear",
            "month",
            "day",
            "hour",
            "minute",
            "second",
        ];
        let some = |values: [Option<&str>; 8]| -> Vec<Option<String>> {
            values
                .iter()
                .map(|value| value.map(str::to_owned))
                .collect()
        };
        assert_eq!(
            fields(&retry_after_node("Sun, 06 Nov 1994 08:49:37 GMT"), &keys),
            some([
                Some("IMF-fixdate"),
                Some("1994"),
                None,
                Some("11"),
                Some("06"),
                Some("08"),
                Some("49"),
                Some("37"),
            ])
        );
        assert_eq!(
            fields(&retry_after_node("Sunday, 06-Nov-94 08:49:37 GMT"), &keys),
            some([
                Some("rfc850-date"),
                None,
                Some("94"),
                Some("11"),
                Some("06"),
                Some("08"),
                Some("49"),
                Some("37"),
            ])
        );
        assert_eq!(
            fields(&retry_after_node("Sun Nov  6 08:49:37 1994"), &keys),
            some([
                Some("asctime-date"),
                Some("1994"),
                None,
                Some("11"),
                Some("6"),
                Some("08"),
                Some("49"),
                Some("37"),
            ])
        );
        assert_eq!(
            field(&retry_after_node("Sun Nov 16 08:49:37 1994"), "day"),
            Some("16".to_owned())
        );
        for kept in [
            "120",
            "soon",
            "Sun, 06 Nov 1994 08:49:37 UTC",
            "Sun, 6 Nov 1994 08:49:37 GMT",
        ] {
            assert_eq!(
                written(&retry_after_node(kept)),
                Some(kept.to_owned()),
                "{kept}"
            );
        }
    }
}
