//! Strict RFC 8259 JSON parser for session grammars:
//! - preserves EVERY numeric wire token verbatim as exact decimal text (NEVER crossing `f64`, so
//!   `0.1` and `0.10000000000000001` remain distinct exact tokens);
//! - refuses duplicate object keys anywhere in the tree (compared after full RFC 8259 escape and
//!   UTF-16 surrogate-pair decoding);
//! - refuses leading zeros, trailing commas, unescaped control bytes, lone surrogates, excessive
//!   nesting, and trailing non-whitespace bytes;
//! - zero defaults, zero `unsafe`, zero `as` casts.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use std::fmt;

use crate::Refusal;

/// Maximum permitted JSON nesting depth to guard against stack overflow on untrusted frames.
const MAX_DEPTH: usize = 256;

/// What failed when parsing JSON bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonFault {
    /// Bytes are not syntactically valid RFC 8259 JSON, or trailing bytes follow the root value.
    Syntax(String),
    /// An object states the same key more than once (after RFC 8259 escape decoding).
    DuplicateKey(String),
    /// The root value is not a JSON object where the grammar requires one.
    NotAnObject,
}

impl fmt::Display for JsonFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            JsonFault::Syntax(msg) => write!(f, "invalid JSON syntax: {msg}"),
            JsonFault::DuplicateKey(key) => write!(f, "duplicate JSON object key `{key}`"),
            JsonFault::NotAnObject => write!(f, "JSON root value is not an object"),
        }
    }
}

/// An exact RFC 8259 JSON number preserving its verbatim wire token without `f64` rounding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonNumber {
    raw: String,
}

impl JsonNumber {
    /// Exact verbatim numeric token as it appeared on the wire (e.g. `"0.1"`, `"0.10000000000000001"`).
    pub fn raw_token(&self) -> &str {
        &self.raw
    }

    /// Exact integer parse as `u64` (refuses fractional, negative, exponent, or out-of-range tokens).
    pub fn to_u64(&self, field: &'static str) -> Result<u64, Refusal> {
        if self.raw.contains('.') || self.raw.contains('e') || self.raw.contains('E') {
            return Err(Refusal::BadFieldType {
                field,
                expected: "u64 integer",
            });
        }
        self.raw.parse::<u64>().map_err(|_| Refusal::BadFieldType {
            field,
            expected: "u64 integer",
        })
    }

    /// Exact integer parse as `i64` (refuses fractional, exponent, or out-of-range tokens).
    pub fn to_i64(&self, field: &'static str) -> Result<i64, Refusal> {
        if self.raw.contains('.') || self.raw.contains('e') || self.raw.contains('E') {
            return Err(Refusal::BadFieldType {
                field,
                expected: "i64 integer",
            });
        }
        self.raw.parse::<i64>().map_err(|_| Refusal::BadFieldType {
            field,
            expected: "i64 integer",
        })
    }

    /// Exact wire token string (never rounded through binary floating point).
    pub fn to_canonical_string(&self) -> String {
        self.raw.clone()
    }
}

/// A JSON object whose keys are guaranteed unique at parse time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonObject {
    fields: BTreeMap<String, JsonValue>,
}

impl JsonObject {
    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        self.fields.get(key)
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.fields.contains_key(key)
    }

    pub fn keys(&self) -> impl Iterator<Item = &str> {
        self.fields.keys().map(String::as_str)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &JsonValue)> {
        self.fields.iter().map(|(k, v)| (k.as_str(), v))
    }

    pub fn len(&self) -> usize {
        self.fields.len()
    }

    pub fn is_empty(&self) -> bool {
        self.fields.is_empty()
    }

    /// Required UTF-8 string field.
    pub fn req_str(&self, field: &'static str) -> Result<&str, Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::String(s)) => Ok(s.as_str()),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "string",
            }),
        }
    }

    /// Optional string field: absent or JSON `null` returns `Ok(None)`; non-string returns refusal.
    pub fn opt_str(&self, field: &'static str) -> Result<Option<&str>, Refusal> {
        match self.fields.get(field) {
            None | Some(JsonValue::Null) => Ok(None),
            Some(JsonValue::String(s)) => Ok(Some(s.as_str())),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "string or null",
            }),
        }
    }

    /// Optional non-empty string field (treats absent, null, or `""` as `None`).
    pub fn opt_nonempty_str(&self, field: &'static str) -> Result<Option<&str>, Refusal> {
        match self.opt_str(field)? {
            Some(s) if !s.is_empty() => Ok(Some(s)),
            Some(_) | None => Ok(None),
        }
    }

    /// Required unsigned 64-bit integer field.
    pub fn req_u64(&self, field: &'static str) -> Result<u64, Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::Number(n)) => n.to_u64(field),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "u64 integer",
            }),
        }
    }

    /// Optional unsigned 64-bit integer field.
    pub fn opt_u64(&self, field: &'static str) -> Result<Option<u64>, Refusal> {
        match self.fields.get(field) {
            None | Some(JsonValue::Null) => Ok(None),
            Some(JsonValue::Number(n)) => Ok(Some(n.to_u64(field)?)),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "u64 integer",
            }),
        }
    }

    /// Required signed 64-bit integer field.
    pub fn req_i64(&self, field: &'static str) -> Result<i64, Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::Number(n)) => n.to_i64(field),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "i64 integer",
            }),
        }
    }

    /// Optional signed 64-bit integer field.
    pub fn opt_i64(&self, field: &'static str) -> Result<Option<i64>, Refusal> {
        match self.fields.get(field) {
            None | Some(JsonValue::Null) => Ok(None),
            Some(JsonValue::Number(n)) => Ok(Some(n.to_i64(field)?)),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "i64 integer",
            }),
        }
    }

    /// Optional boolean field: distinguishes absent (`None`) from explicit `Some(false)` / `Some(true)`.
    pub fn opt_bool(&self, field: &'static str) -> Result<Option<bool>, Refusal> {
        match self.fields.get(field) {
            None | Some(JsonValue::Null) => Ok(None),
            Some(JsonValue::Bool(b)) => Ok(Some(*b)),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "boolean or null",
            }),
        }
    }

    /// Required boolean field.
    pub fn req_bool(&self, field: &'static str) -> Result<bool, Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::Bool(b)) => Ok(*b),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "boolean",
            }),
        }
    }

    /// Required nested JSON object field.
    pub fn req_obj(&self, field: &'static str) -> Result<&JsonObject, Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::Object(obj)) => Ok(obj),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "object",
            }),
        }
    }

    /// Optional nested JSON object field.
    pub fn opt_obj(&self, field: &'static str) -> Result<Option<&JsonObject>, Refusal> {
        match self.fields.get(field) {
            None | Some(JsonValue::Null) => Ok(None),
            Some(JsonValue::Object(obj)) => Ok(Some(obj)),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "object or null",
            }),
        }
    }

    /// Required JSON array field.
    pub fn req_array(&self, field: &'static str) -> Result<&[JsonValue], Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::Array(arr)) => Ok(arr.as_slice()),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "array",
            }),
        }
    }

    /// Optional JSON array field.
    pub fn opt_array(&self, field: &'static str) -> Result<Option<&[JsonValue]>, Refusal> {
        match self.fields.get(field) {
            None | Some(JsonValue::Null) => Ok(None),
            Some(JsonValue::Array(arr)) => Ok(Some(arr.as_slice())),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "array or null",
            }),
        }
    }

    /// Required numeric field returned as its exact verbatim decimal wire token.
    pub fn req_number_string(&self, field: &'static str) -> Result<String, Refusal> {
        match self.fields.get(field) {
            None => Err(Refusal::MissingField { field }),
            Some(JsonValue::Number(n)) => Ok(n.to_canonical_string()),
            Some(JsonValue::String(s)) => Ok(s.clone()),
            Some(_) => Err(Refusal::BadFieldType {
                field,
                expected: "number or numeric string",
            }),
        }
    }
}

/// Strict JSON value tree preserving exact numeric tokens.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Number(JsonNumber),
    String(String),
    Array(Vec<JsonValue>),
    Object(JsonObject),
}

impl JsonValue {
    pub fn as_obj(&self, field: &'static str) -> Result<&JsonObject, Refusal> {
        match self {
            JsonValue::Object(obj) => Ok(obj),
            JsonValue::Null
            | JsonValue::Bool(_)
            | JsonValue::Number(_)
            | JsonValue::String(_)
            | JsonValue::Array(_) => Err(Refusal::BadFieldType {
                field,
                expected: "object",
            }),
        }
    }

    pub fn as_str(&self, field: &'static str) -> Result<&str, Refusal> {
        match self {
            JsonValue::String(s) => Ok(s.as_str()),
            JsonValue::Null
            | JsonValue::Bool(_)
            | JsonValue::Number(_)
            | JsonValue::Array(_)
            | JsonValue::Object(_) => Err(Refusal::BadFieldType {
                field,
                expected: "string",
            }),
        }
    }
}

// --- Zero-f64 exact RFC 8259 recursive-descent parser ---------------------------------------------

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Parser {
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

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, Refusal> {
        if depth > MAX_DEPTH {
            return Err(self.syntax("nesting depth exceeds limit"));
        }
        self.skip_ws();
        match self.peek() {
            Some(b'n') => self.parse_literal(b"null", JsonValue::Null),
            Some(b't') => self.parse_literal(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.parse_literal(b"false", JsonValue::Bool(false)),
            Some(b'"') => Ok(JsonValue::String(self.parse_string()?)),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'{') => Ok(JsonValue::Object(self.parse_object(depth + 1)?)),
            Some(b'-' | b'0'..=b'9') => Ok(JsonValue::Number(self.parse_number()?)),
            Some(other) => Err(self.syntax(format!("unexpected byte 0x{other:02x}"))),
            None => Err(self.syntax("unexpected end of input")),
        }
    }

    fn parse_literal(&mut self, expected: &[u8], value: JsonValue) -> Result<JsonValue, Refusal> {
        if self.bytes[self.pos..].starts_with(expected) {
            self.pos += expected.len();
            Ok(value)
        } else {
            Err(self.syntax("invalid literal"))
        }
    }

    fn parse_number(&mut self) -> Result<JsonNumber, Refusal> {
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
            _ => return Err(self.syntax("expected digit in JSON number")),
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
        Ok(JsonNumber {
            raw: self.src[start..self.pos].to_owned(),
        })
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
                    let esc = self
                        .bump()
                        .ok_or_else(|| self.syntax("unterminated escape"))?;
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
                                // High surrogate MUST be followed immediately by \uXXXX low surrogate.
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
                                let ch = char::from_u32(scalar)
                                    .ok_or_else(|| self.syntax("invalid surrogate scalar"))?;
                                out.push(ch);
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(self.syntax("lone low UTF-16 surrogate"));
                            } else {
                                let ch = char::from_u32(u32::from(code))
                                    .ok_or_else(|| self.syntax("invalid unicode escape"))?;
                                out.push(ch);
                            }
                        }
                        _ => return Err(self.syntax("invalid escape sequence")),
                    }
                    chunk_start = self.pos;
                }
                0x00..=0x1F => {
                    return Err(self.syntax("unescaped control character in JSON string"));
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
            let b = self
                .bump()
                .ok_or_else(|| self.syntax("truncated \\uXXXX escape"))?;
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

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, Refusal> {
        if self.bump() != Some(b'[') {
            return Err(self.syntax("expected '['"));
        }
        let mut out = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(out));
        }
        loop {
            let elem = self.parse_value(depth)?;
            out.push(elem);
            self.skip_ws();
            match self.bump() {
                Some(b',') => continue,
                Some(b']') => return Ok(JsonValue::Array(out)),
                _ => return Err(self.syntax("expected ',' or ']' in array")),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonObject, Refusal> {
        if self.bump() != Some(b'{') {
            return Err(self.syntax("expected '{'"));
        }
        let mut fields = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonObject { fields });
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(self.syntax("expected string key in object"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.bump() != Some(b':') {
                return Err(self.syntax("expected ':' after object key"));
            }
            let value = self.parse_value(depth)?;
            match fields.entry(key) {
                Entry::Vacant(slot) => {
                    slot.insert(value);
                }
                Entry::Occupied(existing) => {
                    return Err(Refusal::Json(JsonFault::DuplicateKey(
                        existing.key().clone(),
                    )));
                }
            }
            self.skip_ws();
            match self.bump() {
                Some(b',') => continue,
                Some(b'}') => return Ok(JsonObject { fields }),
                _ => return Err(self.syntax("expected ',' or '}' in object")),
            }
        }
    }
}

/// Parse UTF-8 JSON bytes, refusing duplicate object keys and preserving exact numeric tokens.
pub fn parse_value(bytes: &[u8]) -> Result<JsonValue, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    let mut parser = Parser::new(text);
    let val = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(parser.syntax("trailing characters after JSON value"));
    }
    Ok(val)
}

/// Parse UTF-8 JSON bytes whose root value must be an object with unique keys.
pub fn parse_object(bytes: &[u8]) -> Result<JsonObject, Refusal> {
    match parse_value(bytes)? {
        JsonValue::Object(obj) => Ok(obj),
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Number(_)
        | JsonValue::String(_)
        | JsonValue::Array(_) => Err(Refusal::Json(JsonFault::NotAnObject)),
    }
}
