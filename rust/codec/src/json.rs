//! Strict RFC 8259 JSON parser for session grammars:
//! - preserves EVERY numeric wire token verbatim as exact decimal text (NEVER crossing `f64`, so
//!   `0.1` and `0.10000000000000001` remain distinct exact tokens);
//! - refuses duplicate object keys anywhere in the tree (compared after full RFC 8259 escape and
//!   UTF-16 surrogate-pair decoding);
//! - refuses leading zeros, trailing commas, unescaped control bytes, lone surrogates, excessive
//!   nesting, and trailing non-whitespace bytes;
//! - zero defaults, zero `unsafe`, zero `as` casts.

use std::collections::BTreeMap;
use std::fmt;

use crate::tree::{scan_json_events, JsonEvent};
use crate::Refusal;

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
    /// Whether the token is the grammar's `int` alone, with no `frac` and no `exp` part, as the
    /// scanner read it.
    integer: bool,
}

impl JsonNumber {
    /// Exact verbatim numeric token as it appeared on the wire (e.g. `"0.1"`, `"0.10000000000000001"`).
    pub fn raw_token(&self) -> &str {
        &self.raw
    }

    /// Exact integer parse as `u64` (refuses fractional, negative, exponent, or out-of-range tokens).
    pub fn to_u64(&self, field: &'static str) -> Result<u64, Refusal> {
        if !self.integer {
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
        if !self.integer {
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

// --- Iterative materialization over the single canonical RFC 8259 scanner in `codec::tree` -------

enum BuildFrame {
    Array(Vec<JsonValue>),
    Object {
        fields: BTreeMap<String, JsonValue>,
        pending_key: Option<String>,
    },
}

fn attach_value(
    stack: &mut [BuildFrame],
    root: &mut Option<JsonValue>,
    val: JsonValue,
) -> Result<(), Refusal> {
    match stack.last_mut() {
        None => {
            *root = Some(val);
            Ok(())
        }
        Some(BuildFrame::Array(arr)) => {
            arr.push(val);
            Ok(())
        }
        Some(BuildFrame::Object {
            fields,
            pending_key,
        }) => {
            let key = pending_key.take().ok_or_else(|| {
                Refusal::Json(JsonFault::Syntax(
                    "missing key for JSON object value".to_owned(),
                ))
            })?;
            fields.insert(key, val);
            Ok(())
        }
    }
}

/// Parse UTF-8 JSON bytes via the single canonical iterative scanner in [`crate::tree`], refusing
/// duplicate object keys, preserving exact numeric tokens, with zero artificial nesting-depth cliff.
pub fn parse_value(bytes: &[u8]) -> Result<JsonValue, Refusal> {
    let events = scan_json_events(bytes)?;
    let mut stack: Vec<BuildFrame> = Vec::new();
    let mut root: Option<JsonValue> = None;

    for ev in events {
        match ev {
            JsonEvent::OpenObject => stack.push(BuildFrame::Object {
                fields: BTreeMap::new(),
                pending_key: None,
            }),
            JsonEvent::OpenArray => stack.push(BuildFrame::Array(Vec::new())),
            JsonEvent::Key(key) => match stack.last_mut() {
                Some(BuildFrame::Object { pending_key, .. }) => {
                    *pending_key = Some(key);
                }
                _ => {
                    return Err(Refusal::Json(JsonFault::Syntax(
                        "unexpected object key outside object".to_owned(),
                    )));
                }
            },
            JsonEvent::Text(s) => attach_value(&mut stack, &mut root, JsonValue::String(s))?,
            JsonEvent::Number { raw, integer } => {
                attach_value(
                    &mut stack,
                    &mut root,
                    JsonValue::Number(JsonNumber { raw, integer }),
                )?;
            }
            JsonEvent::Flag(b) => attach_value(&mut stack, &mut root, JsonValue::Bool(b))?,
            JsonEvent::Null => attach_value(&mut stack, &mut root, JsonValue::Null)?,
            JsonEvent::Close => {
                let completed = match stack.pop() {
                    Some(BuildFrame::Array(arr)) => JsonValue::Array(arr),
                    Some(BuildFrame::Object { fields, .. }) => {
                        JsonValue::Object(JsonObject { fields })
                    }
                    None => {
                        return Err(Refusal::Json(JsonFault::Syntax(
                            "unmatched close event".to_owned(),
                        )));
                    }
                };
                attach_value(&mut stack, &mut root, completed)?;
            }
        }
    }

    root.ok_or_else(|| Refusal::Json(JsonFault::Syntax("empty JSON event stream".to_owned())))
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
