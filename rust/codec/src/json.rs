//! Strict JSON parsing for session grammars: refuses duplicate object keys (compared after
//! JSON escape decoding) and preserves exact signed/unsigned integers, floats, strings, booleans,
//! nulls, arrays, and objects with zero defaults.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use std::fmt;

use serde::de::{Deserializer, MapAccess, SeqAccess, Visitor};

use crate::Refusal;

/// What failed when parsing JSON bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonFault {
    /// Bytes are not syntactically valid JSON, or trailing bytes follow the root value.
    Syntax(String),
    /// An object states the same key more than once (after JSON escape decoding).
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

/// An exact JSON number representation preserving integers distinctly from floating-point tokens.
#[derive(Debug, Clone, PartialEq)]
pub enum JsonNumber {
    U64(u64),
    I64(i64),
    F64(f64),
}

impl JsonNumber {
    pub fn to_u64(&self, field: &'static str) -> Result<u64, Refusal> {
        match self {
            JsonNumber::U64(v) => Ok(*v),
            JsonNumber::I64(v) => u64::try_from(*v).map_err(|_| Refusal::BadFieldType {
                field,
                expected: "u64 integer",
            }),
            JsonNumber::F64(_) => Err(Refusal::BadFieldType {
                field,
                expected: "u64 integer",
            }),
        }
    }

    pub fn to_i64(&self, field: &'static str) -> Result<i64, Refusal> {
        match self {
            JsonNumber::I64(v) => Ok(*v),
            JsonNumber::U64(v) => i64::try_from(*v).map_err(|_| Refusal::BadFieldType {
                field,
                expected: "i64 integer",
            }),
            JsonNumber::F64(_) => Err(Refusal::BadFieldType {
                field,
                expected: "i64 integer",
            }),
        }
    }

    /// Canonical decimal string representation of the numeric token.
    pub fn to_canonical_string(&self) -> String {
        match self {
            JsonNumber::U64(v) => v.to_string(),
            JsonNumber::I64(v) => v.to_string(),
            JsonNumber::F64(v) => v.to_string(),
        }
    }
}

/// A JSON object whose keys are guaranteed unique at parse time.
#[derive(Debug, Clone, PartialEq)]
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

    /// Required numeric field returned as its canonical decimal string.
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

/// Strict JSON value tree.
#[derive(Debug, Clone, PartialEq)]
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

struct StrictJsonVisitor<'a> {
    duplicate_key: &'a mut Option<String>,
}

impl<'de> Visitor<'de> for StrictJsonVisitor<'_> {
    type Value = JsonValue;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid JSON value with unique object keys")
    }

    fn visit_bool<E>(self, value: bool) -> Result<Self::Value, E> {
        Ok(JsonValue::Bool(value))
    }

    fn visit_i64<E>(self, value: i64) -> Result<Self::Value, E> {
        Ok(JsonValue::Number(JsonNumber::I64(value)))
    }

    fn visit_u64<E>(self, value: u64) -> Result<Self::Value, E> {
        Ok(JsonValue::Number(JsonNumber::U64(value)))
    }

    fn visit_f64<E>(self, value: f64) -> Result<Self::Value, E> {
        Ok(JsonValue::Number(JsonNumber::F64(value)))
    }

    fn visit_str<E>(self, value: &str) -> Result<Self::Value, E> {
        Ok(JsonValue::String(value.to_owned()))
    }

    fn visit_string<E>(self, value: String) -> Result<Self::Value, E> {
        Ok(JsonValue::String(value))
    }

    fn visit_none<E>(self) -> Result<Self::Value, E> {
        Ok(JsonValue::Null)
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E> {
        Ok(JsonValue::Null)
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut out = Vec::new();
        while let Some(elem) = seq.next_element_seed(StrictJsonSeed {
            duplicate_key: self.duplicate_key,
        })? {
            out.push(elem);
        }
        Ok(JsonValue::Array(out))
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut fields = BTreeMap::new();
        while let Some(key) = map.next_key::<String>()? {
            let value = map.next_value_seed(StrictJsonSeed {
                duplicate_key: self.duplicate_key,
            })?;
            match fields.entry(key) {
                Entry::Vacant(slot) => {
                    slot.insert(value);
                }
                Entry::Occupied(existing) => {
                    *self.duplicate_key = Some(existing.key().clone());
                    return Err(serde::de::Error::custom("duplicate JSON object key"));
                }
            }
        }
        Ok(JsonValue::Object(JsonObject { fields }))
    }
}

struct StrictJsonSeed<'a> {
    duplicate_key: &'a mut Option<String>,
}

impl<'de> serde::de::DeserializeSeed<'de> for StrictJsonSeed<'_> {
    type Value = JsonValue;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_any(StrictJsonVisitor {
            duplicate_key: self.duplicate_key,
        })
    }
}

/// Parse UTF-8 JSON bytes, refusing duplicate object keys anywhere in the tree.
pub fn parse_value(bytes: &[u8]) -> Result<JsonValue, Refusal> {
    use serde::de::DeserializeSeed;
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    let mut duplicate_key: Option<String> = None;
    let mut de = serde_json::Deserializer::from_str(text);
    let parsed = StrictJsonSeed {
        duplicate_key: &mut duplicate_key,
    }
    .deserialize(&mut de);
    if let Some(key) = duplicate_key {
        return Err(Refusal::Json(JsonFault::DuplicateKey(key)));
    }
    let val = parsed.map_err(|err| Refusal::Json(JsonFault::Syntax(err.to_string())))?;
    de.end()
        .map_err(|err| Refusal::Json(JsonFault::Syntax(err.to_string())))?;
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
