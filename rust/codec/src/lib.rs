//! Origin-named session grammars: typed acquisition request forms and wire projections.
//!
//! Each module corresponds to one session grammar as its origin names it and serves two roles
//! at the desk's capture and decode boundary:
//!
//! 1. **Request forms:** construct wire bytes for read/subscription operations permitted by the
//!    origin's grammar, enforcing documented structural bounds at construction (shard bounds,
//!    per-subscription market limits, per-session L2 limits, `regulatorySnapshot = false`).
//!    Order-submission and order-preview operations have no constructor in these capture grammars.
//! 2. **Wire projections:** decode received transport units into closed grammar enumerations
//!    carrying the origin's subscription/request identity, sequence number, subject keys, pull
//!    references, source instants (with explicit clock unit), end markers, and cursors.
//!
//! This crate depends on nothing of ours (`tape`, `wire`, `exact`). It makes no claim about what
//! a message establishes in the world: meaning belongs strictly to `exact`'s single `Establishes`
//! evaluator. Absent wire fields stay `None` (an absent field asserts nothing), duplicate JSON
//! object keys are refused, and unknown message types or variants return a typed [`Refusal`].

#![forbid(unsafe_code)]

pub mod catalog_sources;
pub mod coinbase_rest_v3;
pub mod coinbase_ws_advanced;
pub mod ibkr_tws;
pub mod json;
pub mod kalshi_rest_v2;
pub mod kalshi_ws_sbe_v1;
pub mod kalshi_ws_v2;
pub mod pmus_rest_retail;
pub mod pmus_ws_retail;

use std::fmt;

use crate::json::JsonFault;

/// A typed refusal naming the exact part of a request or received unit that failed grammar checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// Bytes are not valid UTF-8 where the grammar requires UTF-8 text.
    InvalidUtf8,
    /// JSON syntax, duplicate object key, or type fault.
    Json(JsonFault),
    /// A required field is absent from the wire unit.
    MissingField { field: &'static str },
    /// A field is present with a type or representation the grammar does not admit.
    BadFieldType {
        field: &'static str,
        expected: &'static str,
    },
    /// A closed enumeration carried a string or code outside the grammar's known variants.
    UnknownVariant { field: &'static str, value: String },
    /// A wire unit ended before its declared length or fixed header finished.
    Truncated {
        part: &'static str,
        needed: usize,
        actual: usize,
    },
    /// A binary or text wire frame failed framing or schema validation.
    BadFraming { part: &'static str, detail: String },
    /// A request parameter violated a documented grammar bound.
    RequestBound {
        parameter: &'static str,
        detail: String,
    },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::InvalidUtf8 => write!(f, "bytes are not valid UTF-8"),
            Refusal::Json(fault) => write!(f, "json fault: {fault}"),
            Refusal::MissingField { field } => write!(f, "missing required field `{field}`"),
            Refusal::BadFieldType { field, expected } => {
                write!(f, "field `{field}` does not match expected {expected}")
            }
            Refusal::UnknownVariant { field, value } => {
                write!(f, "unknown variant for `{field}`: `{value}`")
            }
            Refusal::Truncated {
                part,
                needed,
                actual,
            } => write!(
                f,
                "truncated `{part}`: needed at least {needed} bytes, got {actual}"
            ),
            Refusal::BadFraming { part, detail } => {
                write!(f, "bad framing in `{part}`: {detail}")
            }
            Refusal::RequestBound { parameter, detail } => {
                write!(f, "request bound violated for `{parameter}`: {detail}")
            }
        }
    }
}

impl std::error::Error for Refusal {}

impl From<JsonFault> for Refusal {
    fn from(fault: JsonFault) -> Self {
        Refusal::Json(fault)
    }
}

/// A timestamp stated by a source, kept with its exact declared clock unit and precision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceInstant {
    /// Whole Unix seconds (e.g. Kalshi `determination_ts`, IBKR `LAST_TIMESTAMP`).
    UnixSeconds(i64),
    /// Unix milliseconds (e.g. Kalshi `ts_ms` / `sending_ts_ms`, IBKR `RTVolume` / `errorTime`).
    UnixMillis(i64),
    /// Unix microseconds (e.g. Kalshi `milestone_updated.last_updated_ts_us`).
    UnixMicros(i64),
    /// RFC 3339 timestamp string as written by the origin (preserving sub-second precision).
    Rfc3339(String),
    /// Exchange-internal monotonic counter (e.g. Kalshi `orderbook_delta.clock`).
    ExchangeClock(u64),
    /// Origin-formatted non-RFC3339 timestamp string (e.g. IBKR handshake or execution time).
    OriginText(String),
}

/// An opaque entity identifier in its writer's namespace (never parsed by prefix or substring).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SubjectKey {
    pub namespace: &'static str,
    pub key: String,
}

impl SubjectKey {
    pub fn new(namespace: &'static str, key: impl Into<String>) -> Self {
        SubjectKey {
            namespace,
            key: key.into(),
        }
    }
}

/// A pull-dependency edge explicitly stated by a wire unit (e.g. market -> event, combo -> leg,
/// market -> governing document URL, or milestone -> related event).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PullReference {
    pub relation: &'static str,
    pub target: SubjectKey,
}

impl PullReference {
    pub fn new(relation: &'static str, namespace: &'static str, key: impl Into<String>) -> Self {
        PullReference {
            relation,
            target: SubjectKey::new(namespace, key),
        }
    }
}

/// A read-only HTTP GET request produced by a REST session grammar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpGetRequest {
    /// Target host (without scheme).
    pub host: &'static str,
    /// Path component without query string (the exact string used in Kalshi/PMUS signatures).
    pub path: String,
    /// Optional encoded query string without leading `?`.
    pub query: Option<String>,
    /// Whether the endpoint requires authenticated signing headers from `wire`.
    pub auth_required: bool,
}

impl HttpGetRequest {
    /// Full HTTP/1.1 request-target (`path` or `path?query`).
    pub fn target(&self) -> String {
        match &self.query {
            Some(q) if !q.is_empty() => format!("{}?{q}", self.path),
            Some(_) | None => self.path.clone(),
        }
    }
}

/// Encode a percent-encoded HTTP query component (RFC 3986 unreserved characters kept verbatim).
pub(crate) fn percent_encode(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for byte in raw.bytes() {
        let unreserved = byte.is_ascii_alphanumeric()
            || byte == b'-'
            || byte == b'.'
            || byte == b'_'
            || byte == b'~';
        if unreserved {
            out.push(char::from(byte));
        } else {
            const HEX: &[u8; 16] = b"0123456789ABCDEF";
            out.push('%');
            out.push(char::from(HEX[usize::from(byte >> 4)]));
            out.push(char::from(HEX[usize::from(byte & 0x0f)]));
        }
    }
    out
}

/// Build an encoded query string from ordered `(key, value)` pairs.
pub(crate) fn encode_query(pairs: &[(&str, String)]) -> Option<String> {
    if pairs.is_empty() {
        return None;
    }
    let mut out = String::new();
    for (idx, (k, v)) in pairs.iter().enumerate() {
        if idx > 0 {
            out.push('&');
        }
        out.push_str(&percent_encode(k));
        out.push('=');
        out.push_str(&percent_encode(v));
    }
    Some(out)
}
