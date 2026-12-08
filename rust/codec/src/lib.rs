//! Origin-named session grammars: typed acquisition request forms and wire projections.
//!
//! Each module corresponds to one session grammar as its origin names it and serves two roles
//! at the desk's capture and decode boundary:
//!
//! 1. **Request forms:** ONE unified `Request` enum per origin covering every operation the
//!    origin's protocol grammar admits (reads, subscriptions, margin previews, and log-writing
//!    order/quote operations), carrying a closed [`NormalizedOperationKind`] and enforcing
//!    documented structural bounds at construction. Authorization of log-writing operations belongs
//!    strictly to the LCF move-consumed `(Handoff, Synced)` / `Authorized*` witness boundary.
//! 2. **Wire projections:** project raw wire bytes directly into [`exact::tree::Node`] (the
//!    desk's single canonical §2 tree type, zero duplicate representation, zero builder misuse)
//!    alongside typed session grammar projections for transport routing, sequence continuity, and
//!    pull edges.
//!
//! This crate depends solely on `exact` (for [`exact::tree::Node`]). It
//! makes no claim about what a message establishes in the world: meaning belongs strictly to
//! `exact`'s single evaluator. Every wire projector produces a whole valid [`exact::tree::Node`]
//! or returns [`Refusal`] when the frame is not of its grammar (zero partial trees). Duplicate JSON
//! object keys are preserved in [`exact::tree::Node`] as written per §2 (and refused in
//! `codec::json`), absent wire fields stay `None`, and unknown message types or variants return a
//! typed [`Refusal`].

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
pub mod primary_sources;
pub mod rows_description;
pub mod tree;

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

/// Closed normalized protocol operation kind (derived strictly from the typed request encoder,
/// never from caller-supplied labels — binds directly to `MaySend` authority checks and `world.json`
/// `wireBinding.normalizedOp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NormalizedOperationKind {
    Read,
    CreateOrder,
    CancelOrder,
    ModifyOrder,
    CreateQuote,
    ConfirmQuote,
    DeleteQuote,
    PreviewMargin,
}

impl NormalizedOperationKind {
    /// Whether executing this operation can mutate counterparty state / write the venue log.
    pub fn writes_log(self) -> bool {
        match self {
            NormalizedOperationKind::Read | NormalizedOperationKind::PreviewMargin => false,
            NormalizedOperationKind::CreateOrder
            | NormalizedOperationKind::CancelOrder
            | NormalizedOperationKind::ModifyOrder
            | NormalizedOperationKind::CreateQuote
            | NormalizedOperationKind::ConfirmQuote
            | NormalizedOperationKind::DeleteQuote => true,
        }
    }
}

/// The single canonical HTTP/1.1 protocol request produced by every REST/catalog grammar.
///
/// Unifies read, margin-preview, and log-writing operations under one type carrying its closed
/// [`NormalizedOperationKind`]; authorization for log-writing operations belongs to the LCF
/// move-consumed `AuthorizedRequest` / `(Handoff, Synced)` boundary, never to duplicate enums.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedHttpRequest {
    pub op: NormalizedOperationKind,
    /// True iff this request can write the counterparty's log (never auto-retried on indeterminate write).
    pub writes_log: bool,
    /// Explicit retry policy matching `rows/world.json` (`writes_log => !retry_on_indeterminate_write`).
    pub retry_on_indeterminate_write: bool,
    pub host: String,
    pub method: String,
    /// Path component without query string (exact string signed by TimestampMethodPath signers).
    pub path: String,
    /// Optional encoded query string without leading `?`.
    pub query: Option<String>,
    /// Extra content headers (e.g. `Content-Type: application/json`), excluding auth secrets.
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
    pub auth_required: bool,
}

impl EncodedHttpRequest {
    /// Build a read-only GET request (idempotent, `writes_log = false`).
    pub fn get(
        host: impl Into<String>,
        path: impl Into<String>,
        query: Option<String>,
        auth_required: bool,
    ) -> Self {
        EncodedHttpRequest {
            op: NormalizedOperationKind::Read,
            writes_log: false,
            retry_on_indeterminate_write: true,
            host: host.into(),
            method: "GET".to_owned(),
            path: path.into(),
            query,
            headers: Vec::new(),
            body: Vec::new(),
            auth_required,
        }
    }

    /// Full HTTP/1.1 request-target (`path` or `path?query`).
    pub fn target(&self) -> String {
        match &self.query {
            Some(q) if !q.is_empty() => format!("{}?{q}", self.path),
            Some(_) | None => self.path.clone(),
        }
    }
}

/// Closed MECE enumeration of every wire encoding projected directly into [`exact::tree::Node`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WireEncoding {
    Json,
    Sbe,
    Tws,
    NtpV4,
    Csv,
    S3ListXml,
    FtpNlst,
    OpaqueDocument,
}

impl WireEncoding {
    /// Parse a wire encoding label from data (`establishes.json`, fixtures, or capture metadata).
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "json" => Some(WireEncoding::Json),
            "sbe" => Some(WireEncoding::Sbe),
            "tws_proto" | "tws_text" | "tws" => Some(WireEncoding::Tws),
            "ntp_v4" => Some(WireEncoding::NtpV4),
            "csv" => Some(WireEncoding::Csv),
            "s3_list_xml" => Some(WireEncoding::S3ListXml),
            "ftp_nlst" => Some(WireEncoding::FtpNlst),
            "opaque_document" | "document" => Some(WireEncoding::OpaqueDocument),
            _ => None,
        }
    }
}

/// Project one raw wire frame directly into a whole [`exact::tree::Node`] using its typed
/// [`WireEncoding`], or return [`Refusal`] when the frame is not of that encoding's grammar.
pub fn project_encoding_node(
    encoding: WireEncoding,
    bytes: &[u8],
) -> Result<exact::tree::Node, Refusal> {
    match encoding {
        WireEncoding::Json => tree::parse_json_node(bytes),
        WireEncoding::Sbe => kalshi_ws_sbe_v1::project_node(bytes),
        WireEncoding::Tws => ibkr_tws::project_node(bytes),
        WireEncoding::NtpV4 => primary_sources::project_ntp_v4_node(bytes),
        WireEncoding::Csv => catalog_sources::project_csv_node(bytes),
        WireEncoding::S3ListXml => catalog_sources::project_s3_list_xml_node(bytes),
        WireEncoding::FtpNlst => catalog_sources::project_ftp_nlst_node(bytes),
        WireEncoding::OpaqueDocument => Ok(primary_sources::project_opaque_bytes_node(bytes)),
    }
}

/// Project one raw wire frame directly into a whole [`exact::tree::Node`] dispatched by wire
/// encoding label, or return [`Refusal`] when unsupported or malformed.
pub fn project_wire_node(encoding: &str, bytes: &[u8]) -> Result<exact::tree::Node, Refusal> {
    match WireEncoding::parse(encoding) {
        Some(enc) => project_encoding_node(enc, bytes),
        None => Err(Refusal::UnknownVariant {
            field: "wire_encoding",
            value: encoding.to_owned(),
        }),
    }
}

/// Return the base grammar channel before any canonical `;name=value` parameters.
pub fn channel_base(channel: &str) -> &str {
    match channel.split_once(';') {
        Some((base, _)) => base,
        None => channel,
    }
}

/// Strictly parse canonical `;name=value` parameters carried on a channel name
/// (e.g., `kalshi/trade-api/ws/v2;use_yes_price=true;key=<id>`).
///
/// Refuses empty bases, empty names or values, segments lacking `=`, whitespace, or duplicate
/// parameter names.
pub fn channel_params(channel: &str) -> Result<Vec<(&str, &str)>, Refusal> {
    let mut parts = channel.split(';');
    let Some(base) = parts.next() else {
        return Err(Refusal::BadFraming {
            part: "channel_name",
            detail: "empty channel".to_owned(),
        });
    };
    if base.is_empty() || base.bytes().any(|b| b.is_ascii_whitespace() || b == b'=') {
        return Err(Refusal::BadFraming {
            part: "channel_name",
            detail: format!("invalid channel base {base:?}"),
        });
    }
    let mut out: Vec<(&str, &str)> = Vec::new();
    for seg in parts {
        let Some((name, value)) = seg.split_once('=') else {
            return Err(Refusal::BadFraming {
                part: "channel_param",
                detail: format!("channel parameter segment {seg:?} missing '='"),
            });
        };
        if name.is_empty()
            || value.is_empty()
            || name.bytes().any(|b| b.is_ascii_whitespace() || b == b'=')
            || value.bytes().any(|b| b.is_ascii_whitespace() || b == b'=')
        {
            return Err(Refusal::BadFraming {
                part: "channel_param",
                detail: format!("invalid channel parameter {seg:?}"),
            });
        }
        if out.iter().any(|(existing, _)| *existing == name) {
            return Err(Refusal::BadFraming {
                part: "channel_param",
                detail: format!("duplicate channel parameter {name:?}"),
            });
        }
        out.push((name, value));
    }
    Ok(out)
}

/// Build canonical channel bytes (`base` followed by `;name=value` in the grammar's declared order).
pub fn canonical_channel(base: &str, params: &[(&str, &str)]) -> Result<String, Refusal> {
    if base.is_empty()
        || base
            .bytes()
            .any(|b| b.is_ascii_whitespace() || b == b';' || b == b'=')
    {
        return Err(Refusal::BadFraming {
            part: "channel_name",
            detail: format!("invalid base channel {base:?}"),
        });
    }
    let mut out = base.to_owned();
    let mut seen: Vec<&str> = Vec::with_capacity(params.len());
    for &(name, value) in params {
        if name.is_empty()
            || value.is_empty()
            || name
                .bytes()
                .any(|b| b.is_ascii_whitespace() || b == b';' || b == b'=')
            || value
                .bytes()
                .any(|b| b.is_ascii_whitespace() || b == b';' || b == b'=')
        {
            return Err(Refusal::BadFraming {
                part: "channel_param",
                detail: format!("invalid canonical channel param ({name:?}, {value:?})"),
            });
        }
        if seen.contains(&name) {
            return Err(Refusal::BadFraming {
                part: "channel_param",
                detail: format!("duplicate canonical channel param {name:?}"),
            });
        }
        seen.push(name);
        out.push(';');
        out.push_str(name);
        out.push('=');
        out.push_str(value);
    }
    Ok(out)
}

/// Project one raw wire frame directly into a whole [`exact::tree::Node`] using its origin grammar
/// channel (`Opened.channel`), applying that grammar's own date-time token slicing (§3.3 & §9), or
/// return [`Refusal`] when the frame is not of that channel's grammar.
///
/// Accepts canonical meaning-bearing channel parameters (`;use_yes_price=true`, `;key=<id>`) and
/// one-channel-per-endpoint REST channel identifiers (`kalshi/trade-api/v2/...`, `pmus/v1/...`,
/// `coinbase/api/v3/...`, etc.).
pub fn project_channel_node(channel: &str, bytes: &[u8]) -> Result<exact::tree::Node, Refusal> {
    let _ = channel_params(channel)?;
    let base = channel_base(channel);
    match base {
        kalshi_ws_v2::GRAMMAR => kalshi_ws_v2::project_node(bytes),
        kalshi_ws_sbe_v1::GRAMMAR => kalshi_ws_sbe_v1::project_node(bytes),
        kalshi_rest_v2::GRAMMAR => kalshi_rest_v2::project_node(bytes),
        pmus_ws_retail::GRAMMAR_MARKETS | pmus_ws_retail::GRAMMAR_PRIVATE => {
            pmus_ws_retail::project_node(bytes)
        }
        pmus_rest_retail::GRAMMAR => pmus_rest_retail::project_node(bytes),
        coinbase_ws_advanced::GRAMMAR_PUBLIC | coinbase_ws_advanced::GRAMMAR_USER => {
            coinbase_ws_advanced::project_node(bytes)
        }
        coinbase_rest_v3::GRAMMAR => coinbase_rest_v3::project_node(bytes),
        ibkr_tws::GRAMMAR => ibkr_tws::project_node(bytes),
        catalog_sources::GRAMMAR_FORECASTEX_S3 => catalog_sources::project_forecastex_node(bytes),
        catalog_sources::GRAMMAR_CME_FTP => catalog_sources::project_cme_ftp_node(bytes),
        primary_sources::GRAMMAR_NTP_V4 => primary_sources::project_ntp_v4_node(bytes),
        primary_sources::GRAMMAR_NWS_API => primary_sources::project_nws_node(bytes),
        primary_sources::GRAMMAR_BISON_REPLY
        | primary_sources::GRAMMAR_SEC_EDGAR
        | primary_sources::GRAMMAR_BLS_API_V2
        | primary_sources::GRAMMAR_PYTH_HERMES
        | primary_sources::GRAMMAR_CHAINLINK_STREAMS => {
            primary_sources::project_json_source_node(bytes)
        }
        primary_sources::GRAMMAR_HTTP_DOCUMENT => {
            Ok(primary_sources::project_opaque_bytes_node(bytes))
        }
        other if other.starts_with("kalshi/trade-api/v2/") => kalshi_rest_v2::project_node(bytes),
        other if other.starts_with("pmus/v1/") => pmus_rest_retail::project_node(bytes),
        other if other.starts_with("coinbase/api/v3/") => coinbase_rest_v3::project_node(bytes),
        other if other.starts_with("forecastex/public-s3/") => {
            catalog_sources::project_forecastex_node(bytes)
        }
        other if other.starts_with("nws/api/") => primary_sources::project_nws_node(bytes),
        other
            if other.starts_with("sec/edgar/")
                || other.starts_with("bls/api_v2/")
                || other.starts_with("pyth/hermes/")
                || other.starts_with("chainlink/streams/") =>
        {
            primary_sources::project_json_source_node(bytes)
        }
        other => Err(Refusal::UnknownVariant {
            field: "channel_grammar",
            value: other.to_owned(),
        }),
    }
}

/// Strictly decode one percent-encoded HTTP query component (zero regex, zero UTF-8 fallback).
///
/// Refuses truncated or non-hex `%XX` escapes with [`Refusal::BadFraming`] and non-UTF-8 decoded
/// byte sequences with [`Refusal::InvalidUtf8`].
pub fn percent_decode(raw: &str) -> Result<String, Refusal> {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return Err(Refusal::BadFraming {
                    part: "percent_encoding",
                    detail: format!("truncated percent-escape at byte {i}"),
                });
            }
            let (Some(hi), Some(lo)) = (hex_nibble(bytes[i + 1]), hex_nibble(bytes[i + 2])) else {
                return Err(Refusal::BadFraming {
                    part: "percent_encoding",
                    detail: format!("non-hex percent-escape at byte {i}"),
                });
            };
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).map_err(|_| Refusal::InvalidUtf8)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Parse an HTTP request-target's query string into ordered decoded `(key, value)` pairs (zero regex).
pub fn parse_query(target_or_query: &str) -> Result<Vec<(String, String)>, Refusal> {
    let query = match target_or_query.split_once('?') {
        Some((_, q)) => q,
        None => target_or_query,
    };
    let mut pairs = Vec::new();
    for part in query.split('&') {
        if part.is_empty() {
            continue;
        }
        match part.split_once('=') {
            Some((k, v)) => pairs.push((percent_decode(k)?, percent_decode(v)?)),
            None => pairs.push((percent_decode(part)?, String::new())),
        }
    }
    Ok(pairs)
}

/// Rebuild an HTTP request-target by preserving path + existing query parameters while setting
/// or replacing `updates` (preserving parameter order and appending new keys at the end).
pub fn target_with_query_updates(
    target: &str,
    updates: &[(&str, String)],
) -> Result<String, Refusal> {
    let (path, existing_query) = match target.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (target, None),
    };
    let mut pairs: Vec<(String, String)> = match existing_query {
        Some(q) => parse_query(q)?,
        None => Vec::new(),
    };
    for (k, v) in updates {
        if let Some(slot) = pairs.iter_mut().find(|(ek, _)| ek == k) {
            slot.1 = v.clone();
        } else {
            pairs.push(((*k).to_owned(), v.clone()));
        }
    }
    let borrowed: Vec<(&str, String)> =
        pairs.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
    match encode_query(&borrowed) {
        Some(q) => Ok(format!("{path}?{q}")),
        None => Ok(path.to_owned()),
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
