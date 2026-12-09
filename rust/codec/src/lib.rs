//! Origin-named session grammars: each origin's wire read into [`exact::tree::Node`], and the
//! desk's acts written as the bytes their transports carry.
//!
//! 1. **Readers:** each module projects one session grammar's raw wire bytes directly into
//!    [`exact::tree::Node`] (the desk's single canonical §2 tree type), beside typed projections
//!    for transport routing, sequence continuity, and pull edges. [`framing`] reads each
//!    transport's frames into whole units, in both directions.
//! 2. **Writers:** [`encode`] writes an act, a tree in the grammar of what the desk sends on its
//!    channel, as the unit its transport carries, and reads it back as [`framing`] does. What an
//!    act may be is what the catalog's rows describe, compiled from each publisher's documents.
//!    A TWS session's requests are still formed by hand in [`ibkr_tws`], until its sent side has
//!    rows.
//!
//! This crate depends solely on `exact` (for [`exact::tree::Node`]). It
//! makes no claim about what a message establishes in the world: meaning belongs strictly to
//! `exact`'s single evaluator. Every wire projector produces a whole valid [`exact::tree::Node`]
//! or returns [`Refusal`] when the frame is not of its grammar (zero partial trees). Duplicate JSON
//! object keys are preserved in [`exact::tree::Node`] as written per §2 (and refused in
//! `codec::json`), absent wire fields stay `None`, and unknown message types or variants return a
//! typed [`Refusal`].

#![forbid(unsafe_code)]

pub mod aws_s3;
pub mod catalog_sources;
pub mod coinbase_rest_v3;
pub mod coinbase_ws_advanced;
pub mod encode;
pub mod framing;
pub mod gzip;
pub mod http1;
pub mod ibkr_tws;
pub mod json;
pub mod kalshi_rest_v2;
pub mod kalshi_ws_sbe_v1;
pub mod kalshi_ws_v2;
pub mod marker;
pub mod pmus_rest_retail;
pub mod pmus_ws_retail;
pub mod primary_sources;
pub mod rows_description;
pub mod transport;
pub mod tree;
pub mod xml;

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

/// Closed normalized protocol operation kind, derived from the typed request encoder and never
/// from a caller's label: what an authority check reads of a request.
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

/// A grammar a channel's units are written in: the name of the codec's reader that makes their
/// tree, and the places that reader slices a date-time at, as the catalog states them from the
/// schemas' own formats (`grammars` in a compiled catalog). A reader whose places the catalog does
/// not state slices by a table of its own ([`http_body_date_time_paths`]) or by its messages'
/// structure, and its grammar holds none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Grammar {
    name: String,
    date_times: Vec<tree::DateTimePlace>,
}

impl Grammar {
    /// A grammar with the date-time places its catalog states.
    pub fn new(name: impl Into<String>, date_times: Vec<tree::DateTimePlace>) -> Grammar {
        Grammar {
            name: name.into(),
            date_times,
        }
    }

    /// A grammar no catalog states date-time places for.
    pub fn named(name: impl Into<String>) -> Grammar {
        Grammar::new(name, Vec::new())
    }

    /// The reader's name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The places its reader slices a date-time at, as the catalog states them.
    pub fn date_times(&self) -> &[tree::DateTimePlace] {
        &self.date_times
    }
}

impl std::fmt::Display for Grammar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

/// The date-time strings a grammar's projection of an HTTP body slices into calendar field
/// tokens by a table of its own, each by its path from the body's root, by the grammar's whole
/// name; none for a grammar no HTTP body is read in, or whose places its catalog states
/// ([`Grammar`]). A row of a reply in that grammar describes those places as sliced, and the row
/// compiler states the same paths (`apis` in `rows/sources/<origin>.json`): `codec`'s catalog test
/// holds the two equal.
pub fn http_body_date_time_paths(
    grammar: &str,
) -> Option<&'static [(&'static [tree::SliceStep], tree::DateTimeGrammar)]> {
    match grammar {
        pmus_rest_retail::GRAMMAR => Some(pmus_rest_retail::DATE_TIME_PATHS),
        coinbase_rest_v3::GRAMMAR => Some(coinbase_rest_v3::DATE_TIME_PATHS),
        primary_sources::GRAMMAR_NWS_API => Some(primary_sources::NWS_DATE_TIME_PATHS),
        primary_sources::GRAMMAR_SEC_EDGAR
        | primary_sources::GRAMMAR_BLS_API_V2
        | primary_sources::GRAMMAR_PYTH_HERMES
        | primary_sources::GRAMMAR_CHAINLINK_STREAMS => Some(&[]),
        _ => None,
    }
}

/// The tree of one unit written in a grammar, by the grammar's whole name, or how the unit is
/// not of that grammar.
///
/// A grammar is one of this crate's readers. Which grammar a channel's units are in is stated
/// by the channel's description (`ChannelMeta::grammar` in [`rows_description`]) and looked up
/// there by the channel's whole bytes. Nothing here reads a channel's name: a name that is no
/// grammar's is refused, and no part of a name selects a reader.
pub fn project_grammar_node(grammar: &Grammar, bytes: &[u8]) -> Result<exact::tree::Node, Refusal> {
    match grammar.name() {
        kalshi_ws_v2::GRAMMAR => kalshi_ws_v2::project_node(bytes, grammar.date_times()),
        kalshi_ws_sbe_v1::GRAMMAR => kalshi_ws_sbe_v1::project_node(bytes),
        kalshi_rest_v2::GRAMMAR => kalshi_rest_v2::project_node(bytes, grammar.date_times()),
        pmus_ws_retail::GRAMMAR_MARKETS | pmus_ws_retail::GRAMMAR_PRIVATE => {
            pmus_ws_retail::project_node(bytes)
        }
        pmus_rest_retail::GRAMMAR => pmus_rest_retail::project_node(bytes),
        coinbase_ws_advanced::GRAMMAR_PUBLIC | coinbase_ws_advanced::GRAMMAR_USER => {
            coinbase_ws_advanced::project_node(bytes)
        }
        coinbase_rest_v3::GRAMMAR => coinbase_rest_v3::project_node(bytes),
        ibkr_tws::GRAMMAR => ibkr_tws::project_node(bytes),
        ibkr_tws::SENT_GRAMMAR => ibkr_tws::project_request_node(bytes),
        aws_s3::GRAMMAR_LIST_OBJECTS_V2 => aws_s3::project_list_objects_v2_node(bytes),
        catalog_sources::GRAMMAR_FORECASTEX_S3 => catalog_sources::project_forecastex_node(bytes),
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
        other => Err(Refusal::UnknownVariant {
            field: "grammar",
            value: other.to_owned(),
        }),
    }
}

/// The tree of the server's reply to a session's opening in a grammar, by the grammar's whole
/// name: the first unit a session of that grammar receives, which is the reply by its place.
pub fn project_handshake_node(grammar: &str, bytes: &[u8]) -> Result<exact::tree::Node, Refusal> {
    match grammar {
        ibkr_tws::GRAMMAR => ibkr_tws::project_handshake_node(bytes),
        other => Err(Refusal::UnknownVariant {
            field: "handshake_grammar",
            value: other.to_owned(),
        }),
    }
}

/// The tree of one FTP transfer written in a grammar, by the grammar's whole name and the
/// command that opened the transfer, or how the transfer is not of that grammar. An FTP
/// transfer is read with its command, so its grammar is read here and not by
/// [`project_grammar_node`].
pub fn project_transfer_node(
    grammar: &str,
    verb: &str,
    argument: &str,
    bytes: &[u8],
) -> Result<exact::tree::Node, Refusal> {
    match grammar {
        catalog_sources::GRAMMAR_CME_FTP => {
            catalog_sources::project_cme_ftp_transfer_node(verb, argument, bytes)
        }
        other => Err(Refusal::UnknownVariant {
            field: "ftp_grammar",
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

/// Encode a percent-encoded HTTP query component (RFC 3986 unreserved characters kept verbatim).
pub fn percent_encode(raw: &str) -> String {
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
