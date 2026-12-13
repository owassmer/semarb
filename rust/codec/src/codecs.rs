//! Which reader a frame needs, as the tape declares it.
//!
//! An origin names who fetched a frame and a channel names what was fetched; neither names how to
//! read it. Every declaration in a recorded source bundle (`rows/sources/<origin>.json`) binds the
//! channels its origin records to readers: `"readers": {"<channel grammar>": "<reader>"}`. The
//! recorder writes the bundle onto the tape before any frame it governs, so a reader of a tape
//! learns every binding from the tape itself. A run recorded before declarations bound readers is
//! read by what its recorder binary is recorded to have written (`rows/recorders.json`, keyed by
//! the binary digest on the run's `Began` record). A frame no declaration binds is refused.
//!
//! A channel grammar is the channel cut at its separators (`/` and `:`), each token compared
//! whole. `{name}` binds one token and `{name..}`, last, binds the rest of the channel; a grammar
//! binds at most one parameter, which the reader receives. A channel that matches a literal
//! grammar takes it; otherwise exactly one grammar must match.
//!
//! One channel is read the same under every origin, because it is what states the bindings: the
//! declarations themselves ([`DECLARATIONS`]).

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, OnceLock};

use serde_json::Value;
use view::Event;

use crate::{
    coinbase, global_discovery, ibkr, ibkr_public, kalshi, pmus, provenance, sources, terms,
    DecodeError,
};

/// The channel a recorder writes its source declarations on, under each declaration's origin.
pub const DECLARATIONS: &str = "venue/terms";

/// The declaration a custody loopback drill records ahead of its constructed issuer statement.
/// Absent from normal builds, with the reader it names.
#[cfg(feature = "test-fixtures")]
pub const LOOPBACK_DECLARATION: &str = r#"{"schema_version":1,"origin":"loopback-test-issuer","readers":{"complete-account":"loopback.statement"},"terms":[]}"#;

/// A record a recorder writes about its own run, under its own origin. `intake::Fold` reads
/// these itself; none of them is a venue's or a publisher's statement, so the codec draws no
/// domain event from one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CaptureRecord {
    /// The streams the run declared it would record.
    RuntimeStreams,
    /// The run's interval latency summaries.
    RuntimeLatency,
    /// A stream the run closed.
    StreamClosed,
    /// The capital environment a connection was observed in.
    SessionEnvironment,
    /// An account-history request the run sent.
    HistoryRequest,
    /// The keeper account the run designated for an origin.
    KeeperDesignation,
    /// The order verifier the run pinned.
    OrderVerifier,
    /// The transport receipt of one order write.
    OrderTransport,
    /// The entry receipt binding an order's reply to its intent.
    OrderEntryReceipt,
}

impl CaptureRecord {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "runtime_streams" => Self::RuntimeStreams,
            "runtime_latency" => Self::RuntimeLatency,
            "stream_closed" => Self::StreamClosed,
            "session_environment" => Self::SessionEnvironment,
            "history_request" => Self::HistoryRequest,
            "keeper_designation" => Self::KeeperDesignation,
            "order_verifier" => Self::OrderVerifier,
            "order_transport" => Self::OrderTransport,
            "order_entry_receipt" => Self::OrderEntryReceipt,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::RuntimeStreams => "runtime_streams",
            Self::RuntimeLatency => "runtime_latency",
            Self::StreamClosed => "stream_closed",
            Self::SessionEnvironment => "session_environment",
            Self::HistoryRequest => "history_request",
            Self::KeeperDesignation => "keeper_designation",
            Self::OrderVerifier => "order_verifier",
            Self::OrderTransport => "order_transport",
            Self::OrderEntryReceipt => "order_entry_receipt",
        }
    }
}

/// A message reader this crate has, named `<family>.<message>` in declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reader {
    Kalshi(kalshi::Reader),
    KalshiMargin(kalshi::MarginReader),
    PolymarketUs(pmus::Reader),
    Coinbase(coinbase::Reader),
    Ibkr(ibkr::Reader),
    IbkrPublic(ibkr_public::Reader),
    DeribitQuotes,
    PolymarketIntlMarkets,
    OkxTickers,
    OkxMarkPrice,
    KrakenTicker,
    /// NTPv4 server replies.
    Ntp,
    /// The recorder's summary of one crawl of a declared governing root.
    GoverningRootSummary,
    /// The recorder's receipt of one governing fetch: URL, response headers, content digest.
    IssuerEnvelope,
    /// The content digest of a governing body kept in the blob store, at the channel's URL.
    IssuerDigest,
    /// The original bytes of a governing document fetched at the channel's URL.
    IssuerDocument,
    /// A content-addressed document recorded with a source bundle, named by its channel.
    BundleDocument,
    /// One of the recorder's own records.
    Capture(CaptureRecord),
    /// Explicitly constructed issuer evidence for custody loopback drills.
    #[cfg(feature = "test-fixtures")]
    Loopback,
}

impl Reader {
    /// The reader a declaration names, by its whole name.
    pub fn named(name: &str) -> Option<Self> {
        let (family, message) = name.split_once('.')?;
        Some(match family {
            "kalshi" => Self::Kalshi(kalshi::Reader::named(message)?),
            "kalshi-margin" => Self::KalshiMargin(kalshi::MarginReader::named(message)?),
            "polymarket-us" => Self::PolymarketUs(pmus::Reader::named(message)?),
            "coinbase" => Self::Coinbase(coinbase::Reader::named(message)?),
            "ibkr" => Self::Ibkr(ibkr::Reader::named(message)?),
            "ibkr-public" => Self::IbkrPublic(ibkr_public::Reader::named(message)?),
            "capture" => Self::Capture(CaptureRecord::named(message)?),
            _ => match name {
                "deribit.quotes" => Self::DeribitQuotes,
                "polymarket-intl.markets" => Self::PolymarketIntlMarkets,
                "okx.tickers" => Self::OkxTickers,
                "okx.mark_price" => Self::OkxMarkPrice,
                "kraken.ticker" => Self::KrakenTicker,
                "ntp.reply" => Self::Ntp,
                "governing.root_summary" => Self::GoverningRootSummary,
                "issuer.envelope" => Self::IssuerEnvelope,
                "issuer.digest" => Self::IssuerDigest,
                "issuer.document" => Self::IssuerDocument,
                "bundle.document" => Self::BundleDocument,
                #[cfg(feature = "test-fixtures")]
                "loopback.statement" => Self::Loopback,
                _ => return None,
            },
        })
    }

    pub fn name(self) -> String {
        match self {
            Self::Kalshi(r) => format!("kalshi.{}", r.name()),
            Self::KalshiMargin(r) => format!("kalshi-margin.{}", r.name()),
            Self::PolymarketUs(r) => format!("polymarket-us.{}", r.name()),
            Self::Coinbase(r) => format!("coinbase.{}", r.name()),
            Self::Ibkr(r) => format!("ibkr.{}", r.name()),
            Self::IbkrPublic(r) => format!("ibkr-public.{}", r.name()),
            Self::DeribitQuotes => "deribit.quotes".into(),
            Self::PolymarketIntlMarkets => "polymarket-intl.markets".into(),
            Self::OkxTickers => "okx.tickers".into(),
            Self::OkxMarkPrice => "okx.mark_price".into(),
            Self::KrakenTicker => "kraken.ticker".into(),
            Self::Ntp => "ntp.reply".into(),
            Self::GoverningRootSummary => "governing.root_summary".into(),
            Self::IssuerEnvelope => "issuer.envelope".into(),
            Self::IssuerDigest => "issuer.digest".into(),
            Self::IssuerDocument => "issuer.document".into(),
            Self::BundleDocument => "bundle.document".into(),
            Self::Capture(r) => format!("capture.{}", r.name()),
            #[cfg(feature = "test-fixtures")]
            Self::Loopback => "loopback.statement".into(),
        }
    }

    /// Quote polls of non-executable global price discovery.
    pub fn is_discovery_quote(self) -> bool {
        matches!(
            self,
            Self::DeribitQuotes | Self::OkxTickers | Self::OkxMarkPrice | Self::KrakenTicker
        )
    }
}

/// One token of a channel, at its byte offset.
struct Token<'a> {
    text: &'a str,
    at: usize,
}

fn is_separator(b: u8) -> bool {
    b == b'/' || b == b':'
}

/// Cut a channel at its separators; each separator is a token of its own.
fn tokens(channel: &str) -> Vec<Token<'_>> {
    let bytes = channel.as_bytes();
    let mut out = Vec::new();
    let mut start = 0;
    for (i, &b) in bytes.iter().enumerate() {
        if is_separator(b) {
            if start < i {
                out.push(Token { text: &channel[start..i], at: start });
            }
            out.push(Token { text: &channel[i..=i], at: i });
            start = i + 1;
        }
    }
    if start < bytes.len() {
        out.push(Token { text: &channel[start..], at: start });
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Piece {
    Literal(String),
    /// Binds one non-separator token.
    One,
    /// Binds the rest of the channel; last.
    Rest,
}

/// A declared channel grammar.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Grammar {
    pieces: Vec<Piece>,
}

impl Grammar {
    fn parse(text: &str) -> Option<Self> {
        let mut pieces = Vec::new();
        let mut holes = 0;
        for token in tokens(text) {
            let t = token.text;
            let bytes = t.as_bytes();
            let piece = if bytes.len() > 2 && bytes[0] == b'{' && bytes[bytes.len() - 1] == b'}' {
                let inner = &t[1..t.len() - 1];
                holes += 1;
                match inner.split_once("..") {
                    Some((name, "")) if !name.is_empty() => Piece::Rest,
                    Some(_) => return None,
                    None => Piece::One,
                }
            } else if t.as_bytes().iter().any(|b| *b == b'{' || *b == b'}') {
                return None;
            } else {
                Piece::Literal(t.to_owned())
            };
            pieces.push(piece);
        }
        let rest_not_last = pieces
            .iter()
            .enumerate()
            .any(|(i, p)| *p == Piece::Rest && i + 1 != pieces.len());
        (!pieces.is_empty() && holes <= 1 && !rest_not_last).then_some(Self { pieces })
    }

    fn is_literal(&self) -> bool {
        self.pieces.iter().all(|p| matches!(p, Piece::Literal(_)))
    }

    /// `Some(parameter)` when the channel matches; the parameter is `None` for a literal grammar.
    fn bind<'c>(&self, channel: &'c str) -> Option<Option<&'c str>> {
        let tokens = tokens(channel);
        let mut bound = None;
        let mut i = 0;
        for piece in &self.pieces {
            match piece {
                Piece::Literal(text) => {
                    if tokens.get(i)?.text != text {
                        return None;
                    }
                    i += 1;
                }
                Piece::One => {
                    let token = tokens.get(i)?;
                    if is_separator(token.text.as_bytes()[0]) {
                        return None;
                    }
                    bound = Some(token.text);
                    i += 1;
                }
                Piece::Rest => {
                    let token = tokens.get(i)?;
                    bound = Some(&channel[token.at..]);
                    i = tokens.len();
                }
            }
        }
        (i == tokens.len()).then_some(bound)
    }
}

/// The readers one declaration binds for its origin.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Readers {
    literal: BTreeMap<String, Reader>,
    grammars: Vec<(String, Grammar, Reader)>,
}

impl Readers {
    fn bind(&mut self, grammar: &str, reader: Reader) -> Result<(), String> {
        let parsed = Grammar::parse(grammar).ok_or_else(|| format!("invalid channel grammar {grammar:?}"))?;
        if parsed.is_literal() {
            if self.literal.insert(grammar.to_owned(), reader).is_some() {
                return Err(format!("channel {grammar:?} bound twice"));
            }
        } else {
            if self.grammars.iter().any(|(g, _, _)| g == grammar) {
                return Err(format!("channel grammar {grammar:?} bound twice"));
            }
            self.grammars.push((grammar.to_owned(), parsed, reader));
        }
        Ok(())
    }

    fn reader<'c>(&self, channel: &'c str) -> Result<(Reader, Option<&'c str>), String> {
        self.binding(channel)
            .map(|(_, reader, parameter)| (reader, parameter))
    }

    /// The declared grammar that binds a channel, its reader, and the parameter it binds.
    fn binding<'c>(&self, channel: &'c str) -> Result<(&str, Reader, Option<&'c str>), String> {
        if let Some((grammar, reader)) = self.literal.get_key_value(channel) {
            return Ok((grammar.as_str(), *reader, None));
        }
        let mut found = None;
        for (grammar, parsed, reader) in &self.grammars {
            if let Some(parameter) = parsed.bind(channel) {
                if found.is_some() {
                    return Err(format!("channel matches more than one declared grammar, {grammar:?} among them"));
                }
                found = Some((grammar.as_str(), *reader, parameter));
            }
        }
        found.ok_or_else(|| "no declared reader for this channel".to_owned())
    }
}

/// Reader bindings in force for one tape run, or stated by one bundle of declarations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Codecs {
    origins: BTreeMap<String, Readers>,
}

impl Codecs {
    /// The reader a frame needs and the parameter its channel grammar binds.
    pub fn reader<'c>(
        &self,
        origin: &str,
        channel: &'c str,
    ) -> Result<(Reader, Option<&'c str>), DecodeError> {
        self.origins
            .get(origin)
            .ok_or_else(|| DecodeError::new(origin, channel, "no declaration binds this origin's readers"))?
            .reader(channel)
            .map_err(|why| DecodeError::new(origin, channel, why))
    }

    /// The declared channel grammar that binds a frame's channel, with its reader: the row a
    /// record of what a recorder wrote states for that channel (`rows/recorders.json`).
    pub fn binding(&self, origin: &str, channel: &str) -> Result<(&str, Reader), DecodeError> {
        self.origins
            .get(origin)
            .ok_or_else(|| DecodeError::new(origin, channel, "no declaration binds this origin's readers"))?
            .binding(channel)
            .map(|(grammar, reader, _)| (grammar, reader))
            .map_err(|why| DecodeError::new(origin, channel, why))
    }

    /// Which of a recorder's own records a frame is, where its declaration binds the channel to
    /// one. `None` for every other frame, and for a recorder's record no declaration binds.
    pub fn capture_record(&self, origin: &str, channel: &str) -> Option<CaptureRecord> {
        match self.reader(origin, channel) {
            Ok((Reader::Capture(record), _)) => Some(record),
            Ok(_) | Err(_) => None,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.origins.is_empty()
    }

    /// Take every origin binding `stated` holds, replacing this set's binding of that origin.
    pub fn extend(&mut self, stated: &Codecs) {
        for (origin, readers) in &stated.origins {
            self.origins.insert(origin.clone(), readers.clone());
        }
    }

    /// Take the bindings of one declaration document. A document that states `readers` replaces
    /// its origin's bindings with them, an empty map leaving the origin with none. A document
    /// that states no `readers` says nothing about how its origin is read, so the bindings in
    /// force stand: that is every declaration recorded before declarations bound readers, and a
    /// later document that only amends a term.
    pub fn declare(&mut self, payload: &[u8]) -> Result<(), DecodeError> {
        let err = |origin: &str, detail: String| DecodeError::new(origin, "venue/terms", detail);
        let doc: Value = serde_json::from_slice(payload)
            .map_err(|e| err("source-bundle", format!("json: {e}")))?;
        let origin = doc
            .get("origin")
            .and_then(Value::as_str)
            .filter(|o| !o.is_empty())
            .ok_or_else(|| err("source-bundle", "declaration names no origin".into()))?;
        match doc.get("readers") {
            None => {}
            Some(Value::Object(map)) => {
                let readers = parse_readers(map).map_err(|why| err(origin, why))?;
                self.origins.insert(origin.to_owned(), readers);
            }
            Some(other) => return Err(err(origin, format!("readers is not a map: {other}"))),
        }
        Ok(())
    }

    /// The declaration document that states this set's bindings for one origin and nothing
    /// else: what a tape of that origin's frames records ahead of them when it carries none of
    /// the origin's terms. `None` when this set binds nothing for the origin.
    pub fn declaration(&self, origin: &str) -> Option<Vec<u8>> {
        let readers = self.origins.get(origin)?;
        let stated: BTreeMap<&str, String> = readers
            .literal
            .iter()
            .map(|(grammar, reader)| (grammar.as_str(), reader.name()))
            .chain(
                readers
                    .grammars
                    .iter()
                    .map(|(grammar, _, reader)| (grammar.as_str(), reader.name())),
            )
            .collect();
        Some(
            serde_json::json!({"schema_version": 1, "origin": origin, "readers": stated, "terms": []})
                .to_string()
                .into_bytes(),
        )
    }

    /// The bindings a directory of declarations states.
    pub fn from_dir(dir: &Path) -> Result<Self, DecodeError> {
        let err = |detail: String| DecodeError::new("source-bundle", "venue/terms", detail);
        let mut paths = Vec::new();
        for entry in std::fs::read_dir(dir).map_err(|e| err(format!("{}: {e}", dir.display())))? {
            let path = entry.map_err(|e| err(e.to_string()))?.path();
            if path.extension().is_some_and(|x| x == "json") {
                paths.push(path);
            }
        }
        paths.sort();
        let mut codecs = Self::default();
        for path in paths {
            let payload =
                std::fs::read(&path).map_err(|e| err(format!("{}: {e}", path.display())))?;
            codecs.declare(&payload)?;
        }
        Ok(codecs)
    }

    /// The bindings a recorded bundle states, in the order it was recorded.
    pub fn from_bundle(bundle: &provenance::SourceBundle) -> Result<Self, DecodeError> {
        let mut codecs = Self::default();
        for frame in &bundle.frames {
            if frame.channel == DECLARATIONS {
                codecs.declare(&frame.payload)?;
            }
        }
        Ok(codecs)
    }

    /// What a recorder binary is recorded to have written, for runs from before declarations
    /// bound readers. `None` when no record states it.
    pub fn recorded(binary_sha256: &[u8; 32]) -> Result<Option<Self>, DecodeError> {
        Ok(recorders()?.get(binary_sha256).cloned())
    }

    /// Decode one frame under these bindings, without session state.
    pub fn decode(
        &self,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Result<Vec<Event>, DecodeError> {
        if channel == DECLARATIONS {
            return terms::decode_venue_terms(payload);
        }
        let (reader, parameter) = self.reader(origin, channel)?;
        let events = match reader {
            Reader::Kalshi(r) => {
                kalshi::read(r, parameter, channel, account, stream_id, payload, false, &mut None)
                    .map(|mut e| {
                        kalshi::record_fill_positions(&mut e);
                        e
                    })
            }
            Reader::KalshiMargin(r) => kalshi::read_margin(r, channel, account, stream_id, payload),
            Reader::PolymarketUs(r) => pmus::read(r, channel, account, stream_id, payload),
            Reader::Coinbase(r) => coinbase::read(r, channel, account, stream_id, payload),
            Reader::Ibkr(r) => ibkr::read(r, channel, account, payload),
            Reader::IbkrPublic(r) => ibkr_public::read(r, parameter, channel, account, payload),
            Reader::DeribitQuotes => global_discovery::decode_deribit(channel, payload),
            Reader::PolymarketIntlMarkets => {
                global_discovery::decode_polymarket_intl(channel, payload)
            }
            Reader::OkxTickers => global_discovery::decode_okx(false, channel, stream_id, payload),
            Reader::OkxMarkPrice => global_discovery::decode_okx(true, channel, stream_id, payload),
            Reader::KrakenTicker => global_discovery::decode_kraken(channel, stream_id, payload),
            Reader::Ntp => sources::decode_ntp(origin, channel, payload),
            Reader::GoverningRootSummary => {
                sources::decode_governing_root_summary(origin, channel, payload)
            }
            Reader::IssuerEnvelope => sources::decode_governing_envelope(origin, channel, payload),
            Reader::IssuerDigest => sources::decode_issuer_digest(origin, channel, payload),
            Reader::IssuerDocument => Ok(sources::decode_issuer_document(channel, payload)),
            Reader::BundleDocument => sources::decode_bundle_document(origin, channel, payload),
            Reader::Capture(_) => Ok(Vec::new()),
            #[cfg(feature = "test-fixtures")]
            Reader::Loopback => crate::loopback_fixture::decode(channel, payload),
        }?;
        Ok(crate::with_account_sources(
            origin, channel, account, payload, events,
        ))
    }
}

fn parse_readers(map: &serde_json::Map<String, Value>) -> Result<Readers, String> {
    let mut readers = Readers::default();
    for (grammar, name) in map {
        let name = name
            .as_str()
            .ok_or_else(|| format!("reader for {grammar:?} is not a name"))?;
        let reader = Reader::named(name).ok_or_else(|| format!("unknown reader {name:?}"))?;
        readers.bind(grammar, reader)?;
    }
    Ok(readers)
}

/// The bindings this build's checked-in declarations (`rows/sources`) state, for payloads that
/// were never on a tape: fixtures, tests and examples. A tape is read by its own declarations.
pub fn declared() -> Result<Arc<Codecs>, DecodeError> {
    static DECLARED: OnceLock<Result<Arc<Codecs>, DecodeError>> = OnceLock::new();
    DECLARED
        .get_or_init(|| {
            let dir = terms::locate_sources_dir().ok_or_else(|| {
                DecodeError::new("source-bundle", "venue/terms", "no rows/sources directory")
            })?;
            Codecs::from_dir(&dir).map(Arc::new)
        })
        .clone()
}

/// Decode a standalone payload under the build's checked-in declarations ([`declared`]).
pub fn declared_frame(
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    declared()?.decode(origin, channel, account, stream_id, payload)
}

const RECORDERS: &str = include_str!("../../../rows/recorders.json");

fn recorders() -> Result<&'static BTreeMap<[u8; 32], Codecs>, DecodeError> {
    static TABLE: OnceLock<Result<BTreeMap<[u8; 32], Codecs>, DecodeError>> = OnceLock::new();
    TABLE
        .get_or_init(|| parse_recorders(RECORDERS.as_bytes()))
        .as_ref()
        .map_err(Clone::clone)
}

fn hex32(text: &str) -> Option<[u8; 32]> {
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let nibble = |b: u8| match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    };
    let mut out = [0u8; 32];
    for (byte, [high, low]) in out.iter_mut().zip(bytes.as_chunks::<2>().0) {
        *byte = (nibble(*high)? << 4) | nibble(*low)?;
    }
    Some(out)
}

fn parse_recorders(bytes: &[u8]) -> Result<BTreeMap<[u8; 32], Codecs>, DecodeError> {
    let err = |detail: String| DecodeError::new("recorders", "rows/recorders.json", detail);
    let doc: Value = serde_json::from_slice(bytes).map_err(|e| err(format!("json: {e}")))?;
    if doc.get("schema_version").and_then(Value::as_u64) != Some(1) {
        return Err(err("unsupported schema_version".into()));
    }
    let rows = doc
        .get("recorders")
        .and_then(Value::as_array)
        .ok_or_else(|| err("missing recorders".into()))?;
    let mut table = BTreeMap::new();
    for row in rows {
        let binary = row
            .get("binary_sha256")
            .and_then(Value::as_str)
            .and_then(hex32)
            .ok_or_else(|| err("binary_sha256 is not 64 lowercase hex digits".into()))?;
        if row
            .get("witness")
            .and_then(Value::as_str)
            .is_none_or(str::is_empty)
        {
            return Err(err("a recorder row states no witness".into()));
        }
        let origins = row
            .get("readers")
            .and_then(Value::as_object)
            .filter(|m| !m.is_empty())
            .ok_or_else(|| err("a recorder row binds no readers".into()))?;
        let mut codecs = Codecs::default();
        for (origin, map) in origins {
            let map = map
                .as_object()
                .ok_or_else(|| err(format!("readers of {origin:?} are not a map")))?;
            let readers = parse_readers(map).map_err(|why| err(format!("{origin}: {why}")))?;
            codecs.origins.insert(origin.clone(), readers);
        }
        if table.insert(binary, codecs).is_some() {
            return Err(err("a recorder binary is stated twice".into()));
        }
    }
    Ok(table)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bound(grammar: &str, channel: &str) -> Option<Option<String>> {
        Grammar::parse(grammar)
            .expect("grammar")
            .bind(channel)
            .map(|p| p.map(str::to_owned))
    }

    #[test]
    fn a_grammar_compares_whole_tokens_and_binds_one_parameter() {
        assert_eq!(bound("rest/weather/{city}", "rest/weather/chicago"), Some(Some("chicago".into())));
        assert_eq!(bound("rest/weather/{city}", "rest/weather/chicago/x"), None);
        assert_eq!(bound("rest/weather/{city}", "rest/weatherx/chicago"), None);
        assert_eq!(bound("rest/orderbook:{ticker}", "rest/orderbook:KX-1.5"), Some(Some("KX-1.5".into())));
        assert_eq!(bound("rest/orderbook:{ticker}", "rest/orderbook"), None);
        assert_eq!(
            bound("rest/prediction/catalog:{url..}", "rest/prediction/catalog:https://h/p?q=1"),
            Some(Some("https://h/p?q=1".into()))
        );
        assert_eq!(bound("{url..}", "https://h/p"), Some(Some("https://h/p".into())));
        assert_eq!(bound("rest/markets", "rest/markets"), Some(None));
        assert_eq!(bound("rest/markets", "rest/markets_open"), None);
        assert!(Grammar::parse("a/{x}/{y}").is_none());
        assert!(Grammar::parse("{rest..}/a").is_none());
        assert!(Grammar::parse("a{b}").is_none());
    }

    #[test]
    fn a_declaration_binds_readers_by_channel_and_nothing_by_name() {
        let mut codecs = Codecs::default();
        codecs
            .declare(br#"{"schema_version":1,"origin":"kalshi-archive","readers":{"rest/markets":"kalshi.markets_or_events","rest/weather/{city}":"kalshi.weather_index"},"terms":[]}"#)
            .expect("declared");
        assert_eq!(
            codecs.reader("kalshi-archive", "rest/markets").expect("bound").0,
            Reader::Kalshi(kalshi::Reader::MarketsOrEvents)
        );
        let (reader, city) = codecs.reader("kalshi-archive", "rest/weather/miami").expect("bound");
        assert_eq!((reader, city), (Reader::Kalshi(kalshi::Reader::WeatherIndex), Some("miami")));
        assert!(codecs.reader("kalshi", "rest/markets").is_err());
        assert!(codecs.reader("kalshi-archive", "rest/series").is_err());
        assert!(codecs
            .declare(br#"{"schema_version":1,"origin":"x","readers":{"a":"kalshi.guess"}}"#)
            .is_err());
    }

    #[test]
    fn two_matching_grammars_are_refused_not_ranked() {
        let mut codecs = Codecs::default();
        codecs
            .declare(br#"{"schema_version":1,"origin":"o","readers":{"rest/{a}":"kalshi.series","{b..}":"issuer.document"}}"#)
            .expect("declared");
        assert!(codecs.reader("o", "rest/x").is_err());
        assert_eq!(codecs.reader("o", "other/x").expect("one").0, Reader::IssuerDocument);
    }

    #[test]
    fn the_recorder_table_parses_and_rejects_rows_without_witnesses() {
        recorders().expect("checked-in recorder table");
        let digest = "ab".repeat(32);
        let unwitnessed = format!(
            r#"{{"schema_version":1,"recorders":[{{"binary_sha256":"{digest}","readers":{{"kalshi":{{"ws/v2":"kalshi.ws"}}}}}}]}}"#
        );
        assert!(parse_recorders(unwitnessed.as_bytes()).is_err());
    }

    #[test]
    fn every_channel_a_checked_in_declaration_records_is_bound() {
        let dir = terms::locate_sources_dir().expect("rows/sources");
        let codecs = declared().expect("checked-in declarations");
        let mut unbound = Vec::new();
        for entry in std::fs::read_dir(&dir).expect("dir") {
            let path = entry.expect("entry").path();
            if path.extension().is_none_or(|x| x != "json") {
                continue;
            }
            let doc: Value = serde_json::from_slice(&std::fs::read(&path).expect("read")).expect("json");
            let origin = doc["origin"].as_str().expect("origin");
            for term in doc["terms"].as_array().into_iter().flatten() {
                let rule = &term["rule"];
                let mut channels: Vec<&str> = Vec::new();
                for key in ["rest_endpoints", "ws_streams", "ntp_servers"] {
                    for spec in rule[key].as_array().into_iter().flatten() {
                        channels.extend(spec["channel"].as_str());
                    }
                }
                channels.extend(rule["brokerage_session"]["channel"].as_str());
                if rule["governing_roots"].as_array().is_some_and(|roots| !roots.is_empty()) {
                    channels.push(sources::GOVERNING_ROOT_CHANNEL);
                }
                for key in ["required_streams"] {
                    for c in rule[key].as_array().into_iter().flatten() {
                        channels.extend(c.as_str());
                    }
                }
                channels.extend(rule["balance_stream"].as_str());
                channels.extend(rule["position_inventory_stream"].as_str());
                // A spec may name a channel family whose recorded channels append `:` and a
                // parameter (the recorder's grammar); either form must be bound.
                for channel in channels {
                    if codecs.reader(origin, channel).is_err()
                        && codecs.reader(origin, &format!("{channel}:p")).is_err()
                    {
                        unbound.push(format!("{origin} {channel}"));
                    }
                }
            }
        }
        assert!(unbound.is_empty(), "channels with no declared reader: {unbound:?}");
    }
}
