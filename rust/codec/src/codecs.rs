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
//!
//! A declaration also states which of its origin's frames are public: the ones the venue sends
//! alike to everyone who asks (`"public"`, [`Codecs::broadcast`]). A frame no declaration states
//! public is not public.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::sync::{Arc, OnceLock};

use serde::de::{IgnoredAny, MapAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use view::Event;

use crate::planes::{Place, Placement, Plane, Planes};
use crate::{
    coinbase, global_discovery, ibkr, ibkr_public, kalshi, message, pmus, provenance, sources,
    terms, DecodeError,
};

/// The channel a recorder writes its source declarations on, under each declaration's origin.
pub const DECLARATIONS: &str = "venue/terms";

mod embedded {
    include!(concat!(env!("OUT_DIR"), "/sources.rs"));
}

/// This build's declarations (`rows/sources`), by file name, compiled in.
pub(crate) use embedded::SOURCES;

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
    /// A durable Plane 1 Custody listing pin (`capture:custody/pin-listing`).
    CustodyPinListing,
    /// A listing's lifecycle state a socket stated, where it differs from the last that socket
    /// stated (`capture:catalog/restatement`): the venue's own decoded event, with the stream and
    /// the receipt of the frame that stated it.
    CatalogRestatement,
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
            "custody_pin_listing" => Self::CustodyPinListing,
            "catalog_restatement" => Self::CatalogRestatement,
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
            Self::CustodyPinListing => "custody_pin_listing",
            Self::CatalogRestatement => "catalog_restatement",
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
    /// Polymarket international's markets as a page of the Gamma API's offset walk: a list.
    PolymarketIntlMarkets,
    /// The same markets as a page of its keyset walk: the list under `markets`, beside the
    /// cursor of the next page.
    PolymarketIntlMarketsKeyset,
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
    /// A message a source declaration states the layout of, read by the reader `build.rs`
    /// writes from that statement ([`message`]).
    Declared(message::Message),
}

impl Reader {
    /// The reader a declaration names, by its whole name. A name that both a compiled reader
    /// and a declared message answer to names neither.
    pub fn named(name: &str) -> Option<Self> {
        let declared = message::Message::named(name).map(Self::Declared);
        match (Self::compiled(name), declared) {
            (Some(reader), None) | (None, Some(reader)) => Some(reader),
            (Some(_), Some(_)) | (None, None) => None,
        }
    }

    /// The reader compiled into this crate that a name names.
    fn compiled(name: &str) -> Option<Self> {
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
                "polymarket-intl.markets_keyset" => Self::PolymarketIntlMarketsKeyset,
                "okx.tickers" => Self::OkxTickers,
                "okx.mark_price" => Self::OkxMarkPrice,
                "kraken.ticker" => Self::KrakenTicker,
                "ntp.reply" => Self::Ntp,
                "governing.root_summary" => Self::GoverningRootSummary,
                "issuer.envelope" => Self::IssuerEnvelope,
                "issuer.digest" => Self::IssuerDigest,
                "issuer.document" => Self::IssuerDocument,
                "bundle.document" => Self::BundleDocument,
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
            Self::PolymarketIntlMarketsKeyset => "polymarket-intl.markets_keyset".into(),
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
            Self::Declared(m) => m.name().to_owned(),
        }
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

/// The frames one declaration states public, by the declared channel grammar that binds them.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Public {
    /// Channels every frame of which is public: a reply to a request that carried no
    /// credentials, or a publication the venue serves to anyone.
    frames: BTreeSet<String>,
    /// Channels that carry public and account messages on one connection. A frame of one is
    /// public when it is one of the envelopes stated here.
    #[serde(default)]
    envelopes: BTreeMap<String, Envelope>,
    /// Channels that carry documents recorded with a source bundle. A frame of one is public
    /// when a term the run has taken cites its bytes in the issuers' archives
    /// ([`Codecs::declare`]), or when it is the archives' own manifest.
    #[serde(default)]
    bundle: BTreeSet<String>,
}

/// The public envelopes of one channel, by the frame's encoding.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    json: Option<JsonEnvelope>,
    sbe: Option<SbeEnvelope>,
}

/// The SBE messages of one schema version that are public, by template.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SbeEnvelope {
    schema: u16,
    version: u16,
    templates: BTreeSet<u16>,
}

/// The outer JSON object of a public message: the member that names its type and the values
/// of it that are public, the members that hold its body, and the members that describe the
/// connection's delivery of it. An object with any other member is not this envelope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonEnvelope {
    tag: Option<String>,
    #[serde(default)]
    values: BTreeSet<String>,
    bodies: BTreeSet<String>,
    metadata: BTreeSet<String>,
    /// Members a public message carries only as an empty string.
    #[serde(default)]
    empty: BTreeSet<String>,
}

// Only the outer object is visited. Exactly one public body is required; the payload's bytes
// are never rebuilt and no book or number in it is materialized.
impl<'de> Visitor<'de> for &JsonEnvelope {
    type Value = bool;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a broadcast envelope")
    }

    fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<bool, M::Error> {
        let mut seen = BTreeSet::new();
        let mut tagged = self.tag.is_none();
        let mut body = false;
        while let Some(key) = map.next_key::<String>()? {
            if self.tag.as_ref() == Some(&key) {
                tagged = self.values.contains(&map.next_value::<String>()?);
            } else if self.bodies.contains(&key) {
                if body || map.next_value::<Option<IgnoredAny>>()?.is_none() {
                    return Ok(false);
                }
                body = true;
            } else if self.metadata.contains(&key) {
                map.next_value::<IgnoredAny>()?;
            } else if !self.empty.contains(&key) || !map.next_value::<String>()?.is_empty() {
                return Ok(false);
            }
            if !seen.insert(key) {
                return Ok(false);
            }
        }
        Ok(tagged && body)
    }
}

impl Public {
    /// Whether a frame bound by `grammar` is one this declaration states public; a document of a
    /// source bundle is where its digest is one of `cited`, or where it is the manifest of the
    /// issuers' archives ([`provenance::archive_manifest`]).
    fn admits(
        &self,
        cited: &BTreeSet<Vec<u8>>,
        grammar: &str,
        kind: u16,
        payload: &[u8],
    ) -> bool {
        if self.bundle.contains(grammar) {
            return kind == 200
                && (cited.contains(view::source::sha256_digest(payload).bytes())
                    || provenance::archive_manifest(payload));
        }
        let Some(envelope) = self.envelopes.get(grammar) else {
            return self.frames.contains(grammar);
        };
        match kind {
            1 => envelope.json.as_ref().is_some_and(|rule| {
                let mut decoder = serde_json::Deserializer::from_slice(payload);
                matches!(decoder.deserialize_map(rule), Ok(true)) && decoder.end().is_ok()
            }),
            // classified(wire_fact): an SBE message header is 8 bytes, blockLength, templateId, schemaId and version (kalshi_predictions_sbe_xml)
            2 if payload.len() >= 8 => envelope.sbe.as_ref().is_some_and(|rule| {
                let field =
                    |offset: usize| u16::from_le_bytes([payload[offset], payload[offset + 1]]);
                rule.schema == field(4)
                    && rule.version == field(6)
                    && rule.templates.contains(&field(2))
                    && payload.len() >= 8 + usize::from(field(0))
            }),
            _ => false,
        }
    }
}

/// The readers one declaration binds for its origin.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Readers {
    literal: BTreeMap<String, Reader>,
    grammars: Vec<(String, Grammar, Reader)>,
    /// What the declaration states public. `None` where the bindings come from a record that
    /// states nothing of it: a recorder row, or a declaration with no `public`.
    public: Option<Public>,
    /// The publisher each channel the origin relays a publisher's series on carries, by the
    /// origin's own name for the channel ([`crate::relay`]).
    relays: BTreeMap<Vec<u8>, String>,
    /// Where each bound channel's frames go ([`crate::planes`]). `None` where the bindings come
    /// from a record that states nothing of it: a recorder row, or a declaration with no `planes`.
    planes: Option<Planes>,
}

impl Readers {
    /// Every channel grammar these readers bind, with its reader.
    fn bound(&self) -> Vec<(&str, Reader)> {
        self.literal
            .iter()
            .map(|(grammar, reader)| (grammar.as_str(), *reader))
            .chain(self.grammars.iter().map(|(grammar, _, reader)| (grammar.as_str(), *reader)))
            .collect()
    }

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

/// The binding that read a frame: the frame's origin, the channel grammar its declaration states
/// for the frame's channel, and that grammar's reader. Two statements of one subject made through
/// two bindings are two sources' statements, even where one reader serves both grammars.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct StatedBy {
    pub origin: String,
    pub grammar: String,
    pub reader: String,
}

/// Reader bindings in force for one tape run, or stated by one bundle of declarations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Codecs {
    origins: BTreeMap<String, Readers>,
    /// The digests of the documents in the issuers' archives that a term the set has taken
    /// cites: public documents, whichever term cites them.
    cited: BTreeSet<Vec<u8>>,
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

    /// The reader of one socket's books on `channel`: straight to integers where the declaration in
    /// force binds the channel to a declared message that states books, else through the reader
    /// it binds. `None` for a channel none of whose frames go to the market plane (a socket's books
    /// are that plane's: an account's or a catalog's poll states none), for one the declaration
    /// binds to a declared message that states no book, and for one it binds to nothing.
    pub fn book_reader(self: &Arc<Self>, origin: &str, channel: &str, account: &str, stream_id: u64) -> Option<crate::message::books::BookReader> {
        use crate::message::books::{Binary, BookReader};
        if !self.on_market_plane(origin, channel) {
            return None;
        }
        match self.reader(origin, channel) {
            Ok((Reader::Declared(message), _)) => BookReader::declared(Arc::clone(self), message, origin, channel, account, stream_id),
            Ok((Reader::Kalshi(kalshi::Reader::Ws), _)) => {
                Some(BookReader::decoded(Arc::clone(self), origin, channel, account, stream_id, Some(Binary::KalshiPredictions)))
            }
            Ok((Reader::KalshiMargin(kalshi::MarginReader::Ws), _)) => {
                Some(BookReader::decoded(Arc::clone(self), origin, channel, account, stream_id, Some(Binary::KalshiMargin)))
            }
            Ok(_) => Some(BookReader::decoded(Arc::clone(self), origin, channel, account, stream_id, None)),
            Err(_) => None,
        }
    }

    /// A reader of the series values a socket of `origin` on `channel` states, signed in as
    /// `account`, each as the quantity its declared unit makes of the venue's figure: through the
    /// reader the declaration binds to the channel, as the fold reads them. `None` for a channel
    /// none of whose frames go to the market plane, for one the declaration binds to a declared
    /// message that states no series' value, and for one it binds to nothing.
    pub fn tick_reader(self: &Arc<Self>, origin: &str, channel: &str, account: &str, stream_id: u64) -> Option<crate::message::ticks::TickReader> {
        use crate::message::ticks::TickReader;
        if !self.on_market_plane(origin, channel) {
            return None;
        }
        match self.reader(origin, channel) {
            Ok((Reader::Declared(message), _)) => {
                if crate::message::states_ticks(message) {
                    Some(TickReader::new(Arc::clone(self), origin, channel, account, stream_id))
                } else {
                    None
                }
            }
            Ok(_) => Some(TickReader::new(Arc::clone(self), origin, channel, account, stream_id)),
            Err(_) => None,
        }
    }

    /// Whether any frame of `origin` on `channel` goes to the market plane, by the channel's
    /// declared place.
    fn on_market_plane(&self, origin: &str, channel: &str) -> bool {
        match self.binding(origin, channel) {
            Ok((grammar, _)) => {
                matches!(self.with_planes(origin, channel, |planes| Ok(planes.of_channel(grammar))), Ok(Some(place)) if place.has(crate::Plane::Market))
            }
            Err(_) => false,
        }
    }

    /// Which of a recorder's own records a frame is, where its declaration binds the channel to
    /// one. `None` for every other frame, and for a recorder's record no declaration binds.
    pub fn capture_record(&self, origin: &str, channel: &str) -> Option<CaptureRecord> {
        match self.reader(origin, channel) {
            Ok((Reader::Capture(record), _)) => Some(record),
            Ok(_) | Err(_) => None,
        }
    }

    /// Whether a received frame is public: one its venue sends alike to everyone who asks, so
    /// that nothing in it is an account's. The run's own declaration decides where it states
    /// what is public; a run recorded before declarations did is read by what this build's
    /// declaration of the same origin states for the same channel grammar. A frame of an origin
    /// or channel no declaration binds is not public. A declaration itself, under any origin, is
    /// public as [`Self::public_declaration`] judges it.
    pub fn broadcast(
        &self,
        origin: &str,
        channel: &str,
        kind: u16,
        payload: &[u8],
    ) -> Result<bool, DecodeError> {
        if channel == DECLARATIONS {
            return Ok(Self::public_declaration(kind, payload));
        }
        let Some(readers) = self.origins.get(origin) else {
            return Ok(false);
        };
        let Ok((grammar, _, _)) = readers.binding(channel) else {
            return Ok(false);
        };
        self.admitted(origin, grammar, kind, payload)
    }

    /// Whether a frame of `origin` on a channel `grammar` binds is one its run's declaration
    /// states public; a run recorded before declarations stated it is judged by what this build's
    /// declaration of the same origin states for the same grammar.
    pub fn admitted(
        &self,
        origin: &str,
        grammar: &str,
        kind: u16,
        payload: &[u8],
    ) -> Result<bool, DecodeError> {
        if let Some(public) = self
            .origins
            .get(origin)
            .and_then(|readers| readers.public.as_ref())
        {
            return Ok(public.admits(&self.cited, grammar, kind, payload));
        }
        let build = declared()?;
        match build.origins.get(origin).and_then(|stated| stated.public.as_ref()) {
            Some(public) => Ok(public.admits(&self.cited, grammar, kind, payload)),
            None => Ok(false),
        }
    }

    /// Where a frame goes ([`crate::planes`]): the place its run's declaration states for the
    /// frame's channel; for a channel whose connection carries several planes' messages, the
    /// place of the one envelope the frame is; for a recorder's record that describes another
    /// channel's frames, where that channel's frames go. A run whose declaration states no planes
    /// is placed by what this build's declaration of the same origin states for the same channel
    /// grammar. A declaration goes to every plane.
    pub fn plane(&self, origin: &str, channel: &str, payload: &[u8]) -> Result<Place, DecodeError> {
        if channel == DECLARATIONS {
            return Ok(Place::of(&[Plane::Custody, Plane::Market, Plane::Catalog]));
        }
        let (grammar, _) = self.binding(origin, channel)?;
        let placement = self.with_planes(origin, channel, |planes| match planes.place(grammar, payload) {
            Some(placed) => placed,
            None => Err(format!("no plane is stated for channel grammar {grammar:?}")),
        })?;
        match placement {
            Placement::At(place) => Ok(place),
            Placement::Of { origin: named, channel: of } => {
                let (grammar, _) = self.binding(&named, &of)?;
                self.with_planes(&named, &of, |planes| {
                    planes.of_channel(grammar).ok_or_else(|| {
                        format!("channel grammar {grammar:?} is placed by what its records name, not as a channel")
                    })
                })
            }
        }
    }

    /// Where a frame we sent on a channel goes. The planes a declaration states are of what a
    /// channel's venue sends, so a frame we sent on a connection whose messages go by envelope (a
    /// subscription, which the session reading that connection keeps) goes to every plane those
    /// messages go to; on any other channel it goes where the channel's frames go, a recorder's
    /// record where the channel it names sends its frames ([`Self::plane`]).
    pub fn sent_plane(&self, origin: &str, channel: &str, payload: &[u8]) -> Result<Place, DecodeError> {
        if channel == DECLARATIONS {
            return self.plane(origin, channel, payload);
        }
        let (grammar, _) = self.binding(origin, channel)?;
        let by_envelope = self.with_planes(origin, channel, |planes| Ok(planes.envelopes.contains_key(grammar)))?;
        if !by_envelope {
            return self.plane(origin, channel, payload);
        }
        self.with_planes(origin, channel, |planes| {
            planes
                .of_channel(grammar)
                .ok_or_else(|| format!("channel grammar {grammar:?} has no envelope"))
        })
    }

    /// A market envelope may restate the contract's terms or lifecycle.
    /// Its socket records each changed declaration for custody and catalog.
    pub fn restates_catalog(&self, origin: &str, channel: &str) -> Result<bool, DecodeError> {
        let (grammar, _) = self.binding(origin, channel)?;
        self.with_planes(origin, channel, |planes| Ok(planes.restates_catalog(grammar)))
    }

    /// Read the planes the declaration in force for `origin` states.
    fn with_planes<T>(
        &self,
        origin: &str,
        channel: &str,
        read: impl FnOnce(&Planes) -> Result<T, String>,
    ) -> Result<T, DecodeError> {
        let err = |why: String| DecodeError::new(origin, channel, why);
        let planes = self
            .origins
            .get(origin)
            .and_then(|readers| readers.planes.as_ref())
            .ok_or_else(|| err("the bindings in force for this origin state no planes".to_owned()))?;
        read(planes).map_err(err)
    }

    /// Where this build's declaration of `origin` sends the frames of the channels `bound` binds:
    /// each channel grammar as this build places it, and one this build does not bind as this
    /// build places every grammar it reads with the same reader, where those agree. With the
    /// grammars it places neither way. For bindings stated before declarations stated planes: a
    /// declaration recorded before (`crate::superseded`) and the readers a recorder row states.
    pub(crate) fn build_planes(
        origin: &str,
        bound: &[(String, Reader)],
    ) -> Result<(Planes, Vec<String>), DecodeError> {
        let err = |why: String| DecodeError::new(origin, DECLARATIONS, why);
        let build = declared()?;
        let readers = build
            .origins
            .get(origin)
            .ok_or_else(|| err("this build declares no readers for this origin".to_owned()))?;
        let stated = readers
            .planes
            .as_ref()
            .ok_or_else(|| err("this build's declaration of this origin states no planes".to_owned()))?;
        let mut planes = Planes::default();
        let mut unplaced = Vec::new();
        for (grammar, reader) in bound {
            if let Some(entry) = stated.entry(grammar) {
                planes.put(grammar, entry);
                continue;
            }
            let mut alike = readers
                .bound()
                .into_iter()
                .filter(|(_, read_by)| read_by == reader)
                .map(|(same, _)| stated.entry(same));
            match alike.next() {
                Some(Some(first)) if alike.all(|entry| entry.as_ref() == Some(&first)) => {
                    planes.put(grammar, first);
                }
                Some(_) | None => unplaced.push(grammar.clone()),
            }
        }
        Ok((planes, unplaced))
    }

    /// Whether a declaration is public, as the public bundle records one: this build reads it,
    /// and every term it states cites something, and only documents of the issuers' archives
    /// ([`provenance::public_declaration`]). A declaration that states only readers is public; one
    /// this build cannot read is not. A declaration an earlier release recorded is read in this
    /// build's grammar first ([`crate::SessionDecoder::statement`]).
    pub fn public_declaration(kind: u16, payload: &[u8]) -> bool {
        kind == 200
            && match terms::decode_venue_terms(payload) {
                Ok(events) => provenance::public_declaration(&events),
                Err(_) => false,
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
        self.cited.extend(stated.cited.iter().cloned());
    }

    /// Take the bindings of one declaration document. A document that states `readers` replaces
    /// its origin's bindings with them, an empty map leaving the origin with none. A document
    /// that states no `readers` says nothing about how its origin is read, so the bindings in
    /// force stand: that is every declaration recorded before declarations bound readers, and a
    /// later document that only amends a term. The documents its terms cite in the issuers'
    /// archives are public from then on; a document whose terms this build cannot read cites
    /// none it can vouch for.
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
                let mut readers = parse_readers(map).map_err(|why| err(origin, why))?;
                readers.public =
                    parse_public(doc.get("public"), &readers).map_err(|why| err(origin, why))?;
                readers.relays = parse_relays(doc.get("relays")).map_err(|why| err(origin, why))?;
                readers.planes = match doc.get("planes") {
                    None => None,
                    Some(stated) => {
                        let bound: BTreeSet<&str> = readers
                            .literal
                            .keys()
                            .map(String::as_str)
                            .chain(readers.grammars.iter().map(|(grammar, _, _)| grammar.as_str()))
                            .collect();
                        Some(Planes::parse(stated, &bound).map_err(|why| err(origin, why))?)
                    }
                };
                self.origins.insert(origin.to_owned(), readers);
            }
            Some(other) => return Err(err(origin, format!("readers is not a map: {other}"))),
        }
        if let Ok(events) = terms::decode_venue_terms(payload) {
            self.cited.extend(provenance::archive_citations(&events));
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
        let mut doc =
            serde_json::json!({"schema_version": 1, "origin": origin, "readers": stated, "terms": []});
        if let (false, Some(map)) = (readers.relays.is_empty(), doc.as_object_mut()) {
            let relays: BTreeMap<String, Value> = readers
                .relays
                .iter()
                .map(|(channel, publisher)| {
                    (String::from_utf8_lossy(channel).into_owned(), serde_json::json!({"publisher": publisher}))
                })
                .collect();
            map.insert("relays".to_owned(), serde_json::json!(relays));
        }
        if let (Some(public), Some(map)) = (&readers.public, doc.as_object_mut()) {
            let Ok(stated) = serde_json::to_value(public) else {
                return None;
            };
            map.insert("public".to_owned(), stated);
        }
        if let (Some(planes), Some(map)) = (&readers.planes, doc.as_object_mut()) {
            let Ok(stated) = serde_json::to_value(planes) else {
                return None;
            };
            map.insert("planes".to_owned(), stated);
        }
        // A declaration states the grammar it is written in, so a later build reads it through
        // the changes it does not carry (`crate::superseded`).
        crate::superseded::state(doc.as_object_mut()?);
        Some(doc.to_string().into_bytes())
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
        Ok(recorders()?
            .get(binary_sha256)
            .map(|row| row.readers.clone()))
    }

    /// Decode one frame under these bindings, without session state.
    /// Whether a frame of this channel decodes through these bindings and its own bytes alone.
    /// Declarations change the bindings, and two readers keep state across a session's frames
    /// (IBKR's TWS session and Kalshi's websocket, by its subscriptions); every other reader is
    /// a function of the bindings and the frame, so it can decode on any thread.
    pub fn reads_alone(&self, origin: &str, channel: &str) -> bool {
        if channel == DECLARATIONS {
            return false;
        }
        match self.reader(origin, channel) {
            Ok((reader, _)) => {
                reader != Reader::Ibkr(ibkr::Reader::Tws)
                    && reader != Reader::Kalshi(kalshi::Reader::Ws)
            }
            // A channel with no binding is the folding thread's to refuse, with its reason.
            Err(_) => false,
        }
    }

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
            Reader::Coinbase(r) => coinbase::read(r, channel, account, payload),
            Reader::Ibkr(r) => ibkr::read(r, channel, account, payload),
            Reader::IbkrPublic(r) => ibkr_public::read(r, parameter, channel, account, payload),
            Reader::DeribitQuotes => global_discovery::decode_deribit(channel, payload),
            Reader::PolymarketIntlMarkets => {
                global_discovery::decode_polymarket_intl(channel, payload)
            }
            Reader::PolymarketIntlMarketsKeyset => {
                global_discovery::decode_polymarket_intl_keyset(channel, payload)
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
            Reader::Declared(m) => {
                let frame = message::Frame { origin, channel, account, stream_id };
                message::read(m, frame, payload).map(|stated| stated.events)
            }
        }?;
        Ok(self.relayed(
            origin,
            crate::with_account_sources(origin, channel, account, payload, events),
        ))
    }

    /// State each value `origin` relays from a publisher as that publisher's, by its declared
    /// `relays`: the relaying party becomes the publisher's (`("publisher", <publisher>)`) and the
    /// series is named in the publisher's registry, the keys a term's observation names its
    /// published series by. A statistic the origin computes over the series stays the origin's,
    /// on the publisher's series. A channel the origin declares no publisher for stays relayed.
    pub fn relayed(&self, origin: &str, mut events: Vec<Event>) -> Vec<Event> {
        let Some(relays) = self.origins.get(origin).map(|readers| &readers.relays) else {
            return events;
        };
        if relays.is_empty() {
            return events;
        }
        for event in &mut events {
            let Event::StreamTick { party, quantity, .. } = event else {
                continue;
            };
            let channel = quantity.id().registry();
            let Some(publisher) = relays.get(channel) else {
                continue;
            };
            if party.id().registry() == crate::relay::RELAY && party.id().code() == channel {
                *party = exact::name::Party::of(exact::name::Scoped::of(b"publisher", publisher.as_bytes()));
            }
            *quantity = exact::name::Quantity::of(exact::name::Scoped::of(
                publisher.as_bytes(),
                quantity.id().code(),
            ));
        }
        events
    }
}

/// A declaration's `relays`: for each channel the origin relays a publisher's series on, by the
/// origin's name for it, the publisher, with the passages that say so.
fn parse_relays(stated: Option<&Value>) -> Result<BTreeMap<Vec<u8>, String>, String> {
    let mut relays = BTreeMap::new();
    let Some(stated) = stated else {
        return Ok(relays);
    };
    let map = stated.as_object().ok_or("relays is not a map")?;
    for (channel, statement) in map {
        let publisher = statement
            .get("publisher")
            .and_then(Value::as_str)
            .filter(|publisher| !publisher.is_empty())
            .ok_or_else(|| format!("relay {channel:?} names no publisher"))?;
        relays.insert(channel.as_bytes().to_vec(), publisher.to_owned());
    }
    Ok(relays)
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

/// What a declaration states public, checked against the channels it binds: a channel stated
/// public that the declaration binds no reader for is a mistake in the declaration.
fn parse_public(stated: Option<&Value>, readers: &Readers) -> Result<Option<Public>, String> {
    let Some(stated) = stated else {
        return Ok(None);
    };
    let public: Public =
        serde_json::from_value(stated.clone()).map_err(|e| format!("public: {e}"))?;
    let bound = |grammar: &str| {
        readers.literal.contains_key(grammar)
            || readers.grammars.iter().any(|(g, _, _)| g == grammar)
    };
    let mut stated = BTreeSet::new();
    for grammar in public
        .frames
        .iter()
        .chain(public.envelopes.keys())
        .chain(public.bundle.iter())
    {
        if !bound(grammar.as_str()) {
            return Err(format!("public channel {grammar:?} binds no reader"));
        }
        if !stated.insert(grammar.as_str()) {
            return Err(format!("channel {grammar:?} is stated public in more than one way"));
        }
    }
    Ok(Some(public))
}

/// The bindings this build's declarations (`rows/sources`, compiled in) state: for payloads
/// that were never on a tape (fixtures, tests and examples) and for what a run recorded before
/// declarations stated it is read by. A tape is read by its own declarations. The answer is the
/// build's wherever the binary runs.
pub fn declared() -> Result<Arc<Codecs>, DecodeError> {
    static DECLARED: OnceLock<Result<Arc<Codecs>, DecodeError>> = OnceLock::new();
    DECLARED
        .get_or_init(|| {
            let mut codecs = Codecs::default();
            for (_, payload) in SOURCES {
                codecs.declare(payload)?;
            }
            Ok(Arc::new(codecs))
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

/// What a recorder binary is recorded to have written: the readers its runs bound, for runs from
/// before declarations bound readers. The grammar a declaration is written in is the
/// declaration's to state (`crate::superseded`), never a row's.
struct Recorded {
    readers: Codecs,
}

/// The members a recorder row states: its binary, the readers its runs bound, the channel families
/// no declaration reads, and the witness to each.
const ROW_MEMBERS: &[&str] = &["binary_sha256", "readers", "unread", "witness"];

fn recorders() -> Result<&'static BTreeMap<[u8; 32], Recorded>, DecodeError> {
    static TABLE: OnceLock<Result<BTreeMap<[u8; 32], Recorded>, DecodeError>> = OnceLock::new();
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

fn parse_recorders(bytes: &[u8]) -> Result<BTreeMap<[u8; 32], Recorded>, DecodeError> {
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
        let members = row
            .as_object()
            .ok_or_else(|| err("a recorder row is not an object".into()))?;
        if let Some(member) = members.keys().find(|member| !ROW_MEMBERS.contains(&member.as_str())) {
            return Err(err(format!("a recorder row states {member}, which no row states")));
        }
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
            .ok_or_else(|| err("a recorder row's readers bind nothing".into()))?;
        let mut readers = Codecs::default();
        for (origin, map) in origins {
            let map = map
                .as_object()
                .ok_or_else(|| err(format!("readers of {origin:?} are not a map")))?;
            let mut parsed = parse_readers(map).map_err(|why| err(format!("{origin}: {why}")))?;
            // A row states readers only: its runs' channels go where this build's declaration of
            // the origin sends them, and a channel it places neither way has its frames refused
            // where they are routed.
            let bound: Vec<(String, Reader)> = parsed
                .bound()
                .into_iter()
                .map(|(grammar, reader)| (grammar.to_owned(), reader))
                .collect();
            if let Ok((planes, _)) = Codecs::build_planes(origin, &bound) {
                parsed.planes = Some(planes);
            }
            readers.origins.insert(origin.clone(), parsed);
        }
        if table.insert(binary, Recorded { readers }).is_some() {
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
            Reader::Declared(
                message::Message::named("kalshi.markets_or_events").expect("declared message")
            )
        );
        let (reader, city) = codecs.reader("kalshi-archive", "rest/weather/miami").expect("bound");
        assert_eq!((reader, city), (Reader::Kalshi(kalshi::Reader::WeatherIndex), Some("miami")));
        assert!(codecs.reader("kalshi", "rest/markets").is_err());
        assert!(codecs.reader("kalshi-archive", "rest/series").is_err());
        assert!(codecs
            .declare(br#"{"schema_version":1,"origin":"x","readers":{"a":"kalshi.guess"}}"#)
            .is_err());
    }

    /// Every message a declaration states the layout of is bound by its own name, and no
    /// compiled reader answers to that name as well.
    #[test]
    fn a_declared_message_is_read_by_its_name_alone() {
        assert!(!message::Message::ALL.is_empty());
        for declared in message::Message::ALL {
            assert_eq!(Reader::compiled(declared.name()), None, "{}", declared.name());
            assert_eq!(Reader::named(declared.name()), Some(Reader::Declared(declared)));
            assert_eq!(Reader::Declared(declared).name(), declared.name());
        }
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
            let doc: Value = serde_json::from_slice(&std::fs::read(path).expect("read")).expect("json");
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
                for key in ["history_streams"] {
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

    #[test]
    fn a_frame_is_public_only_where_its_declaration_states_it() {
        let mut codecs = Codecs::default();
        codecs
            .declare(br#"{"schema_version":1,"origin":"o","readers":{"rest/markets":"kalshi.markets_or_events","rest/balance":"kalshi.balance","rest/weather/{city}":"kalshi.weather_index","ws/v2":"kalshi.ws"},"public":{"frames":["rest/markets","rest/weather/{city}"],"envelopes":{"ws/v2":{"json":{"tag":"type","values":["trade"],"bodies":["msg"],"metadata":["sid","seq"]},"sbe":null}}},"terms":[]}"#)
            .expect("declared");
        let public = |channel: &str, payload: &[u8]| {
            codecs.broadcast("o", channel, 1, payload).expect("stated")
        };
        assert!(public("rest/markets", b"{}"));
        assert!(public("rest/weather/miami", b"{}"));
        assert!(!public("rest/balance", b"{}"));
        assert!(!public("rest/series", b"{}"));
        assert!(public("ws/v2", br#"{"type":"trade","sid":1,"seq":2,"msg":{}}"#));
        assert!(!public("ws/v2", br#"{"type":"fill","sid":1,"seq":2,"msg":{}}"#));
        assert!(!public("ws/v2", br#"{"type":"trade","msg":{},"account":"a"}"#));
        assert!(!codecs.broadcast("other", "rest/markets", 1, b"{}").expect("stated"));
        // The declaration a fixture tape records for this origin states the same.
        let mut again = Codecs::default();
        again.declare(&codecs.declaration("o").expect("bound")).expect("declared");
        assert_eq!(again, codecs);
        // A declaration is public when this build reads it and every term it states cites only
        // documents of the issuers' archives; bytes that do not read as one are not.
        assert!(!codecs.broadcast("o", DECLARATIONS, 200, b"{}").expect("stated"));
        // A channel stated public that binds no reader is a mistake in the declaration.
        assert!(Codecs::default()
            .declare(br#"{"schema_version":1,"origin":"o","readers":{"a":"kalshi.series"},"public":{"frames":["b"]}}"#)
            .is_err());
        assert!(Codecs::default()
            .declare(br#"{"schema_version":1,"origin":"o","readers":{"a":"kalshi.series"},"public":{"frames":["a"],"bundle":["a"]}}"#)
            .is_err());
    }

    /// A governing document of a source bundle is public exactly when a term the run has taken
    /// cites its bytes in the issuers' archives, whatever channel names it; a crawled one is public
    /// because nothing signs the request that fetched it.
    #[test]
    fn governing_documents_are_public_by_the_bundle_or_by_how_they_were_fetched() {
        let codecs = declared().expect("declarations");
        let dir = terms::locate_sources_dir().expect("rows/sources");
        let bundle = provenance::load_scoped_bundle(&dir, |_| false).expect("public bundle");
        let document = bundle
            .frames
            .iter()
            .find(|frame| frame.origin == provenance::DOCUMENT_ORIGIN)
            .expect("a bundled document");
        let public = |payload: &[u8]| {
            codecs
                .broadcast(&document.origin, &document.channel, 200, payload)
                .expect("stated")
        };
        assert!(public(&document.payload));
        assert!(!public(b"not that document"));
        let terms = bundle
            .frames
            .iter()
            .find(|frame| frame.channel == DECLARATIONS)
            .expect("a declaration");
        assert!(codecs.broadcast(&terms.origin, DECLARATIONS, 200, &terms.payload).expect("stated"));
        assert!(!codecs.broadcast(&terms.origin, DECLARATIONS, 200, b"{}").expect("stated"));
        for (origin, channel) in [
            ("issuer", "http/governing"),
            ("issuer", "https://example.test/rules.pdf"),
            ("issuer_document", "https://example.test/rules.pdf"),
        ] {
            assert!(codecs.broadcast(origin, channel, 200, b"").expect("stated"), "{origin} {channel}");
        }
    }

    /// The manifest states how each endpoint is fetched. A reply to a request that carried no
    /// credentials cannot be an account's, and a reply to a signed one is not stated public.
    #[test]
    fn every_declared_endpoint_is_public_exactly_when_it_is_fetched_without_credentials() {
        let dir = terms::locate_sources_dir().expect("rows/sources");
        let codecs = Codecs::from_dir(&dir).expect("declarations");
        let mut checked = 0usize;
        for entry in std::fs::read_dir(dir).expect("listing") {
            let path = entry.expect("entry").path();
            if path.extension().is_none_or(|x| x != "json") {
                continue;
            }
            let doc: Value =
                serde_json::from_slice(&std::fs::read(path).expect("read")).expect("json");
            let origin = doc["origin"].as_str().expect("origin");
            for term in doc["terms"].as_array().expect("terms") {
                let Some(endpoints) = term["rule"]["rest_endpoints"].as_array() else {
                    continue;
                };
                for endpoint in endpoints {
                    let channel = endpoint["channel"].as_str().expect("channel");
                    if codecs.reader(origin, channel).is_err() {
                        // A family fetched one instance at a time is named by its stem here.
                        continue;
                    }
                    let signed = endpoint["require_auth"].as_bool() == Some(true);
                    assert_eq!(
                        codecs.broadcast(origin, channel, 200, b"{}").expect("stated"),
                        !signed,
                        "{origin} {channel}"
                    );
                    checked += 1;
                }
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn a_run_recorded_before_declarations_stated_it_is_read_by_this_builds_statement() {
        let old = recorders()
            .expect("table")
            .values()
            .map(|row| &row.readers)
            .find(|codecs| codecs.reader("kalshi", "rest/markets").is_ok())
            .expect("a recorder that wrote Kalshi's market pages");
        assert!(old.broadcast("kalshi", "rest/markets", 200, b"{}").expect("stated"));
        if old.reader("kalshi", "rest/balance").is_ok() {
            assert!(!old.broadcast("kalshi", "rest/balance", 200, b"{}").expect("stated"));
        }
    }

    #[test]
    fn every_source_this_build_declares_states_where_its_channels_go() {
        let declared = declared().expect("checked-in declarations");
        assert!(!declared.origins.is_empty());
        for (origin, readers) in &declared.origins {
            assert!(readers.planes.is_some(), "{origin} states no planes");
        }
    }

    #[test]
    fn ibkrs_messages_go_by_every_id_its_reader_documents_and_no_other() {
        let declared = declared().expect("checked-in declarations");
        for channel in ["tws/v228", ibkr::GRAMMAR] {
            for canonical in 1..=u32::from(u8::MAX) {
                let wire = (canonical + ibkr::PROTOBUF_MSG_ID_OFFSET).to_be_bytes();
                let placed = declared.plane("ibkr", channel, &wire);
                assert_eq!(placed.is_ok(), ibkr::is_documented_canonical_id(canonical), "{channel} {canonical}");
            }
        }
        let custody = [ibkr::MSG_ORDER_STATUS, ibkr::MSG_EXECUTION_DATA, ibkr::MSG_COMMISSION_REPORT, ibkr::MSG_POSITION];
        for wire in custody {
            assert!(matches!(declared.plane("ibkr", "tws/v228", &wire.to_be_bytes()), Ok(place) if place == Place::one(Plane::Custody)));
        }
        let catalog = [ibkr::MSG_CONTRACT_DATA, ibkr::MSG_CONTRACT_DATA_END, ibkr::MSG_SEC_DEF_OPT_PARAMETER];
        for wire in catalog {
            assert!(matches!(declared.plane("ibkr", "tws/v228", &wire.to_be_bytes()), Ok(place) if place == Place::one(Plane::Catalog)));
        }
    }

    #[test]
    fn a_declaration_recorded_before_planes_is_read_with_this_builds_planes() {
        let before = br#"{"schema_version":1,"origin":"kalshi","readers":{"rest/fills":"kalshi.fills","rest/markets":"kalshi.markets_or_events","external-api.kalshi.com/trade-api/v2/portfolio/settlements":"kalshi.settlements"},"terms":[]}"#;
        // Read as it stands, it states no planes, and nothing of it is placed.
        let mut unread = Codecs::default();
        unread.declare(before).expect("its readers bind");
        assert!(unread.plane("kalshi", "rest/fills", b"{}").is_err());
        // Read through the grammar's changes, its channels go where this build sends them, and a
        // channel this build no longer binds goes where this build sends its reader's frames.
        let mut run = Codecs::default();
        run.declare(&crate::superseded::read_recorded(before).expect("read")).expect("declared");
        let custody = Place::one(Plane::Custody);
        assert!(matches!(run.plane("kalshi", "rest/fills", b"{}"), Ok(place) if place == custody));
        assert!(matches!(run.plane("kalshi", "rest/markets", b"{}"), Ok(place) if place == Place::one(Plane::Catalog)));
        assert!(matches!(
            run.plane("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/settlements", b"{}"),
            Ok(place) if place == custody
        ));
        // A declaration that states its planes is read as it states them.
        let stated = br#"{"schema_version":1,"origin":"kalshi","readers":{"rest/fills":"kalshi.fills"},"planes":{"frames":{"rest/fills":"market"}},"terms":[]}"#;
        run.declare(&crate::superseded::read_recorded(stated).expect("read")).expect("declared");
        assert!(matches!(run.plane("kalshi", "rest/fills", b"{}"), Ok(place) if place == Place::one(Plane::Market)));
        let unplaced = br#"{"schema_version":1,"origin":"kalshi","readers":{"rest/fills":"kalshi.fills","rest/markets":"kalshi.markets_or_events"},"planes":{"frames":{"rest/fills":"custody"}},"terms":[]}"#;
        assert!(Codecs::default().declare(unplaced).is_err());
        // Its document states the planes again, so a reader of the tape it heads places alike.
        let again = run.declaration("kalshi").expect("bound");
        let mut read = Codecs::default();
        read.declare(&crate::superseded::read_recorded(&again).expect("read")).expect("declared");
        assert!(matches!(read.plane("kalshi", "rest/fills", b"{}"), Ok(place) if place == Place::one(Plane::Market)));
    }

    #[test]
    fn a_subscription_we_sent_goes_where_the_messages_of_its_connection_go() {
        let declared = declared().expect("checked-in declarations");
        let subscribe = br#"{"cmd":"subscribe","id":1,"params":{"channels":["fill","user_orders"]}}"#;
        // No envelope of what Kalshi sends is a command we send.
        assert!(declared.plane("kalshi", "ws/v2", subscribe).is_err());
        let every = Place::of(&[Plane::Custody, Plane::Market, Plane::Catalog]);
        assert!(matches!(declared.sent_plane("kalshi", "ws/v2", subscribe), Ok(place) if place == every));
        let private = declared.sent_plane("polymarket-us", "ws/private", br#"{"subscribe":{"requestId":"init-1"}}"#);
        assert!(matches!(private, Ok(place) if place.has(Plane::Custody) && place.has(Plane::Market)));
        // A request a recorder sent goes where the channel it names goes.
        let request = br#"{"schema":1,"origin":"kalshi","channel":"rest/fills","page":1}"#;
        assert!(matches!(declared.sent_plane("capture", "history/request", request), Ok(place) if place == Place::one(Plane::Custody)));
        assert!(matches!(declared.sent_plane("kalshi", "rest/fills", b"{}"), Ok(place) if place == Place::one(Plane::Custody)));
    }

    #[test]
    fn a_recorder_rows_channels_go_where_this_build_sends_their_readers_frames() {
        let mut placed = 0;
        for row in recorders().expect("table").values() {
            for (origin, readers) in &row.readers.origins {
                for (grammar, _) in readers.bound() {
                    if let Ok(place) = row.readers.plane(origin, grammar, b"{}") {
                        placed += usize::from(place.planes().count() > 0);
                    }
                }
            }
        }
        assert!(placed > 0);
        let old = recorders()
            .expect("table")
            .values()
            .map(|row| &row.readers)
            .find(|codecs| codecs.reader("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/fills").is_ok())
            .expect("a recorder that named Kalshi's fills by their URL");
        let fills = old.plane("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/fills", b"{}");
        assert!(matches!(fills, Ok(place) if place == Place::one(Plane::Custody)));
        let markets = old.plane("kalshi", "external-api.kalshi.com/trade-api/v2/markets", b"{}");
        assert!(matches!(markets, Ok(place) if place == Place::one(Plane::Catalog)));
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_choice!(Piece {
    0 => Literal(f0),
    1 => One,
    2 => Rest,
});
view::encoded_record!(Grammar { pieces });
view::encoded_record!(Public { frames, envelopes, bundle });
view::encoded_record!(Envelope { json, sbe });
view::encoded_record!(SbeEnvelope { schema, version, templates });
view::encoded_record!(JsonEnvelope { tag, values, bodies, metadata, empty });
view::encoded_record!(Readers { literal, grammars, public, relays, planes });
view::encoded_record!(Codecs { origins, cited });

/// A reader's byte form is its name ([`Reader::name`], read back by [`Reader::named`]), so the form
/// does not depend on which readers this build compiles or declares: a name this build does not
/// know is not a reader.
impl view::encoding::Encoded for Reader {
    fn encode(&self, out: &mut Vec<u8>) {
        view::encoding::Encoded::encode(&self.name(), out);
    }
    fn decode(input: &mut view::encoding::Input<'_>) -> Result<Self, view::encoding::Malformed> {
        let name = <String as view::encoding::Encoded>::decode(input)?;
        match Reader::named(&name) {
            Some(reader) => Ok(reader),
            None => view::encoding::malformed("Reader"),
        }
    }
    fn form(form: &mut view::encoding::Form) {
        // Written by name, so a reader added later needs nothing here.
        form.stated(std::any::type_name::<Self>(), |form| {
            form.word("by name: ");
            form.of::<String>();
        });
    }
}
