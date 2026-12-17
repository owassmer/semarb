//! Deterministic tape-to-view fold and per-channel record accounting.

use std::collections::BTreeMap;
use std::path::Path;

use codec::accounting::retained_governing_source;
pub use codec::release::publication as decode_publication;
use codec::{
    terms, CaptureRecord, Codecs, DecodeError, SessionDecoder, FRAME_KIND_HISTORY_COMPLETE,
};
use exact::name::{Agreement, Asset, Quantity, Scoped};
use exact::schema::{Param, ParamValue};
use serde_json::Value;
use tape::blob::BlobStore;
use tape::record::{Direction, DispatchStatus, Envelope, Record};
use view::encoding::{Encoded, Input, Malformed};
use view::terms::{utc_from_wall_ns, OPEN_LISTING};
use view::{DispatchOutcome, Event, Folded, LifecycleKind, Op, RfqAction, Stamp, Transition, View};

/// Per-`(origin, channel)` accounting tally produced by [`Fold`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ChannelStats {
    pub frames_in: u64,
    pub frames_out: u64,
    pub events: u64,
    pub errors: u64,
    pub bytes: u64,
}

/// Complete record count summary of a folded tape prefix.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Count {
    pub records: u64,
    pub began: u64,
    pub stopped: u64,
    pub order_intents: u64,
    pub order_outcomes: u64,
    pub forecasts: u64,
    pub words: u64,
    pub economic_decisions: u64,
    pub channels: BTreeMap<(String, String), ChannelStats>,
}

/// Result of folding one tape [`Envelope`].
pub struct FoldOutcome {
    /// When present, exactly one regular, named, oriented print on this receipt.
    /// Does not assert continuity, queue priority or causation by a desk order.
    pub trade: Option<crate::TradeDelivery>,
    pub reportable: Option<crate::ReportablePrint>,
    pub cut: u64,
    pub stamp: Stamp,
    /// Every call this receipt made into the view, in order. A follower that applies these to
    /// its own view holds the same state without decoding the receipt.
    pub transition: Transition,
    pub events: Vec<Event>,
    pub observations: Vec<std::sync::Arc<view::release::Observation>>,
    pub bulletins: Vec<view::release::Bulletin>,
    pub decode_error: Option<DecodeError>,
    /// Only a verified joint manifest is a candidate for prospective grading.
    pub forecast_receipt: Option<([u8; 32], u64)>,
    /// The rows of capture's own latency report, when the receipt is one.
    pub latency: Vec<LatencyRow>,
    /// The route observations of that report, or the transport receipt's.
    pub routes: Vec<Route>,
    /// The account-history request this receipt states capture sent, when it is one the history
    /// compiler read.
    pub requests: Vec<RequestWitness>,
    /// The binding that read the receipt, when it is an inbound frame its run's declarations bind
    /// ([`codec::SessionDecoder::statement`]): every event it yielded was stated through it.
    pub stated_by: Option<codec::StatedBy>,
    /// Whether the receipt is an inbound frame its venue sends alike to everyone who asks, as its
    /// run's declarations state ([`codec::Codecs::broadcast`]).
    pub public: bool,
}

/// One observation of a route capture holds a connection on, taken when the report was made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Route {
    /// The kernel's round-trip estimate for a TCP connection: a round trip, made from the
    /// acknowledgements of what capture sent on it, and nothing about either direction alone.
    TcpRoundTrip {
        /// Whose feed the connection carries.
        origin: String,
        /// The declared host or address it reaches.
        endpoint: String,
        /// The stream recorded from it, where it has one.
        stream_id: Option<u64>,
        /// Whether the receipts read from it are stamped with the kernel's receive time, and
        /// not with the time capture drained them.
        kernel_stamps: bool,
        /// When it was sampled, on capture's monotonic clock.
        sampled_ns: u64,
        smoothed_ns: u64,
        variation_ns: u64,
        /// The least round trip the kernel has seen on the connection, where it keeps one.
        least_ns: Option<u64>,
    },
    /// One order's round trip as the order thread measured it on its own monotonic clock: when
    /// it began writing the order to the venue's connection, when the last byte was handed to
    /// the kernel, and when the venue's complete reply had been read. A round trip, and nothing
    /// about either direction alone. An order whose write failed has no flush; one that got no
    /// complete reply has no receive time, and is still an observation.
    OrderRoundTrip {
        origin: String,
        /// The order, by the id its intent was written under and that intent's sequence.
        client_order_id: String,
        intent_seq: u64,
        write_start_ns: u64,
        write_end_ns: u64,
        /// Whether every byte of the order was written.
        flushed: bool,
        receive_ns: Option<u64>,
    },
    /// One order's timing as a latency report's `order` row states it: its write and reply on
    /// capture's monotonic clock and on the wall clock, and where the venue stamps the order, that
    /// stamp, the field it was read from, its precision, and the clock correction and errors the
    /// report states. Each field is the row's as written, one it leaves out or writes as null
    /// being none: what can be measured from the row is its reader's to say.
    ReportedOrder {
        origin: String,
        endpoint: String,
        client_order_id: Option<String>,
        send_ns: Option<u64>,
        receive_ns: Option<u64>,
        send_wall_ns: Option<u64>,
        receive_wall_ns: Option<u64>,
        venue_wall_ns: Option<u64>,
        field: Option<String>,
        precision_ns: Option<u64>,
        offset_ns: Option<i64>,
        uncertainty_ns: Option<u64>,
        venue_error_ns: Option<u64>,
    },
}

/// An account-history request capture recorded sending (`capture:history/request`), as the
/// history compiler read it: the stream it went out on, the origin and account it asked, and the
/// channel its reply arrives on. The next reply on that stream, origin, account and channel
/// answers it, so a reader times the request from these and the reply's receipt alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequestWitness {
    pub stream_id: u64,
    pub origin: String,
    pub account: String,
    pub channel: String,
}

/// One row of capture's latency report: how long one path of one origin took over the interval
/// the report covers, as capture measured it on its own traffic. A summary of an interval, not
/// an observation of one message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatencyRow {
    pub origin: String,
    pub path: String,
    pub count: u64,
    pub p50_ns: u64,
    pub p99_ns: u64,
    pub p999_ns: u64,
    pub max_ns: u64,
}

/// Every row of a `capture:runtime/latency` report, each with every field its writer states.
/// A schema-1 report (every tape recorded before route observations existed) has series only;
/// a schema-2 report has series and routes.
fn decode_capture_latency(payload: &[u8]) -> Result<(Vec<LatencyRow>, Vec<Route>), DecodeError> {
    let invalid = || {
        DecodeError::new(
            "capture",
            "runtime/latency",
            "invalid capture runtime/latency JSON",
        )
    };
    let report = serde_json::from_slice::<Value>(payload).map_err(|_| invalid())?;
    let routes = match report.get("schema").and_then(Value::as_u64) {
        Some(1) => Vec::new(),
        Some(2) => {
            let stated = report
                .get("routes")
                .and_then(Value::as_array)
                .ok_or_else(invalid)?;
            let mut routes = Vec::with_capacity(stated.len());
            for row in stated {
                let text = |name: &str| row.get(name).and_then(Value::as_str);
                let count = |name: &str| row.get(name).and_then(Value::as_u64);
                // A field a row may leave unstated is written as null, never left out.
                let optional = |name: &str| match row.get(name) {
                    Some(Value::Null) => Some(None),
                    Some(value) => value.as_u64().map(Some),
                    None => None,
                };
                if text("kind") == Some("order") {
                    routes.push(reported_order(row).ok_or_else(invalid)?);
                    continue;
                }
                let (
                    Some("tcp_rtt"),
                    Some(origin),
                    Some(endpoint),
                    Some(stream_id),
                    Some(kernel_stamps),
                    Some(sampled_ns),
                    Some(smoothed_ns),
                    Some(variation_ns),
                    Some(least_ns),
                ) = (
                    text("kind"),
                    text("origin"),
                    text("endpoint"),
                    optional("stream_id"),
                    row.get("kernel_stamps").and_then(Value::as_bool),
                    count("sampled_ns"),
                    count("rtt_ns"),
                    count("rttvar_ns"),
                    optional("min_rtt_ns"),
                )
                else {
                    return Err(invalid());
                };
                routes.push(Route::TcpRoundTrip {
                    origin: origin.to_owned(),
                    endpoint: endpoint.to_owned(),
                    stream_id,
                    kernel_stamps,
                    sampled_ns,
                    smoothed_ns,
                    variation_ns,
                    least_ns,
                });
            }
            routes
        }
        Some(_) | None => return Err(invalid()),
    };
    let series = report
        .get("series")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?;
    let mut rows = Vec::with_capacity(series.len());
    for row in series {
        let text = |name: &str| row.get(name).and_then(Value::as_str).map(str::to_owned);
        let count = |name: &str| row.get(name).and_then(Value::as_u64);
        let (
            Some(origin),
            Some(path),
            Some(samples),
            Some(p50_ns),
            Some(p99_ns),
            Some(p999_ns),
            Some(max_ns),
        ) = (
            text("origin"),
            text("path"),
            count("count"),
            count("p50_ns"),
            count("p99_ns"),
            count("p999_ns"),
            count("max_ns"),
        )
        else {
            return Err(invalid());
        };
        rows.push(LatencyRow {
            origin,
            path,
            count: samples,
            p50_ns,
            p99_ns,
            p999_ns,
            max_ns,
        });
    }
    Ok((rows, routes))
}

/// A latency report's `order` row, each field as the row states it: a number or text where it
/// writes one, none where it leaves the field out or writes null, and no row at all where a field
/// is of another kind or the row names no origin or endpoint.
fn reported_order(row: &Value) -> Option<Route> {
    let unsigned = |name: &str| match row.get(name) {
        None | Some(Value::Null) => Some(None),
        Some(value) => value.as_u64().map(Some),
    };
    let signed = |name: &str| match row.get(name) {
        None | Some(Value::Null) => Some(None),
        Some(value) => value.as_i64().map(Some),
    };
    let text = |name: &str| match row.get(name) {
        None | Some(Value::Null) => Some(None),
        Some(value) => value.as_str().map(|s| Some(s.to_owned())),
    };
    Some(Route::ReportedOrder {
        origin: row.get("origin")?.as_str()?.to_owned(),
        endpoint: row.get("endpoint")?.as_str()?.to_owned(),
        client_order_id: text("client_order_id")?,
        send_ns: unsigned("send_ns")?,
        receive_ns: unsigned("receive_ns")?,
        send_wall_ns: unsigned("send_wall_ns")?,
        receive_wall_ns: unsigned("receive_wall_ns")?,
        venue_wall_ns: unsigned("venue_wall_ns")?,
        field: text("field")?,
        precision_ns: unsigned("precision_ns")?,
        offset_ns: signed("offset_ns")?,
        uncertainty_ns: unsigned("uncertainty_ns")?,
        venue_error_ns: unsigned("venue_error_ns")?,
    })
}

pub(crate) fn decode_capture_stream_closed(payload: &[u8]) -> Result<(String, u64), DecodeError> {
    let err = |detail: &str| DecodeError::new("capture", "stream/closed", detail);
    let val: Value =
        serde_json::from_slice(payload).map_err(|_| err("invalid stream/closed JSON"))?;
    if val.get("schema").and_then(Value::as_u64) != Some(1) {
        return Err(err("unsupported stream/closed schema"));
    }
    let origin = val
        .get("origin")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| err("stream/closed missing origin"))?
        .to_owned();
    let stream_id = val
        .get("stream_id")
        .and_then(Value::as_u64)
        .ok_or_else(|| err("stream/closed missing stream_id"))?;
    Ok((origin, stream_id))
}

fn decode_capture_session_environment(
    view: &View,
    stamp: Stamp,
    account: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let err = |detail: &str| DecodeError::new("capture", "session/environment", detail);
    let val: Value =
        serde_json::from_slice(payload).map_err(|_| err("invalid session/environment JSON"))?;
    if val.get("schema").and_then(Value::as_u64) != Some(1) {
        return Err(err("unsupported session/environment schema"));
    }
    let native_origin = val
        .get("origin")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| err("session/environment missing origin"))?;
    let native_account = val
        .get("account")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| err("session/environment missing account"))?;
    if native_account != account {
        return Err(err("session/environment foreign account"));
    }
    let host = val
        .get("host")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| err("session/environment missing host"))?;
    let tls_verified = val
        .get("tls_verified")
        .and_then(Value::as_bool)
        .ok_or_else(|| err("session/environment missing tls_verified"))?;
    let authenticated = val
        .get("authenticated")
        .and_then(Value::as_bool)
        .ok_or_else(|| err("session/environment missing authenticated"))?;
    if !authenticated || !tls_verified {
        return Ok(Vec::new());
    }
    let at = utc_from_wall_ns(stamp.wall_ns);
    let Some((rec, spec)) = view.capital_environment_term(native_origin, &at) else {
        return Ok(Vec::new());
    };
    let Some(env_str) = spec.hosts.get(host) else {
        return Ok(Vec::new());
    };
    let Some(governing) = retained_governing_source(view, rec) else {
        return Ok(Vec::new());
    };
    let digest_hex = String::from_utf8(governing.digest.lower_hex()).expect("hex is UTF-8");
    let mk_param = |key: &[u8], text: &str| Param {
        quantity: Quantity::of(Scoped::of(b"term", key)),
        value: ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"value", text.as_bytes())),
        },
    };
    Ok(vec![Event::AccountTerms {
        replace_scope: false,
        origin: native_origin.to_owned(),
        account: native_account.to_owned(),
        scope: Agreement::of(Scoped::of(
            b"capital_environment",
            native_account.as_bytes(),
        )),
        params: vec![
            mk_param(b"capital_environment", env_str),
            mk_param(b"clearing_identity", &spec.domain),
            mk_param(b"authenticated_host", host),
            mk_param(b"term_source", &digest_hex),
        ],
    }])
}

/// What the session decoder made of one receipt: every value [`Fold`]'s transition takes from
/// [`SessionDecoder`], made by the calls it makes, in the order it makes them. Making it reads
/// nothing of [`View`], so it can be made on a thread of its own, ahead of the fold, which then
/// applies it ([`Fold::take_sessioned`]). A fold that makes it itself makes the same calls.
pub struct Sessioned {
    plane: SessionPlane,
    seq: u64,
    own: Option<CaptureRecord>,
    began: Option<DecodeError>,
    outbound: Vec<(Agreement, exact::schema::BookExtent)>,
    read: Option<SessionRead>,
    keeper: (
        Option<(&'static str, u64)>,
        Vec<view::state::keeper::Delivery>,
    ),
    /// What reads the receipt and whether it is public ([`codec::SessionDecoder::statement`]):
    /// stated for an inbound frame, by none and not public for every other receipt.
    stated: Result<(Option<codec::StatedBy>, bool), DecodeError>,
}

/// An inbound frame as its reader read it in the session: its events with their delivery and
/// print, or the reader's refusal, and what the session took from the reading.
struct SessionRead {
    decoded: Result<
        (
            Vec<Event>,
            codec::delivery::Delivery,
            Option<crate::TradeDelivery>,
        ),
        DecodeError,
    >,
    reportable: Option<crate::ReportablePrint>,
    retired: Option<(Agreement, exact::schema::BookExtent)>,
    elide_declarations: bool,
}

/// The session decoder with what it needs to decode each receipt in sequence and nothing of the
/// world state: the run in force, the streams capture has closed, and the bindings every run
/// starts from.
#[derive(Default)]
pub struct Session {
    decoder: SessionDecoder,
    run: Option<(u64, u64)>,
    closed_streams: std::collections::BTreeMap<String, std::collections::BTreeSet<u64>>,
    standing: Option<std::sync::Arc<Codecs>>,
    /// The plane of the desk this session reads ([`Fold::for_plane`]).
    plane: SessionPlane,
    /// Ledger retention is independent of which frames the decoder reads.
    custody_only: bool,
}

/// The plane a session reads: every receipt's, or one plane's (codec's declared planes). A venue
/// frame the declarations place on another plane is not read, and its step only advances the cut.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum SessionPlane {
    #[default]
    Every,
    Exact,
    Custody,
    Market,
    Catalog,
}

impl SessionPlane {
    fn of(plane: codec::Plane) -> Self {
        match plane {
            codec::Plane::Custody => SessionPlane::Custody,
            codec::Plane::Market => SessionPlane::Market,
            codec::Plane::Catalog => SessionPlane::Catalog,
        }
    }

    fn includes(self, place: codec::Place) -> bool {
        use codec::Plane;
        match self {
            Self::Every => true,
            Self::Exact => place.has(Plane::Custody) || place.has(Plane::Catalog),
            Self::Custody => place.has(Plane::Custody),
            Self::Market => place.has(Plane::Market),
            Self::Catalog => place.has(Plane::Catalog),
        }
    }

    /// Whether this session's fold is of the exact state ([`crate::split`]): the custody and
    /// catalog planes, separately or together. A shared outbound frame still updates the
    /// decoder on each plane. Only the market publishes its book withdrawals.
    fn holds_market_apart(self) -> bool {
        match self {
            Self::Exact | Self::Catalog | Self::Custody => true,
            Self::Every | Self::Market => false,
        }
    }
}

/// Why a fold's carried state was not written ([`Fold::carried`], [`Fold::carried_with`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SessionElsewhere {
    /// The fold handed its session to a stage, so its carried state needs the stage's.
    HeldByStage,
    /// The fold holds its own session, and no other goes in its place.
    HeldByFold,
}

impl std::fmt::Display for SessionElsewhere {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SessionElsewhere::HeldByStage => f.write_str("the fold's session is held by a stage; write its carried state with the stage's session"),
            SessionElsewhere::HeldByFold => f.write_str("the fold holds its own session; write its carried state without another"),
        }
    }
}

impl std::error::Error for SessionElsewhere {}

// Both the exact fold and its session-only listing projection accept
// catalog restatements under the same envelope and source checks.
fn restatement(
    stream_id: u64, account: &str, kind: u16, payload: &[u8], cut: u64,
) -> Result<crate::lifecycle::Stated, String> {
    let stated = crate::lifecycle::decode_payload(payload)?;
    if stream_id != 0 || !account.is_empty() {
        return Err("lifecycle record outside the public capture stream".to_owned());
    }
    if kind != crate::lifecycle::FRAME_KIND {
        return Err(format!("unknown lifecycle record kind {kind}"));
    }
    if stated.source >= cut {
        return Err(format!("lifecycle source {} must precede receipt {cut}", stated.source));
    }
    Ok(stated)
}

impl Session {
    pub(crate) fn catalog() -> Self {
        Self { plane: SessionPlane::Catalog, ..Self::default() }
    }

    /// Catalog deliveries that can end a listing. The session owns reader
    /// bindings, reconnects and subscription filtering. Walk reconciliation
    /// generates closures and reopenings, neither of which is final.
    pub(crate) fn catalog_events(&mut self, env: &Envelope) -> Vec<Event> {
        if !self.reads(env) {
            return Vec::new();
        }
        let delivery = self.take(env, false, None);
        if let Some(SessionRead { decoded: Ok((events, ..)), .. }) = delivery.read {
            return events;
        }
        if delivery.own == Some(CaptureRecord::CatalogRestatement) {
            if let Record::Frame {
                origin, stream_id, account, direction: Direction::In, kind, payload, ..
            } = &env.record {
                if !self.closed_streams.get(origin).is_some_and(|ids| ids.contains(stream_id)) {
                    if let Ok(stated) = restatement(*stream_id, account, *kind, payload, env.seq.0) {
                        return vec![stated.event];
                    }
                }
            }
        }
        Vec::new()
    }

    fn fresh(&self) -> SessionDecoder {
        match &self.standing {
            Some(codecs) => SessionDecoder::with_codecs(codecs.clone()),
            None => SessionDecoder::new(),
        }
    }

    /// The reader bindings in force for the receipt this session decodes next.
    pub fn codecs(&self) -> &std::sync::Arc<Codecs> {
        self.decoder.codecs()
    }

    /// Whether this session reads `env`: the one rule of which receipts a fold takes. A session
    /// of every plane reads every receipt; a session of one plane ([`Fold::for_plane`]) reads
    /// every receipt but a frame the declarations place on other planes only, inbound by
    /// [`Codecs::plane`] and sent by [`Codecs::sent_plane`]. Run controls, the
    /// declarations, a frame of a channel with no binding and a frame the declarations cannot
    /// place are read on every plane, so the fold states why it refuses what it cannot read. A
    /// receipt the session does not read changes nothing it holds, so a publisher has no step
    /// for it ([`crate::bus::Publisher::take`]), and every fold resumed from its state reads the
    /// tape as it did.
    pub fn reads(&self, env: &Envelope) -> bool {
        if self.plane == SessionPlane::Every {
            return true;
        }
        let Record::Frame { origin, channel, direction, payload, .. } = &env.record else {
            // A private intent, reply or decision is an account fact. Replaying it in the
            // public catalog would both disclose it and evaluate it without its account.
            return !(self.plane == SessionPlane::Catalog && matches!(
                &env.record,
                Record::OrderIntent { .. } | Record::OrderOutcome { .. } | Record::EconomicDecision { .. }
            ));
        };
        let codecs = self.decoder.codecs();
        if channel == codec::DECLARATIONS || codecs.binding(origin, channel).is_err() {
            return true;
        }
        let place = match direction {
            Direction::In => codecs.plane(origin, channel, payload),
            Direction::Out => codecs.sent_plane(origin, channel, payload),
        };
        match place {
            Ok(place) => self.plane.includes(place),
            Err(_) => true,
        }
    }

    /// Decode one receipt in sequence. `prepared` says a book lane decoded the frame already;
    /// `predecoded` is the decode a pool made of a frame that reads alone.
    pub fn take(
        &mut self,
        env: &Envelope,
        prepared: bool,
        predecoded: Option<codec::Predecoded>,
    ) -> Sessioned {
        let cut = env.seq.0;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        self.decoder.receipt_context(self.run, cut, stamp);
        let own = match &env.record {
            Record::Frame { origin, channel, .. } => {
                self.decoder.codecs().capture_record(origin, channel)
            }
            Record::Began { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. }
            | Record::Stopped { .. } => None,
        };
        let mut made = Sessioned {
            plane: self.plane,
            seq: cut,
            own,
            began: None,
            outbound: Vec::new(),
            read: None,
            keeper: (None, Vec::new()),
            stated: Ok((None, false)),
        };
        match &env.record {
            Record::Began {
                run_id,
                binary_sha256,
                ..
            } => {
                self.run = Some((cut, *run_id));
                self.closed_streams.clear();
                self.decoder = self.fresh();
                if let Err(error) = self.decoder.began(binary_sha256) {
                    made.began = Some(error);
                }
            }
            Record::Stopped { .. } => {
                self.run = None;
                self.decoder = self.fresh();
            }
            Record::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
                payload,
            } => {
                // A frame this session does not read ([`Self::reads`]) is neither stated nor
                // decoded, and its step only advances the cut.
                if !self.reads(env) {
                    made.keeper = self.decoder.keeper_deliveries();
                    return made;
                }
                if *direction == Direction::In {
                    made.stated = self.decoder.statement(origin, channel, *kind, payload);
                }
                let closed = self
                    .closed_streams
                    .get(origin)
                    .is_some_and(|ids| ids.contains(stream_id));
                let unread = matches!(
                    own,
                    Some(
                        CaptureRecord::OrderTransport
                            | CaptureRecord::OrderVerifier
                            | CaptureRecord::OrderEntryReceipt
                            | CaptureRecord::CustodyPinListing
                            | CaptureRecord::CatalogRestatement
                            | CaptureRecord::RuntimeLatency
                            | CaptureRecord::KeeperDesignation
                            | CaptureRecord::SessionEnvironment
                    )
                );
                if closed
                    || (*direction == Direction::Out
                        && matches!(
                            own,
                            Some(CaptureRecord::OrderTransport | CaptureRecord::OrderVerifier)
                        ))
                {
                    // The fold refuses a receipt after its stream's closure, and reads an order
                    // transport or verifier record itself; no reader is asked.
                } else if *direction == Direction::Out {
                    made.outbound =
                        self.decoder
                            .observe_outbound(origin, channel, *stream_id, payload);
                } else if own == Some(CaptureRecord::StreamClosed) {
                    if let Ok((native_origin, closed_sid)) = decode_capture_stream_closed(payload)
                    {
                        self.decoder.close_stream(closed_sid);
                        self.closed_streams
                            .entry(native_origin)
                            .or_default()
                            .insert(closed_sid);
                    }
                } else if unread || prepared {
                    // Capture's own records are read by the fold, and a book lane read this one.
                } else {
                    let decoded = self
                        .decoder
                        .decode_receipt_with(origin, channel, account, *stream_id, payload, predecoded)
                        .and_then(|(decoded, print)| {
                            self.decoder
                                .delivery(origin, channel, *stream_id, payload, &decoded)
                                .map(|delivery| (decoded, delivery, print))
                        });
                    made.read = Some(match decoded {
                        Ok((mut events, delivery, print)) => {
                            self.decoder.retain_subscribed(*stream_id, &mut events);
                            let elide_declarations = !self.custody_only
                                && events.iter().any(|ev| {
                                    matches!(
                                        ev,
                                        Event::ListingDeclared { .. } | Event::AgreementTerms { .. }
                                    )
                                })
                                && matches!(
                                    self.decoder.codecs().plane(origin, channel, payload),
                                    Ok(place) if !place.has(codec::Plane::Custody)
                                );
                            SessionRead {
                                decoded: Ok((events, delivery, print)),
                                reportable: self.decoder.take_reportable(),
                                retired: self.decoder.take_retired_subscription(),
                                elide_declarations,
                            }
                        }
                        Err(error) => SessionRead {
                            decoded: Err(error),
                            reportable: None,
                            retired: None,
                            elide_declarations: false,
                        },
                    });
                }
            }
            Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. } => {}
        }
        made.keeper = self.decoder.keeper_deliveries();
        made
    }
}

/// The single venue-agnostic fold composing `tape` → `codec::SessionDecoder` → `view::View` + `Count`.
pub struct Fold {
    folded: Folded,
    count: Count,
    // Decodes each receipt in sequence when this fold makes its own readings; a fold whose
    // readings come from a session stage ahead of it holds none ([`Fold::take_session`]).
    session: Session,
    // A delivery gap can be repaired on its socket. A disconnected socket
    // cannot publish again, even if a prepared snapshot arrives late.
    closed_streams: std::collections::BTreeMap<String, std::collections::BTreeSet<u64>>,
    run:Option<(u64,u64)>,
    history: crate::history::HistoryCompiler,
    blob_store: Option<BlobStore>,
    // Public reading is a derived projection on its own full-prefix lane.
    // Never make the source fold wait for text extraction or indexing.
    publications:bool,
    // The calls made into `view` while taking the current receipt.
    ops: Vec<Op>,
    // Whether `session` was handed to a stage ([`Fold::take_session`]): this fold's own is then
    // empty, and its carried state must take the stage's ([`Fold::carried_with`]).
    session_elsewhere: bool,
    // The lane that holds this fold's market, when one does ([`Fold::hand_market_to_lane`]): the
    // fold then applies ledger halves alone and borrows the lane's market to read it.
    lane: Option<std::sync::Arc<crate::lane::MarketLane>>,
}

impl Default for Fold {
    fn default() -> Self {
        Self::new()
    }
}

fn map_dispatch_status(status: DispatchStatus) -> DispatchOutcome {
    match status {
        DispatchStatus::PreSendRefused => DispatchOutcome::PreSendRefused,
        DispatchStatus::Accepted => DispatchOutcome::Accepted,
        DispatchStatus::VenueRejected => DispatchOutcome::VenueRejected,
        DispatchStatus::WireUncertain => DispatchOutcome::WireUncertain,
    }
}

fn advance(view: &mut View, ops: &mut Vec<Op>, cut: u64, stamp: Stamp) {
    view.advance(cut, stamp);
    ops.push(Op::Advance);
}

/// An order can precede the declaration, the adopted listing pin, or the
/// schedule that prices it. Its live exchange record blocks funding
/// until the same bounds as a new admission give it a reserve.
fn held_orders(folded: &Folded, stamp: Stamp) -> Result<Vec<Event>, DecodeError> {
    let view = &folded.view;
    let mut held = Vec::new();
    for (ledger, order) in view.unreserved_orders() {
        if view.custody_start(&ledger.origin).is_none() {
            continue;
        }
        if let Some(event) = price_held_order(folded, ledger, order, stamp)? {
            held.push(event);
        }
    }
    Ok(held)
}

fn price_held_order(
    folded: &Folded,
    ledger: &view::AccountLedger,
    order: &view::OrderRecord,
    stamp: Stamp,
) -> Result<Option<Event>, DecodeError> {
    let view = &folded.view;
    let (origin, account, asset) = (&ledger.origin, &ledger.account, &ledger.asset);
    let order_id = &order.order_id;
    let client_key = view::held_order_client_key(order_id, &order.client_order_id);
    let key = (origin.clone(), account.clone(), client_key.clone());
    if view.open_reserves().contains_key(&key)
        || view.submission_cut(&key).is_some()
        || view.capital_release(&key).is_some()
    {
        return Ok(None);
    }
    let refuse = |reason: &str| {
        DecodeError::new(
            origin,
            "custody/held-order",
            format!("open order {order_id} in custody cannot be priced: {reason}"),
        )
    };
    let filled = match (&order.filled, &order.stated_filled_lower_bound) {
        (Some(filled), _) => filled.clone(),
        (None, Some((lower, _))) => lower.clone(),
        (None, None) => exact::num::Q::zero(),
    };
    let remaining = order.qty.sub(&filled);
    if !remaining.is_positive() {
        return Ok(None);
    }
    let listing_code = std::str::from_utf8(order.listing.id().code())
        .map_err(|_| refuse("listing code is not UTF-8"))?;
    let at = utc_from_wall_ns(stamp.wall_ns);
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    if view.resolve_venue_terms(origin, account, listing_code, None, &tags, &at)
        .and_then(|terms| terms.require_fees(false, false))
        .is_err()
    {
        return Ok(None);
    }
    let intent = codec::order_wire::OutboundOrderIntent {
        origin: origin.clone(),
        account: account.clone(),
        client_order_id: client_key.clone(),
        listing_code: listing_code.to_owned(),
        intent: order.intent,
        qty: remaining,
        limit_price: order.limit.clone(),
        worst_debit: exact::num::Q::zero(),
        worst_loss: exact::num::Q::zero(),
        time_in_force: codec::order_wire::TimeInForce::GoodTillCanceled,
        post_only: false,
        deadline_monotonic_ns: 0,
    };
    let bytes = codec::order_wire::encode_order_submission(view, &intent, &at)
        .map_err(|reason| refuse(&reason))?;
    let wire: serde_json::Value =
        serde_json::from_slice(&bytes).map_err(|_| refuse("its wire is not JSON"))?;
    let (Some(method), Some(target)) = (wire["method"].as_str(), wire["target"].as_str())
    else {
        return Err(refuse("its wire names no method and target"));
    };
    let (worst_debit, worst_loss) = codec::order_wire::recompute_wire_order_bounds_at(
        Some(folded),
        origin,
        account,
        method,
        target,
        wire.get("body"),
        &at,
    )
    .map_err(refuse)?;
    Ok(Some(Event::AccountEvidence {
        origin: origin.clone(),
        account: account.clone(),
        asset: asset.clone(),
        fact: view::AccountFact::HeldOrder {
            client_order_id: client_key,
            order_id: order_id.clone(),
            order_intent: order.intent,
            listing: order.listing.clone(),
            qty: order.qty.clone(),
            adopted_filled: filled,
            limit: order.limit.clone(),
            worst_debit,
            worst_loss,
        },
    }))
}

/// Run `read` on the fold's state with its market as it stood before `through`: the lane's,
/// borrowed once it holds every step before `through`, where a lane holds it.
fn with_market<R>(
    folded: &mut Folded,
    lane: Option<&crate::lane::MarketLane>,
    through: u64,
    read: impl FnOnce(&Folded) -> R,
) -> R {
    match lane {
        Some(lane) => lane.lend(through, folded, read),
        None => read(folded),
    }
}

fn apply(folded: &mut Folded, ops: &mut Vec<Op>, cut: u64, stamp: Stamp, event: &Event) {
    folded.apply(cut, stamp, event);
    ops.push(Op::Apply {
        event: event.clone(),
        sequenced: false,
        sending_wall_ns: None,
    });
}

#[allow(clippy::too_many_arguments)]
fn retire_subscription(
    folded: &mut Folded,
    ops: &mut Vec<Op>,
    cut: u64,
    stamp: Stamp,
    origin: &str,
    stream_id: u64,
    listing: &Agreement,
    extent: exact::schema::BookExtent,
) {
    let op = Op::RetireSubscription {
        origin: origin.to_owned(),
        stream_id,
        listing: listing.clone(),
        extent,
    };
    folded.apply_op(cut, stamp, &op);
    ops.push(op);
}

fn retire_stream_books(folded: &mut Folded, ops: &mut Vec<Op>, cut: u64, stamp: Stamp, origin: &str, stream_id: u64) {
    let op = Op::RetireStreamBooks {
        origin: origin.to_owned(),
        stream_id,
    };
    folded.apply_op(cut, stamp, &op);
    ops.push(op);
}

/// Whether this is the header of a governing source whose body is in the blob store and not in
/// the frame.
fn is_source_header(event: &Event) -> bool {
    matches!(
        event,
        Event::SourceServed {
            body: None,
            body_len: Some(_),
            ..
        }
    )
}

/// The form a transition carries for a source the fold read from the blob store: the header
/// as it stood after that read, without the bytes. `body_stored` says whether the read
/// succeeded, so whoever applies the transition reads the same blob by the same digest exactly
/// when the fold did, and applies the bare header exactly when the fold had to.
fn source_header(read: &Event) -> Event {
    let mut header = read.clone();
    if let Event::SourceServed { body, .. } = &mut header {
        *body = None;
    }
    header
}

/// Apply one op of a transition as the fold that recorded it did, reading from `store` the
/// body of a source the transition carries as a header.
/// Return the hydrated event for the outcome consumer. Ordinary ops return
/// only the empty pointer, so advancing a replica never copies a market event.
pub(crate) fn apply_recorded(
    folded: &mut Folded,
    cut: u64,
    stamp: Stamp,
    op: &Op,
    store: Option<&BlobStore>,
) -> Result<Option<Box<Event>>, String> {
    if let Op::Apply {
        event,
        sequenced,
        sending_wall_ns,
    } = op
    {
        if matches!(
            event,
            Event::SourceServed {
                body: None,
                body_len: Some(_),
                body_stored: true,
                ..
            }
        ) {
            let mut whole = Box::new(event.clone());
            hydrate_source(&mut whole, store)?;
            folded.apply_delivery(cut, stamp, &whole, *sequenced, *sending_wall_ns);
            return Ok(Some(whole));
        }
    }
    folded.apply_op(cut, stamp, op);
    Ok(None)
}

/// Compact headers promise a body of a particular length. Keep the observed revision even
/// when that body cannot be obtained, but never let a storage assertion stand in for its bytes.
fn hydrate_source(event: &mut Event, store: Option<&BlobStore>) -> Result<(), String> {
    let Event::SourceServed {
        digest,
        body,
        body_len,
        body_stored,
        ..
    } = event
    else {
        return Ok(());
    };
    if body.is_some() || body_len.is_none() {
        return Ok(());
    }
    *body_stored = false;
    let expected_len = body_len.expect("compact header has a declared length");
    let bytes = digest.bytes();
    let mut address = [0u8; 32];
    address.copy_from_slice(bytes);
    let unavailable = |reason: &str| {
        format!(
            "governing body unavailable: sha256={} expected_bytes={expected_len} reason={reason}",
            tape::blob::digest_hex(&address)
        )
    };
    let store = store.ok_or_else(|| unavailable("archive_not_attached"))?;
    let verified = store.get_verified(&address).map_err(|error| {
        let reason = if error.kind() == std::io::ErrorKind::NotFound {
            "missing".to_owned()
        } else if error.kind() == std::io::ErrorKind::InvalidData {
            "digest_mismatch".to_owned()
        } else {
            format!("io_{:?}", error.kind())
        };
        unavailable(&reason)
    })?;
    if u64::try_from(verified.len()).map_err(|_| unavailable("length_overflow"))? != expected_len {
        return Err(unavailable("length_mismatch"));
    }
    *body = Some(verified);
    *body_stored = true;
    Ok(())
}

/// The whole set a complete walk of `channel` states the venue's whole set of, where the
/// endpoint's declaration says so (`states_whole_set`).
fn whole_set_of(
    view: &View,
    origin: &str,
    channel: &str,
    stamp: Stamp,
) -> Result<Option<String>, DecodeError> {
    let at = utc_from_wall_ns(stamp.wall_ns);
    let Some(manifest) = view.feed_manifest(origin, &at) else {
        return Ok(None);
    };
    let mut sets = manifest
        .rest_endpoints
        .iter()
        .filter(|endpoint| endpoint.channel == channel)
        .filter_map(|endpoint| endpoint.states_whole_set.as_deref());
    let first = sets.next();
    if sets.any(|other| Some(other) != first) {
        return Err(DecodeError::new(
            origin,
            channel,
            "endpoints of one channel state different whole sets",
        ));
    }
    Ok(first.map(str::to_owned))
}

/// The listings a page lists: those it declares.
fn stated_listings(page: &[Event]) -> Vec<Agreement> {
    page.iter()
        .filter_map(|event| {
            if let Event::ListingDeclared { listing, .. } = event {
                Some(listing.clone())
            } else {
                None
            }
        })
        .collect()
}

/// A page of a walk whose endpoint states the venue's whole set of open listings states the
/// listings it lists as members of that endpoint's set (`View::state_open_set`); the walk's last
/// page also completes it, from the walk's first request (`completes`).
fn state_open_set(
    folded: &mut Folded,
    ops: &mut Vec<Op>,
    cut: u64,
    stamp: Stamp,
    endpoint: (String, String, String),
    page: &[Event],
    completes: Option<u64>,
) {
    let (origin, channel, path) = endpoint;
    let op = Op::OpenSet {
        origin,
        channel,
        path,
        stated: stated_listings(page),
        completes,
    };
    folded.apply_op(cut, stamp, &op);
    ops.push(op);
}

/// A page of a walk whose endpoint states the venue's whole set of open listings lists again
/// each listing a complete walk of the endpoint closed by its absence (`View::open_set_relisted`):
/// it is among the venue's open listings there once more, which is stated as a lifecycle of its
/// own. An offset walk can miss a listing when one ahead of it leaves the list mid-walk, so a
/// close by absence stands only until the endpoint lists the listing again.
fn relisted(view: &View, endpoint: &(String, String, String), page: &[Event]) -> Vec<Event> {
    let (origin, channel, path) = endpoint;
    // A listing can appear alongside an explicit halt, settlement or determination.
    // Membership alone cannot override a fact carried by the same page.
    let mut explicit = std::collections::BTreeSet::new();
    for event in page {
        if let Event::LifecycleSignal { target: listing, .. }
        | Event::Determination { listing, .. }
        | Event::SettlementFinalized { listing } = event
        {
            explicit.insert(view::scoped_key(listing.id()));
        }
    }
    view.open_set_relisted(endpoint, &stated_listings(page))
        .into_iter()
        .filter(|listing| !explicit.contains(&view::scoped_key(listing.id())))
        .map(|listing| Event::LifecycleSignal {
            origin: origin.clone(),
            target: listing,
            kind: LifecycleKind::Activated,
            detail: format!(
                "listed again by a walk of {channel} {path}, which states the venue's whole set of open listings there"
            ),
            effective_at: None,
        })
        .collect()
}

/// What a completed walk of a venue's whole set closes. For "open rfq": every RFQ of `origin` the
/// state holds open whose record was received before the walk's first request (`start`) and that
/// the walk's last page does not list. Each earlier page restated the RFQs it listed at its own
/// cut, after `start`, and an RFQ created during the walk was received after it, so both stay.
/// For "open listing", the same of the walked endpoint's own set (`path`), whose members its
/// pages state: each one it omits has left the venue's open listings there, which is stated as a
/// lifecycle of its own. A set the state holds no collection for is refused.
fn close_absent(
    folded: &Folded,
    origin: &str,
    channel: &str,
    path: &str,
    set: &str,
    start: u64,
    last_page: &[Event],
) -> Result<Vec<Event>, DecodeError> {
    match set {
        OPEN_LISTING => Ok(folded
            .view
            .open_set_omitted(
                &(origin.to_owned(), channel.to_owned(), path.to_owned()),
                start,
                &stated_listings(last_page),
            )
            .into_iter()
            .map(|listing| Event::LifecycleSignal {
                origin: origin.to_owned(),
                target: listing,
                kind: LifecycleKind::Closed,
                detail: format!(
                    "absent from a complete walk of {channel} {path}, which states the venue's whole set of open listings there"
                ),
                effective_at: None,
            })
            .collect()),
        "open rfq" => {
            let listed: std::collections::BTreeSet<&str> = last_page
                .iter()
                .filter_map(|event| {
                    if let Event::RfqSignal { origin: from, rfq_id, action: RfqAction::Created, .. } =
                        event
                    {
                        (from == origin).then_some(rfq_id.as_str())
                    } else {
                        None
                    }
                })
                .collect();
            Ok(folded
                .view
                .open_rfqs()
                .values()
                .filter(|open| {
                    open.origin == origin && open.last_seen_cut < start && !listed.contains(open.rfq_id.as_str())
                })
                .map(|open| Event::RfqSignal {
                    origin: open.origin.clone(),
                    listing: open.listing.clone(),
                    rfq_id: open.rfq_id.clone(),
                    action: RfqAction::Deleted,
                    side: None,
                    qty: None,
                    price: None,
                    details: None,
                })
                .collect())
        }
        // Every order of the origin's accounts the venue had not stated terminal: one received
        // before the walk began that no page restated is no longer open at the venue. Its final
        // fill count comes from the venue's fills or a later order statement, as for any order.
        "open order" => {
            let listed: std::collections::BTreeSet<&str> = last_page
                .iter()
                .filter_map(|event| {
                    if let Event::OrderState { origin: from, order_id, .. } = event {
                        (from == origin).then_some(order_id.as_str())
                    } else {
                        None
                    }
                })
                .collect();
            let mut closed = Vec::new();
            for ledger in folded.view.accounts().values().filter(|ledger| ledger.origin == origin) {
                for (order_id, order) in &ledger.orders {
                    if order.terminal || order.cut >= start || listed.contains(order_id.as_str()) {
                        continue;
                    }
                    closed.push(Event::OrderState {
                        origin: ledger.origin.clone(),
                        account: ledger.account.clone(),
                        asset: ledger.asset.clone(),
                        listing: order.listing.clone(),
                        order_id: order_id.clone(),
                        client_order_id: order.client_order_id.clone(),
                        side: order.side,
                        intent: order.intent,
                        limit: order.limit.clone(),
                        qty: order.qty.clone(),
                        filled: None,
                        terminal: true,
                        status: "absent from the venue's open orders".to_owned(),
                    });
                }
            }
            Ok(closed)
        }
        other => Err(DecodeError::new(
            origin,
            channel,
            format!("a complete walk states the whole set of {other:?}, which the state holds no collection for"),
        )),
    }
}

impl Fold {
    pub fn new() -> Self {
        Self {
            folded: Folded::default(),
            count: Count::default(),
            session: Session::default(),
            closed_streams: Default::default(),
            run:None,
            history: crate::history::HistoryCompiler::default(),
            blob_store: None,
            publications:false,
            ops: Vec::new(),
            session_elsewhere: false,
            lane: None,
        }
    }

    /// Plane 1 Custody fold: keeps only authority, clocks, venue terms, governing sources,
    /// accounts, orders, positions, fills, cash, evidence, and pinned listings + parent chains;
    /// drops public books and unpinned catalog listings in O(1).
    pub fn custody() -> Self {
        Self {
            folded: Folded::custody(),
            session: Session { custody_only: true, ..Session::default() },
            ..Self::new()
        }
    }

    /// A fold of standalone frames read under the build's checked-in declarations
    /// ([`codec::declared`]). A tape's own declarations add to them as they arrive.
    pub fn declared() -> Result<Self, DecodeError> {
        Ok(Self::new().with_codecs(codec::declared()?))
    }

    /// A Plane 1 Custody fold seeded with the build's checked-in declarations.
    pub fn declared_custody() -> Result<Self, DecodeError> {
        Ok(Self::custody().with_codecs(codec::declared()?))
    }

    /// A fold of one plane of the desk (codec's declared planes): the custody fold the order
    /// boundary reads, or the catalog service's. It reads only the frames the declarations place
    /// on `plane`, and every other receipt only advances its cut, so its steps keep the tape's
    /// sequence numbers.
    pub fn for_plane(mut self, plane: codec::Plane) -> Self {
        self.select_plane(SessionPlane::of(plane));
        self
    }

    // Cold replay before the first checkpoint starts with the publisher's retention
    // rule too. A carried session has no View from which to recover this setting.
    fn select_plane(&mut self, plane: SessionPlane) {
        self.session.plane = plane;
        if plane == SessionPlane::Catalog {
            self.folded.view.follow_catalog();
        }
        self.restore_market_mode();
    }

    /// The one plane this fold reads, where it reads one ([`Self::for_plane`]): `None` for a fold
    /// of every receipt or of the exact state's two planes together.
    pub fn plane(&self) -> Option<codec::Plane> {
        match self.session.plane {
            SessionPlane::Custody => Some(codec::Plane::Custody),
            SessionPlane::Market => Some(codec::Plane::Market),
            SessionPlane::Catalog => Some(codec::Plane::Catalog),
            SessionPlane::Every | SessionPlane::Exact => None,
        }
    }

    /// Whether this session retains every plane, including the market half of mixed frames.
    pub fn full_observations(&self) -> bool {
        self.session.plane == SessionPlane::Every && !self.folded.view.is_custody_only()
    }

    /// Whether this fold reads `env` ([`Session::reads`]). A fold whose session a stage holds
    /// ([`Self::take_session`]) reads by the stage's session.
    pub fn reads(&self, env: &Envelope) -> bool {
        self.session.reads(env)
    }

    /// Read every run under these bindings, plus what each run declares.
    pub fn with_codecs(mut self, codecs: std::sync::Arc<Codecs>) -> Self {
        // Reader bindings stated for frames that carry no recorded declaration of their own
        // (standalone fixtures); every run starts from them.
        self.session.decoder = SessionDecoder::with_codecs(codecs.clone());
        self.session.standing = Some(codecs);
        self
    }

    /// Hand this fold's session to a stage that decodes ahead of it: the fold then takes each
    /// receipt with the stage's reading ([`Self::take_sessioned`]). The session is the one this
    /// fold has decoded every receipt so far with, so the stage carries on from the next one.
    pub fn take_session(&mut self) -> Session {
        self.session_elsewhere = true;
        let session = std::mem::take(&mut self.session);
        self.session.plane = session.plane;
        self.session.custody_only = session.custody_only;
        session
    }

    /// The reader bindings in force for the run being folded: those the fold started with and
    /// every declaration the run has recorded since. A reader of a tape asks
    /// `Codecs::broadcast` through them, so a frame is judged by its own run's declarations.
    pub fn codecs(&self) -> &std::sync::Arc<Codecs> {
        self.session.codecs()
    }

    /// Only an independent reader that starts at the original prefix may
    /// request derived observations. Both lanes retain identical raw evidence.
    pub fn subscribe_publications(&mut self)->Result<(),String>{
        if self.count.records!=0||self.folded.view.cut_u64()!=0{return Err("publications require the original prefix".into());}
        self.publications=true;
        Ok(())
    }

    /// Construct a fold that verifies and retains each named governing body at its recorded cut.
    /// Storage paths do not enter the source identity or the reconstructed economic state.
    pub fn with_blob_store(blob_store: BlobStore) -> Self {
        let mut fold = Self::new();
        fold.blob_store = Some(blob_store);
        fold
    }

    /// The exact fold as capture's is once the market's frames leave it ([`crate::split`]): its
    /// market is held elsewhere ([`view::Market::apart`], the cells), so no op writes a market here
    /// and a read that needs a book reads the book's cell. A replay that must admit as capture's
    /// boundary admitted (the auditor's) folds this way.
    pub fn exact_with_blob_store(blob_store: BlobStore) -> Self {
        Self::with_blob_store(blob_store).exact()
    }

    /// Read custody and catalog receipts, leaving market data to the cells.
    pub fn exact(mut self) -> Self {
        self.select_plane(SessionPlane::Exact);
        self
    }

    /// Construct a Plane 1 Custody fold that verifies and retains each named governing body at its
    /// recorded cut while dropping public books and unpinned catalog listings in O(1).
    pub fn custody_with_blob_store(blob_store: BlobStore) -> Self {
        let mut fold = Self::custody();
        fold.blob_store = Some(blob_store);
        fold
    }

    /// Attach or replace the content-addressed [`BlobStore`] checked on governing headers.
    pub fn set_blob_store(&mut self, blob_store: BlobStore) {
        self.blob_store = Some(blob_store);
    }

    /// Hand this fold's market to a lane that applies the market halves of the steps published
    /// from the receipt `next` on ([`crate::lane::MarketLane`]). The fold then applies each op's
    /// ledger half alone, and every read of its state that needs the market borrows the lane's,
    /// once the lane holds every step before the read's cut.
    ///
    /// The market itself is the cells' ([`crate::split`]): no step carries a market op, so the lane
    /// holds a market held elsewhere ([`view::Market::apart`]) and writes only the marks the ledger
    /// states (an origin's halt, a listing's end). A read that needs the market (the order
    /// boundary's taking-order depth) finds it apart and reads the book's cell.
    pub fn hand_market_to_lane(&mut self, next: u64) -> std::sync::Arc<crate::lane::MarketLane> {
        self.folded.market = view::Market::apart();
        let lane = std::sync::Arc::new(crate::lane::MarketLane::new(view::Market::apart(), &self.folded.view, next));
        self.lane = Some(std::sync::Arc::clone(&lane));
        lane
    }

    /// Take the market back from its lane: the fold applies both halves of each op again.
    pub fn take_market_back(&mut self) {
        if let Some(lane) = self.lane.take() {
            self.folded.market = lane.take_market();
        }
    }

    /// The ledger view and the market this fold holds.
    pub fn folded(&self) -> &Folded {
        &self.folded
    }

    pub fn market(&self) -> &view::Market {
        &self.folded.market
    }

    /// Latest complete custody-history prefix. An interrupted acquisition cannot
    /// extend it, even if its newest pages arrived after all the successful ones.
    pub fn history_prefix(&self, origin: &str) -> Option<u64> {
        self.folded.view.history_prefix(origin, |account, stream| {
            self.history.through(origin, account, stream)
        })
    }

    /// The custody publisher commits coverage in the receipt that established
    /// it. A later projection can cite that exact step even after another walk.
    fn issue_coverage(&mut self, cut: u64, stamp: Stamp) {
        let mut changed = std::collections::BTreeSet::new();
        for op in &self.ops {
            if let Op::HistoryRevision { stream, .. } = op {
                changed.insert(&stream.0);
            } else if let Op::KeeperDelivery(delivery) = op {
                changed.insert(&delivery.origin);
            } else if let Op::Apply { event: Event::PositionEvidence {
                origin, fact: view::PositionFact::Inventory { .. }, ..
            }, .. } = op {
                changed.insert(origin);
            }
        }
        let mut issued = Vec::new();
        for origin in changed {
            if let Some(through) = self.history_prefix(origin) {
                issued.push(Op::HistoryCoverage {
                    origin: origin.clone(), through, pins: self.view().retention_digest(origin),
                });
            }
        }
        for op in issued {
            self.folded.apply_op(cut, stamp, &op);
            self.ops.push(op);
        }
    }

    pub fn view(&self) -> &View {
        &self.folded.view
    }

    /// The state this fold carries from one receipt to the next, appended to `out` in
    /// [`view::encoding`]'s form: its ledger view and market ([`Folded`]), then [`Self::carried`]. [`Self::resume`] continues
    /// from those bytes as this fold would: it makes the same transition from every later
    /// receipt.
    ///
    /// Two things a fold holds are not state. The blob store is where governing bodies are read
    /// from, not anything read, and the caller of [`Self::resume`] attaches it again. The calls
    /// of the receipt being taken are made and handed out within that receipt, so between
    /// receipts there are none.
    pub fn snapshot(&self, out: &mut Vec<u8>) -> Result<(), SessionElsewhere> {
        Encoded::encode(&self.folded, out);
        self.carried(out)
    }

    /// Everything [`Self::snapshot`] holds but the ledger view and market, appended to `out`: the count, the
    /// session (its decoder, run, closed streams and standing bindings), the fold's own closed
    /// streams and run, the history compiler and the publications mode. A follower holds a view
    /// equal to this fold's at the same cut, so it can write the snapshot from its own view and
    /// these bytes ([`crate::bus::snapshot_of`]). They are small beside the view: about a
    /// megabyte at the operating tape's 11.4-millionth receipt, where the view is 1.7 GB.
    ///
    /// Refused when the session was handed to a stage ([`Self::take_session`]): this fold's
    /// own is then empty, and the stage's, as of the same cut, goes in ([`Self::carried_with`]).
    pub fn carried(&self, out: &mut Vec<u8>) -> Result<(), SessionElsewhere> {
        if self.session_elsewhere {
            return Err(SessionElsewhere::HeldByStage);
        }
        let mut session = Vec::new();
        Encoded::encode(&self.session, &mut session);
        self.carried_around(&session, out);
        Ok(())
    }

    /// [`Self::carried`] for a fold whose session a stage holds: `session` is that stage's
    /// [`Session`], encoded when it handed over its reading of this fold's last receipt, so both
    /// are as of the same cut. Refused for a fold that holds its own session.
    pub fn carried_with(&self, session: &[u8], out: &mut Vec<u8>) -> Result<(), SessionElsewhere> {
        if !self.session_elsewhere {
            return Err(SessionElsewhere::HeldByFold);
        }
        self.carried_around(session, out);
        Ok(())
    }

    fn carried_around(&self, session: &[u8], out: &mut Vec<u8>) {
        let Fold {
            folded: _,
            count,
            session: _,
            closed_streams,
            run,
            history,
            blob_store: _,
            publications,
            ops: _,
            session_elsewhere: _,
            lane: _,
        } = self;
        Encoded::encode(count, out);
        out.extend_from_slice(session);
        Encoded::encode(closed_streams, out);
        Encoded::encode(run, out);
        Encoded::encode(history, out);
        Encoded::encode(publications, out);
    }

    /// The form of what [`Self::snapshot`] writes, in its order: the view and market, then what
    /// [`Self::carried`] writes ([`view::encoding::Encoded::form`]).
    pub(crate) fn snapshot_form(form: &mut view::encoding::Form) {
        use view::encoding::field;
        form.record(
            "intake::fold::Fold::snapshot",
            vec![
                ("folded", field(|fold: Fold| fold.folded)),
                ("count", field(|fold: Fold| fold.count)),
                ("session", field(|fold: Fold| fold.session)),
                ("closed_streams", field(|fold: Fold| fold.closed_streams)),
                ("run", field(|fold: Fold| fold.run)),
                ("history", field(|fold: Fold| fold.history)),
                ("publications", field(|fold: Fold| fold.publications)),
            ],
        );
    }

    /// The fold a [`Self::snapshot`] states, reading governing bodies from `blob_store`. Bytes
    /// that are not a snapshot's whole form, or have anything after it, are refused.
    pub fn resume(bytes: &[u8], blob_store: Option<BlobStore>) -> Result<Self, Malformed> {
        let mut input = Input::new(bytes);
        let fold = Self::resume_from(&mut input, blob_store)?;
        if input.is_empty() {
            Ok(fold)
        } else {
            view::encoding::malformed("bytes after the fold")
        }
    }

    /// A resumed fold holds its own session; a capture that decodes on a stage takes it from
    /// the fold again ([`Self::take_session`]), as from a fold that began at the tape's start.
    pub(crate) fn resume_from(input: &mut Input<'_>, blob_store: Option<BlobStore>) -> Result<Self, Malformed> {
        let mut fold = Fold {
            folded: Encoded::decode(input)?,
            count: Encoded::decode(input)?,
            session: Encoded::decode(input)?,
            closed_streams: Encoded::decode(input)?,
            run: Encoded::decode(input)?,
            history: Encoded::decode(input)?,
            blob_store,
            publications: Encoded::decode(input)?,
            ops: Vec::new(),
            session_elsewhere: false,
            lane: None,
        };
        if fold.session.custody_only != fold.folded.view.is_custody_only() {
            return view::encoding::malformed("snapshot ledger and session disagree on custody retention");
        }
        fold.restore_market_mode();
        Ok(fold)
    }

    /// Start from zero under the same retention and reader settings as a carried
    /// checkpoint. Its dynamic bindings, history and counters belong to the later cut.
    pub(crate) fn start_from_carried(bytes: &[u8], blobs: Option<BlobStore>) -> Result<Self, Malformed> {
        let mut input = Input::new(bytes);
        Count::decode(&mut input)?;
        let session = Session::decode(&mut input)?;
        let mut fold = if session.custody_only { Self::custody() } else { Self::new() };
        fold.blob_store = blobs;
        fold.select_plane(session.plane);
        fold.session.standing = session.standing;
        fold.session.decoder = fold.session.fresh();
        Ok(fold)
    }

    // Market::apart is a property of the session holding the market. The market's own
    // encoding contains only its data, so both forms of restart must restore that mode.
    fn restore_market_mode(&mut self) {
        if self.session.plane.holds_market_apart() || self.folded.view.is_custody_only() {
            self.folded.market = view::Market::apart();
        }
    }

    /// Take the carried state [`Self::carried`] wrote into this fold: everything but the ledger
    /// view and market, which must already stand at the receipt the carried state was written
    /// at. A restart from a carried checkpoint does this once the stored records through that
    /// receipt are applied ([`crate::ops::restore`]). The fold then holds its own session, as a
    /// resumed fold does. Bytes that are not the carried state's whole form are refused, and the
    /// fold is left as it was.
    pub(crate) fn resume_carried(&mut self, bytes: &[u8]) -> Result<(), Malformed> {
        let mut input = Input::new(bytes);
        let count = Encoded::decode(&mut input)?;
        let session = Session::decode(&mut input)?;
        if session.custody_only != self.folded.view.is_custody_only() {
            return view::encoding::malformed("carried session disagrees with ledger custody retention");
        }
        let closed_streams = Encoded::decode(&mut input)?;
        let run = Encoded::decode(&mut input)?;
        let history = Encoded::decode(&mut input)?;
        let publications = Encoded::decode(&mut input)?;
        if !input.is_empty() {
            return view::encoding::malformed("bytes after the carried state");
        }
        self.count = count;
        self.session = session;
        self.restore_market_mode();
        self.closed_streams = closed_streams;
        self.run = run;
        self.history = history;
        self.publications = publications;
        self.session_elsewhere = false;
        Ok(())
    }

    pub fn folded_mut(&mut self) -> &mut Folded {
        &mut self.folded
    }

    pub(crate) fn count_mut(&mut self) -> &mut Count {
        &mut self.count
    }

    /// End the history compiler's session, as a run's start or stop does: a restart from a store
    /// applies each stored `Began` and `Stopped` this way ([`crate::ops::restore`]).
    pub(crate) fn end_history_session(&mut self) {
        self.history.end_session();
    }

    pub fn count(&self) -> &Count {
        &self.count
    }

    /// Load declarative venue term records from raw JSON bytes directly into `self.folded.view`.
    /// The declaration's reader bindings join this fold's own ([`Self::declare_readers`]).
    pub fn load_venue_terms_bytes(&mut self, bytes: &[u8]) -> Result<usize, DecodeError> {
        let evs = terms::decode_venue_terms(bytes)?;
        self.declare_readers(bytes)?;
        let n = evs.len();
        let zero_stamp = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in &evs {
            self.folded.apply(0, zero_stamp, ev);
        }
        Ok(n)
    }

    /// Bind the readers one declaration document states for this fold's frames, as if it had
    /// been recorded ahead of them: every later run starts from them too.
    pub fn declare_readers(&mut self, declaration: &[u8]) -> Result<(), DecodeError> {
        let mut stated = Codecs::default();
        stated.declare(declaration)?;
        self.bind_standing(&stated);
        Ok(())
    }

    fn bind_standing(&mut self, stated: &Codecs) {
        let mut standing = match &self.session.standing {
            Some(codecs) => Codecs::clone(codecs),
            None => Codecs::default(),
        };
        standing.extend(stated);
        self.session.decoder.extend_codecs(stated);
        self.session.standing = Some(std::sync::Arc::new(standing));
    }

    /// Load every `*.json` venue term file in `dir` directly into `self.folded.view`, binding the
    /// readers each states.
    pub fn load_venue_terms_dir(&mut self, dir: &Path) -> Result<usize, DecodeError> {
        let stated = Codecs::from_dir(dir)?;
        let mut evs = terms::load_venue_terms_dir(dir)?;
        self.bind_standing(&stated);
        let mut documents = codec::accounting::archived_documents(dir, &evs)?;
        evs.append(&mut documents);
        let n = evs.len();
        let zero_stamp = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in &evs {
            self.folded.apply(0, zero_stamp, ev);
        }
        Ok(n)
    }

    /// Load venue terms from the workspace `rows/sources` directory if located.
    pub fn load_default_venue_terms(&mut self) -> Result<usize, DecodeError> {
        match terms::locate_sources_dir() {
            Some(dir) => self.load_venue_terms_dir(&dir),
            None => Ok(0),
        }
    }

    /// Fold one tape envelope into `self.folded.view` and `self.count`, returning all emitted events.
    /// Fold one envelope through the canonical session decoder and apply every decoded event to
    /// [`View`]. Equivalent to `self.take_projected(env, |_| true)`.
    pub fn take(&mut self, env: &Envelope) -> FoldOutcome {
        self.take_projected(env, |_| true)
    }


    /// Fold one envelope through the exact same canonical session decoder, cut/stamp advancement,
    /// decode-error accounting, and returned `events` vector as [`Self::take`], applying only the
    /// events accepted by `keep` into [`View`] (advancing the cut even when no event is kept).
    pub fn take_projected<F>(&mut self, env: &Envelope, keep: F) -> FoldOutcome
    where
        F: FnMut(&Event) -> bool,
    {
        let sessioned = self.session.take(env, false, None);
        self.transition(env, keep, None, sessioned)
    }

    /// [`Self::take`], with the session's reading of the receipt made ahead of this fold by the
    /// session this fold handed over ([`Self::take_session`]). The transition is the one
    /// [`Self::take`] makes: the reading is what this fold's own session would have made.
    pub fn take_sessioned(&mut self, env: &Envelope, sessioned: Sessioned) -> Result<FoldOutcome, String> {
        if sessioned.seq != env.seq.0 {
            return Err(format!("session read receipt {}, fold is at {}", sessioned.seq, env.seq.0));
        }
        Ok(self.transition(env, |_| true, None, sessioned))
    }

    /// [`Self::take`], with the frame's decode already made off this thread
    /// ([`codec::Predecoded`]). The transition is the one [`Self::take`] makes: the decode is
    /// taken only if it was made through the bindings in force at this receipt.
    pub fn take_predecoded(
        &mut self,
        env: &Envelope,
        predecoded: Option<codec::Predecoded>,
    ) -> FoldOutcome {
        let sessioned = self.session.take(env, false, predecoded);
        self.transition(env, |_| true, None, sessioned)
    }

    /// Consume the worker's immutable receipt, never an independently supplied
    /// envelope. The publication boundary is still the global physical fold.
    pub fn take_prepared(&mut self, prepared: crate::book_lane::Prepared) -> Result<FoldOutcome, String> {
        let (env, decoded) = prepared.into_parts();
        if env.seq.0 != self.folded.view.cut_u64() {
            return Err(format!("prepared cut {}, expected {}", env.seq.0, self.folded.view.cut_u64()));
        }
        let sessioned = self.session.take(&env, decoded.is_some(), None);
        Ok(self.transition(&env, |_| true, decoded, sessioned))
    }

    fn transition<F>(
        &mut self,
        env: &Envelope,
        mut keep: F,
        prepared: Option<Result<view::PreparedBooks, DecodeError>>,
        mut session: Sessioned,
    ) -> FoldOutcome
    where
        F: FnMut(&Event) -> bool,
    {
        // A forecast or walk completion may borrow the market inside this transition.
        // Only the preceding step has reached the lane, even after many skipped frames.
        let market_through = self.folded.view.cut_u64();
        self.ops.clear();
        let mut observations = Vec::new();
        let mut bulletins = Vec::new();
        let mut latency = Vec::new();
        let mut routes = Vec::new();
        let mut requests = Vec::new();
        let mut forecast_receipt = None;
        let mut trade=None;
        let mut reportable=None;
        let cut = env.seq.0;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        self.count.records += 1;
        let mut events = Vec::new();
        let mut decode_error = None;
        // Which of the recorder's own records this is, as the run's declarations bind it.
        let own = session.own;
        match self.history.request(env, own, &self.folded.view) {
            Ok((recorded, witness)) => {
                for event in recorded {
                    if keep(&event) {
                        apply(&mut self.folded, &mut self.ops, cut, stamp, &event);
                    }
                    events.push(event);
                }
                requests.extend(witness);
            }
            Err(error) => decode_error = Some(error),
        }

        match &env.record {
            Record::Began { run_id, .. } => {
                self.run=Some((cut,*run_id));
                self.count.began += 1;
                self.closed_streams.clear();
                self.history.end_session();
                if self.count.began > 1 {
                    self.folded.apply_op(cut, stamp, &Op::RetireSessionBooks);
                    self.ops.push(Op::RetireSessionBooks);
                }
                // Each run reads its frames by its own recorder's bindings, which the session
                // took up at this record.
                if let Some(error) = session.began.take() {
                    decode_error = Some(error);
                }
                advance(&mut self.folded.view, &mut self.ops, cut, stamp);
            }
            Record::Stopped { .. } => {
                self.run=None;
                self.count.stopped += 1;
                self.history.end_session();
                self.folded.apply_op(cut, stamp, &Op::RetireSessionBooks);
                self.ops.push(Op::RetireSessionBooks);
                advance(&mut self.folded.view, &mut self.ops, cut, stamp);
            }
            Record::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
                payload,
            } => {
                let stats = self
                    .count
                    .channels
                    .entry((origin.clone(), channel.clone()))
                    .or_default();
                stats.bytes += u64::try_from(payload.len()).expect("len fits u64");
                match direction {
                    _ if self
                        .closed_streams
                        .get(origin)
                        .is_some_and(|ids| ids.contains(stream_id)) =>
                    {
                        match direction {
                            Direction::In => stats.frames_in += 1,
                            Direction::Out => stats.frames_out += 1,
                        }
                        stats.errors += 1;
                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        decode_error = Some(DecodeError::new(
                            origin,
                            channel,
                            "receipt after stream closure",
                        ));
                    }
                    Direction::In | Direction::Out
                        if matches!(
                            own,
                            Some(CaptureRecord::OrderTransport | CaptureRecord::OrderVerifier)
                        ) =>
                    {
                        match direction {
                            Direction::In => stats.frames_in += 1,
                            Direction::Out => stats.frames_out += 1,
                        }
                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        let valid = if own == Some(CaptureRecord::OrderTransport) {
                            crate::transport::decode(env).map(|receipt| {
                                routes.push(Route::OrderRoundTrip {
                                    origin: receipt.origin,
                                    client_order_id: receipt.client_order_id,
                                    intent_seq: receipt.intent_seq,
                                    write_start_ns: receipt.write_start_monotonic_ns,
                                    write_end_ns: receipt.write_end_monotonic_ns,
                                    flushed: receipt.write_outcome
                                        == crate::transport::WriteOutcome::Flushed,
                                    receive_ns: receipt.response_monotonic_ns,
                                });
                            })
                        } else if *kind == crate::execution::ACTIVATION_KIND {
                            crate::execution::GrantReady::decode_activation(&env.record, cut, self.run).map(|_| ())
                        } else {
                            crate::execution::Verifier::decode(env).map(|_| ())
                        };
                        if let Err(err) = valid {
                            stats.errors += 1;
                            decode_error = Some(DecodeError::new(origin, channel, err));
                        }
                    }
                    Direction::Out => {
                        stats.frames_out += 1;
                        for (listing, extent) in std::mem::take(&mut session.outbound) {
                            retire_subscription(&mut self.folded, &mut self.ops, cut, stamp, origin, *stream_id, &listing, extent);
                        }
                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                    }
                    Direction::In => {
                        stats.frames_in += 1;
                        if own == Some(CaptureRecord::OrderEntryReceipt) {
                            match crate::entry::accept(&mut self.folded, &mut self.ops, env, self.run) {
                                Ok(event) => {
                                    stats.events += 1;
                                    if keep(&event) {
                                        apply(&mut self.folded, &mut self.ops, cut, stamp, &event);
                                    } else {
                                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    }
                                    events.push(event);
                                }
                                Err(reason) => {
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    stats.errors += 1;
                                    decode_error = Some(DecodeError::new(origin, channel, reason));
                                }
                            }
                        } else if own == Some(CaptureRecord::CustodyPinListing) {
                            match crate::pin::accept(&mut self.folded, &mut self.ops, env) {
                                Ok(mut pinned) => {
                                    let compiled =
                                        codec::accounting::compile_pending(&self.folded.view);
                                    for event in &compiled {
                                        if keep(event)
                                            && (!self.folded.view.is_custody_only()
                                                || self.folded.view.keeps_in_custody(event))
                                        {
                                            apply(&mut self.folded, &mut self.ops, cut, stamp, event);
                                        }
                                    }
                                    pinned.extend(compiled);
                                    stats.events +=
                                        u64::try_from(pinned.len()).expect("len fits u64");
                                    events.extend(pinned);
                                }
                                Err(reason) => {
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    stats.errors += 1;
                                    decode_error = Some(DecodeError::new(origin, channel, reason));
                                }
                            }
                        } else if own == Some(CaptureRecord::StreamClosed) {
                            match decode_capture_stream_closed(payload) {
                                Ok((native_origin, closed_sid)) => {
                                    retire_stream_books(&mut self.folded, &mut self.ops, cut, stamp, &native_origin, closed_sid);
                                    self.closed_streams
                                        .entry(native_origin)
                                        .or_default()
                                        .insert(closed_sid);
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                }
                                Err(err) => {
                                    stats.errors += 1;
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    decode_error = Some(err);
                                }
                            }
                        } else if own == Some(CaptureRecord::RuntimeLatency) {
                            advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                            match decode_capture_latency(payload) {
                                Ok((rows, observed)) => {
                                    latency = rows;
                                    routes = observed;
                                }
                                Err(error) => {
                                    stats.errors += 1;
                                    decode_error = Some(error);
                                }
                            }
                        } else if own == Some(CaptureRecord::KeeperDesignation) {
                            match std::str::from_utf8(payload){
                                Ok(o) if !o.is_empty() && !account.is_empty() && *kind==1 && self.run.is_some()=>{
                                    self.folded.view.designate_account(o,account,cut);
                                    self.ops.push(Op::DesignateAccount{origin:o.to_owned(),account:account.clone()});
                                }
                                _=>{stats.errors+=1;decode_error=Some(DecodeError::new(origin,channel,"unbound production account selection"));}
                            }
                            advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        } else if own == Some(CaptureRecord::CatalogRestatement) {
                            // The venue's own lifecycle event, as the socket's frame stated it.
                            let lifecycle = restatement(*stream_id, account, *kind, payload, cut);
                            match lifecycle {
                                Ok(stated) => {
                                    stats.events += 1;
                                    if keep(&stated.event)
                                        && (!self.folded.view.is_custody_only()
                                            || self.folded.view.keeps_in_custody(&stated.event))
                                    {
                                        apply(&mut self.folded, &mut self.ops, cut, stamp, &stated.event);
                                    } else {
                                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    }
                                    events.push(stated.event);
                                }
                                Err(reason) => {
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    stats.errors += 1;
                                    decode_error = Some(DecodeError::new(origin, channel, reason));
                                }
                            }
                        } else if own == Some(CaptureRecord::SessionEnvironment) {
                            match decode_capture_session_environment(
                                &self.folded.view, stamp, account, payload,
                            ) {
                                Ok(env_events) => {
                                    stats.events +=
                                        u64::try_from(env_events.len()).expect("len fits u64");
                                    let mut applied_any = false;
                                    for ev in &env_events {
                                        if keep(ev) {
                                            apply(&mut self.folded, &mut self.ops, cut, stamp, ev);
                                            applied_any = true;
                                        }
                                    }
                                        if !applied_any {
                                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    }
                                    events.extend(env_events);
                                }
                                Err(err) => {
                                    stats.errors += 1;
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    decode_error = Some(err);
                                }
                            }
                        } else if let Some(frame) = prepared {
                            match frame {
                                Ok(books) => {
                                    if self.folded.view.is_custody_only() {
                                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    } else {
                                        let decoded = books.publish(&mut self.folded, cut, stamp);
                                        if decoded.is_empty() {
                                            self.ops.push(Op::Advance);
                                        }
                                        self.ops.extend(decoded.iter().map(|event| Op::Apply {
                                            event: event.clone(),
                                            sequenced: false,
                                            sending_wall_ns: None,
                                        }));
                                        stats.events += u64::try_from(decoded.len()).expect("len fits u64");
                                        if events.is_empty() { events = decoded; } else { events.extend(decoded); }
                                    }
                                }
                                Err(err) => {
                                    retire_stream_books(&mut self.folded, &mut self.ops, cut, stamp, origin, *stream_id);
                                    stats.errors += 1;
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    decode_error = Some(err);
                                }
                            }
                        } else {
                            let read = match session.read.take() {
                                Some(read) => read,
                                None => SessionRead {
                                    decoded: Err(DecodeError::new(
                                        origin,
                                        channel,
                                        "the session made no reading of this frame",
                                    )),
                                    reportable: None,
                                    retired: None,
                                    elide_declarations: false,
                                },
                            };
                            match read.decoded {
                                Ok((mut decoded, delivery, print)) => {
                                    trade = print;
                                    reportable = read.reportable;
                                    if let Some((listing, extent)) = read.retired {
                                        retire_subscription(&mut self.folded, &mut self.ops, cut, stamp, origin, *stream_id, &listing, extent);
                                    }
                                    if delivery.retire {
                                        retire_stream_books(&mut self.folded, &mut self.ops, cut, stamp, origin, *stream_id);
                                    }
                                    let mut relisted_now: Vec<Event> = Vec::new();
                                    if *kind == FRAME_KIND_HISTORY_COMPLETE {
                                    match whole_set_of(&self.folded.view, origin, channel, stamp) {
                                    Err(err) => {
                                        stats.errors += 1;
                                        decode_error = Some(err);
                                    }
                                    // The last page of a walk of a list the venue states is its whole
                                    // set: it closes every member received before the walk began that no
                                    // page listed. It never goes through cash history.
                                    Ok(Some(set)) => {
                                        if let Some((start, path)) = self.history.take_whole_set_start(
                                            *stream_id, origin, account, channel,
                                        ) {
                                            match with_market(&mut self.folded, self.lane.as_deref(), market_through, |folded| {
                                                close_absent(folded, origin, channel, &path, &set, start, &decoded)
                                            }) {
                                                Ok(closed) => decoded.extend(closed),
                                                Err(err) => {
                                                    stats.errors += 1;
                                                    decode_error = Some(err);
                                                }
                                            }
                                            if set == OPEN_LISTING {
                                                let endpoint = (origin.to_owned(), channel.to_owned(), path);
                                                relisted_now = relisted(&self.folded.view, &endpoint, &decoded);
                                                state_open_set(&mut self.folded, &mut self.ops, cut, stamp, endpoint, &decoded, Some(start));
                                            }
                                        }
                                    }
                                    // Any other walk's end: the cash law reads every page a walk
                                    // returns and never the marker that it ended.
                                    Ok(None) => {}
                                    }
                                } else if let Some(path) = self
                                    .history
                                    .whole_set_path(*stream_id, origin, account, channel)
                                    .map(str::to_owned)
                                {
                                    // A page of a walk whose endpoint states the venue's whole set
                                    // of open listings: the listings it lists are members of that
                                    // endpoint's set, stated at this cut (before restatements
                                    // leave the page, so an unchanged listing is stated too).
                                    if matches!(whole_set_of(&self.folded.view, origin, channel, stamp), Ok(Some(set)) if set == OPEN_LISTING) {
                                        let endpoint = (origin.to_owned(), channel.to_owned(), path);
                                        relisted_now = relisted(&self.folded.view, &endpoint, &decoded);
                                        state_open_set(&mut self.folded, &mut self.ops, cut, stamp, endpoint, &decoded, None);
                                    }
                                }
                                self.history.retain_new_statement_facts(&self.folded.view, origin, channel, payload, &mut decoded);
                                // A relisting is stated after restatements leave the page: the
                                // page restates the listing, and the reopening is new.
                                decoded.append(&mut relisted_now);
                                let compile_accounting = decoded.iter().any(|event| {
                                    matches!(
                                        event,
                                        Event::AccountEvidence {
                                            fact: view::AccountFact::PostingInputs { .. }
                                                | view::AccountFact::SettlementClaim(_),
                                            ..
                                        } | Event::PositionEvidence {
                                            fact: view::PositionFact::PostingInputs { .. },
                                            ..
                                        } | Event::Fill { .. }
                                            | Event::VenueTermDeclared(_)
                                            | Event::SourceServed { .. }
                                    )
                                });
                                let headers: Vec<bool> =
                                    decoded.iter().map(is_source_header).collect();
                                for event in &mut decoded {
                                    if let Err(reason) =
                                        hydrate_source(event, self.blob_store.as_ref())
                                    {
                                        stats.errors += 1;
                                        decode_error =
                                            Some(DecodeError::new(origin, channel, &reason));
                                    }
                                }
                                stats.events += u64::try_from(decoded.len()).expect("len fits u64");
                                let mut applied_any = false;
                                let mut numbered = Vec::new();
                                let mut emitted = Vec::with_capacity(decoded.len());
                                for (ev, header) in decoded.into_iter().zip(headers) {
                                    if keep(&ev) && (!self.folded.view.is_custody_only() || self.folded.view.keeps_in_custody(&ev)) {
                                        if read.elide_declarations && self.folded.view.is_unchanged_declaration(cut, &ev) {
                                            continue;
                                        }
                                        self.folded.apply_delivery(cut, stamp, &ev, delivery.sequenced, delivery.sending_wall_ns);
                                        self.ops.push(Op::Apply {
                                            event: if header { source_header(&ev) } else { ev.clone() },
                                            sequenced: delivery.sequenced,
                                            sending_wall_ns: delivery.sending_wall_ns,
                                        });
                                        applied_any = true;
                                        if self.publications && !self.folded.view.is_custody_only() && account.is_empty() && matches!(&ev, Event::SourceServed { .. }) && decode_error.is_none() {
                                            let result=decode_publication(&ev,cut,stamp).and_then(|release| {
                                                for row in release.observations {
                                                    let row=std::sync::Arc::new(row);
                                                    let recorded=self.folded.view.record_observation(row.clone());
                                                    self.ops.push(Op::Observation(row.clone()));
                                                    recorded?;
                                                    if let Some(event)=row.numbered(){numbered.push(event);}
                                                    observations.push(row);
                                                }
                                                bulletins.extend(release.bulletin);
                                                Ok(())
                                            });
                                            if let Err(reason)=result {
                                                stats.errors+=1;
                                                decode_error=Some(DecodeError::new(origin,channel,reason));
                                            }
                                        }
                                    }
                                    emitted.push(ev);
                                }
                                for event in &numbered {
                                    if keep(event) && (!self.folded.view.is_custody_only() || self.folded.view.keeps_in_custody(event)) {
                                        apply(&mut self.folded, &mut self.ops, cut, stamp, event);
                                        applied_any = true;
                                    }
                                }
                                stats.events+=u64::try_from(numbered.len()).expect("release count");
                                emitted.extend(numbered);
                                if compile_accounting {
                                    let compiled = codec::accounting::compile_pending(&self.folded.view);
                                    stats.events +=
                                        u64::try_from(compiled.len()).expect("len fits u64");
                                    for event in &compiled {
                                        if keep(event) && (!self.folded.view.is_custody_only() || self.folded.view.keeps_in_custody(event)) {
                                            apply(&mut self.folded, &mut self.ops, cut, stamp, event);
                                            applied_any = true;
                                        }
                                    }
                                    emitted.extend(compiled);
                                }
                                    if !applied_any {
                                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    }
                                    events.extend(emitted);
                                }
                                Err(err) => {
                                    retire_stream_books(&mut self.folded, &mut self.ops, cut, stamp, origin, *stream_id);
                                    stats.errors += 1;
                                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                                    decode_error = Some(err);
                                }
                            }
                        }
                    }
                }
            }
            Record::EconomicDecision { cut: valuation, .. } => {
                self.count.economic_decisions += 1;
                self.folded.view.record_decision_receipt(cut, valuation.0);
                self.ops.push(Op::DecisionReceipt { valuation: valuation.0 });
                advance(&mut self.folded.view, &mut self.ops, cut, stamp);
            }
            Record::Word { acting, .. } => {
                self.count.words += 1;
                let ev = Event::WordStated {
                    acting: acting.clone(),
                };
                if keep(&ev) {
                    apply(&mut self.folded, &mut self.ops, cut, stamp, &ev);
                } else {
                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                }
                events.push(ev);
            }
            Record::OrderIntent {
                client_order_id,
                origin,
                account,
                asset,
                worst_debit,
                worst_loss,
                payload,
                ..
            } => {
                self.count.order_intents += 1;
                let parsed_debit =
                    codec::num::parse_q_str(origin, "order_intent", "worst_debit", worst_debit);
                let parsed_loss =
                    codec::num::parse_q_str(origin, "order_intent", "worst_loss", worst_loss);
                match (parsed_debit, parsed_loss) {
                    (Ok(debit_q), Ok(loss_q)) => {
                        let body_sha256 = if payload.is_empty() {
                            None
                        } else {
                            Some(view::source::sha256_digest(payload))
                        };
                        let body_bytes = u64::try_from(payload.len()).expect("len fits u64");
                        let mut order_intent = None;
                        let mut limit_shape = None;
                        let mut exercises = Vec::new();
                        let mut solicitation = None;
                        let mut listing = None;
                        let mut decision = None;
                        let mut governing_term_sources = Vec::new();
                        if let Ok(val) = serde_json::from_slice::<serde_json::Value>(payload) {
                            let body_val = match val.get("body") {
                                Some(b) if b.is_object() => b,
                                _ => &val,
                            };
                            // The decision this intent cites, as the decider linked it.
                            if let Some(Ok(cited)) = val.get("decision").map(|raw| {
                                serde_json::from_value::<crate::execution::Cited>(raw.clone())
                            }) {
                                decision = Some(view::DecisionRef {
                                    menu: cited.menu,
                                    alternative: cited.alternative,
                                    chain: cited.chain,
                                    cut: cited.cut,
                                });
                            }
                            if let Ok(wire) =
                                codec::order_wire::decode_order_wire(origin, body_val, &self.folded)
                            {
                                // A quotation binds alternative fills. Neither side is an
                                // order before the venue identifies the exercised side.
                                if let codec::order_wire::OrderQtyWire::RfqQuote { rfq_id, yes_bid, no_bid, .. } = &wire.qty {
                                    let at = utc_from_wall_ns(stamp.wall_ns);
                                    let view = &self.folded.view;
                                    let terms = view.resolve_venue_terms(origin, account, &wire.listing_code, None, &wire.tags, &at);
                                    let form = view.order_endpoint_config(origin, &at)
                                        .and_then(|cfg| cfg.endpoints.iter().find_map(|rule| rule.quote.as_deref()));
                                    let sizes = terms.and_then(|terms| codec::order_wire::quote_specs(
                                        &wire, &terms, form.ok_or("missing quote protocol")?,
                                    ));
                                    match sizes {
                                        Ok(specs) => {
                                            exercises = specs.into_iter().map(|spec| view::state::QuoteExercise {
                                                bid: match spec.side {
                                                    exact::schema::Side::Buy => yes_bid.clone(),
                                                    exact::schema::Side::Sell => no_bid.clone(),
                                                },
                                                side: spec.side,
                                                quantity: spec.quantity,
                                                limit: spec.limit,
                                                lot: spec.least_fill,
                                            }).collect();
                                        }
                                        Err(reason) => decode_error = Some(DecodeError::new(origin, "order_intent", reason)),
                                    }
                                    solicitation = Some(rfq_id.clone());
                                } else {
                                    order_intent = Some(wire.intent);
                                }
                                if let codec::order_wire::OrderQtyWire::ContractsAtLimit {
                                    qty,
                                    limit_price,
                                    ..
                                } = wire.qty
                                {
                                    limit_shape = Some((
                                        qty,
                                        limit_price,
                                        wire.side,
                                        wire.intent,
                                        wire.immediate,
                                        wire.post_only,
                                    ));
                                }
                                listing = self
                                    .folded.view
                                    .resolved_listing_by_code(origin, &wire.listing_code)
                                    .map(|l| l.agreement);
                                let at = utc_from_wall_ns(stamp.wall_ns);
                                if let Ok(ids) = self.folded.view.resolve_venue_terms(
                                    origin,
                                    account,
                                    &wire.listing_code,
                                    None,
                                    &wire.tags,
                                    &at,
                                ).and_then(|terms| terms.reachable_term_ids(wire.immediate, wire.post_only)) {
                                    governing_term_sources = self
                                        .folded.view
                                        .governing_sources_for_terms(origin, &ids);
                                }
                            }
                        }
                        let reservation_res =
                            codec::liquidity::reservation_from_intent(payload, &self.folded.view, cut)
                                .and_then(|reserved| {
                                    if reserved.as_ref().and_then(|r| r.solicitation.as_ref()) != solicitation.as_ref() {
                                        return Err("quote differs from its durable solicitation".into());
                                    }
                                    Ok(reserved)
                                });
                        if let Ok(Some(ref reservation)) = reservation_res {
                            for used in &reservation.uses {
                                if let Some(ref mterm) = used.mirror_term {
                                    if let Some(ver) = self.folded.view.retained_governing_source(mterm) {
                                        if !governing_term_sources.contains(&ver) {
                                            governing_term_sources.push(ver);
                                        }
                                    }
                                }
                            }
                        }
                        let entered_listing = listing.clone();
                        let ev = Event::OrderSubmitted {
                            client_order_id: client_order_id.clone(),
                            origin: origin.clone(),
                            account: account.clone(),
                            asset: Asset::of(Scoped::of(b"asset", asset.as_bytes())),
                            worst_debit: debit_q,
                            worst_loss: loss_q,
                            order_intent,
                            listing,
                            body_sha256,
                            body_bytes,
                            governing_term_sources,
                        };
                        if keep(&ev) {
                            apply(&mut self.folded, &mut self.ops, cut, stamp, &ev);
                            if let Some((quantity, limit, side, intent, immediate, post_only)) =
                                limit_shape
                            {
                                let key =
                                    (origin.clone(), account.clone(), client_order_id.clone());
                                let limited = self.folded.view.record_order_limit(
                                    key.clone(),
                                    cut,
                                    quantity.clone(),
                                    limit.clone(),
                                );
                                self.ops.push(Op::OrderEntered {
                                    key,
                                    listing: entered_listing,
                                    side,
                                    intent,
                                    immediate,
                                    post_only,
                                    limit,
                                    quantity,
                                    decision,
                                });
                                if let Err(detail) = limited {
                                    decode_error =
                                        Some(DecodeError::new(origin, "order_intent", detail));
                                }
                            }
                        } else {
                            advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        }
                        events.push(ev);
                        if matches!(&reservation_res, Ok(Some(r)) if r.solicitation.is_some())
                            || self
                            .folded.view
                            .current_utc()
                            .and_then(|at| self.folded.view.order_endpoint_config(origin, &at))
                            .and_then(|t| t.ack_channel.as_deref())
                            == Some(crate::entry::CHANNEL)
                        {
                            let source = crate::entry::request(cut, payload)
                                .into_account_event(origin, account);
                            if keep(&source) {
                                apply(&mut self.folded, &mut self.ops, cut, stamp, &source);
                            }
                            events.push(source);
                        }
                        match reservation_res {
                            Ok(Some(reservation)) => {
                                let key =
                                    (origin.clone(), account.clone(), client_order_id.clone());
                                let reserved = self
                                    .folded.view
                                    .record_submission_rights(key.clone(), reservation.clone(), exercises.clone());
                                self.ops.push(Op::LiquidityReservation { key, reservation, exercises });
                                if let Err(reason) = reserved {
                                    decode_error = Some(DecodeError::new(origin, "order_intent", reason));
                                }
                            }
                            Ok(None) => {}
                            Err(error) => {
                                decode_error =
                                    Some(DecodeError::new(origin, "order_intent", error));
                            }
                        }
                    }
                    (Err(err), _) | (_, Err(err)) => {
                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        decode_error = Some(err);
                    }
                }
            }
            Record::OrderOutcome {
                client_order_id,
                origin,
                account,
                status,
                ..
            } => {
                self.count.order_outcomes += 1;
                let ev = Event::OrderDispatched {
                    client_order_id: client_order_id.clone(),
                    origin: origin.clone(),
                    account: account.clone(),
                    outcome: map_dispatch_status(*status),
                };
                if keep(&ev) {
                    apply(&mut self.folded, &mut self.ops, cut, stamp, &ev);
                } else {
                    advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                }
                events.push(ev);
            }
            Record::Forecast { manifest_blob, .. } => {
                self.count.forecasts += 1;
                let blobs = self.blob_store.as_ref();
                match with_market(&mut self.folded, self.lane.as_deref(), market_through, |folded| {
                    crate::forecast::event(env, folded, blobs)
                }) {
                    Ok(None) => {
                        forecast_receipt = *manifest_blob;
                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                    }
                    Ok(Some(ev)) => {
                        if keep(&ev) {
                            apply(&mut self.folded, &mut self.ops, cut, stamp, &ev);
                        } else {
                            advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        }
                        events.push(ev);
                    }
                    Err(err) => {
                        advance(&mut self.folded.view, &mut self.ops, cut, stamp);
                        decode_error = Some(DecodeError::new("desk", "forecast", err));
                    }
                }
            }
        }

        let prices_orders = events.iter().any(|event| matches!(event,
            Event::OrderState { terminal: false, .. }
                | Event::ListingDeclared { .. }
                | Event::AgreementTerms { .. }
                | Event::AccountTerms { .. }
                | Event::VenueTermDeclared(_)
                | Event::SourceServed { .. }
                | Event::WordStated { .. }
        )) || self.ops.iter().any(|op| matches!(op, Op::PinListing { .. }));
        if prices_orders && decode_error.is_none() {
            let stats = if let Record::Frame { origin, channel, .. } = &env.record {
                self.count.channels.get_mut(&(origin.clone(), channel.clone()))
            } else {
                None
            };
            match held_orders(&self.folded, stamp) {
                Ok(held) => {
                    if let Some(stats) = stats {
                        stats.events += u64::try_from(held.len()).expect("order count fits u64");
                    }
                    for event in held {
                        if keep(&event) && (!self.folded.view.is_custody_only()
                            || self.folded.view.keeps_in_custody(&event))
                        {
                            apply(&mut self.folded, &mut self.ops, cut, stamp, &event);
                        }
                        events.push(event);
                    }
                }
                Err(err) => {
                    if let Some(stats) = stats {
                        stats.errors += 1;
                    }
                    decode_error = Some(err);
                }
            }
        }

        let (retired,reports)=std::mem::take(&mut session.keeper);
        if let Some((origin,stream))=retired {
            self.folded.view.retire_keeper_stream(origin,stream);
            self.ops.push(Op::RetireKeeperStream{origin:origin.to_owned(),stream});
        }
        if decode_error.is_none(){
            for report in reports {
                if let view::state::keeper::Report::Positions(inventory)=&report.report {
                    let attestations=inventory.rows.iter().map(|(k,r)|(Agreement::of(Scoped::of(&k.0,&k.1)),r.seq)).collect();
                    let event=Event::PositionEvidence{origin:report.origin.clone(),account:report.account.clone(),fact:view::PositionFact::Inventory{attestations}};
                    if keep(&event){apply(&mut self.folded, &mut self.ops, cut, stamp, &event);}else{events.push(event);continue;}
                    events.push(event);
                }
                self.ops.push(Op::KeeperDelivery(report.clone()));
                self.folded.view.record_keeper_delivery(report);
            }
        }
        match self
            .history
            .response(env, decode_error.is_none(), &events, &self.folded.view)
        {
            Ok(crate::history::Responded { events: recorded, revisions }) => {
                for crate::history::Revision { stream, id, sources } in revisions {
                    self.folded.view.record_history_revision(stream.clone(), id.clone(), sources.clone());
                    self.ops.push(Op::HistoryRevision { stream, id, sources });
                }
                for event in recorded {
                    if keep(&event) {
                        apply(&mut self.folded, &mut self.ops, cut, stamp, &event);
                    }
                    events.push(event);
                }
            }
            Err(error) => decode_error = Some(error),
        }
        let mut stated_by = None;
        let mut public = false;
        match session.stated {
            Ok((by, broadcast)) => {
                stated_by = by;
                public = broadcast;
            }
            Err(error) => {
                if decode_error.is_none() {
                    decode_error = Some(error);
                }
            }
        }

        if self.folded.view.is_custody_only() && decode_error.is_none() {
            self.issue_coverage(cut, stamp);
        }
        let mut transition = Transition { cut, stamp, ops: std::mem::take(&mut self.ops) };
        if session.plane.holds_market_apart() {
            crate::split::exact_only(&mut transition);
        }
        FoldOutcome {
            transition,
            trade: if decode_error.is_none() {trade} else {None},
            reportable: if decode_error.is_none() {reportable} else {None},
            cut,
            forecast_receipt,
            observations,
            bulletins,
            stamp,
            events,
            decode_error,
            latency,
            routes,
            requests,
            stated_by,
            public,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::clock::Stamp;
    use tape::record::{Direction, Envelope, Record, Seq};

    #[test]
    fn a_latency_report_is_its_rows_and_a_row_short_of_a_field_is_refused() {
        let whole = br#"{"schema":1,"series":[{"origin":"kalshi","path":"stamp_to_sequence","count":3,"p50_ns":10,"p99_ns":20,"p999_ns":30,"max_ns":40}]}"#;
        let row = LatencyRow {
            origin: "kalshi".to_owned(),
            path: "stamp_to_sequence".to_owned(),
            count: 3,
            p50_ns: 10,
            p99_ns: 20,
            p999_ns: 30,
            max_ns: 40,
        };
        assert_eq!(decode_capture_latency(whole), Ok((vec![row], Vec::new())));
        assert_eq!(
            decode_capture_latency(br#"{"schema":1,"series":[]}"#),
            Ok((Vec::new(), Vec::new()))
        );
        // Schema 2 adds route observations. A field a row may leave unstated is null; a row
        // that leaves one out, or is of a kind nobody declared, is refused.
        let routed = br#"{"schema":2,"series":[],"routes":[{"kind":"tcp_rtt","origin":"kalshi","endpoint":"api.elections.kalshi.com","stream_id":7,"kernel_stamps":true,"sampled_ns":99,"rtt_ns":12917000,"rttvar_ns":400000,"min_rtt_ns":null}]}"#;
        assert_eq!(
            decode_capture_latency(routed),
            Ok((
                Vec::new(),
                vec![Route::TcpRoundTrip {
                    origin: "kalshi".to_owned(),
                    endpoint: "api.elections.kalshi.com".to_owned(),
                    stream_id: Some(7),
                    kernel_stamps: true,
                    sampled_ns: 99,
                    smoothed_ns: 12_917_000,
                    variation_ns: 400_000,
                    least_ns: None,
                }]
            ))
        );
        let no_least = br#"{"schema":2,"series":[],"routes":[{"kind":"tcp_rtt","origin":"kalshi","endpoint":"h","stream_id":7,"kernel_stamps":true,"sampled_ns":99,"rtt_ns":1,"rttvar_ns":1}]}"#;
        assert!(decode_capture_latency(no_least).is_err());
        let other_kind = br#"{"schema":2,"series":[],"routes":[{"kind":"guess","origin":"kalshi","endpoint":"h","stream_id":7,"kernel_stamps":true,"sampled_ns":99,"rtt_ns":1,"rttvar_ns":1,"min_rtt_ns":null}]}"#;
        assert!(decode_capture_latency(other_kind).is_err());
        assert!(decode_capture_latency(br#"{"schema":2,"series":[]}"#).is_err());
        // No p999_ns: the writer states all seven, so a row without one is not a row.
        let short = br#"{"schema":1,"series":[{"origin":"kalshi","path":"stamp_to_sequence","count":3,"p50_ns":10,"p99_ns":20,"max_ns":40}]}"#;
        assert!(decode_capture_latency(short).is_err());
        assert!(decode_capture_latency(br#"{"schema":3,"series":[]}"#).is_err());
        assert!(decode_capture_latency(br#"{"schema":1}"#).is_err());
        assert!(decode_capture_latency(b"not json").is_err());
    }

    /// A latency report states an order's timing as an `order` row, and the fold reads it as the
    /// row states it, a field left out or null being none: the one reading every follower of the
    /// steps takes. A row naming no origin, or a field of another kind, is no row.
    #[test]
    fn an_order_row_of_a_latency_report_is_read_as_it_states_it() {
        let ordered = br#"{"schema":2,"series":[],"routes":[{"kind":"order","origin":"coinbase","endpoint":"orders","client_order_id":"probe-1","send_ns":0,"receive_ns":10,"send_wall_ns":5,"receive_wall_ns":15,"venue_wall_ns":9,"field":"created_time","precision_ns":1,"offset_ns":-2,"uncertainty_ns":1,"venue_error_ns":null}]}"#;
        assert_eq!(
            decode_capture_latency(ordered),
            Ok((
                Vec::new(),
                vec![Route::ReportedOrder {
                    origin: "coinbase".to_owned(),
                    endpoint: "orders".to_owned(),
                    client_order_id: Some("probe-1".to_owned()),
                    send_ns: Some(0),
                    receive_ns: Some(10),
                    send_wall_ns: Some(5),
                    receive_wall_ns: Some(15),
                    venue_wall_ns: Some(9),
                    field: Some("created_time".to_owned()),
                    precision_ns: Some(1),
                    offset_ns: Some(-2),
                    uncertainty_ns: Some(1),
                    venue_error_ns: None,
                }]
            ))
        );
        let unnamed = br#"{"schema":2,"series":[],"routes":[{"kind":"order","endpoint":"orders"}]}"#;
        assert!(decode_capture_latency(unnamed).is_err());
        let mistyped = br#"{"schema":2,"series":[],"routes":[{"kind":"order","origin":"coinbase","endpoint":"orders","send_ns":"soon"}]}"#;
        assert!(decode_capture_latency(mistyped).is_err());
    }

    /// A history request capture records sending is stated on its step as a witness: what it
    /// asked of whom, on which stream and account, and where the reply arrives. A follower times
    /// the request from that and the reply's receipt alone, and the witness reads back from the
    /// step's bytes as it was written. A request that does not read states none.
    #[test]
    fn a_history_request_is_stated_on_its_step_as_a_witness() {
        use view::encoding::{decode_all, Encoded};
        let mut publisher = crate::bus::Publisher::new(Fold::declared().expect("checked-in declarations"));
        let request = |seq: u64, payload: &[u8]| Envelope {
            seq: Seq(seq),
            stamp: tape::clock::Stamp {
                wall_ns: 1_000 + seq,
                monotonic_ns: seq,
            },
            record: Record::Frame {
                stream_id: 3,
                origin: "capture".to_owned(),
                channel: "history/request".to_owned(),
                account: "acct".to_owned(),
                direction: Direction::Out,
                kind: 0,
                payload: payload.to_vec(),
            },
        };
        let asked = br#"{"schema":1,"origin":"kalshi","channel":"rest/markets","base_path":"/trade-api/v2/markets","target":"/trade-api/v2/markets?limit=1000","walk_id":"w","page":1,"cursor":null}"#;
        let published = publisher.take(&request(0, asked)).expect("published").expect("a whole fold steps on every receipt");
        assert_eq!(published.step.decode_error, None);
        assert_eq!(
            published.step.requests,
            vec![RequestWitness {
                stream_id: 3,
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                channel: "rest/markets".to_owned(),
            }]
        );
        let mut bytes = Vec::new();
        published.step.encode(&mut bytes);
        let read: crate::bus::Step = decode_all(&bytes).expect("the step reads back");
        assert!(read == published.step);
        let unnamed = br#"{"schema":1,"origin":"kalshi","base_path":"/trade-api/v2/markets","target":"/x","walk_id":"w","page":1,"cursor":null}"#;
        let refused = publisher.take(&request(1, unnamed)).expect("published").expect("a whole fold steps on every receipt");
        assert!(refused.step.decode_error.is_some());
        assert!(refused.step.requests.is_empty());
    }

    #[test]
    fn take_projected_matches_take_pointwise_and_advances_cut_when_filtered() {
        let mut full = Fold::declared().expect("checked-in declarations");
        let mut proj = Fold::declared().expect("checked-in declarations");
        let st = Stamp {
            wall_ns: 1_765_480_000_000_000_000,
            monotonic_ns: 1000,
        };
        let e0 = Envelope {
            seq: Seq(0),
            stamp: st,
            record: Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events_open".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: br#"{"events":[{"event_ticker":"KXBTC15M-1","series_ticker":"KXBTC15M","markets":[{"ticker":"KXBTC15M-1-A","status":"active"},{"ticker":"KXOTHER-1-B","status":"active"}]}]}"#.to_vec(),
            },
        };
        let e1 = Envelope {
            seq: Seq(1),
            stamp: st,
            record: Record::Frame {
                stream_id: 2,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"ticker","sid":1,"seq":1,"msg":{"market_ticker":"KXOTHER-1-B","yes_bid_dollars":"0.40","yes_bid_size_fp":"10","yes_ask_dollars":"0.45","yes_ask_size_fp":"10"}}"#.to_vec(),
            },
        };

        let out_f0 = full.take(&e0);
        let out_p0 = proj.take_projected(&e0, |ev| match ev {
            Event::ListingDeclared { listing, .. } => listing.id().code() == b"KXBTC15M-1-A",
            Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::AccountSourceServed { .. }
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. }
            | Event::CashPosting { .. }
            | Event::Fill { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. } => false,
        });
        assert_eq!(out_f0.events.len(), out_p0.events.len());
        assert_eq!(out_f0.cut, out_p0.cut);
        assert_eq!(proj.view().listings().len(), 1);
        assert_eq!(full.view().listings().len(), 2);

        let out_f1 = full.take(&e1);
        let out_p1 = proj.take_projected(&e1, |_| false);
        assert_eq!(out_f1.events.len(), out_p1.events.len());
        assert!(proj.view().cut() == full.view().cut());
        assert!(proj.view().cut() == exact::num::Mag::from_u64(2));
        assert_eq!(proj.market().top_count(), 0);
        assert_eq!(full.market().top_count(), 1);
        assert_eq!(full.count().records, proj.count().records);

        // Verify `take_projected` skips retaining `Event::AccountSourceServed` bodies emitted by
        // `HistoryCompiler` when filtered out by `keep`, keeping `--keeper-only` RAM flat.
        let mut full_h = Fold::declared().expect("checked-in declarations");
        let mut proj_h = Fold::declared().expect("checked-in declarations");
        full_h
            .load_default_venue_terms()
            .expect("load venue terms");
        proj_h
            .load_default_venue_terms()
            .expect("load venue terms");
        let flex_env = Envelope {
            seq: Seq(2),
            stamp: st,
            record: Record::Frame {
                stream_id: 9,
                origin: "ibkr".to_owned(),
                channel: "flex/statement".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U-PROJ" fromDate="20260101" toDate="20261211" period="YearToDate"><AccountInformation dateOpened="20261204" currency="USD" /><OpenPositions /><CashReport><CashReportCurrency accountId="U-PROJ" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" endingCash="59" /></CashReport><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="59" currency="USD" accountId="U-PROJ" transactionID="tp1" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#.to_vec(),
            },
        };
        let _ = full_h.take(&flex_env);
        let _ = proj_h.take_projected(&flex_env, |ev| {
            !matches!(ev, Event::AccountSourceServed { .. })
        });
        let full_acct = full_h
            .view()
            .account("ibkr", "U-PROJ", &codec::num::usd_asset())
            .expect("full U-PROJ");
        let proj_acct = proj_h
            .view()
            .account("ibkr", "U-PROJ", &codec::num::usd_asset())
            .expect("proj U-PROJ");
        assert!(full_h.view().opening(full_acct) == proj_h.view().opening(proj_acct));
        assert!(
            !full_h.view().account_evidence_lineages().is_empty(),
            "full fold must retain AccountSourceServed"
        );
        assert!(
            proj_h.view().account_evidence_lineages().is_empty(),
            "take_projected filtering AccountSourceServed must not retain raw bodies in RAM"
        );
    }

    #[test]
    fn unchanged_standing_declarations_elide_ops_while_preserving_exact_view_and_mutations() {
        use view::encoding::Encoded;
        let page = |title_a: &str, subtitle_b: &str| -> Vec<u8> {
            serde_json::json!({
                "cursor": "",
                "events": [{
                    "event_ticker": "KXBTCD-26DEC1717",
                    "series_ticker": "KXBTCD",
                    "title": title_a,
                    "sub_title": "Bitcoin price at 5pm EST",
                    "mutually_exclusive": false,
                    "markets": [
                        {
                            "ticker": "KXBTCD-26DEC1717-T95000",
                            "event_ticker": "KXBTCD-26DEC1717",
                            "market_type": "binary",
                            "title": "Bitcoin above 95000",
                            "subtitle": "$95,000 or above",
                            "status": "active",
                            "open_time": "2026-12-17T00:00:00Z",
                            "close_time": "2026-12-17T22:00:00Z",
                            "expiration_time": "2026-12-17T22:05:00Z",
                            "latest_expiration_time": "2026-12-17T22:05:00Z",
                            "rules_primary": "If the CF Benchmarks Bitcoin Real Time Index is at or above 95000, this market resolves to Yes.",
                            "rules_secondary": "Standard Kalshi crypto settlement rules apply across all contracts in this series.",
                            "notional_value_dollars": "1.0000",
                            "price_ranges": [{"start": "0.0000", "end": "1.0000", "step": "0.0100"}]
                        },
                        {
                            "ticker": "KXBTCD-26DEC1717-T96000",
                            "event_ticker": "KXBTCD-26DEC1717",
                            "market_type": "binary",
                            "title": "Bitcoin above 96000",
                            "subtitle": subtitle_b,
                            "status": "active",
                            "open_time": "2026-12-17T00:00:00Z",
                            "close_time": "2026-12-17T22:00:00Z",
                            "expiration_time": "2026-12-17T22:05:00Z",
                            "latest_expiration_time": "2026-12-17T22:05:00Z",
                            "rules_primary": "If the CF Benchmarks Bitcoin Real Time Index is at or above 96000, this market resolves to Yes.",
                            "rules_secondary": "Standard Kalshi crypto settlement rules apply across all contracts in this series.",
                            "notional_value_dollars": "1.0000",
                            "price_ranges": [{"start": "0.0000", "end": "1.0000", "step": "0.0100"}]
                        }
                    ]
                }]
            })
            .to_string()
            .into_bytes()
        };
        let env = |seq: u64, payload: Vec<u8>| Envelope {
            seq: Seq(seq),
            stamp: Stamp {
                wall_ns: 1_797_400_000_000_000_000 + seq * 1_000_000_000,
                monotonic_ns: 1000 + seq * 1_000_000_000,
            },
            record: Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events_open".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
        };
        let encode_view = |v: &view::View| {
            let mut out = Vec::new();
            v.encode(&mut out);
            out
        };
        let encode_transition = |t: &view::Transition| {
            let mut out = Vec::new();
            t.encode(&mut out);
            out
        };
        let vstamp = |s: Stamp| view::Stamp {
            wall_ns: s.wall_ns,
            monotonic_ns: s.monotonic_ns,
        };

        let mut fold = Fold::declared().expect("checked-in declarations");
        fold.load_default_venue_terms().expect("venue terms");
        let codecs = fold.codecs().clone();
        // Direct-apply reference View that never elides anything.
        let mut reference = fold.folded.clone();

        let p0 = page("Bitcoin price on Dec 17?", "$96,000 or above");
        let e0 = env(1, p0.clone());
        let out0 = fold.take(&e0);
        assert!(out0.decode_error.is_none());
        let apply_count_0 = out0
            .transition
            .ops
            .iter()
            .filter(|op| matches!(op, Op::Apply { .. }))
            .count();
        assert_eq!(apply_count_0, 3, "initial page must emit 1 event + 2 market Op::Apply ops");
        let bytes_0 = encode_transition(&out0.transition).len();
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(1, vstamp(e0.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));

        // Positive control 1a: the first repeat after doubling the names table lets exactly 1 op
        // run `retire_ended` -> `compact_names` (updating `names_kept`), eliding the other 2 ops
        // on the same page while matching direct `View::apply` bit-for-bit.
        let e1 = env(2, p0.clone());
        let out1 = fold.take(&e1);
        assert!(out1.decode_error.is_none());
        let apply_count_1 = out1
            .transition
            .ops
            .iter()
            .filter(|op| matches!(op, Op::Apply { .. }))
            .count();
        assert_eq!(
            apply_count_1, 1,
            "names-table doubling runs compact_names on event 0 and elides the other 2 unchanged ops"
        );
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(2, vstamp(e1.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));

        // Positive control 1b: steady-state identical page elides 100% of Op::Apply ops (>95% byte
        // reduction) and preserves exact View bytes.
        let e1b = env(3, p0.clone());
        let out1b = fold.take(&e1b);
        assert!(out1b.decode_error.is_none());
        let apply_count_1b = out1b
            .transition
            .ops
            .iter()
            .filter(|op| matches!(op, Op::Apply { .. }))
            .count();
        assert_eq!(apply_count_1b, 0, "steady-state unchanged page must emit 0 Op::Apply ops");
        assert!(out1b.events.is_empty(), "steady-state unchanged page must emit 0 events");
        let bytes_1b = encode_transition(&out1b.transition).len();
        assert!(
            bytes_1b * 20 < bytes_0,
            "unchanged transition must shrink >95%: initial={bytes_0}, repeat={bytes_1b}"
        );
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(3, vstamp(e1b.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));

        // Positive control 2: mutating 1 field of 1 market emits ONLY that 1 market Op::Apply.
        let p2 = page("Bitcoin price on Dec 17?", "$96,000.00 or above");
        let e2 = env(4, p2.clone());
        let out2 = fold.take(&e2);
        assert!(out2.decode_error.is_none());
        let apply_ops_2: Vec<_> = out2.transition.events().collect();
        assert_eq!(apply_ops_2.len(), 1, "only the 1 mutated market may emit Op::Apply");
        assert!(matches!(
            apply_ops_2[0],
            Event::ListingDeclared { listing, .. } if listing.id().code() == b"KXBTCD-26DEC1717-T96000"
        ));
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p2).unwrap() {
            reference.apply(4, vstamp(e2.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));

        // Adversarial control 1: A -> B -> A revert must emit Op::Apply and restore A.
        let e3 = env(5, p0.clone());
        let out3 = fold.take(&e3);
        assert!(out3.decode_error.is_none());
        assert_eq!(
            out3.transition.ops.iter().filter(|op| matches!(op, Op::Apply { .. })).count(),
            1,
            "reverting A -> B -> A must emit Op::Apply for the reverted market"
        );
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(5, vstamp(e3.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));

        // Adversarial control 2: pinning a listing via an account event without pinning its parent
        // agreement must prevent elision until the parent agreement is pinned.
        let mkt_a = exact::name::Agreement::of(exact::name::Scoped::of(
            b"kalshi market",
            b"KXBTCD-26DEC1717-T95000",
        ));
        let evt = exact::name::Agreement::of(exact::name::Scoped::of(
            b"kalshi event",
            b"KXBTCD-26DEC1717",
        ));
        let pin_ev = Event::AccountTerms {
            replace_scope: false,
            origin: "kalshi".to_owned(),
            account: "acct".to_owned(),
            scope: mkt_a.clone(),
            params: Vec::new(),
        };
        fold.folded.apply(5, vstamp(e3.stamp), &pin_ev);
        reference.apply(5, vstamp(e3.stamp), &pin_ev);
        assert!(fold.view().is_pinned(&mkt_a) && !fold.view().is_pinned(&evt));
        let e4 = env(6, p0.clone());
        let out4 = fold.take(&e4);
        assert_eq!(
            out4.transition.ops.iter().filter(|op| matches!(op, Op::Apply { .. })).count(),
            1,
            "pinned listing with unpinned parent must not be elided"
        );
        assert!(fold.view().is_pinned(&evt), "applying pinned listing must propagate pin to parent");
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(6, vstamp(e4.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));
        // Once `evt` is pinned, the next restatement propagates the pin up one more hop to
        // `evt`'s parent `series` (`AgreementTerms(evt)` -> 1 op), and after that all 3 elide!
        let series = exact::name::Agreement::of(exact::name::Scoped::of(
            b"kalshi series",
            b"KXBTCD",
        ));
        assert!(!fold.view().is_pinned(&series));
        let e5 = env(7, p0.clone());
        let out5 = fold.take(&e5);
        assert_eq!(
            out5.transition.ops.iter().filter(|op| matches!(op, Op::Apply { .. })).count(),
            1,
            "pinned event with unpinned series parent must propagate pin to series"
        );
        assert!(fold.view().is_pinned(&series), "applying pinned event must pin its parent series");
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(7, vstamp(e5.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));
        // Now that the full market -> event -> series chain is pinned, restatement elides to 0 ops!
        let e5b = env(8, p0.clone());
        let out5b = fold.take(&e5b);
        assert_eq!(
            out5b.transition.ops.iter().filter(|op| matches!(op, Op::Apply { .. })).count(),
            0,
            "once full parent chain is pinned, unchanged restatement elides to 0 ops"
        );
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(8, vstamp(e5b.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));

        // Adversarial control 3: a pending retirement queued at < cut must still run at cut
        // (matching direct View::apply bit-for-bit) while remaining unchanged events on the
        // same page elide once `retire_ended(cut)` has swept `cut`.
        let ended_listing = exact::name::Agreement::of(exact::name::Scoped::of(
            b"public market",
            b"TEMP-ENDED-1",
        ));
        let end_ev = Event::SettlementFinalized { listing: ended_listing.clone() };
        fold.folded.apply(8, vstamp(e5b.stamp), &end_ev);
        reference.apply(8, vstamp(e5b.stamp), &end_ev);
        assert!(!fold.view().is_retired(&ended_listing));
        let e6 = env(9, p0.clone());
        let out6 = fold.take(&e6);
        assert!(fold.view().is_retired(&ended_listing), "pending retirement must still execute at cut 9");
        assert_eq!(
            out6.transition.ops.iter().filter(|op| matches!(op, Op::Apply { .. })).count(),
            1,
            "only the first event runs retire_ended(9); the other 2 unchanged events on the same page elide"
        );
        for ev in codecs.decode("kalshi", "rest/events_open", "", 1, &p0).unwrap() {
            reference.apply(9, vstamp(e6.stamp), &ev);
        }
        assert_eq!(encode_view(fold.view()), encode_view(&reference.view));
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_record!(Session { decoder, run, closed_streams, standing, plane, custody_only });
view::encoded_choice!(SessionPlane { 0 => Every, 1 => Custody, 2 => Market, 3 => Catalog, 4 => Exact, });
view::encoded_record!(ChannelStats { frames_in, frames_out, events, errors, bytes });
view::encoded_record!(Count { records, began, stopped, order_intents, order_outcomes, forecasts, words, economic_decisions, channels });
