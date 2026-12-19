//! One fold, published.
//!
//! The process that reads the wire folds each receipt once, in sequence, through a
//! [`Publisher`]. What that receipt was to everyone else is a [`Step`]: the transition it made
//! in the world state, and the facts of the receipt that are not state (a decode failure, the
//! transport fields of a print, a bulletin). Nothing else decodes a frame. A [`Replica`] is a
//! world state held by applying steps, and it is equal to the publisher's at the same cut.
//!
//! Inside the publishing process a follower takes steps as values from a [`Local`], which never
//! drops one. In another process it takes them as bytes from the shared ring through a
//! [`Follower`], which never makes the publisher wait: a follower that falls further behind
//! than the ring holds is told which steps it did not see ([`Followed::Gap`]).
//!
//! Every step is chained: the publisher keeps a digest over the bytes of every step from the
//! tape's first record, and publishes it with each step. Two folds of the same tape by the same
//! build have the same chain at the same cut, live or from the recording, so a consumer can say
//! exactly which input it has seen, and a follower checks each link as it reads.
//!
//! A step's bytes are the form of the build that wrote them. The ring states the forms of its
//! steps ([`forms`]) before its first step, and a follower attaches only where its own build
//! reads them ([`Forms::reads`]): a follower of another build is refused at the ring, naming the
//! type whose form differs, before it reads a step's bytes as something they are not.

pub mod join;

use std::io;
use std::path::Path;
use std::sync::mpsc;
use std::sync::Arc;

use codec::DecodeError;
use tape::blob::BlobStore;
use tape::record::{Direction, Envelope, Record};
use tape::sha256::Sha256;
use tape::shm::{Next, RingReader, RingWriter};
use view::encoding::{decode_all, field, variant_field, Encoded, Form, Forms, Input, Malformed};
use view::release::Bulletin;
use view::{Folded, Op, Transition, View};

use crate::book_lane::Prepared;
use crate::execution::{Issuance, PolicyCursor, ACTIVATION_KIND, VERIFIER_CHANNEL, VERIFIER_ORIGIN};
use crate::fold::{apply_recorded, Fold, FoldOutcome, LatencyRow, RequestWitness, Route};
use crate::{ReportablePrint, TradeDelivery};

/// What the record was: everything of it but the bytes it carried. A frame is named by its
/// origin, channel, account and stream as its reader stamped them; a run's beginning and end are
/// facts of the step and not inferred from what they did to the books.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Receipt {
    Began {
        run_id: u64,
        monotonic_clock: String,
        binary_sha256: [u8; 32],
    },
    Frame {
        stream_id: u64,
        origin: String,
        channel: String,
        account: String,
        direction: Direction,
        kind: u16,
    },
    /// The desk's own acts. What each did is in the step's transition.
    OrderIntent,
    OrderOutcome,
    Forecast,
    /// Explicit withdrawal, including archived (non-trading) witnesses.
    EconomicDecision,
    /// Nonempty replacement pending a matching custody activation.
    StagedDecision { digest: [u8; 32], clients: Vec<String>, orders: String, cursor: Box<PolicyCursor> },
    RetainedDecision,
    GrantActivation { payload: Vec<u8> },
    /// Propagate malformed bytes to the terminal verifier without changing authority.
    RejectedDecision { payload: Vec<u8> },
    Word,
    Stopped {
        reason: String,
    },
}

impl Receipt {
    pub fn of(record: &Record) -> Receipt {
        match record {
            Record::Began {
                run_id,
                monotonic_clock,
                binary_sha256,
            } => Receipt::Began {
                run_id: *run_id,
                monotonic_clock: monotonic_clock.clone(),
                binary_sha256: *binary_sha256,
            },
            Record::Frame { origin, channel, stream_id, account, direction, kind: ACTIVATION_KIND, payload }
                if origin == VERIFIER_ORIGIN && channel == VERIFIER_CHANNEL => {
                if *stream_id == 0 && account.is_empty() && *direction == Direction::In {
                    Receipt::GrantActivation { payload: payload.clone() }
                } else {
                    Receipt::RejectedDecision { payload: payload.clone() }
                }
            }
            Record::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
                payload: _,
            } => Receipt::Frame {
                stream_id: *stream_id,
                origin: origin.clone(),
                channel: channel.clone(),
                account: account.clone(),
                direction: *direction,
                kind: *kind,
            },
            Record::OrderIntent { .. } => Receipt::OrderIntent,
            Record::OrderOutcome { .. } => Receipt::OrderOutcome,
            Record::Forecast { .. } => Receipt::Forecast,
            Record::EconomicDecision { schema: tape::record::ECONOMIC_INLINE_SCHEMA, payload, .. } => {
                #[derive(serde::Deserialize)]
                struct Policy<'a> {
                    #[serde(default)]
                    retain_grant: bool,
                    orders: Option<Vec<String>>,
                    issuance: Option<Issuance>,
                    #[serde(borrow)]
                    order_attribution: Option<&'a serde_json::value::RawValue>,
                    #[serde(borrow)]
                    acts: Option<&'a serde_json::value::RawValue>,
                    #[serde(borrow)]
                    authorizations: Option<&'a serde_json::value::RawValue>,
                }
                let rejected = || Receipt::RejectedDecision { payload: payload.clone() };
                let Ok(policy) = serde_json::from_slice::<Policy<'_>>(payload) else { return rejected() };
                let Policy { retain_grant, orders, issuance, order_attribution, acts, authorizations } = policy;
                match (orders, issuance, acts, authorizations) {
                    (None, None, None, None) if !retain_grant && order_attribution.is_none() => Receipt::EconomicDecision,
                    (Some(clients), Some(mut issuance), Some(acts), Some(grants)) => {
                        if clients.is_empty() {
                            let empty = |rows: &serde_json::value::RawValue|
                                matches!(serde_json::from_str::<Vec<serde::de::IgnoredAny>>(rows.get()), Ok(v) if v.is_empty());
                            if !empty(grants) || !empty(acts) || order_attribution.is_some_and(|a| !empty(a)) {
                                return rejected();
                            }
                            return if retain_grant { Receipt::RetainedDecision } else { Receipt::EconomicDecision };
                        }
                        if retain_grant { return rejected(); }
                        // Preserve the exact attribution and the map from native IDs
                        // to act kinds. Carry non-empty policy scope inside `orders` so
                        // `PolicyCursor`'s ring wire form stays unchanged across upgrades.
                        let scope = std::mem::take(&mut issuance.cursor.scope);
                        let Ok(orders) = (if scope.is_empty() {
                            serde_json::to_string(&(order_attribution, acts, grants))
                        } else {
                            serde_json::to_string(&(order_attribution, acts, grants, scope))
                        }) else {
                            return rejected();
                        };
                        Receipt::StagedDecision {
                            digest: tape::blob::sha256_bytes(payload), clients,
                            cursor: Box::new(issuance.cursor), orders,
                        }
                    }
                    _ => rejected(),
                }
            }
            Record::EconomicDecision { schema: tape::record::ECONOMIC_BLOB_SCHEMA, .. } => Receipt::EconomicDecision,
            Record::EconomicDecision { payload, .. } => Receipt::RejectedDecision { payload: payload.clone() },
            Record::Word { .. } => Receipt::Word,
            Record::Stopped { reason } => Receipt::Stopped {
                reason: reason.clone(),
            },
        }
    }
}

/// What one receipt was, to everyone but the process that decoded it.
#[derive(Clone, PartialEq, Eq)]
pub struct Step {
    /// What the record was.
    pub receipt: Receipt,
    /// Every call the receipt made into the world state, in order.
    pub transition: Transition,
    /// The transport fields of the one named regular print on this receipt, when it is one.
    pub trade: Option<TradeDelivery>,
    pub reportable: Option<ReportablePrint>,
    pub bulletins: Vec<Bulletin>,
    /// The rows of capture's own latency report, when the receipt is one.
    pub latency: Vec<LatencyRow>,
    /// The route observations of that report.
    pub routes: Vec<Route>,
    /// Why the receipt, or part of it, could not be read. It is carried so that a failure in the
    /// one process that decodes is known to every process that does not.
    pub decode_error: Option<DecodeError>,
    /// Only a verified joint manifest is a candidate for prospective grading.
    pub forecast_receipt: Option<([u8; 32], u64)>,
    /// The binding that read the receipt, when it is an inbound frame its run's declarations
    /// bind: every event it yielded was stated through it, so two sources' statements of one
    /// subject stay two histories.
    pub stated_by: Option<codec::StatedBy>,
    /// Whether the receipt is an inbound frame its venue sends alike to everyone who asks, as the
    /// one process that held its bytes judged it, so no follower re-decides it.
    pub public: bool,
    /// The account-history request the receipt states capture sent, as the history compiler read
    /// it: what a follower times a request's reply from, with no bytes of the request in hand.
    pub requests: Vec<RequestWitness>,
}

impl Step {
    fn of(receipt: Receipt, outcome: FoldOutcome) -> Step {
        let FoldOutcome {
            trade,
            reportable,
            cut: _,
            stamp: _,
            transition,
            events: _,
            observations: _,
            bulletins,
            decode_error,
            forecast_receipt,
            latency,
            routes,
            requests,
            stated_by,
            public,
        } = outcome;
        Step {
            receipt,
            transition,
            trade,
            reportable,
            bulletins,
            latency,
            routes,
            decode_error,
            forecast_receipt,
            stated_by,
            public,
            requests,
        }
    }

    /// The receipt's sequence number.
    pub fn cut(&self) -> u64 {
        self.transition.cut
    }
}

/// A step as its publisher published it: the step, and the chain's digest through it.
#[derive(Clone, PartialEq, Eq)]
pub struct Published {
    pub step: Step,
    /// The digest of the bytes of every step from the tape's first record through this one:
    /// SHA-256 over the digest before this step (32 zero bytes before the first) and this
    /// step's bytes. The bytes are the form of one build, so the chain is equal between two
    /// folds exactly when the tape and the build are.
    pub chain: [u8; 32],
}

fn link(before: &[u8; 32], step: &[u8]) -> [u8; 32] {
    let mut digest = Sha256::new();
    digest.update(before);
    digest.update(step);
    digest.finalize()
}

fn put_tag(present: bool, out: &mut Vec<u8>) {
    out.push(u8::from(present));
}

fn take_tag(input: &mut Input<'_>, reading: &'static str) -> Result<bool, Malformed> {
    match u8::decode(input)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(Malformed { reading }),
    }
}

// The types of `codec` a step carries are stated here, field by field, because the form's trait
// is `view`'s and the types are `codec`'s. Each pattern names every field, so a field added to
// one of them stops the build here.
impl Encoded for Receipt {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Receipt::Began {
                run_id,
                monotonic_clock,
                binary_sha256,
            } => {
                out.push(0);
                run_id.encode(out);
                monotonic_clock.encode(out);
                binary_sha256.encode(out);
            }
            Receipt::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
            } => {
                out.push(1);
                stream_id.encode(out);
                origin.encode(out);
                channel.encode(out);
                account.encode(out);
                out.push(match direction {
                    Direction::In => 0,
                    Direction::Out => 1,
                });
                kind.encode(out);
            }
            Receipt::OrderIntent => out.push(2),
            Receipt::OrderOutcome => out.push(3),
            Receipt::Forecast => out.push(4),
            Receipt::EconomicDecision => out.push(5),
            Receipt::Word => out.push(6),
            Receipt::Stopped { reason } => {
                out.push(7);
                reason.encode(out);
            }
            Receipt::StagedDecision { digest, clients, orders, cursor } => {
                out.push(8);
                digest.encode(out);
                clients.encode(out);
                orders.encode(out);
                cursor.encode(out);
            }
            Receipt::RetainedDecision => {
                out.push(9);
            }
            Receipt::GrantActivation { payload } => {
                out.push(10);
                payload.encode(out);
            }
            Receipt::RejectedDecision { payload } => {
                out.push(11);
                payload.encode(out);
            }
        }
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(match u8::decode(input)? {
            0 => Receipt::Began {
                run_id: Encoded::decode(input)?,
                monotonic_clock: Encoded::decode(input)?,
                binary_sha256: Encoded::decode(input)?,
            },
            1 => Receipt::Frame {
                stream_id: Encoded::decode(input)?,
                origin: Encoded::decode(input)?,
                channel: Encoded::decode(input)?,
                account: Encoded::decode(input)?,
                direction: match u8::decode(input)? {
                    0 => Direction::In,
                    1 => Direction::Out,
                    _ => {
                        return Err(Malformed {
                            reading: "Receipt.direction",
                        })
                    }
                },
                kind: Encoded::decode(input)?,
            },
            2 => Receipt::OrderIntent,
            3 => Receipt::OrderOutcome,
            4 => Receipt::Forecast,
            5 => Receipt::EconomicDecision,
            6 => Receipt::Word,
            7 => Receipt::Stopped {
                reason: Encoded::decode(input)?,
            },
            8 => Receipt::StagedDecision {
                digest: Encoded::decode(input)?,
                clients: Encoded::decode(input)?,
                orders: Encoded::decode(input)?,
                cursor: Encoded::decode(input)?,
            },
            9 => Receipt::RetainedDecision,
            10 => Receipt::GrantActivation {
                payload: Encoded::decode(input)?,
            },
            11 => Receipt::RejectedDecision {
                payload: Encoded::decode(input)?,
            },
            _ => return Err(Malformed { reading: "Receipt" }),
        })
    }

    fn form(form: &mut Form) {
        // Every variant is stated below: one added stops the build here.
        let _ = |receipt: Receipt| match receipt {
            Receipt::Began { .. }
            | Receipt::Frame { .. }
            | Receipt::OrderIntent
            | Receipt::OrderOutcome
            | Receipt::Forecast
            | Receipt::EconomicDecision
            | Receipt::StagedDecision { .. }
            | Receipt::RetainedDecision
            | Receipt::GrantActivation { .. }
            | Receipt::RejectedDecision { .. }
            | Receipt::Word
            | Receipt::Stopped { .. } => {}
        };
        form.choice(
            std::any::type_name::<Self>(),
            vec![
                (0, "Began", vec![
                    ("run_id", variant_field(|r: Receipt| if let Receipt::Began { run_id, .. } = r { Some(run_id) } else { None })),
                    ("monotonic_clock", variant_field(|r: Receipt| if let Receipt::Began { monotonic_clock, .. } = r { Some(monotonic_clock) } else { None })),
                    ("binary_sha256", variant_field(|r: Receipt| if let Receipt::Began { binary_sha256, .. } = r { Some(binary_sha256) } else { None })),
                ]),
                (1, "Frame", vec![
                    ("stream_id", variant_field(|r: Receipt| if let Receipt::Frame { stream_id, .. } = r { Some(stream_id) } else { None })),
                    ("origin", variant_field(|r: Receipt| if let Receipt::Frame { origin, .. } = r { Some(origin) } else { None })),
                    ("channel", variant_field(|r: Receipt| if let Receipt::Frame { channel, .. } = r { Some(channel) } else { None })),
                    ("account", variant_field(|r: Receipt| if let Receipt::Frame { account, .. } = r { Some(account) } else { None })),
                    ("direction", |form: &mut Form| form.word("u8: 0 in, 1 out")),
                    ("kind", variant_field(|r: Receipt| if let Receipt::Frame { kind, .. } = r { Some(kind) } else { None })),
                ]),
                (2, "OrderIntent", Vec::new()),
                (3, "OrderOutcome", Vec::new()),
                (4, "Forecast", Vec::new()),
                (5, "EconomicDecision", Vec::new()),
                (6, "Word", Vec::new()),
                (7, "Stopped", vec![
                    ("reason", variant_field(|r: Receipt| if let Receipt::Stopped { reason } = r { Some(reason) } else { None })),
                ]),
                (8, "StagedDecision", vec![
                    ("digest", variant_field(|r: Receipt| if let Receipt::StagedDecision { digest, .. } = r { Some(digest) } else { None })),
                    ("clients", variant_field(|r: Receipt| if let Receipt::StagedDecision { clients, .. } = r { Some(clients) } else { None })),
                    ("orders", variant_field(|r: Receipt| if let Receipt::StagedDecision { orders, .. } = r { Some(orders) } else { None })),
                    ("cursor", variant_field(|r: Receipt| if let Receipt::StagedDecision { cursor, .. } = r { Some(cursor) } else { None })),
                ]),
                (9, "RetainedDecision", Vec::new()),
                (10, "GrantActivation", vec![
                    ("payload", variant_field(|r: Receipt| if let Receipt::GrantActivation { payload } = r { Some(payload) } else { None })),
                ]),
                (11, "RejectedDecision", vec![
                    ("payload", variant_field(|r: Receipt| if let Receipt::RejectedDecision { payload } = r { Some(payload) } else { None })),
                ]),
            ],
        );
    }
}

impl Encoded for LatencyRow {
    fn encode(&self, out: &mut Vec<u8>) {
        let LatencyRow {
            origin,
            path,
            count,
            p50_ns,
            p99_ns,
            p999_ns,
            max_ns,
        } = self;
        origin.encode(out);
        path.encode(out);
        count.encode(out);
        p50_ns.encode(out);
        p99_ns.encode(out);
        p999_ns.encode(out);
        max_ns.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(LatencyRow {
            origin: Encoded::decode(input)?,
            path: Encoded::decode(input)?,
            count: Encoded::decode(input)?,
            p50_ns: Encoded::decode(input)?,
            p99_ns: Encoded::decode(input)?,
            p999_ns: Encoded::decode(input)?,
            max_ns: Encoded::decode(input)?,
        })
    }

    fn form(form: &mut Form) {
        // Every field is stated below: one added stops the build here.
        let _ = |row: LatencyRow| {
            let LatencyRow { origin: _, path: _, count: _, p50_ns: _, p99_ns: _, p999_ns: _, max_ns: _ } = row;
        };
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("origin", field(|r: LatencyRow| r.origin)),
                ("path", field(|r: LatencyRow| r.path)),
                ("count", field(|r: LatencyRow| r.count)),
                ("p50_ns", field(|r: LatencyRow| r.p50_ns)),
                ("p99_ns", field(|r: LatencyRow| r.p99_ns)),
                ("p999_ns", field(|r: LatencyRow| r.p999_ns)),
                ("max_ns", field(|r: LatencyRow| r.max_ns)),
            ],
        );
    }
}

impl Encoded for RequestWitness {
    fn encode(&self, out: &mut Vec<u8>) {
        let RequestWitness {
            stream_id,
            origin,
            account,
            channel,
        } = self;
        stream_id.encode(out);
        origin.encode(out);
        account.encode(out);
        channel.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(RequestWitness {
            stream_id: Encoded::decode(input)?,
            origin: Encoded::decode(input)?,
            account: Encoded::decode(input)?,
            channel: Encoded::decode(input)?,
        })
    }

    fn form(form: &mut Form) {
        // Every field is stated below: one added stops the build here.
        let _ = |witness: RequestWitness| {
            let RequestWitness { stream_id: _, origin: _, account: _, channel: _ } = witness;
        };
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("stream_id", field(|w: RequestWitness| w.stream_id)),
                ("origin", field(|w: RequestWitness| w.origin)),
                ("account", field(|w: RequestWitness| w.account)),
                ("channel", field(|w: RequestWitness| w.channel)),
            ],
        );
    }
}

impl Encoded for Route {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Route::TcpRoundTrip {
                origin,
                endpoint,
                stream_id,
                kernel_stamps,
                sampled_ns,
                smoothed_ns,
                variation_ns,
                least_ns,
            } => {
                out.push(0);
                origin.encode(out);
                endpoint.encode(out);
                stream_id.encode(out);
                kernel_stamps.encode(out);
                sampled_ns.encode(out);
                smoothed_ns.encode(out);
                variation_ns.encode(out);
                least_ns.encode(out);
            }
            Route::OrderRoundTrip {
                origin,
                client_order_id,
                intent_seq,
                write_start_ns,
                write_end_ns,
                flushed,
                receive_ns,
            } => {
                out.push(1);
                origin.encode(out);
                client_order_id.encode(out);
                intent_seq.encode(out);
                write_start_ns.encode(out);
                write_end_ns.encode(out);
                flushed.encode(out);
                receive_ns.encode(out);
            }
            Route::ReportedOrder {
                origin,
                endpoint,
                client_order_id,
                send_ns,
                receive_ns,
                send_wall_ns,
                receive_wall_ns,
                venue_wall_ns,
                field,
                precision_ns,
                offset_ns,
                uncertainty_ns,
                venue_error_ns,
            } => {
                out.push(2);
                origin.encode(out);
                endpoint.encode(out);
                client_order_id.encode(out);
                send_ns.encode(out);
                receive_ns.encode(out);
                send_wall_ns.encode(out);
                receive_wall_ns.encode(out);
                venue_wall_ns.encode(out);
                field.encode(out);
                precision_ns.encode(out);
                offset_ns.encode(out);
                uncertainty_ns.encode(out);
                venue_error_ns.encode(out);
            }
        }
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match u8::decode(input)? {
            0 => Ok(Route::TcpRoundTrip {
                origin: Encoded::decode(input)?,
                endpoint: Encoded::decode(input)?,
                stream_id: Encoded::decode(input)?,
                kernel_stamps: Encoded::decode(input)?,
                sampled_ns: Encoded::decode(input)?,
                smoothed_ns: Encoded::decode(input)?,
                variation_ns: Encoded::decode(input)?,
                least_ns: Encoded::decode(input)?,
            }),
            1 => Ok(Route::OrderRoundTrip {
                origin: Encoded::decode(input)?,
                client_order_id: Encoded::decode(input)?,
                intent_seq: Encoded::decode(input)?,
                write_start_ns: Encoded::decode(input)?,
                write_end_ns: Encoded::decode(input)?,
                flushed: Encoded::decode(input)?,
                receive_ns: Encoded::decode(input)?,
            }),
            2 => Ok(Route::ReportedOrder {
                origin: Encoded::decode(input)?,
                endpoint: Encoded::decode(input)?,
                client_order_id: Encoded::decode(input)?,
                send_ns: Encoded::decode(input)?,
                receive_ns: Encoded::decode(input)?,
                send_wall_ns: Encoded::decode(input)?,
                receive_wall_ns: Encoded::decode(input)?,
                venue_wall_ns: Encoded::decode(input)?,
                field: Encoded::decode(input)?,
                precision_ns: Encoded::decode(input)?,
                offset_ns: Encoded::decode(input)?,
                uncertainty_ns: Encoded::decode(input)?,
                venue_error_ns: Encoded::decode(input)?,
            }),
            _ => Err(Malformed { reading: "Route" }),
        }
    }

    fn form(form: &mut Form) {
        let _ = |route: Route| match route {
            Route::TcpRoundTrip { .. } | Route::OrderRoundTrip { .. } | Route::ReportedOrder { .. } => {}
        };
        form.choice(
            std::any::type_name::<Self>(),
            vec![
                (0, "TcpRoundTrip", vec![
                    ("origin", variant_field(|r: Route| if let Route::TcpRoundTrip { origin, .. } = r { Some(origin) } else { None })),
                    ("endpoint", variant_field(|r: Route| if let Route::TcpRoundTrip { endpoint, .. } = r { Some(endpoint) } else { None })),
                    ("stream_id", variant_field(|r: Route| if let Route::TcpRoundTrip { stream_id, .. } = r { Some(stream_id) } else { None })),
                    ("kernel_stamps", variant_field(|r: Route| if let Route::TcpRoundTrip { kernel_stamps, .. } = r { Some(kernel_stamps) } else { None })),
                    ("sampled_ns", variant_field(|r: Route| if let Route::TcpRoundTrip { sampled_ns, .. } = r { Some(sampled_ns) } else { None })),
                    ("smoothed_ns", variant_field(|r: Route| if let Route::TcpRoundTrip { smoothed_ns, .. } = r { Some(smoothed_ns) } else { None })),
                    ("variation_ns", variant_field(|r: Route| if let Route::TcpRoundTrip { variation_ns, .. } = r { Some(variation_ns) } else { None })),
                    ("least_ns", variant_field(|r: Route| if let Route::TcpRoundTrip { least_ns, .. } = r { Some(least_ns) } else { None })),
                ]),
                (1, "OrderRoundTrip", vec![
                    ("origin", variant_field(|r: Route| if let Route::OrderRoundTrip { origin, .. } = r { Some(origin) } else { None })),
                    ("client_order_id", variant_field(|r: Route| if let Route::OrderRoundTrip { client_order_id, .. } = r { Some(client_order_id) } else { None })),
                    ("intent_seq", variant_field(|r: Route| if let Route::OrderRoundTrip { intent_seq, .. } = r { Some(intent_seq) } else { None })),
                    ("write_start_ns", variant_field(|r: Route| if let Route::OrderRoundTrip { write_start_ns, .. } = r { Some(write_start_ns) } else { None })),
                    ("write_end_ns", variant_field(|r: Route| if let Route::OrderRoundTrip { write_end_ns, .. } = r { Some(write_end_ns) } else { None })),
                    ("flushed", variant_field(|r: Route| if let Route::OrderRoundTrip { flushed, .. } = r { Some(flushed) } else { None })),
                    ("receive_ns", variant_field(|r: Route| if let Route::OrderRoundTrip { receive_ns, .. } = r { Some(receive_ns) } else { None })),
                ]),
                (2, "ReportedOrder", vec![
                    ("origin", variant_field(|r: Route| if let Route::ReportedOrder { origin, .. } = r { Some(origin) } else { None })),
                    ("endpoint", variant_field(|r: Route| if let Route::ReportedOrder { endpoint, .. } = r { Some(endpoint) } else { None })),
                    ("client_order_id", variant_field(|r: Route| if let Route::ReportedOrder { client_order_id, .. } = r { Some(client_order_id) } else { None })),
                    ("send_ns", variant_field(|r: Route| if let Route::ReportedOrder { send_ns, .. } = r { Some(send_ns) } else { None })),
                    ("receive_ns", variant_field(|r: Route| if let Route::ReportedOrder { receive_ns, .. } = r { Some(receive_ns) } else { None })),
                    ("send_wall_ns", variant_field(|r: Route| if let Route::ReportedOrder { send_wall_ns, .. } = r { Some(send_wall_ns) } else { None })),
                    ("receive_wall_ns", variant_field(|r: Route| if let Route::ReportedOrder { receive_wall_ns, .. } = r { Some(receive_wall_ns) } else { None })),
                    ("venue_wall_ns", variant_field(|r: Route| if let Route::ReportedOrder { venue_wall_ns, .. } = r { Some(venue_wall_ns) } else { None })),
                    ("field", variant_field(|r: Route| if let Route::ReportedOrder { field, .. } = r { Some(field) } else { None })),
                    ("precision_ns", variant_field(|r: Route| if let Route::ReportedOrder { precision_ns, .. } = r { Some(precision_ns) } else { None })),
                    ("offset_ns", variant_field(|r: Route| if let Route::ReportedOrder { offset_ns, .. } = r { Some(offset_ns) } else { None })),
                    ("uncertainty_ns", variant_field(|r: Route| if let Route::ReportedOrder { uncertainty_ns, .. } = r { Some(uncertainty_ns) } else { None })),
                    ("venue_error_ns", variant_field(|r: Route| if let Route::ReportedOrder { venue_error_ns, .. } = r { Some(venue_error_ns) } else { None })),
                ]),
            ],
        );
    }
}

impl Encoded for Step {
    fn encode(&self, out: &mut Vec<u8>) {
        let Step {
            receipt,
            transition,
            trade,
            reportable,
            bulletins,
            latency,
            routes,
            decode_error,
            forecast_receipt,
            stated_by,
            public,
            requests,
        } = self;
        receipt.encode(out);
        transition.encode(out);
        put_tag(trade.is_some(), out);
        if let Some(TradeDelivery {
            stream,
            sid,
            sequence,
            event_wall_ns,
            sending_wall_ns,
            resolution_ns,
        }) = trade
        {
            stream.encode(out);
            sid.encode(out);
            sequence.encode(out);
            event_wall_ns.encode(out);
            sending_wall_ns.encode(out);
            resolution_ns.encode(out);
        }
        put_tag(reportable.is_some(), out);
        if let Some(ReportablePrint {
            stream,
            request,
            event_wall_ns,
            resolution_ns,
        }) = reportable
        {
            stream.encode(out);
            request.encode(out);
            event_wall_ns.encode(out);
            resolution_ns.encode(out);
        }
        bulletins.encode(out);
        latency.encode(out);
        routes.encode(out);
        put_tag(decode_error.is_some(), out);
        if let Some(DecodeError {
            origin,
            channel,
            detail,
        }) = decode_error
        {
            origin.encode(out);
            channel.encode(out);
            detail.encode(out);
        }
        forecast_receipt.encode(out);
        put_tag(stated_by.is_some(), out);
        if let Some(codec::StatedBy {
            origin,
            grammar,
            reader,
        }) = stated_by
        {
            origin.encode(out);
            grammar.encode(out);
            reader.encode(out);
        }
        public.encode(out);
        requests.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let receipt = Receipt::decode(input)?;
        let transition = Transition::decode(input)?;
        let trade = if take_tag(input, "Step.trade")? {
            Some(TradeDelivery {
                stream: Encoded::decode(input)?,
                sid: Encoded::decode(input)?,
                sequence: Encoded::decode(input)?,
                event_wall_ns: Encoded::decode(input)?,
                sending_wall_ns: Encoded::decode(input)?,
                resolution_ns: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let reportable = if take_tag(input, "Step.reportable")? {
            Some(ReportablePrint {
                stream: Encoded::decode(input)?,
                request: Encoded::decode(input)?,
                event_wall_ns: Encoded::decode(input)?,
                resolution_ns: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let bulletins = Encoded::decode(input)?;
        let latency = Encoded::decode(input)?;
        let routes = Encoded::decode(input)?;
        let decode_error = if take_tag(input, "Step.decode_error")? {
            Some(DecodeError {
                origin: Encoded::decode(input)?,
                channel: Encoded::decode(input)?,
                detail: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let forecast_receipt = Encoded::decode(input)?;
        let stated_by = if take_tag(input, "Step.stated_by")? {
            Some(codec::StatedBy {
                origin: Encoded::decode(input)?,
                grammar: Encoded::decode(input)?,
                reader: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let public = Encoded::decode(input)?;
        let requests = Encoded::decode(input)?;
        Ok(Step {
            receipt,
            transition,
            trade,
            reportable,
            bulletins,
            latency,
            routes,
            decode_error,
            forecast_receipt,
            stated_by,
            public,
            requests,
        })
    }

    fn form(form: &mut Form) {
        // Every field is stated below, and each of codec's types it carries inline: one added
        // stops the build here.
        let _ = |step: Step| {
            let Step {
                receipt: _,
                transition: _,
                trade,
                reportable,
                bulletins: _,
                latency: _,
                routes: _,
                decode_error,
                forecast_receipt: _,
                stated_by,
                public: _,
                requests: _,
            } = step;
            if let Some(TradeDelivery { stream: _, sid: _, sequence: _, event_wall_ns: _, sending_wall_ns: _, resolution_ns: _ }) = trade {}
            if let Some(ReportablePrint { stream: _, request: _, event_wall_ns: _, resolution_ns: _ }) = reportable {}
            if let Some(DecodeError { origin: _, channel: _, detail: _ }) = decode_error {}
            if let Some(codec::StatedBy { origin: _, grammar: _, reader: _ }) = stated_by {}
        };
        fn trade(form: &mut Form) {
            form.word("option(");
            form.record(
                std::any::type_name::<TradeDelivery>(),
                vec![
                    ("stream", field(|t: TradeDelivery| t.stream)),
                    ("sid", field(|t: TradeDelivery| t.sid)),
                    ("sequence", field(|t: TradeDelivery| t.sequence)),
                    ("event_wall_ns", field(|t: TradeDelivery| t.event_wall_ns)),
                    ("sending_wall_ns", field(|t: TradeDelivery| t.sending_wall_ns)),
                    ("resolution_ns", field(|t: TradeDelivery| t.resolution_ns)),
                ],
            );
            form.word(")");
        }
        fn reportable(form: &mut Form) {
            form.word("option(");
            form.record(
                std::any::type_name::<ReportablePrint>(),
                vec![
                    ("stream", field(|r: ReportablePrint| r.stream)),
                    ("request", field(|r: ReportablePrint| r.request)),
                    ("event_wall_ns", field(|r: ReportablePrint| r.event_wall_ns)),
                    ("resolution_ns", field(|r: ReportablePrint| r.resolution_ns)),
                ],
            );
            form.word(")");
        }
        fn decode_error(form: &mut Form) {
            form.word("option(");
            form.record(
                std::any::type_name::<DecodeError>(),
                vec![
                    ("origin", field(|e: DecodeError| e.origin)),
                    ("channel", field(|e: DecodeError| e.channel)),
                    ("detail", field(|e: DecodeError| e.detail)),
                ],
            );
            form.word(")");
        }
        fn stated_by(form: &mut Form) {
            form.word("option(");
            form.record(
                std::any::type_name::<codec::StatedBy>(),
                vec![
                    ("origin", field(|b: codec::StatedBy| b.origin)),
                    ("grammar", field(|b: codec::StatedBy| b.grammar)),
                    ("reader", field(|b: codec::StatedBy| b.reader)),
                ],
            );
            form.word(")");
        }
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("receipt", field(|s: Step| s.receipt)),
                ("transition", field(|s: Step| s.transition)),
                ("trade", trade),
                ("reportable", reportable),
                ("bulletins", field(|s: Step| s.bulletins)),
                ("latency", field(|s: Step| s.latency)),
                ("routes", field(|s: Step| s.routes)),
                ("decode_error", decode_error),
                ("forecast_receipt", field(|s: Step| s.forecast_receipt)),
                ("stated_by", stated_by),
                ("public", field(|s: Step| s.public)),
                ("requests", field(|s: Step| s.requests)),
            ],
        );
    }
}

/// The one fold of a tape, and where its steps go.
pub struct Publisher {
    fold: Fold,
    /// One past the last receipt taken: folded, or passed over where the fold does not read it.
    taken: u64,
    /// The chain's digest through the last receipt folded.
    chain: [u8; 32],
    ring: Option<RingWriter>,
    locals: Vec<mpsc::SyncSender<Arc<Published>>>,
    bytes: Vec<u8>,
}

impl Publisher {
    /// Publish what `fold` does from here on. Followers made before the fold takes its first
    /// receipt see every step.
    pub fn new(fold: Fold) -> Publisher {
        Publisher {
            fold,
            taken: 0,
            chain: [0; 32],
            ring: None,
            locals: Vec::new(),
            bytes: Vec::new(),
        }
    }

    /// The publisher's own world state.
    pub fn view(&self) -> &View {
        self.fold.view()
    }

    /// The publisher's ledger view and market.
    pub fn folded(&self) -> &Folded {
        self.fold.folded()
    }

    /// The publisher's ledger view and market, taken whole: what a follower restarted from a
    /// store holds ([`crate::ops::restore_dir`], then [`Replica::of`]), with no second copy made.
    pub fn into_folded(mut self) -> Folded {
        std::mem::take(self.fold.folded_mut())
    }

    /// One past the last receipt taken: the state holds every receipt before this one, each
    /// folded or, where the fold does not read it ([`Fold::reads`]), passed over unchanged.
    pub fn taken(&self) -> u64 {
        self.taken
    }

    /// Every receipt before `through` has been read, and none since the last one folded is this
    /// publisher's: a fold that takes only some receipts ([`crate::split`]) passes the rest. The
    /// state then holds every receipt before `through`, so a read due there is answered as it
    /// stands, without waiting for the next receipt that is the fold's. Never moves back.
    pub fn pass(&mut self, through: u64) {
        if through > self.taken {
            self.taken = through;
            if let Some(ring) = &mut self.ring {
                ring.pass(through);
            }
        }
    }

    /// The chain's digest through the last receipt folded.
    pub fn chain(&self) -> [u8; 32] {
        self.chain
    }

    pub fn fold(&self) -> &Fold {
        &self.fold
    }

    pub(crate) fn fold_mut(&mut self) -> &mut Fold {
        &mut self.fold
    }

    /// Set where this publisher stands: one past the last receipt taken, and the chain through
    /// it. A restart from a store ([`crate::ops::restore`]) applies the stored receipts to the
    /// fold and then stands the publisher where the last of them left it.
    pub(crate) fn restore_position(&mut self, taken: u64, chain: [u8; 32]) {
        self.taken = taken;
        self.chain = chain;
    }

    /// This publisher at its cut, as bytes: one past the last receipt it folded, the chain's
    /// digest through it, and the fold's state ([`Fold::snapshot`]). A publisher made from them
    /// by [`Self::resume`] publishes, for every later receipt, the step and the chain this one
    /// would. The ring and the local followers are where steps go, not state, and are made
    /// again on the resumed publisher.
    pub fn snapshot(&self) -> Result<Vec<u8>, crate::fold::SessionElsewhere> {
        let Publisher {
            fold,
            taken,
            chain,
            ring: _,
            locals: _,
            bytes: _,
        } = self;
        let mut carried = Vec::new();
        fold.carried(&mut carried)?;
        Ok(snapshot_of(*taken, chain, fold.folded(), &carried))
    }

    /// The form of what [`Self::snapshot`] writes, in its order.
    pub fn snapshot_form(form: &mut Form) {
        form.record(
            "intake::bus::Publisher::snapshot",
            vec![
                ("taken", field(|publisher: Publisher| publisher.taken)),
                ("chain", field(|publisher: Publisher| publisher.chain)),
                ("fold", Fold::snapshot_form),
            ],
        );
    }

    /// The publisher a [`Self::snapshot`] states, its fold reading governing bodies from
    /// `blob_store`. Bytes that are not a snapshot's whole form are refused.
    pub fn resume(bytes: &[u8], blob_store: Option<BlobStore>) -> Result<Publisher, Malformed> {
        let mut input = Input::new(bytes);
        let taken = u64::decode(&mut input)?;
        let chain = <[u8; 32]>::decode(&mut input)?;
        let fold = Fold::resume_from(&mut input, blob_store)?;
        if !input.is_empty() {
            return view::encoding::malformed("bytes after the publisher");
        }
        Ok(Publisher {
            fold,
            taken,
            chain,
            ring: None,
            locals: Vec::new(),
            bytes: Vec::new(),
        })
    }

    /// Create the ring at `path`, `capacity` bytes of steps, for followers in other processes.
    /// Its first step is the one at `first`: steps this publisher takes before that one (a
    /// tape's earlier runs, read back at start) are folded and not put on the ring, and every
    /// step from `first` on is, with none skipped. `writer` names this run, so a follower of an
    /// earlier run's ring can tell the ring was replaced. The ring states the forms of its steps
    /// ([`forms`]) for its followers to check.
    pub fn ring(&mut self, path: &Path, capacity: u64, writer: u64, first: u64) -> io::Result<()> {
        if first < self.taken {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "the ring's first step is one the fold has already taken",
            ));
        }
        let mut preamble = Vec::new();
        // The steps' forms, whether they carry every plane's observations, and the one plane
        // they are of, where the fold reads one: a follower replicates that plane's state.
        let plane = self.fold.plane().map(|plane| crate::ops::plane_name(plane).to_owned());
        (forms(), self.fold.full_observations(), plane).encode(&mut preamble);
        self.ring = Some(RingWriter::create(path, capacity, writer, first, &preamble)?);
        Ok(())
    }

    /// A follower in this process, from the next step on. It is never skipped past a step:
    /// it holds at most `bound` steps it has not taken, and a publisher with one more to hand it
    /// waits for it to take one.
    pub fn local(&mut self, bound: usize) -> Local {
        let (tx, rx) = mpsc::sync_channel(bound);
        self.locals.push(tx);
        Local { rx }
    }

    /// Take one receipt: fold it and publish its step, or, where the fold does not read it
    /// ([`Fold::reads`]), pass over it. A receipt passed over changes nothing the fold holds, so
    /// it has no step and the chain stands; a fold of one plane steps only on its plane's
    /// receipts. The rule is the fold's session's, carried in its state, so a publisher resumed
    /// from any snapshot or store of this one takes each later receipt as this one would.
    pub fn take(&mut self, env: &Envelope) -> io::Result<Option<Arc<Published>>> {
        if !self.fold.reads(env) {
            self.pass(env.seq.0 + 1);
            return Ok(None);
        }
        let receipt = Receipt::of(&env.record);
        let outcome = self.fold.take(env);
        self.publish(receipt, outcome).map(Some)
    }

    /// Fold one receipt whose frame was decoded off this thread, and publish its step: the
    /// step [`Self::take`] would publish ([`Fold::take_predecoded`]).
    pub fn take_predecoded(
        &mut self,
        env: &Envelope,
        predecoded: Option<codec::Predecoded>,
    ) -> io::Result<Arc<Published>> {
        let receipt = Receipt::of(&env.record);
        let outcome = self.fold.take_predecoded(env, predecoded);
        self.publish(receipt, outcome)
    }

    /// Fold one receipt the session stage has already read, and publish its step: the step
    /// [`Self::take`] would publish ([`Fold::take_sessioned`]).
    pub fn take_sessioned(
        &mut self,
        env: &Envelope,
        sessioned: crate::Sessioned,
    ) -> io::Result<Arc<Published>> {
        let receipt = Receipt::of(&env.record);
        let outcome = self
            .fold
            .take_sessioned(env, sessioned)
            .map_err(io::Error::other)?;
        self.publish(receipt, outcome)
    }

    /// Hand the fold's session to a stage that reads each receipt ahead of the fold
    /// ([`Fold::take_session`]).
    pub fn take_session(&mut self) -> crate::Session {
        self.fold.take_session()
    }

    /// The reader bindings the fold is reading the current run with: what a frame handed out
    /// now would be decoded through.
    pub fn codecs(&self) -> &Arc<codec::Codecs> {
        self.fold.codecs()
    }

    /// Fold one receipt whose books a lane already decoded, and publish its step.
    pub fn take_prepared(&mut self, prepared: Prepared) -> io::Result<Arc<Published>> {
        let receipt = Receipt::of(&prepared.envelope().record);
        let outcome = self
            .fold
            .take_prepared(prepared)
            .map_err(io::Error::other)?;
        self.publish(receipt, outcome)
    }

    fn publish(&mut self, receipt: Receipt, outcome: FoldOutcome) -> io::Result<Arc<Published>> {
        self.taken = outcome.transition.cut + 1;
        publish_step(&mut self.chain, &mut self.bytes, &mut self.ring, &mut self.locals, receipt, outcome)
    }

    /// Fold one receipt the session stage has already read, without publishing its step: the
    /// receipt and the fold's outcome, for a [`Publication`] on another thread to publish in this
    /// order. The fold counts the receipt as taken.
    pub fn take_sessioned_unpublished(
        &mut self,
        env: &Envelope,
        sessioned: crate::Sessioned,
    ) -> io::Result<(Receipt, FoldOutcome)> {
        let receipt = Receipt::of(&env.record);
        let outcome = self
            .fold
            .take_sessioned(env, sessioned)
            .map_err(io::Error::other)?;
        self.taken = outcome.transition.cut + 1;
        Ok((receipt, outcome))
    }

    /// Fold one receipt whose frame was decoded off this thread, without publishing its step: the
    /// receipt and the fold's outcome, for a [`Publication`] on another thread to publish in this
    /// order ([`Self::take_predecoded`] publishes it here). The fold counts the receipt as taken.
    pub fn take_predecoded_unpublished(
        &mut self,
        env: &Envelope,
        predecoded: Option<codec::Predecoded>,
    ) -> (Receipt, FoldOutcome) {
        let receipt = Receipt::of(&env.record);
        let outcome = self.fold.take_predecoded(env, predecoded);
        self.taken = outcome.transition.cut + 1;
        (receipt, outcome)
    }

    /// Hand the fold's market to a lane that applies the market halves of every step published
    /// from the next one on ([`Fold::hand_market_to_lane`]).
    pub fn hand_market_to_lane(&mut self) -> Arc<crate::lane::MarketLane> {
        self.fold.hand_market_to_lane(self.taken)
    }

    /// Take the market back from its lane ([`Fold::take_market_back`]).
    pub fn take_market_back(&mut self) {
        self.fold.take_market_back();
    }

    /// Run `read` on the fold's state with `lane`'s market lent to it, once the lane holds every
    /// step the fold has taken.
    pub fn read_with_market<R>(&mut self, lane: &crate::lane::MarketLane, read: impl FnOnce(&Folded) -> R) -> R {
        // Passed receipts advance taken but never reach the lane. The view advances once per step.
        lane.lend(self.view().cut_u64(), self.fold.folded_mut(), read)
    }

    /// Hand publication to another thread: the chain, the ring and the followers in this process
    /// go to the returned [`Publication`], which publishes, in order, the steps this publisher
    /// folds unpublished ([`Self::take_sessioned_unpublished`]).
    pub fn publication(&mut self) -> Publication {
        Publication {
            chain: self.chain,
            ring: self.ring.take(),
            locals: std::mem::take(&mut self.locals),
            bytes: Vec::new(),
        }
    }

    /// Take publication back from a [`Publication`] that has published every step folded.
    pub fn rejoin(&mut self, publication: Publication) {
        let Publication { chain, ring, locals, bytes: _ } = publication;
        self.chain = chain;
        self.ring = ring;
        self.locals = locals;
    }
}

/// The half of a [`Publisher`] that publishes ([`Publisher::publication`]): the chain, the ring
/// and the followers in this process. It links each step into the chain, writes it to the ring
/// and hands it to the followers, in the order it is given them.
pub struct Publication {
    chain: [u8; 32],
    ring: Option<RingWriter>,
    locals: Vec<mpsc::SyncSender<Arc<Published>>>,
    bytes: Vec<u8>,
}

impl Publication {
    /// The chain's digest through the last step published.
    pub fn chain(&self) -> [u8; 32] {
        self.chain
    }

    /// The fold passed these receipts after the steps already published.
    pub fn pass(&mut self, through: u64) {
        if let Some(ring) = &mut self.ring {
            ring.pass(through);
        }
    }

    /// Publish the step a fold made of `receipt`.
    pub fn publish(&mut self, receipt: Receipt, outcome: FoldOutcome) -> io::Result<Arc<Published>> {
        publish_step(&mut self.chain, &mut self.bytes, &mut self.ring, &mut self.locals, receipt, outcome)
    }

    /// A follower in this process, from the next step published on. It is never skipped past a
    /// step: it holds at most `bound` steps it has not taken, and publication with one more to
    /// hand it waits for it to take one.
    pub fn local(&mut self, bound: usize) -> Local {
        let (tx, rx) = mpsc::sync_channel(bound);
        self.locals.push(tx);
        Local { rx }
    }

    /// Stop handing steps to the followers in this process: each sees the end once it has
    /// taken what it was handed.
    pub fn end_locals(&mut self) {
        self.locals.clear();
    }
}

/// Link one step into the chain, write it to the ring, and hand it to the local followers.
fn publish_step(
    chain: &mut [u8; 32],
    bytes: &mut Vec<u8>,
    ring: &mut Option<RingWriter>,
    locals: &mut Vec<mpsc::SyncSender<Arc<Published>>>,
    receipt: Receipt,
    outcome: FoldOutcome,
) -> io::Result<Arc<Published>> {
    if matches!(receipt, Receipt::RejectedDecision { .. }) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "malformed decision receipt"));
    }
    let step = Step::of(receipt, outcome);
    // The chain runs over every step from the tape's first, on the ring or not.
    bytes.clear();
    step.encode(bytes);
    *chain = link(chain, bytes);
    if let Some(ring) = ring {
        // Only replay from before the ring started may bypass publication.
        if step.cut() >= ring.first_seq() {
            bytes.extend_from_slice(&*chain);
            ring.publish(step.cut(), bytes)?;
        }
    }
    let published = Arc::new(Published {
        step,
        chain: *chain,
    });
    // A local follower that is gone is forgotten; one that is behind keeps everything.
    locals.retain(|tx| tx.send(Arc::clone(&published)).is_ok());
    Ok(published)
}

/// A publisher's snapshot ([`Publisher::snapshot`]) as a follower writes it: one past the last
/// receipt, the chain through it, the follower's own fold state at that cut (its ledger view and
/// market), and the fold's carried state at the same cut ([`Fold::carried`]). Where the follower's
/// state is the publisher's (it is, at the same cut) the bytes are the publisher's own, so the
/// fold's thread hands over only its carried state, and the view and market, nearly all of the
/// bytes, are encoded off that thread.
/// The forms of the steps this build puts on a ring, and reads from one: [`Step`] and every type
/// within it.
pub fn forms() -> Forms {
    Forms::of(&[Step::form])
}

pub fn snapshot_of(taken: u64, chain: &[u8; 32], folded: &Folded, carried: &[u8]) -> Vec<u8> {
    let mut market = Vec::new();
    folded.market.encode(&mut market);
    snapshot_with(taken, chain, &folded.view, &market, carried)
}

/// [`snapshot_of`] from its parts: `market` is the fold's market as [`Encoded::encode`] writes
/// it. A fold's state encodes as its view and then its market, so the bytes are the same, and
/// the market can be encoded where it is held and the view where it is.
pub fn snapshot_with(taken: u64, chain: &[u8; 32], view: &View, market: &[u8], carried: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    taken.encode(&mut out);
    chain.encode(&mut out);
    view.encode(&mut out);
    out.extend_from_slice(market);
    out.extend_from_slice(carried);
    out
}

/// The steps of a publisher in this process, in order, none skipped.
pub struct Local {
    rx: mpsc::Receiver<Arc<Published>>,
}

impl Local {
    /// The next step, waiting for it; [`Ended`] once the publisher is gone.
    pub fn recv(&self) -> Result<Arc<Published>, Ended> {
        self.rx.recv().map_err(|mpsc::RecvError| Ended)
    }

    /// The next step if one is waiting: `Ok(None)` when this follower is level with the
    /// publisher, [`Ended`] once the publisher is gone.
    pub fn try_recv(&self) -> Result<Option<Arc<Published>>, Ended> {
        match self.rx.try_recv() {
            Ok(step) => Ok(Some(step)),
            Err(mpsc::TryRecvError::Empty) => Ok(None),
            Err(mpsc::TryRecvError::Disconnected) => Err(Ended),
        }
    }
}

/// The publisher is gone: no further step will come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ended;

/// Why a replica could not apply a step. Its state is then not the publisher's, and it says so
/// instead of continuing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Diverged {
    /// The step is one the replica is already past: it holds everything before `held` and was
    /// given the step at `given`.
    OutOfOrder { held: u64, given: u64 },
    /// The publisher read a source body from the blob store and this replica could not.
    Source { cut: u64, reason: String },
}

/// A world state held by applying steps.
pub struct Replica {
    folded: Folded,
    blobs: Option<BlobStore>,
    /// One past the last step applied: the replica holds every step before this one.
    next: u64,
    /// The publisher's chain through the last step applied ([`Published::chain`]), where a chain
    /// vouches for the history the replica holds: from the tape's first receipt, from a checkpoint
    /// that names it, or step by step through a reader that linked each step to it. `None` for a
    /// state built by other means ([`Self::of`]), whose history no chain states.
    chain: Option<[u8; 32]>,
}

impl Replica {
    /// An empty world state, as the publisher's fold began, with the chain the tape starts at.
    /// `blobs` is the store the publisher reads governing bodies from; a step carries such a body
    /// as its header and digest.
    pub fn new(blobs: Option<BlobStore>) -> Replica {
        Replica {
            folded: Folded::default(),
            blobs,
            next: 0,
            chain: Some([0; 32]),
        }
    }

    /// An empty state of the one plane a publisher folds ([`crate::Fold::for_plane`]), as its
    /// fold began: custody's keeps what custody keeps ([`Folded::custody`]); every other plane's
    /// is a whole state that the plane's steps alone reach. A ring says which plane it publishes
    /// ([`Follower::plane`]), and a follower of it holds this replica's kind.
    pub fn new_for(plane: Option<codec::Plane>, blobs: Option<BlobStore>) -> Replica {
        let folded = match plane {
            Some(codec::Plane::Custody) => Folded::custody(),
            Some(codec::Plane::Catalog) => Folded { view: View::catalog(), market: view::Market::apart() },
            Some(codec::Plane::Market) | None => Folded::default(),
        };
        Replica { folded, blobs, next: 0, chain: Some([0; 32]) }
    }

    /// A world state someone else built that holds every step before `next`, to be continued by
    /// the steps from `next` on. No chain states its history ([`Self::chain`]).
    pub fn of(folded: Folded, blobs: Option<BlobStore>, next: u64) -> Replica {
        Replica {
            folded,
            blobs,
            next,
            chain: None,
        }
    }

    /// The publisher's history through `next − 1`, whose chain there is `chain`: a checkpoint's
    /// state, with the chain the checkpoint names. A reader continues it only with steps linked
    /// to that chain.
    pub fn at(folded: Folded, blobs: Option<BlobStore>, next: u64, chain: [u8; 32]) -> Replica {
        Replica {
            folded,
            blobs,
            next,
            chain: Some(chain),
        }
    }

    /// The first step this replica does not hold.
    pub fn next(&self) -> u64 {
        self.next
    }

    /// The publisher's chain through the last step this replica holds, where a chain states its
    /// history: what a reader of the publisher's steps from elsewhere (the ops store, the ring)
    /// must continue, and what a consumer records beside its own state to be paired with it.
    pub fn chain(&self) -> Option<[u8; 32]> {
        self.chain
    }

    /// The step just applied was read linked to this replica's chain, and the publisher's chain
    /// through it is `chain`. Only a reader that checked the link says so.
    pub(crate) fn linked(&mut self, chain: [u8; 32]) {
        self.chain = Some(chain);
    }

    pub fn view(&self) -> &View {
        &self.folded.view
    }

    /// The ledger view and the market this replica holds.
    pub fn folded(&self) -> &Folded {
        &self.folded
    }

    pub fn market(&self) -> &view::Market {
        &self.folded.market
    }

    /// The replica's market, taken out: the replica goes on with each step's ledger halves (its
    /// market is [`view::Market::apart`], which takes no op), and the market goes to a lane that
    /// applies the market halves.
    pub fn take_market(&mut self) -> view::Market {
        std::mem::replace(&mut self.folded.market, view::Market::apart())
    }

    /// Apply the next step to the state alone: [`Self::apply`] without the fold's outcome, for a
    /// follower that holds the state and reads nothing else of a step (a checkpoints' replica).
    pub fn advance(&mut self, step: &Step) -> Result<(), Diverged> {
        let Transition { cut, stamp, ops } = &step.transition;
        if matches!(step.receipt, Receipt::RejectedDecision { .. }) {
            return Err(Diverged::Source { cut: *cut, reason: "malformed decision receipt".into() });
        }
        if *cut < self.next {
            return Err(Diverged::OutOfOrder {
                held: self.next,
                given: *cut,
            });
        }
        // A step alone states no chain: the reader that linked it says what the chain is now.
        self.chain = None;
        for op in ops {
            if let Err(reason) = apply_recorded(&mut self.folded, *cut, *stamp, op, self.blobs.as_ref()) {
                return Err(Diverged::Source { cut: *cut, reason });
            }
        }
        self.next = *cut + 1;
        Ok(())
    }

    /// Apply the next step. What the publisher's fold returned for the receipt comes back, so a
    /// consumer written against a fold reads the same thing from a replica.
    /// The world state this replica holds.
    pub fn into_folded(self) -> Folded {
        self.folded
    }

    pub fn apply(&mut self, step: &Step) -> Result<FoldOutcome, Diverged> {
        let Transition { cut, stamp, ops } = &step.transition;
        if matches!(step.receipt, Receipt::RejectedDecision { .. }) {
            return Err(Diverged::Source { cut: *cut, reason: "malformed decision receipt".into() });
        }
        // A tape whose market segments were pruned has holes, and the publisher's fold steps
        // over them; a replica follows it across. What it cannot do is go back.
        if *cut < self.next {
            return Err(Diverged::OutOfOrder {
                held: self.next,
                given: *cut,
            });
        }
        // A step alone states no chain: the reader that linked it says what the chain is now.
        self.chain = None;
        let mut events = Vec::new();
        let mut observations = Vec::new();
        for op in ops {
            let hydrated = apply_recorded(&mut self.folded, *cut, *stamp, op, self.blobs.as_ref())
                .map_err(|reason| Diverged::Source { cut: *cut, reason })?;
            match op {
                Op::Apply { event, .. } => events.push(match hydrated {
                    Some(whole) => *whole,
                    None => event.clone(),
                }),
                Op::Observation(row) => observations.push(Arc::clone(row)),
                Op::Advance
                | Op::RetireSubscription { .. }
                | Op::RetireStreamBooks { .. }
                | Op::RetireSessionBooks
                | Op::DesignateAccount { .. }
                | Op::DecisionReceipt { .. }
                | Op::OrderEntered { .. }
                | Op::LiquidityReservation { .. }
                | Op::BindEntry { .. }
                | Op::RetireKeeperStream { .. }
                | Op::KeeperDelivery(_)
                | Op::HistoryRevision { .. }
                | Op::HistoryCoverage { .. }
                | Op::CatalogRetention { .. }
                | Op::PinListing { .. }
                | Op::OpenSet { .. } => {}
            }
        }
        self.next = *cut + 1;
        Ok(FoldOutcome {
            trade: step.trade,
            reportable: step.reportable,
            cut: *cut,
            stamp: *stamp,
            transition: step.transition.clone(),
            events,
            observations,
            bulletins: step.bulletins.clone(),
            decode_error: step.decode_error.clone(),
            forecast_receipt: step.forecast_receipt,
            latency: step.latency.clone(),
            routes: step.routes.clone(),
            requests: step.requests.clone(),
            stated_by: step.stated_by.clone(),
            public: step.public,
        })
    }
}

#[test]
fn replica_delivers_the_verified_issuer_body_and_refuses_storage_divergence() {
    use view::Event;

    let bytes = include_bytes!("../../reading/tests/fixtures/kalshi_contract_terms_BTC.pdf");
    let root = std::env::temp_dir().join(format!("semarb-replica-source-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let blobs = BlobStore::new(root.clone());
    let digest = blobs.put(bytes).unwrap();
    let frame = Envelope {
        seq: tape::record::Seq(1),
        stamp: tape::clock::Stamp { wall_ns: 1_797_134_400_000_000_000, monotonic_ns: 1 },
        record: Record::Frame {
            stream_id: 1,
            origin: "issuer".into(),
            channel: "http/governing".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: serde_json::to_vec(&serde_json::json!({
                "source_url": "https://assets.kalshi.com/contract_terms/BTC.pdf",
                "status": 200,
                "sha256_hex": tape::blob::digest_hex(&digest),
                "body_len": bytes.len(),
                "content_type": "application/pdf",
            })).unwrap(),
        },
    };
    let mut publisher = Fold::declared().unwrap();
    publisher.set_blob_store(blobs.clone());
    let step = Step::of(Receipt::of(&frame.record), publisher.take(&frame));
    let transition = &step.transition;
    let header = transition.ops.iter().find(|op| matches!(op,
        Op::Apply { event: Event::SourceServed { body: None, body_stored: true, .. }, .. }
    )).expect("compact governing header");
    let mut replica = Replica::new(Some(blobs.clone()));
    let outcome = replica.apply(&step).unwrap();
    let [Event::SourceServed { source, body: Some(body), body_stored: true, .. }] = outcome.events.as_slice()
        else { panic!("expected the hydrated governing document") };
    assert!(body.as_slice() == bytes);
    assert!(replica.view().source_resolution(source) == publisher.view().source_resolution(source));
    let path = blobs.path_for(&digest);
    // Remove the blob between the recorded op and consumption of its result.
    let mut folded = Folded::default();
    let held = apply_recorded(&mut folded, transition.cut, transition.stamp, header, Some(&blobs)).unwrap();
    std::fs::remove_file(&path).unwrap();
    assert!(matches!(held.as_deref(),
        Some(Event::SourceServed { body: Some(saved), body_stored: true, .. }) if saved == body));
    assert!(folded.view.source_resolution(source) == replica.view().source_resolution(source));
    let refused = |reason: &str| {
        let mut follower = Replica::new(Some(blobs.clone()));
        let expected = format!("governing body unavailable: sha256={} expected_bytes={} reason={reason}",
            tape::blob::digest_hex(&digest), bytes.len());
        let Err(error) = follower.apply(&step) else { panic!("accepted {reason} body") };
        assert_eq!(error, Diverged::Source { cut: transition.cut, reason: expected });
        assert!(follower.view().source_lineage(source).is_none());
    };
    refused("missing");
    let mut altered = bytes.to_vec();
    altered[0] ^= 1;
    std::fs::write(&path, altered).unwrap();
    refused("digest_mismatch");
    std::fs::remove_dir_all(root).unwrap();
}

/// A step a follower applied.
pub struct Applied {
    /// What the record was.
    pub receipt: Receipt,
    /// What the publisher's fold returned for it.
    pub outcome: FoldOutcome,
    /// The publisher's chain through this step ([`Published::chain`]).
    pub chain: [u8; 32],
}

/// What a follower found at its place in the ring.
pub enum Followed<T = Box<Applied>> {
    /// The next step, applied to the replica.
    Step(T),
    /// The follower holds everything published so far.
    Level,
    /// The publisher overwrote steps before this follower took them: the steps from `from` up
    /// to but not including `to` were not seen, and the replica is not the world state from
    /// `from` on until it is rebuilt.
    Gap { from: u64, to: u64 },
}

/// Why following stopped.
#[derive(Debug)]
pub enum Stopped {
    Ring(io::Error),
    Bytes { cut: u64, malformed: Malformed },
    /// The bytes of the step at `cut` are not the ones the publisher chained after the step
    /// before it.
    Chain { cut: u64 },
    Diverged(Diverged),
    /// A gap was reported and the replica has not been rebuilt since: it is not the world state,
    /// so no further step is applied to it.
    Gapped { from: u64, to: u64 },
    /// The ring's record at `cut` does not continue the history the replica holds: its chain
    /// through the step before is not the replica's ([`Replica::chain`]), so the replica, built
    /// from another source, is another history than the one this ring publishes.
    Joined { cut: u64 },
}

/// Whether a replica attached where the ring delivers `cut` next has missed steps, by numbers
/// alone. Numbers skip (a receipt the exact fold never reads has no step), so a replica whose
/// chain is known is judged by the chain at the first record it reads instead, and never here;
/// a replica of unknown history is judged by numbers, as the ring once numbered every receipt.
fn gap_by_numbers(replica: &Replica, cut: u64) -> Option<(u64, u64)> {
    let held = replica.next();
    (replica.chain().is_none() && cut > held).then_some((held, cut))
}

/// A replica in another process, fed from the ring.
pub struct Follower {
    ring: RingReader,
    full_observations: bool,
    /// The one plane the ring's publisher folds, where it folds one.
    plane: Option<codec::Plane>,
    replica: Replica,
    bytes: Vec<u8>,
    /// The chain through the last ring record read, once one has been.
    chain: Option<[u8; 32]>,
    gap: Option<(u64, u64)>,
    reported: bool,
}

impl Follower {
    /// The reader and writer must agree on the plane and all step forms at
    /// startup and again when the service opens its actual cursor.
    fn publication(path: &Path, preamble: &[u8]) -> io::Result<(Option<codec::Plane>, bool)> {
        let (theirs, full_observations, named): (Forms, bool, Option<String>) = decode_all(preamble)
            .map_err(|malformed| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("the ring {} states no forms of its steps ({malformed:?})", path.display()),
                )
            })?;
        let plane = match named.as_deref() {
            None => None,
            Some(name) => Some(crate::ops::plane_named(name).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("the ring {} publishes a plane this build does not know: {name:?}", path.display()),
                )
            })?),
        };
        forms().reads(&theirs).map_err(|why| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("the ring {} carries steps in forms this build does not read: {why}", path.display()),
            )
        })?;
        Ok((plane, full_observations))
    }

    /// A completed or abandoned ring file has no live writer. Do not attach a
    /// replica to its mutable cursor while waiting for a replacement.
    pub fn live_writer(path: &Path, expected: codec::Plane) -> io::Result<Option<u64>> {
        let Some((writer, bytes)) = RingReader::live_preamble(path)? else {
            return Ok(None);
        };
        let (plane, full) = Self::publication(path, &bytes)?;
        if plane != Some(expected) || full {
            return Err(io::Error::new(io::ErrorKind::InvalidData,
                format!("wrong capture plane at {}", path.display())));
        }
        Ok(Some(writer))
    }

    /// Attach to the ring at `path` and continue `replica` from it. The ring is read from the
    /// oldest step it still holds: steps the replica already has are passed over, and if the
    /// ring no longer holds the step the replica needs next, that is a gap. Where a chain states
    /// the replica's history ([`Replica::chain`]), the first step it takes must continue it
    /// ([`Stopped::Joined`]). A ring whose steps
    /// are in forms this build does not read ([`forms`], [`Forms::reads`]) is refused, with the
    /// type whose form differs.
    pub fn attach(path: &Path, replica: Replica) -> io::Result<Follower> {
        let ring = if replica.next() > 0 && replica.chain().is_some() {
            RingReader::open_at(path, replica.next())?
        } else {
            RingReader::open_retained(path)?
        };
        let (plane, full_observations) = Self::publication(path, &ring.preamble())?;
        // A replica keeps what its publisher's state keeps, or the same steps reach another state.
        if replica.folded.view.is_custody_only() != matches!(plane, Some(codec::Plane::Custody)) {
            let publishes = match plane {
                Some(plane) => format!("the {} plane's", crate::ops::plane_name(plane)),
                None => "the whole exact state's".to_owned(),
            };
            let keeps = if replica.folded.view.is_custody_only() { "custody's state" } else { "a whole state" };
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("the ring {} publishes {publishes} steps, and this replica keeps {keeps}", path.display()),
            ));
        }
        let gap = gap_by_numbers(&replica, ring.cut());
        Ok(Follower {
            ring,
            full_observations,
            plane,
            replica,
            bytes: Vec::new(),
            chain: None,
            gap,
            reported: false,
        })
    }

    pub fn view(&self) -> &View {
        self.replica.view()
    }

    /// The ledger view and the market this follower holds.
    pub fn folded(&self) -> &Folded {
        self.replica.folded()
    }

    /// The market this follower holds, to be kept from the cells ([`crate::markets::Markets::overlay`]).
    /// Capture's exact fold publishes no step of the market's ([`crate::split`]), so no step the
    /// follower takes writes it: the cells are its one writer. The ledger view is the steps' alone,
    /// and nothing else reaches it.
    pub fn market_mut(&mut self) -> &mut view::Market {
        &mut self.replica.folded.market
    }

    /// Whether the ring carries complete steps, including books and prints. A valid
    /// chain alone proves continuity only for the planes the publisher selected.
    pub fn full_observations(&self) -> bool {
        self.full_observations
    }

    /// The one plane the ring's publisher folds ([`crate::Fold::for_plane`]), where it folds one:
    /// the custody plane's ring or the catalog plane's ([`crate::ops::plane_ring`]).
    pub fn plane(&self) -> Option<codec::Plane> {
        self.plane
    }

    /// The exclusive receipt frontier proved for this replica. Coverage past
    /// the last step is usable only at the matching, uninterrupted ring cursor.
    pub fn covered(&self) -> u64 {
        if self.gap.is_none() && self.replica.next() == self.ring.cut() {
            self.ring.covered()
        } else {
            self.replica.next()
        }
    }

    /// Digest of the applied prefix, including across a sparse tail.
    pub fn chain(&self) -> Option<[u8; 32]> {
        self.replica.chain()
    }

    /// A gap detected at the first retained record has already read that
    /// record. Check its digest before making the recovered state visible.
    pub fn resume_verified(&mut self, replica: Replica) -> Result<(), Stopped> {
        let next = self.ring.cut();
        if replica.next() != next || replica.chain().is_none()
            || self.chain.is_some_and(|chain| replica.chain() != Some(chain))
        {
            return Err(Stopped::Joined { cut: next });
        }
        self.resume(replica);
        Ok(())
    }

    /// The run of the publisher this follower is attached to.
    pub fn writer(&self) -> u64 {
        self.ring.writer()
    }

    /// One past the last step the publisher has published.
    pub fn published(&self) -> u64 {
        self.ring.publisher_cut()
    }

    /// Continue from a replica rebuilt after a gap. It must hold every step before the one the
    /// ring delivers next ([`Follower::resumes_at`]), or that is a gap again; and where a chain
    /// states its history ([`Replica::chain`]), the first step it takes from the ring must continue
    /// that history, or following stops ([`Stopped::Joined`]).
    pub fn resume(&mut self, replica: Replica) {
        self.gap = gap_by_numbers(&replica, self.ring.cut());
        self.reported = false;
        self.replica = replica;
    }

    /// The replica, taken out without a copy, for a reader that repairs it elsewhere (from the ops
    /// store, [`crate::ops::Steps::open_from`]) and gives it back with [`Self::resume`]. Until then
    /// the follower holds an empty state and takes no step: it stands as gapped.
    pub fn take_replica(&mut self) -> Replica {
        self.gap = Some((0, self.ring.cut()));
        self.reported = true;
        std::mem::replace(&mut self.replica, Replica::new(None))
    }

    /// The step the ring delivers next.
    pub fn resumes_at(&self) -> u64 {
        self.ring.cut()
    }

    /// Take the next step if one is published.
    pub fn poll(&mut self) -> Result<Followed, Stopped> {
        self.step(false, Self::outcome)
    }

    /// Take the next step, sleeping until one is published.
    pub fn wait(&mut self) -> Result<Followed, Stopped> {
        self.step(true, Self::outcome)
    }

    fn outcome(replica: &mut Replica, step: Step, chain: [u8; 32]) -> Result<Box<Applied>, Diverged> {
        let outcome = replica.apply(&step)?;
        Ok(Box::new(Applied { receipt: step.receipt, outcome, chain }))
    }

    /// Follow the same verified chain for readers that only need the ledger changes.
    /// Move the transition out of the decoded step without cloning its events or bodies.
    pub fn poll_transition(&mut self) -> Result<Followed<(Transition, [u8; 32])>, Stopped> {
        self.step(false, |replica, step, chain| {
            replica.advance(&step)?;
            Ok((step.transition, chain))
        })
    }

    fn step<T>(
        &mut self,
        wait: bool,
        apply: impl FnOnce(&mut Replica, Step, [u8; 32]) -> Result<T, Diverged>,
    ) -> Result<Followed<T>, Stopped> {
        loop {
            if let Some((from, to)) = self.gap {
                if self.reported {
                    return Err(Stopped::Gapped { from, to });
                }
                self.reported = true;
                return Ok(Followed::Gap { from, to });
            }
            let found = if wait {
                self.ring.wait(&mut self.bytes)
            } else {
                self.ring.next(&mut self.bytes)
            }
            .map_err(Stopped::Ring)?;
            match found {
                Next::Idle => return Ok(Followed::Level),
                Next::Overrun { from, to } => {
                    // The records between were not read, so the next link cannot be checked.
                    self.chain = None;
                    self.gap = Some((from, to));
                }
                Next::Record { seq } => {
                    let Some((bytes, carried)) = self.bytes.split_last_chunk::<32>() else {
                        return Err(Stopped::Bytes {
                            cut: seq,
                            malformed: Malformed { reading: "chain" },
                        });
                    };
                    let chain = *carried;
                    let before = self.chain;
                    if before.is_some_and(|before| link(&before, bytes) != chain) {
                        return Err(Stopped::Chain { cut: seq });
                    }
                    self.chain = Some(chain);
                    // A step the replica already holds: it was built from a source that ran
                    // past the oldest step the ring still had.
                    if seq < self.replica.next() {
                        continue;
                    }
                    // The step continues the history the replica holds, where a chain states it:
                    // the ring's chain through the step before is the replica's, or, where the
                    // ring's record before it was not read, the step links from the replica's.
                    let held = self.replica.chain();
                    if let Some(held) = held {
                        let continues = match before {
                            Some(before) => before == held,
                            None => link(&held, bytes) == chain,
                        };
                        match (continues, before) {
                            (true, _) => {}
                            // The first record read does not link from the replica's last step:
                            // the steps between were not seen (numbers skip, so only the chain
                            // can say so). The replica is repaired from elsewhere, or rebuilt.
                            (false, None) => {
                                self.gap = Some((self.replica.next(), seq));
                                self.reported = false;
                                continue;
                            }
                            // The ring's step before this one is not the replica's last: the
                            // replica holds another history.
                            (false, Some(_)) => return Err(Stopped::Joined { cut: seq }),
                        }
                    }
                    let step: Step = decode_all(bytes).map_err(|malformed| Stopped::Bytes {
                        cut: seq,
                        malformed,
                    })?;
                    if step.cut() != seq {
                        return Err(Stopped::Chain { cut: seq });
                    }
                    let applied = apply(&mut self.replica, step, chain).map_err(Stopped::Diverged)?;
                    if held.is_some() {
                        self.replica.linked(chain);
                    }
                    return Ok(Followed::Step(applied));
                }
            }
        }
    }
}
