//! Time to a named remote event. Local wall time + the observer's UTC
//! offset and the venue stamp form a signed observation. RTT is a different
//! experiment. Neither a print nor half an RTT is an order arrival.
use intake::bus::Receipt;
use intake::Route;
use serde::Serialize;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BinaryHeap},
    num::NonZeroU64,
};
use tape::{clock::Stamp, record::Direction};
use view::{Event, Op, Transition};

#[derive(Clone)]
pub struct Sample {
    pub origin: String,
    pub cut: u64,
    pub at: Stamp,
    pub rtt_ns: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Delay {
    pub cut: u64,
    pub delta_ns: i128,
    pub clock_cut: Option<u64>,
    pub local_error_ns: Option<u64>,
    pub venue_error_ns: Option<u64>,
    pub precision_ns: u64,
}
impl Delay {
    /// Conditional on the venue's published clock. A missing venue error
    /// is not zero uncertainty; see bounded_ns for the unconditional read.
    pub fn local_interval_ns(&self) -> Option<(i128, i128)> {
        let margin = i128::from(self.local_error_ns?) + i128::from(self.precision_ns);
        Some((self.delta_ns - margin, self.delta_ns + margin))
    }
    pub fn bounded_ns(&self) -> Option<(i128, i128)> {
        let (lo, hi) = self.local_interval_ns()?;
        let e = i128::from(self.venue_error_ns?);
        Some((lo - e, hi + e))
    }
}
#[derive(Clone, Copy)]
struct Clock {
    cut: u64,
    offset: i64,
    error: u64,
}
#[derive(Clone, Default)]
struct Distribution {
    n: u64,
    values: BTreeMap<i128, u64>,
    negative: u64,
    local: u64,
    bounded: u64,
    first: Option<u64>,
    last: Option<Delay>,
}
impl Distribution {
    fn observe(&mut self, d: Delay) {
        self.n += 1;
        self.negative += u64::from(d.delta_ns < 0);
        self.local += u64::from(d.local_interval_ns().is_some());
        self.bounded += u64::from(d.bounded_ns().is_some());
        *self.values.entry(d.delta_ns).or_default() += 1;
        self.first.get_or_insert(d.cut);
        self.last = Some(d);
    }
    fn quantile(&self, percent: u64) -> Option<i128> {
        let rank = (u128::from(self.n) * u128::from(percent)).div_ceil(100);
        let mut total = 0;
        for (x, n) in &self.values {
            total += u128::from(*n);
            if total >= rank {
                return Some(*x);
            }
        }
        None
    }
    fn report(&self) -> serde_json::Value {
        serde_json::json!({"samples":self.n,"first_seq":self.first,"last":self.last,"negative":self.negative,"local_clock_bounded":self.local,"both_clocks_bounded":self.bounded,"p05_ns":self.quantile(5),"p50_ns":self.quantile(50),"p95_ns":self.quantile(95)})
    }
}
/// An order's timing as capture's latency report states it, read by the fold
/// ([`intake::Route::ReportedOrder`]).
struct Reported {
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
}
#[derive(Clone, Default)]
pub struct Routes {
    rtts: BTreeMap<String, Timings<Sample>>,
    outbound: BTreeMap<String, Timings<Delay>>,
    summaries: BTreeMap<(String, String, String, String), Distribution>,
    clock: Option<Clock>,
    censored: u64,
    invalid: u64,
    run_start: u64,
    requests: BTreeMap<(u64, String, String, String), Stamp>,
    seen: std::collections::BTreeSet<(String, String, u64)>,
}
// The delay at a historical issuance includes all measurements on that
// cut and none on later cuts. Only new reports modify the order statistic.
trait Measurement {
    fn cut(&self) -> u64;
    fn positive_ns(&self) -> Option<NonZeroU64>;
}

impl Measurement for Sample {
    fn cut(&self) -> u64 {
        self.cut
    }
    fn positive_ns(&self) -> Option<NonZeroU64> {
        NonZeroU64::new(self.rtt_ns)
    }
}

impl Measurement for Delay {
    fn cut(&self) -> u64 {
        self.cut
    }
    fn positive_ns(&self) -> Option<NonZeroU64> {
        self.local_error_ns?;
        match u64::try_from(self.delta_ns) {
            Ok(ns) => NonZeroU64::new(ns),
            Err(_) => None,
        }
    }
}

#[derive(Clone)]
struct Timings<T> {
    rows: Vec<(T, Option<NonZeroU64>)>,
    lower: BinaryHeap<NonZeroU64>,
    upper: BinaryHeap<Reverse<NonZeroU64>>,
}

impl<T> Default for Timings<T> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            lower: BinaryHeap::new(),
            upper: BinaryHeap::new(),
        }
    }
}

impl<T: Measurement> Timings<T> {
    fn push(&mut self, sample: T) -> Result<(), String> {
        if self
            .rows
            .last()
            .is_some_and(|(last, _)| last.cut() > sample.cut())
        {
            return Err("route measurement cut regression".into());
        }
        if let Some(value) = sample.positive_ns() {
            if self.lower.peek().is_none_or(|pivot| value <= *pivot) {
                self.lower.push(value);
            } else {
                self.upper.push(Reverse(value));
            }
            if self.lower.len() > self.upper.len() + 1 {
                self.upper
                    .push(Reverse(self.lower.pop().expect("larger lower half")));
            } else if self.upper.len() > self.lower.len() {
                self.lower
                    .push(self.upper.pop().expect("larger upper half").0);
            }
        }
        let median = self.lower.peek().map(|lo| {
            if self.lower.len() == self.upper.len() {
                let hi = self.upper.peek().expect("nonempty equal halves").0;
                NonZeroU64::new(lo.get().midpoint(hi.get())).expect("positive durations")
            } else {
                *lo
            }
        });
        self.rows.push((sample, median));
        Ok(())
    }

    fn median(&self, cut: u64) -> Option<u64> {
        let last = self.rows.last()?;
        let row = if last.0.cut() <= cut {
            last
        } else {
            let end = self.rows.partition_point(|(row, _)| row.cut() <= cut);
            &self.rows[end.checked_sub(1)?]
        };
        row.1.map(NonZeroU64::get)
    }
}

// The checkpoint already stores every measurement in order. Reconstruct
// the two heaps from that sequence to preserve the original payload.
impl<T: Measurement + Store> Store for Timings<T> {
    fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        self.rows.len().save(out)?;
        for (row, _) in &self.rows {
            row.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
        let mut timings = Self::default();
        for _ in 0..usize::load(input)? {
            timings.push(T::load(input)?).map_err(|_| malformed())?;
        }
        Ok(timings)
    }
}

/// Only the route statistics known strictly before a decision prefix.
/// Owned replay evidence need not clone the samples or their running heaps.
#[derive(Clone, Default)]
pub struct RoundTrips(BTreeMap<String, u64>);

impl RoundTrips {
    pub fn measured(&self, origin: &str) -> Option<u64> {
        self.0.get(origin).copied()
    }

    pub fn digest(&self) -> [u8; 32] {
        let mut hash = super::Sha256::new();
        hash.update(b"semarb:route-medians:v1");
        for (origin, ns) in &self.0 {
            super::field(&mut hash, origin.as_bytes());
            hash.update(ns.to_le_bytes());
        }
        hash.finalize()
    }
}

impl Routes {
    pub fn before(&self, next: u64) -> RoundTrips {
        RoundTrips(self.rtts.keys().filter_map(|origin| {
            let median = self.round_trip_ns(origin, next.checked_sub(1)?)?;
            Some((origin.clone(), median))
        }).collect())
    }

    /// The same tape and decoder as the training service. Report completed
    /// prefixes during an archive walk; always fail on an unintended short read.
    pub fn replay(tape: &std::path::Path, through: u64) -> Result<serde_json::Value, String> {
        let mut reader = tape::store::TapeReader::open(tape).map_err(|e| e.to_string())?;
        let mut fold = intake::Fold::with_blob_store(reader.blob_store());
        let mut routes = Self::default();
        while let Some(env) = reader.read_next().map_err(|e| e.to_string())? {
            let outcome = fold.take(&env);
            routes.observe(&Receipt::of(&env.record), &outcome)?;
            if env.seq.0 == through {
                return Ok(
                    serde_json::json!({"through":through,"at":env.stamp.wall_ns,"measurements":routes.report()}),
                );
            }
        }
        Err("recording shorter than requested timing prefix".into())
    }

    pub fn record(&mut self, sample: Sample) -> Result<(), String> {
        if sample.origin.is_empty() || sample.rtt_ns == 0 {
            return Err("unidentified or zero RTT".into());
        }
        self.rtts
            .entry(sample.origin.clone())
            .or_default()
            .push(sample)
    }
    pub fn samples(&self, origin: &str, cut: u64) -> impl Iterator<Item = &Sample> {
        self.rtts
            .get(origin)
            .into_iter()
            .flat_map(|series| series.rows.iter().map(|(s, _)| s))
            .take_while(move |s| s.cut <= cut)
    }
    pub fn arrivals(&self, origin: &str, cut: u64) -> impl Iterator<Item = &Delay> {
        self.outbound
            .get(origin)
            .into_iter()
            .flat_map(|series| series.rows.iter().map(|(s, _)| s))
            .take_while(move |s| s.cut <= cut)
    }
    pub fn arrival_ns(&self, origin: &str, cut: u64) -> Option<u64> {
        self.outbound.get(origin)?.median(cut)
    }
    pub fn round_trip_ns(&self, origin: &str, cut: u64) -> Option<u64> {
        self.rtts.get(origin)?.median(cut)
    }
    /// Register the directly observed round trip as a response horizon.
    /// No call to arrival_ns can see either one.
    pub fn horizons(&self, origin: &str, cut: u64) -> Vec<u64> {
        let mut h = Vec::new();
        if let Some(rtt) = self.round_trip_ns(origin, cut) {
            h.push(rtt);
        }
        for d in self.arrivals(origin, cut) {
            if let Some((lo, hi)) = d.bounded_ns().or_else(|| d.local_interval_ns()) {
                for n in [lo, hi] {
                    if let Ok(v) = u64::try_from(n) {
                        if v > 0 {
                            h.push(v)
                        }
                    }
                }
            }
        }
        h.sort_unstable();
        h.dedup();
        h
    }
    fn measure(&mut self, origin: &str, endpoint: &str, phase: &str, field: &str, d: Delay) {
        self.summaries
            .entry((origin.into(), endpoint.into(), phase.into(), field.into()))
            .or_default()
            .observe(d);
    }
    /// One route of a receipt's step: a connection's round trip as capture's report states it,
    /// an order's timing as the report states it, or an order's transport as its receipt does.
    fn route(&mut self, cut: u64, at: Stamp, channel: &str, route: &Route) -> Result<(), String> {
        match route {
            Route::TcpRoundTrip {
                origin,
                endpoint,
                smoothed_ns,
                ..
            } => {
                if origin.is_empty() || endpoint.is_empty() {
                    return Err("unnamed timing route".into());
                }
                self.record(Sample {
                    origin: origin.clone(),
                    cut,
                    at,
                    rtt_ns: *smoothed_ns,
                })
            }
            Route::OrderRoundTrip {
                origin,
                write_end_ns,
                receive_ns,
                ..
            } => {
                match receive_ns {
                    Some(end) => {
                        let elapsed = end - write_end_ns;
                        self.measure(
                            origin,
                            channel,
                            "write_to_complete_response",
                            "response_monotonic_ns",
                            Delay {
                                cut,
                                delta_ns: i128::from(elapsed),
                                precision_ns: 1,
                                clock_cut: None,
                                local_error_ns: None,
                                venue_error_ns: None,
                            },
                        );
                    }
                    None => self.censored += 1,
                }
                Ok(())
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
            } => self.reported(
                cut,
                at,
                Reported {
                    origin: origin.clone(),
                    endpoint: endpoint.clone(),
                    client_order_id: client_order_id.clone(),
                    send_ns: *send_ns,
                    receive_ns: *receive_ns,
                    send_wall_ns: *send_wall_ns,
                    receive_wall_ns: *receive_wall_ns,
                    venue_wall_ns: *venue_wall_ns,
                    field: field.clone(),
                    precision_ns: *precision_ns,
                    offset_ns: *offset_ns,
                    uncertainty_ns: *uncertainty_ns,
                    venue_error_ns: *venue_error_ns,
                },
            ),
        }
    }
    /// An order's timing as a latency report's row states it: its round trip on the local
    /// clock, and with the venue's stamp, the write's arrival and the reply's departure.
    fn reported(&mut self, cut: u64, at: Stamp, r: Reported) -> Result<(), String> {
        if r.origin.is_empty() || r.endpoint.is_empty() {
            return Err("unnamed timing route".into());
        }
        let client = r
            .client_order_id
            .as_ref()
            .filter(|s| !s.is_empty())
            .ok_or("missing timing identity")?;
        let send = r.send_ns.ok_or("missing order write clock")?;
        if send > at.monotonic_ns || !self.seen.insert((r.origin.clone(), client.clone(), send)) {
            return Err("future or duplicate order timing".into());
        }
        let Some(receive) = r.receive_ns else {
            self.censored += 1;
            return Ok(());
        };
        if receive > at.monotonic_ns {
            return Err("future reply".into());
        }
        let round = receive.checked_sub(send).ok_or("reply before send")?;
        if round > 0 {
            self.record(Sample {
                origin: r.origin.clone(),
                cut,
                at,
                rtt_ns: round,
            })?;
        }
        let Some(venue) = r.venue_wall_ns else {
            return Ok(());
        };
        let field = r
            .field
            .as_deref()
            .filter(|s| !s.is_empty())
            .ok_or("unnamed venue timestamp")?;
        let precision_ns = r
            .precision_ns
            .filter(|x| *x > 0)
            .ok_or("unknown timestamp precision")?;
        let clock = match (r.offset_ns, r.uncertainty_ns) {
            (Some(offset), Some(error)) => Some(Clock { cut, offset, error }),
            // An explicit absolute clock error is already relative to UTC.
            (None, Some(error)) => Some(Clock {
                cut,
                offset: 0,
                error,
            }),
            (None, None) => self.clock,
            (Some(_), None) => return Err("clock correction without uncertainty".into()),
        };
        let wall = r.send_wall_ns.ok_or("order lacks paired send clock")?;
        let recv_wall = r
            .receive_wall_ns
            .ok_or("order lacks paired receive clock")?;
        let d = Self::delta(
            cut,
            wall,
            venue,
            clock,
            precision_ns,
            r.venue_error_ns,
            true,
        );
        let back = Self::delta(
            cut,
            recv_wall,
            venue,
            clock,
            precision_ns,
            r.venue_error_ns,
            false,
        );
        self.measure(&r.origin, &r.endpoint, "write_to_venue", field, d);
        self.measure(&r.origin, &r.endpoint, "venue_to_reply", field, back);
        if let Some((lo, hi)) = d.bounded_ns().or_else(|| d.local_interval_ns()) {
            if hi < 0
                || lo > i128::from(round)
                || back.local_interval_ns().is_some_and(|(_, b)| b < 0)
            {
                self.invalid += 1;
                return Ok(());
            }
        }
        self.outbound.entry(r.origin).or_default().push(d)
    }
    fn delta(
        cut: u64,
        wall: u64,
        venue: u64,
        clock: Option<Clock>,
        precision_ns: u64,
        venue_error_ns: Option<u64>,
        outbound: bool,
    ) -> Delay {
        let mut at = i128::from(wall);
        if let Some(c) = clock {
            at += i128::from(c.offset);
        }
        let difference = at - i128::from(venue);
        Delay {
            cut,
            delta_ns: if outbound { -difference } else { difference },
            clock_cut: clock.map(|c| c.cut),
            local_error_ns: clock.map(|c| c.error),
            precision_ns,
            venue_error_ns,
        }
    }
    /// Direct in-process route timing observation from a raw tape [`tape::record::Record`] and its
    /// [`intake::FoldOutcome`] (zero `intake::bus::Receipt` wrapper).
    pub fn observe_record(
        &mut self,
        record: &tape::record::Record,
        out: &intake::FoldOutcome,
    ) -> Result<(), String> {
        let t = &out.transition;
        let at = Stamp {
            wall_ns: out.stamp.wall_ns,
            monotonic_ns: out.stamp.monotonic_ns,
        };
        if matches!(
            record,
            tape::record::Record::Began { .. } | tape::record::Record::Stopped { .. }
        ) {
            self.clock = None;
            self.rtts.clear();
            self.outbound.clear();
            self.run_start = t.cut;
            self.censored += u64::try_from(self.requests.len()).map_err(|_| "request count")?;
            self.requests.clear();
            self.seen.clear();
        }
        for event in t.events() {
            if let Event::ClockReading {
                offset_ns: Some(offset),
                uncertainty_ns: Some(error),
                ..
            } = event
            {
                self.clock = Some(Clock {
                    cut: t.cut,
                    offset: *offset,
                    error: *error,
                })
            }
        }
        if let tape::record::Record::Frame {
            direction: Direction::Out,
            ..
        } = record
        {
            if out.decode_error.is_none() {
                for request in &out.requests {
                    let key = (
                        request.stream_id,
                        request.origin.clone(),
                        request.account.clone(),
                        request.channel.clone(),
                    );
                    if self.requests.insert(key, at).is_some() {
                        self.censored += 1;
                    }
                }
            }
        }
        let tape::record::Record::Frame {
            origin,
            channel,
            stream_id,
            account,
            direction: Direction::In,
            ..
        } = record
        else {
            return Ok(());
        };
        if !self.requests.is_empty() {
            let key = (*stream_id, origin.clone(), account.clone(), channel.clone());
            if let Some(start) = self.requests.remove(&key) {
                if let Some(elapsed) = at
                    .monotonic_ns
                    .checked_sub(start.monotonic_ns)
                    .filter(|_| out.decode_error.is_none())
                {
                    self.measure(
                        origin,
                        channel,
                        "request_to_delivery",
                        "history/request",
                        Delay {
                            cut: t.cut,
                            delta_ns: i128::from(elapsed),
                            precision_ns: 1,
                            clock_cut: None,
                            local_error_ns: None,
                            venue_error_ns: None,
                        },
                    );
                } else {
                    self.censored += 1;
                }
            }
        }
        for route in &out.routes {
            self.route(t.cut, at, channel, route)?;
        }
        if out.decode_error.is_some() {
            self.invalid += 1;
            return Ok(());
        }
        self.inbound(t, origin, channel, out.trade.as_ref());
        Ok(())
    }

    /// What one receipt tells of the routes' timing, read from the receipt and its step alone, as
    /// every process that follows the steps reads it: a run's start, the clock readings it
    /// applies, the account-history requests capture states it sent, the replies that answer
    /// them, capture's route reports and order transports, and the venue's stamp on what it sent.
    pub fn observe(&mut self, receipt: &Receipt, out: &intake::FoldOutcome) -> Result<(), String> {
        let t = &out.transition;
        let at = Stamp {
            wall_ns: out.stamp.wall_ns,
            monotonic_ns: out.stamp.monotonic_ns,
        };
        if matches!(receipt, Receipt::Began { .. } | Receipt::Stopped { .. }) {
            self.clock = None;
            self.rtts.clear();
            self.outbound.clear();
            self.run_start = t.cut;
            self.censored += u64::try_from(self.requests.len()).map_err(|_| "request count")?;
            self.requests.clear();
            self.seen.clear();
        }
        for event in t.events() {
            if let Event::ClockReading {
                offset_ns: Some(offset),
                uncertainty_ns: Some(error),
                ..
            } = event
            {
                self.clock = Some(Clock {
                    cut: t.cut,
                    offset: *offset,
                    error: *error,
                })
            }
        }
        // The recorder's request witness precedes governor admission. This interval includes
        // queuing; it is not a socket RTT or a write.
        if let Receipt::Frame {
            direction: Direction::Out,
            ..
        } = receipt
        {
            if out.decode_error.is_none() {
                for request in &out.requests {
                    let key = (
                        request.stream_id,
                        request.origin.clone(),
                        request.account.clone(),
                        request.channel.clone(),
                    );
                    if self.requests.insert(key, at).is_some() {
                        self.censored += 1;
                    }
                }
            }
        }
        let Receipt::Frame {
            origin,
            channel,
            stream_id,
            account,
            direction: Direction::In,
            ..
        } = receipt
        else {
            return Ok(());
        };
        if !self.requests.is_empty() {
            let key = (*stream_id, origin.clone(), account.clone(), channel.clone());
            if let Some(start) = self.requests.remove(&key) {
                if let Some(elapsed) = at
                    .monotonic_ns
                    .checked_sub(start.monotonic_ns)
                    .filter(|_| out.decode_error.is_none())
                {
                    self.measure(
                        origin,
                        channel,
                        "request_to_delivery",
                        "history/request",
                        Delay {
                            cut: t.cut,
                            delta_ns: i128::from(elapsed),
                            precision_ns: 1,
                            clock_cut: None,
                            local_error_ns: None,
                            venue_error_ns: None,
                        },
                    );
                } else {
                    self.censored += 1;
                }
            }
        }
        for route in &out.routes {
            self.route(t.cut, at, channel, route)?;
        }
        if out.decode_error.is_some() {
            self.invalid += 1;
            return Ok(());
        }
        self.inbound(t, origin, channel, out.trade.as_ref());
        Ok(())
    }
    fn inbound(
        &mut self,
        t: &Transition,
        origin: &str,
        channel: &str,
        trade: Option<&intake::TradeDelivery>,
    ) {
        // The existing delivery codec converts the millisecond header to ns.
        // Count a frame once even when it updates many levels.
        let marker = trade
            .map(|d| (d.sending_wall_ns, d.resolution_ns))
            .or_else(|| {
                t.ops.iter().find_map(|op| {
                    if let Op::Apply {
                        sending_wall_ns: Some(n),
                        ..
                    } = op
                    {
                        Some((*n, 1_000_000))
                    } else {
                        None
                    }
                })
            });
        if let Some((sent, precision)) = marker {
            let d = Self::delta(
                t.cut,
                t.stamp.wall_ns,
                sent,
                self.clock,
                precision,
                None,
                false,
            );
            self.measure(origin, channel, "venue_to_receipt", "sending_wall_ns", d);
        }
    }
    pub fn report(&self) -> serde_json::Value {
        let series=self.summaries.iter().map(|((origin,endpoint,phase,field),dist)|serde_json::json!({"origin":origin,"endpoint":endpoint,"phase":phase,"field":field,"distribution":dist.report()})).collect::<Vec<_>>();
        serde_json::json!({"directions":series,"censored":self.censored,"invalid":self.invalid,"run_start":self.run_start,"round_trips":self.rtts.iter().map(|(o,v)|serde_json::json!({"origin":o,"n":v.rows.len(),"median_ns":v.median(u64::MAX)})).collect::<Vec<_>>()})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    // First four-marker exchange in .agents/tools/ashburn_gateway_clock.json.
    // Real host stamps, used to exercise the paired-clock arithmetic. The order
    // below is a schema control, not a historical submission or a venue reply.
    const A: u64 = 1_797_190_130_728_064_000;
    const B: u64 = 1_797_190_130_737_945_883;
    const C: u64 = 1_797_190_130_737_951_990;
    const D: u64 = 1_797_190_130_749_611_000;
    /// The stamp of the receipt the report rows below arrive on.
    fn at() -> Stamp {
        Stamp {
            wall_ns: D,
            monotonic_ns: D - A,
        }
    }
    fn sample() -> Reported {
        Reported {
            origin: "measured".into(),
            endpoint: "acceptance".into(),
            client_order_id: Some("control".into()),
            send_ns: Some(0),
            receive_ns: Some(D - A),
            send_wall_ns: Some(A),
            receive_wall_ns: Some(D),
            venue_wall_ns: Some(B),
            field: Some("observed_at".into()),
            precision_ns: Some(1),
            offset_ns: None,
            uncertainty_ns: Some(1041144),
            venue_error_ns: None,
        }
    }
    #[test]
    fn historical_route_medians_survive_attach_and_equal_sorted_prefixes() {
        let mut routes = Routes::default();
        let mut measured = Vec::new();
        for (cut, rtt_ns) in [
            (3, D - A),
            (4, B - A),
            (4, C - A),
            (9, D - B),
            (13, D - C),
            (18, D - A),
        ] {
            routes
                .record(Sample {
                    origin: "measured".into(),
                    cut,
                    at: at(),
                    rtt_ns,
                })
                .unwrap();
            measured.push((cut, rtt_ns));
            let mut encoded = Vec::new();
            routes.save(&mut encoded).unwrap();
            routes = Routes::load(&mut encoded.as_slice()).unwrap();
            for read in 0..=cut + 1 {
                let mut prefix = measured
                    .iter()
                    .filter(|(c, _)| *c <= read)
                    .map(|(_, n)| *n)
                    .collect::<Vec<_>>();
                prefix.sort_unstable();
                let n = prefix.len();
                let expected = (n != 0).then(|| prefix[n / 2].midpoint(prefix[(n - 1) / 2]));
                assert_eq!(routes.round_trip_ns("measured", read), expected);
            }
        }
        assert!(routes
            .record(Sample {
                origin: "measured".into(),
                cut: 9,
                at: at(),
                rtt_ns: D - A
            })
            .is_err());
    }

    #[test]
    fn paired_clocks_not_half_round_trips() {
        let mut routes = Routes::default();
        let mut no_marker = sample();
        no_marker.venue_wall_ns = None;
        no_marker.client_order_id = Some("rtt".into());
        routes.reported(17, at(), no_marker).unwrap();
        assert_eq!(routes.arrival_ns("measured", 17), None);
        assert_eq!(routes.horizons("measured", 17), [D - A]);
        routes.reported(17, at(), sample()).unwrap();
        assert_eq!(routes.arrival_ns("measured", 16), None);
        let d = routes.arrivals("measured", 17).next().unwrap();
        assert_eq!(d.delta_ns, 9_881_883);
        assert_ne!(d.delta_ns, i128::from((D - A) / 2));
        assert_eq!(d.local_interval_ns(), Some((8_840_738, 10_923_028)));
        assert!(d.bounded_ns().is_none());
        let inbound = Routes::delta(17, D, C, None, 1, None, false);
        assert_eq!(inbound.delta_ns, 11_659_010);
        assert_eq!(routes.arrival_ns("measured", 17), Some(B - A));
        assert_eq!(routes.arrival_ns("other", 17), None);
        assert!(routes.reported(17, at(), sample()).is_err());
    }
    #[test]
    fn no_reply_and_noncausal_stamp_have_no_arrival_credit() {
        let mut routes = Routes::default();
        let mut lost = sample();
        lost.receive_ns = None;
        routes.reported(23, at(), lost).unwrap();
        assert_eq!(routes.censored, 1);
        let mut bogus = sample();
        bogus.client_order_id = Some("late".into());
        bogus.venue_wall_ns = Some(D + 2_000_000);
        routes.reported(23, at(), bogus).unwrap();
        assert_eq!(routes.invalid, 1);
        assert!(routes.arrivals("measured", 23).next().is_none());
        let mut bounded = sample();
        bounded.client_order_id = Some("bounded".into());
        bounded.venue_error_ns = Some(1_000);
        routes.reported(23, at(), bounded).unwrap();
        assert_eq!(
            routes.arrivals("measured", 23).next().unwrap().bounded_ns(),
            Some((8_839_738, 10_924_028))
        );
    }
}

use crate::outcome::observation::checkpoint::{malformed, record, Store};
record!(Sample {
    origin,
    cut,
    at,
    rtt_ns
});
record!(Delay {
    cut,
    delta_ns,
    clock_cut,
    local_error_ns,
    venue_error_ns,
    precision_ns
});
record!(Clock { cut, offset, error });
record!(Distribution {
    n,
    values,
    negative,
    local,
    bounded,
    first,
    last
});
record!(Routes {
    rtts,
    outbound,
    summaries,
    clock,
    censored,
    invalid,
    run_start,
    requests,
    seen
});
