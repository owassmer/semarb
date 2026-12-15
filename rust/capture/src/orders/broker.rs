//! One nonblocking stream per broker session. One setup job per destination,
//! never a thread or blocking read per order. A short write discards the
//! entire connection; unanswered siblings keep their durable reserves.
use super::*;
use std::sync::mpsc::{self, Receiver, TryRecvError};
use wire::poll::WakeHandle;

type Match = (i32, bool);
type Setup = Result<TwsOrderSession, String>;
struct Connecting {
    result: Receiver<Setup>,
    worker: std::thread::JoinHandle<()>,
}
#[derive(Default)]
pub(super) struct Pool {
    pub live: BTreeMap<String, TwsOrderSession>,
    pub sessions: Arc<BTreeMap<String, (String, u32)>>,
    connecting: BTreeMap<String, Connecting>,
    pub waiting: Vec<(Instant, String, PendingSubmission)>,
    pub ready: bool,
}
impl Pool {
    pub fn submit_count(&self) -> usize {
        self.waiting.len() + self.live.values().map(|s| s.pending.len()).sum::<usize>()
    }
    pub fn idle(&self, now: Instant) -> Duration {
        if self.ready {
            return Duration::ZERO;
        }
        self.live
            .values()
            .flat_map(|s| s.pending.values().map(|(end, _)| *end))
            .chain(self.waiting.iter().map(|v| v.0))
            .map(|t| match t.checked_duration_since(now) {
                Some(wait) => wait,
                None => Duration::ZERO,
            })
            .fold(Duration::MAX, Duration::min)
    }
    pub fn connect(
        &mut self,
        host: &str,
        origin: &str,
        channel: &str,
        ctx: SetupContext,
    ) -> io::Result<()> {
        if self.connecting.contains_key(host) {
            return Ok(());
        }
        let (tx, result) = mpsc::sync_channel(1);
        let (addr, origin, channel) = (host.to_owned(), origin.to_owned(), channel.to_owned());
        let worker = std::thread::Builder::new()
            .name("order-broker-connect".into())
            .spawn(move || {
                let session = TwsOrderSession::connect(
                    &addr,
                    ctx.cfg.as_ref(),
                    &ctx.writer,
                    &origin,
                    &channel,
                    &ctx.stop,
                );
                let _ = tx.send(session);
                let _ = ctx.wake.wake();
            })?;
        self.connecting
            .insert(host.into(), Connecting { result, worker });
        Ok(())
    }
    pub fn collect(&mut self, out: &mut VecDeque<PendingSubmission>) {
        let mut failed = BTreeMap::new();
        self.connecting.retain(|host, dial| {
            match dial.result.try_recv() {
                Ok(Ok(session)) => {
                    Arc::make_mut(&mut self.sessions)
                        .insert(host.clone(), (session.account.clone(), session.client_id));
                    self.live.insert(host.clone(), session);
                }
                Ok(Err(e)) => {
                    failed.insert(host.clone(), e);
                }
                Err(TryRecvError::Disconnected) => {
                    failed.insert(host.clone(), "tws_connector_failed".into());
                }
                Err(TryRecvError::Empty) => return true,
            }
            false
        });
        for (end, h, req) in std::mem::take(&mut self.waiting) {
            if let Some(err) = failed.get(&h) {
                let _ = req.reply(false, err);
            } else if self.live.contains_key(&h) || end <= Instant::now() {
                out.push_back(req);
            } else {
                self.waiting.push((end, h, req));
            }
        }
    }
    pub fn drain(&mut self) -> Vec<Dispatch> {
        for (_, job) in std::mem::take(&mut self.connecting) {
            let _ = job.worker.join();
        }
        self.sessions = Arc::default();
        std::mem::take(&mut self.live)
            .into_values()
            .flat_map(|s| s.pending.into_values().map(|(_, d)| d))
            .collect()
    }
    pub fn service(
        &mut self,
        writer: &TapeWriter,
        stop: &StopSignal,
    ) -> Vec<(Dispatch, DispatchResult, Option<u64>)> {
        self.ready = false;
        let mut done = Vec::new();
        self.live.retain(|host, s| {
            let now = Instant::now();
            let mut lost = s.broken;
            if !lost {
                match s.conn.read_frame(stop.flag()) {
                    Ok(raw) => {
                        self.ready = true;
                        let at = clock::now().monotonic_ns;
                        let decoded = codec::ibkr::decode_v228(&raw);
                        if writer
                            .append(Record::Frame {
                                stream_id: 0,
                                origin: s.origin.clone(),
                                channel: s.channel.clone(),
                                account: s.account.clone(),
                                direction: Direction::In,
                                kind: 0,
                                payload: raw,
                            })
                            .is_err()
                        {
                            stop.trigger("order_boundary_record_failed");
                            lost = true;
                        }
                        if let Ok(msg) = decoded {
                            if let Some((key, outcome)) = response(msg) {
                                if let Some((_, d)) = s.pending.remove(&key) {
                                    done.push((d, outcome, Some(at)));
                                }
                            }
                        }
                    }
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => {}
                    Err(_) => lost = true,
                }
            }
            // On timeout invalidate the stream before any reuse, especially
            // where a cancel and its original submit share a native order id.
            if lost || s.pending.values().any(|(end, _)| *end <= now) {
                Arc::make_mut(&mut self.sessions).remove(host);
                for (_, d) in std::mem::take(&mut s.pending).into_values() {
                    done.push((
                        d,
                        uncertain("broker disconnected or acknowledgement expired"),
                        None,
                    ));
                }
                false
            } else {
                true
            }
        });
        done
    }
}
pub(super) struct SetupContext {
    pub cfg: Option<TwsConfig>,
    pub writer: Arc<TapeWriter>,
    pub stop: StopSignal,
    pub wake: WakeHandle,
}

/// Only conclusive order-scoped acknowledgements. In particular an arbitrary
/// warning or ambiguous numeric error must never release a live reservation.
pub(super) fn response(msg: TwsMessage) -> Option<(Match, DispatchResult)> {
    let (id, cancel, status) = match msg {
        TwsMessage::OpenOrder(o) if !o.order.what_if => {
            (o.order_id?, false, "accepted".to_string())
        }
        TwsMessage::OrderStatus {
            order_id: Some(id),
            status: Some(st),
            ..
        } => {
            let cancel = match st.as_str() {
                "Cancelled" | "ApiCancelled" => true,
                "PreSubmitted" | "Submitted" | "Filled" => false,
                _ => return None,
            };
            (id, cancel, st)
        }
        TwsMessage::ErrorMessage {
            id: Some(id),
            error_code: Some(202),
            ..
        } => (id, true, "cancelled".to_string()),
        TwsMessage::ErrorMessage {
            id: Some(id),
            error_code: Some(201),
            ..
        } => {
            return Some((
                (id, false),
                (
                    DispatchStatus::VenueRejected,
                    false,
                    format!("tws 201 rejected order_id={id}"),
                    vec![],
                ),
            ))
        }
        TwsMessage::ManagedAccounts { .. }
        | TwsMessage::NextValidId { .. }
        | TwsMessage::ErrorMessage { .. }
        | TwsMessage::TickPrice { .. }
        | TwsMessage::TickSize { .. }
        | TwsMessage::TickString { .. }
        | TwsMessage::TickGeneric { .. }
        | TwsMessage::TickSnapshotEnd { .. }
        | TwsMessage::MarketDataType { .. }
        | TwsMessage::MarketDepth { .. }
        | TwsMessage::OrderStatus { .. }
        | TwsMessage::OpenOrder(_)
        | TwsMessage::AccountValue { .. }
        | TwsMessage::PortfolioValue { .. }
        | TwsMessage::AccountUpdateTime { .. }
        | TwsMessage::AccountDataEnd { .. }
        | TwsMessage::ContractData { .. }
        | TwsMessage::ContractDataEnd { .. }
        | TwsMessage::ExecutionDetails(_)
        | TwsMessage::ExecutionDetailsEnd { .. }
        | TwsMessage::CommissionReport { .. }
        | TwsMessage::Position { .. }
        | TwsMessage::PositionEnd
        | TwsMessage::OpenOrdersEnd
        | TwsMessage::CompletedOrdersEnd
        | TwsMessage::AccountSummary { .. }
        | TwsMessage::AccountSummaryEnd { .. }
        | TwsMessage::SecDefOptParameter { .. }
        | TwsMessage::SecDefOptParameterEnd { .. }
        | TwsMessage::CurrentTime { .. }
        | TwsMessage::CurrentTimeInMillis { .. }
        | TwsMessage::ConfigResponse { .. }
        | TwsMessage::OtherDocumented { .. } => return None,
    };
    Some((
        (id, cancel),
        (
            DispatchStatus::Accepted,
            true,
            format!("tws {status} order_id={id}"),
            vec![],
        ),
    ))
}
