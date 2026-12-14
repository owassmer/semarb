//! One responder per custodian; never one thread per order. The single owner
//! reserves a credit *before* writing and retires it only after recording the
//! completion. This bounds both queues and all sockets between them together.
use super::{Dispatch, HandleGuard, HttpConnection, RateGovernor, StopSignal, WakeablePoll};
use std::collections::BTreeMap;
use std::io;
use std::os::fd::AsFd;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{
    mpsc::{self, Receiver, SyncSender},
    Arc,
};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use tape::clock;
use wire::http1::{PendingResponse, Response};
use wire::poll::WakeHandle;

// classified(measured_machine): upper bound on single HTTP order reply wait before wire-uncertain recovery
pub(super) const RESPONSE_LIMIT: Duration = Duration::from_secs(10);

pub(super) struct Read {
    pub seq: u64,
    pub origin: String,
    pub socket: PendingResponse,
    pub guard: HandleGuard,
    pub until: Instant,
}

pub(super) struct Completion {
    pub seq: u64,
    pub idle: Option<(HttpConnection, HandleGuard)>,
    pub result: io::Result<Response>,
    pub received_ns: u64,
    _bytes: BodyCredit,
}

/// One maximum tape envelope of shared partial/queued body space. A completed
/// response keeps its charge through delivery. One bounded TLS read can finish
/// a response across the high-water mark; never discard a complete reply.
struct BodyCredit {
    queued: Arc<AtomicUsize>,
    bytes: usize,
}
impl BodyCredit {
    fn new(queued: &Arc<AtomicUsize>) -> Self {
        Self {
            queued: queued.clone(),
            bytes: 0,
        }
    }
    fn charge(&mut self, bytes: usize) -> bool {
        let growth = bytes
            .checked_sub(self.bytes)
            .expect("monotone until handed off");
        self.bytes = bytes;
        self.queued.fetch_add(growth, Ordering::AcqRel) + growth <= tape::record::MAX_ENVELOPE_BYTES
    }
}
impl Drop for BodyCredit {
    fn drop(&mut self) {
        self.queued.fetch_sub(self.bytes, Ordering::AcqRel);
    }
}

pub(super) struct Lane {
    send: SyncSender<Read>,
    done: Receiver<Completion>,
    wake: WakeHandle,
    worker: Option<JoinHandle<()>>,
    pub outstanding: BTreeMap<u64, Dispatch>,
    slots: usize,
    debit: Arc<AtomicUsize>,
}

/// Existing socket timeout determines how many permits an origin can have
/// outstanding at once. The descriptor table bounds the whole process. Each
/// exchange needs the client socket, a TLS socket and its shutdown handle.
pub(super) fn capacity<'a>(
    governor: &RateGovernor,
    acting: impl Iterator<Item = &'a String>,
) -> io::Result<usize> {
    let mut n = 0u64;
    for origin in acting {
        if let Some(q) = governor.origin_quota(origin) {
            let bound =
                u64::from(q.burst) + u64::from(q.permits_per_sec) * RESPONSE_LIMIT.as_secs();
            n = n
                .checked_add(bound)
                .ok_or_else(|| io::Error::other("response capacity overflow"))?;
        }
    }
    let physical = rustix::process::getrlimit(rustix::process::Resource::Nofile).current;
    if let Some(limit) = physical {
        n = n.min(limit / 3);
    }
    usize::try_from(n).map_err(|_| io::Error::other("response capacity overflow"))
}

struct Supervise(StopSignal);
impl Drop for Supervise {
    fn drop(&mut self) {
        if !self.0.is_stopped() {
            self.0.trigger("http_responder_lost");
        }
    }
}

impl Lane {
    pub fn spawn(
        slots: usize,
        owner: WakeHandle,
        governor: Arc<RateGovernor>,
        stop: StopSignal,
    ) -> io::Result<Self> {
        let (poll, wake) = WakeablePoll::new()?;
        let (send, requests) = mpsc::sync_channel(slots);
        let (completed, done) = mpsc::sync_channel(slots);
        let debit = Arc::new(AtomicUsize::new(0));
        let body_counter = debit.clone();
        let guard = stop.register_wake(wake.clone());
        let worker = thread::Builder::new()
            .name("http-order-responses".into())
            .spawn(move || {
                let _guard = guard;
                let _supervise = Supervise(stop.clone());
                if let Err(e) = respond(
                    poll,
                    requests,
                    completed,
                    owner,
                    &governor,
                    &stop,
                    body_counter,
                ) {
                    eprintln!("capture: HTTP response loop: {e}");
                    stop.trigger("http_responder_lost");
                }
            })?;
        Ok(Self {
            send,
            done,
            wake,
            worker: Some(worker),
            outstanding: BTreeMap::new(),
            debit,
            slots,
        })
    }

    pub fn full(&self) -> bool {
        self.outstanding.len() >= self.slots
            || self.debit.load(Ordering::Acquire) >= tape::record::MAX_ENVELOPE_BYTES
    }

    pub fn enqueue(&mut self, mut dispatch: Dispatch, read: Read, stop: &StopSignal) {
        if let Some(pending) = dispatch.pending.as_mut() {
            pending.payload = Vec::new();
        }
        // After a write no queue failure can free exposure. Keep the identity
        // on the owner: shutdown drains even if the receiver panicked.
        assert_eq!(dispatch.intent_seq, read.seq);
        assert!(self.outstanding.insert(read.seq, dispatch).is_none());
        if self.send.try_send(read).is_err() || self.wake.wake().is_err() {
            stop.trigger("http_response_delivery_failed");
        }
    }

    pub fn next(&mut self) -> Option<(Dispatch, Completion)> {
        let Ok(c) = self.done.try_recv() else {
            return None;
        };
        let dispatch = self
            .outstanding
            .remove(&c.seq)
            .expect("exactly one completion per WAL");
        Some((dispatch, c))
    }

    pub fn join(&mut self, stop: &StopSignal) {
        if let Some(worker) = self.worker.take() {
            if worker.join().is_err() {
                stop.trigger("http_responder_panicked");
            }
        }
    }
}

fn respond(
    poll: WakeablePoll,
    requests: Receiver<Read>,
    completed: SyncSender<Completion>,
    owner: WakeHandle,
    governor: &RateGovernor,
    stop: &StopSignal,
    queued: Arc<AtomicUsize>,
) -> io::Result<()> {
    let mut active = Vec::<(Read, BodyCredit)>::new();
    while !stop.is_stopped() {
        active.extend(requests.try_iter().map(|r| (r, BodyCredit::new(&queued))));
        if active.is_empty() {
            poll.wait_wake_only(RESPONSE_LIMIT)?;
            continue;
        }
        let now = Instant::now();
        let mut wait = RESPONSE_LIMIT;
        for (read, _) in &active {
            if read.socket.buffered() || now >= read.until {
                wait = Duration::ZERO;
                break;
            }
            wait = wait.min(read.until - now);
        }
        let fds: Vec<_> = active.iter().map(|(r, _)| r.socket.as_fd()).collect();
        let (ready, _) = poll.wait_io(&fds, wait, |i| active[i].0.socket.wants_write())?;
        let mut ready = ready.into_iter().peekable();
        let mut kept = Vec::with_capacity(active.len());
        for (i, (mut read, mut charge)) in active.drain(..).enumerate() {
            let readable = ready.next_if_eq(&i).is_some();
            let result = if Instant::now() >= read.until {
                Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "HTTP order response expired",
                ))
            } else if stop.is_stopped() {
                Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"))
            } else if readable || read.socket.buffered() {
                match read.socket.advance(stop.flag(), |head| {
                    governor.observe_response(&read.origin, head)
                }) {
                    Ok(Some(resp)) => {
                        charge.charge(resp.body.len());
                        Ok(resp)
                    }
                    Ok(None) if charge.charge(read.socket.body_bytes()) => {
                        kept.push((read, charge));
                        continue;
                    }
                    Ok(None) => Err(io::Error::other(
                        "response body capacity exceeded before completion",
                    )),
                    Err(e) => Err(e),
                }
            } else {
                kept.push((read, charge));
                continue;
            };
            let received_ns = clock::now().monotonic_ns;
            let idle = if result.is_ok() {
                match read.socket.into_idle() {
                    Ok(Some(c)) => Some((c, read.guard)),
                    Ok(None) => None,
                    Err(e) => {
                        eprintln!("capture: retiring non-reusable order connection: {e}");
                        None
                    }
                }
            } else {
                None
            };
            completed
                .try_send(Completion {
                    seq: read.seq,
                    result,
                    received_ns,
                    _bytes: charge,
                    idle,
                })
                .map_err(|_| io::Error::other("HTTP completion owner lost"))?;
            owner.wake()?;
        }
        active = kept;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn completion_backpressure_is_shared_and_credit_reusable() {
        let counter = Arc::new(AtomicUsize::new(0));
        let mut first = BodyCredit::new(&counter);
        let mut second = BodyCredit::new(&counter);
        assert!(first.charge(1));
        assert!(second.charge(tape::record::MAX_ENVELOPE_BYTES - 1));
        assert!(!first.charge(2));
        drop(second);
        assert!(first.charge(3));
        assert_eq!(counter.load(Ordering::Relaxed), 3);
        drop(first);
        assert_eq!(counter.load(Ordering::Relaxed), 0);
    }
}
