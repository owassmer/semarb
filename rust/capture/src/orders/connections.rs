//! One TLS connector for each authorized HTTP origin, never a connector per
//! request. Only the owner moves a checked-out socket into a write. A request
//! that waited for setup must pass admission again on the new published cut.
//!
//! Each origin keeps a connection ready for each purpose a request has ([`Purpose`]): one for
//! an order and one for a cancel, beyond the connections in flight. An order never takes the
//! cancel's, so a cancel never waits on a handshake or behind an order's response, and every
//! take starts the handshakes that make both ready again, so neither does the next order.
use super::{
    split_host_port, Credentials, HandleGuard, HttpConnection, OrderEndpointConfig,
    OrderTransport, ShutdownHandle, StopSignal, TrustStore,
};
use std::{
    collections::{BTreeMap, VecDeque},
    io,
    sync::{
        mpsc::{self, Receiver, SyncSender, TryRecvError},
        atomic::{AtomicBool, Ordering},
        Arc, Mutex, OnceLock,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};
use wire::poll::WakeHandle;

type Connection = (HttpConnection, HandleGuard);

/// What a request takes a connection for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Purpose {
    Order,
    /// Risk-reducing: it may take any ready connection, the one held for it included.
    Cancel,
}

/// The purposes an origin keeps a connection ready for.
const PURPOSES: [Purpose; 2] = [Purpose::Order, Purpose::Cancel];

// classified(measured_machine): 50 us SO_BUSY_POLL spin budget on dedicated order-boundary core
pub(super) const ORDER_BUSY_POLL_US: u32 = 50;

/// Only the latest decision can exercise. Publish its per-origin demand before
/// pin adoption, so TLS setup overlaps custody preparation. The order owner
/// never waits for the producer or borrows a socket across origins.
#[derive(Default)]
pub(crate) struct Warmup {
    wake: OnceLock<WakeHandle>,
    pending: Mutex<Option<BTreeMap<String, Demand>>>,
    changed: AtomicBool,
}

#[derive(Default)]
struct Demand {
    orders: usize,
    cancels: usize,
    until: u64,
}

impl Demand {
    fn count(&self) -> usize {
        self.orders.max(1) + self.cancels.max(1)
    }
}

impl Warmup {
    pub(crate) fn request(&self, requests: &[view::OrderRequest]) -> Result<(), String> {
        let mut next = BTreeMap::<String, Demand>::new();
        let now = tape::clock::now().monotonic_ns;
        for request in requests {
            let deadline = if request.deadline_monotonic_ns > 0 {
                request.deadline_monotonic_ns
            } else {
                u64::MAX
            };
            if deadline <= now {
                continue;
            }
            let demand = next.entry(request.origin.clone()).or_default();
            demand.until = demand.until.max(deadline);
            if matches!(request.act, view::Act::Cancel { .. }) {
                demand.cancels += 1;
            } else {
                demand.orders += 1;
            }
        }
        *self.pending.lock().map_err(|_| "order_warmup_lost")? = Some(next);
        self.changed.store(true, Ordering::Release);
        if let Some(wake) = self.wake.get() {
            wake.wake().map_err(|_| "order_warmup_disconnected")?;
        }
        Ok(())
    }

    fn take(&self) -> Option<BTreeMap<String, Demand>> {
        if !self.changed.load(Ordering::Acquire) {
            return None;
        }
        let mut guard = match self.pending.try_lock() {
            Ok(guard) => guard,
            Err(std::sync::TryLockError::WouldBlock) => return None,
            Err(std::sync::TryLockError::Poisoned(err)) => err.into_inner(),
        };
        self.changed.store(false, Ordering::Release);
        guard.take()
    }
}

// classified(measured_machine): proactive idle keep-alive socket refresh before venue 60s FIN
const LIFE: Duration = Duration::from_secs(45);

struct Connector {
    host: String,
    port: u16,
    start: Option<SyncSender<()>>,
    done: Receiver<io::Result<Connection>>,
    worker: Option<JoinHandle<()>>,
    /// Handshakes asked of the worker and not yet collected.
    connecting: usize,
    idle: VecDeque<(Connection, Instant)>,
    demand: Demand,
    inspect: usize,
    failure: Option<io::Error>,
}

impl Connector {
    fn new(
        host: String,
        port: u16,
        trust: Arc<TrustStore>,
        stop: StopSignal,
        wake: WakeHandle,
    ) -> io::Result<Self> {
        let (start, requests) = mpsc::sync_channel(PURPOSES.len());
        let (output, done) = mpsc::sync_channel(PURPOSES.len());
        let address = host.clone();
        let worker = thread::Builder::new()
            .name("order-connector".into())
            .spawn(move || {
                for () in requests {
                    if stop.is_stopped() {
                        break;
                    }
                    let mut guard = None;
                    let connected = HttpConnection::connect_interruptible(
                        &address,
                        port,
                        &trust,
                        // classified(measured_machine): TCP/TLS handshake timeout for pre-warmed order connections
                        Duration::from_secs(5),
                        Some(super::http::RESPONSE_LIMIT),
                        stop.flag(),
                        |socket| {
                            let _ = wire::tcp::tune_order_socket(socket, ORDER_BUSY_POLL_US)?;
                            guard = Some(stop.register(ShutdownHandle::of(socket)?));
                            Ok(())
                        },
                    )
                    .and_then(|mut c| {
                        c.track_order_transmission();
                        guard
                            .map(|g| (c, g))
                            .ok_or_else(|| io::Error::other("no shutdown handle"))
                    });
                    if output.try_send(connected).is_err() || wake.wake().is_err() {
                        break;
                    }
                }
            })?;
        let mut connector = Self {
            host,
            port,
            start: Some(start),
            done,
            worker: Some(worker),
            idle: VecDeque::new(),
            demand: Demand::default(),
            inspect: 0,
            failure: None,
            connecting: 0,
        };
        // A connection for each purpose, before the first request.
        for _purpose in PURPOSES {
            connector
                .connect()
                .map_err(|_| io::Error::other("prewarm failed"))?;
        }
        Ok(connector)
    }
    /// Ask the worker for one more handshake.
    fn connect(&mut self) -> io::Result<()> {
        self.start
            .as_ref()
            .expect("active")
            .try_send(())
            .map_err(|_| io::Error::other("connector unavailable"))?;
        self.connecting += 1;
        Ok(())
    }
    fn collect(&mut self) {
        while self.connecting > 0 {
            match self.done.try_recv() {
                Ok(Ok(conn)) => {
                    // A new connection goes under the ones in use: requests reuse the socket
                    // last returned, and the freshest handshakes are the ones held back.
                    self.idle.push_front((conn, Instant::now()));
                    self.failure = None;
                }
                Ok(Err(e)) => self.failure = Some(e),
                Err(TryRecvError::Disconnected) => {
                    self.failure = Some(io::Error::other("connector stopped"));
                    self.connecting = 0;
                    return;
                }
                Err(TryRecvError::Empty) => return,
            }
            self.connecting -= 1;
        }
    }
    // Bound outstanding handshakes by channel capacity. Each completion wakes
    // the owner to fill the next part of a larger burst.
    fn refill(&mut self) -> io::Result<()> {
        while self.connecting < PURPOSES.len() && self.idle.len() + self.connecting < self.demand.count() {
            self.connect()?;
        }
        Ok(())
    }

    fn ready(&self, purpose: Purpose) -> bool {
        match purpose {
            Purpose::Cancel => !self.idle.is_empty(),
            Purpose::Order => self.idle.len() > 1,
        }
    }
}
impl Drop for Connector {
    fn drop(&mut self) {
        drop(self.start.take());
        if let Some(w) = self.worker.take() {
            let _ = w.join();
        }
    }
}

pub(super) struct Pool(BTreeMap<String, Connector>, Arc<Warmup>);
impl Pool {
    /// One connector per acting origin whose venue declares an HTTP order endpoint.
    pub fn open(
        acting: &[(String, Option<OrderEndpointConfig>)],
        warmup: Arc<Warmup>,
        overrides: &BTreeMap<String, String>,
        creds: &Credentials,
        trust: Arc<TrustStore>,
        stop: StopSignal,
        wake: WakeHandle,
    ) -> io::Result<Self> {
        let mut pool = BTreeMap::new();
        for (origin, endpoint) in acting {
            if creds.get(origin).is_none() || pool.contains_key(origin) {
                continue;
            }
            let Some(ep) = endpoint else {
                continue;
            };
            if ep.transport != OrderTransport::Http1Tls {
                continue;
            }
            let addr = match overrides.get(origin) {
                Some(h) => h,
                None => &ep.default_host,
            };
            if addr.is_empty() {
                return Err(io::Error::other("missing order host"));
            }
            let (host, port) = split_host_port(addr, 443);
            pool.insert(
                origin.clone(),
                Connector::new(host.into(), port, trust.clone(), stop.clone(), wake.clone())?,
            );
        }
        warmup.wake.set(wake).map_err(|_| io::Error::other("duplicate order owner"))?;
        Ok(Self(pool, warmup))
    }
    pub fn collect(&mut self) {
        let mut demand = self.1.take();
        for (origin, c) in &mut self.0 {
            c.collect();
            if let Some(next) = &mut demand {
                if let Some(requested) = next.remove(origin) {
                    c.demand = requested;
                    c.inspect = c.idle.len();
                } else {
                    c.demand = Demand::default();
                    c.inspect = 0;
                }
            }
            // Visit one idle socket per owner turn so preparing a new cohort
            // cannot block an unrelated trigger or emergency cancellation.
            c.inspect = c.inspect.min(c.idle.len());
            if c.inspect > 0 {
                c.inspect -= 1;
                let ((conn, _), last) = &mut c.idle[c.inspect];
                if last.elapsed() >= LIFE || !conn.check_idle_alive() {
                    c.idle.swap_remove_back(c.inspect);
                }
            }
            if c.demand.until != 0 && tape::clock::now().monotonic_ns >= c.demand.until {
                c.demand = Demand::default();
            }
            if (demand.is_some() || c.failure.is_none()) && c.idle.len() + c.connecting < c.demand.count() {
                if let Err(err) = c.refill() {
                    c.failure = Some(err);
                }
            }
        }
    }
    /// Whether a request of `purpose` still has a handshake to wait for.
    pub fn waiting(&self, origin: &str, purpose: Purpose) -> bool {
        self.0
            .get(origin)
            .is_some_and(|c| c.connecting > 0 && !c.ready(purpose))
    }
    /// A ready connection for `purpose`, most recently returned first; none while its handshake
    /// is on the way. A connection idle past its life, or closed by the venue, is dropped unused.
    pub fn take(
        &mut self,
        origin: &str,
        host: &str,
        port: u16,
        purpose: Purpose,
    ) -> io::Result<Option<Connection>> {
        let c = self
            .0
            .get_mut(origin)
            .filter(|c| c.host == host && c.port == port)
            .ok_or_else(|| io::Error::other("order connector identity changed"))?;
        let mut taken = None;
        while c.ready(purpose) {
            let Some(((mut conn, guard), last)) = c.idle.pop_back() else {
                break;
            };
            if last.elapsed() < LIFE && conn.check_idle_alive() {
                taken = Some((conn, guard));
                break;
            }
        }
        // Probe only the protected cancel socket in addition to the one taken.
        if purpose == Purpose::Order && c.idle.front_mut().is_some_and(|((conn, _), last)| {
            last.elapsed() >= LIFE || !conn.check_idle_alive()
        }) {
            c.idle.pop_front();
        }
        if taken.is_some() {
            let outstanding = match purpose {
                Purpose::Cancel => &mut c.demand.cancels,
                Purpose::Order => &mut c.demand.orders,
            };
            if *outstanding > 0 {
                *outstanding -= 1;
            }
        }
        let refilled = c.refill();
        if taken.is_some() {
            return Ok(taken);
        }
        if let Some(err) = c.failure.take() {
            return Err(err);
        }
        refilled?;
        Ok(None)
    }
    pub fn put_back(
        &mut self,
        origin: &str,
        host: &str,
        port: u16,
        conn: HttpConnection,
        guard: HandleGuard,
    ) {
        if let Some(c) = self
            .0
            .get_mut(origin)
            .filter(|c| c.host == host && c.port == port)
        {
            if conn.is_reusable() {
                c.idle.push_back(((conn, guard), Instant::now()));
            }
        }
    }
}
