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
    collections::BTreeMap,
    io,
    sync::{
        mpsc::{self, Receiver, SyncSender, TryRecvError},
        Arc,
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

struct Connector {
    host: String,
    port: u16,
    start: Option<SyncSender<()>>,
    done: Receiver<io::Result<Connection>>,
    worker: Option<JoinHandle<()>>,
    /// Handshakes asked of the worker and not yet collected.
    connecting: usize,
    idle: Vec<(Connection, Instant)>,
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
                    .and_then(|c| {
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
            idle: Vec::new(),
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
                    self.idle.insert(0, (conn, Instant::now()));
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
    /// How many ready connections `purpose` may take: all of them for a cancel, all but the
    /// cancel's for an order.
    fn ready(&self, purpose: Purpose) -> usize {
        match purpose {
            Purpose::Cancel => self.idle.len(),
            // The bottom of the stack is the cancel's.
            Purpose::Order => self.idle.iter().skip(1).count(),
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

pub(super) struct Pool(BTreeMap<String, Connector>);
impl Pool {
    /// One connector per acting origin whose venue declares an HTTP order endpoint.
    pub fn open(
        acting: &[(String, Option<OrderEndpointConfig>)],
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
        Ok(Self(pool))
    }
    pub fn collect(&mut self) {
        for c in self.0.values_mut() {
            c.collect();
        }
    }
    /// Whether a request of `purpose` still has a handshake to wait for.
    pub fn waiting(&self, origin: &str, purpose: Purpose) -> bool {
        self.0
            .get(origin)
            .is_some_and(|c| c.connecting > 0 && c.ready(purpose) == 0)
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
        // classified(measured_machine): proactive idle keep-alive socket refresh before venue 60s FIN
        let life = Duration::from_secs(45);
        let mut taken = None;
        while c.ready(purpose) > 0 {
            let Some(((mut conn, guard), last)) = c.idle.pop() else {
                break;
            };
            if last.elapsed() < life && conn.check_idle_alive() {
                taken = Some((conn, guard));
                break;
            }
        }
        // What stays behind is checked too: a connection gone stale is replaced now, not when a
        // cancel finds it dead.
        c.idle
            .retain_mut(|((conn, _), last)| last.elapsed() < life && conn.check_idle_alive());
        // Every take leaves a connection ready for each purpose again, counting the handshakes
        // already on the way: the next order finds one ready while this one is in flight, and
        // the cancel's is never the one an order waits on. Connections in use come back on top
        // of these and go stale unused.
        let mut refilled = Ok(());
        while c.idle.len() + c.connecting < PURPOSES.len() {
            if let Err(error) = c.connect() {
                refilled = Err(error);
                break;
            }
        }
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
                c.idle.push(((conn, guard), Instant::now()));
            }
        }
    }
}
