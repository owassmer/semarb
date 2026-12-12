//! One TLS connector for each authorized HTTP origin, never a connector per
//! request. Only the owner moves a checked-out socket into a write. A request
//! that waited for setup must pass admission again on the new published cut.
use super::{
    clock, split_host_port, utc_from_wall_ns, Credentials, HandleGuard, HttpConnection,
    OrderTransport, ShutdownHandle, StopSignal, TrustStore, View,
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
struct Connector {
    host: String,
    port: u16,
    start: Option<SyncSender<()>>,
    done: Receiver<io::Result<Connection>>,
    worker: Option<JoinHandle<()>>,
    requested: bool,
    idle: Option<(Connection, Instant)>,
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
        let (start, requests) = mpsc::sync_channel(1);
        let (output, done) = mpsc::sync_channel(1);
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
                        Duration::from_secs(5),
                        Some(super::http::RESPONSE_LIMIT),
                        stop.flag(),
                        |socket| {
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
        start
            .try_send(())
            .map_err(|_| io::Error::other("prewarm failed"))?;
        Ok(Self {
            host,
            port,
            start: Some(start),
            done,
            worker: Some(worker),
            idle: None,
            failure: None,
            requested: true,
        })
    }
    fn collect(&mut self) {
        if !self.requested {
            return;
        }
        match self.done.try_recv() {
            Ok(Ok(conn)) => {
                self.idle = Some((conn, Instant::now()));
                self.failure = None;
            }
            Ok(Err(e)) => self.failure = Some(e),
            Err(TryRecvError::Disconnected) => {
                self.failure = Some(io::Error::other("connector stopped"))
            }
            Err(TryRecvError::Empty) => return,
        }
        self.requested = false;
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
    pub fn open(
        view: &View,
        overrides: &BTreeMap<String, String>,
        creds: &Credentials,
        trust: Arc<TrustStore>,
        stop: StopSignal,
        wake: WakeHandle,
    ) -> io::Result<Self> {
        let mut pool = BTreeMap::new();
        let now = utc_from_wall_ns(clock::now().wall_ns);
        for origin in view.word().into_iter().flat_map(|w| w.acting.iter()) {
            if creds.get(origin).is_none() || pool.contains_key(origin) {
                continue;
            }
            let Some(ep) = view.order_endpoint_config(origin, &now) else {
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
    pub fn waiting(&self, origin: &str) -> bool {
        self.0
            .get(origin)
            .is_some_and(|c| c.requested && c.idle.is_none())
    }
    pub fn take(&mut self, origin: &str, host: &str, port: u16) -> io::Result<Option<Connection>> {
        let c = self
            .0
            .get_mut(origin)
            .filter(|c| c.host == host && c.port == port)
            .ok_or_else(|| io::Error::other("order connector identity changed"))?;
        if let Some(((mut conn, guard), last)) = c.idle.take() {
            if last.elapsed() < Duration::from_secs(45) && conn.check_idle_alive() {
                return Ok(Some((conn, guard)));
            }
        }
        if let Some(err) = c.failure.take() {
            return Err(err);
        }
        if !c.requested {
            c.start
                .as_ref()
                .expect("active")
                .try_send(())
                .map_err(|_| io::Error::other("connector unavailable"))?;
            c.requested = true;
        }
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
                c.idle = Some(((conn, guard), Instant::now()));
            }
        }
    }
}
