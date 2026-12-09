//! The act loop: each act the custodian's fold admits tied, the right to send it made of the tie's
//! witness and the fold, the right spent on the connection its act goes on, and its use stated.
//!
//! Three kinds of thread carry a run's acts, and each waits only on what is its own to wait on.
//!
//! - **The fold's.** The run's own thread ([`crate::Custodian::carry`]) takes every record the run
//!   hands over, and it alone makes rights, since a right is made of the fold ([`Right::of`]). It
//!   never waits on a sync, a socket or the hold, and it states nothing itself: it waits in one
//!   place, its feed, for a record, a witness handed back, or the stop.
//! - **The custody thread** states what the run carries, every scope before any tie. Then it ties
//!   each act the fold admits, the ties handed in together sharing one trip to the drive, hands
//!   each witness back to the fold, and wakes it. It also states what the fold gives it to state:
//!   a right withheld because its act is outside the run's scope, or goes where the run opens no
//!   connection.
//! - **One owner per connection.** It opens its transport when its first right comes, spends each
//!   right on it, and states the use the moment the transport returns, before it awaits any reply;
//!   the use is whole by then (the permit and its reading, how the write went, the stream it went
//!   on). Then it reads what the connection receives, which the transport puts on the tape.
//!
//! **The stop** is a crash with a grace period, never less safe than one. In order:
//!
//! 1. the run's writes end: no write is entered on its streams from here, and the hold counts the
//!    appender alone, so nothing the other threads still hand over waits on the fold's thread,
//!    which runs the stop and takes no record while it does;
//! 2. every owner withholds each right it still holds, unsent, ends its connection, and is joined,
//!    having stated the use of every right it was given; each of its waits is bounded by its
//!    transport's timeouts;
//! 3. the custody thread states what it was given and is joined;
//! 4. the run says it stopped.
//!
//! A run killed before its stop is done leaves what a crash leaves: a tie with no use, which the
//! outcome relation settles from the origin's own records.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender, TryRecvError};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::Duration;

use codec::encode::Bound;
use exact::opt::Opt;
use exact::schema::Digest;
use exact::view::{Gave, Judged};
use intake::door::SENDS_ON;
use intake::fold::{Awaited, Own, Took};
use intake::sink::{self, NoRight, Permitted, Right, Unmade, Withheld};
use tape::gate::Gate;
use tape::receipt::{Receipt, Synced, Waker};
use tape::record::{Cut, StreamId};
use wire::gate::{NotEntered, Sent, Write};
use wire::poll::{WakeHandle, WakeablePoll};
use wire::ring::Ring;
use wire::tls::{Peer, TrustStore};
use wire::ws::{self, Upgrade};
use wire::{http1, ntp, tws, Opening};

use crate::{Custodian, Stopped};

/// Where a channel's connection goes, as its transport opens it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Endpoint {
    /// HTTP/1.1 over TLS (RFC 9112): the address connected to, the name the peer's certificate is
    /// verified for, and the host the requests name.
    Http {
        connect: String,
        server_name: String,
        host: String,
    },
    /// A WebSocket over TLS (RFC 6455): as for HTTP, and the target its upgrade request names.
    Ws {
        connect: String,
        server_name: String,
        host: String,
        target: String,
    },
    /// An NTP exchange over UDP (RFC 5905): the address of the time server.
    Ntp { connect: String },
    /// A TWS API session with IBKR's gateway: the address of its socket.
    Tws { connect: String },
}

impl Endpoint {
    /// The address the transport connects to, which the stream's opening names.
    fn connect(&self) -> &str {
        match self {
            Endpoint::Http { connect, .. }
            | Endpoint::Ws { connect, .. }
            | Endpoint::Ntp { connect }
            | Endpoint::Tws { connect } => connect,
        }
    }
}

/// How a run opens a TWS API session: the range of the API's versions it offers, the least server
/// version the gateway's reply must state for the session's requests to be read as they are
/// written, and the client's identifier its start names. Codec writes the session's units at
/// server version 228, the version its fixtures were read at (the gateway's replies of 7 December),
/// so a run offers `v228..228` and refuses a reply under 228.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TwsStart {
    pub versions: String,
    pub minimum: u32,
    pub client_id: i32,
}

impl TwsStart {
    /// The API's start, made from the gateway's reply (its server version, then the connection's
    /// time, each NUL-terminated): codec's start of the API at server version 228, naming the
    /// client and no optional capabilities, refused where the reply's server version is under the
    /// minimum.
    fn start_api(&self, reply: &[u8]) -> Result<Vec<u8>, String> {
        let field = reply
            .split(|byte| *byte == 0)
            .next()
            .ok_or_else(|| "the gateway's reply states no server version".to_owned())?;
        let version: u32 = std::str::from_utf8(field)
            .map_err(|_| "the gateway's server version is not text".to_owned())?
            .parse()
            .map_err(|_| "the gateway's server version is not a number".to_owned())?;
        if version < self.minimum {
            return Err(format!(
                "the gateway's server version {version} is under {}, so it would not read the \
                 session's requests as they are written",
                self.minimum
            ));
        }
        codec::ibkr_tws::Request::StartApi {
            client_id: self.client_id,
            optional_capabilities: String::new(),
        }
        .to_v228_payload()
        .map_err(|refusal| format!("the API's start does not encode: {refusal:?}"))
    }
}

/// Where each channel's connection goes, by the origin and the channel: none where the run opens no
/// connection for it.
pub type ChannelEndpoints = Box<dyn Fn(&str, &str) -> Option<Endpoint> + Send>;

/// What a run carries: the origins it reads under no key, the keys it holds, and where each
/// channel's connection goes.
pub struct Carrying {
    /// The origins the run reads under no key, each stated as a scope of the run's.
    pub public: Vec<String>,
    /// The keys the run holds, each stated as a scope of the run's under its origin.
    pub ring: Ring,
    /// Where each channel's connection goes: every right to send on a channel the run opens no
    /// connection for is withheld.
    pub endpoint: ChannelEndpoints,
    /// The roots a peer's certificate is verified against.
    pub trust: TrustStore,
    /// How long a connection may take to be made.
    pub connect_timeout: Duration,
    /// How long a read or a write on a connection may wait.
    pub io_timeout: Duration,
    /// How the run opens a TWS API session, where it opens one.
    pub tws: Option<TwsStart>,
}

/// A way for another thread (a signal's handler, the watch, a test) to stop a run that carries its
/// acts: its fold's thread sees it at once where it waits, or after the record it is taking.
#[derive(Clone)]
pub struct Stop {
    requested: Arc<AtomicBool>,
    waker: Waker,
}

impl Stop {
    pub(crate) fn new(requested: Arc<AtomicBool>, waker: Waker) -> Stop {
        Stop { requested, waker }
    }

    /// Ask the run to stop.
    pub fn request(&self) {
        self.requested.store(true, Ordering::SeqCst);
        self.waker.wake();
    }
}

/// Why a right is withheld unsent once the run has begun to stop.
const STOPPING: &str = "the run is stopping";

/// What the fold gives the custody thread.
enum Custodial {
    /// Tie this act, which the fold admitted.
    Tie(Digest),
    /// State this statement of the custodian's.
    State(Vec<u8>),
}

/// State a statement of the custodian's on its channel, stamped now. Whether the tape took it: one
/// it no longer takes is left as a crash leaves it.
fn stated(receipt: &Receipt, bytes: Vec<u8>) -> bool {
    let now = (receipt.clock())();
    receipt.state(SENDS_ON, bytes, now).is_ok()
}

/// Tie every act gathered, in one trip to the drive, hand their witnesses back to the fold and
/// wake it. Whether the tape still takes statements.
fn tied(
    receipt: &Receipt,
    ties: &mut Vec<Vec<u8>>,
    witnessed: &Sender<Vec<Synced>>,
    waker: &Waker,
) -> bool {
    if ties.is_empty() {
        return true;
    }
    match receipt.state_synced_each(SENDS_ON, std::mem::take(ties)) {
        Ok(witnesses) => {
            // A fold that has stopped makes no right of them.
            if witnessed.send(witnesses).is_ok() {
                waker.wake();
            }
            true
        }
        Err(_) => false,
    }
}

/// The custody thread: every scope the run carries stated, then each act the fold admits tied, the
/// ties handed in while one trip to the drive is under way sharing the next, and each statement
/// the fold gives it stated, until the fold gives it nothing more.
fn custody(
    receipt: &Receipt,
    scopes: Vec<Vec<u8>>,
    asks: &Receiver<Custodial>,
    witnessed: &Sender<Vec<Synced>>,
    waker: &Waker,
) {
    for scope in scopes {
        if !stated(receipt, scope) {
            return;
        }
    }
    let mut ties = Vec::new();
    while let Ok(first) = asks.recv() {
        let mut ask = Some(first);
        let mut ended = false;
        while let Some(given) = ask.take() {
            match given {
                Custodial::Tie(instruction) => ties.push(sink::tie(instruction, Opt::None)),
                Custodial::State(bytes) => {
                    if !tied(receipt, &mut ties, witnessed, waker) || !stated(receipt, bytes) {
                        return;
                    }
                }
            }
            match asks.try_recv() {
                Ok(next) => ask = Some(next),
                Err(TryRecvError::Empty) => {}
                Err(TryRecvError::Disconnected) => ended = true,
            }
        }
        if !tied(receipt, &mut ties, witnessed, waker) || ended {
            return;
        }
    }
}

/// The statement of a right's use, from what the transport did with it: the attempt, on the stream
/// the act's bytes went on, or the withhold.
fn use_of(sent: Sent<Permitted, Withheld>, stream: Option<StreamId>) -> Vec<u8> {
    match sent {
        Ok(attempted) => {
            let stream = stream.expect("a transport enters a write only on its open stream");
            match attempted.write {
                Write::Whole { r2 } => attempted.permit.whole(stream, r2),
                Write::Failed { reason } => attempted.permit.failed(stream, &reason),
            }
        }
        Err(NotEntered::Refused { withheld, .. } | NotEntered::Unready { withheld }) => {
            withheld.statement()
        }
    }
}

/// What every connection's owner shares.
#[derive(Clone)]
struct Owners {
    receipt: Receipt,
    ring: Arc<Ring>,
    trust: Arc<TrustStore>,
    connect_timeout: Duration,
    io_timeout: Duration,
    /// The run has begun to stop: every right an owner still holds is withheld, unsent.
    stopping: Arc<AtomicBool>,
    tws: Option<TwsStart>,
}

impl Owners {
    /// Spend a right without a write, for this reason, and state it.
    fn withhold(&self, right: Right, reason: String) {
        stated(&self.receipt, right.withhold(reason).statement());
    }

    /// Whether the run has begun to stop.
    fn stopping(&self) -> bool {
        self.stopping.load(Ordering::SeqCst)
    }
}

/// A connection's owner thread, the way to hand it rights, and, for an owner that waits on its
/// socket, the way to wake it.
struct Owner {
    rights: Sender<Right>,
    wake: Option<WakeHandle>,
    thread: JoinHandle<()>,
}

impl Owner {
    /// Wake an owner that waits on its socket, so it takes what it was handed.
    fn wake(&self) {
        if let Some(wake) = &self.wake {
            // A wake that fails leaves the owner to its socket's next readiness.
            match wake.wake() {
                Ok(()) | Err(_) => {}
            }
        }
    }
}

/// Start the owner of one connection, to the origin on the channel under a key or none, at its
/// endpoint.
fn owner(
    owners: &Owners,
    origin: String,
    channel: String,
    credential: Option<String>,
    endpoint: Endpoint,
) -> io::Result<Owner> {
    let (rights, given) = mpsc::channel();
    let (poll, wake) = match endpoint {
        Endpoint::Ws { .. } | Endpoint::Tws { .. } => {
            let (poll, wake) = WakeablePoll::new()?;
            (Some(poll), Some(wake))
        }
        Endpoint::Http { .. } | Endpoint::Ntp { .. } => (None, None),
    };
    let owners = owners.clone();
    let thread = thread::Builder::new()
        .name(format!("custodian: {origin} {channel}"))
        .spawn(move || {
            let opening = Opening {
                origin: &origin,
                channel: &channel,
                endpoint: endpoint.connect(),
            };
            match (&endpoint, poll) {
                (
                    Endpoint::Http {
                        connect,
                        server_name,
                        host,
                    },
                    _,
                ) => http(&owners, &opening, connect, server_name, host, &given),
                (Endpoint::Ntp { connect }, _) => exchanges(&owners, &opening, connect, &given),
                (
                    Endpoint::Ws {
                        connect,
                        server_name,
                        host,
                        target,
                    },
                    Some(poll),
                ) => {
                    let peer = Peer {
                        connect_addr: connect,
                        server_name,
                        trust: &owners.trust,
                        connect_timeout: owners.connect_timeout,
                    };
                    let upgrade = Upgrade {
                        host,
                        target,
                        headers: &[],
                        subprotocols: &[],
                    };
                    let socket = Socket {
                        opening: &opening,
                        peer: &peer,
                        upgrade: &upgrade,
                        credential: credential.as_deref(),
                    };
                    socket.own(&owners, &given, &poll);
                }
                (Endpoint::Tws { connect }, Some(poll)) => {
                    session(&owners, &opening, connect, &given, &poll);
                }
                (Endpoint::Ws { .. } | Endpoint::Tws { .. }, None) => {
                    unreachable!("an owner that waits on its socket is given its poll")
                }
            }
        })?;
    Ok(Owner {
        rights,
        wake,
        thread,
    })
}

/// A WebSocket connection's place: its stream's opening, its peer, its upgrade, and the key it
/// goes under, the upgrade signed with it.
struct Socket<'a> {
    opening: &'a Opening<'a>,
    peer: &'a Peer<'a>,
    upgrade: &'a Upgrade<'a>,
    credential: Option<&'a str>,
}

impl Socket<'_> {
    /// Own the connection: connect when a right comes and none is open, send each act as a message
    /// on it and state its use, and between rights read every message it receives, waiting on the
    /// socket and on the fold's wake at once. A connection lost is opened again for the next
    /// right. At the stop, the desk's side closes it (RFC 6455 section 7.1.2) and ends its stream.
    fn own(&self, owners: &Owners, given: &Receiver<Right>, poll: &WakeablePoll) {
        let mut connection: Option<ws::Connection> = None;
        'run: loop {
            loop {
                match given.try_recv() {
                    Ok(right) => self.spend(owners, right, &mut connection),
                    Err(TryRecvError::Empty) => break,
                    Err(TryRecvError::Disconnected) => break 'run,
                }
            }
            let Some(made) = connection.as_mut() else {
                // With no connection open there is nothing to read: wait for the next right.
                match given.recv() {
                    Ok(right) => self.spend(owners, right, &mut connection),
                    Err(_) => break 'run,
                }
                continue;
            };
            let lost = match made.wait(poll, None) {
                Ok(ready) if ready.socket_readable || ready.socket_hangup_or_err => {
                    // The transport puts what arrives on the tape; a close from the origin, or a
                    // fault, has ended the stream.
                    matches!(made.recv(), Ok(ws::Event::Close) | Err(_))
                }
                Ok(_) => false,
                Err(_) => true,
            };
            if lost {
                if let Some(made) = connection.take() {
                    match made.end() {
                        Ok(()) | Err(_) => {}
                    }
                }
            }
        }
        if let Some(mut made) = connection {
            match made.close(1000, "the run stopped") {
                Ok(_) | Err(_) => {}
            }
            match made.end() {
                Ok(()) | Err(_) => {}
            }
        }
    }

    /// Spend a right on the connection, opening it first where none is open, and state its use.
    fn spend(&self, owners: &Owners, right: Right, connection: &mut Option<ws::Connection>) {
        if owners.stopping() {
            owners.withhold(right, STOPPING.to_owned());
            return;
        }
        if connection.is_none() {
            let signer = match self.credential {
                Some(key) => match owners.ring.signer(self.opening.origin, key) {
                    Some(held) => Some(held),
                    None => {
                        let reason = format!("the run holds no key {key} for the act's origin");
                        owners.withhold(right, reason);
                        return;
                    }
                },
                None => None,
            };
            match ws::Connection::connect(
                &owners.receipt,
                self.opening,
                self.peer,
                self.upgrade,
                signer,
                Some(owners.io_timeout),
            ) {
                Ok(made) => *connection = Some(made),
                Err(error) => {
                    owners.withhold(right, format!("the connection was not made: {error:?}"));
                    return;
                }
            }
        }
        let Some(made) = connection.as_mut() else {
            unreachable!("a connection was opened above");
        };
        let stream = made.stream();
        let sent = made.send(right);
        stated(&owners.receipt, use_of(sent, stream));
    }
}

/// The owner of a TWS API session with IBKR's gateway: it opens the session when a right comes and
/// none is open, sends each request and states its use, and between rights reads every unit the
/// session receives, waiting on its socket and on the fold's wake at once. A session lost is
/// opened again for the next right; at the stop its stream ends.
fn session(
    owners: &Owners,
    opening: &Opening<'_>,
    connect: &str,
    given: &Receiver<Right>,
    poll: &WakeablePoll,
) {
    let mut connection: Option<tws::Connection> = None;
    'run: loop {
        loop {
            match given.try_recv() {
                Ok(right) => spend_on_session(owners, opening, connect, right, &mut connection),
                Err(TryRecvError::Empty) => break,
                Err(TryRecvError::Disconnected) => break 'run,
            }
        }
        let Some(made) = connection.as_mut() else {
            match given.recv() {
                Ok(right) => spend_on_session(owners, opening, connect, right, &mut connection),
                Err(_) => break 'run,
            }
            continue;
        };
        let lost = match made.wait(poll, None) {
            // The transport puts what arrives on the tape; a fault has ended the stream.
            Ok(ready) if ready.socket_readable || ready.socket_hangup_or_err => {
                made.recv().is_err()
            }
            Ok(_) => false,
            Err(_) => true,
        };
        if lost {
            if let Some(made) = connection.take() {
                match made.end() {
                    Ok(()) | Err(_) => {}
                }
            }
        }
    }
    if let Some(made) = connection {
        match made.end() {
            Ok(()) | Err(_) => {}
        }
    }
}

/// Spend a right on the session, opening it first where none is open, and state its use.
fn spend_on_session(
    owners: &Owners,
    opening: &Opening<'_>,
    connect: &str,
    right: Right,
    connection: &mut Option<tws::Connection>,
) {
    if owners.stopping() {
        owners.withhold(right, STOPPING.to_owned());
        return;
    }
    if connection.is_none() {
        let Some(start) = &owners.tws else {
            owners.withhold(right, "the run states no TWS start".to_owned());
            return;
        };
        let begun = tws::Connection::connect(
            &owners.receipt,
            opening,
            connect,
            owners.connect_timeout,
            tws::Start {
                versions: &start.versions,
                start_api: |reply: &[u8]| start.start_api(reply),
            },
        );
        match begun {
            Ok(made) => *connection = Some(made),
            Err(error) => {
                owners.withhold(right, format!("the session did not open: {error}"));
                return;
            }
        }
    }
    let Some(made) = connection.as_mut() else {
        unreachable!("a session was opened above");
    };
    let stream = made.stream();
    let sent = made.send(right);
    stated(&owners.receipt, use_of(sent, stream));
}

/// The owner of an HTTP/1.1 connection: it connects when a right comes and none is open that can
/// carry another exchange, sends each act, states its use, then reads the answer.
fn http(
    owners: &Owners,
    opening: &Opening<'_>,
    connect: &str,
    server_name: &str,
    host: &str,
    given: &Receiver<Right>,
) {
    let mut connection: Option<http1::Connection> = None;
    for right in given {
        if owners.stopping() {
            owners.withhold(right, STOPPING.to_owned());
            continue;
        }
        let mut made = match connection.take() {
            Some(made) if made.is_reusable() => made,
            given_up => {
                if let Some(made) = given_up {
                    match made.close() {
                        Ok(()) | Err(_) => {}
                    }
                }
                let peer = Peer {
                    connect_addr: connect,
                    server_name,
                    trust: &owners.trust,
                    connect_timeout: owners.connect_timeout,
                };
                match http1::Connection::connect(
                    &owners.receipt,
                    opening,
                    &peer,
                    host,
                    Some(owners.io_timeout),
                ) {
                    Ok(made) => made,
                    Err(error) => {
                        owners.withhold(right, format!("the connection was not made: {error:?}"));
                        continue;
                    }
                }
            }
        };
        let stream = made.stream();
        let sent = made.send(right, &owners.ring);
        let attempted = sent.is_ok();
        stated(&owners.receipt, use_of(sent, stream));
        // The answer is read once the use is stated, and the transport puts it on the stream. A
        // read that fails has ended the stream, and the connection is given up.
        if attempted && made.receive().is_err() {
            continue;
        }
        connection = Some(made);
    }
    if let Some(made) = connection {
        match made.close() {
            Ok(()) | Err(_) => {}
        }
    }
}

/// The owner of a time server's exchanges: one exchange, on a stream of its own, for each act. It
/// sends the act, states its use, then reads the server's datagram within the timeout.
fn exchanges(owners: &Owners, opening: &Opening<'_>, connect: &str, given: &Receiver<Right>) {
    for right in given {
        if owners.stopping() {
            owners.withhold(right, STOPPING.to_owned());
            continue;
        }
        let mut exchange =
            match ntp::Exchange::open(&owners.receipt, opening, connect, owners.io_timeout) {
                Ok(exchange) => exchange,
                Err(error) => {
                    owners.withhold(right, format!("the exchange was not opened: {error:?}"));
                    continue;
                }
            };
        let stream = exchange.stream();
        let sent = exchange.send(right);
        let attempted = sent.is_ok();
        stated(&owners.receipt, use_of(sent, stream));
        if attempted {
            match exchange.receive() {
                // A server that does not answer within the timeout leaves the exchange to end.
                Ok(_) | Err(_) => {}
            }
        }
        match exchange.end() {
            Ok(()) | Err(_) => {}
        }
    }
}

/// The fold's side of the loop: what the run carries, its connections' owners, and the witnesses
/// whose tie the fold has not yet taken.
struct Carrier {
    /// Every scope the run stated it carries: an origin, and the key's identifier or none.
    held: BTreeSet<(String, Option<String>)>,
    endpoint: ChannelEndpoints,
    owners: Owners,
    /// The owner of each connection, by its origin, channel and key.
    open: BTreeMap<(String, String, Option<String>), Owner>,
    /// Witnesses handed back before the fold took their tie, by the tie's place.
    waiting: BTreeMap<u64, Synced>,
    to_custody: Sender<Custodial>,
}

impl Carrier {
    /// Give the custody thread something to do. A custody thread that has gone does nothing more,
    /// and what it was given is left as a crash leaves it.
    fn give(&self, custodial: Custodial) {
        match self.to_custody.send(custodial) {
            Ok(()) | Err(_) => {}
        }
    }

    /// A witness handed back: the right, where the fold has taken its tie and the act is eligible;
    /// kept until the fold takes the tie, where it has not yet. A tie that came late, or tied
    /// nothing awaited, makes no right, and nothing is sent.
    fn witnessed(&mut self, witness: Synced, own: &Own) {
        match Right::of(witness, own) {
            Ok(right) => self.route(right),
            Err(Unmade {
                why: NoRight::NotYetTaken,
                witness,
            }) => {
                self.waiting.insert(witness.record().0, witness);
            }
            Err(Unmade { .. }) => {}
        }
    }

    /// A right, to the owner of its act's connection, which is started for its first right; or
    /// withheld, where the act is outside what the run carries or goes where it opens no
    /// connection.
    fn route(&mut self, right: Right) {
        let scope = (
            right.origin().to_owned(),
            right.credential().map(str::to_owned),
        );
        if !self.held.contains(&scope) {
            self.give(Custodial::State(right.out_of_scope()));
            return;
        }
        let at = (scope.0, right.channel().to_owned(), scope.1);
        if !self.open.contains_key(&at) {
            let Some(endpoint) = (self.endpoint)(&at.0, &at.1) else {
                let reason = format!("the run opens no connection for {}", at.1);
                self.give(Custodial::State(right.withhold(reason).statement()));
                return;
            };
            match owner(
                &self.owners,
                at.0.clone(),
                at.1.clone(),
                at.2.clone(),
                endpoint,
            ) {
                Ok(started) => {
                    self.open.insert(at.clone(), started);
                }
                Err(error) => {
                    let reason = format!("the connection's owner did not start: {error}");
                    self.give(Custodial::State(right.withhold(reason).statement()));
                    return;
                }
            }
        }
        let owner = self.open.get(&at).expect("its owner was started above");
        match owner.rights.send(right) {
            Ok(()) => owner.wake(),
            Err(mpsc::SendError(right)) => {
                // An owner whose thread has ended spends no right of its own: withheld.
                let reason = "the connection's owner has ended".to_owned();
                self.give(Custodial::State(right.withhold(reason).statement()));
            }
        }
    }
}

/// Carry out the acts a run's fold admits until the run is asked to stop or its tape is closed,
/// then stop the run in order. The cut the tape stops at.
pub(crate) fn carry(mut custodian: Custodian, carrying: Carrying) -> Result<Cut, Stopped> {
    let receipt = custodian.receipt();
    let Carrying {
        public,
        ring,
        endpoint,
        trust,
        connect_timeout,
        io_timeout,
        tws,
    } = carrying;
    // Every scope the run carries, stated before any tie: each key it holds, under its origin, and
    // each origin it reads under no key.
    let mut held = BTreeSet::new();
    let mut scopes = Vec::new();
    for key in ring.holdings() {
        scopes.push(sink::holding(key.origin(), Some(key.fingerprint())));
        held.insert((key.origin().to_owned(), Some(key.fingerprint().to_owned())));
    }
    for origin in public {
        scopes.push(sink::holding(&origin, None));
        held.insert((origin, None));
    }
    let waker = custodian.own.waker();
    let (to_custody, asks) = mpsc::channel();
    let (to_fold, witnessed) = mpsc::channel();
    let custody_thread = {
        let receipt = receipt.clone();
        let waker = waker.clone();
        thread::Builder::new()
            .name("custodian: custody".to_owned())
            .spawn(move || custody(&receipt, scopes, &asks, &to_fold, &waker))
            .expect("a thread for the run's custody")
    };
    let mut carrier = Carrier {
        held,
        endpoint,
        owners: Owners {
            receipt,
            ring: Arc::new(ring),
            trust: Arc::new(trust),
            connect_timeout,
            io_timeout,
            stopping: Arc::new(AtomicBool::new(false)),
            tws,
        },
        open: BTreeMap::new(),
        waiting: BTreeMap::new(),
        to_custody,
    };
    let carried = loop {
        if custodian.requested.load(Ordering::SeqCst) {
            break Ok(());
        }
        match custodian.own.take_next_or_woken() {
            None => break Ok(()),
            Some(Err(not_taken)) => break Err(Stopped::Fold(not_taken)),
            Some(Ok(Awaited::Woken)) => {}
            Some(Ok(Awaited::Taken(delivered, took))) => {
                let place = delivered.record.seq.0;
                custodian.taken.store(place + 1, Ordering::SeqCst);
                if let Took::Gave {
                    gave:
                        Gave::Instructed {
                            instruction,
                            judged: Judged::Admitted,
                        },
                    ..
                } = took
                {
                    carrier.give(Custodial::Tie(instruction));
                }
                if let Some(witness) = carrier.waiting.remove(&place) {
                    carrier.witnessed(witness, &custodian.own);
                }
            }
        }
        loop {
            match witnessed.try_recv() {
                Ok(witnesses) => {
                    for witness in witnesses {
                        carrier.witnessed(witness, &custodian.own);
                    }
                }
                Err(TryRecvError::Empty | TryRecvError::Disconnected) => break,
            }
        }
    };
    // The stop. 1: no write is entered from here, and the hold counts the appender alone, so
    // nothing the other threads still hand over waits on this thread, which takes no record now.
    custodian.tape.begin_stop();
    // 2: every owner withholds what it still holds, unsent, ends its connection, and is joined,
    // having stated the use of every right it was given.
    carrier.owners.stopping.store(true, Ordering::SeqCst);
    let open = std::mem::take(&mut carrier.open);
    let threads: Vec<JoinHandle<()>> = open
        .into_values()
        .map(|owner| {
            let Owner {
                rights,
                wake,
                thread,
            } = owner;
            drop(rights);
            // An owner that waits on its socket is woken to find it is handed nothing more.
            if let Some(wake) = wake {
                match wake.wake() {
                    Ok(()) | Err(_) => {}
                }
            }
            thread
        })
        .collect();
    for thread in threads {
        match thread.join() {
            Ok(()) | Err(_) => {}
        }
    }
    // 3: the custody thread states what it was given, and is joined.
    drop(carrier);
    match custody_thread.join() {
        Ok(()) | Err(_) => {}
    }
    // 4: the run says it stopped.
    let closed = custodian.close();
    carried?;
    closed
}
