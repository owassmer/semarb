//! The act loop: each act the custodian's fold admits tied, the right to send it made of the tie's
//! witness and the fold, the right spent on the connection its act goes on, and its use stated.
//!
//! Three kinds of thread carry a run's acts, and each waits only on what is its own to wait on.
//!
//! - **The fold's.** The run's own thread ([`crate::Custodian::carry`]) takes every record the run
//!   hands over, and it alone makes rights, since a right is made of the fold ([`Right::of`]). It
//!   never waits on a sync, a socket or the hold, and it states nothing itself until the run stops:
//!   it waits in one place, its feed, for a record, a witness handed back, or the stop.
//! - **The custody thread** states what the run carries, every scope, the word the run was started
//!   on where it was started to act, and every connection it opens, before any tie. Then it ties
//!   each act the fold admits, the ties handed in together sharing one trip to the drive, hands
//!   each witness back to the fold, and wakes it. It also states what the fold gives it to state: a
//!   right withheld because its act is outside the run's scope, under a key it does not carry, on
//!   a connection it does not open, or, for an act whose effect outlives its sending, under a
//!   holding the run's word does not name.
//! - **One owner per connection.** It opens its transport when its first right comes, gives the
//!   connection's socket to the stop, spends each right on it, and states the use the moment the
//!   transport returns, before it awaits any reply; the use is whole by then (the permit and its
//!   reading, how the write went, the stream it went on). Then it reads what the connection
//!   receives, which the transport puts on the tape.
//!
//! **The stop** is a crash with a grace period, never less safe than one. It begins at its request,
//! from whichever thread asks ([`Stop::request`]), whatever the fold's thread is doing: the run's
//! writes end there, so no write is entered on its streams after the request returns, and the hold
//! counts the appender alone; every connection's socket is shut, so a read or a write in progress
//! returns at once, however a peer behaves; and no act is tied from there. Then, on the fold's
//! thread:
//!
//! 1. every owner withholds each right it still holds, unsent, ends its connection, and is joined,
//!    having stated the use of every right it was given;
//! 2. the custody thread states what it was given and is joined;
//! 3. every tie made durable while the run stopped, or whose record the fold had not taken when it
//!    stopped, has its right made and withheld: the fold takes every record handed over before
//!    then, and each witness still held becomes a withhold;
//! 4. the run says it stopped, which attests that every right it made has its use on the tape.
//!
//! Where it cannot attest that (an owner or the custody thread failed, or a witness could not be
//! given its use), the run abandons its tape instead: everything handed over is kept and nothing
//! says it stopped, exactly as a crash leaves it, a tie with no use, which the outcome relation
//! settles from the origin's own records. A run killed before its stop is done leaves the same.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender, TryRecvError};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use codec::encode::{Bound, Connection as Via};
use exact::instruct::Word;
use exact::opt::Opt;
use exact::schema::Digest;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{Gave, Judged};
use intake::door::SENDS_ON;
use intake::fold::{Awaited, Own, Took};
use intake::recording::{Carried, Carrying as Places, Writes};
use intake::sink::{self, NoRight, Permitted, Right, Unmade, Withheld};
use tape::directory::Grade;
use tape::gate::Gate;
use tape::receipt::{Reading, Receipt, Stopper, Synced, Waker};
use tape::record::{Cut, StreamId};
use wire::gate::{NotEntered, Sent, Write};
use wire::poll::{WakeHandle, WakeablePoll};
use wire::ring::Ring;
use wire::tls::{Peer, ShutdownHandle, TrustStore};
use wire::ws::{self, Upgrade};
use wire::{http1, ntp, tws, Opening};

use crate::endpoints::Served;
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
    /// The address the transport connects to, which the stream's opening names, and which names
    /// the connection's server.
    pub fn connect(&self) -> &str {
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

/// What a run carries: the origins it reads under no key, the keys it holds, and the connections
/// it opens.
pub struct Carrying {
    /// The origins the run reads under no key, each stated as a scope of the run's.
    pub public: Vec<String>,
    /// The keys the run holds, each stated as a scope of the run's under its origin.
    pub ring: Ring,
    /// The connections the run opens, each stated before any tie: every right to send on a
    /// connection the run does not open is withheld as outside its scope.
    pub connections: Vec<Served>,
    /// The roots a peer's certificate is verified against.
    pub trust: TrustStore,
    /// How long a connection may take to be made.
    pub connect_timeout: Duration,
    /// How long a read or a write on a connection may wait.
    pub io_timeout: Duration,
    /// How the run opens a TWS API session, where it opens one.
    pub tws: Option<TwsStart>,
    /// The word the run was started on to act, stated at its beginning beside its scopes: an act
    /// whose effect outlives its sending goes only under a holding it names. A run started on no
    /// word carries no such act.
    pub word: Option<Word>,
    /// The places of each act's unit that the custodian writes, as the catalog's rows carry them:
    /// a count on the stream, the instant the unit departs, the instruction's identity.
    pub places: Places,
}

/// The slot an owner holds its connection's socket in, for the stop to shut.
#[derive(Clone)]
struct Slot {
    socket: Arc<Mutex<Option<ShutdownHandle>>>,
    stopping: Arc<AtomicBool>,
}

impl Slot {
    fn held(&self) -> std::sync::MutexGuard<'_, Option<ShutdownHandle>> {
        self.socket
            .lock()
            .expect("no thread panics holding a connection's socket")
    }

    /// Give a connection's socket to the stop: false, with the socket shut, where the run has begun
    /// to stop, so a connection made as the run stops carries nothing. The run's stopping is read
    /// while the slot is held, and the stop marks it before it shuts any slot, so whichever comes
    /// second sees the other: no socket is given to a stop that has passed it by.
    fn hold(&self, socket: ShutdownHandle) -> bool {
        let mut held = self.held();
        if self.stopping.load(Ordering::SeqCst) {
            // A socket shut twice, or whose peer has gone, is shut: no fault.
            match socket.shut() {
                Ok(()) | Err(_) => {}
            }
            *held = None;
            return false;
        }
        *held = Some(socket);
        true
    }

    /// The connection is given up: its socket is the stop's no longer, and its handle closes.
    fn clear(&self) {
        *self.held() = None;
    }

    /// Shut the socket the slot holds, where it holds one.
    fn shut(&self) {
        if let Some(socket) = self.held().as_ref() {
            match socket.shut() {
                Ok(()) | Err(_) => {}
            }
        }
    }
}

/// The sockets of a run's connections, one slot for each connection's owner, which the stop shuts
/// from whichever thread asks for it.
#[derive(Default)]
pub(crate) struct Sockets {
    slots: Mutex<Vec<Slot>>,
}

impl Sockets {
    fn slots(&self) -> std::sync::MutexGuard<'_, Vec<Slot>> {
        self.slots
            .lock()
            .expect("no thread panics holding the run's sockets")
    }

    /// A slot for a new connection's owner.
    fn slot(&self, stopping: &Arc<AtomicBool>) -> Slot {
        let slot = Slot {
            socket: Arc::new(Mutex::new(None)),
            stopping: stopping.clone(),
        };
        self.slots().push(slot.clone());
        slot
    }

    /// Shut every connection's socket.
    fn shut_all(&self) {
        for slot in self.slots().iter() {
            slot.shut();
        }
    }
}

/// A way for another thread (a signal's handler, the floor, the stop file, a test) to stop a run. The
/// stop begins at the request, whatever the run's own thread is doing: no write is entered on the
/// run's streams once the request returns, the stop's cause is on the tape, every connection's
/// socket is shut, and the fold's thread is woken to carry the stop through.
#[derive(Clone)]
pub struct Stop {
    stopping: Arc<AtomicBool>,
    tape: Stopper,
    receipt: Receipt,
    /// The stop's cause has been stated.
    said: Arc<AtomicBool>,
    sockets: Arc<Sockets>,
    waker: Waker,
}

impl Stop {
    pub(crate) fn new(
        stopping: Arc<AtomicBool>,
        tape: Stopper,
        receipt: Receipt,
        said: Arc<AtomicBool>,
        sockets: Arc<Sockets>,
        waker: Waker,
    ) -> Stop {
        Stop {
            stopping,
            tape,
            receipt,
            said,
            sockets,
            waker,
        }
    }

    /// Stop the run, for this cause: mark it stopping, so every owner withholds what it is handed
    /// and no act is tied; begin the tape's stop, so no write is entered from here; state the cause
    /// on the tape's own channel, the first request's cause being the stop's; shut every
    /// connection's socket, so nothing in progress waits on a peer; and wake the fold's thread.
    /// Asking again changes nothing.
    pub fn request(&self, why: &str) {
        self.stopping.store(true, Ordering::SeqCst);
        self.tape.begin();
        if !self.said.swap(true, Ordering::SeqCst) {
            // A tape that takes nothing more does not take the cause: the run then ends as a crash
            // ends it, and the next writer states its stop.
            let now = (self.receipt.clock())();
            match self
                .receipt
                .state(tape::receipt::STOPPING, why.as_bytes().to_vec(), now)
            {
                Ok(_) | Err(_) => {}
            }
        }
        self.sockets.shut_all();
        self.waker.wake();
    }
}

/// Why a right is withheld unsent once the run has begun to stop.
const STOPPING: &str = "the run is stopping";

/// What the fold gives the custody thread.
enum Custodial {
    /// Tie this act, which the fold admitted, and whose effect outlives its sending or not.
    Tie { instruction: Digest, lasting: bool },
    /// State this statement of the custodian's.
    State(Vec<u8>),
}

/// State a statement of the custodian's on its channel, stamped now. Whether the tape took it: one
/// it no longer takes is left as a crash leaves it.
fn stated(receipt: &Receipt, bytes: Vec<u8>) -> bool {
    let now = (receipt.clock())();
    receipt.state(SENDS_ON, bytes, now).is_ok()
}

/// The ties gathered for the next trip to the drive, and whether the effect of any of their acts
/// outlives its sending.
#[derive(Default)]
struct Gathered {
    ties: Vec<Vec<u8>>,
    lasting: bool,
}

impl Gathered {
    /// Gather the tie of an act the fold admitted.
    fn tie(&mut self, instruction: Digest, lasting: bool) {
        self.ties.push(sink::tie(instruction, Opt::None));
        self.lasting = self.lasting || lasting;
    }

    /// The grade the gathered ties go to the drive at: the drive's own where the effect of any of
    /// their acts outlives its sending, since that act's right needs its commitment to survive a
    /// crash of the host ([`Right::of`]); the process's otherwise, a fraction of a millisecond where
    /// the drive's costs milliseconds.
    fn grade(&self) -> Grade {
        if self.lasting {
            Grade::Drive
        } else {
            Grade::Process
        }
    }
}

/// Tie every act gathered, in one trip to the drive at the grade they need, hand their witnesses
/// back to the fold and wake it; where the run has begun to stop, tie none of them, since an act
/// tied now would only be withheld. The next ties are gathered afresh. Whether the tape still takes
/// statements.
fn tied(
    receipt: &Receipt,
    gathered: &mut Gathered,
    stopping: &AtomicBool,
    witnessed: &Sender<Vec<Synced>>,
    waker: &Waker,
) -> bool {
    let taken = std::mem::take(gathered);
    if stopping.load(Ordering::SeqCst) || taken.ties.is_empty() {
        return true;
    }
    let grade = taken.grade();
    match receipt.state_synced_each(SENDS_ON, taken.ties, grade) {
        Ok(witnesses) => {
            // A fold that has stopped taking them finds them when it carries the stop through.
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
/// the fold gives it stated, until the fold gives it nothing more. Once the run has begun to stop
/// it ties nothing, and still states what it is given.
fn custody(
    receipt: &Receipt,
    scopes: Vec<Vec<u8>>,
    stopping: &AtomicBool,
    asks: &Receiver<Custodial>,
    witnessed: &Sender<Vec<Synced>>,
    waker: &Waker,
) {
    for scope in scopes {
        if !stated(receipt, scope) {
            return;
        }
    }
    let mut gathered = Gathered::default();
    while let Ok(first) = asks.recv() {
        let mut ask = Some(first);
        let mut ended = false;
        while let Some(given) = ask.take() {
            match given {
                Custodial::Tie {
                    instruction,
                    lasting,
                } => gathered.tie(instruction, lasting),
                Custodial::State(bytes) => {
                    if !tied(receipt, &mut gathered, stopping, witnessed, waker)
                        || !stated(receipt, bytes)
                    {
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
        if !tied(receipt, &mut gathered, stopping, witnessed, waker) || ended {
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
    /// The sockets the stop shuts.
    sockets: Arc<Sockets>,
    tws: Option<TwsStart>,
    /// The places of each act's unit the custodian writes.
    places: Arc<Places>,
}

/// The seconds from NTP's prime epoch, 0h 1 January 1900 UTC, to the Unix epoch, 0h 1 January 1970
/// UTC: 70 years of 365 days and 17 leap days (RFC 5905 section 6, Figure 4).
const NTP_EPOCH_TO_UNIX: u64 = 2_208_988_800;

/// Now, as NTP's 64-bit timestamp (RFC 5905 section 6): the seconds of the current era since
/// NTP's prime epoch in the high 32 bits, and their fraction in units of 2^-32 s in the low 32
/// bits. None where the host's clock reads before the Unix epoch.
fn ntp64_now() -> Option<u64> {
    let since = match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
        Ok(since) => since,
        Err(_) => return None,
    };
    // The era's seconds are the seconds since the prime epoch modulo 2^32 (section 6).
    let seconds = (since.as_secs() + NTP_EPOCH_TO_UNIX) & 0xffff_ffff;
    let fraction = (u64::from(since.subsec_nanos()) << 32) / 1_000_000_000;
    Some((seconds << 32) | fraction)
}

/// A right, with the act it is of as its unit carries it: each place its row says the custodian
/// writes, written. It is spent as the right is: its permit and its withhold are the right's.
struct Written {
    right: Right,
    act: Node,
}

impl Bound for Written {
    fn act(&self) -> &Node {
        &self.act
    }

    fn grammar(&self) -> &codec::Grammar {
        self.right.grammar()
    }

    fn origin(&self) -> &str {
        self.right.origin()
    }

    fn channel(&self) -> &str {
        self.right.channel()
    }

    fn credential(&self) -> Option<&str> {
        self.right.credential()
    }

    fn connection(&self) -> Via<'_> {
        self.right.connection()
    }
}

impl Gate for Written {
    type Permit = Permitted;
    type Withheld = Withheld;

    fn permit(self, taken: Reading<'_>) -> Result<Permitted, Withheld> {
        self.right.permit(taken)
    }

    fn withhold(self, reason: String) -> Withheld {
        self.right.withhold(reason)
    }
}

/// An object with a value put at a place within it: `within` the keys of the objects it is nested
/// in, from the outermost, and `key` its own, which the innermost gains at its end. Why not, where
/// no object stands at a key of `within`, or the innermost holds `key` already.
fn with_place(node: Node, within: &[String], key: &str, value: Node) -> Result<Node, String> {
    let Node::Object { mut members } = node else {
        return Err("no object stands there".to_owned());
    };
    match within.split_first() {
        None => {
            if members
                .iter()
                .any(|member| member.key.bytes() == key.as_bytes())
            {
                return Err("the frame holds it already".to_owned());
            }
            members.push(Member {
                key: Text::from_bytes(key.as_bytes()),
                value,
            });
        }
        Some((next, rest)) => {
            let Some(inner) = members
                .iter_mut()
                .find(|member| member.key.bytes() == next.as_bytes())
            else {
                return Err(format!("the frame holds no {next}"));
            };
            let held = std::mem::replace(&mut inner.value, Node::Null);
            inner.value = with_place(held, rest, key, value)?;
        }
    }
    Ok(Node::Object { members })
}

/// An act with each place its row says the custodian writes, written: a count, the stream's next
/// (`count` holds the last one written on the stream, none before its first); a departure, as
/// `departure` reads the host's clock as it is written; an identity, `identity` in its form. Why
/// not, where the act's frame is no object, already holds one of those places, or the clock reads
/// before the Unix epoch.
fn write_places(
    act: &Node,
    places: &[Carried],
    count: &mut u64,
    departure: impl Fn() -> Option<u64>,
    identity: &Digest,
) -> Result<Node, String> {
    let mut act = act.clone();
    for place in places {
        let value = match place.writes {
            Writes::Count => {
                *count += 1;
                Node::Number {
                    bytes: Text::from_bytes(count.to_string().as_bytes()),
                }
            }
            Writes::DepartureNtp64 => {
                let Some(now) = departure() else {
                    return Err("the host's clock reads before 1970".to_owned());
                };
                Node::Number {
                    bytes: Text::from_bytes(now.to_string().as_bytes()),
                }
            }
            Writes::IdentityLowerHex => Node::Text {
                bytes: Text::of(identity.lower_hex()),
            },
        };
        let shown = place.path.join(".");
        let Some((key, within)) = place.path.split_last() else {
            return Err("a place its row says the custodian writes names no key".to_owned());
        };
        act = with_place(act, within, key, value).map_err(|why| {
            format!("the act's frame takes no {shown}, the place its row says the custodian writes: {why}")
        })?;
    }
    Ok(act)
}

impl Owners {
    /// The right, with its act as its unit carries it: each place its row says the custodian
    /// writes, written ([`write_places`]), its departure read from the host's clock now. Withheld,
    /// with why, where the act's channel tells its frame as no one row, or the places cannot be
    /// written.
    fn written(&self, opening: &Opening<'_>, right: Right, count: &mut u64) -> Option<Written> {
        let places = match self
            .places
            .places(opening.origin, opening.channel, right.act())
        {
            Ok(places) => places.to_vec(),
            Err(untold) => {
                self.withhold(right, untold.to_string());
                return None;
            }
        };
        match write_places(right.act(), &places, count, ntp64_now, right.instruction()) {
            Ok(act) => Some(Written { right, act }),
            Err(why) => {
                self.withhold(right, why);
                None
            }
        }
    }
    /// Spend a right without a write, for this reason, and state it.
    fn withhold(&self, right: Right, reason: String) {
        stated(&self.receipt, right.withhold(reason).statement());
    }

    /// Whether the run has begun to stop.
    fn stopping(&self) -> bool {
        self.stopping.load(Ordering::SeqCst)
    }

    /// Give a connection's socket to the stop before the connection carries a right: true where it
    /// may carry it. Where the run has begun to stop, or the socket cannot be given (a connection
    /// the stop could not shut is never used), the right is withheld, with why.
    fn held(&self, slot: &Slot, socket: io::Result<ShutdownHandle>, right: Right) -> Option<Right> {
        match socket {
            Ok(socket) => {
                if slot.hold(socket) {
                    Some(right)
                } else {
                    self.withhold(right, STOPPING.to_owned());
                    None
                }
            }
            Err(error) => {
                let reason =
                    format!("the connection's socket could not be given to the stop: {error}");
                self.withhold(right, reason);
                None
            }
        }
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
/// endpoint, the run's connection of this ordinal there, with a slot for its socket among those the
/// stop shuts.
fn owner(
    owners: &Owners,
    origin: String,
    channel: String,
    credential: Option<String>,
    endpoint: Endpoint,
    ordinal: u64,
) -> io::Result<Owner> {
    let (rights, given) = mpsc::channel();
    let (poll, wake) = match endpoint {
        Endpoint::Ws { .. } | Endpoint::Tws { .. } => {
            let (poll, wake) = WakeablePoll::new()?;
            (Some(poll), Some(wake))
        }
        Endpoint::Http { .. } | Endpoint::Ntp { .. } => (None, None),
    };
    let slot = owners.sockets.slot(&owners.stopping);
    let owners = owners.clone();
    let thread = thread::Builder::new()
        .name(format!(
            "custodian: {origin} {channel} {} #{ordinal}",
            endpoint.connect()
        ))
        .spawn(move || {
            let opening = Opening {
                origin: &origin,
                channel: &channel,
                endpoint: endpoint.connect(),
                ordinal,
            };
            match (&endpoint, poll) {
                (
                    Endpoint::Http {
                        connect,
                        server_name,
                        host,
                    },
                    _,
                ) => http(&owners, &slot, &opening, connect, server_name, host, &given),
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
                        slot: &slot,
                    };
                    socket.own(&owners, &given, &poll);
                }
                (Endpoint::Tws { connect }, Some(poll)) => {
                    let session = Session {
                        opening: &opening,
                        connect,
                        slot: &slot,
                    };
                    session.own(&owners, &given, &poll);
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

/// A WebSocket connection's place: its stream's opening, its peer, its upgrade, the key it goes
/// under (the upgrade signed with it), and the slot its socket is held in for the stop.
struct Socket<'a> {
    opening: &'a Opening<'a>,
    peer: &'a Peer<'a>,
    upgrade: &'a Upgrade<'a>,
    credential: Option<&'a str>,
    slot: &'a Slot,
}

impl Socket<'_> {
    /// Own the connection: connect when a right comes and none is open, send each act as a message
    /// on it and state its use, and between rights read every message it receives, waiting on the
    /// socket and on the fold's wake at once. A connection lost is opened again for the next
    /// right. At the stop, the desk's side closes it (RFC 6455 section 7.1.2) and ends its stream.
    fn own(&self, owners: &Owners, given: &Receiver<Right>, poll: &WakeablePoll) {
        let mut connection: Option<ws::Connection> = None;
        // The last count written on the connection's stream: none before its first command.
        let mut count: u64 = 0;
        'run: loop {
            loop {
                match given.try_recv() {
                    Ok(right) => self.spend(owners, right, &mut connection, &mut count),
                    Err(TryRecvError::Empty) => break,
                    Err(TryRecvError::Disconnected) => break 'run,
                }
            }
            let Some(made) = connection.as_mut() else {
                // With no connection open there is nothing to read: wait for the next right.
                match given.recv() {
                    Ok(right) => self.spend(owners, right, &mut connection, &mut count),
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
                self.slot.clear();
                if let Some(made) = connection.take() {
                    match made.end() {
                        Ok(()) | Err(_) => {}
                    }
                }
            }
        }
        self.slot.clear();
        if let Some(mut made) = connection {
            match made.close(1000, "the run stopped") {
                Ok(_) | Err(_) => {}
            }
            match made.end() {
                Ok(()) | Err(_) => {}
            }
        }
    }

    /// Spend a right on the connection, opening it first where none is open, with the places its
    /// row says the custodian writes written, and state its use.
    fn spend(
        &self,
        owners: &Owners,
        right: Right,
        connection: &mut Option<ws::Connection>,
        count: &mut u64,
    ) {
        if owners.stopping() {
            owners.withhold(right, STOPPING.to_owned());
            return;
        }
        let right = if connection.is_none() {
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
            let made = match ws::Connection::connect(
                &owners.receipt,
                self.opening,
                self.peer,
                self.upgrade,
                signer,
                Some(owners.io_timeout),
            ) {
                Ok(made) => made,
                Err(error) => {
                    owners.withhold(right, format!("the connection was not made: {error:?}"));
                    return;
                }
            };
            let Some(right) = owners.held(self.slot, made.shutdown_handle(), right) else {
                match made.end() {
                    Ok(()) | Err(_) => {}
                }
                return;
            };
            *connection = Some(made);
            // A new connection is a new stream, whose commands are counted from its first.
            *count = 0;
            right
        } else {
            right
        };
        let Some(made) = connection.as_mut() else {
            unreachable!("a connection was opened above");
        };
        let Some(written) = owners.written(self.opening, right, count) else {
            return;
        };
        let stream = made.stream();
        let sent = made.send(written);
        stated(&owners.receipt, use_of(sent, stream));
    }
}

/// Whether a unit IBKR's gateway sends is its next valid order id, in either form the gateway writes
/// a message (its protobuf frame, or the NUL-delimited text of the versions before it): IBKR's
/// documentation makes that message the sign that the session is complete, and requests before it
/// liable to be dropped or to close the session.
pub(crate) fn is_next_valid_id(unit: &[u8]) -> bool {
    let next_valid_id = |kind: &codec::ibkr_tws::InboundKind| {
        matches!(kind, codec::ibkr_tws::InboundKind::NextValidId { .. })
    };
    let as_frame = match codec::ibkr_tws::decode_v228(unit) {
        Ok(read) => next_valid_id(&read.kind),
        Err(_) => false,
    };
    let as_text = match codec::ibkr_tws::decode_v187_text(unit) {
        Ok(read) => next_valid_id(&read.kind),
        Err(_) => false,
    };
    as_frame || as_text
}

/// A TWS API session's place: its stream's opening, the gateway's socket, and the slot the socket
/// is held in for the stop.
struct Session<'a> {
    opening: &'a Opening<'a>,
    connect: &'a str,
    slot: &'a Slot,
}

impl Session<'_> {
    /// Own the session with IBKR's gateway: open it when a right comes and none is open, send each
    /// request and state its use, and between rights read every unit the session receives, waiting
    /// on its socket and on the fold's wake at once. A session lost is opened again for the next
    /// right; at the stop its stream ends.
    fn own(&self, owners: &Owners, given: &Receiver<Right>, poll: &WakeablePoll) {
        let mut connection: Option<tws::Connection> = None;
        // The last count written on the session's stream: none before its first request.
        let mut count: u64 = 0;
        'run: loop {
            loop {
                match given.try_recv() {
                    Ok(right) => self.spend(owners, right, &mut connection, &mut count),
                    Err(TryRecvError::Empty) => break,
                    Err(TryRecvError::Disconnected) => break 'run,
                }
            }
            let Some(made) = connection.as_mut() else {
                match given.recv() {
                    Ok(right) => self.spend(owners, right, &mut connection, &mut count),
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
                self.slot.clear();
                if let Some(made) = connection.take() {
                    match made.end() {
                        Ok(()) | Err(_) => {}
                    }
                }
            }
        }
        self.slot.clear();
        if let Some(made) = connection {
            match made.end() {
                Ok(()) | Err(_) => {}
            }
        }
    }

    /// Spend a right on the session, opening it first where none is open, with the places its row
    /// says the custodian writes written, and state its use.
    fn spend(
        &self,
        owners: &Owners,
        right: Right,
        connection: &mut Option<tws::Connection>,
        count: &mut u64,
    ) {
        if owners.stopping() {
            owners.withhold(right, STOPPING.to_owned());
            return;
        }
        let right = if connection.is_none() {
            let Some(start) = &owners.tws else {
                owners.withhold(right, "the run states no TWS start".to_owned());
                return;
            };
            let begun = tws::Connection::connect(
                &owners.receipt,
                self.opening,
                self.connect,
                owners.connect_timeout,
                tws::Start {
                    versions: &start.versions,
                    start_api: |reply: &[u8]| start.start_api(reply),
                    ready: is_next_valid_id,
                    ready_within: owners.io_timeout,
                },
            );
            let made = match begun {
                Ok(made) => made,
                Err(error) => {
                    owners.withhold(right, format!("the session did not open: {error}"));
                    return;
                }
            };
            let Some(right) = owners.held(self.slot, made.shutdown_handle(), right) else {
                match made.end() {
                    Ok(()) | Err(_) => {}
                }
                return;
            };
            *connection = Some(made);
            // A new session is a new stream, whose requests are counted from its first.
            *count = 0;
            right
        } else {
            right
        };
        let Some(made) = connection.as_mut() else {
            unreachable!("a session was opened above");
        };
        let Some(written) = owners.written(self.opening, right, count) else {
            return;
        };
        let stream = made.stream();
        let sent = made.send(written);
        stated(&owners.receipt, use_of(sent, stream));
    }
}

/// The owner of an HTTP/1.1 connection: it connects when a right comes and none is open that can
/// carry another exchange, gives the connection's socket to the stop, sends each act, states its
/// use, then reads the answer.
fn http(
    owners: &Owners,
    slot: &Slot,
    opening: &Opening<'_>,
    connect: &str,
    server_name: &str,
    host: &str,
    given: &Receiver<Right>,
) {
    let mut connection: Option<http1::Connection> = None;
    // The last count written on the connection's stream: none before its first request.
    let mut count: u64 = 0;
    for right in given {
        if owners.stopping() {
            owners.withhold(right, STOPPING.to_owned());
            continue;
        }
        let (mut made, right) = match connection.take() {
            Some(made) if made.is_reusable() => (made, right),
            given_up => {
                slot.clear();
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
                let made = match http1::Connection::connect(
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
                };
                let Some(right) = owners.held(slot, made.shutdown_handle(), right) else {
                    match made.close() {
                        Ok(()) | Err(_) => {}
                    }
                    continue;
                };
                // A new connection is a new stream, whose requests are counted from its first.
                count = 0;
                (made, right)
            }
        };
        let Some(written) = owners.written(opening, right, &mut count) else {
            connection = Some(made);
            continue;
        };
        let stream = made.stream();
        let sent = made.send(written, &owners.ring);
        let attempted = sent.is_ok();
        stated(&owners.receipt, use_of(sent, stream));
        // The answer is read once the use is stated, and the transport puts it on the stream. A
        // read that fails, the stop's shut among the ways, has ended the stream, and the
        // connection is given up.
        if attempted && made.receive().is_err() {
            slot.clear();
            continue;
        }
        connection = Some(made);
    }
    slot.clear();
    if let Some(made) = connection {
        match made.close() {
            Ok(()) | Err(_) => {}
        }
    }
}

/// The owner of a time server's exchanges: one exchange, on a stream of its own, for each act. It
/// sends the act, states its use, then reads the server's datagram within the timeout, which bounds
/// how long the stop waits on it: a datagram socket has no peer to shut.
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
        // Each exchange is a stream of its own, whose one datagram is its first.
        let mut count: u64 = 0;
        let Some(written) = owners.written(opening, right, &mut count) else {
            match exchange.end() {
                Ok(()) | Err(_) => {}
            }
            continue;
        };
        let stream = exchange.stream();
        let sent = exchange.send(written);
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

/// A connection of the run's: the origin, the channel, the server by the host and port it connects
/// to, and its ordinal there.
type Connected = (String, String, String, u64);

/// The fold's side of the loop: what the run carries, its connections' owners, and the witnesses
/// whose tie the fold has not yet taken.
struct Carrier {
    /// Every scope the run stated it carries: an origin, and the key's identifier or none.
    held: BTreeSet<(String, Option<String>)>,
    /// The scopes the run's word names among those that may act: the only ones an act whose
    /// effect outlives its sending goes under. None where the run states no word.
    acting: BTreeSet<(String, Option<String>)>,
    /// Every connection the run stated it opens, and where its transport connects.
    endpoints: BTreeMap<Connected, Endpoint>,
    owners: Owners,
    /// The owner of each connection, by the connection and the key it goes under.
    open: BTreeMap<(Connected, Option<String>), Owner>,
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
    /// withheld as outside the run's scope, where its act goes under a key the run does not carry,
    /// on a connection the run does not open, or, where its effect outlives its sending, under a
    /// holding the run's word does not name.
    fn route(&mut self, right: Right) {
        let scope = (
            right.origin().to_owned(),
            right.credential().map(str::to_owned),
        );
        let named = right.connection();
        let connected: Connected = (
            scope.0.clone(),
            right.channel().to_owned(),
            named.server.to_owned(),
            named.ordinal,
        );
        let Some(endpoint) = self.endpoints.get(&connected).cloned() else {
            self.give(Custodial::State(right.out_of_scope()));
            return;
        };
        if !self.held.contains(&scope) {
            self.give(Custodial::State(right.out_of_scope()));
            return;
        }
        if right.lasting() && !self.acting.contains(&scope) {
            self.give(Custodial::State(right.out_of_scope()));
            return;
        }
        let at = (connected, scope.1);
        if !self.open.contains_key(&at) {
            match owner(
                &self.owners,
                at.0 .0.clone(),
                at.0 .1.clone(),
                at.1.clone(),
                endpoint,
                at.0 .3,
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
/// then stop the run in order. The cut the tape stops at; where the run cannot attest that every
/// right it made has its use on the tape, it abandons the tape and says why.
pub(crate) fn carry(mut custodian: Custodian, carrying: Carrying) -> Result<Cut, Stopped> {
    let receipt = custodian.receipt();
    let Carrying {
        public,
        ring,
        connections,
        trust,
        connect_timeout,
        io_timeout,
        tws,
        word,
        places,
    } = carrying;
    // Every scope the run carries, stated before any tie: each key it holds, under its origin, and
    // each origin it reads under no key; then the word it was started on, where it was started to
    // act; then each connection it opens.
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
    let mut acting = BTreeSet::new();
    if let Some(word) = word {
        for holding in &word.acting {
            let origin = String::from_utf8_lossy(holding.origin.bytes()).into_owned();
            let credential = match &holding.credential {
                Opt::Some { value } => Some(String::from_utf8_lossy(value.bytes()).into_owned()),
                Opt::None => None,
            };
            acting.insert((origin, credential));
        }
        scopes.push(sink::word(word));
    }
    // A connection to an origin the run carries under no key and none could carry no act.
    let carried: BTreeSet<String> = held.iter().map(|(origin, _)| origin.clone()).collect();
    let mut endpoints = BTreeMap::new();
    for served in connections {
        if !carried.contains(&served.origin) {
            continue;
        }
        scopes.push(sink::opening(
            &served.origin,
            &served.channel,
            &served.server,
            served.ordinal,
        ));
        endpoints.insert(
            (served.origin, served.channel, served.server, served.ordinal),
            served.endpoint,
        );
    }
    let waker = custodian.own.waker();
    let (to_custody, asks) = mpsc::channel();
    let (to_fold, witnessed) = mpsc::channel();
    let custody_thread = {
        let receipt = receipt.clone();
        let waker = waker.clone();
        let stopping = custodian.stopping.clone();
        thread::Builder::new()
            .name("custodian: custody".to_owned())
            .spawn(move || custody(&receipt, scopes, &stopping, &asks, &to_fold, &waker))
            .expect("a thread for the run's custody")
    };
    let mut carrier = Carrier {
        held,
        acting,
        endpoints,
        owners: Owners {
            receipt: receipt.clone(),
            ring: Arc::new(ring),
            trust: Arc::new(trust),
            connect_timeout,
            io_timeout,
            stopping: custodian.stopping.clone(),
            sockets: custodian.sockets.clone(),
            tws,
            places: Arc::new(places),
        },
        open: BTreeMap::new(),
        waiting: BTreeMap::new(),
        to_custody,
    };
    let carried = loop {
        if custodian.stopping.load(Ordering::SeqCst) {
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
                    // Whether the act's effect outlives its sending, so its tie goes to the drive
                    // at the drive's own grade. An act the view does not keep makes no right, and
                    // its tie goes at that grade too, the one no right refuses.
                    let lasting = match custodian.own.view().act(&instruction) {
                        Some(entry) => entry.lasting(),
                        None => true,
                    };
                    carrier.give(Custodial::Tie {
                        instruction,
                        lasting,
                    });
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
    // The stop began at its request; a loop that ended because the tape closed or the fold failed
    // begins it here, as a request would, for that cause.
    let why = match &carried {
        Ok(()) => "the run's tape takes nothing more".to_owned(),
        Err(stopped) => stopped.to_string(),
    };
    custodian.stop().request(&why);
    let mut unattested: Vec<String> = Vec::new();
    // 1: every owner withholds what it still holds, unsent, ends its connection, and is joined,
    // having stated the use of every right it was given.
    let open = std::mem::take(&mut carrier.open);
    let threads: Vec<(String, JoinHandle<()>)> = open
        .into_iter()
        .map(|(((origin, channel, server, ordinal), _), owner)| {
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
            (format!("{origin} {channel} at {server} #{ordinal}"), thread)
        })
        .collect();
    for (connection, thread) in threads {
        if thread.join().is_err() {
            unattested.push(format!(
                "the owner of the connection to {connection} failed"
            ));
        }
    }
    // 2: the custody thread states what it was given, ties nothing more, and is joined.
    let waiting = std::mem::take(&mut carrier.waiting);
    drop(carrier);
    if custody_thread.join().is_err() {
        unattested.push("the custody thread failed".to_owned());
    }
    // 3: the fold takes every record handed over before now, and every witness still held (a tie
    // made durable as the run stopped, or one whose record the fold had not taken) has its right
    // made and withheld. Nothing hands over a tie from here, so what the fold must take is bounded.
    let until = custodian.receipt().next_seq().0;
    let mut fold_stands = carried.is_ok();
    while fold_stands && custodian.taken.load(Ordering::SeqCst) < until {
        match custodian.own.take_waiting() {
            Some(Ok((delivered, _))) => custodian
                .taken
                .store(delivered.record.seq.0 + 1, Ordering::SeqCst),
            Some(Err(_)) | None => fold_stands = false,
        }
    }
    let mut witnesses: Vec<Synced> = waiting.into_values().collect();
    while let Ok(batch) = witnessed.try_recv() {
        witnesses.extend(batch);
    }
    for witness in witnesses {
        match Right::of(witness, &custodian.own) {
            Ok(right) => {
                if !stated(&receipt, right.withhold(STOPPING.to_owned()).statement()) {
                    unattested
                        .push("the tape did not take a withhold as the run stopped".to_owned());
                }
            }
            Err(Unmade {
                why: NoRight::NotYetTaken,
                witness,
            }) => unattested.push(format!(
                "the fold did not take the tie at record {}",
                witness.record().0
            )),
            // A tie that came late, or tied nothing awaited, owes no use: the fold settled it.
            Err(Unmade { .. }) => {}
        }
    }
    // 4: the run says it stopped only where it attests that every right it made has its use on
    // the tape; otherwise it ends as a crash ends it.
    if unattested.is_empty() {
        let closed = custodian.close();
        carried?;
        closed
    } else {
        let why = unattested.join("; ");
        match custodian.abandon() {
            Ok(_) => Err(Stopped::Abandoned { why }),
            Err(stopped) => Err(Stopped::Abandoned {
                why: format!("{why}; and the abandon: {stopped}"),
            }),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicBool;
    use std::sync::{mpsc, Arc};
    use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

    use exact::schema::Digest;
    use tape::directory::Grade;
    use tape::receipt::{self, Clock, Settings};
    use tape::record::{Digest as Named, Run, Stamp};

    use exact::tree::Member;
    use intake::recording::{Carried, Writes};

    use super::{is_next_valid_id, ntp64_now, tied, write_places, Gathered, NTP_EPOCH_TO_UNIX};

    fn text(written: &str) -> exact::text::Text {
        exact::text::Text::from_bytes(written.as_bytes())
    }

    /// An act's frame: an object of these keys, each holding a text.
    fn frame(keys: &[&str]) -> exact::tree::Node {
        exact::tree::Node::Object {
            members: keys
                .iter()
                .map(|key| Member {
                    key: text(key),
                    value: exact::tree::Node::Text { bytes: text(key) },
                })
                .collect(),
        }
    }

    /// What an object holds under a key, as the numeral or text it is.
    fn at(node: &exact::tree::Node, key: &str) -> Option<String> {
        let exact::tree::Node::Object { members } = node else {
            return None;
        };
        members
            .iter()
            .find(|member| member.key.bytes() == key.as_bytes())
            .and_then(|member| match &member.value {
                exact::tree::Node::Number { bytes } | exact::tree::Node::Text { bytes } => {
                    Some(String::from_utf8_lossy(bytes.bytes()).into_owned())
                }
                exact::tree::Node::Object { .. }
                | exact::tree::Node::Array { .. }
                | exact::tree::Node::Flag { .. }
                | exact::tree::Node::Null => None,
            })
    }

    /// Each place a row says the custodian writes is written into the act's unit: a count, one
    /// more than the last written on its stream, at every act in turn; the departure as the clock
    /// reads it; the instruction's identity as 64 lowercase hexadecimal digits. Each goes at its
    /// place however deep in objects it is (a create's client order id within its body), and
    /// nowhere else. A frame that holds such a place already, or lacks an object the place is
    /// within, is not written, and neither is one when the clock reads before 1970.
    #[test]
    fn the_custodian_writes_each_place_its_row_carries() {
        let identity = Digest::from_bytes(&[0xab; 32]).expect("32 bytes are a digest");
        let counted = [Carried {
            path: vec!["id".to_owned()],
            writes: Writes::Count,
        }];
        let mut count = 0;
        for expected in ["1", "2", "3"] {
            let written = write_places(
                &frame(&["cmd"]),
                &counted,
                &mut count,
                || Some(7),
                &identity,
            )
            .expect("the count is written");
            assert_eq!(at(&written, "id").as_deref(), Some(expected));
            assert_eq!(at(&written, "cmd").as_deref(), Some("cmd"));
        }
        let departing = [Carried {
            path: vec!["transmitTs".to_owned()],
            writes: Writes::DepartureNtp64,
        }];
        let written = write_places(
            &frame(&["li"]),
            &departing,
            &mut count,
            || Some(42),
            &identity,
        )
        .expect("the departure is written");
        assert_eq!(at(&written, "transmitTs").as_deref(), Some("42"));
        assert_eq!(count, 3, "a departure takes no count");
        let named = [Carried {
            path: vec!["client_id".to_owned()],
            writes: Writes::IdentityLowerHex,
        }];
        let written = write_places(&frame(&[]), &named, &mut count, || None, &identity)
            .expect("the identity is written");
        assert_eq!(at(&written, "client_id"), Some("ab".repeat(32)));
        // A place within an object: a create's client order id, within its body.
        let within = [Carried {
            path: vec!["body".to_owned(), "client_order_id".to_owned()],
            writes: Writes::IdentityLowerHex,
        }];
        let create = exact::tree::Node::Object {
            members: vec![
                Member {
                    key: text("method"),
                    value: exact::tree::Node::Text {
                        bytes: text("POST"),
                    },
                },
                Member {
                    key: text("body"),
                    value: frame(&["ticker"]),
                },
            ],
        };
        let written = write_places(&create, &within, &mut count, || None, &identity)
            .expect("a place within the body is written");
        let exact::tree::Node::Object { members } = &written else {
            panic!("the act is no object");
        };
        let body = &members
            .iter()
            .find(|member| member.key.bytes() == b"body")
            .expect("the body stays")
            .value;
        assert_eq!(at(body, "client_order_id"), Some("ab".repeat(32)));
        assert_eq!(at(body, "ticker").as_deref(), Some("ticker"));
        assert_eq!(
            at(&written, "client_order_id"),
            None,
            "the name went to the root, not where its row carries it"
        );
        assert!(
            write_places(&frame(&["method"]), &within, &mut count, || None, &identity).is_err(),
            "a place within a body was written into a frame that has none"
        );
        assert!(
            write_places(&written, &within, &mut count, || None, &identity).is_err(),
            "a body that holds the name already was written over"
        );
        assert!(
            write_places(&frame(&["id"]), &counted, &mut count, || None, &identity).is_err(),
            "a frame that holds the place already was written over"
        );
        assert!(
            write_places(&frame(&["li"]), &departing, &mut count, || None, &identity).is_err(),
            "a departure was written with no reading of the clock"
        );
    }

    /// The departure is NTP's 64-bit timestamp of now (RFC 5905 section 6): its high 32 bits the
    /// seconds since 1900 in the current era, its low 32 bits their fraction.
    #[test]
    fn a_departure_is_now_as_ntp_writes_a_timestamp() {
        let before = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("the clock is past 1970")
            .as_secs();
        let now = ntp64_now().expect("the clock is past 1970");
        let after = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("the clock is past 1970")
            .as_secs();
        let seconds = now >> 32;
        let era = |unix: u64| (unix + NTP_EPOCH_TO_UNIX) & 0xffff_ffff;
        assert!(
            era(before) <= seconds && seconds <= era(after),
            "the timestamp's seconds are not now's"
        );
    }

    /// A batch of ties goes to the drive at the drive's own grade where the effect of any act in it
    /// outlives its sending, and at the process's where none does: each witness states the grade
    /// its tie was given, and the next batch is gathered afresh.
    #[test]
    fn a_batch_holding_a_lasting_act_is_tied_with_the_drive() {
        let directory =
            std::env::temp_dir().join(format!("semarb-acts-graded-{}", std::process::id()));
        if directory
            .try_exists()
            .expect("the scratch directory is looked at")
        {
            std::fs::remove_dir_all(&directory).expect("an old scratch directory is removed");
        }
        let began = Instant::now();
        let clock: Clock = Arc::new(move || Stamp {
            wall_ns: u64::try_from(
                SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .expect("the wall clock is past 1970")
                    .as_nanos(),
            )
            .expect("the wall clock fits 64 bits"),
            monotonic_ns: u64::try_from(began.elapsed().as_nanos())
                .expect("the test's time fits 64 bits"),
        });
        let run = Run {
            process: u64::from(std::process::id()),
            monotonic_clock: "std::time::Instant, nanoseconds since the test began".to_owned(),
            host: "host".to_owned(),
            boot: "boot".to_owned(),
            binary: Named::of(b"a test"),
        };
        let settings = Settings {
            level: 3,
            segment_bytes: 256 << 10,
            mark_every: Duration::from_millis(20),
            hold_bytes: 64 << 20,
            feeds: 1,
        };
        let (tape, mut feeds) =
            receipt::open(&directory, &settings, run, clock).expect("the tape opens");
        let feed = feeds.pop().expect("the tape has its one feed");
        let waker = feed.waker();
        let receipt = tape.receipt();
        let stopping = AtomicBool::new(false);
        let (to_fold, witnessed) = mpsc::channel();
        let instruction = |n: u8| Digest::from_bytes(&[n; 32]).expect("32 bytes are a digest");
        for (lasting, grade) in [(false, Grade::Process), (true, Grade::Drive)] {
            let mut gathered = Gathered::default();
            gathered.tie(instruction(1), false);
            gathered.tie(instruction(2), lasting);
            assert!(tied(&receipt, &mut gathered, &stopping, &to_fold, &waker));
            let witnesses = witnessed
                .recv()
                .expect("the batch's witnesses are handed back");
            assert_eq!(witnesses.len(), 2);
            assert!(
                witnesses.iter().all(|witness| witness.grade() == grade),
                "a batch whose acts last ({lasting}) was not tied at {grade:?}"
            );
            assert!(
                gathered.ties.is_empty() && !gathered.lasting,
                "the next batch is gathered afresh"
            );
        }
        drop(feed);
        tape.close().expect("the tape closes");
        std::fs::remove_dir_all(&directory).expect("the scratch directory is removed");
    }

    /// IBKR's next valid order id makes a session ready, in its protobuf frame (its kind, 9, plus
    /// 200, then the order id as field 1) and in the text of the versions before it; its managed
    /// accounts, in either form, and a unit of nothing, do not.
    #[test]
    fn a_session_is_ready_at_the_gateway_s_next_valid_id() {
        assert!(is_next_valid_id(&[0, 0, 0, 209, 0x08, 0x01]));
        assert!(is_next_valid_id(b"9\x001\x001\x00"));
        assert!(!is_next_valid_id(b"15\x001\x00DUR416015\x00"));
        assert!(!is_next_valid_id(&[
            0, 0, 0, 215, 0x0a, 0x03, b'U', b'1', b'2'
        ]));
        assert!(!is_next_valid_id(&[]));
    }
}
