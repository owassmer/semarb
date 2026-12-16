//! Serve the catalog from capture's exact publication. Each listing, lifecycle and
//! custody watch reaches this process in the same order and under the same digest
//! as the desk. A lapped reader repairs its replica from capture's verified history.
//! A pin waits for its requested frontier, including a proven market-only tail.
//!
//! The socket is mode 0600, named `catalog`, and published ready: bound under a staging name,
//! given its mode, then renamed into place, as `tape::submission` publishes the order socket. A
//! connection is first sent the forms its frames are written in
//! (`view::custody::catalog_forms`), then each request it writes is answered in order; every frame
//! is a u32-LE byte count and that many bytes of `view::encoding`. Requests are answered between
//! slices of folding, so a request waits behind at most one slice.
//!
//! A search reads every listing the view holds, resolved (`View::resolved_listings`): it costs
//! this process a pass over the catalog, never the order path. It filters by issuer
//! (`Listing::belongs_to`), by kind (the registry of the listing's agreement), by parent (an
//! agreement in its lineage), and by `expiring_before`: a listing whose declared scheduled trading
//! close (`term:close time`, `Listing::scheduled_trading_close`) is certainly before the instant
//! (`UtcInstant::strictly_before`). A listing whose close is absent or conflicting cannot be said
//! to close before it, so it is not found. A listing's open instant is not among what the view
//! states of a listing, so a search naming one is refused, saying why.
//!
//! System One consumes the same paired view as listing and pin requests. Replies carry
//! the exclusive frontier of the semantic fold, including across recovery.
//!
//! Re-pinning (#2957): custody admits orders on the pins capture records
//! (`capture:custody/pin-listing`), and it does not fold the catalog, so a pinned listing's later
//! life reaches it only as a fresh pin. What custody holds of each pinned listing is what the
//! newest pin record of it states, which capture's exact fold keeps (`View::pinned`) and its
//! checkpoints carry. Where the life the catalog states for a pinned listing (its lifecycle,
//! determination and settlement finality, as the venue stated them: `PinListing::life`) differs
//! from the life custody holds, the catalog sends the listing's pin as it stands to capture's
//! `pins` lane (`tape::submission`), which records it. It compares after a restart, for every
//! pinned listing, and after each step, for the pinned listings the step states a life of or
//! records a pin of; a pin already on its way is not sent again. A thread of its own sends, in
//! order, so the fold never waits on capture: a pin capture does not answer goes again until
//! capture records it, and a pin capture refuses leaves the difference standing, so the next
//! comparison sends again.

use intake::{bus::{Followed, Follower, Publisher, Replica}, ops, Fold};
use mimalloc::MiMalloc;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read, Write},
    os::unix::{
        fs::{MetadataExt, PermissionsExt},
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    sync::mpsc,
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
use tape::{
    blob::BlobStore,
    record::Seq,
    store::TapeReader,
    submission::{Submitter, Unrecorded},
};
use view::{
    custody::{catalog_forms, CatalogReply, CatalogRequest, Pinned},
    encoding::{decode_all, Encoded},
    scoped_key, terms::OPEN_LISTING, BlobRead, Event, Key, Op, ScheduledTradingClose, Transition, View,
};

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

/// The socket's name in the tape's directory.
const SOCKET: &str = "catalog";

/// Its name while it is bound and given its mode, before it is published.
const STAGING: &str = ".catalog";

// classified(estimated_band): how long a request may wait behind folding; at the fold's ~6k records/s on an opening walk (0536Z, train-1) a slice is about a hundred records
const SLICE: Duration = Duration::from_millis(20);

// classified(estimated_band): how long a fold that has read the whole tape waits before reading again
const IDLE: Duration = Duration::from_millis(5);

// classified(estimated_band): how long a re-pin capture did not answer waits before it goes again
const RETRY: Duration = Duration::from_secs(1);

#[path = "catalog/factors.rs"]
mod factors;

/// Why a search naming an open instant is refused.
const NO_OPEN: &str = "a listing's open instant is not among what the view states of a listing; search by issuer, kind, parent and expiring_before";

/// The socket travels with the request until its reply is ready. Dropping a
/// withdrawn request closes the socket and wakes the thread waiting for it.
struct Asked {
    request: CatalogRequest,
    stream: UnixStream,
    reply_to: mpsc::Sender<(UnixStream, factors::Reply)>,
}

impl Asked {
    /// A client can shut down writes and still read the answer. Only a full
    /// hangup withdraws the ask. An interrupted check leaves it pending.
    fn withdrawn(&self) -> bool {
        use rustix::event::{poll, PollFd, PollFlags, Timespec};

        // Poll the reply direction. Darwin reports HUP on the read side
        // even when the client has only finished sending its request.
        let mut socket = [PollFd::new(&self.stream, PollFlags::OUT)];
        match poll(&mut socket, Some(&Timespec::default())) {
            Ok(_) => socket[0].revents().contains(PollFlags::HUP),
            Err(rustix::io::Errno::INTR) => false,
            Err(e) => {
                eprintln!("catalog: check a waiting client: {e}");
                false
            }
        }
    }
}

const USAGE: &str = "catalog serve --tape DIR --ring FILE [--blob-dir DIR]";

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let command = args.next();
    let rest: Vec<String> = args.collect();
    match command.as_deref() {
        Some("serve") => serve(&Serve::parse(&rest)?),
        Some(other) => Err(format!("unknown command {other}: {USAGE}")),
        None => Err(USAGE.to_owned()),
    }
}

/// Flags and their values, each given once.
fn flags(args: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut fields = BTreeMap::new();
    let mut words = args.iter();
    while let Some(flag) = words.next() {
        let value = words.next().ok_or_else(|| format!("{flag} needs a value"))?;
        if fields.insert(flag.clone(), value.clone()).is_some() {
            return Err(format!("{flag} is given twice"));
        }
    }
    Ok(fields)
}

fn none_left(fields: &BTreeMap<String, String>) -> Result<(), String> {
    if fields.is_empty() {
        return Ok(());
    }
    Err(format!("unknown arguments: {:?}", fields.keys()))
}

struct Serve {
    tape: PathBuf,
    ring: PathBuf,
    blob_dir: Option<PathBuf>,
}

impl Serve {
    fn parse(args: &[String]) -> Result<Self, String> {
        let mut fields = flags(args)?;
        let tape = PathBuf::from(fields.remove("--tape").ok_or("missing --tape")?);
        let ring = PathBuf::from(fields.remove("--ring").ok_or("missing --ring")?);
        let blob_dir = fields.remove("--blob-dir").map(PathBuf::from);
        none_left(&fields)?;
        Ok(Self {
            tape,
            ring,
            blob_dir,
        })
    }
}

/// The store the tape's governing bodies are read from: the tape's own, or `--blob-dir` where
/// capture keeps them elsewhere, as `capture checkpoint --blob-dir` reads them.
fn blob_store(tape: &Path, blob_dir: Option<&PathBuf>) -> Result<BlobStore, String> {
    let reader = TapeReader::open(tape).map_err(|e| format!("open the tape {}: {e}", tape.display()))?;
    Ok(match blob_dir {
        Some(dir) => reader.with_blob_dir(dir.clone()).blob_store(),
        None => reader.blob_store(),
    })
}

fn serve(options: &Serve) -> Result<(), String> {
    let tape = &options.tape;
    let dir = ops::store_dir(tape, &ops::identity());
    let blobs = blob_store(tape, options.blob_dir.as_ref())?;
    let bodies = desk::tape_bodies(blobs.clone());
    let mut identity = ring_identity(&options.ring)?;
    let mut follower = attach(&options.ring, &blobs)?;
    let epoch = factors::source_epoch(tape)?;
    let mut semantics = factors::Book::new(bodies.clone(), epoch)?;
    let mut history = History { dir, tape: tape.clone(), blobs, anchor: None };
    let listener = bind(tape)?;
    let (asks, asked) = mpsc::channel::<Asked>();
    thread::Builder::new()
        .name("catalog-listen".to_owned())
        .spawn(move || listen(&listener, &asks))
        .map_err(|e| format!("the listening thread: {e}"))?;
    println!("catalog: serving {} from exact ring {}", tape.join(SOCKET).display(), options.ring.display());
    let (send, sending) = mpsc::channel::<(Key, Vec<u8>)>();
    let (refuse, refused) = mpsc::channel::<Key>();
    let pins_to = Submitter::pins(tape);
    thread::Builder::new()
        .name("catalog-repin".to_owned())
        .spawn(move || repin_lane(|pin| pins_to.record(pin), &sending, &refuse, RETRY))
        .map_err(|e| format!("the re-pin thread: {e}"))?;
    let mut repins = Repins {
        queued: BTreeMap::new(),
        send,
        refused,
        bodies: bodies.clone(),
    };
    let mut held = Held::default();
    let mut reported = Instant::now();
    loop {
        let current = ring_identity(&options.ring)?;
        if current != identity {
            if factors::source_epoch(tape)? != epoch {
                return Err("catalog source epoch changed".into());
            }
            follower = reattach(&options.ring, follower.take_replica())?;
            identity = current;
            println!("catalog: attached to new capture run {}", follower.writer());
        }
        let caught_up = follow_slice(&mut follower, &mut history, &mut semantics, &mut repins, &mut reported)?;
        if ring_identity(&options.ring)? != identity {
            continue;
        }
        // Answer what was asked meanwhile, from the view as it stands, and what was held for a
        // receipt the fold has now taken.
        for Asked { request, stream, reply_to } in held.due(asked.try_iter(), follower.covered()) {
            let reply: factors::Reply = match route(&follower, request, Some(&*bodies)) {
                Ok(reply) => Box::new(move || reply),
                Err(request) => {
                    let cut = follower.covered();
                    let chain = follower.chain().ok_or("unlinked semantic prefix")?;
                    match semantics.prepare(&request, cut, chain) {
                        Ok(encode) => encode,
                        Err(why) => Box::new(move || CatalogReply::Unknown { cut, why }),
                    }
                }
            };
            if reply_to.send((stream, reply)).is_err() {
                eprintln!("catalog: a client left before its reply");
            }
        }
        if caught_up {
            thread::sleep(IDLE);
        }
    }
}

/// The pin requests whose `at_least` the fold has not reached. Each is answered on the step that
/// takes the receipt below it, so a pin never states the catalog short of the asker's own cut,
/// and the asker waits on its reply rather than asking again.
#[derive(Default)]
struct Held {
    asked: Vec<Asked>,
}

impl Held {
    /// Of the requests held and those just `asked`, the ones the fold can answer now that it has
    /// taken every receipt below `taken`; the rest stay held.
    fn due(&mut self, asked: impl IntoIterator<Item = Asked>, taken: u64) -> Vec<Asked> {
        let mut due = Vec::new();
        let waiting = std::mem::take(&mut self.asked);
        for ask in waiting.into_iter().filter(|ask| !ask.withdrawn()).chain(asked) {
            if let CatalogRequest::Pin { at_least, .. } = &ask.request {
                if *at_least > taken {
                    self.asked.push(ask);
                    continue;
                }
            }
            due.push(ask);
        }
        due
    }
}

/// Custody's pins, kept current. What custody holds of a pinned listing is what the tape's pin
/// records state, which the fold keeps ([`View::pinned`]) and a checkpoint restores; where the
/// life the catalog states for a pinned listing differs from the life custody holds, the listing's
/// pin as it stands goes to capture's `pins` lane to be recorded.
struct Repins {
    /// The life each sent pin states, by listing, until custody holds it or capture refuses it,
    /// so a difference already on its way is not sent again.
    queued: BTreeMap<Key, Vec<Event>>,
    /// Where a pin goes to be recorded ([`repin_lane`]).
    send: mpsc::Sender<(Key, Vec<u8>)>,
    /// The listings whose sent pin capture refused.
    refused: mpsc::Receiver<Key>,
    /// The tape's governing documents, which a pin carries, read by digest.
    bodies: reading::corpus::Bodies,
}

impl Repins {
    /// Every pinned listing, as at a start: custody may lack a life the tape stated before it.
    fn all(&mut self, view: &View, chain: [u8; 32]) -> Result<(), String> {
        self.heard();
        for held in view.pinned() {
            self.check(view, chain, held)?;
        }
        Ok(())
    }

    /// After a step: each pinned listing whose life it states (a lifecycle, a determination, a
    /// settlement's finality), or whose pin it records.
    fn named(transition: &Transition) -> BTreeSet<Key> {
        let mut named: BTreeSet<Key> = BTreeSet::new();
        for op in &transition.ops {
            if let Op::PinListing { held: Some(held), .. } = op {
                named.insert(scoped_key(held.listing.id()));
            }
        }
        for event in transition.events() {
            if let Event::LifecycleSignal { target, .. } = event {
                named.insert(scoped_key(target.id()));
            }
            if let Event::Determination { listing, .. } = event {
                named.insert(scoped_key(listing.id()));
            }
            if let Event::SettlementFinalized { listing } = event {
                named.insert(scoped_key(listing.id()));
            }
        }
        named
    }

    fn after(&mut self, view: &View, chain: [u8; 32], named: BTreeSet<Key>) -> Result<(), String> {
        self.heard();
        for key in named {
            if let Some(held) = view.held_pin(&key) {
                self.check(view, chain, held)?;
            }
        }
        Ok(())
    }

    /// The pins capture refused, as the re-pin lane named them back: no longer on their way.
    fn heard(&mut self) {
        while let Ok(key) = self.refused.try_recv() {
            self.queued.remove(&key);
        }
    }

    /// One pinned listing: its pin as it stands is sent where the life it states differs from
    /// the life custody holds and from the life a pin already on its way states.
    fn check(&mut self, view: &View, chain: [u8; 32], held: &Pinned) -> Result<(), String> {
        let key = scoped_key(held.listing.id());
        let fresh = match view.extract_pin_listing(&held.origin, &held.listing, chain, Some(&*self.bodies)) {
            Ok(Some(fresh)) => fresh,
            Ok(None) => {
                eprintln!(
                    "catalog: custody holds a pin of {} that the catalog does not declare at its cut",
                    String::from_utf8_lossy(held.listing.id().code())
                );
                return Ok(());
            }
            Err(why) => {
                eprintln!(
                    "catalog: the pin of {} cannot be read whole: {why}",
                    String::from_utf8_lossy(held.listing.id().code())
                );
                return Ok(());
            }
        };
        let life = fresh.life();
        if life == held.life() {
            self.queued.remove(&key);
            return Ok(());
        }
        if self.queued.get(&key) == Some(&life) {
            return Ok(());
        }
        if let Err(why) = fresh.validate() {
            eprintln!(
                "catalog: the pin of {} as it stands does not hold together: {why}",
                String::from_utf8_lossy(held.listing.id().code())
            );
            return Ok(());
        }
        let mut bytes = Vec::new();
        fresh.encode(&mut bytes);
        self.send
            .send((key.clone(), bytes))
            .map_err(|_| "the re-pin lane has stopped".to_owned())?;
        self.queued.insert(key, life);
        Ok(())
    }
}

/// Capture's `pins` lane as the catalog's pins reach it, in the order they were sent, each
/// recorded before the next goes: a pin capture does not answer goes again after `retry` until
/// capture does, so a later pin of a listing never overtakes an earlier one, and a pin capture
/// refuses is named back on `refused`, so the next comparison of its listing sends again.
fn repin_lane(
    mut record: impl FnMut(&[u8]) -> Result<String, Unrecorded>,
    sending: &mpsc::Receiver<(Key, Vec<u8>)>,
    refused: &mpsc::Sender<Key>,
    retry: Duration,
) {
    for (key, pin) in sending {
        loop {
            match record(pin.as_slice()) {
                Ok(reply) => {
                    println!("catalog: re-pinned, {reply}");
                    break;
                }
                Err(Unrecorded::Refused(why)) => {
                    eprintln!("catalog: capture refused a re-pin: {why}");
                    if refused.send(key).is_err() {
                        return;
                    }
                    break;
                }
                Err(Unrecorded::Unanswered(e)) => {
                    eprintln!("catalog: capture did not answer a re-pin, which goes again in {retry:?}: {e}");
                    thread::sleep(retry);
                }
            }
        }
    }
}

// Capture replaces the ring by rename. A mapping of the old inode can
// stay readable and idle indefinitely, even while the new run is publishing.
fn ring_identity(path: &Path) -> Result<(u64, u64), String> {
    let file = fs::metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    Ok((file.dev(), file.ino()))
}

fn attach(ring: &Path, blobs: &BlobStore) -> Result<Follower, String> {
    let folded = view::Folded { view: View::default(), market: view::Market::apart() };
    let replica = Replica::at(folded, Some(blobs.clone()), 0, [0; 32]);
    reattach(ring, replica)
}

fn reattach(ring: &Path, replica: Replica) -> Result<Follower, String> {
    let follower = Follower::attach(ring, replica).map_err(|e| format!("attach {}: {e}", ring.display()))?;
    if follower.full_observations() {
        return Err(format!("{} is a whole-market ring", ring.display()));
    }
    Ok(follower)
}

/// A follower can be lapped repeatedly during recovery. Keep both streams
/// readable until the next anchor is locked, or the follower reaches live.
struct History {
    dir: PathBuf,
    tape: PathBuf,
    blobs: BlobStore,
    anchor: Option<ops::ReadAnchor>,
}

impl History {
    fn recover(
        &mut self,
        follower: &mut Follower,
        reader: &mut reading::semantic::live::SystemOne,
    ) -> Result<(), String> {
        let target = follower.resumes_at();
        let mut replica = follower.take_replica();
        let start = replica.next();
        let chain = replica.chain().ok_or("catalog recovery needs a linked prefix")?;
        self.anchor = ops::ReadAnchor::hold(&self.dir, start).map_err(|e| format!("anchor at {start}: {e}"))?;
        let mut steps = if start == 0 {
            None
        } else {
            match ops::Steps::open_from(&self.dir, start, chain) {
                Ok(steps) => Some(steps),
                Err(error) => {
                    eprintln!("catalog: cannot continue at {start}: {error}; rebuilding from checkpoint");
                    None
                }
            }
        };
        // Checkpoints contain the view, but no past trials or retired listings.
        // A reader must see each transition between its cut and the ring.
        if start == 0 {
            match ops::Steps::open_store(&self.dir) {
                Ok(open) if open.chain() == chain => steps = Some(open),
                Ok(_) => eprintln!("catalog: semantic replay needs the tape prefix"),
                Err(error) => eprintln!("catalog: semantic tape replay: {error}"),
            }
        }
        if let Some(mut steps) = steps {
            let mut digest = steps.chain();
            if replica.chain() != Some(digest) {
                return Err(format!("unlinked exact store at {}", replica.next()));
            }
            let mut next = replica.next();
            while next < target {
                let Some(record) = steps.next_step().map_err(|e| e.to_string())? else {
                    if let Some(why) = steps.ended() {
                        eprintln!("catalog: exact steps end at {next}: {why}");
                    }
                    break;
                };
                // The store may already include the next run. A verified
                // link across the requested boundary proves a skipped tail.
                if record.step.cut() >= target {
                    next = target;
                    break;
                }
                replica.advance(&record.step).map_err(|e| format!("apply exact step at {next}: {e:?}"))?;
                reader.apply_transition(replica.view(), record.step.transition.events())?;
                digest = record.chain;
                next = replica.next();
            }
            replica = Replica::at(replica.into_folded(), Some(self.blobs.clone()), next, digest);
        }
        if replica.next() < target {
            // Publication can outrun storage or cross a recorded storage gap.
            // Rebuild the session at the checkpoint and verify the prefix join.
            let next = replica.next();
            let expected = replica.chain().ok_or("unlinked exact history")?;
            drop(replica);
            replica = self.bridge(next, expected, target, reader)?;
        }
        follower.resume_verified(replica).map_err(|e| format!("join exact ring at {target}: {e:?}"))?;
        println!("catalog: recovered exact receipts from {start} through {target} exclusive");
        Ok(())
    }

    fn replica(&self, publisher: Publisher) -> Replica {
        let next = publisher.taken();
        let chain = publisher.chain();
        Replica::at(publisher.into_folded(), Some(self.blobs.clone()), next, chain)
    }

    fn bridge(
        &self,
        next: u64,
        chain: [u8; 32],
        target: u64,
        semantic: &mut reading::semantic::live::SystemOne,
    ) -> Result<Replica, String> {
        let checkpoint = match next.checked_sub(1) {
            Some(at) => ops::resume_at(&self.dir, Some(self.blobs.clone()), at)
                .map_err(|e| format!("read bridge checkpoint: {e}"))?,
            None => None,
        };
        let mut publisher = match checkpoint {
            Some(resumed) => resumed.publisher,
            None => Publisher::new(Fold::exact_with_blob_store(self.blobs.clone())),
        };
        let mut reader = TapeReader::open_at(&self.tape, Seq(publisher.taken()))
            .map_err(|e| format!("open bridge tape: {e}"))?;
        for end in [next, target] {
            while publisher.taken() < end {
                let env = reader.read_next().map_err(|e| format!("read bridge tape: {e}"))?
                    .ok_or_else(|| format!("bridge tape ended at {} before {end}", publisher.taken()))?;
                let step = publisher.take(&env).map_err(|e| format!("bridge receipt {}: {e}", env.seq.0))?;
                if env.seq.0 >= next {
                    if let Some(step) = step {
                        semantic.apply_transition(publisher.view(), step.step.transition.events())?;
                    }
                }
            }
            if publisher.taken() != end || (end == next && publisher.chain() != chain) {
                return Err(format!("tape and exact history disagree at {end}"));
            }
        }
        Ok(self.replica(publisher))
    }
}

fn follow_slice(
    follower: &mut Follower,
    history: &mut History,
    semantics: &mut factors::Book,
    repins: &mut Repins,
    reported: &mut Instant,
) -> Result<bool, String> {
    let began = Instant::now();
    loop {
        match follower.poll_transition().map_err(|e| format!("follow exact ring: {e:?}"))? {
            Followed::Step((transition, chain)) => {
                history.anchor = None;
                semantics.one.apply_transition(follower.view(), transition.events())?;
                repins.after(follower.view(), chain, Repins::named(&transition))?;
                if reported.elapsed() >= Duration::from_secs(1) {
                    let now = SystemTime::now().duration_since(UNIX_EPOCH).map_err(|e| e.to_string())?;
                    println!("catalog: read through receipt {}, whose record is stamped {} ns, at {} ns",
                        transition.cut, transition.stamp.wall_ns, now.as_nanos());
                    *reported = Instant::now();
                }
            }
            Followed::Level if follower.covered() >= follower.resumes_at() => {
                history.anchor = None;
                return Ok(true);
            }
            // A restarted publisher can be idle at a nonzero initial cut
            // before any record exists to expose the missing prefix.
            Followed::Level | Followed::Gap { .. } => {
                history.recover(follower, &mut semantics.one)?;
                repins.all(follower.view(), follower.chain().ok_or("missing recovered chain")?)?;
            }
        }
        if began.elapsed() >= SLICE {
            return Ok(false);
        }
    }
}

/// Each issuer every one of whose endpoints that states its whole set of open listings has a
/// complete walk in the view: the issuers a search names all the open listings of, at its cut.
fn complete_issuers(view: &View) -> Vec<String> {
    let Some(stamp) = view.last_stamp() else {
        return Vec::new();
    };
    let at = view::terms::utc_from_wall_ns(stamp.wall_ns);
    let walked: BTreeSet<&str> = view.open_sets().keys().map(|(origin, _, _)| origin.as_str()).collect();
    walked
        .into_iter()
        .filter(|origin| {
            view.feed_manifest(origin, &at).is_some_and(|manifest| {
                let mut endpoints = manifest
                    .rest_endpoints
                    .iter()
                    .filter(|endpoint| endpoint.states_whole_set.as_deref() == Some(OPEN_LISTING))
                    .peekable();
                endpoints.peek().is_some()
                    && endpoints.all(|endpoint| {
                        view.open_sets()
                            .get(&((*origin).to_owned(), endpoint.channel.clone(), endpoint.path.clone()))
                            .is_some_and(|set| set.completed.is_some())
                    })
            })
        })
        .map(str::to_owned)
        .collect()
}

/// A request answered from the catalog's view at its cut; `chain` is the publisher's chain
/// through that cut, which a pin names.
fn route(publisher: &Follower, request: CatalogRequest, read: Option<BlobRead<'_>>) -> Result<CatalogReply, CatalogRequest> {
    let view = publisher.view();
    // The session has proved every receipt before this cut was folded or belonged
    // elsewhere. The latter advance the answer's coverage without changing the chain.
    let cut = publisher.covered();
    let Some(chain) = publisher.chain() else {
        return Ok(CatalogReply::Unknown { why: "unlinked catalog history".to_owned(), cut });
    };
    Ok(match request {
        CatalogRequest::Pin { origin, listing, .. } => {
            match view.extract_pin_listing(&origin, &listing, chain, read) {
                Err(why) => CatalogReply::Unknown {
                    why: format!("its pin cannot be read whole: {why}"),
                    cut,
                },
                Ok(Some(mut pin)) => {
                    pin.catalog_cut = cut;
                    match pin.validate() {
                        Ok(()) => CatalogReply::Pinned(Box::new(pin)),
                        Err(why) => CatalogReply::Unknown {
                            why: format!("its pin does not hold together: {why}"),
                            cut,
                        },
                    }
                }
                Ok(None) => CatalogReply::Unknown {
                    why: "the catalog holds no declaration of this listing at its cut".to_owned(),
                    cut,
                },
            }
        }
        CatalogRequest::Search {
            issuer,
            kind,
            parent,
            open_at,
            expiring_before,
        } => {
            if open_at.is_some() {
                return Ok(CatalogReply::Unknown {
                    why: NO_OPEN.to_owned(),
                    cut,
                });
            }
            let listings = view
                .resolved_listings()
                .filter(|listing| issuer.as_deref().is_none_or(|issuer| listing.belongs_to(issuer)))
                .filter(|listing| {
                    kind.as_deref()
                        .is_none_or(|kind| listing.agreement.id().registry() == kind.as_bytes())
                })
                .filter(|listing| {
                    parent
                        .as_deref()
                        .is_none_or(|parent| view.agreement_lineage(&listing.agreement).contains(parent))
                })
                .filter(|listing| {
                    expiring_before.as_deref().is_none_or(|before| {
                        matches!(listing.scheduled_trading_close(), ScheduledTradingClose::Declared(close) if close.strictly_before(before))
                    })
                })
                .map(|listing| listing.agreement)
                .collect();
            CatalogReply::Found {
                cut,
                listings,
                complete: complete_issuers(view),
            }
        }
        CatalogRequest::Factors { .. } | CatalogRequest::FactorsSince { .. } => return Err(request),
    })
}

/// The `catalog` socket in the tape's directory, published ready: bound under a staging name,
/// given mode 0600, then renamed into place, so a client never finds the name with no listener
/// behind it or with a wider mode.
fn bind(tape: &Path) -> Result<UnixListener, String> {
    let staging = tape.join(STAGING);
    match fs::remove_file(&staging) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("{}: {e}", staging.display())),
    }
    let listener = UnixListener::bind(&staging).map_err(|e| format!("bind {}: {e}", staging.display()))?;
    fs::set_permissions(&staging, fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("{}: {e}", staging.display()))?;
    fs::rename(&staging, tape.join(SOCKET)).map_err(|e| format!("publish {}: {e}", tape.join(SOCKET).display()))?;
    Ok(listener)
}

/// Accept connections for as long as the process runs, each conversed with on a thread of its
/// own.
fn listen(listener: &UnixListener, asks: &mpsc::Sender<Asked>) {
    for stream in listener.incoming() {
        match stream {
            Ok(stream) => {
                let asks = asks.clone();
                let spawned = thread::Builder::new()
                    .name("catalog-client".to_owned())
                    .spawn(move || {
                        if let Err(why) = converse(stream, &asks) {
                            eprintln!("catalog: a client: {why}");
                        }
                    });
                if let Err(e) = spawned {
                    eprintln!("catalog: a client's thread: {e}");
                }
            }
            Err(e) => eprintln!("catalog: accept: {e}"),
        }
    }
}

/// One client: the forms its frames are written in, then each request answered in order, until it
/// closes the connection between frames.
fn converse(mut stream: UnixStream, asks: &mpsc::Sender<Asked>) -> Result<(), String> {
    let mut bytes = Vec::new();
    catalog_forms().encode(&mut bytes);
    write_frame(&mut stream, &bytes).map_err(|e| format!("send the forms: {e}"))?;
    while let Some(request) = read_frame(&mut stream).map_err(|e| format!("read a request: {e}"))? {
        let request: CatalogRequest =
            decode_all(&request).map_err(|m| format!("a request this build does not read: {m:?}"))?;
        let (reply_to, replied) = mpsc::channel();
        asks.send(Asked { request, stream, reply_to })
            .map_err(|_| "the catalog's fold has stopped".to_owned())?;
        let Ok((connection, reply)) = replied.recv() else {
            return Ok(());
        };
        stream = connection;
        bytes.clear();
        reply().encode(&mut bytes);
        write_frame(&mut stream, &bytes).map_err(|e| format!("send a reply: {e}"))?;
    }
    Ok(())
}

/// A frame: its byte count as a u32, little-endian, then its bytes.
fn write_frame(stream: &mut UnixStream, bytes: &[u8]) -> io::Result<()> {
    let count = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "a frame longer than a u32 counts"))?;
    stream.write_all(&count.to_le_bytes())?;
    stream.write_all(bytes)
}

/// The next frame, or none where the client closed the connection between frames.
fn read_frame(stream: &mut UnixStream) -> io::Result<Option<Vec<u8>>> {
    let mut count = [0u8; std::mem::size_of::<u32>()];
    match stream.read_exact(&mut count) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e),
    }
    let count = usize::try_from(u32::from_le_bytes(count))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "a frame longer than this machine addresses"))?;
    let mut bytes = vec![0u8; count];
    stream.read_exact(&mut bytes)?;
    Ok(Some(bytes))
}

#[cfg(test)]
mod tests {
    use super::{attach, bind, factors, follow_slice, listen, reattach, read_frame, repin_lane, write_frame, Asked, History, Repins, NO_OPEN};
    use exact::name::{Agreement, Scoped};
    use intake::{bus::{forms, Followed, Follower, Publisher}, ops, Fold};
    use serde_json::Value;
    use std::{collections::{BTreeMap, BTreeSet}, os::unix::net::UnixStream, path::Path, sync::mpsc, thread};
    use tape::{
        clock::Stamp,
        record::{Direction, Record},
        retention::StorageClass,
        store::{TapeConfig, TapeReader, TapeWriter},
        submission::Unrecorded,
    };
    use view::{
        custody::{catalog_forms, CatalogReply, CatalogRequest, PinListing},
        encoding::{decode_all, Encoded, Forms},
        scoped_key, Event, Key, ScheduledTradingClose, View,
    };

    fn answer(publisher: &Follower, request: CatalogRequest, read: Option<view::BlobRead<'_>>) -> CatalogReply {
        match super::route(publisher, request, read) {
            Ok(reply) => reply,
            Err(_) => panic!("expected a metadata request"),
        }
    }

    /// The recording copied to `path` as capture would have written it with each `(index, record)`
    /// recorded just before the recording's record at that index; its envelopes as written.
    fn copied(
        records: &[tape::record::Envelope],
        path: &Path,
        inserted: &[(usize, Record)],
    ) -> Result<Vec<tape::record::Envelope>, Box<dyn std::error::Error>> {
        let writer = TapeWriter::open(path, TapeConfig::unbounded())?;
        for (index, env) in records.iter().enumerate() {
            for (at, record) in inserted {
                if *at == index {
                    writer.append_batch_stamped(vec![(env.stamp, record.clone(), StorageClass::Permanent)])?;
                }
            }
            if matches!(env.record, Record::Stopped { .. }) {
                continue;
            }
            writer.append_batch_stamped(vec![(env.stamp, env.record.clone(), StorageClass::Permanent)])?;
        }
        writer.close("completed")?;
        let mut reader = TapeReader::open(path)?;
        let mut written = Vec::new();
        while let Some(env) = reader.read_next()? {
            written.push(env);
        }
        Ok(written)
    }

    /// Whether `env` is a pin capture recorded.
    fn is_pin_record(env: &tape::record::Envelope) -> bool {
        matches!(&env.record, Record::Frame { origin, channel, .. }
            if origin.as_str() == intake::pin::ORIGIN && channel.as_str() == intake::pin::CHANNEL)
    }

    /// What a view states, map by map, but for what a pin adds: the listings it pins, and what
    /// custody holds.
    fn stated(view: &View) -> Vec<(&'static str, u64)> {
        view.census()
            .into_iter()
            .filter(|(name, _)| !(["pinned_listings", "ended_listings_waiting", "retired_listings", "pins_held"].contains(name)))
            .collect()
    }

    /// An instant `ns` nanoseconds after the Unix epoch, to the nanosecond.
    fn at(ns: u128) -> Result<exact::instant::UtcInstant, &'static str> {
        Ok(exact::instant::UtcInstant::on(
            exact::name::Clock::of(Scoped::of(b"clock", b"utc")),
            exact::num::Int::of(exact::num::Sign::Pos, exact::num::Mag::from_u128(ns)),
            exact::instant::Precision::of(exact::num::PosMag::from_u64(1).ok_or("a positive step")?),
        ))
    }

    /// A recorded tape: today's Kalshi and governing-document declarations, Kalshi's provenance
    /// bundle (the terms and documents its listings cite), the btc_pair market pages, as
    /// zstar-state's controls record them, and recorded book frames of Kalshi's socket, which the
    /// declarations place on the market alone, as most of a live tape is.
    fn recording(path: &Path) -> Result<(), Box<dyn std::error::Error>> {
        let writer = TapeWriter::open(path, TapeConfig::unbounded())?;
        let rows: Vec<Value> = serde_json::from_str(include_str!("zstar-state/btc_pair.json"))?;
        let first_wall = rows.first().and_then(|row| row["receipt"]["recorded"].as_u64()).ok_or("a recorded first row")?;
        intake::declarations::declare(&writer, &["kalshi", "governing-document"]);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join("rows/sources");
        let bundle = intake::provenance::load_scoped_bundle(&dir, |origin| origin == "kalshi")
            .map_err(|e| format!("load kalshi terms: {e}"))?;
        let mut batch = Vec::new();
        let start = first_wall.checked_sub(u64::try_from(bundle.frames.len())? + 1).ok_or("a wall clock before the bundle")?;
        for (wall, frame) in (start + 1..).zip(bundle.frames) {
            batch.push((
                Stamp { wall_ns: wall, monotonic_ns: wall },
                Record::Frame {
                    stream_id: 1,
                    origin: frame.origin,
                    channel: frame.channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: frame.payload,
                },
                StorageClass::Permanent,
            ));
        }
        writer.append_batch_stamped(batch)?;
        let mut last_wall = first_wall;
        for row in rows {
            let wall_ns = row["receipt"]["recorded"].as_u64().ok_or("a recorded row")?;
            last_wall = wall_ns;
            let payload = row["body"].as_str().ok_or("a row's body")?.as_bytes().to_vec();
            writer.append_batch_stamped(vec![(
                Stamp { wall_ns, monotonic_ns: wall_ns },
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".into(),
                    channel: "rest/markets".into(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
                StorageClass::Rolling,
            )])?;
        }
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join("rows/evidence/fixtures/kalshi");
        for (wall_ns, name) in (last_wall + 1..).zip(["orderbook_snapshot_populated.json", "orderbook_delta.json"]) {
            let fixture: Value = serde_json::from_slice(&std::fs::read(fixtures.join(name))?)?;
            writer.append_batch_stamped(vec![(
                Stamp { wall_ns, monotonic_ns: wall_ns },
                Record::Frame {
                    stream_id: 2,
                    origin: "kalshi".into(),
                    channel: "ws/v2".into(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: serde_json::to_vec(&fixture["payload"])?,
                },
                StorageClass::Rolling,
            )])?;
        }
        writer.close("completed")?;
        Ok(())
    }

    /// Drive the production follower with the exact publisher and its own stored steps.
    struct Capture {
        publisher: Publisher,
        follower: Follower,
        store: ops::Store,
        history: History,
        book: factors::Book,
        ring: std::path::PathBuf,
    }

    impl Capture {
        fn start(tape: &Path, blobs: tape::blob::BlobStore) -> Result<Self, Box<dyn std::error::Error>> {
            let dir = ops::store_dir(tape, &[0xca; 32]);
            let store = ops::Store::open_dir(&dir, 0)?;
            let ring = tape.join("test.ring");
            let mut publisher = Publisher::new(Fold::exact_with_blob_store(blobs.clone()));
            publisher.ring(&ring, 64 << 20, 1, 0)?;
            let follower = attach(&ring, &blobs)?;
            let history = History { tape: tape.to_owned(), dir, blobs, anchor: None };
            let book = factors::Book::new(desk::tape_bodies(history.blobs.clone()), factors::source_epoch(tape)?)?;
            Ok(Self { publisher, follower, store, history, ring, book })
        }

        fn step(&mut self, env: &tape::record::Envelope, repins: &mut Repins) -> Result<(), Box<dyn std::error::Error>> {
            if let Some(step) = self.publisher.take(env)? {
                let count = ops::Counted::of(self.publisher.fold().count(), &step.step.receipt);
                self.store.append(&step, count)?;
            }
            let mut reported = std::time::Instant::now();
            while !follow_slice(&mut self.follower, &mut self.history, &mut self.book, repins, &mut reported)? {}
            assert_eq!(self.follower.chain(), Some(self.publisher.chain()));
            assert_eq!(self.follower.covered(), self.publisher.taken());
            Ok(())
        }

        fn check_overwrite(&mut self) -> Result<(), Box<dyn std::error::Error>> {
            self.store.flush()?;
            let mut steps = ops::Steps::open_store(&self.history.dir)?;
            let mut records = Vec::new();
            let mut capacity = 4096;
            while let Some(record) = steps.next_step()? {
                let mut bytes = Vec::new();
                record.step.encode(&mut bytes);
                bytes.extend_from_slice(&record.chain);
                capacity = capacity.max((u64::try_from(bytes.len())? + 16).next_multiple_of(8));
                records.push((record.step.cut(), bytes));
            }
            let mut preamble = Vec::new();
            (forms(), false).encode(&mut preamble);
            let mut writer = tape::shm::RingWriter::create(&self.ring, capacity, 3, 0, &preamble)?;
            let mut lapped = attach(&self.ring, &self.history.blobs)?;
            for (cut, bytes) in &records {
                writer.publish(*cut, bytes)?;
            }
            writer.pass(self.publisher.taken());
            assert!(matches!(lapped.poll_transition(), Ok(Followed::Gap { .. })));
            let mut recovered = factors::Book::new(
                desk::tape_bodies(self.history.blobs.clone()), factors::source_epoch(&self.history.tape)?,
            )?;
            self.history.recover(&mut lapped, &mut recovered.one)?;
            assert!(matches!(lapped.poll_transition(), Ok(Followed::Level)));
            assert_eq!(lapped.covered(), self.publisher.taken());
            assert_eq!(lapped.chain(), Some(self.publisher.chain()));
            let all = CatalogRequest::Factors { claims: Vec::new() };
            let snapshot = |book: &mut factors::Book| -> Result<Vec<u8>, String> {
                let reply = book.answer(&all, self.publisher.taken(), self.publisher.chain())?;
                let CatalogReply::Lowered { relation, .. } = reply else {
                    return Err("missing semantic snapshot".into());
                };
                Ok(relation)
            };
            assert!(snapshot(&mut recovered)? == snapshot(&mut self.book)?);

            // A late attachment consumes the first retained record when it
            // discovers the missing prefix. Reject a different digest there.
            let (cut, mut bytes) = records.pop().ok_or("empty exact store")?;
            *bytes.last_mut().ok_or("missing digest")? ^= 1;
            let mut writer = tape::shm::RingWriter::create(&self.ring, capacity, 4, cut, &preamble)?;
            writer.publish(cut, &bytes)?;
            let mut late = attach(&self.ring, &self.history.blobs)?;
            assert!(matches!(late.poll_transition(), Ok(Followed::Gap { .. })));
            let error = self.history.recover(&mut late, &mut recovered.one).expect_err("different digest");
            let next = late.resumes_at();
            let mismatch = intake::bus::Stopped::Joined { cut: next };
            assert_eq!(error, format!("join exact ring at {next}: {mismatch:?}"));
            Ok(())
        }

        fn restart(&mut self, repins: &mut Repins) -> Result<(), Box<dyn std::error::Error>> {
            self.store.flush()?;
            let next = self.publisher.taken();
            let all = CatalogRequest::Factors { claims: Vec::new() };
            let before = self.book.answer(&all, next, self.publisher.chain())?;
            self.publisher.ring(&self.ring, 64 << 20, 2, next)?;
            self.follower = reattach(&self.ring, self.follower.take_replica())?;
            let mut reported = std::time::Instant::now();
            while !follow_slice(&mut self.follower, &mut self.history, &mut self.book, repins, &mut reported)? {}
            assert_eq!(self.follower.chain(), Some(self.publisher.chain()));
            assert_eq!(self.follower.covered(), next);
            let after = self.book.answer(&all, next, self.publisher.chain())?;
            assert!(before == after, "reattachment changed semantic bytes or their prefix");
            Ok(())
        }
    }

    /// A listing's name, for a failure's message: exact's names state no `Debug`.
    fn named(listing: &Agreement) -> String {
        String::from_utf8_lossy(listing.id().code()).into_owned()
    }

    /// A pin with its chain left out: the whole fold's chain and the catalog plane's differ by
    /// construction, and everything else a pin states must not.
    fn unchained(mut pin: PinListing) -> PinListing {
        pin.catalog_chain = [0; 32];
        pin
    }

    #[test]
    fn the_catalog_pins_every_listing_as_the_whole_fold_holds_it_and_refuses_what_it_cannot_say(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let root = std::env::temp_dir().join(format!("catalog-{}", tape::clock::now().monotonic_ns));
        std::fs::create_dir(&root)?;
        let tape = root.join("tape");
        recording(&tape)?;
        let blobs = TapeReader::open(&tape)?.blob_store();
        let blobs_for_repin = blobs.clone();
        let bodies = desk::tape_bodies(blobs.clone());

        // The whole fold, as capture's publisher folds the tape.
        let mut whole = Fold::with_blob_store(blobs.clone());
        let mut reader = TapeReader::open(&tape)?;
        let mut records = 0u64;
        while let Some(env) = reader.read_next()? {
            drop(whole.take(&env));
            records += 1;
        }

        let mut exact = Capture::start(&tape, blobs.clone())?;
        let (send, _sent) = mpsc::channel();
        let (_refuse, refused) = mpsc::channel();
        let mut repins = Repins { queued: BTreeMap::new(), send, refused, bodies: bodies.clone() };
        let mut reader = TapeReader::open(&tape)?;
        let mut checked_tail = false;
        while let Some(env) = reader.read_next()? {
            let before = exact.publisher.chain();
            exact.step(&env, &mut repins)?;
            if exact.follower.view().cut_u64() < exact.follower.covered() {
                assert_eq!(exact.publisher.chain(), before);
                let listing = exact.follower.view().resolved_listings().next().ok_or("a recorded listing")?.agreement;
                let asked = CatalogRequest::Pin { origin: "kalshi".to_owned(), listing, at_least: env.seq.0 + 1 };
                let CatalogReply::Pinned(pin) = answer(&exact.follower, asked, Some(&*bodies)) else {
                    return Err("no pin after a market-only receipt".into());
                };
                assert_eq!(pin.catalog_cut, env.seq.0 + 1);
                assert_eq!(pin.catalog_chain, before);
                assert_eq!(pin.validate(), Ok(()));
                checked_tail = true;
            }
        }
        assert!(checked_tail, "the recording includes a market-only tail");
        assert_eq!(exact.follower.covered(), records);
        exact.check_overwrite()?;
        exact.restart(&mut repins)?;
        let publisher = &exact.follower;

        // Every listing the whole fold declares, the catalog pins as the whole fold holds it.
        let declared: Vec<Agreement> = whole.view().resolved_listings().map(|listing| listing.agreement).collect();
        assert!(!declared.is_empty(), "the recording declares listings");
        for listing in &declared {
            let asked = CatalogRequest::Pin { origin: "kalshi".to_owned(), listing: listing.clone(), at_least: 0 };
            let CatalogReply::Pinned(pin) = answer(publisher, asked, Some(&*bodies)) else {
                return Err(format!("the catalog does not pin {}", named(listing)).into());
            };
            assert_eq!(pin.validate(), Ok(()));
            assert_eq!(Some(pin.catalog_chain), publisher.chain(), "a pin names the catalog's chain");
            let expected = whole.view().extract_pin_listing("kalshi", listing, [0; 32], Some(&*bodies))?.ok_or("the whole fold's pin")?;
            assert!(unchained(*pin) == unchained(expected), "the catalog's pin of {} is the whole fold's", named(listing));
        }

        // A search by issuer names them all; by kind, those under that registry.
        let found = answer(
            publisher,
            CatalogRequest::Search { issuer: Some("kalshi".to_owned()), kind: None, parent: None, open_at: None, expiring_before: None },
            Some(&*bodies),
        );
        let CatalogReply::Found { listings, .. } = found else { return Err("a search by issuer is answered".into()) };
        assert!(listings == declared, "a search by issuer names every listing the catalog pins");

        // By close: before an instant far past every close, the listings that declare one; before
        // the epoch, none.
        let closing = |before: exact::instant::UtcInstant| {
            answer(
                publisher,
                CatalogRequest::Search { issuer: None, kind: None, parent: None, open_at: None, expiring_before: Some(Box::new(before)) },
                Some(&*bodies),
            )
        };
        let declaring: Vec<Agreement> = whole
            .view()
            .resolved_listings()
            .filter(|listing| matches!(listing.scheduled_trading_close(), ScheduledTradingClose::Declared(_)))
            .map(|listing| listing.agreement)
            .collect();
        assert!(!declaring.is_empty(), "Kalshi's listings declare their close");
        let CatalogReply::Found { listings, .. } = closing(at(u128::from(u64::MAX))?) else {
            return Err("a search by close is answered".into());
        };
        assert!(listings == declaring, "every listing that declares a close closes before the far future");
        let CatalogReply::Found { listings, .. } = closing(at(0)?) else {
            return Err("a search by close is answered".into());
        };
        assert!(listings.is_empty(), "no listing closes before the epoch");

        // What it cannot say, it refuses, saying why.
        let undeclared = Agreement::of(Scoped::of(b"kalshi market", b"KX-NEVER-DECLARED"));
        let cut = publisher.covered();
        let refusals = [
            (CatalogRequest::Pin { origin: "kalshi".to_owned(), listing: undeclared, at_least: 0 }, "the catalog holds no declaration of this listing at its cut"),
            (
                CatalogRequest::Search { issuer: None, kind: None, parent: None, open_at: Some(Box::new(at(0)?)), expiring_before: None },
                NO_OPEN,
            ),
        ];
        for (asked, said) in refusals {
            let CatalogReply::Unknown { why, cut: at } = answer(publisher, asked, Some(&*bodies)) else {
                return Err("a refusal is answered Unknown".into());
            };
            assert_eq!(why, said);
            assert_eq!(at, cut, "a refusal states the catalog's cut");
        }

        // Re-pinning, on the recording with pin records in it where capture would record them: the
        // first listing the recording determines after declaring it, pinned as the catalog states
        // it just before its determination.
        let records: Vec<tape::record::Envelope> = {
            let mut reader = TapeReader::open(&tape)?;
            let mut records = Vec::new();
            while let Some(env) = reader.read_next()? {
                records.push(env);
            }
            records
        };
        let mut scan = Fold::with_blob_store(blobs_for_repin.clone());
        let mut seen: BTreeSet<Key> = BTreeSet::new();
        let mut determined: Option<(usize, Agreement)> = None;
        for (index, env) in records.iter().enumerate() {
            let outcome = scan.take(env);
            let mut first: Option<Agreement> = None;
            for event in outcome.transition.events() {
                if let Event::Determination { listing, .. } = event {
                    if first.is_none() && seen.contains(&scoped_key(listing.id())) {
                        first = Some(listing.clone());
                    }
                }
                if let Event::ListingDeclared { listing, .. } = event {
                    seen.insert(scoped_key(listing.id()));
                }
            }
            if let Some(listing) = first {
                determined = Some((index, listing));
                break;
            }
        }
        let (at, listing) = determined.ok_or("the recording determines a listing it declared earlier")?;
        let key = scoped_key(listing.id());
        let mut ahead = Publisher::new(Fold::exact_with_blob_store(blobs_for_repin.clone()));
        for env in records.iter().take(at) {
            ahead.take(env)?;
        }
        let pin = ahead.view().extract_pin_listing("kalshi", &listing, ahead.chain(), Some(&*bodies))?.ok_or("the listing's pin before its determination")?;
        assert!(pin.payout_fix.is_none(), "before its determination the pin states none");
        let pinned_tape = root.join("pinned");
        let pinned = copied(&records, &pinned_tape, &[(at, intake::pin::encode_record(&pin))])?;
        let pin_at = pinned.iter().position(is_pin_record).ok_or("the pin record")?;

        // Through the pin record: the catalog holds what custody now holds, states none of the
        // pin's facts again, and sends nothing, since the pin states the life the catalog states.
        let mut capture = Capture::start(&pinned_tape, blobs_for_repin.clone())?;
        let (send, sent) = mpsc::channel::<(Key, Vec<u8>)>();
        let (refuse, refused) = mpsc::channel::<Key>();
        let mut repins = Repins { queued: BTreeMap::new(), send, refused, bodies: bodies.clone() };
        for env in pinned.iter().take(pin_at) {
            capture.step(env, &mut repins)?;
        }
        let before = stated(capture.follower.view());
        capture.step(pinned.get(pin_at).ok_or("the pin record")?, &mut repins)?;
        let after = stated(capture.follower.view());
        assert!(
            after == before,
            "a pin states nothing again to a plane that holds what it states: {:?}",
            after.iter().zip(&before).filter(|(now, then)| now != then).collect::<Vec<_>>()
        );
        assert!(capture.follower.view().held_pin(&key).is_some_and(|held| held.life() == pin.life()), "custody holds the life the pin record states");
        assert_eq!(sent.try_iter().count(), 0, "a pin that comes back stating the life the catalog states sends nothing");

        // A restart between the pin record and the determination: the checkpoint carries what
        // custody holds, and comparing every pinned listing on the view as restored sends nothing.
        capture.store.checkpoint(&capture.publisher.chain(), &capture.publisher.snapshot()?)?;
        capture.restart(&mut repins)?;
        assert!(capture.follower.view().held_pin(&key).is_some_and(|held| held.life() == pin.life()));
        assert_eq!(sent.try_iter().count(), 0, "after a restart, what custody already holds is not sent");

        for env in pinned.iter().skip(pin_at + 1) {
            capture.step(env, &mut repins)?;
        }
        let mut pins: Vec<PinListing> = Vec::new();
        for (sent_key, bytes) in sent.try_iter() {
            let repin: PinListing = decode_all(&bytes).map_err(|m| format!("{m:?}"))?;
            assert!(sent_key == key && repin.listing == listing, "only the pinned listing is re-pinned, not {}", named(&repin.listing));
            assert_eq!(repin.validate(), Ok(()));
            pins.push(repin);
        }
        assert!(!pins.is_empty(), "the determination re-pins the listing");
        let last = pins.last().ok_or("a re-pin")?;
        let expected = whole.view().extract_pin_listing("kalshi", &listing, [0; 32], Some(&*bodies))?.ok_or("the whole fold's pin")?;
        assert!(
            last.payout_fix.is_some() && last.life() == expected.life(),
            "the re-pin states the life the whole fold states, its determination among it"
        );

        // A pin on its way is not sent twice; refused, the difference stands, so the next
        // comparison sends it again.
        repins.all(capture.follower.view(), capture.publisher.chain())?;
        assert_eq!(sent.try_iter().count(), 0, "a pin on its way is not sent again");
        refuse.send(key.clone()).map_err(|_| "a refusal named back")?;
        repins.all(capture.follower.view(), capture.publisher.chain())?;
        let again: Vec<(Key, Vec<u8>)> = sent.try_iter().collect();
        assert!(again.len() == 1 && again.iter().all(|(sent_key, _)| *sent_key == key), "a refused pin goes again at the next comparison");

        // The first re-pin, recorded where capture would record it, is what custody holds: its
        // step sends nothing, and the recording sends no pin more than it did without it.
        let first_repin = pins.first().ok_or("a re-pin")?;
        let repinned_tape = root.join("repinned");
        let repinned = copied(
            &records,
            &repinned_tape,
            &[(at, intake::pin::encode_record(&pin)), (at + 1, intake::pin::encode_record(first_repin))],
        )?;
        let mut third = Capture::start(&repinned_tape, blobs_for_repin.clone())?;
        let (send, sent) = mpsc::channel::<(Key, Vec<u8>)>();
        let (_refuse, refused) = mpsc::channel::<Key>();
        let mut repins = Repins { queued: BTreeMap::new(), send, refused, bodies: bodies.clone() };
        let mut sends = 0usize;
        let mut came_back = false;
        for env in &repinned {
            third.step(env, &mut repins)?;
            let now = sent.try_iter().count();
            if is_pin_record(env) && third.follower.view().held_pin(&key).is_some_and(|held| held.life() == first_repin.life()) {
                assert_eq!(now, 0, "a re-pin that comes back as what custody holds sends nothing");
                came_back = true;
            }
            sends += now;
        }
        assert!(came_back, "the recorded re-pin is folded");
        assert_eq!(sends, pins.len(), "a recorded re-pin adds no pin to what the recording sends");

        // Over the socket: the forms first, then each request answered in order.
        let socket_dir = root.join("served");
        std::fs::create_dir(&socket_dir)?;
        let listener = bind(&socket_dir)?;
        let (asks, asked) = mpsc::channel::<Asked>();
        let _listening = thread::spawn(move || listen(&listener, &asks));
        let mut client = UnixStream::connect(socket_dir.join(super::SOCKET))?;
        let forms: Forms = decode_all(&read_frame(&mut client)?.ok_or("the forms frame")?).map_err(|m| format!("{m:?}"))?;
        assert!(forms == catalog_forms(), "a connection is first told the catalog's forms");
        let listing = declared.first().ok_or("a listing")?.clone();
        let mut bytes = Vec::new();
        CatalogRequest::Pin { origin: "kalshi".to_owned(), listing: listing.clone(), at_least: 0 }.encode(&mut bytes);
        write_frame(&mut client, &bytes)?;
        let Asked { request, stream, reply_to } = asked.recv()?;
        let reply = answer(publisher, request, Some(&*bodies));
        reply_to.send((stream, Box::new(move || reply))).map_err(|_| "the client's reply")?;
        let reply: CatalogReply = decode_all(&read_frame(&mut client)?.ok_or("the reply frame")?).map_err(|m| format!("{m:?}"))?;
        assert!(matches!(reply, CatalogReply::Pinned(_)), "the socket's reply is the pin");
        // Request a real listing beyond the frontier. Closing only the write
        // side preserves the reply, but a vanished peer must release the waiter.
        let mut held = super::Held::default();
        let mut bytes = Vec::new();
        CatalogRequest::Pin { origin: "kalshi".to_owned(), listing, at_least: u64::MAX }.encode(&mut bytes);
        write_frame(&mut client, &bytes)?;
        let pending = asked.recv()?;
        assert!(held.due([pending], publisher.covered()).is_empty());
        client.shutdown(std::net::Shutdown::Write)?;
        assert!(held.due([], publisher.covered()).is_empty());
        assert_eq!(held.asked.len(), 1);
        drop(client);
        assert!(held.due([], publisher.covered()).is_empty());
        assert!(held.asked.is_empty(), "a dead client left a held pin");

        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn a_pin_asked_at_a_cut_the_fold_has_not_reached_is_answered_on_the_step_that_reaches_it() {
        let mut clients = Vec::new();
        let mut pin_at = |at_least: u64| {
            let (stream, client) = UnixStream::pair().expect("a waiting client");
            clients.push(client);
            let (reply_to, _reply) = mpsc::channel();
            let listing = Agreement::of(Scoped::of(b"kalshi market", b"KX-HELD"));
            let request = CatalogRequest::Pin { origin: "kalshi".to_owned(), listing, at_least };
            Asked { request, stream, reply_to }
        };
        let at = |due: &[Asked]| -> Vec<u64> {
            due.iter()
                .filter_map(|ask| match &ask.request {
                    CatalogRequest::Pin { at_least, .. } => Some(*at_least),
                    CatalogRequest::Search { .. } | CatalogRequest::Factors { .. } | CatalogRequest::FactorsSince { .. } => None,
                })
                .collect()
        };
        let mut held = super::Held::default();
        // The fold has taken every receipt below 5: a pin asked at 5 or below goes now, one asked
        // at 9 waits.
        let due = held.due([pin_at(4), pin_at(9), pin_at(5)], 5);
        assert!(at(&due) == [4, 5], "a pin the fold has reached is answered at once");
        assert!(at(&held.due([], 8)).is_empty(), "a pin the fold has not reached waits");
        assert!(at(&held.due([pin_at(12)], 9)) == [9], "it goes on the step that takes the receipt below its cut");
        assert!(at(&held.due([], 12)) == [12], "and the next one after it");
        assert!(held.asked.is_empty(), "nothing is left held");
    }

    #[test]
    fn the_repin_lane_sends_a_pin_again_until_capture_answers_and_names_back_what_capture_refuses(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let (send, sending) = mpsc::channel::<(Key, Vec<u8>)>();
        let (refuse, refused) = mpsc::channel::<Key>();
        let first = scoped_key(Agreement::of(Scoped::of(b"market", b"first")).id());
        let second = scoped_key(Agreement::of(Scoped::of(b"market", b"second")).id());
        send.send((first, b"one".to_vec())).map_err(|_| "the first pin")?;
        send.send((second.clone(), b"two".to_vec())).map_err(|_| "the second pin")?;
        drop(send);
        let mut attempts: Vec<Vec<u8>> = Vec::new();
        repin_lane(
            |pin| {
                attempts.push(pin.to_vec());
                match attempts.len() {
                    1 | 2 => Err(Unrecorded::Unanswered(std::io::Error::new(
                        std::io::ErrorKind::ConnectionRefused,
                        "no capture on the lane yet",
                    ))),
                    3 => Ok("recorded".to_owned()),
                    _ => Err(Unrecorded::Refused("capture refuses it".to_owned())),
                }
            },
            &sending,
            &refuse,
            std::time::Duration::from_millis(1),
        );
        assert!(
            attempts == vec![b"one".to_vec(), b"one".to_vec(), b"one".to_vec(), b"two".to_vec()],
            "a pin capture does not answer goes again, before the next pin"
        );
        let named_back: Vec<Key> = refused.try_iter().collect();
        assert!(named_back == vec![second], "a pin capture refuses is named back, and only it");
        Ok(())
    }
}
