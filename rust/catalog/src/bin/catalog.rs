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
    io::{self, Write},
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

/// The default socket's name in the tape's directory.
const SOCKET: &str = "catalog";

// classified(estimated_band): periodic Meaning root persistence cadence matching ops checkpoint spacing
const ROOT_FLUSH_INTERVAL: Duration = Duration::from_secs(300);

// classified(estimated_band): how long a request may wait behind folding; at the fold's ~6k records/s on an opening walk (0536Z, train-1) a slice is about a hundred records
const SLICE: Duration = Duration::from_millis(20);

// classified(estimated_band): how long a fold that has read the whole tape waits before reading again
const IDLE: Duration = Duration::from_millis(5);

// classified(estimated_band): how long a re-pin capture did not answer waits before it goes again
const RETRY: Duration = Duration::from_secs(1);

use catalog::catalog::{self as factors, read_frame, write_frame};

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

const USAGE: &str = "catalog serve --tape DIR --ring FILE [--blob-dir DIR] [--socket NAME] [--ready-file PATH] [--stop-file PATH]\ncatalog identity --tape DIR [--blob-dir DIR]\ncatalog wait --ring FILE";

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let command = args.next();
    let rest: Vec<String> = args.collect();
    match command.as_deref() {
        Some("serve") => serve(&Serve::parse(&rest)?),
        Some("identity") => identity_cmd(&IdentityArgs::parse(&rest)?),
        Some("wait") => catalog::startup::wait(flags(&rest)?, &[intake::Plane::Catalog]),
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

fn validate_socket_name(name: &str) -> Result<(), String> {
    let bytes = name.as_bytes();
    if bytes.is_empty()
        || name == "."
        || name == ".."
        || bytes.first() == Some(&b'.')
        || bytes.contains(&b'/')
        || bytes.contains(&0)
    {
        return Err(format!("invalid --socket name {name:?}"));
    }
    Ok(())
}

struct Serve {
    tape: PathBuf,
    ring: PathBuf,
    blob_dir: Option<PathBuf>,
    socket: String,
    ready_file: Option<PathBuf>,
    stop_file: Option<PathBuf>,
}

impl Serve {
    fn parse(args: &[String]) -> Result<Self, String> {
        let mut fields = flags(args)?;
        let tape = PathBuf::from(fields.remove("--tape").ok_or("missing --tape")?);
        let ring = PathBuf::from(fields.remove("--ring").ok_or("missing --ring")?);
        let blob_dir = fields.remove("--blob-dir").map(PathBuf::from);
        let socket = match fields.remove("--socket") {
            Some(name) => {
                validate_socket_name(&name)?;
                name
            }
            None => SOCKET.to_owned(),
        };
        let ready_file = fields.remove("--ready-file").map(PathBuf::from);
        let stop_file = fields.remove("--stop-file").map(PathBuf::from);
        none_left(&fields)?;
        Ok(Self {
            tape,
            ring,
            blob_dir,
            socket,
            ready_file,
            stop_file,
        })
    }
}

struct IdentityArgs {
    tape: PathBuf,
    blob_dir: Option<PathBuf>,
}

impl IdentityArgs {
    fn parse(args: &[String]) -> Result<Self, String> {
        let mut fields = flags(args)?;
        let tape = PathBuf::from(fields.remove("--tape").ok_or("missing --tape")?);
        let blob_dir = fields.remove("--blob-dir").map(PathBuf::from);
        none_left(&fields)?;
        Ok(Self { tape, blob_dir })
    }
}

/// Open a live catalog `SystemOne` fold configured to retract ended/closed/settled clauses
/// from the live hypergraph after absorbing their sufficient statistics.
fn live_reader(
    documents: &factors::Documents,
    bodies: reading::corpus::Bodies,
) -> Result<reading::semantic::live::SystemOne, String> {
    let mut one = documents.reader(bodies)?;
    one.set_evict_ended(true)?;
    Ok(one)
}

fn identity_json(tape: &Path, blob_dir: Option<&PathBuf>) -> Result<serde_json::Value, String> {
    let dir = ops::plane_dir(tape, &ops::identity(), intake::Plane::Catalog);
    let blobs = blob_store(tape, blob_dir)?;
    let bodies = catalog::tape_bodies(blobs);
    let documents = factors::Documents::at(tape)?;
    let epoch = documents.epoch(tape)?;
    let fresh = live_reader(&documents, bodies)?;
    let id = factors::root::Identity::of(epoch, &fresh);
    let compatible = factors::root::find_compatible(&dir, id)?;
    let compatible_root = compatible.map(|found| {
        serde_json::json!({
            "path": found.path.display().to_string(),
            "cut": found.header.cut,
            "view_cut": found.header.view_cut,
            "chain": factors::root::hex32(&found.header.chain),
            "raw_len": found.header.raw_len,
        })
    });
    Ok(serde_json::json!({
        "code_identity": factors::root::hex32(&id.code_identity),
        "form": factors::root::hex32(&id.form),
        "epoch": factors::root::hex32(&id.epoch),
        "cut0_digest": factors::root::hex32(&id.cut0_digest),
        "compatible_root": compatible_root,
    }))
}

fn identity_cmd(options: &IdentityArgs) -> Result<(), String> {
    let report = identity_json(&options.tape, options.blob_dir.as_ref())?;
    let text = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    println!("{text}");
    Ok(())
}

struct ReadyNotice<'a> {
    cut: u64,
    view_cut: u64,
    chain: [u8; 32],
    id: factors::root::Identity,
    claims: usize,
    socket_path: &'a Path,
}

fn write_ready_file(path: &Path, notice: &ReadyNotice<'_>) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
        }
    }
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid --ready-file path {}", path.display()))?;
    let tmp = path.with_file_name(format!(".{file_name}.{}.tmp", std::process::id()));
    let payload = serde_json::json!({
        "cut": notice.cut,
        "view_cut": notice.view_cut,
        "chain": factors::root::hex32(&notice.chain),
        "code_identity": factors::root::hex32(&notice.id.code_identity),
        "form": factors::root::hex32(&notice.id.form),
        "epoch": factors::root::hex32(&notice.id.epoch),
        "cut0_digest": factors::root::hex32(&notice.id.cut0_digest),
        "claims": notice.claims,
        "socket": notice.socket_path.display().to_string(),
    });
    let bytes = serde_json::to_vec_pretty(&payload).map_err(|e| e.to_string())?;
    let write_res = (|| -> io::Result<()> {
        let mut file = fs::File::create(&tmp)?;
        file.write_all(&bytes)?;
        file.write_all(b"\n")?;
        file.sync_all()
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(format!("write {}: {err}", tmp.display()));
    }
    if let Err(err) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("rename {} -> {}: {err}", tmp.display(), path.display()));
    }
    tape::segment::sync_parent_dir(path).map_err(|e| format!("sync {}: {e}", path.display()))?;
    Ok(())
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
    if let Some(stop_path) = &options.stop_file {
        match fs::remove_file(stop_path) {
            Ok(()) => (),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(format!("clear stale stop file {}: {e}", stop_path.display())),
        }
    }
    let tape = &options.tape;
    let dir = ops::plane_dir(tape, &ops::identity(), intake::Plane::Catalog);
    let ring = ops::plane_ring(&options.ring, intake::Plane::Catalog);
    let blobs = blob_store(tape, options.blob_dir.as_ref())?;
    let bodies = catalog::tape_bodies(blobs.clone());
    let mut identity = ring_identity(&ring)?;
    let mut checked = identity;
    let documents = factors::Documents::at(tape)?;
    let epoch = documents.epoch(tape)?;
    let fresh = live_reader(&documents, bodies.clone())?;
    let root_id = factors::root::Identity::of(epoch, &fresh);
    let (mut follower, mut semantics, initial_anchor, warm_chain, mut last_root_cut) =
        match factors::root::restore_latest(&dir, &blobs, root_id, fresh, &mut || {
            live_reader(&documents, bodies.clone())
        })? {
            factors::root::Restored::Warm {
                replica,
                one,
                cut,
                view_cut,
                chain,
                ..
            } => {
                let follower = reattach(&ring, *replica)?;
                let semantics = factors::Book::from_restored(epoch, *one)?;
                let anchor = ops::ReadAnchor::hold(&dir, view_cut)
                    .map_err(|e| format!("anchor warm catalog at {view_cut}: {e}"))?;
                (follower, semantics, anchor, Some(chain), cut)
            }
            factors::root::Restored::Cold { mut one, reason } => {
                match factors::root::boot_from_checkpoint(&dir, &blobs, &mut one)? {
                    Some(factors::root::CheckpointBoot {
                        replica,
                        origin_cut,
                        chain,
                    }) => {
                        println!(
                            "catalog: cold Meaning root ({reason}); booted from ops checkpoint at origin_cut {origin_cut}"
                        );
                        let follower = reattach(&ring, *replica)?;
                        let semantics = factors::Book::from_restored(epoch, *one)?;
                        let anchor = ops::ReadAnchor::hold(&dir, origin_cut)
                            .map_err(|e| format!("anchor checkpoint-boot catalog at {origin_cut}: {e}"))?;
                        (follower, semantics, anchor, Some(chain), 0u64)
                    }
                    None => {
                        println!("catalog: starting cold at cut 0 ({reason})");
                        let follower = attach(&ring, &blobs)?;
                        let semantics = factors::Book::from_restored(epoch, *one)?;
                        (follower, semantics, None, None, 0u64)
                    }
                }
            }
        };
    let mut history = History {
        dir: dir.clone(),
        tape: tape.clone(),
        blobs,
        anchor: initial_anchor,
        repair: None,
    };
    let root_writer =
        factors::root::RootWriter::spawn(dir, root_id, factors::root::MAX_KEPT_ROOTS)?;
    let semgen_path = tape::shm::semgen::path_for_tape(tape);
    let mut semgen = tape::shm::semgen::SemGenWriter::create(
        &semgen_path,
        epoch,
        semantics.one.origin_cut(),
        tape::shm::semgen::DEFAULT_CAPACITY,
    )
    .map_err(|e| format!("create {}: {e}", semgen_path.display()))?;
    let mut semgen_sync = factors::SemGenSync::default();
    let socket_path = tape.join(&options.socket);
    let listener = bind(tape, &options.socket)?;
    let (asks, asked) = mpsc::channel::<Asked>();
    thread::Builder::new()
        .name("catalog-listen".to_owned())
        .spawn(move || listen(&listener, &asks))
        .map_err(|e| format!("the listening thread: {e}"))?;
    println!("catalog: serving {} from catalog ring {}", socket_path.display(), ring.display());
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
    if let Some(chain) = warm_chain {
        repins.all(follower.view(), chain)?;
    }
    let mut held = Held::default();
    let mut reported = Instant::now();
    let mut last_root_flush = Instant::now();
    let mut ready_written = false;
    loop {
        if options.stop_file.as_ref().is_some_and(|path| path.exists()) {
            let final_cut = match &history.repair {
                None => follower.chain().and_then(|chain| {
                    let cut = follower.covered();
                    let view_cut = follower.view().cut_u64();
                    (cut > 0 && view_cut > 0).then_some(factors::root::RootSnapshot {
                        cut,
                        view_cut,
                        chain,
                        one: &semantics.one,
                    })
                }),
                Some(repair) => repair.root_cut().and_then(|(cut, view_cut, chain)| {
                    factors::root::ops_can_open(&history.dir, cut).then_some(
                        factors::root::RootSnapshot {
                            cut,
                            view_cut,
                            chain,
                            one: &semantics.one,
                        },
                    )
                }),
            };
            let stopped_at = final_cut.as_ref().map(|snap| snap.cut);
            root_writer.flush_and_join(final_cut)?;
            match stopped_at {
                Some(cut) => println!("catalog: flushed Meaning root and stopped cleanly at cut {cut}"),
                None => println!("catalog: stopped cleanly before reaching a persistable cut"),
            }
            return Ok(());
        }
        let current = ring_identity(&ring)?;
        if current != checked {
            if factors::Documents::at(tape)?.epoch(tape)? != epoch {
                return Err("catalog source epoch changed".into());
            }
            checked = current;
        }
        // Finish the one parked join across a ring rotation. A short new
        // run in the same epoch may still consume the verified suffix.
        if current != identity && history.repair.is_none() {
            follower = reattach(&ring, follower.take_replica())?;
            identity = current;
            println!("catalog: attached to new capture run {}", follower.writer());
        }
        let caught_up = follow_slice(&mut follower, &mut history, &mut semantics, &mut repins, &mut reported)?;
        if ring_identity(&ring)? != checked || (checked != identity && history.repair.is_none()) {
            continue;
        }
        if caught_up && history.repair.is_none() && follower.covered() >= follower.resumes_at() {
            if let Some(chain) = follower.chain() {
                let cut = follower.covered();
                let view_cut = follower.view().cut_u64();
                semantics.sync_semgen(&mut semgen, cut, chain, &mut semgen_sync)?;
                if !ready_written {
                    if let Some(ready_path) = &options.ready_file {
                        let claims = follower.view().resolved_listings().count();
                        write_ready_file(
                            ready_path,
                            &ReadyNotice {
                                cut,
                                view_cut,
                                chain,
                                id: root_id,
                                claims,
                                socket_path: &socket_path,
                            },
                        )?;
                        println!("catalog: wrote ready file {} at cut {cut}", ready_path.display());
                    }
                    ready_written = true;
                }
                if cut > last_root_cut
                    && view_cut > 0
                    && (last_root_cut == 0 || last_root_flush.elapsed() >= ROOT_FLUSH_INTERVAL)
                    && root_writer.try_submit(cut, view_cut, chain, &semantics.one)
                {
                    last_root_cut = cut;
                    last_root_flush = Instant::now();
                }
            }
        } else if let Some(repair) = &history.repair {
            if last_root_flush.elapsed() >= ROOT_FLUSH_INTERVAL {
                if let Some((cut, view_cut, chain)) = repair.root_cut() {
                    if cut > last_root_cut
                        && factors::root::ops_can_open(&history.dir, cut)
                        && root_writer.try_submit(cut, view_cut, chain, &semantics.one)
                    {
                        last_root_cut = cut;
                        last_root_flush = Instant::now();
                    }
                }
            }
        }
        // Answer what was asked meanwhile, from the view as it stands, and what was held for a
        // receipt the fold has now taken.
        let prefix = match &history.repair {
            Some(repair) => repair.prefix(),
            None => follower.chain().map(|chain| (follower.covered(), chain)),
        };
        let Some((cut, chain)) = prefix else { continue };
        if history.repair.is_some() && (cut == 0 || cut < semantics.published()) {
            continue;
        }
        for Asked { request, stream, reply_to } in held.due(asked.try_iter(), cut) {
            if history.repair.is_some()
                && matches!(request, CatalogRequest::Pin { .. } | CatalogRequest::Search { .. })
            {
                held.asked.push(Asked { request, stream, reply_to });
                continue;
            }
            let reply: factors::Reply = match route(&follower, &request, Some(&*bodies)) {
                Ok(reply) => Box::new(move || reply),
                Err(request) => match semantics.prepare(request, cut, chain) {
                    Ok(encode) => encode,
                    Err(why) => Box::new(move || CatalogReply::Unknown { cut, why }),
                },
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

/// Wait for each fixed request bound independently. A recovering fold must
/// not encode a full semantic root that already predates the reader's cut.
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
            if ask.request.at_least() > taken {
                self.asked.push(ask);
                continue;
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
    let replica = Replica::new_for(Some(intake::Plane::Catalog), Some(blobs.clone()));
    reattach(ring, replica)
}

fn reattach(ring: &Path, replica: Replica) -> Result<Follower, String> {
    let follower = Follower::attach(ring, replica).map_err(|e| format!("attach {}: {e}", ring.display()))?;
    if follower.full_observations() || follower.plane() != Some(intake::Plane::Catalog) {
        return Err(format!("{} is not a catalog publication", ring.display()));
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
    repair: Option<Repair>,
}

/// The ring stays parked on the first link to verify. Only one ledger view
/// exists, owned by the follower, the store cursor or the tape publisher.
enum Repair {
    Store {
        steps: Box<ops::Steps>,
        replica: Box<Replica>,
    },
    Tape {
        publisher: Box<Publisher>,
        tape: Box<TapeReader>,
        // A checkpoint can precede the semantic cursor. Reconstruct the
        // decoder there without applying its earlier events to System One.
        parent: (u64, [u8; 32]),
    },
}

impl Repair {
    /// The advancing chain is a transport parent. Strategy must pair it
    /// against its own evidence before use. Pins require the ring join.
    fn prefix(&self) -> Option<(u64, [u8; 32])> {
        match self {
            Self::Store { steps, replica } => Some((replica.next(), steps.chain())),
            Self::Tape { publisher, parent, .. } => {
                (publisher.taken() >= parent.0).then(|| (publisher.taken(), publisher.chain()))
            }
        }
    }

    /// Persistable `(cut, view_cut, chain)` during recovery once `SystemOne` is aligned with the
    /// advancing replica (never while `Repair::Tape` is still joining prior to `parent.0`).
    fn root_cut(&self) -> Option<(u64, u64, [u8; 32])> {
        match self {
            Self::Store { steps, replica } => {
                let cut = replica.next();
                let view_cut = replica.view().cut_u64();
                (cut > 0 && view_cut > 0).then_some((cut, view_cut, steps.chain()))
            }
            Self::Tape { publisher, parent, .. } => {
                let cut = publisher.taken();
                let view_cut = publisher.view().cut_u64();
                (cut >= parent.0 && cut > 0 && view_cut > 0)
                    .then_some((cut, view_cut, publisher.chain()))
            }
        }
    }
}

impl History {
    fn begin(&mut self, follower: &mut Follower) -> Result<(), String> {
        let replica = follower.take_replica();
        let start = replica.next();
        if start > follower.resumes_at() {
            // A replacement ring can overrun entirely inside the prefix we
            // hold. The first successor still has to link to our digest.
            follower.resume(replica);
            return Ok(());
        }
        let chain = replica.chain().ok_or("catalog recovery needs a linked prefix")?;
        if start == follower.resumes_at() {
            return follower.resume_verified(replica)
                .map_err(|error| format!("join exact ring at {start}: {error:?}"));
        }
        // After crossing a sparse tail, coverage may be ahead of the last
        // ledger record. Only the latter carries a chain in the store.
        let recorded = replica.view().cut_u64();
        self.anchor = ops::ReadAnchor::hold(&self.dir, recorded)
            .map_err(|e| format!("anchor at {recorded}: {e}"))?;
        let steps = match ops::Steps::open_from(&self.dir, recorded, chain) {
            Err(_) if recorded < start => ops::Steps::open_from(&self.dir, start, chain),
            result => result,
        };
        match steps {
            Ok(steps) => {
                self.repair = Some(Repair::Store {
                    steps: Box::new(steps),
                    replica: Box::new(replica),
                });
            }
            Err(error) => {
                eprintln!("catalog: cannot continue at {start}: {error}");
                drop(replica);
                self.bridge(start, chain)?;
            }
        }
        Ok(())
    }

    fn bridge(&mut self, next: u64, chain: [u8; 32]) -> Result<(), String> {
        let checkpoint = match next.checked_sub(1) {
            Some(at) => ops::resume_at(&self.dir, Some(self.blobs.clone()), at)
                .map_err(|e| format!("read bridge checkpoint: {e}"))?,
            None => None,
        };
        let publisher = match checkpoint {
            Some(resumed) => resumed.publisher,
            None => Publisher::new(Fold::exact_with_blob_store(self.blobs.clone()).for_plane(intake::Plane::Catalog)),
        };
        if publisher.fold().plane() != Some(intake::Plane::Catalog) {
            return Err("checkpoint holds a different plane".into());
        }
        if publisher.taken() == next && publisher.chain() != chain {
            return Err(format!("tape and exact history disagree at {next}"));
        }
        // Every catalog-plane frame is recorded in `StorageClass::Permanent` (`ledger_*`), while
        // `StorageClass::Rolling` (`seg_*`) holds only market-plane frames. Reading permanent
        // segments skips rolling market data and remains resilient when rolling segments prune.
        let tape = TapeReader::open_at_permanent(&self.tape, Seq(publisher.taken()))
            .map_err(|e| format!("open permanent bridge tape: {e}"))?;
        self.repair = Some(Repair::Tape {
            publisher: Box::new(publisher),
            tape: Box::new(tape),
            parent: (next, chain),
        });
        Ok(())
    }

    /// Yield after a whole receipt, keeping both the reader and its chain.
    /// A slice never reopens a segment or repeats an interpretation.
    fn recover(
        &mut self,
        follower: &mut Follower,
        reader: &mut reading::semantic::live::SystemOne,
        budget: Duration,
    ) -> Result<bool, String> {
        let began = Instant::now();
        let target = follower.resumes_at();
        if self.repair.is_none() {
            self.begin(follower)?;
            if self.repair.is_none() {
                return Ok(true);
            }
        }
        let replica = loop {
            match self.repair.as_mut().ok_or("missing repair cursor")? {
                Repair::Store { steps, replica } => {
                    let next = replica.next();
                    let digest = steps.chain();
                    let record = if next < target {
                        steps.next_step().map_err(|e| e.to_string())?
                    } else {
                        None
                    };
                    if next == target || record.as_ref().is_some_and(|r| r.step.cut() >= target) {
                        // A verified step across the boundary proves the sparse
                        // tail. Its digest belongs to the next run, not this one.
                        let Some(Repair::Store { replica, .. }) = self.repair.take() else {
                            return Err("lost store cursor".into());
                        };
                        break Replica::at(replica.into_folded(), Some(self.blobs.clone()), target, digest);
                    }
                    if let Some(record) = record {
                        replica.advance(&record.step)
                            .map_err(|e| format!("apply exact step at {next}: {e:?}"))?;
                        reader.apply_transition(replica.view(), record.step.transition.events())?;
                    } else {
                        if let Some(why) = steps.ended() {
                            eprintln!("catalog: exact steps end at {next}: {why}");
                        }
                        self.repair = None;
                        self.bridge(next, digest)?;
                    }
                }
                Repair::Tape { publisher, tape, parent: (next, expected) } => {
                    if publisher.taken() == target {
                        let digest = publisher.chain();
                        let Some(Repair::Tape { publisher, .. }) = self.repair.take() else {
                            return Err("lost tape cursor".into());
                        };
                        break Replica::at(publisher.into_folded(), Some(self.blobs.clone()), target, digest);
                    }
                    let env = tape.read_next().map_err(|e| format!("read bridge tape: {e}"))?;
                    match env {
                        None => {
                            // Permanent ledger reached EOF before `target`: any remaining receipts
                            // below `target` belong to skipped rolling market segments (verified
                            // cryptographically when `follower.resume_verified` checks `digest`).
                            if publisher.taken() < *next && publisher.chain() != *expected {
                                return Err(format!("tape and exact history disagree at {next}"));
                            }
                            let digest = publisher.chain();
                            let Some(Repair::Tape { publisher, .. }) = self.repair.take() else {
                                return Err("lost tape cursor".into());
                            };
                            break Replica::at(publisher.into_folded(), Some(self.blobs.clone()), target, digest);
                        }
                        Some(env) if env.seq.0 >= target => {
                            // Next permanent record is at or past `target`, proving no catalog-plane
                            // step exists in `[publisher.taken(), target)`.
                            if publisher.taken() < *next && publisher.chain() != *expected {
                                return Err(format!("tape and exact history disagree at {next}"));
                            }
                            let digest = publisher.chain();
                            let Some(Repair::Tape { publisher, .. }) = self.repair.take() else {
                                return Err("lost tape cursor".into());
                            };
                            break Replica::at(publisher.into_folded(), Some(self.blobs.clone()), target, digest);
                        }
                        Some(env) => {
                            if publisher.taken() < *next && env.seq.0 >= *next {
                                if publisher.chain() != *expected {
                                    return Err(format!("tape and exact history disagree at {next}"));
                                }
                                publisher.pass(*next);
                            }
                            let joining = publisher.taken() < *next;
                            let step = publisher.take(&env)
                                .map_err(|e| format!("bridge receipt {}: {e}", env.seq.0))?;
                            if publisher.taken() > target
                                || (joining && publisher.taken() > *next)
                                || (publisher.taken() == *next && publisher.chain() != *expected)
                            {
                                return Err(format!("tape and exact history disagree at {}", publisher.taken()));
                            }
                            if !joining {
                                if let Some(step) = step {
                                    reader.apply_transition(publisher.view(), step.step.transition.events())?;
                                }
                            }
                        }
                    }
                }
            }
            if began.elapsed() >= budget {
                return Ok(false);
            }
        };
        follower.resume_verified(replica)
            .map_err(|e| format!("join exact ring at {target}: {e:?}"))?;
        println!("catalog: recovered exact receipts through {target} exclusive");
        Ok(true)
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
        if history.repair.is_some() {
            let Some(remaining) = SLICE.checked_sub(began.elapsed()) else { return Ok(false) };
            if !history.recover(follower, &mut semantics.one, remaining)? {
                return Ok(false);
            }
            repins.all(follower.view(), follower.chain().ok_or("missing recovered chain")?)?;
        }
        match follower.poll_transition().map_err(|e| format!("follow exact ring: {e:?}"))? {
            Followed::Step((transition, chain)) => {
                // Keep the last readable store link while the next transition
                // is interpreted. Waiting until a ring gap to claim that
                // link lets a newer checkpoint prune it in the meantime.
                semantics.one.apply_transition(follower.view(), transition.events())?;
                repins.after(follower.view(), chain, Repins::named(&transition))?;
                if reported.elapsed() >= Duration::from_secs(1) {
                    let next = follower.view().cut_u64();
                    history.anchor = ops::ReadAnchor::hold(&history.dir, next)
                        .map_err(|e| format!("anchor catalog at {next}: {e}"))?;
                    let now = SystemTime::now().duration_since(UNIX_EPOCH).map_err(|e| e.to_string())?;
                    println!("catalog: read through receipt {}, whose record is stamped {} ns, at {} ns",
                        transition.cut, transition.stamp.wall_ns, now.as_nanos());
                    *reported = Instant::now();
                }
            }
            Followed::Level if follower.covered() >= follower.resumes_at() => {
                return Ok(true);
            }
            // A restarted publisher can be idle at a nonzero initial cut
            // before any record exists to expose the missing prefix.
            Followed::Level | Followed::Gap { .. } => {
                history.begin(follower)?;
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
fn route<'a>(
    publisher: &Follower,
    request: &'a CatalogRequest,
    read: Option<BlobRead<'_>>,
) -> Result<CatalogReply, &'a CatalogRequest> {
    let view = publisher.view();
    // The session has proved every receipt before this cut was folded or belonged
    // elsewhere. The latter advance the answer's coverage without changing the chain.
    let cut = publisher.covered();
    let Some(chain) = publisher.chain() else {
        return Ok(CatalogReply::Unknown { why: "unlinked catalog history".to_owned(), cut });
    };
    Ok(match request {
        CatalogRequest::Pin { origin, listing, .. } => {
            match view.extract_pin_listing(origin, listing, chain, read) {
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

/// The named socket in the tape's directory, published ready: bound under a staging name
/// (`.<socket_name>`), given mode 0600, then renamed into place, so a client never finds the name
/// with no listener behind it or with a wider mode, and a shadow socket never touches `catalog`.
fn bind(tape: &Path, socket_name: &str) -> Result<UnixListener, String> {
    let staging = tape.join(format!(".{socket_name}"));
    match fs::remove_file(&staging) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("{}: {e}", staging.display())),
    }
    let listener = UnixListener::bind(&staging).map_err(|e| format!("bind {}: {e}", staging.display()))?;
    fs::set_permissions(&staging, fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("{}: {e}", staging.display()))?;
    let target = tape.join(socket_name);
    fs::rename(&staging, &target).map_err(|e| format!("publish {}: {e}", target.display()))?;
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

/// The relation is already encoded. Keep its allocation separate from the
/// small envelope so a slow client never holds two copies of a full root.
/// Both semantic replies end with a length-prefixed byte vector.
fn write_reply(stream: &mut UnixStream, mut reply: CatalogReply) -> io::Result<()> {
    let payload = match &mut reply {
        CatalogReply::Lowered { relation, .. } => std::mem::take(relation),
        CatalogReply::Changes { replaced, .. } => std::mem::take(replaced),
        CatalogReply::Found { .. } | CatalogReply::Unknown { .. } | CatalogReply::Pinned(_) => Vec::new(),
    };
    let mut header = Vec::new();
    reply.encode(&mut header);
    if payload.is_empty() {
        return write_frame(stream, &header);
    }
    let oversize = || io::Error::new(io::ErrorKind::InvalidInput, "oversize catalog reply");
    // The empty vector ends in the single zero of Encoded::encode(0u64).
    if header.pop() != Some(0) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "catalog byte vector length"));
    }
    u64::try_from(payload.len()).map_err(|_| oversize())?.encode(&mut header);
    let length = header.len().checked_add(payload.len()).ok_or_else(oversize)?;
    let frame = u32::try_from(length).map_err(|_| oversize())?;
    stream.write_all(&frame.to_le_bytes())?;
    stream.write_all(&header)?;
    stream.write_all(&payload)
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
        write_reply(&mut stream, reply()).map_err(|e| format!("send a reply: {e}"))?;
    }
    Ok(())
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
        match super::route(publisher, &request, read) {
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
        let rows: Vec<Value> = serde_json::from_str(include_str!("../../../desk/src/bin/zstar-state/btc_pair.json"))?;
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
                StorageClass::Permanent,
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
            let dir = ops::plane_dir(tape, &[0xca; 32], intake::Plane::Catalog);
            let store = ops::Store::open_dir(&dir, 0)?;
            let ring = tape.join("test.ring");
            let mut publisher = Publisher::new(Fold::exact_with_blob_store(blobs.clone()).for_plane(intake::Plane::Catalog));
            publisher.ring(&ring, 64 << 20, 1, 0)?;
            let follower = attach(&ring, &blobs)?;
            let history = History { tape: tape.to_owned(), dir, blobs, anchor: None, repair: None };
            let book = factors::Book::open(tape, catalog::tape_bodies(history.blobs.clone()))?;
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
            (forms(), false, Some(ops::plane_name(intake::Plane::Catalog).to_owned())).encode(&mut preamble);
            let mut writer = tape::shm::RingWriter::create(&self.ring, capacity, 3, 0, &preamble)?;
            let mut lapped = attach(&self.ring, &self.history.blobs)?;
            for (cut, bytes) in &records {
                writer.publish(*cut, bytes)?;
            }
            writer.pass(self.publisher.taken());
            assert!(matches!(lapped.poll_transition(), Ok(Followed::Gap { .. })));
            let mut recovered = factors::Book::open(
                &self.history.tape, catalog::tape_bodies(self.history.blobs.clone()),
            )?;
            let receive = |reply: CatalogReply| -> Result<CatalogReply, Box<dyn std::error::Error>> {
                let (mut sender, mut receiver) = UnixStream::pair()?;
                let mut expected = Vec::new();
                reply.encode(&mut expected);
                let sent = thread::spawn(move || super::write_reply(&mut sender, reply));
                let bytes = read_frame(&mut receiver)?.ok_or("missing reply")?;
                sent.join().expect("sender")?;
                assert!(bytes == expected);
                decode_all(&bytes).map_err(|e| format!("catalog reply: {e:?}").into())
            };
            let mut slices = 0;
            let epoch = recovered.epoch();
            let mut subscriber: Option<reading::semantic::wire::Subscriber> = None;
            while !self.history.recover(&mut lapped, &mut recovered.one, std::time::Duration::ZERO)? {
                let repair = self.history.repair.as_ref().ok_or("missing cursor")?;
                let (next, digest) = repair.prefix().ok_or("missing store prefix")?;
                assert_eq!((next, digest), (records[slices].0 + 1, records[slices].1.last_chunk::<32>().copied().unwrap()));
                match &mut subscriber {
                    None => {
                        let request = CatalogRequest::Factors { claims: Vec::new(), at_least: 1 };
                        let reply = receive(recovered.prepare(&request, next, digest)?())?;
                        subscriber = Some(reading::semantic::wire::Subscriber::attach(&reply, epoch, next, digest)?);
                    }
                    Some(prior) => {
                        let request = CatalogRequest::FactorsSince { from: prior.cursor(), at_least: next };
                        let reply = receive(recovered.prepare(&request, next, digest)?())?;
                        prior.advance(&reply, next, digest)?;
                    }
                }
                slices += 1;
            }
            assert_eq!(slices, records.len());
            assert!(matches!(lapped.poll_transition(), Ok(Followed::Level)));
            assert_eq!(lapped.covered(), self.publisher.taken());
            assert_eq!(lapped.chain(), Some(self.publisher.chain()));
            let all = CatalogRequest::Factors { claims: Vec::new(), at_least: 1 };
            let snapshot = |book: &mut factors::Book| -> Result<Vec<u8>, String> {
                let reply = book.prepare(&all, self.publisher.taken(), self.publisher.chain())?();
                let CatalogReply::Lowered { relation, .. } = reply else {
                    return Err("missing semantic snapshot".into());
                };
                Ok(relation)
            };
            let expected = snapshot(&mut self.book)?;
            assert!(snapshot(&mut recovered)? == expected);
            let sub = subscriber.ok_or("no semantic repair")?;
            assert!(sub.decision_census() == self.book.one.decision_census());
            assert!(reading::semantic::wire::relation_bytes(sub.publication().snapshot()) == expected);

            // A fresh ring can be idle at an established prefix. Cross a
            // storage gap after two verified steps. While the tape decoder
            // rebuilds its session, the earlier prefix must stay hidden.
            let target = self.publisher.taken();
            let _idle = tape::shm::RingWriter::create(&self.ring, capacity, 4, target, &preamble)?;
            let mut idle = attach(&self.ring, &self.history.blobs)?;
            let mut bridged = factors::Book::open(&self.history.tape, catalog::tape_bodies(self.history.blobs.clone()))?;
            for _ in 0..2 {
                assert!(!self.history.recover(&mut idle, &mut bridged.one, std::time::Duration::ZERO)?);
            }
            let parent = self.history.repair.take().and_then(|cursor| cursor.prefix()).ok_or("missing parent")?;
            self.history.bridge(parent.0, parent.1)?;
            let mut hidden = false;
            while !self.history.recover(&mut idle, &mut bridged.one, std::time::Duration::ZERO)? {
                match self.history.repair.as_ref().ok_or("missing tape cursor")?.prefix() {
                    Some((next, _)) => assert!(next >= parent.0),
                    None => hidden = true,
                }
            }
            assert!(hidden);
            assert_eq!(idle.covered(), target);
            assert_eq!(idle.chain(), Some(self.publisher.chain()));
            assert!(snapshot(&mut bridged)? == expected);
            assert!(bridged.one.decision_census() == self.book.one.decision_census());

            // A late attachment consumes the first retained record when it
            // discovers the missing prefix. Reject a different digest there.
            let (cut, mut bytes) = records.pop().ok_or("empty exact store")?;
            *bytes.last_mut().ok_or("missing digest")? ^= 1;
            let mut writer = tape::shm::RingWriter::create(&self.ring, capacity, 5, cut, &preamble)?;
            writer.publish(cut, &bytes)?;
            let mut late = attach(&self.ring, &self.history.blobs)?;
            assert!(matches!(late.poll_transition(), Ok(Followed::Gap { .. })));
            let error = self.history.recover(&mut late, &mut recovered.one, std::time::Duration::MAX).expect_err("different digest");
            let next = late.resumes_at();
            let mismatch = intake::bus::Stopped::Joined { cut: next };
            assert_eq!(error, format!("join exact ring at {next}: {mismatch:?}"));
            Ok(())
        }

        fn restart(&mut self, repins: &mut Repins) -> Result<(), Box<dyn std::error::Error>> {
            self.store.flush()?;
            let next = self.publisher.taken();
            let all = CatalogRequest::Factors { claims: Vec::new(), at_least: 1 };
            let before = self.book.prepare(&all, next, self.publisher.chain())?();
            self.publisher.ring(&self.ring, 64 << 20, 2, next)?;
            self.follower = reattach(&self.ring, self.follower.take_replica())?;
            let mut reported = std::time::Instant::now();
            while !follow_slice(&mut self.follower, &mut self.history, &mut self.book, repins, &mut reported)? {}
            assert_eq!(self.follower.chain(), Some(self.publisher.chain()));
            assert_eq!(self.follower.covered(), next);
            let after = self.book.prepare(&all, next, self.publisher.chain())?();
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
        let bodies = catalog::tape_bodies(blobs.clone());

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
        let mut ahead = Publisher::new(Fold::exact_with_blob_store(blobs_for_repin.clone()).for_plane(intake::Plane::Catalog));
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
        let listener = bind(&socket_dir, super::SOCKET)?;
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
    fn recovering_catalog_holds_each_semantic_request_until_its_own_cut() {
        let mut clients = Vec::new();
        let mut ask = |request| {
            let (stream, client) = UnixStream::pair().expect("a waiting client");
            clients.push(client);
            let (reply_to, _reply) = mpsc::channel();
            Asked { request, stream, reply_to }
        };
        let mut held = super::Held::default();
        let from = view::custody::SemanticCursor {
            epoch: [1; 32], next: 2, chain: [2; 32], revision: 1, continuation: [3; 32],
        };
        let root = ask(CatalogRequest::Factors { claims: Vec::new(), at_least: 12 });
        let delta = ask(CatalogRequest::FactorsSince { from, at_least: 7 });
        assert!(held.due([root, delta], 6).is_empty());
        let due = held.due([], 7);
        assert_eq!(due.len(), 1);
        assert!(matches!(due[0].request, CatalogRequest::FactorsSince { .. }));
        assert!(held.due([], 11).is_empty());
        assert_eq!(held.due([], 12).len(), 1);
        assert!(held.due([], 13).is_empty());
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

    #[test]
    fn warm_meaning_root_restart_matches_cold_fold_and_rejects_corrupt_or_mismatched_roots(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let root = std::env::temp_dir().join(format!(
            "catalog-meaning-root-{}",
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&root)?;
        let tape = root.join("tape");
        recording(&tape)?;
        let blobs = TapeReader::open(&tape)?.blob_store();
        let bodies = catalog::tape_bodies(blobs.clone());
        let records: Vec<tape::record::Envelope> = {
            let mut reader = TapeReader::open(&tape)?;
            let mut all = Vec::new();
            while let Some(env) = reader.read_next()? {
                all.push(env);
            }
            all
        };
        let split = records.len() / 2;
        assert!(split > 1 && split < records.len());

        // 1. Fold uninterrupted cold catalog to midpoint `split`, checkpoint + write Meaning root,
        //    then continue cold catalog all the way through the end of the tape.
        let mut cold = Capture::start(&tape, blobs.clone())?;
        let (send, _sent) = mpsc::channel();
        let (_refuse, refused) = mpsc::channel();
        let mut repins = Repins { queued: BTreeMap::new(), send, refused, bodies: bodies.clone() };
        for env in records.iter().take(split) {
            cold.step(env, &mut repins)?;
        }
        cold.store.flush()?;
        cold.store.checkpoint(&cold.publisher.chain(), &cold.publisher.snapshot()?)?;
        let mid_cut = cold.follower.covered();
        let mid_view_cut = cold.follower.view().cut_u64();
        let mid_chain = cold.follower.chain().ok_or("mid chain")?;
        let documents = factors::Documents::at(&tape)?;
        let epoch = documents.epoch(&tape)?;
        let fresh_for_id = documents.reader(bodies.clone())?;
        let root_id = factors::root::Identity::of(epoch, &fresh_for_id);

        // Write a Meaning root via the background RootWriter and wait for clean flush_and_join.
        let writer = factors::root::RootWriter::spawn(
            cold.history.dir.clone(),
            root_id,
            factors::root::MAX_KEPT_ROOTS,
        )?;
        writer.flush_and_join(Some(factors::root::RootSnapshot {
            cut: mid_cut,
            view_cut: mid_view_cut,
            chain: mid_chain,
            one: &cold.book.one,
        }))?;

        // Finish folding the rest of the tape on the uninterrupted cold catalog, capturing a
        // genuine sparse market-only tail (`view_cut < cut`) right before `Record::Stopped`.
        let mid_req = CatalogRequest::Factors { claims: Vec::new(), at_least: mid_cut };
        let cold_mid_reply = cold.book.prepare(&mid_req, mid_cut, mid_chain)?();
        let mut cold_sub = reading::semantic::wire::Subscriber::attach(&cold_mid_reply, epoch, mid_cut, mid_chain)?;
        let mut sparse_tail: Option<(u64, u64, [u8; 32], Vec<u8>)> = None;
        for env in records.iter().skip(split) {
            cold.step(env, &mut repins)?;
            if sparse_tail.is_none() && cold.follower.view().cut_u64() < cold.follower.covered() {
                cold.store.flush()?;
                let sc = cold.follower.covered();
                let sv = cold.follower.view().cut_u64();
                let sch = cold.follower.chain().ok_or("sparse chain")?;
                sparse_tail = Some((sc, sv, sch, reading::semantic::root::write(&cold.book.one)));
            }
        }
        cold.store.flush()?;
        let (sparse_cut, sparse_view_cut, sparse_chain, sparse_root_bytes) =
            sparse_tail.ok_or("fixture tape includes a market-only sparse tail")?;
        let end_cut = cold.follower.covered();
        let end_chain = cold.follower.chain().ok_or("end chain")?;
        let cold_since = cold.book.prepare(
            &CatalogRequest::FactorsSince { from: cold_sub.cursor(), at_least: end_cut },
            end_cut,
            end_chain,
        )?();
        cold_sub.advance(&cold_since, end_cut, end_chain)?;
        let cold_full_req = CatalogRequest::Factors { claims: Vec::new(), at_least: end_cut };
        let CatalogReply::Lowered { relation: cold_relation, .. } = cold.book.prepare(&cold_full_req, end_cut, end_chain)?() else {
            return Err("missing cold relation".into());
        };
        let cold_census = cold.book.one.decision_census().clone();
        let cold_root_bytes = reading::semantic::root::write(&cold.book.one);

        // 2a. Warm-restart a brand-new catalog from the persisted Meaning root at `mid_cut`
        //     with direct ring attach (in-ring catch-up through `end_cut`).
        let fresh = documents.reader(bodies.clone())?;
        let restored = factors::root::restore_latest(
            &cold.history.dir,
            &blobs,
            root_id,
            fresh,
            &mut || documents.reader(bodies.clone()),
        )?;
        let factors::root::Restored::Warm { replica, one, cut, view_cut, chain, path } = restored else {
            return Err("expected warm Meaning root restore".into());
        };
        assert_eq!((cut, view_cut, chain), (mid_cut, mid_view_cut, mid_chain));
        let mut warm_book = factors::Book::from_restored(epoch, *one)?;
        let warm_mid_reply = warm_book.prepare(&mid_req, mid_cut, mid_chain)?();
        let mut warm_sub = reading::semantic::wire::Subscriber::attach(&warm_mid_reply, epoch, mid_cut, mid_chain)?;
        let mut warm_follower = reattach(&cold.ring, *replica)?;
        let mut warm_history = History {
            dir: cold.history.dir.clone(),
            tape: tape.clone(),
            blobs: blobs.clone(),
            anchor: None,
            repair: None,
        };
        let mut reported = std::time::Instant::now();
        while !follow_slice(&mut warm_follower, &mut warm_history, &mut warm_book, &mut repins, &mut reported)? {}
        assert_eq!(warm_follower.covered(), end_cut);
        assert_eq!(warm_follower.chain(), Some(end_chain));

        let warm_since = warm_book.prepare(
            &CatalogRequest::FactorsSince { from: warm_sub.cursor(), at_least: end_cut },
            end_cut,
            end_chain,
        )?();
        warm_sub.advance(&warm_since, end_cut, end_chain)?;
        let CatalogReply::Lowered { relation: warm_relation, .. } = warm_book.prepare(&cold_full_req, end_cut, end_chain)?() else {
            return Err("missing warm relation".into());
        };
        assert!(warm_relation == cold_relation, "warm-restarted Factors bytes match cold fold");
        assert!(
            reading::semantic::wire::relation_bytes(warm_sub.publication().snapshot())
                == reading::semantic::wire::relation_bytes(cold_sub.publication().snapshot()),
            "warm-restarted FactorsSince subscriber matches cold fold"
        );
        assert!(*warm_book.one.decision_census() == cold_census, "warm census matches cold");

        // 2b. Lapped-ring warm restart (simulating a capture restart / ring wrap past `mid_cut`):
        //     `History::begin` streams only the tail `mid_cut..end_cut` from `ops::Steps` with
        //     zero raw tape decoding, and reaches exact Factors & DecisionCensus parity.
        let lapped_ring = root.join("lapped.ring");
        let mut preamble = Vec::new();
        (forms(), false, Some(ops::plane_name(intake::Plane::Catalog).to_owned())).encode(&mut preamble);
        // classified(test_fixture): ring slot capacity for lapped-ring warm restart check
        const LAPPED_RING_CAP: u64 = 65_536;
        let _idle = tape::shm::RingWriter::create(&lapped_ring, LAPPED_RING_CAP, 3, end_cut, &preamble)?;
        let factors::root::Restored::Warm { replica: lapped_replica, one: lapped_one, .. } =
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                root_id,
                documents.reader(bodies.clone())?,
                &mut || documents.reader(bodies.clone()),
            )?
        else {
            return Err("expected second warm restore for lapped-ring check".into());
        };
        let mut lapped_book = factors::Book::from_restored(epoch, *lapped_one)?;
        let mut lapped_follower = reattach(&lapped_ring, *lapped_replica)?;
        let mut lapped_history = History {
            dir: cold.history.dir.clone(),
            tape: tape.clone(),
            blobs: blobs.clone(),
            anchor: None,
            repair: None,
        };
        while !follow_slice(&mut lapped_follower, &mut lapped_history, &mut lapped_book, &mut repins, &mut reported)? {}
        assert_eq!(lapped_follower.covered(), end_cut);
        assert_eq!(lapped_follower.chain(), Some(end_chain));
        let CatalogReply::Lowered { relation: lapped_relation, .. } =
            lapped_book.prepare(&cold_full_req, end_cut, end_chain)?()
        else {
            return Err("missing lapped relation".into());
        };
        assert!(lapped_relation == cold_relation, "lapped-ring warm restore matches cold fold");
        assert!(*lapped_book.one.decision_census() == cold_census, "lapped-ring warm census matches cold");

        // 2c. Sparse-tail persistence & restore (`sparse_view_cut < sparse_cut`):
        //     write root at the market-only tail and warm-restore directly from it.
        let (newer_path, _) = factors::root::write_root_file(
            &cold.history.dir,
            root_id,
            sparse_cut,
            sparse_view_cut,
            sparse_chain,
            &sparse_root_bytes,
            factors::root::MAX_KEPT_ROOTS,
        )?;
        let factors::root::Restored::Warm { cut: tail_cut, view_cut: tail_view_cut, chain: tail_chain, one: tail_one, .. } =
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                root_id,
                documents.reader(bodies.clone())?,
                &mut || documents.reader(bodies.clone()),
            )?
        else {
            return Err("expected warm restore at sparse tail frontier".into());
        };
        assert_eq!((tail_cut, tail_view_cut, tail_chain), (sparse_cut, sparse_view_cut, sparse_chain));
        assert!(
            reading::semantic::root::write(&tail_one) == sparse_root_bytes,
            "sparse-tail restored Meaning root matches written root byte-for-byte"
        );

        // 3. Adversarial controls:
        //    (a) Corrupted newer root falls back automatically to the valid older root at `mid_cut`.
        let mut corrupt = std::fs::read(&newer_path)?;
        *corrupt.last_mut().ok_or("empty root file")? ^= 0xff;
        std::fs::write(&newer_path, &corrupt)?;
        let fallback = factors::root::restore_latest(
            &cold.history.dir,
            &blobs,
            root_id,
            documents.reader(bodies.clone())?,
            &mut || documents.reader(bodies.clone()),
        )?;
        match fallback {
            factors::root::Restored::Warm { cut, path: chosen, .. } => {
                assert_eq!(cut, mid_cut, "corrupt newest root fell back to prior valid root");
                assert_eq!(chosen, path);
            }
            factors::root::Restored::Cold { reason, .. } => {
                return Err(format!("expected fallback to valid older root, got cold: {reason}").into());
            }
        }
        std::fs::remove_file(&newer_path)?;

        //    (b) Mismatched code_identity and cut0_digest each fail closed to Cold.
        let mut wrong_code = root_id;
        wrong_code.code_identity[0] ^= 1;
        assert!(matches!(
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                wrong_code,
                documents.reader(bodies.clone())?,
                &mut || documents.reader(bodies.clone()),
            )?,
            factors::root::Restored::Cold { .. }
        ));
        let mut wrong_cut0 = root_id;
        wrong_cut0.cut0_digest[0] ^= 1;
        assert!(matches!(
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                wrong_cut0,
                documents.reader(bodies.clone())?,
                &mut || documents.reader(bodies.clone()),
            )?,
            factors::root::Restored::Cold { .. }
        ));

        //    (c) Mismatched chain in header fails closed to Cold.
        std::fs::remove_file(&path)?;
        let mut wrong_chain = mid_chain;
        wrong_chain[0] ^= 1;
        factors::root::write_root_file(
            &cold.history.dir,
            root_id,
            mid_cut,
            mid_view_cut,
            wrong_chain,
            &cold_root_bytes,
            factors::root::MAX_KEPT_ROOTS,
        )?;
        assert!(matches!(
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                root_id,
                documents.reader(bodies.clone())?,
                &mut || documents.reader(bodies.clone()),
            )?,
            factors::root::Restored::Cold { .. }
        ));

        //    (d) Warm restore MUST still succeed when ops::open_through returns Ok(None)
        //        (no ops checkpoint precedes the Meaning root cut), verifying the exact chain
        //        from uncheckpointed ops steps — and still rejecting a wrong chain!
        for entry in std::fs::read_dir(&cold.history.dir)? {
            let path = entry?.path();
            if path.extension().and_then(|e| e.to_str()) == Some("snap") {
                std::fs::remove_file(path)?;
            }
        }
        assert!(
            intake::ops::open_through(&cold.history.dir, Some(blobs.clone()), mid_cut, |_, _| Ok(()))?
                .is_none()
        );
        factors::root::write_root_file(
            &cold.history.dir,
            root_id,
            mid_cut,
            mid_view_cut,
            mid_chain,
            &cold_root_bytes,
            factors::root::MAX_KEPT_ROOTS,
        )?;
        let no_ckpt_warm = factors::root::restore_latest(
            &cold.history.dir,
            &blobs,
            root_id,
            documents.reader(bodies.clone())?,
            &mut || documents.reader(bodies.clone()),
        )?;
        assert!(
            matches!(
                no_ckpt_warm,
                factors::root::Restored::Warm { cut, view_cut, chain, .. }
                    if cut == mid_cut && view_cut == mid_view_cut && chain == mid_chain
            ),
            "uncheckpointed ops store must warm-restore with exact verified chain"
        );
        factors::root::write_root_file(
            &cold.history.dir,
            root_id,
            mid_cut,
            mid_view_cut,
            wrong_chain,
            &cold_root_bytes,
            factors::root::MAX_KEPT_ROOTS,
        )?;
        assert!(matches!(
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                root_id,
                documents.reader(bodies.clone())?,
                &mut || documents.reader(bodies.clone()),
            )?,
            factors::root::Restored::Cold { .. }
        ));

        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn shadow_socket_isolation_ready_file_and_identity_json_contract(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let root = std::env::temp_dir().join(format!(
            "catalog-shadow-cli-{}",
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&root)?;
        let tape = root.join("tape");
        recording(&tape)?;

        // Shadow socket binds cleanly without touching or unlinking live `tape/catalog`.
        let live_listener = bind(&tape, super::SOCKET)?;
        let shadow_listener = bind(&tape, "catalog.shadow")?;
        assert!(tape.join(super::SOCKET).exists(), "live socket untouched");
        assert!(tape.join("catalog.shadow").exists(), "shadow socket created");
        let _live_conn = UnixStream::connect(tape.join(super::SOCKET))?;
        let _shadow_conn = UnixStream::connect(tape.join("catalog.shadow"))?;
        drop((live_listener, shadow_listener));

        // Invalid socket names fail closed.
        for bad in ["", ".", "..", ".hidden", "sub/catalog"] {
            assert!(super::validate_socket_name(bad).is_err(), "accepted bad socket {bad:?}");
        }

        // `catalog identity` reports null compatible_root before any root is persisted,
        // and reports exact metadata once a compatible Meaning root exists beside the ops store.
        let before = super::identity_json(&tape, None)?;
        assert!(before["compatible_root"].is_null());
        assert_eq!(before["code_identity"].as_str().map(str::len), Some(64));
        assert_eq!(before["form"].as_str().map(str::len), Some(64));
        assert_eq!(before["epoch"].as_str().map(str::len), Some(64));
        assert_eq!(before["cut0_digest"].as_str().map(str::len), Some(64));

        let blobs = TapeReader::open(&tape)?.blob_store();
        let bodies = catalog::tape_bodies(blobs.clone());
        let ops_dir = ops::plane_dir(&tape, &ops::identity(), intake::Plane::Catalog);
        let mut store = ops::Store::open_dir(&ops_dir, 0)?;
        let mut publisher = Publisher::new(Fold::exact_with_blob_store(blobs.clone()).for_plane(intake::Plane::Catalog));
        let mut reader = TapeReader::open(&tape)?;
        while let Some(env) = reader.read_next()? {
            if let Some(step) = publisher.take(&env)? {
                let count = ops::Counted::of(publisher.fold().count(), &step.step.receipt);
                store.append(&step, count)?;
            }
        }
        store.flush()?;
        let documents = factors::Documents::at(&tape)?;
        let epoch = documents.epoch(&tape)?;
        let fresh = super::live_reader(&documents, bodies)?;
        let id = factors::root::Identity::of(epoch, &fresh);
        let raw = reading::semantic::root::write(&fresh);
        let cut = publisher.taken();
        let view_cut = publisher.view().cut_u64();
        let chain = publisher.chain();
        factors::root::write_root_file(&ops_dir, id, cut, view_cut, chain, &raw, factors::root::MAX_KEPT_ROOTS)?;

        let after = super::identity_json(&tape, None)?;
        assert_eq!(after["compatible_root"]["cut"].as_u64(), Some(cut));
        assert_eq!(after["compatible_root"]["view_cut"].as_u64(), Some(view_cut));
        assert_eq!(
            after["compatible_root"]["chain"].as_str(),
            Some(factors::root::hex32(&chain).as_str())
        );

        // Ready file is written atomically with every agreed field.
        let ready = root.join("shadow.ready.json");
        super::write_ready_file(
            &ready,
            &super::ReadyNotice {
                cut,
                view_cut,
                chain,
                id,
                claims: publisher.view().resolved_listings().count(),
                socket_path: &tape.join("catalog.shadow"),
            },
        )?;
        let parsed: Value = serde_json::from_slice(&std::fs::read(&ready)?)?;
        assert_eq!(parsed["cut"].as_u64(), Some(cut));
        assert_eq!(parsed["view_cut"].as_u64(), Some(view_cut));
        assert_eq!(parsed["chain"].as_str(), Some(factors::root::hex32(&chain).as_str()));
        assert_eq!(parsed["code_identity"].as_str(), before["code_identity"].as_str());
        assert_eq!(parsed["claims"].as_u64(), Some(u64::try_from(publisher.view().resolved_listings().count())?));

        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn permanent_only_bridge_recovers_with_pruned_ops_and_deleted_rolling_segments(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let root = std::env::temp_dir().join(format!(
            "catalog-permanent-bridge-{}",
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&root)?;
        let tape = root.join("tape");
        recording(&tape)?;
        let blobs = TapeReader::open(&tape)?.blob_store();
        let bodies = catalog::tape_bodies(blobs.clone());
        let records: Vec<tape::record::Envelope> = {
            let mut reader = TapeReader::open(&tape)?;
            let mut all = Vec::new();
            while let Some(env) = reader.read_next()? {
                all.push(env);
            }
            all
        };

        // 1. Fold cold reference through all records, recording both a mid-rolling-tail target
        //    (right after the rolling ws/v2 book frames, before `Record::Stopped`) and `end_cut`.
        let mut cold = Capture::start(&tape, blobs.clone())?;
        let (send, _sent) = mpsc::channel();
        let (_refuse, refused) = mpsc::channel();
        let mut repins = Repins { queued: BTreeMap::new(), send, refused, bodies: bodies.clone() };
        let mut rolling_tail_target: Option<(u64, [u8; 32])> = None;
        for env in &records {
            cold.step(env, &mut repins)?;
            if rolling_tail_target.is_none() && cold.follower.view().cut_u64() < cold.follower.covered() {
                rolling_tail_target = Some((cold.follower.covered(), cold.follower.chain().ok_or("tail chain")?));
            }
        }
        cold.store.flush()?;
        let (tail_cut, tail_chain) = rolling_tail_target.ok_or("missing rolling tail")?;
        let end_cut = cold.follower.covered();
        let end_chain = cold.follower.chain().ok_or("end chain")?;
        let all_req = CatalogRequest::Factors { claims: Vec::new(), at_least: end_cut };
        let CatalogReply::Lowered { relation: cold_relation, .. } =
            cold.book.prepare(&all_req, end_cut, end_chain)?()
        else {
            return Err("missing cold relation".into());
        };
        let cold_census = cold.book.one.decision_census().clone();

        // 2. Simulate live `080812Z` conditions: catalog ops store is pruned (no steps from 0),
        //    no Meaning root exists, and ALL rolling `seg_*.zst` market segments are deleted.
        let pruned_ops = root.join("pruned-ops");
        std::fs::create_dir_all(&pruned_ops)?;
        std::fs::write(pruned_ops.join("pruned"), b"")?;
        let mut removed_rolling = 0usize;
        for entry in std::fs::read_dir(&tape)? {
            let path = entry?.path();
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                // classified(wire_fact): "seg_" rolling segment prefix length
                const SEG_PREFIX_LEN: usize = 4;
                if name.len() > SEG_PREFIX_LEN && &name.as_bytes()[..SEG_PREFIX_LEN] == b"seg_" {
                    std::fs::remove_file(&path)?;
                    removed_rolling += 1;
                }
            }
        }
        assert!(removed_rolling > 0, "fixture tape had rolling seg_*.zst files to delete");

        // 3. Bridge cold from receipt 0 to both `tail_cut` (inside skipped rolling tail) and
        //    `end_cut`, verifying exact chain, Factors, and DecisionCensus parity without rolling.
        let mut preamble = Vec::new();
        (forms(), false, Some(ops::plane_name(intake::Plane::Catalog).to_owned())).encode(&mut preamble);
        // classified(test_fixture): ring slot capacity for permanent-only bridge verification
        const BRIDGE_RING_CAP: u64 = 65_536;
        for (target_cut, expected_chain, check_end) in [
            (tail_cut, tail_chain, false),
            (end_cut, end_chain, true),
        ] {
            let ring_path = root.join(format!("bridge-{target_cut}.ring"));
            let _idle = tape::shm::RingWriter::create(&ring_path, BRIDGE_RING_CAP, 1, target_cut, &preamble)?;
            let mut follower = attach(&ring_path, &blobs)?;
            let mut history = History {
                dir: pruned_ops.clone(),
                tape: tape.clone(),
                blobs: blobs.clone(),
                anchor: None,
                repair: None,
            };
            let mut book = factors::Book::open(&tape, bodies.clone())?;
            let mut reported = std::time::Instant::now();
            while !follow_slice(&mut follower, &mut history, &mut book, &mut repins, &mut reported)? {}
            assert_eq!(follower.covered(), target_cut);
            assert_eq!(follower.chain(), Some(expected_chain));
            if check_end {
                let CatalogReply::Lowered { relation, .. } =
                    book.prepare(&all_req, end_cut, end_chain)?()
                else {
                    return Err("missing bridged relation".into());
                };
                assert!(relation == cold_relation, "permanent-only bridge matches cold Factors");
                assert!(*book.one.decision_census() == cold_census, "permanent-only bridge matches cold census");
            }
        }

        // 4. Adversarial: if a live ring step at `tail_cut` carries a divergent parent digest,
        //    `resume_verified` fails closed instead of silently joining across mismatched history.
        let forged_ring = root.join("forged.ring");
        let mut forged_writer = tape::shm::RingWriter::create(&forged_ring, BRIDGE_RING_CAP, 2, tail_cut, &preamble)?;
        let mut steps = ops::Steps::open_store(&cold.history.dir)?;
        let mut forged_step = None;
        while let Some(rec) = steps.next_step()? {
            if rec.step.cut() >= tail_cut {
                forged_step = Some(rec);
                break;
            }
        }
        let rec = forged_step.ok_or("step at or past tail_cut")?;
        let mut bytes = Vec::new();
        rec.step.encode(&mut bytes);
        let mut bad_chain = rec.chain;
        bad_chain[0] ^= 0xff;
        bytes.extend_from_slice(&bad_chain);
        forged_writer.publish(rec.step.cut(), &bytes)?;
        let mut forged_follower = attach(&forged_ring, &blobs)?;
        let mut forged_history = History {
            dir: pruned_ops,
            tape: tape.clone(),
            blobs,
            anchor: None,
            repair: None,
        };
        let mut forged_book = factors::Book::open(&tape, bodies)?;
        let mut reported = std::time::Instant::now();
        let mut joined_err = None;
        while joined_err.is_none() {
            match follow_slice(&mut forged_follower, &mut forged_history, &mut forged_book, &mut repins, &mut reported) {
                Ok(true) => break,
                Ok(false) => continue,
                Err(why) => joined_err = Some(why),
            }
        }
        assert!(joined_err.is_some(), "divergent ring chain past permanent-only bridge must fail closed");

        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn checkpoint_boot_recovers_mid_tape_without_receipt_zero_and_persists_warm_root_preserving_origin_cut(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let root = std::env::temp_dir().join(format!(
            "catalog-checkpoint-boot-{}",
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&root)?;
        let tape = root.join("tape");
        recording(&tape)?;
        let blobs = TapeReader::open(&tape)?.blob_store();
        let bodies = catalog::tape_bodies(blobs.clone());
        let records: Vec<tape::record::Envelope> = {
            let mut reader = TapeReader::open(&tape)?;
            let mut all = Vec::new();
            while let Some(env) = reader.read_next()? {
                all.push(env);
            }
            all
        };
        let split = records.len() / 2;
        assert!(split > 1 && split < records.len());

        // 1. Fold cold capture through midpoint `split`, emit a catalog ops checkpoint (NO Meaning root),
        //    then finish folding through end of tape.
        let mut cold = Capture::start(&tape, blobs.clone())?;
        let (send, _sent) = mpsc::channel();
        let (_refuse, refused) = mpsc::channel();
        let mut repins = Repins { queued: BTreeMap::new(), send, refused, bodies: bodies.clone() };
        for env in records.iter().take(split) {
            cold.step(env, &mut repins)?;
        }
        cold.store.flush()?;
        cold.store.checkpoint(&cold.publisher.chain(), &cold.publisher.snapshot()?)?;
        let expected_origin = cold.follower.view().cut_u64();
        assert!(expected_origin > 0);
        for env in records.iter().skip(split) {
            cold.step(env, &mut repins)?;
        }
        cold.store.flush()?;
        let end_cut = cold.follower.covered();
        let end_view_cut = cold.follower.view().cut_u64();
        let end_chain = cold.follower.chain().ok_or("end chain")?;

        let documents = factors::Documents::at(&tape)?;
        let epoch = documents.epoch(&tape)?;
        let fresh_id = documents.reader(bodies.clone())?;
        let root_id = factors::root::Identity::of(epoch, &fresh_id);

        // Empty ops dir (no checkpoint yet) returns Ok(None) cleanly -> cut-0 fallback.
        let empty_ops = root.join("empty-ops");
        std::fs::create_dir_all(&empty_ops)?;
        let mut fresh_empty = documents.reader(bodies.clone())?;
        assert!(factors::root::boot_from_checkpoint(&empty_ops, &blobs, &mut fresh_empty)?.is_none());
        assert_eq!(fresh_empty.origin_cut(), 0);

        // 2. With zero Meaning roots present, boot directly from the mid-tape ops checkpoint!
        let mut one = documents.reader(bodies.clone())?;
        let boot = factors::root::boot_from_checkpoint(&cold.history.dir, &blobs, &mut one)?
            .ok_or("expected mid-tape ops checkpoint boot")?;
        assert_eq!(boot.origin_cut, expected_origin);
        assert_eq!(one.origin_cut(), expected_origin);
        assert_eq!(one.decision_census().origin_cut, expected_origin);

        // 3. Reattach at `boot.origin_cut` and tail remaining catalog steps to `end_cut` without receipt 0.
        let mut follower = reattach(&cold.ring, *boot.replica)?;
        let mut history = History {
            dir: cold.history.dir.clone(),
            tape: tape.clone(),
            blobs: blobs.clone(),
            anchor: ops::ReadAnchor::hold(&cold.history.dir, boot.origin_cut)?,
            repair: None,
        };
        let mut book = factors::Book::from_restored(epoch, one)?;
        let mut reported = std::time::Instant::now();
        while !follow_slice(&mut follower, &mut history, &mut book, &mut repins, &mut reported)? {}
        assert_eq!(follower.covered(), end_cut);
        assert_eq!(follower.chain(), Some(end_chain));
        assert_eq!(book.one.origin_cut(), expected_origin);
        assert_eq!(book.one.decision_census().origin_cut, expected_origin);
        let all_req = CatalogRequest::Factors { claims: Vec::new(), at_least: end_cut };
        let CatalogReply::Lowered { relation: booted_relation, .. } =
            book.prepare(&all_req, end_cut, end_chain)?()
        else {
            return Err("missing booted relation".into());
        };
        let booted_census = book.one.decision_census().clone();

        // 4. Persist a Meaning root from the checkpoint-booted catalog and warm-restore it:
        //    `origin_cut` and exact Factors/DecisionCensus MUST survive warm restart identically.
        let raw = reading::semantic::root::write(&book.one);
        factors::root::write_root_file(
            &cold.history.dir,
            root_id,
            end_cut,
            end_view_cut,
            end_chain,
            &raw,
            factors::root::MAX_KEPT_ROOTS,
        )?;
        let fresh_warm = documents.reader(bodies.clone())?;
        let factors::root::Restored::Warm { one: warm_one, cut: warm_cut, .. } =
            factors::root::restore_latest(
                &cold.history.dir,
                &blobs,
                root_id,
                fresh_warm,
                &mut || documents.reader(bodies.clone()),
            )?
        else {
            return Err("expected warm restore of checkpoint-booted Meaning root".into());
        };
        assert_eq!(warm_cut, end_cut);
        assert_eq!(warm_one.origin_cut(), expected_origin);
        let mut warm_book = factors::Book::from_restored(epoch, *warm_one)?;
        let CatalogReply::Lowered { relation: warm_relation, .. } =
            warm_book.prepare(&all_req, end_cut, end_chain)?()
        else {
            return Err("missing warm relation".into());
        };
        assert!(warm_relation == booted_relation, "warm-restored relation must match checkpoint-booted");
        assert!(*warm_book.one.decision_census() == booted_census, "warm-restored census must preserve origin_cut");

        std::fs::remove_dir_all(root)?;
        Ok(())
    }
}
