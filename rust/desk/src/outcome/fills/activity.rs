//! The first selected publication opens coverage. Each later receipt that
//! changes this book counts once, even if the final touch is unchanged.
//!
//! Coverage is only what was observed. Where the change feed skipped
//! changes, no window spans the skipped interval: changes missed there would
//! understate the depletion rate. Each window's exposure before it is banked
//! for its book, and its coverage restarts at its socket's first publication
//! after it. The rate bound pools the banked and the current exposure.
use super::{BookIndex, Event, Fills, Folded, Key};
use crate::outcome::observation::checkpoint::record;
use exact::name::Agreement;
use intake::markets::Observed;
use sha2_checkpoint::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use tape::shm::changes::Made;
use view::{Op, Transition};

/// Changes counted and nanoseconds covered.
type Exposure = (u64, u64);

#[derive(Clone, Copy, PartialEq, Eq)]
struct Window {
    stream: u64,
    epoch: u64,
    start: u64,
    last: u64,
    receipt: u64,
    events: u64,
    /// Read again after skipped changes: covered from its socket's first
    /// publication after them, with no change counted before it.
    reread: bool,
}

impl Window {
    /// What the window observed through `through`. A window read again
    /// after skipped changes is covered only from its socket's resumption.
    fn observed(&self, socket: Option<&Socket>, through: u64) -> Option<Exposure> {
        let start = if self.reread {
            socket.filter(|s| s.epoch == self.epoch)?.resumed?
        } else {
            if through < self.last {
                return None;
            }
            self.start
        };
        let duration = through.checked_sub(start)?;
        (duration > 0).then_some((self.events, duration))
    }
}

#[derive(Clone, Default)]
struct Socket {
    epoch: u64,
    through: u64,
    /// The socket's first publication since it opened, changed epoch or
    /// resumed after skipped changes.
    resumed: Option<u64>,
    /// Selected books only. A socket closing invalidates exactly these windows.
    members: BTreeSet<Key>,
}

record!(Socket {
    epoch,
    through,
    resumed,
    members
});

#[derive(Clone, Default)]
struct Origin {
    registries: BTreeMap<Vec<u8>, BTreeMap<Vec<u8>, Window>>,
    sockets: BTreeMap<u64, Socket>,
}

record!(Origin {
    registries,
    sockets
});

impl Origin {
    fn detach(&mut self, stream: u64, key: &Key) {
        let socket = self.sockets.get_mut(&stream).expect("book has a socket");
        assert!(socket.members.remove(key));
        if socket.members.is_empty() {
            self.sockets.remove(&stream);
        }
    }

    fn remove(&mut self, registry: &[u8], code: &[u8]) -> Option<Window> {
        let entries = self.registries.get_mut(registry)?;
        let window = entries.remove(code)?;
        if entries.is_empty() {
            self.registries.remove(registry);
        }
        Some(window)
    }

    /// Every window's exposure through its socket's last publication.
    fn exposures(&self, origin: &str) -> Vec<((String, Key), Exposure)> {
        let mut out = Vec::new();
        for (registry, entries) in &self.registries {
            for (code, window) in entries {
                let socket = self.sockets.get(&window.stream);
                // A streamless book stands on its own receipts. A socket's
                // later publication extends the coverage of every member.
                let through = socket
                    .filter(|s| window.stream != 0 && s.epoch == window.epoch)
                    .map(|s| s.through)
                    .into_iter()
                    .fold(window.last, u64::max);
                if let Some(exposure) = window.observed(socket, through) {
                    out.push(((origin.to_owned(), (registry.clone(), code.clone())), exposure));
                }
            }
        }
        out
    }
}

#[derive(Clone, Default)]
pub(super) struct Activity {
    books: BTreeMap<String, Origin>,
    /// Exposure each book showed before skipped changes or a closed socket.
    banked: BTreeMap<(String, Key), Exposure>,
    /// The capture run whose stream identifiers the windows name.
    run: Option<u64>,
    /// The lifecycle each listing last stated in tape order, as encoded kind
    /// and detail. A venue restates an unchanged lifecycle with its books; as
    /// in the market cells, only a different statement is a change. Never
    /// persisted: the cells path does not hold it, and after a restore the
    /// first statement retires the window, as a fresh socket's does.
    pub(super) stated: BTreeMap<(String, Key), (Vec<u8>, String)>,
    evidence: Sha256,
}

record!(Window {
    stream,
    epoch,
    start,
    last,
    receipt,
    events,
    reread
});
record!(Activity {
    books,
    banked,
    run,
    evidence;
    derive stated
});

impl Activity {
    pub(super) fn digest(&self) -> [u8; 32] {
        self.evidence.clone().finalize().into()
    }

    fn identify(&mut self, tag: u8, origin: &str, listing: Option<&Agreement>) {
        self.evidence.update([tag]);
        let mut field = |bytes: &[u8]| {
            self.evidence.update(
                u64::try_from(bytes.len())
                    .expect("field length")
                    .to_le_bytes(),
            );
            self.evidence.update(bytes);
        };
        field(origin.as_bytes());
        if let Some(listing) = listing {
            field(listing.id().registry());
            field(listing.id().code());
        }
    }

    fn bank(&mut self, name: (String, Key), (events, duration): Exposure) {
        let held = self.banked.entry(name.clone()).or_default();
        if let (Some(e), Some(d)) = (held.0.checked_add(events), held.1.checked_add(duration)) {
            *held = (e, d);
        } else {
            // No sum is stated past 2^64: the book's history is withdrawn.
            self.banked.remove(&name);
        }
    }

    /// The feed skipped changes within one run. Bank what each window
    /// observed and restart its coverage at its socket's next publication.
    fn gap(&mut self) {
        let mut closed = Vec::new();
        for (origin, books) in &mut self.books {
            closed.extend(books.exposures(origin));
            for entries in books.registries.values_mut() {
                for window in entries.values_mut() {
                    window.reread = true;
                    window.events = 0;
                }
            }
            for socket in books.sockets.values_mut() {
                socket.resumed = None;
            }
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        self.evidence.update(b"G");
    }

    /// A gap of unstated extent: the stream identifiers may name other
    /// sockets afterwards, and the next stated discontinuity binds the run.
    pub(super) fn interrupt(&mut self) {
        self.close_all();
        self.run = None;
        self.stated.clear();
    }

    /// Whether a listing's lifecycle statement differs from the last it made.
    fn lifecycle_changed(&mut self, origin: &str, target: &Agreement, kind: &view::LifecycleKind, detail: &str) -> bool {
        use view::encoding::Encoded;
        let mut tag = Vec::new();
        kind.encode(&mut tag);
        let key = (origin.to_owned(), view::scoped_key(target.id()));
        if self.stated.get(&key).is_some_and(|(stated, said)| *stated == tag && said == detail) {
            return false;
        }
        self.stated.insert(key, (tag, detail.to_owned()));
        true
    }

    /// The windows' stream identifiers name nothing after this. Bank what
    /// they observed and close them all.
    fn close_all(&mut self) {
        let mut closed = Vec::new();
        for (origin, books) in &self.books {
            closed.extend(books.exposures(origin));
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        self.books.clear();
        self.evidence.update(b"C");
    }

    /// What the change feed states it did not deliver. Nothing skipped keeps
    /// every window. A new run closes them; skipped changes within the run
    /// restart them. Says whether coverage was interrupted.
    pub(super) fn discontinuity(&mut self, run: u64, skipped: bool) -> bool {
        if self.run != Some(run) {
            self.close_all();
            self.run = Some(run);
            self.evidence.update(run.to_le_bytes());
            return true;
        }
        if skipped {
            self.gap();
        }
        skipped
    }

    /// A listing's end or lifecycle change: its history no longer describes it.
    fn retire(&mut self, origin: &str, listing: &Agreement) {
        let key = view::scoped_key(listing.id());
        let banked = self.banked.remove(&(origin.to_owned(), key.clone())).is_some();
        let Some(books) = self.books.get_mut(origin) else {
            if banked {
                self.identify(b'L', origin, Some(listing));
            }
            return;
        };
        if let Some(old) = books.remove(listing.id().registry(), listing.id().code()) {
            books.detach(old.stream, &key);
        } else if !banked {
            return;
        }
        self.identify(b'L', origin, Some(listing));
    }

    /// An origin's maintenance: no book's history describes it afterwards.
    fn retire_origin(&mut self, origin: &str) {
        let before = self.banked.len();
        self.banked.retain(|(o, _), _| o != origin);
        if self.books.remove(origin).is_some() || self.banked.len() != before {
            self.identify(b'O', origin, None);
        }
    }

    /// A socket closed: its books were observed through its last publication.
    fn retire_stream(&mut self, origin: &str, stream: u64) {
        let mut closed = Vec::new();
        if let Some(books) = self.books.get_mut(origin) {
            let Some(socket) = books.sockets.get(&stream) else {
                return;
            };
            for (registry, code) in &socket.members {
                let window = books.registries.get(registry).and_then(|e| e.get(code)).expect("selected book");
                debug_assert_eq!(window.stream, stream);
                let through = if socket.epoch == window.epoch { socket.through.max(window.last) } else { window.last };
                if let Some(exposure) = window.observed(Some(socket), through) {
                    closed.push(((origin.to_owned(), (registry.clone(), code.clone())), exposure));
                }
            }
            let socket = books.sockets.remove(&stream).expect("closing socket");
            for (registry, code) in socket.members {
                books.remove(&registry, &code).expect("selected book");
            }
        } else {
            return;
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        self.identify(b'S', origin, None);
        self.evidence.update(stream.to_le_bytes());
    }

    // Existing books update in place, without cloning the scoped key on every tick.
    pub(super) fn publish(&mut self, origin: &str, listing: &Agreement, epoch: u64, made: Made) {
        let books = match self.books.get_mut(origin) {
            Some(books) => books,
            None => self.books.entry(origin.to_owned()).or_default(),
        };
        let resumed = books
            .sockets
            .get(&made.stream_id)
            .filter(|s| s.epoch == epoch)
            .and_then(|s| s.resumed);
        let registry = listing.id().registry();
        let code = listing.id().code();
        let entries = match books.registries.get_mut(registry) {
            Some(entries) => entries,
            None => books.registries.entry(registry.to_owned()).or_default(),
        };
        let next = Window {
            stream: made.stream_id,
            epoch,
            start: made.monotonic_ns,
            last: made.monotonic_ns,
            receipt: made.receipt,
            events: 0,
            reread: false,
        };
        let prior = if let Some(old) = entries.get_mut(code) {
            let prior = old.stream;
            if old.stream == next.stream
                && old.epoch == next.epoch
                && old.last <= next.last
                && old.receipt <= next.receipt
            {
                if old.receipt == next.receipt {
                    return;
                }
                *old = if old.reread {
                    // Covered since its socket resumed; this change is the
                    // first counted in that span. On the resuming
                    // publication itself, coverage opens here.
                    match resumed.filter(|t| *t < next.last) {
                        Some(start) => Window { start, events: 1, ..next },
                        None => next,
                    }
                } else {
                    // Strictly increasing receipts bound the count by next.receipt.
                    Window {
                        start: old.start,
                        events: old.events + 1,
                        ..next
                    }
                };
            } else {
                *old = next;
            }
            Some(prior)
        } else {
            entries.insert(code.to_owned(), next);
            None
        };
        if prior != Some(next.stream) {
            let key = view::scoped_key(listing.id());
            if let Some(prior) = prior {
                books.detach(prior, &key);
            }
            books
                .sockets
                .entry(next.stream)
                .or_default()
                .members
                .insert(key);
        }
        let socket = books.sockets.get_mut(&next.stream).expect("selected book");
        if socket.epoch != epoch || socket.resumed.is_none() {
            socket.resumed = Some(next.last);
        }
        socket.epoch = epoch;
        socket.through = next.last;
        self.identify(b'B', origin, Some(listing));
        for n in [next.stream, epoch, next.receipt, next.last] {
            self.evidence.update(n.to_le_bytes());
        }
    }

    /// Count only a continuously observed span, pooled with the exposure the
    /// book showed before skipped changes. A direct read can be ahead of the
    /// ordered feed, but it cannot extend that feed's coverage.
    pub(super) fn span(&self, name: &(String, Key), books: &BookIndex) -> Option<(u64, u64)> {
        let origin = self.books.get(&name.0)?;
        let (registry, code) = &name.1;
        let window = origin.registries.get(registry)?.get(code)?;
        let socket = origin.sockets.get(&window.stream);
        let through = match books.clocks.continuity(name) {
            None if window.stream == 0 => window.last,
            Some((stream, epoch)) if (stream, epoch) == (window.stream, window.epoch) => {
                let socket = socket?;
                if socket.epoch != epoch {
                    return None;
                }
                socket.through.min(books.observed(name)?)
            }
            Some(_) | None => return None,
        };
        let current = window.observed(socket, through)?;
        self.banked.get(name).into_iter().try_fold(current, |(events, duration), (e, d)| {
            Some((events.checked_add(*e)?, duration.checked_add(*d)?))
        })
    }
}

impl Fills {
    /// Observe the ordered feed before its book writes are coalesced. Every
    /// stamped observation extends the print flow's observed coverage.
    pub fn market_change(&mut self, change: &Observed) {
        match change {
            Observed::Book {
                origin,
                listing,
                top,
                made,
                depth,
                ..
            } => {
                self.flow.start(made.monotonic_ns);
                // Closing the selected socket can restore an older ladder.
                // A closure is no observation from the restored socket.
                if top.held && depth.stream_id == made.stream_id {
                    self.activity.publish(origin, listing, top.epoch, *made);
                } else {
                    self.activity.retire(origin, listing);
                }
            }
            Observed::Origin { origin, made, .. } => {
                self.flow.start(made.monotonic_ns);
                self.activity.retire_origin(origin);
            }
            Observed::Ended {
                origin, listing, made,
            }
            | Observed::Lifecycle {
                origin, listing, made, ..
            } => {
                self.flow.start(made.monotonic_ns);
                self.activity.retire(origin, listing);
            }
            Observed::Discontinuity { run, from, to } => {
                if self.activity.discontinuity(*run, from < to) {
                    self.flow.gap();
                    self.open.clear();
                }
            }
            Observed::Print { made, .. } => self.flow.start(made.monotonic_ns),
            Observed::Series(tick) => self.flow.start(tick.made.monotonic_ns),
        }
    }

    /// In tape-order shadow mode books arrive in transitions instead of
    /// shared cells. Only an accepted update of the selected book counts.
    pub fn transition_books(&mut self, folded: &Folded, transition: &Transition) {
        self.flow.start(transition.stamp.monotonic_ns);
        for op in &transition.ops {
            if let Op::RetireSessionBooks = op {
                self.interrupt();
            }
            if let Op::RetireSubscription {
                origin,
                listing,
                stream_id,
                ..
            } = op
            {
                let selected = self
                    .activity
                    .books
                    .get(origin)
                    .and_then(|books| books.registries.get(listing.id().registry()))
                    .and_then(|registry| registry.get(listing.id().code()));
                if selected.is_some_and(|window| window.stream == *stream_id) {
                    self.activity.retire(origin, listing);
                }
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                self.activity.retire_stream(origin, *stream_id);
            }
            let Some(event) = op.event() else { continue };
            if let Event::Maintenance { origin, .. } = event {
                self.activity.retire_origin(origin);
            }
            if let Event::LifecycleSignal { origin, target, kind, detail, .. } = event {
                if self.activity.lifecycle_changed(origin, target, kind, detail) {
                    self.activity.retire(origin, target);
                }
            }
            if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                let selected = folded.market.cell_of(origin, listing).and_then(|cell| {
                    match (&cell.book, &cell.top) {
                        (Some(book), _) => Some((book.stream_id, book.epoch, book.cut)),
                        (None, Some(top)) => Some((top.stream_id, top.epoch, top.cut)),
                        (None, None) => None,
                    }
                });
                let Some((stream_id, epoch, receipt)) = selected else {
                    self.activity.retire(origin, listing);
                    continue;
                };
                if receipt == transition.cut {
                    self.activity.publish(
                        origin,
                        listing,
                        epoch,
                        Made {
                            stream_id,
                            receipt,
                            monotonic_ns: transition.stamp.monotonic_ns,
                            wall_ns: transition.stamp.wall_ns,
                        },
                    );
                }
            }
        }
    }
}
