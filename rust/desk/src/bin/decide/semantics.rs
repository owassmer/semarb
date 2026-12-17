//! Pricing subscribes to the catalog. Only offline reconstruction interprets
//! the receipt stream. A socket reply is provisional until its exact prefix
//! matches the independently applied evidence, including sparse tails.
//!
//! A valuation prices from the publication it holds ([`Held`]) and never waits for a newer
//! one: every claim a change of meaning taken after the held publication can move is withheld
//! from it by name ([`reading::semantic::depends`]), and every other claim publishes the same at
//! the valuation's cut. A newer publication is asked for in the background and, once paired
//! with the evidence, replaces the held one.

use desk::catalog::{read_frame, write_frame, Documents};
use reading::semantic::{
    depends::{self, Index, Key},
    egraph::{ClaimKey, ClauseId, LoweredJointRelation},
    live::{DecisionCensus, SystemOne},
    observed::TickKey,
    publication::Publication,
    wire::Subscriber,
};
use std::collections::{BTreeMap, BTreeSet};
use std::{
    collections::VecDeque,
    os::unix::net::UnixStream,
    path::Path,
    sync::mpsc::{self, Receiver, SyncSender, TryRecvError},
    time::Duration,
};
use view::{
    custody::{catalog_forms, CatalogReply, CatalogRequest, SemanticCursor},
    encoding::{decode_all, Encoded, Forms},
};

/// One change of meaning a receipt carried, by what it can move.
pub(super) enum Change {
    /// The keys its events name ([`depends::keys_of`]).
    Keys(Vec<Key>),
    /// A publisher tick: what it moves is read against the watch of the publication held
    /// ([`depends::tick_keys`]).
    Tick(TickKey),
}

/// The changes of meaning taken after a cut, each by the cut after its receipt.
pub(super) type Changes = VecDeque<(u64, Change)>;

impl Change {
    /// Whether it can move anything the publication whose watch is `watch` states.
    pub(super) fn moves(&self, watch: &reading::semantic::observed::TickWatch) -> bool {
        match self {
            Change::Keys(keys) => !keys.is_empty(),
            Change::Tick(tick) => watch.matters(tick),
        }
    }
}

/// The publication a valuation prices from: the verified publication through `next`, its
/// census, and its rows less every claim a change of meaning taken after `next` can move, each
/// withheld by name. Live and replay hold the same rows for the same publication and changes.
pub(super) struct Held {
    next: u64,
    census: DecisionCensus,
    index: Index,
    mirror: Publication,
    withheld: BTreeSet<ClauseId>,
    claims: BTreeSet<ClaimKey>,
    /// Every change through this cut is withheld.
    applied: u64,
    revision: u64,
}

fn keys_after<'a>(census: &DecisionCensus, changes: impl Iterator<Item = &'a (u64, Change)>) -> Vec<Key> {
    let mut keys = Vec::new();
    for (_, change) in changes {
        match change {
            Change::Keys(named) => keys.extend(named.iter().cloned()),
            Change::Tick(tick) => depends::tick_keys(&census.watch, tick, &mut keys),
        }
    }
    keys
}

impl Held {
    /// Hold `base`, verified through `next`, withholding what every change after it can move.
    pub(super) fn new(base: &Publication, next: u64, census: DecisionCensus, changes: &Changes) -> Result<Held, String> {
        let index = Index::of(base.snapshot());
        let after = changes.iter().filter(|(cut, _)| *cut > next);
        let (claims, withheld) = index.moved(&keys_after(&census, after));
        let applied = changes.back().map(|(cut, _)| *cut).filter(|cut| *cut > next).into_iter().fold(next, u64::max);
        let mirror = Publication::attach(1, 1, depends::without(base.snapshot(), &withheld))?;
        Ok(Held { next, census, index, mirror, withheld, claims, applied, revision: 1 })
    }

    /// Hold `base` instead, verified through `next`: the publication this one's base became by
    /// replacing `changed` (every clause, where none is named).
    pub(super) fn rebase(
        &mut self,
        base: &Publication,
        changed: Option<BTreeSet<ClauseId>>,
        next: u64,
        census: DecisionCensus,
        changes: &Changes,
    ) -> Result<(), String> {
        let Some(mut scope) = changed else {
            *self = Held::new(base, next, census, changes)?;
            return Ok(());
        };
        let index = Index::of(base.snapshot());
        let after = changes.iter().filter(|(cut, _)| *cut > next);
        let (claims, withheld) = index.moved(&keys_after(&census, after));
        scope.extend(self.withheld.iter().cloned());
        scope.extend(withheld.iter().cloned());
        if !scope.is_empty() {
            let replaced = depends::without(&base.project(&scope), &withheld);
            let to = self.revision.checked_add(1).ok_or("held revision overflow")?;
            if let Err(why) = self.mirror.advance(self.revision, to, to, &scope, replaced) {
                // A mirror that cannot take the change exactly is built again whole.
                eprintln!("decide: held publication rebuilt whole: {why}");
                *self = Held::new(base, next, census, changes)?;
                return Ok(());
            }
            self.revision = to;
        }
        self.applied = changes.back().map(|(cut, _)| *cut).filter(|cut| *cut > next).into_iter().fold(next, u64::max);
        self.next = next;
        self.census = census;
        self.index = index;
        self.withheld = withheld;
        self.claims = claims;
        Ok(())
    }

    /// Withhold what every change taken since the last call can move.
    pub(super) fn withhold(&mut self, changes: &Changes) -> Result<(), String> {
        let from = self.applied.max(self.next);
        let fresh = changes.iter().filter(|(cut, _)| *cut > from);
        let keys = keys_after(&self.census, fresh);
        if let Some(&(last, _)) = changes.back() {
            self.applied = self.applied.max(last);
        }
        if keys.is_empty() {
            return Ok(());
        }
        let (claims, clauses) = self.index.moved(&keys);
        let more: BTreeSet<ClauseId> = clauses.difference(&self.withheld).cloned().collect();
        self.claims.extend(claims);
        if more.is_empty() {
            return Ok(());
        }
        let to = self.revision.checked_add(1).ok_or("held revision overflow")?;
        self.mirror.advance(self.revision, to, to, &more, LoweredJointRelation::default())?;
        self.revision = to;
        self.withheld.extend(more);
        Ok(())
    }

    /// The receipt the held publication is next to take.
    pub(super) fn next(&self) -> u64 {
        self.next
    }

    /// The watch of the held publication's search ([`reading::semantic::observed::TickWatch`]).
    pub(super) fn watch(&self) -> &reading::semantic::observed::TickWatch {
        &self.census.watch
    }

    /// Every claim of the held publication withheld.
    #[cfg(test)]
    pub(super) fn withheld_set(&self) -> &BTreeSet<ClaimKey> {
        &self.claims
    }

    /// How many claims of the held publication are withheld.
    pub(super) fn withheld_claims(&self) -> usize {
        self.claims.len()
    }
}

pub(super) enum Meaning {
    Reconstruct {
        reader: Box<SystemOne>,
        projection: Option<Box<Publication>>,
        /// Unpinned, a valuation prices from the reader's own publication at its cut.
        held: Option<Box<Held>>,
        /// Replay: the reader's publication at each receipt a recorded valuation priced from,
        /// and the one the next valuation reads.
        pinned: BTreeMap<u64, Box<Held>>,
        selected: Option<u64>,
    },
    Catalog(Box<Subscription>),
}

impl Meaning {
    /// A valuation never holds its ledger cut for a reply. A reply ahead of the
    /// fold is paired once the fold reaches its frontier.
    pub(super) fn valuation_limit(&self, cut: u64, published: u64) -> u64 {
        let Self::Catalog(subscription) = self else { return published };
        match &subscription.stage {
            Stage::Pairing(root) => published.min(cut.max(root.cursor().next)),
            Stage::Detached | Stage::Receiving | Stage::Verified(_) => published,
        }
    }

    pub(super) fn reconstruct(documents: &Documents, bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Ok(Self::Reconstruct {
            reader: Box::new(documents.reader(bodies)?),
            projection: None,
            held: None,
            pinned: BTreeMap::new(),
            selected: None,
        })
    }

    /// Replay: hold the reader's publication at `next`, a receipt a recorded valuation priced
    /// from.
    pub(super) fn pin(&mut self, next: u64, changes: &Changes) -> Result<(), String> {
        let Self::Reconstruct { reader, projection, pinned, .. } = self else {
            return Err("only replay pins a publication".into());
        };
        let publication = match projection {
            Some(publication) => {
                publication.update(reader)?;
                publication
            }
            None => projection.insert(Box::new(Publication::start(reader)?)),
        };
        let held = Held::new(publication, next, reader.decision_census().clone(), changes)?;
        pinned.insert(next, Box::new(held));
        Ok(())
    }

    /// Replay: the next valuation prices from the publication pinned at `next`.
    pub(super) fn select(&mut self, next: u64) -> Result<(), String> {
        let Self::Reconstruct { pinned, selected, .. } = self else {
            return Err("only replay selects a pinned publication".into());
        };
        if !pinned.contains_key(&next) {
            return Err(format!("no publication pinned at {next}"));
        }
        *selected = Some(next);
        Ok(())
    }

    /// Replay: let go of every pinned publication no valuation reads after `through`
    /// (`last_use` names each one's last), and say the oldest still held.
    pub(super) fn release(&mut self, through: u64, last_use: &BTreeMap<u64, u64>) -> Option<u64> {
        let Self::Reconstruct { pinned, .. } = self else { return None };
        pinned.retain(|next, _| last_use.get(next).is_some_and(|at| *at > through));
        pinned.keys().next().copied()
    }

    /// The publication a valuation at `cut` prices from, less what `changes` after it can move:
    /// its rows, its census, the receipt it is next to take and how many claims it withholds.
    pub(super) fn priced(&mut self, cut: u64, changes: &Changes) -> Result<(&Publication, &DecisionCensus, u64, usize), String> {
        let held = match self {
            Self::Reconstruct { pinned, selected: Some(next), .. } => pinned.get_mut(next)
                .map(Box::as_mut)
                .ok_or("the publication a recorded valuation priced from is not pinned")?,
            Self::Reconstruct { reader, projection, held, selected: None, .. } => {
                let publication = match projection {
                    Some(publication) => {
                        publication.update(reader)?;
                        publication
                    }
                    None => projection.insert(Box::new(Publication::start(reader)?)),
                };
                let fresh = Held::new(publication, cut, reader.decision_census().clone(), changes)?;
                held.insert(Box::new(fresh))
            }
            Self::Catalog(subscription) => subscription.held.as_deref_mut()
                .ok_or("no verified semantic publication for this evidence")?,
        };
        held.withhold(changes)?;
        let withheld = held.withheld_claims();
        Ok((&held.mirror, &held.census, held.next, withheld))
    }

    pub(super) fn document_pin(&self) -> Option<[u8; 32]> {
        match self {
            Self::Reconstruct { reader, .. } => reader.document_pin(),
            Self::Catalog(subscription) => subscription.document_pin,
        }
    }

    /// The attachment belongs to the very edition selected for this
    /// subscription. Never reopen a manifest between these two operations.
    pub(super) fn catalog_epoch(&self) -> Result<[u8; 32], String> {
        match self {
            Self::Catalog(subscription) => Ok(subscription.epoch),
            Self::Reconstruct { .. } => Err("live attachment requires a catalog subscription".into()),
        }
    }

    pub(super) fn subscribe(tape: &Path) -> Result<Self, String> {
        Ok(Self::Catalog(Box::new(Subscription::open(tape)?)))
    }
}

type Snapshot = Box<Subscriber>;

enum Stage {
    Detached,
    Receiving,
    Pairing(Snapshot),
    Verified(Snapshot),
}

pub(super) struct Subscription {
    epoch: [u8; 32],
    document_pin: Option<[u8; 32]>,
    request: SyncSender<(u64, Option<Snapshot>)>,
    response: Receiver<Snapshot>,
    stage: Stage,
    // The latest witness plus the suffix needed by the one in-flight
    // publication. Release that suffix as soon as its prefix is verified.
    links: VecDeque<(u64, [u8; 32])>,
    // Nonzero while an in-flight request predates a jump: any reply whose cursor
    // precedes this floor is superseded and discarded rather than paired.
    stale_before: u64,
    /// The publication valuations price from while a newer one is asked for.
    pub(super) held: Option<Box<Held>>,
}

// The most chain witnesses one request in flight keeps. A reply older than the oldest kept is
// superseded and asked for again from a later receipt.
// classified(measured_machine): about five minutes of joined ledger steps at the ~29k/s measured on probe-2 (tape 20261217T051931Z), 40 bytes each
const MOST_WITNESSES: usize = 8 << 20;

impl Subscription {
    fn open(tape: &Path) -> Result<Self, String> {
        let documents = Documents::at(tape)?;
        let epoch = documents.epoch(tape)?;
        let path = tape.join("catalog");
        let (request, work) = mpsc::sync_channel::<(u64, Option<Snapshot>)>(1);
        let (result, response) = mpsc::sync_channel(1);
        std::thread::Builder::new()
            .name("semantic-reader".into())
            .spawn(move || {
                let mut stream = None;
                while let Ok((mut at_least, mut prior)) = work.recv() {
                    let mut retry = Duration::from_millis(1);
                    loop {
                        let candidate = receive(&path, &mut stream, epoch, at_least, &mut prior);
                        match candidate {
                            Ok(next) => {
                                if result.send(next).is_err() {
                                    return;
                                }
                                break;
                            }
                            Err(why) => {
                                // Transport failure preserves the verified parent.
                                // A new publisher can explicitly reject its generation.
                                stream = None;
                                eprintln!("decide: catalog reattachment: {why}");
                                match work.recv_timeout(retry) {
                                    Err(mpsc::RecvTimeoutError::Disconnected) => return,
                                    Err(mpsc::RecvTimeoutError::Timeout) => {}
                                    Ok(newer) => (at_least, prior) = newer,
                                }
                                retry = (retry * 2).min(Duration::from_secs(1));
                            }
                        }
                    }
                }
            })
            .map_err(|e| format!("start semantic reader: {e}"))?;
        Ok(Self {
            epoch,
            document_pin: documents.digest(),
            request,
            response,
            stage: Stage::Detached,
            links: VecDeque::new(),
            stale_before: 0,
            held: None,
        })
    }

    pub(super) fn observe(&mut self, next: u64, chain: [u8; 32]) {
        if matches!(self.stage, Stage::Detached | Stage::Verified(_)) {
            self.links.clear();
        }
        self.links.push_back((next, chain));
        if self.links.len() > MOST_WITNESSES {
            // The fold ran far past the request in flight: keep the newer half, and let a reply
            // older than what is kept be superseded rather than paired.
            let drop = self.links.len() - (MOST_WITNESSES >> 1);
            self.links.drain(..drop);
            if let Some(&(first, _)) = self.links.front() {
                self.stale_before = self.stale_before.max(first);
            }
        }
    }

    /// Replace the witness table after `decide` jumps across unfollowed receipts. Any in-flight
    /// or awaiting reply predating the new opened prefix is superseded instead of paired against
    /// a discontinuous pre-jump link.
    pub(super) fn jumped(&mut self, links: &[(u64, [u8; 32])], to: u64, chain: [u8; 32]) {
        self.links.clear();
        self.links.extend(links.iter().copied());
        if self.links.back().is_none_or(|&(next, _)| next < to) {
            self.links.push_back((to, chain));
        }
        let first = match self.links.front() {
            Some(&(next, _)) => next,
            None => to,
        };
        match &self.stage {
            Stage::Receiving => {
                self.stale_before = self.stale_before.max(first);
            }
            Stage::Pairing(root) if root.cursor().next < first => {
                self.stage = Stage::Detached;
                self.stale_before = 0;
            }
            Stage::Pairing(_) | Stage::Detached | Stage::Verified(_) => {
                self.stale_before = 0;
            }
        }
    }

    fn retain_latest(&mut self) {
        if self.links.len() > 1 {
            let latest = self.links.pop_back();
            self.links = latest.into_iter().collect();
        }
    }

    /// Take a reply that arrived, and pair it with the evidence once the fold covers its
    /// frontier. True where this call verified a publication through `floor` or later: one a
    /// valuation can price from.
    pub(super) fn poll(&mut self, covered: u64, floor: u64) -> Result<bool, String> {
        if matches!(self.stage, Stage::Receiving) {
            match self.response.try_recv() {
                Ok(snapshot) => self.stage = Stage::Pairing(snapshot),
                Err(TryRecvError::Empty) => return Ok(false),
                Err(TryRecvError::Disconnected) => return Err("semantic reader stopped".into()),
            }
        }
        if let Stage::Pairing(root) = &self.stage {
            if root.cursor().next > covered {
                return Ok(false);
            }
        }
        match std::mem::replace(&mut self.stage, Stage::Detached) {
            Stage::Pairing(root) if root.cursor().next < self.stale_before => {
                // Superseded by a jump, or by witnesses dropped while it was in flight.
                self.stale_before = 0;
                Ok(false)
            }
            Stage::Pairing(root) => {
                self.stale_before = 0;
                if !self.pair(root.cursor())? {
                    return Err("catalog prefix predates requested witness".into());
                }
                self.retain_latest();
                let fresh = root.cursor().next >= floor;
                self.stage = Stage::Verified(root);
                Ok(fresh)
            }
            stage @ (Stage::Detached | Stage::Receiving | Stage::Verified(_)) => {
                self.stage = stage;
                Ok(false)
            }
        }
    }

    /// Whether no request is in flight or waiting to be paired.
    pub(super) fn idle(&self) -> bool {
        matches!(self.stage, Stage::Detached | Stage::Verified(_))
    }

    /// The verified publication, for the holder to take before it continues a request, and
    /// what the holder holds.
    pub(super) fn verified_mut(&mut self) -> Option<(&mut Subscriber, &mut Option<Box<Held>>)> {
        match &mut self.stage {
            Stage::Verified(root) => Some((root, &mut self.held)),
            Stage::Detached | Stage::Receiving | Stage::Pairing(_) => None,
        }
    }

    /// Ask for a publication through at least `at_least`, continuing from the verified one.
    /// A reply covers at least `at_least`, so only the last witness at or before it, and every
    /// one after, can pair it.
    pub(super) fn request(&mut self, at_least: u64) -> Result<(), String> {
        let prior = match std::mem::replace(&mut self.stage, Stage::Detached) {
            Stage::Verified(root) => Some(root),
            Stage::Detached => None,
            stage @ (Stage::Receiving | Stage::Pairing(_)) => {
                self.stage = stage;
                return Err("concurrent semantic requests".into());
            }
        };
        let before = self.links.partition_point(|(next, _)| *next <= at_least);
        if let Some(keep) = before.checked_sub(1) {
            self.links.drain(..keep);
        }
        let oldest = self.links.front().ok_or("missing catalog chain witness")?.0;
        let at_least = at_least.max(oldest);
        self.request.try_send((at_least, prior)).map_err(|_| "semantic reader unavailable")?;
        self.stage = Stage::Receiving;
        Ok(())
    }

    fn pair(&self, cursor: SemanticCursor) -> Result<bool, String> {
        // Steps are sparse. All receipt positions after one step and before
        // the next carry the chain of the earlier step.
        let end = self.links.partition_point(|(next, _)| *next <= cursor.next);
        if end == 0 {
            return Ok(false);
        }
        if self.links[end - 1].1 != cursor.chain {
            return Err(format!("catalog disagrees with receipt chain at {}", cursor.next));
        }
        Ok(true)
    }
}

fn frame<T: Encoded>(stream: &mut UnixStream) -> Result<T, String> {
    let bytes = read_frame(stream).map_err(|e| e.to_string())?.ok_or("catalog disconnected")?;
    decode_all(&bytes).map_err(|e| format!("catalog frame: {e:?}"))
}

fn receive(
    path: &Path,
    connection: &mut Option<UnixStream>,
    epoch: [u8; 32],
    at_least: u64,
    prior: &mut Option<Snapshot>,
) -> Result<Snapshot, String> {
    let stream = match connection {
        Some(stream) => stream,
        None => {
            let mut stream = UnixStream::connect(path).map_err(|e| e.to_string())?;
            // classified(measured_machine): detect a wedged local publisher
            let timeout = Some(Duration::from_secs(30));
            stream.set_read_timeout(timeout).map_err(|e| e.to_string())?;
            stream.set_write_timeout(timeout).map_err(|e| e.to_string())?;
            if frame::<Forms>(&mut stream)? != catalog_forms() {
                return Err("catalog forms disagree".into());
            }
            // The dedicated reader can be parked on a future prefix during
            // cold recovery. A live publisher answers once it reaches that
            // bound. Losing the socket still interrupts the read immediately.
            stream.set_read_timeout(None).map_err(|e| e.to_string())?;
            connection.insert(stream)
        }
    };
    let request = match prior.as_ref() {
        None => CatalogRequest::Factors { claims: Vec::new(), at_least },
        Some(root) => CatalogRequest::FactorsSince { from: root.cursor(), at_least },
    };
    let mut encoded = Vec::new();
    request.encode(&mut encoded);
    write_frame(stream, &encoded).map_err(|e| e.to_string())?;
    let reply = frame::<CatalogReply>(stream)?;
    match (prior.take(), &reply) {
        (_, CatalogReply::Lowered { cursor, .. } | CatalogReply::Changes { to: cursor, .. })
            if cursor.next < request.at_least() =>
        {
            Err("catalog reply short of requested coverage".into())
        }
        (None, CatalogReply::Lowered { cursor, .. }) => {
            Subscriber::attach(&reply, epoch, cursor.next, cursor.chain).map(Box::new)
        }
        (Some(mut root), CatalogReply::Changes { to, .. }) => {
            root.advance(&reply, to.next, to.chain)?;
            Ok(root)
        }
        (_, CatalogReply::Unknown { why, .. }) => Err(why.clone()),
        _ => Err("unexpected catalog reply for semantic request".into()),
    }
}

/// Each row's bytes, sorted: a relation as a set of rows, whatever order its holder keeps.
#[cfg(test)]
fn canonical(relation: &LoweredJointRelation) -> Vec<Vec<Vec<u8>>> {
    fn rows<T: Encoded>(items: &[T]) -> Vec<Vec<u8>> {
        let mut out: Vec<Vec<u8>> = items.iter().map(|item| {
            let mut bytes = Vec::new();
            item.encode(&mut bytes);
            bytes
        }).collect();
        out.sort();
        out
    }
    let mut classes = Vec::new();
    relation.coordinate_classes.encode(&mut classes);
    vec![
        vec![classes], rows(&relation.claims), rows(&relation.factors), rows(&relation.credal_factors),
        rows(&relation.walls), rows(&relation.credal_walls), rows(&relation.normative_programs),
        rows(&relation.unlowered),
    ]
}

/// Each claim's rows, sorted bytes, with the agreement counts of inferred authorities left out:
/// a held publication states those as it counted them ([`Held`]).
#[cfg(test)]
fn rows_by_claim(relation: &LoweredJointRelation) -> BTreeMap<ClaimKey, Vec<Vec<u8>>> {
    use reading::semantic::egraph::WallAuthority;
    let mut out: BTreeMap<ClaimKey, Vec<Vec<u8>>> = BTreeMap::new();
    for row in &relation.claims {
        let mut row = row.clone();
        if let Some(WallAuthority::Inferred { pairs, disagreements, .. }) = &mut row.basis {
            (*pairs, *disagreements) = (0, 0);
        }
        let mut bytes = Vec::new();
        row.encode(&mut bytes);
        out.entry(row.claim.clone()).or_default().push(bytes);
    }
    for rows in out.values_mut() {
        rows.sort();
    }
    out
}

/// The ordinary consumer must reject an authentic old projection, issue a
/// continuation from it and use the paired result for the recorded decision.
#[cfg(test)]
pub(super) fn verify_recorded_catalog(
    tape: &Path,
    ring: &Path,
    tally: &mut super::Tally,
) -> Result<(), String> {
    use desk::catalog::Book;
    use intake::bus::{Followed, Follower, Replica};
    use std::os::unix::net::UnixListener;
    use std::time::Instant;

    let socket = UnixListener::bind(tape.join("catalog")).map_err(|e| e.to_string())?;
    let blobs = tape::store::TapeReader::open(tape).map_err(|e| e.to_string())?.blob_store();
    let catalog = intake::ops::plane_ring(ring, intake::Plane::Catalog);
    let mut prefix = Follower::attach(&catalog, Replica::new_for(Some(intake::Plane::Catalog), Some(blobs.clone()))).map_err(|e| e.to_string())?;
    let mut book = Book::open(tape, desk::tape_bodies(blobs))?;
    let final_cut = tally.cut;
    assert!(tally.semantic_next > 1);
    let Meaning::Catalog(subscription) = &mut tally.meaning else {
        return Err("expected a live subscription".into());
    };
    let latest = *subscription.links.back().ok_or("missing final witness")?;
    let Followed::Step(first) = prefix.poll().map_err(|e| format!("{e:?}"))? else {
        return Err("missing first catalog fixture receipt".into());
    };
    book.one.apply_transition(prefix.view(), &first.outcome.events)?;
    // Holding nothing, ask at the opening receipt. The rest of the recorded evidence overtakes
    // the reply while it is in flight, and the fold never waits for it.
    subscription.observe(1, first.chain);
    assert!(subscription.held.is_none());
    assert!(!tally.semantics_ready(1)?);
    let Meaning::Catalog(subscription) = &mut tally.meaning else {
        return Err("expected a live subscription".into());
    };
    assert!(matches!(subscription.stage, Stage::Receiving));
    subscription.observe(latest.0, latest.1);
    assert_eq!(tally.meaning.valuation_limit(1, final_cut), final_cut);
    let (mut stream, _) = socket.accept().map_err(|e| e.to_string())?;
    stream.set_read_timeout(Some(Duration::from_secs(10))).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    catalog_forms().encode(&mut bytes);
    write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;
    let mut opening = None;
    let mut withheld_at_opening = None;
    for through in [1, final_cut] {
        let request = frame::<CatalogRequest>(&mut stream)?;
        assert_eq!(request.at_least(), through);
        assert_eq!(matches!(request, CatalogRequest::FactorsSince { .. }), through == final_cut);
        while prefix.covered() < through {
            match prefix.poll().map_err(|e| format!("{e:?}"))? {
                Followed::Step(applied) => book.one.apply_transition(prefix.view(), &applied.outcome.events)?,
                Followed::Level if prefix.covered() >= through => break,
                Followed::Level | Followed::Gap { .. } => return Err("missing catalog fixture receipt".into()),
            }
        }
        let reply = book.prepare(&request, through, prefix.chain().ok_or("catalog chain")?)?();
        if through == 1 {
            opening = Some(book.one.lowered()?);
        }
        bytes.clear();
        reply.encode(&mut bytes);
        write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;
        let until = Instant::now() + Duration::from_secs(10);
        loop {
            // Until the reply is paired, a valuation prices from what it held before: nothing
            // at the opening, the opening publication after it.
            assert_eq!(tally.semantics_ready(through - 1)?, through == final_cut);
            let Meaning::Catalog(subscription) = &mut tally.meaning else {
                return Err("expected a live subscription".into());
            };
            if !matches!(subscription.stage, Stage::Receiving) {
                break;
            }
            assert!(Instant::now() < until, "subscriber failed to decode the recorded reply");
            std::thread::yield_now();
        }
        let Meaning::Catalog(subscription) = &mut tally.meaning else {
            return Err("expected a live subscription".into());
        };
        let Stage::Pairing(candidate) = &subscription.stage else {
            return Err("catalog reply exposed before its prefix".into());
        };
        let mut forged = candidate.cursor();
        forged.chain[0] ^= 1;
        assert!(subscription.pair(forged).is_err());
        if through == 1 {
            let cursor = candidate.cursor();
            let witnesses = subscription.links.clone();
            // A long decode must never dislodge its recorded anchor.
            for offset in 1..=65_537 {
                subscription.observe(final_cut + offset, latest.1);
            }
            assert!(subscription.pair(cursor)?);
            assert!(subscription.pair(forged).is_err());
            subscription.links = witnesses;
        }
        // New arrivals never move an outstanding pairing past its reply.
        let bound = tally.meaning.valuation_limit(1, final_cut + 1);
        assert_eq!(bound, through);
        // Poll to establish the last missing receipt. Once established,
        // leave a later overrun for the next decision even if the reply
        // arrived while the ring was being overwritten.
        assert!(super::needs_ledger_poll(bound, final_cut + 1, through - 1));
        assert!(!super::needs_ledger_poll(bound, final_cut + 1, through));
        assert!(super::needs_ledger_poll(bound, through, through));
        assert!(tally.semantics_ready(final_cut)?);
        let (meaning, changes) = (&mut tally.meaning, &tally.changes);
        let (held, _, next, _) = meaning.priced(final_cut, changes)?;
        assert_eq!(next, through);
        let priced: BTreeSet<ClaimKey> = held.snapshot().claims.iter().map(|row| row.claim.clone()).collect();
        if through == 1 {
            let Meaning::Catalog(subscription) = &tally.meaning else {
                return Err("expected a live subscription".into());
            };
            let set = subscription.held.as_ref().ok_or("nothing held")?.withheld_set().clone();
            assert!(priced.is_disjoint(&set));
            withheld_at_opening = Some(set);
        }
    }
    // The opening publication less what every later change can move: every claim the recording
    // restates after the opening is withheld, and every other one publishes at the final cut
    // exactly what it published at the opening.
    let withheld = withheld_at_opening.ok_or("nothing held at the opening")?;
    let before = rows_by_claim(opening.as_ref().ok_or("no opening lowering")?);
    let after = rows_by_claim(&book.one.lowered()?);
    for (claim, rows) in &before {
        assert!(withheld.contains(claim) || after.get(claim) == Some(rows),
            "{claim:?} moved after the opening and was not withheld");
    }
    let (meaning, changes) = (&mut tally.meaning, &tally.changes);
    let (projection, census, next, withheld) = meaning.priced(final_cut, changes)?;
    assert_eq!((next, withheld), (final_cut, 0));
    assert!(census == book.one.decision_census());
    assert!(canonical(projection.snapshot()) == canonical(&book.one.lowered()?));
    assert!(tally.semantics_ready(final_cut)?);
    assert_eq!(tally.meaning.valuation_limit(final_cut, final_cut + 1), final_cut + 1);
    // Challenge the authenticated reply with the same sparse coverage
    // but only the opening clock witnessed. A private crossing cannot be
    // discharged by further custody activity, or by the old reply.
    let heads = tally.heads.ok_or("missing split fixture heads")?;
    let required = tally.semantic_next;
    let mut tail = heads;
    tail.catalog = intake::bus::join::Head { next: 1, chain: first.chain };
    tally.heads = Some(tail);
    assert!(!tally.semantics_ready(final_cut)?);
    assert!(tally.borrow_evidence(None).is_err());
    assert!(tally.evidence().is_err());
    tally.observe_heads(tail);
    assert_eq!(tally.semantic_next, required);
    assert!(!tally.semantics_ready(final_cut)?);
    tally.observe_heads(heads);
    assert_eq!(tally.semantic_next, heads.catalog.next);
    assert!(tally.semantics_ready(final_cut)?);
    tally.semantic_next = required;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use reading::semantic::wire;

    fn snapshot_at(epoch: [u8; 32], next: u64, chain: [u8; 32]) -> Snapshot {
        let mut one = SystemOne::new("test").expect("empty system one");
        let lowered = one.lowered().expect("empty lowered relation");
        let form = wire::form();
        let census = wire::census_bytes(one.decision_census());
        let relation = wire::relation_bytes(&lowered);
        let cursor = SemanticCursor {
            epoch,
            next,
            chain,
            revision: 1,
            continuation: [0; 32],
        };
        let reply = CatalogReply::Lowered {
            cursor,
            complete: true,
            digest: wire::publication_digest(None, &cursor, true, &form, &census, &[], &relation),
            form,
            census,
            relation,
        };
        Box::new(Subscriber::attach(&reply, epoch, next, chain).expect("valid snapshot"))
    }

    #[test]
    fn jumped_subscription_discards_stale_pre_jump_reply_and_keeps_post_jump_checks_strict() {
        let epoch = [7; 32];
        let (req_tx, req_rx) = mpsc::sync_channel(2);
        let (res_tx, res_rx) = mpsc::sync_channel(2);
        let mut sub = Subscription {
            epoch,
            document_pin: None,
            request: req_tx,
            response: res_rx,
            stage: Stage::Detached,
            links: VecDeque::new(),
            stale_before: 0,
            held: None,
        };

        // 1. Before jump: observe 100 and start an in-flight catalog request at 100.
        assert!(!matches!(sub.stage, Stage::Receiving));
        sub.observe(100, [0x10; 32]);
        sub.request(100).expect("issue pre-jump request");
        assert!(matches!(sub.stage, Stage::Receiving));
        assert_eq!(req_rx.try_recv().expect("pre-jump request").0, 100);

        // 2. Jump directly across 100..1271 while the 100 request is still in flight.
        let post_links = [(1200, [0x20; 32]), (1271, [0x21; 32])];
        sub.jumped(&post_links, 1271, [0x21; 32]);

        // 3. Stale pre-jump reply at 251 (with its own historical chain) arrives: must NOT fail
        // with "catalog disagrees with receipt chain at 251", must discard and re-request at 1271.
        res_tx.send(snapshot_at(epoch, 251, [0x99; 32])).expect("deliver stale reply");
        assert!(!sub.poll(1271, 0).expect("discard stale pre-jump reply"));
        assert!(sub.idle());
        sub.request(1271).expect("ask again after the jump");
        let (at_least, prior) = req_rx.try_recv().expect("post-jump request");
        assert_eq!(at_least, 1271);
        assert!(prior.is_none(), "discarded pre-jump reply must not become a verified parent");

        // 4. Adversarial: a reply at 1271 with a forged chain MUST still fail closed.
        res_tx.send(snapshot_at(epoch, 1271, [0xFF; 32])).expect("deliver forged reply");
        let forged = sub.poll(1271, 0).expect_err("forged post-jump chain must fail");
        assert!(forged == "catalog disagrees with receipt chain at 1271", "unexpected: {forged}");

        // 5. Re-issue after resetting to Detached and deliver an authentic post-jump reply: succeeds.
        sub.request(1271).expect("re-issue after forged rejection");
        assert_eq!(req_rx.try_recv().expect("re-issued request").0, 1271);
        res_tx.send(snapshot_at(epoch, 1271, [0x21; 32])).expect("deliver valid post-jump reply");
        assert!(sub.poll(1271, 0).expect("authentic post-jump reply verifies"));
        assert!(!matches!(sub.stage, Stage::Receiving));

        // 6. Adversarial: without a jump (stale_before == 0), a reply predating links[0] fails closed.
        sub.stage = Stage::Pairing(snapshot_at(epoch, 1100, [0x15; 32]));
        let predates = sub.poll(1271, 0).expect_err("unexplained old prefix must fail");
        assert!(predates == "catalog prefix predates requested witness", "unexpected: {predates}");
    }
}
