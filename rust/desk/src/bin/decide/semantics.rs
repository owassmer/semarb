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
    sync::{
        mpsc::{self, Receiver, SyncSender, TryRecvError},
        Arc,
    },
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
    /// Revision handed to the previous priced cut so multiple intermediate `rebase()` / `withhold()`
    /// hops compose into one incremental `Delta` (`parent == Some(priced_rev)`) instead of forcing
    /// a full 200k-market `forecast_marginals` reset.
    priced_rev: Option<u64>,
    pending_changed_claims: BTreeSet<ClaimKey>,
    pending_reset: bool,
    last_priced_delta: Option<Arc<reading::semantic::publication::Delta>>,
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

fn next_revision(counter: &mut u64) -> Result<u64, String> {
    let next = counter.checked_add(1).ok_or("held revision overflow")?;
    *counter = next;
    Ok(next)
}

impl Held {
    /// Blank publication holding zero System One claims, used while waiting for a catalog reply
    /// covering the current floor so venue-enforced scopes price without blocking on catalog catch-up.
    pub(super) fn blank(revision: u64) -> Result<Held, String> {
        let mirror = Publication::attach(revision, revision, LoweredJointRelation::default())?;
        let index = Index::of(mirror.snapshot());
        Ok(Held {
            next: 0,
            census: DecisionCensus::default(),
            index,
            mirror,
            withheld: BTreeSet::new(),
            claims: BTreeSet::new(),
            applied: 0,
            revision,
            priced_rev: None,
            pending_changed_claims: BTreeSet::new(),
            pending_reset: true,
            last_priced_delta: None,
        })
    }

    /// Hold `base`, verified through `next`, withholding what every change after it can move.
    pub(super) fn new(
        base: &Publication,
        next: u64,
        census: DecisionCensus,
        changes: &Changes,
        revision: u64,
    ) -> Result<Held, String> {
        let index = Index::of(base.snapshot());
        let after = changes.iter().filter(|(cut, _)| *cut > next);
        let (claims, withheld) = index.moved(&keys_after(&census, after));
        let applied = changes.back().map(|(cut, _)| *cut).filter(|cut| *cut > next).into_iter().fold(next, u64::max);
        let mirror = if withheld.is_empty() {
            base.share_at(revision, revision)?
        } else {
            Publication::attach(revision, revision, depends::without(base.snapshot(), &withheld))?
        };
        Ok(Held {
            next,
            census,
            index,
            mirror,
            withheld,
            claims,
            applied,
            revision,
            priced_rev: None,
            pending_changed_claims: BTreeSet::new(),
            pending_reset: true,
            last_priced_delta: None,
        })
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
        rev_counter: &mut u64,
    ) -> Result<(), String> {
        let Some(mut scope) = changed else {
            let rev = next_revision(rev_counter)?;
            *self = Held::new(base, next, census, changes, rev)?;
            return Ok(());
        };
        let relation_changed = !scope.is_empty();
        if relation_changed {
            self.index = Index::of(base.snapshot());
        }
        let after = changes.iter().filter(|(cut, _)| *cut > next);
        let (claims, withheld) = self.index.moved(&keys_after(&census, after));
        let clean_share = self.withheld.is_empty() && withheld.is_empty();
        scope.extend(self.withheld.iter().cloned());
        scope.extend(withheld.iter().cloned());
        if !scope.is_empty() {
            let to = next_revision(rev_counter)?;
            if clean_share {
                let mut changed_claims = BTreeSet::new();
                self.mirror.claims_for_scope(&scope, &mut changed_claims);
                let lowered_claims = base.claims_for_scope(&scope, &mut changed_claims);
                self.mirror = base.share_rebased(to, self.revision, to, changed_claims, lowered_claims)?;
                self.revision = to;
            } else {
                let replaced = depends::without(&base.project(&scope), &withheld);
                if let Err(why) = self.mirror.advance(self.revision, to, to, &scope, replaced) {
                    // A mirror that cannot take the change exactly is built again whole.
                    eprintln!("decide: held publication rebuilt whole: {why}");
                    let rev = next_revision(rev_counter)?;
                    *self = Held::new(base, next, census, changes, rev)?;
                    return Ok(());
                }
                self.revision = to;
            }
            self.pending_changed_claims
                .extend(self.mirror.delta().changed_claims.iter().cloned());
        }
        self.applied = changes.back().map(|(cut, _)| *cut).filter(|cut| *cut > next).into_iter().fold(next, u64::max);
        self.next = next;
        self.census = census;
        self.withheld = withheld;
        self.claims = claims;
        Ok(())
    }

    /// Withhold what every change taken since the last call can move.
    pub(super) fn withhold(&mut self, changes: &Changes, rev_counter: &mut u64) -> Result<(), String> {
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
        let to = next_revision(rev_counter)?;
        self.mirror.advance(self.revision, to, to, &more, LoweredJointRelation::default())?;
        self.revision = to;
        self.withheld.extend(more);
        self.pending_changed_claims
            .extend(self.mirror.delta().changed_claims.iter().cloned());
        Ok(())
    }

    /// Materialize the composed incremental `Delta` since the previous priced cut so multi-hop
    /// `rebase()` + `withhold()` sequences preserve `parent == Some(last_priced_rev)`.
    pub(super) fn take_priced_delta(&mut self) -> &Arc<reading::semantic::publication::Delta> {
        let cur = self.mirror.delta();
        let delta = if !self.pending_reset {
            match self.priced_rev {
                Some(prev) if cur.revision == prev || cur.parent == Some(prev) => Arc::clone(cur),
                Some(prev) => {
                    let mut composed = (**cur).clone();
                    composed.parent = Some(prev);
                    composed.changed_claims = std::mem::take(&mut self.pending_changed_claims);
                    composed.lowered_claims = cur.lowered_claims;
                    Arc::new(composed)
                }
                None => Arc::clone(cur),
            }
        } else {
            Arc::clone(cur)
        };
        self.priced_rev = Some(cur.revision);
        self.pending_changed_claims.clear();
        self.pending_reset = false;
        self.last_priced_delta.insert(delta)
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

/// Identifies one semantic fold stream in replay: `(origin_cut, evict_ended)`.
pub(super) type ReaderKey = (u64, bool);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Selection {
    /// Offline shadow / unpinned test: price from the reader's own publication at the valuation cut.
    Live,
    /// Replay of a live decision priced while no catalog publication covered the floor (`null`).
    Blank,
    /// Replay of a live decision priced from the verified publication at `(origin_cut, evict_ended, next)`.
    Pinned(ReaderKey, u64),
}

pub(super) struct ReconstructReader {
    pub(super) reader: Box<SystemOne>,
    pub(super) projection: Option<Box<Publication>>,
}

pub(super) type PricedMeaning<'a> = (
    &'a Publication,
    &'a Arc<reading::semantic::publication::Delta>,
    &'a DecisionCensus,
    Option<u64>,
    usize,
);

pub(super) enum Meaning {
    Reconstruct {
        /// Active `SystemOne` readers keyed by `(origin_cut, evict_ended)` (`0` for cut-0 folds;
        /// `C > 0` for checkpoint-booted folds). Offline/shadow holds `(0, false)`; replay boots
        /// and retires each cited `(origin, evict_ended)` across the exact receipts that need it.
        readers: BTreeMap<ReaderKey, ReconstructReader>,
        document_pin: Option<[u8; 32]>,
        /// Unpinned, a valuation prices from the reader's own publication at its cut.
        held: Option<Box<Held>>,
        /// Blank publication used when replaying a decision recorded with `semantic_publication: null`.
        blank: Box<Held>,
        /// Replay: the reader's publication at each `(origin_cut, evict_ended, next)` a recorded
        /// valuation priced from, and the one the next valuation reads.
        pinned: BTreeMap<(ReaderKey, u64), Box<Held>>,
        selected: Selection,
        next_rev: u64,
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

    pub(super) fn from_reader(reader: SystemOne) -> Result<Self, String> {
        let blank = Box::new(Held::blank(1)?);
        let document_pin = reader.document_pin();
        let key = (reader.origin_cut(), reader.evict_ended());
        let mut readers = BTreeMap::new();
        readers.insert(key, ReconstructReader { reader: Box::new(reader), projection: None });
        Ok(Self::Reconstruct {
            readers,
            document_pin,
            held: None,
            blank,
            pinned: BTreeMap::new(),
            selected: Selection::Live,
            next_rev: 1,
        })
    }

    pub(super) fn reconstruct(documents: &Documents, bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Self::from_reader(documents.reader(bodies)?)
    }

    /// Replay reconstruction: open cut-0 readers only for the `evict_ended` modes actually cited
    /// with `semantic_origin == 0`, while preserving the tape's `document_pin` for count digests.
    pub(super) fn reconstruct_replay(
        documents: &Documents,
        bodies: reading::corpus::Bodies,
        cut0_modes: &[bool],
    ) -> Result<Self, String> {
        let blank = Box::new(Held::blank(1)?);
        let mut readers = BTreeMap::new();
        for &evict_ended in cut0_modes {
            let mut reader = documents.reader(bodies.clone())?;
            reader.set_evict_ended(evict_ended)?;
            readers.insert(
                (0, evict_ended),
                ReconstructReader {
                    reader: Box::new(reader),
                    projection: None,
                },
            );
        }
        Ok(Self::Reconstruct {
            readers,
            document_pin: documents.digest(),
            held: None,
            blank,
            pinned: BTreeMap::new(),
            selected: Selection::Live,
            next_rev: 1,
        })
    }

    /// Replay: boot a fresh post-witness `SystemOne` from the exact catalog-plane `view` at
    /// `(origin_cut, evict_ended)` (`origin_cut > 0`). Idempotent if already booted.
    pub(super) fn boot_origin(
        &mut self,
        origin_cut: u64,
        evict_ended: bool,
        view: &view::View,
        documents: &Documents,
        bodies: reading::corpus::Bodies,
    ) -> Result<(), String> {
        let Self::Reconstruct { readers, .. } = self else {
            return Err("only replay boots a semantic origin".into());
        };
        let key = (origin_cut, evict_ended);
        if readers.contains_key(&key) {
            return Ok(());
        }
        let mut reader = documents.reader(bodies)?;
        reader.set_evict_ended(evict_ended)?;
        reader.boot_from_view(view, origin_cut)?;
        readers.insert(key, ReconstructReader { reader: Box::new(reader), projection: None });
        Ok(())
    }

    /// Replay: retire any reader whose last cited publication cut has been pinned.
    pub(super) fn retire_origins(&mut self, through: u64, origin_last_pin: &BTreeMap<ReaderKey, u64>) {
        let Self::Reconstruct { readers, .. } = self else { return };
        readers.retain(|key, _| origin_last_pin.get(key).is_some_and(|&last| last > through));
    }

    /// Advance every active reconstruction reader whose `origin_cut` satisfies `filter`.
    pub(super) fn apply_transition<'a>(
        &mut self,
        view: &view::View,
        events: impl IntoIterator<Item = &'a view::Event>,
        only_origin_zero: Option<bool>,
    ) -> Result<(), String> {
        let Self::Reconstruct { readers, .. } = self else {
            return Ok(());
        };
        let matching = readers
            .keys()
            .filter(|&&(origin, _)| match only_origin_zero {
                None => true,
                Some(true) => origin == 0,
                Some(false) => origin > 0,
            })
            .count();
        if matching == 0 {
            return Ok(());
        }
        if matching == 1 {
            if let Some((_, entry)) = readers.iter_mut().find(|(&(origin, _), _)| match only_origin_zero {
                None => true,
                Some(true) => origin == 0,
                Some(false) => origin > 0,
            }) {
                entry.reader.apply_transition(view, events)?;
            }
            return Ok(());
        }
        let collected: Vec<&view::Event> = events.into_iter().collect();
        for (&(origin, _), entry) in readers.iter_mut() {
            let take = match only_origin_zero {
                None => true,
                Some(true) => origin == 0,
                Some(false) => origin > 0,
            };
            if take {
                entry.reader.apply_transition(view, collected.iter().copied())?;
            }
        }
        Ok(())
    }

    /// Replay: hold the reader's publication for `reader_key` at `next`, a receipt a recorded
    /// valuation priced from.
    pub(super) fn pin(&mut self, reader_key: ReaderKey, next: u64, changes: &Changes) -> Result<(), String> {
        let Self::Reconstruct { readers, pinned, next_rev, .. } = self else {
            return Err("only replay pins a publication".into());
        };
        let entry = readers
            .get_mut(&reader_key)
            .ok_or_else(|| format!("no semantic reader booted at {reader_key:?} for publication {next}"))?;
        let publication = match &mut entry.projection {
            Some(publication) => {
                publication.update(&mut entry.reader)?;
                publication
            }
            None => entry.projection.insert(Box::new(Publication::start(&mut entry.reader)?)),
        };
        let rev = next_revision(next_rev)?;
        let held = Held::new(publication, next, entry.reader.decision_census().clone(), changes, rev)?;
        pinned.insert((reader_key, next), Box::new(held));
        Ok(())
    }

    /// Replay: the next valuation prices from the publication pinned at `(reader_key, cut)`, or
    /// from the blank publication when `next` is `None`.
    pub(super) fn select(&mut self, next: Option<(ReaderKey, u64)>) -> Result<(), String> {
        let Self::Reconstruct { pinned, selected, blank, next_rev, .. } = self else {
            return Err("only replay selects a pinned publication".into());
        };
        match next {
            Some((reader_key, cut)) => {
                if !pinned.contains_key(&(reader_key, cut)) {
                    return Err(format!("no publication pinned at ({reader_key:?}, {cut})"));
                }
                *selected = Selection::Pinned(reader_key, cut);
            }
            None => {
                if *selected != Selection::Blank {
                    let rev = next_revision(next_rev)?;
                    **blank = Held::blank(rev)?;
                    *selected = Selection::Blank;
                }
            }
        }
        Ok(())
    }

    /// Replay: let go of every pinned publication no valuation reads after `through`
    /// (`last_use` names each one's last), and say the oldest still held.
    pub(super) fn release(&mut self, through: u64, last_use: &BTreeMap<(ReaderKey, u64), u64>) -> Option<u64> {
        let Self::Reconstruct { pinned, .. } = self else { return None };
        pinned.retain(|key, _| last_use.get(key).is_some_and(|at| *at > through));
        pinned.keys().map(|&(_, next)| next).min()
    }

    /// The publication a valuation at `cut` prices from, less what `changes` after it can move:
    /// its rows, its composed incremental delta since the prior priced cut, its census, the receipt
    /// it is next to take (`None` for the blank publication), and how many claims it withholds.
    pub(super) fn priced(&mut self, cut: u64, changes: &Changes) -> Result<PricedMeaning<'_>, String> {
        match self {
            Self::Reconstruct { blank, selected: Selection::Blank, .. } => {
                let _ = blank.take_priced_delta();
                let delta = blank.last_priced_delta.as_ref().expect("priced delta");
                Ok((&blank.mirror, delta, &blank.census, None, 0))
            }
            Self::Reconstruct { pinned, selected: Selection::Pinned(reader_key, next), next_rev, .. } => {
                let held = pinned
                    .get_mut(&(*reader_key, *next))
                    .map(Box::as_mut)
                    .ok_or("the publication a recorded valuation priced from is not pinned")?;
                held.withhold(changes, next_rev)?;
                let withheld = held.withheld_claims();
                let _ = held.take_priced_delta();
                let delta = held.last_priced_delta.as_ref().expect("priced delta");
                Ok((&held.mirror, delta, &held.census, Some(held.next), withheld))
            }
            Self::Reconstruct { readers, held, selected: Selection::Live, next_rev, .. } => {
                let entry = readers
                    .values_mut()
                    .next()
                    .ok_or("no active semantic reader for live reconstruction")?;
                let publication = match &mut entry.projection {
                    Some(publication) => {
                        publication.update(&mut entry.reader)?;
                        publication
                    }
                    None => entry.projection.insert(Box::new(Publication::start(&mut entry.reader)?)),
                };
                let rev = next_revision(next_rev)?;
                let fresh = Held::new(publication, cut, entry.reader.decision_census().clone(), changes, rev)?;
                let held = held.insert(Box::new(fresh));
                held.withhold(changes, next_rev)?;
                let withheld = held.withheld_claims();
                let _ = held.take_priced_delta();
                let delta = held.last_priced_delta.as_ref().expect("priced delta");
                Ok((&held.mirror, delta, &held.census, Some(held.next), withheld))
            }
            Self::Catalog(subscription) => match subscription.held.as_deref_mut() {
                Some(held) => {
                    held.withhold(changes, &mut subscription.next_rev)?;
                    let withheld = held.withheld_claims();
                    let _ = held.take_priced_delta();
                    let delta = held.last_priced_delta.as_ref().expect("priced delta");
                    Ok((&held.mirror, delta, &held.census, Some(held.next), withheld))
                }
                None => {
                    let _ = subscription.blank.take_priced_delta();
                    let delta = subscription
                        .blank
                        .last_priced_delta
                        .as_ref()
                        .expect("priced delta");
                    Ok((&subscription.blank.mirror, delta, &subscription.blank.census, None, 0))
                }
            },
        }
    }

    pub(super) fn document_pin(&self) -> Option<[u8; 32]> {
        match self {
            Self::Reconstruct { document_pin, .. } => *document_pin,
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
    // Run-length compressed catalog chain transitions needed to pair the one in-flight
    // publication. Consecutive receipts with the same chain add no entry, and the suffix
    // collapses to `latest` as soon as the reply is verified.
    links: VecDeque<(u64, [u8; 32])>,
    // Most recently observed `(cut, chain)`, restored into `links` once an in-flight reply pairs.
    latest: Option<(u64, [u8; 32])>,
    // Nonzero while an in-flight request predates a jump: any reply whose cursor
    // precedes this floor is superseded and discarded rather than paired.
    stale_before: u64,
    /// The publication valuations price from while a newer one is asked for.
    pub(super) held: Option<Box<Held>>,
    /// Reusable blank publication (distinct monotonic revision whenever `held` clears) so
    /// valuations price venue-enforced scopes continuously while waiting for a verified reply.
    blank: Box<Held>,
    /// Strictly increasing semantic mirror revision across every `blank` and `held` transition.
    next_rev: u64,
    /// Optional path to `catalog.semgen` SHM header for instant non-polling update wakeups.
    semgen_path: Option<std::path::PathBuf>,
    /// Lazily opened `SemGenReader` mapping `catalog.semgen` read-only.
    semgen: Option<tape::shm::semgen::SemGenReader>,
}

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
            latest: None,
            stale_before: 0,
            held: None,
            blank: Box::new(Held::blank(1)?),
            next_rev: 1,
            semgen_path: Some(tape::shm::semgen::path_for_tape(tape)),
            semgen: None,
        })
    }

    /// Read the catalog's latest published cut from `catalog.semgen` in nanoseconds without
    /// socket polling, returning `Some(published_cut)` when matching this tape's epoch.
    pub(super) fn shm_published_cut(&mut self) -> Option<u64> {
        let path = self.semgen_path.as_ref()?;
        match self.semgen.as_mut() {
            Some(reader) => {
                let _ = reader.refresh();
            }
            None => {
                if let Ok(reader) = tape::shm::semgen::SemGenReader::open(path) {
                    self.semgen = Some(reader);
                }
            }
        }
        self.semgen
            .as_ref()?
            .header()
            .filter(|h| h.epoch == self.epoch && h.published_cut > 0)
            .map(|h| h.published_cut)
    }

    /// Drop any held publication predating the current floor and allocate a fresh blank revision so
    /// downstream plan caches never confuse the post-jump blank state with the dropped publication.
    pub(super) fn clear_held(&mut self) -> Result<bool, String> {
        if self.held.take().is_none() {
            return Ok(false);
        }
        let rev = next_revision(&mut self.next_rev)?;
        *self.blank = Held::blank(rev)?;
        Ok(true)
    }

    /// Install or rebase the held publication from the verified subscriber reply.
    pub(super) fn accept_verified(&mut self, changes: &mut Changes) -> Result<(), String> {
        let Stage::Verified(root) = &mut self.stage else {
            return Err("a verified reply without its publication".into());
        };
        let next = root.cursor().next;
        let changed = root.take_changed();
        let census = root.decision_census().clone();
        changes.retain(|(cut, _)| *cut > next);
        match self.held.as_deref_mut() {
            Some(held) => held.rebase(
                root.publication(),
                changed,
                next,
                census,
                changes,
                &mut self.next_rev,
            )?,
            None => {
                let rev = next_revision(&mut self.next_rev)?;
                self.held = Some(Box::new(Held::new(
                    root.publication(),
                    next,
                    census,
                    changes,
                    rev,
                )?));
            }
        }
        Ok(())
    }

    pub(super) fn observe(&mut self, next: u64, chain: [u8; 32]) {
        self.latest = Some((next, chain));
        if matches!(self.stage, Stage::Detached | Stage::Verified(_)) {
            self.links.clear();
            self.links.push_back((next, chain));
            return;
        }
        if self.links.back().is_none_or(|&(_, prev)| prev != chain) {
            self.links.push_back((next, chain));
        }
    }

    /// While no catalog publication is held, drop queued semantic changes at or
    /// below `self.stale_before`: every verified reply accepted by [`Self::poll`]
    /// must cover at least `stale_before`, and [`Self::accept_verified`] discards
    /// all changes at or below the reply's frontier. When `held.is_some()` or
    /// `stale_before == 0`, retain every change intact.
    pub(super) fn prune_changes(&self, changes: &mut Changes) {
        if self.held.is_some() || self.stale_before == 0 {
            return;
        }
        while changes.front().is_some_and(|&(cut, _)| cut <= self.stale_before) {
            changes.pop_front();
        }
    }

    /// Replace the witness table after `decide` jumps across unfollowed receipts. Any in-flight
    /// or awaiting reply predating the new opened prefix is superseded instead of paired against
    /// a discontinuous pre-jump link.
    pub(super) fn jumped(&mut self, links: &[(u64, [u8; 32])], to: u64, chain: [u8; 32]) -> Result<(), String> {
        self.links.clear();
        for &(next, link_chain) in links {
            if self.links.back().is_none_or(|&(_, prev)| prev != link_chain) {
                self.links.push_back((next, link_chain));
            }
        }
        if self.links.back().is_none_or(|&(next, prev)| next < to && prev != chain) {
            self.links.push_back((to, chain));
        }
        self.latest = Some((to, chain));
        if self.held.as_ref().is_some_and(|h| h.next() < to) {
            self.clear_held()?;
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
        Ok(())
    }

    fn retain_latest(&mut self) {
        if let Some(latest) = self.latest {
            self.links.clear();
            self.links.push_back(latest);
        } else if self.links.len() > 1 {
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
                // Superseded by a jump while this request was in flight.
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
    // Holding nothing, ask at the opening receipt. Pricing still proceeds immediately from the
    // blank held publication (`semantic_publication: None`) while the catalog reply is in flight.
    subscription.observe(1, first.chain);
    assert!(subscription.held.is_none());
    assert!(tally.semantics_ready(1)?.is_ready());
    let blank_rev = {
        let (blank_pub, blank_delta, blank_census, blank_next, blank_withheld) =
            tally.meaning.priced(1, &tally.changes)?;
        assert_eq!(blank_next, None);
        assert_eq!(blank_withheld, 0);
        assert!(blank_pub.snapshot().claims.is_empty());
        assert_eq!(blank_census.listings, 0);
        blank_delta.revision
    };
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
            // Until the reply is paired, a valuation prices continuously from what it held before:
            // the blank publication at the opening, the opening publication after it.
            assert!(tally.semantics_ready(through - 1)?.is_ready());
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
            let saved_latest = subscription.latest;
            // A long decode must never dislodge its recorded anchor, and unchanged-chain receipts
            // must compress without growing the witness table.
            for offset in 1..=65_537 {
                subscription.observe(final_cut + offset, latest.1);
            }
            assert_eq!(subscription.links.len(), witnesses.len());
            assert!(subscription.pair(cursor)?);
            assert!(subscription.pair(forged).is_err());
            subscription.links = witnesses;
            subscription.latest = saved_latest;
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
        let ready = tally.semantics_ready(final_cut)?;
        assert!(ready.is_ready() && ready.updated());
        let (meaning, changes) = (&mut tally.meaning, &tally.changes);
        let (held, _, _, next, _) = meaning.priced(final_cut, changes)?;
        assert_eq!(next, Some(through));
        if through == 1 {
            assert_ne!(held.delta().revision, blank_rev, "blank -> held must advance revision");
            assert_eq!(held.delta().parent, None, "blank -> held must trigger full plan rebuild");
        }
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
    let (projection, _, census, next, withheld) = meaning.priced(final_cut, changes)?;
    assert_eq!((next, withheld), (Some(final_cut), 0));
    assert!(census == book.one.decision_census());
    assert!(canonical(projection.snapshot()) == canonical(&book.one.lowered()?));
    assert!(tally.semantics_ready(final_cut)?.is_ready());
    assert_eq!(tally.meaning.valuation_limit(final_cut, final_cut + 1), final_cut + 1);
    // Challenge the authenticated reply with the same sparse coverage
    // but only the opening clock witnessed. A private crossing cannot be
    // discharged by further custody activity, or by the old reply.
    let heads = tally.heads.ok_or("missing split fixture heads")?;
    let required = tally.semantic_next;
    let mut tail = heads;
    tail.catalog = intake::bus::join::Head { next: 1, chain: first.chain };
    tally.heads = Some(tail);
    assert!(!tally.semantics_ready(final_cut)?.is_ready());
    assert!(tally.borrow_evidence(None).is_err());
    assert!(tally.evidence().is_err());
    tally.observe_heads(tail);
    assert_eq!(tally.semantic_next, required);
    assert!(!tally.semantics_ready(final_cut)?.is_ready());
    tally.observe_heads(heads);
    assert_eq!(tally.semantic_next, heads.catalog.next);
    assert!(tally.semantics_ready(final_cut)?.is_ready());
    tally.semantic_next = required;
    Ok(())
}

/// Serve a real mid-tape checkpoint-booted catalog over the Unix socket to `tally`, returning
/// the exact nonzero `origin_cut` booted from so `decide` records `"semantic_origin"` and
/// cold `replay()` reproduces the decision byte-for-byte.
#[cfg(test)]
pub(super) fn verify_checkpoint_boot_catalog(
    tape: &Path,
    ring: &Path,
    tally: &mut super::Tally,
    evict_ended: bool,
) -> Result<u64, String> {
    use desk::catalog::{Book, Documents};
    use intake::bus::{Followed, Follower, Replica};
    use std::os::unix::net::UnixListener;
    use std::time::Instant;

    let socket = UnixListener::bind(tape.join("catalog")).map_err(|e| e.to_string())?;
    let blobs = tape::store::TapeReader::open(tape).map_err(|e| e.to_string())?.blob_store();
    let bodies = desk::tape_bodies(blobs.clone());
    let documents = Documents::at(tape)?;
    let epoch = documents.epoch(tape)?;
    let catalog = intake::ops::plane_ring(ring, intake::Plane::Catalog);
    let mut prefix = Follower::attach(
        &catalog,
        Replica::new_for(Some(intake::Plane::Catalog), Some(blobs)),
    )
    .map_err(|e| e.to_string())?;
    let final_cut = tally.cut;

    // Advance the catalog plane through at least 2 catalog steps (stopping strictly before
    // `final_cut` so both pre-boot listings and post-boot transitions are exercised), then boot
    // `SystemOne` directly from that mid-tape `View` instead of receipt 0.
    let mut steps = 0usize;
    let mut origin_cut = 0u64;
    while steps < 2 && prefix.covered() < final_cut {
        match prefix.poll().map_err(|e| format!("{e:?}"))? {
            Followed::Step(_) => {
                steps += 1;
                origin_cut = prefix.view().cut_u64();
            }
            Followed::Level | Followed::Gap { .. } => break,
        }
    }
    if origin_cut == 0 || origin_cut >= final_cut {
        return Err(format!("expected mid-tape catalog origin in (0, {final_cut}), got {origin_cut}"));
    }
    let mut one = documents.reader(bodies)?;
    one.set_evict_ended(evict_ended)?;
    one.boot_from_view(prefix.view(), origin_cut)?;
    let mut book = Book::from_restored(epoch, one)?;

    while prefix.covered() < final_cut {
        match prefix.poll().map_err(|e| format!("{e:?}"))? {
            Followed::Step(applied) => {
                book.one.apply_transition(prefix.view(), &applied.outcome.events)?;
            }
            Followed::Level if prefix.covered() >= final_cut => break,
            Followed::Level | Followed::Gap { .. } => {
                return Err("missing post-boot catalog fixture receipt".into());
            }
        }
    }

    assert!(tally.semantics_ready(final_cut)?.is_ready());
    let (mut stream, _) = socket.accept().map_err(|e| e.to_string())?;
    stream.set_read_timeout(Some(Duration::from_secs(10))).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    catalog_forms().encode(&mut bytes);
    write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;

    let request = frame::<CatalogRequest>(&mut stream)?;
    let reply = book.prepare(&request, final_cut, prefix.chain().ok_or("catalog chain")?)?();
    bytes.clear();
    reply.encode(&mut bytes);
    write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;

    let until = Instant::now() + Duration::from_secs(10);
    loop {
        let ready = tally.semantics_ready(final_cut)?;
        if ready.updated() {
            break;
        }
        assert!(Instant::now() < until, "subscriber failed to accept checkpoint-booted reply");
        std::thread::yield_now();
    }
    let ev = tally.borrow_evidence(None)?;
    assert_eq!(ev.semantic_origin, origin_cut);
    assert_eq!(ev.semantic_evict_ended, evict_ended);
    assert_eq!(ev.semantic_publication, Some(final_cut));
    Ok(origin_cut)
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
            latest: None,
            stale_before: 0,
            held: None,
            blank: Box::new(Held::blank(1).expect("blank held")),
            next_rev: 1,
            semgen_path: None,
            semgen: None,
        };

        // 1. Before jump: observe 100 and start an in-flight catalog request at 100.
        assert!(!matches!(sub.stage, Stage::Receiving));
        sub.observe(100, [0x10; 32]);
        sub.request(100).expect("issue pre-jump request");
        assert!(matches!(sub.stage, Stage::Receiving));
        assert_eq!(req_rx.try_recv().expect("pre-jump request").0, 100);

        // 2. Jump directly across 100..1271 while the 100 request is still in flight.
        let post_links = [(1200, [0x20; 32]), (1271, [0x21; 32])];
        sub.jumped(&post_links, 1271, [0x21; 32]).expect("jumped");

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

    #[test]
    fn blank_to_held_to_blank_across_jump_advances_revision_and_never_aliases() {
        let epoch = [9; 32];
        let (req_tx, req_rx) = mpsc::sync_channel(4);
        let (res_tx, res_rx) = mpsc::sync_channel(4);
        let sub = Subscription {
            epoch,
            document_pin: None,
            request: req_tx,
            response: res_rx,
            stage: Stage::Detached,
            links: VecDeque::new(),
            latest: None,
            stale_before: 0,
            held: None,
            blank: Box::new(Held::blank(1).expect("blank")),
            next_rev: 1,
            semgen_path: None,
            semgen: None,
        };
        let mut meaning = Meaning::Catalog(Box::new(sub));
        let mut changes = Changes::new();

        // Consecutive blank valuations share the same revision (incremental fast path).
        let (p0, _, _, cut0, w0) = meaning.priced(50, &changes).expect("blank 1");
        assert_eq!((cut0, w0), (None, 0));
        let rev_blank_0 = p0.delta().revision;
        let (p1, _, _, cut1, _) = meaning.priced(60, &changes).expect("blank 2");
        assert_eq!(cut1, None);
        assert_eq!(p1.delta().revision, rev_blank_0);

        // Verified catalog reply arrives -> transitions blank -> held with strictly newer revision
        // and parent == None (forcing full plan recompilation for newly arrived System One claims).
        if let Meaning::Catalog(sub) = &mut meaning {
            sub.observe(100, [0x11; 32]);
            sub.request(100).expect("request 100");
            assert_eq!(req_rx.try_recv().expect("req 100").0, 100);
            res_tx.send(snapshot_at(epoch, 100, [0x11; 32])).expect("send 100");
            assert!(sub.poll(100, 0).expect("poll 100"));
            sub.accept_verified(&mut changes).expect("accept 100");
        }
        let (p2, _, _, cut2, _) = meaning.priced(100, &changes).expect("held 100");
        assert_eq!(cut2, Some(100));
        let rev_held_1 = p2.delta().revision;
        assert!(rev_held_1 > rev_blank_0);
        assert_eq!(p2.delta().parent, None);

        // Jump past 100 to 500 -> held drops back to a FRESH blank revision (strictly > rev_held_1,
        // parent == None) so stale System One plans are immediately evicted rather than aliased!
        if let Meaning::Catalog(sub) = &mut meaning {
            sub.jumped(&[(500, [0x22; 32])], 500, [0x22; 32]).expect("jump to 500");
            assert!(sub.held.is_none());
        }
        let (p3, _, _, cut3, _) = meaning.priced(500, &changes).expect("post-jump blank 1");
        assert_eq!(cut3, None);
        let rev_blank_1 = p3.delta().revision;
        assert!(rev_blank_1 > rev_held_1);
        assert_eq!(p3.delta().parent, None);
        // Consecutive post-jump blank reads reuse rev_blank_1 cleanly.
        let (p4, _, _, cut4, _) = meaning.priced(505, &changes).expect("post-jump blank 2");
        assert_eq!(cut4, None);
        assert_eq!(p4.delta().revision, rev_blank_1);

        // Post-jump catalog reply arrives -> transitions blank -> held with strictly newer revision.
        if let Meaning::Catalog(sub) = &mut meaning {
            sub.request(500).expect("request 500");
            assert_eq!(req_rx.try_recv().expect("req 500").0, 500);
            res_tx.send(snapshot_at(epoch, 500, [0x22; 32])).expect("send 500");
            assert!(sub.poll(500, 500).expect("poll 500"));
            sub.accept_verified(&mut changes).expect("accept 500");
        }
        let (p5, _, _, cut5, _) = meaning.priced(505, &changes).expect("held 500");
        assert_eq!(cut5, Some(500));
        assert!(p5.delta().revision > rev_blank_1);
        assert_eq!(p5.delta().parent, None);
    }

    #[test]
    fn prune_changes_bounds_unheld_history_without_dropping_held_withholding() {
        let epoch = [11; 32];
        let (req_tx, req_rx) = mpsc::sync_channel(4);
        let (res_tx, res_rx) = mpsc::sync_channel(4);
        let mut sub = Subscription {
            epoch,
            document_pin: None,
            request: req_tx,
            response: res_rx,
            stage: Stage::Detached,
            links: VecDeque::new(),
            latest: None,
            stale_before: 0,
            held: None,
            blank: Box::new(Held::blank(1).expect("blank")),
            next_rev: 1,
            semgen_path: None,
            semgen: None,
        };
        let mut changes = Changes::new();
        let sample = Key::Listing(ClaimKey {
            registry: "kalshi".into(),
            code: "KXTEST".into(),
        });
        for cut in [10u64, 50, 100, 150, 200] {
            changes.push_back((cut, Change::Keys(vec![sample.clone()])));
        }
        // Without stale_before raised (Stage::Detached or fresh in-flight request),
        // nothing is dropped so opening-receipt continuations still see all changes.
        sub.observe(100, [0x10; 32]);
        sub.prune_changes(&mut changes);
        assert_eq!(changes.len(), 5);

        // Unheld + in-flight stale_before raised to 160 (after a jump):
        // entries <= 160 cannot be needed by any future accepted reply, while > 160 survive.
        sub.request(100).expect("request 100");
        let _ = req_rx.try_recv().expect("recv 100");
        sub.stale_before = 160;
        sub.prune_changes(&mut changes);
        let remaining: Vec<u64> = changes.iter().map(|&(cut, _)| cut).collect();
        assert_eq!(remaining, vec![200]);

        // Once a catalog publication is held at 200, prune_changes must NEVER discard
        // later changes needed for live withholding after held.next().
        sub.observe(200, [0x20; 32]);
        res_tx.send(snapshot_at(epoch, 200, [0x20; 32])).expect("deliver 200");
        assert!(sub.poll(200, 0).expect("poll 200"));
        sub.accept_verified(&mut changes).expect("accept 200");
        assert!(sub.held.is_some());
        changes.push_back((210, Change::Keys(vec![sample])));
        sub.stale_before = 250;
        sub.prune_changes(&mut changes);
        let held_remaining: Vec<u64> = changes.iter().map(|&(cut, _)| cut).collect();
        assert_eq!(held_remaining, vec![210]);
    }

    #[test]
    fn long_catalog_lag_pairs_without_witness_cap_and_compresses_unchanged_chains() {
        let epoch = [13; 32];
        let (req_tx, req_rx) = mpsc::sync_channel(4);
        let (res_tx, res_rx) = mpsc::sync_channel(4);
        let mut sub = Subscription {
            epoch,
            document_pin: None,
            request: req_tx,
            response: res_rx,
            stage: Stage::Detached,
            links: VecDeque::new(),
            latest: None,
            stale_before: 0,
            held: None,
            blank: Box::new(Held::blank(1).expect("blank")),
            next_rev: 1,
            semgen_path: None,
            semgen: None,
        };

        sub.observe(100, [0x01; 32]);
        sub.request(100).expect("request 100");
        assert_eq!(req_rx.try_recv().expect("recv 100").0, 100);

        // Simulate >5 minutes of unchanged-chain market/custody receipts: zero witness growth,
        // and no stale_before discard cap is ever imposed.
        for cut in 101..=200_100 {
            sub.observe(cut, [0x01; 32]);
        }
        assert_eq!(sub.links.len(), 1);
        assert_eq!(sub.stale_before, 0);

        // Distinct catalog chain transitions accumulate cleanly without ever dropping the anchor.
        for step in 1u64..=1_000 {
            let mut chain = [0u8; 32];
            chain[..8].copy_from_slice(&step.to_le_bytes());
            sub.observe(200_100 + step * 10, chain);
            // Unchanged receipts after each transition add no duplicate entries.
            sub.observe(200_100 + step * 10 + 5, chain);
        }
        assert_eq!(sub.links.len(), 1_001);
        assert_eq!(sub.stale_before, 0);

        // A delayed authentic reply at receipt 100 still pairs and collapses `links` to `latest`.
        let final_cut = 200_100 + 1_000 * 10 + 5;
        res_tx.send(snapshot_at(epoch, 100, [0x01; 32])).expect("send delayed reply");
        assert!(sub.poll(final_cut, 0).expect("delayed authentic reply pairs"));
        assert_eq!(sub.links.len(), 1);
        assert_eq!(sub.links[0].0, final_cut);

        // Adversarial: a forged chain at a kept anchor still fails closed.
        sub.stage = Stage::Pairing(snapshot_at(epoch, final_cut, [0xFE; 32]));
        let err = sub.poll(final_cut, 0).expect_err("forged chain must fail");
        assert_eq!(err, format!("catalog disagrees with receipt chain at {final_cut}"));
    }

    #[test]
    fn term_crossing_keys_scopes_to_matching_listings_without_key_everything() {
        use exact::name::{Agreement, Quantity, Scoped, Source};
        use exact::schema::{Param, ParamValue};
        use view::terms::{
            ContractSpecRule, TermCondition, TermScope, VenueTermRecord, VenueTermRule,
        };
        use view::{Event, Folded, Stamp};

        let mut folded = Folded::default();
        let src_k = Source::of(Scoped::of(b"kalshi", b"api"));
        let src_p = Source::of(Scoped::of(b"pmus", b"api"));
        let k_match = Agreement::of(Scoped::of(b"kalshi/market", b"KXBTC-1"));
        let k_other = Agreement::of(Scoped::of(b"kalshi/market", b"KXETH-1"));
        let p_other = Agreement::of(Scoped::of(b"pmus/market", b"PM-BTC-1"));
        let series_param = |val: &[u8]| Param {
            quantity: Quantity::of(Scoped::of(b"term", b"series_ticker")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi/series", val)),
            },
        };
        let boundary_ns: u64 = 1_700_000_000_000_000_000;
        let term = VenueTermRecord {
            id: "kalshi.btc_close".into(),
            origin: "kalshi".into(),
            effective_from: Some(view::terms::utc_from_wall_ns(boundary_ns)),
            effective_until: None,
            provenance: Vec::new(),
            why: String::new(),
            scope: TermScope {
                role: None,
                when: vec![TermCondition {
                    term: "series_ticker".into(),
                    values: vec!["KXBTC".into()],
                }],
            },
            rule: VenueTermRule::ContractSpec(ContractSpecRule {
                is_binary: true,
                full_payout: None,
                settlement_currency: None,
                trading_close: Vec::new(),
                answer_side: Vec::new(),
                contract_size: None,
                short_unbounded: false,
                admits_sell: false,
                exchange: None,
                measured: None,
            }),
        };
        let mut clock = reading::semantic::live::TermClock::default();
        let before_events = vec![
            Event::VenueTermDeclared(term),
            Event::ListingDeclared {
                listing: k_match.clone(),
                constituting_source: src_k.clone(),
                params: vec![series_param(b"KXBTC")],
                legs: Vec::new(),
            },
            Event::ListingDeclared {
                listing: k_other.clone(),
                constituting_source: src_k,
                params: vec![series_param(b"KXETH")],
                legs: Vec::new(),
            },
            Event::ListingDeclared {
                listing: p_other.clone(),
                constituting_source: src_p,
                params: vec![series_param(b"KXBTC")],
                legs: Vec::new(),
            },
        ];
        let stamp = Stamp { wall_ns: boundary_ns - 1, monotonic_ns: 1 };
        for (i, ev) in before_events.iter().enumerate() {
            folded.apply_delivery(u64::try_from(i).expect("event index"), stamp, ev, true, None);
        }
        let (crossed_before, decl_scopes) = clock.receipt_scopes(boundary_ns - 1, &before_events);
        assert!(!crossed_before);
        assert_eq!(decl_scopes.len(), 1);

        // Crossing `boundary_ns` returns only the crossed Kalshi BTC scope and emits keys only for
        // `KXBTC-1` (neither `KXETH-1` on Kalshi nor `PM-BTC-1` on PMUS).
        let (crossed_now, crossed) = clock.receipt_scopes(boundary_ns, &[]);
        assert!(crossed_now);
        assert_eq!(crossed.len(), 1);
        let mut keys = Vec::new();
        depends::scope_keys(&folded.view, &crossed, &mut keys);
        assert!(keys.contains(&Key::Listing(ClaimKey {
            registry: "kalshi/market".into(),
            code: "KXBTC-1".into(),
        })));
        assert!(!keys.contains(&Key::Listing(ClaimKey {
            registry: "kalshi/market".into(),
            code: "KXETH-1".into(),
        })));
        assert!(!keys.contains(&Key::Listing(ClaimKey {
            registry: "pmus/market".into(),
            code: "PM-BTC-1".into(),
        })));

        // A venue-wide crossing on Kalshi (`when: []`) hits both Kalshi listings and leaves PMUS intact.
        let mut venue_keys = Vec::new();
        depends::scope_keys(
            &folded.view,
            &[("kalshi".into(), TermScope { role: None, when: Vec::new() })],
            &mut venue_keys,
        );
        assert!(venue_keys.contains(&Key::Listing(ClaimKey {
            registry: "kalshi/market".into(),
            code: "KXBTC-1".into(),
        })));
        assert!(venue_keys.contains(&Key::Listing(ClaimKey {
            registry: "kalshi/market".into(),
            code: "KXETH-1".into(),
        })));
        assert!(!venue_keys.contains(&Key::Listing(ClaimKey {
            registry: "pmus/market".into(),
            code: "PM-BTC-1".into(),
        })));

        // Restoring from `TermClock::at(&view)` recovers the same boundary for a reverse crossing.
        let mut restored = reading::semantic::live::TermClock::at(&folded.view);
        let (crossed_at_restore, scopes_at_restore) = restored.receipt_scopes(boundary_ns - 1, &[]);
        assert!(!crossed_at_restore && scopes_at_restore.is_empty());
        let (crossed_after_restore, scopes_after_restore) = restored.receipt_scopes(boundary_ns, &[]);
        assert!(crossed_after_restore);
        assert_eq!(scopes_after_restore.len(), 1);
    }

    #[test]
    fn held_shares_base_arc_when_unwithheld_and_copy_on_writes_on_withholding() {
        use reading::semantic::egraph::{CoordSpan, Layer, LoweredClaim, LoweredReading};
        use reading::semantic::graph::ByteSpan;

        let layer_a = Layer::new("held-share-a");
        let layer_b = Layer::new("held-share-b");
        let clause_a = ClauseId::new(layer_a.clone(), ByteSpan::new(0, 4).unwrap()).unwrap();
        let clause_b = ClauseId::new(layer_b.clone(), ByteSpan::new(0, 4).unwrap()).unwrap();
        let obs_a = CoordSpan::new(layer_a, ByteSpan::new(0, 4).unwrap()).unwrap();
        let obs_b = CoordSpan::new(layer_b, ByteSpan::new(0, 4).unwrap()).unwrap();
        let claim_a = ClaimKey { registry: "kalshi/market".into(), code: "HELD-A".into() };
        let claim_b = ClaimKey { registry: "kalshi/market".into(), code: "HELD-B".into() };
        let prog = reading::formula::Program::new(reading::formula::Graph {
            requirements: Vec::new(),
            flows: Vec::new(),
        });
        let make_claim = |claim: ClaimKey, clause: ClauseId, observation: CoordSpan, tag: u8| LoweredClaim {
            claim,
            clause,
            edge: "e".into(),
            construction: Some(format!("c-{tag}")),
            basis: None,
            observation,
            fixed: reading::formula::Bindings::new(),
            slots: 0,
            programs: vec![prog.clone()],
            reading: LoweredReading::Collapsed { program: prog.clone() },
            observation_term: None,
            depends: reading::semantic::depends::Depends {
                family: [tag; 32],
                pool: format!("pool-{tag}"),
                construction: format!("c-{tag}"),
                ancestors: Vec::new(),
                sources: Vec::new(),
                tick_zero: false,
                ambiguous: false,
            },
        };
        let mut base = Publication::attach(
            10,
            10,
            LoweredJointRelation {
                claims: vec![make_claim(claim_a.clone(), clause_a.clone(), obs_a.clone(), 1)],
                ..LoweredJointRelation::default()
            },
        )
        .unwrap();
        let empty = Changes::new();
        let mut rev = 1u64;
        let mut held = Held::new(&base, 10, DecisionCensus::default(), &empty, rev).unwrap();
        assert!(
            Arc::ptr_eq(held.mirror.snapshot(), base.snapshot()),
            "Held::new with empty withheld set must share base Arc without deep-cloning"
        );
        // First priced cut establishes `priced_rev = Some(1)` with `parent = None`.
        let first_delta = Arc::clone(held.take_priced_delta());
        assert_eq!(first_delta.revision, 1);
        assert_eq!(first_delta.parent, None);

        // Rebase onto an incremental base advance while withheld remains empty: still shares Arc!
        let scope_b = BTreeSet::from([clause_b.clone()]);
        base.advance(
            10,
            11,
            11,
            &scope_b,
            LoweredJointRelation {
                claims: vec![make_claim(claim_b.clone(), clause_b.clone(), obs_b, 2)],
                ..LoweredJointRelation::default()
            },
        )
        .unwrap();
        held.rebase(&base, Some(scope_b), 11, DecisionCensus::default(), &empty, &mut rev)
            .unwrap();
        assert!(
            Arc::ptr_eq(held.mirror.snapshot(), base.snapshot()),
            "Held::rebase with empty withheld must share base Arc without deep-cloning"
        );
        assert_eq!(held.mirror.delta().parent, Some(1));
        assert_eq!(held.mirror.delta().revision, 2);
        assert!(held.mirror.delta().changed_claims.contains(&claim_b));

        // Now withhold `claim_a` via a post-cut change (a SECOND hop before the next priced cut):
        // Held copy-on-writes cleanly while base stays intact, and `take_priced_delta()` MUST
        // compose hops `1 -> 2 -> 3` into `parent = Some(1), revision = 3` containing BOTH
        // `claim_a` and `claim_b` so downstream `Plans`/`Engine` stay incremental (`reset = false`)!
        let mut changes = Changes::new();
        changes.push_back((12, Change::Keys(vec![Key::Listing(claim_a.clone())])));
        held.withhold(&changes, &mut rev).unwrap();
        assert_eq!(held.withheld_claims(), 1);
        assert_eq!(held.mirror.snapshot().claims.len(), 1);
        assert_eq!(held.mirror.snapshot().claims[0].claim, claim_b);
        assert_eq!(base.snapshot().claims.len(), 2, "base publication must remain unmodified");

        let composed = Arc::clone(held.take_priced_delta());
        assert_eq!(composed.parent, Some(1), "multi-hop rebase+withhold must preserve parent=Some(1)");
        assert_eq!(composed.revision, 3);
        assert!(composed.changed_claims.contains(&claim_a));
        assert!(composed.changed_claims.contains(&claim_b));

        // Idempotent next cut with no semantic change stays at revision 3.
        let steady = Arc::clone(held.take_priced_delta());
        assert_eq!(steady.revision, 3);

        // Adversarial: full rebuild (`changed = None`) MUST emit `parent = None` to force reset.
        held.rebase(&base, None, 12, DecisionCensus::default(), &empty, &mut rev)
            .unwrap();
        let rebuilt = Arc::clone(held.take_priced_delta());
        assert_eq!(rebuilt.parent, None, "full rebuild rebase must reset parent to None");
    }
}
