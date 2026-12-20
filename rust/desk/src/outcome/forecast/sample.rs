//! Which (listing, instant) pairs Z* reads at each horizon (`latent/HORIZONS.md`, section 1).
//!
//! Every listing with a standing book that a request labels (`markout::Fold::labelable`: its
//! declaration, its book and its venue's terms resolve), at every instant of a run, is the
//! population. Each origin's standing books are put to a request's checks all at once on a count,
//! at most `RECOUNT_NS` of tape apart, and a stratum holds the books admitted at that origin's last
//! count; a book drawn is put to them again, and one a request no longer labels is not issued and
//! is counted. So a tick costs a check a draw, not a check a standing book, and every book of the
//! frame has its stated chance. The census states each book left out, by the reason, and whether
//! it was admitted at a later count. For each
//! horizon `h` a clock ticks once in each interval of `h / k` of the monotonic receipt clock
//! itself, at an offset drawn by digest from the tape, the run (its `Began` record's cut) and the
//! interval, and is observed at the first transition at or after its instant, as of that
//! transition's cut. A tick's instant is a function of the clock, the tape and the run alone, not
//! of where a reading of the tape began, so a shard of a tape draws what one pass over it draws. At a tick, each stratum (an origin, and whether a book changed
//! within the last `h`) of `n` books with an hourly budget of `b` draws each book with chance one
//! in `m = ceil(n · hour / (b · spacing))`: one block of `m` consecutive books at a time, the book
//! drawn in a block at a digest's offset, so every book's chance is exactly one in `m` and the work
//! is the draws, not the stratum.
//!
//! Two clocks never tick at one cut: the later one waits for the next transition, so no listing
//! is asked twice at one cut. Ticks a transition passes over, where the tape is quiet, are counted.
use exact::name::Agreement;
use exact::schema::{Param, ParamValue};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Event, Key, Op, Transition};

// classified(wire_fact): nanoseconds in an hour, the unit budgets are stated per
const HOUR_NS: u128 = 3_600_000_000_000;

/// Configuration for hourly stratified sampling (`latent/HORIZONS.md`, section 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SampleOptions {
    pub budget: u64,
    pub windows: u64,
    pub declared_one_in: u64,
}

/// One draw: a book to read, at a horizon, with its chance.
pub struct Draw {
    pub origin: String,
    pub listing: Agreement,
    pub horizon: u64,
    pub one_in: u64,
}

/// What sampling did, as the report states it.
#[derive(Default, Clone, serde::Serialize)]
pub struct Census {
    /// Per horizon: ticks observed, ticks passed over by a later one at one transition, ticks
    /// that waited a transition for another clock's, and books drawn.
    pub ticks: BTreeMap<u64, u64>,
    pub passed_over: BTreeMap<u64, u64>,
    pub waited: BTreeMap<u64, u64>,
    pub drawn: BTreeMap<u64, u64>,
    /// Books drawn, by origin.
    pub drawn_by_origin: BTreeMap<String, u64>,
    /// Draws the panel refused, by its reason: what `labelable` admitted and `request` did not.
    pub refused: BTreeMap<String, u64>,
    /// Books no stratum admitted, by origin and the reason a request would refuse them.
    pub excluded: BTreeMap<String, BTreeMap<String, Excluded>>,
    /// Books drawn among those admitted at their origin's last count that a request no longer
    /// labelled when drawn, by origin and reason: not issued.
    pub dropped: BTreeMap<String, u64>,
    /// Counts of an origin's standing books, and the books they put to a request's checks.
    pub counts: u64,
    pub counted: u64,
    /// Declarations read at tick zero, of those declared.
    pub declarations_read: u64,
    pub declarations: u64,
}

/// Books not admitted for one reason: each book once, under the reason it was first not admitted;
/// those admitted later, with the time from first not admitted to admitted, in all and at most;
/// and the codes of the first few.
#[derive(Default, Clone, serde::Serialize)]
pub struct Excluded {
    pub books: u64,
    pub admitted_later: u64,
    pub waited_ns: u128,
    pub longest_ns: u64,
    pub examples: Vec<String>,
}
// classified(measured_machine): tape between counts of the books a request labels, 8 s
/// Tape between two counts of an origin's books a request labels: a book declared since its
/// origin's last count joins the frame at the next.
const RECOUNT_NS: u64 = 8_000_000_000;
// classified(objective_output): listing codes a census names per reason
/// Codes of books not admitted kept per origin and reason, to look them up by.
const EXAMPLES: usize = 8;

struct Clock {
    horizon: u64,
    spacing: u64,
    /// The next tick's index in this run, and its instant.
    next: u64,
    due: u64,
}

/// A standing book: its listing, the stream it stands on, when it last changed, and, while no
/// stratum admits it, the reason it was first not admitted and when.
struct Standing {
    listing: Agreement,
    stream: u64,
    changed: u64,
    excluded: Option<(String, u64)>,
    /// Whether a request labelled it at its origin's last count.
    admitted: bool,
    /// Whether this book's declaration, lifecycle, or book availability changed since last `admit`.
    dirty: bool,
    /// `Sampler::terms_epoch` at the last `admit` evaluation (`0` = never checked).
    checked_epoch: u64,
}

/// Each origin's standing books, in a place each so a block of them can be named in constant time.
#[derive(Default)]
struct Books {
    keys: Vec<Key>,
    standing: Vec<Standing>,
    at: BTreeMap<Key, usize>,
    /// The monotonic instant of the origin's last count, where it has had one.
    counted: Option<u64>,
}
impl Books {
    fn upsert(&mut self, key: Key, standing: Standing, non_empty: bool) {
        match self.at.get(&key) {
            Some(&place) => {
                let held = &self.standing[place];
                let book_recovered = non_empty
                    && !held.admitted
                    && held
                        .excluded
                        .as_ref()
                        .is_some_and(|(reason, _)| reason == "no standing book");
                let (excluded, admitted, dirty, checked_epoch) = (
                    held.excluded.clone(),
                    held.admitted,
                    held.dirty || book_recovered,
                    held.checked_epoch,
                );
                self.standing[place] = Standing {
                    excluded,
                    admitted,
                    dirty,
                    checked_epoch,
                    ..standing
                };
            }
            None => {
                self.at.insert(key.clone(), self.keys.len());
                self.keys.push(key);
                self.standing.push(standing);
            }
        }
    }
    fn mark_dirty(&mut self, key: &Key) {
        if let Some(&place) = self.at.get(key) {
            self.standing[place].dirty = true;
        }
    }
    fn remove(&mut self, key: &Key) {
        let Some(place) = self.at.remove(key) else {
            return;
        };
        self.keys.swap_remove(place);
        self.standing.swap_remove(place);
        if let Some(moved) = self.keys.get(place) {
            if let Some(at) = self.at.get_mut(moved) {
                *at = place;
            }
        }
    }
    fn retain(&mut self, keep: impl Fn(&Standing) -> bool) {
        let gone: Vec<Key> = self
            .keys
            .iter()
            .zip(&self.standing)
            .filter(|(_, standing)| !keep(standing))
            .map(|(key, _)| key.clone())
            .collect();
        for key in gone {
            self.remove(&key);
        }
    }
}

/// A book's verdict at a tick, in the census: the reason it was first not admitted, once a book,
/// and its admission after that.
fn note(census: &mut Census, origin: &str, standing: &mut Standing, verdict: &Result<(), String>, at: u64) {
    match (verdict, standing.excluded.take()) {
        (Ok(()), None) => {}
        (Ok(()), Some((reason, since))) => {
            let excluded = census
                .excluded
                .entry(origin.to_owned())
                .or_default()
                .entry(reason)
                .or_default();
            excluded.admitted_later += 1;
            if let Some(waited) = at.checked_sub(since) {
                excluded.waited_ns += u128::from(waited);
                excluded.longest_ns = excluded.longest_ns.max(waited);
            }
        }
        (Err(reason), None) => {
            let excluded = census
                .excluded
                .entry(origin.to_owned())
                .or_default()
                .entry(reason.clone())
                .or_default();
            excluded.books += 1;
            if excluded.examples.len() < EXAMPLES {
                excluded
                    .examples
                    .push(String::from_utf8_lossy(standing.listing.id().code()).into_owned());
            }
            standing.excluded = Some((reason.clone(), at));
        }
        (Err(_), Some(first)) => standing.excluded = Some(first),
    }
}

pub struct Sampler {
    seed: [u8; 32],
    budget: u64,
    declared_one_in: u64,
    clocks: Vec<Clock>,
    /// The run being read, named by its `Began` record's cut: every draw's digest names it.
    run: u64,
    /// Whether this run's clocks are laid: at its first transition, each from its first interval
    /// whose tick falls at or after that transition.
    laid: bool,
    books: BTreeMap<String, Books>,
    /// Parent -> direct child agreement links observed from `ListingDeclared` / `AgreementTerms`
    /// `ParamValue::Agreement` references, so `AgreementTerms` invalidates only the targeted
    /// agreement and its actual descendants instead of forcing a full-universe recount every 8 s.
    children_of: BTreeMap<Key, BTreeSet<Key>>,
    /// Coalesced parent agreements whose `AgreementTerms` changed since the last recount flush.
    dirty_parents: BTreeSet<Key>,
    /// Last canonical digest seen per parent agreement so identical repeated REST polls skip
    /// descendant tree walks completely.
    last_parent_digest: BTreeMap<Key, [u8; 32]>,
    /// Last seen structural `VenueTermRecord` per term `id` so identical repeated REST polls
    /// (`rest/series/fee_changes`, `rest/markets`, etc.) never trigger full-origin recounts.
    seen_venue_terms: BTreeMap<String, view::VenueTermRecord>,
    /// Per-origin monotonic epoch bumped ONLY when a genuinely new or modified structural
    /// `VenueTermDeclared` arrives for that origin (never cross-contaminating other origins).
    terms_epoch_by_origin: BTreeMap<String, u64>,
    /// Tape between two counts of an origin's books a request labels.
    recount: u64,
    pub census: Census,
}

fn digest_u64(parts: &[&[u8]]) -> u64 {
    let mut h = Sha256::new();
    h.update(b"zstar sample v1");
    for part in parts {
        h.update(part.len().to_le_bytes());
        h.update(part);
    }
    let d: [u8; 32] = h.finalize().into();
    let mut word = [0u8; 8];
    word.copy_from_slice(&d[..8]);
    u64::from_le_bytes(word)
}

impl Sampler {
    /// `horizons` ascending; `budget` books an hour of tape per stratum and horizon; `windows`
    /// ticks per horizon length; a declaration read at tick zero with chance one in
    /// `declared_one_in`. `seed` names the tape.
    pub fn new(
        seed: [u8; 32],
        horizons: &[u64],
        budget: u64,
        windows: u64,
        declared_one_in: u64,
    ) -> Result<Self, String> {
        if budget == 0 || windows == 0 || declared_one_in == 0 {
            return Err("a sample with no budget, no windows or no chance".into());
        }
        let clocks = horizons
            .iter()
            .map(|&horizon| {
                let spacing = horizon / windows;
                if spacing == 0 {
                    return Err(format!("a horizon of {horizon} ns cut into {windows} windows"));
                }
                Ok(Clock {
                    horizon,
                    spacing,
                    next: 0,
                    due: 0,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(Self {
            seed,
            budget,
            declared_one_in,
            clocks,
            run: 0,
            laid: false,
            books: BTreeMap::new(),
            children_of: BTreeMap::new(),
            dirty_parents: BTreeSet::new(),
            last_parent_digest: BTreeMap::new(),
            seen_venue_terms: BTreeMap::new(),
            terms_epoch_by_origin: BTreeMap::new(),
            recount: RECOUNT_NS,
            census: Census::default(),
        })
    }
    /// A run began or ended at `cut`: its books are gone, and the clocks are laid again at the next
    /// run's first transition, under the name of the run that cut begins.
    pub fn interrupt(&mut self, cut: u64) {
        self.books.clear();
        self.run = cut;
        self.laid = false;
    }
    /// The instant of a clock's tick in interval `index` of the monotonic clock.
    fn due(&self, clock: &Clock, index: u64) -> Result<u64, String> {
        let offset = digest_u64(&[
            &self.seed,
            &self.run.to_le_bytes(),
            &clock.horizon.to_le_bytes(),
            &index.to_le_bytes(),
            b"offset",
        ]) % clock.spacing;
        index
            .checked_mul(clock.spacing)
            .and_then(|from| from.checked_add(offset))
            .ok_or_else(|| "a tick past the clock's range".to_owned())
    }
    /// Whether a declaration of `listing` is read at tick zero, with its chance.
    pub fn declared(&mut self, listing: &Key) -> Option<u64> {
        self.census.declarations += 1;
        let draw = digest_u64(&[&self.seed, &listing.0, &listing.1, b"declared"]);
        if draw.is_multiple_of(self.declared_one_in) {
            self.census.declarations_read += 1;
            Some(self.declared_one_in)
        } else {
            None
        }
    }
    fn record_parents(&mut self, child: &Key, params: &[Param]) {
        for param in params {
            if let ParamValue::Agreement { agreement } = &param.value {
                let parent = scoped_key(agreement.id());
                if parent != *child {
                    self.children_of
                        .entry(parent)
                        .or_default()
                        .insert(child.clone());
                }
            }
        }
    }

    fn flush_dirty_parents(&mut self) {
        let roots = std::mem::take(&mut self.dirty_parents);
        if roots.is_empty() {
            return;
        }
        let mut visited = BTreeSet::new();
        let mut stack = Vec::new();
        for root in roots {
            visited.insert(root.clone());
            if let Some(direct) = self.children_of.get(&root) {
                for child in direct {
                    stack.push(child.clone());
                }
            }
        }
        while let Some(node) = stack.pop() {
            if !visited.insert(node.clone()) {
                continue;
            }
            for books in self.books.values_mut() {
                books.mark_dirty(&node);
            }
            if let Some(children) = self.children_of.get(&node) {
                for child in children {
                    if !visited.contains(child) {
                        stack.push(child.clone());
                    }
                }
            }
        }
    }

    /// Track standing books, retirements, and admissibility invalidation signals WITHOUT firing
    /// ticks or running `admit` recounts (used during warmup prior to `--start-wall-ns` so
    /// 60,000-book `resolve_venue_terms` recounts never burn CPU when no rows are emitted).
    pub fn observe_books(&mut self, t: &Transition) {
        let now = t.stamp.monotonic_ns;
        for op in &t.ops {
            if let Op::RetireSessionBooks = op {
                self.books.clear();
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                if let Some(books) = self.books.get_mut(origin) {
                    books.retain(|standing| standing.stream != *stream_id);
                }
            }
            if let Op::RetireSubscription {
                origin, listing, ..
            } = op
            {
                if let Some(books) = self.books.get_mut(origin) {
                    books.remove(&scoped_key(listing.id()));
                }
            }
        }
        for event in t.events() {
            match event {
                Event::BookSnapshot {
                    origin,
                    listing,
                    stream_id,
                    bids,
                    asks,
                    ..
                } => {
                    let non_empty = !bids.is_empty() || !asks.is_empty();
                    self.books.entry(origin.clone()).or_default().upsert(
                        scoped_key(listing.id()),
                        Standing {
                            listing: listing.clone(),
                            stream: *stream_id,
                            changed: now,
                            excluded: None,
                            admitted: false,
                            dirty: true,
                            checked_epoch: 0,
                        },
                        non_empty,
                    );
                }
                Event::BookUpdates {
                    origin,
                    listing,
                    stream_id,
                    updates,
                    ..
                } => {
                    let non_empty = !updates.is_empty();
                    self.books.entry(origin.clone()).or_default().upsert(
                        scoped_key(listing.id()),
                        Standing {
                            listing: listing.clone(),
                            stream: *stream_id,
                            changed: now,
                            excluded: None,
                            admitted: false,
                            dirty: true,
                            checked_epoch: 0,
                        },
                        non_empty,
                    );
                }
                Event::Determination { listing, .. } | Event::SettlementFinalized { listing } => {
                    let key = scoped_key(listing.id());
                    for books in self.books.values_mut() {
                        books.remove(&key);
                    }
                }
                Event::ListingDeclared {
                    listing, params, ..
                } => {
                    let key = scoped_key(listing.id());
                    self.record_parents(&key, params);
                    for books in self.books.values_mut() {
                        books.mark_dirty(&key);
                    }
                }
                Event::LifecycleSignal {
                    target: listing, ..
                } => {
                    let key = scoped_key(listing.id());
                    for books in self.books.values_mut() {
                        books.mark_dirty(&key);
                    }
                }
                Event::AgreementTerms { agreement, params } => {
                    let key = scoped_key(agreement.id());
                    self.record_parents(&key, params);
                    for books in self.books.values_mut() {
                        books.mark_dirty(&key);
                    }
                    if self.children_of.contains_key(&key) {
                        let changed = match event.semantic_guard_digest() {
                            Some((_, digest)) => {
                                let same = self.last_parent_digest.get(&key) == Some(&digest);
                                if !same {
                                    self.last_parent_digest.insert(key.clone(), digest);
                                }
                                !same
                            }
                            None => true,
                        };
                        if changed {
                            self.dirty_parents.insert(key);
                        }
                    }
                }
                Event::VenueTermDeclared(rec) => {
                    if !matches!(rec.rule, view::VenueTermRule::RestingReward(_)) {
                        let changed = match self.seen_venue_terms.get(&rec.id) {
                            Some(existing) if existing == rec => false,
                            Some(_) | None => {
                                self.seen_venue_terms.insert(rec.id.clone(), rec.clone());
                                true
                            }
                        };
                        if changed {
                            let epoch = self
                                .terms_epoch_by_origin
                                .entry(rec.origin.clone())
                                .or_insert(1);
                            *epoch += 1;
                        }
                    }
                }
                Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::CashPosting { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::AccountSourceServed { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::PositionAttested { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::SourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. } => {}
            }
        }
    }

    /// Take the transition's book changes and retirements, then draw what each clock due at it
    /// asks for.
    /// `admit` says whether a request labels a standing book, and if not why
    /// (`markout::Fold::labelable`).
    pub fn step(
        &mut self,
        t: &Transition,
        admit: &mut dyn FnMut(&str, &Agreement) -> Result<(), String>,
    ) -> Result<Vec<Draw>, String> {
        let now = t.stamp.monotonic_ns;
        self.observe_books(t);
        if !self.laid {
            for c in 0..self.clocks.len() {
                let index = now / self.clocks[c].spacing;
                let first = if self.due(&self.clocks[c], index)? < now {
                    index + 1
                } else {
                    index
                };
                self.clocks[c].next = first;
                self.clocks[c].due = self.due(&self.clocks[c], first)?;
            }
            self.laid = true;
        }
        let mut draws = Vec::new();
        let mut fired = false;
        for c in 0..self.clocks.len() {
            let (horizon, spacing, mut index) = {
                let clock = &self.clocks[c];
                (clock.horizon, clock.spacing, clock.next)
            };
            let mut due = self.due(&self.clocks[c], index)?;
            if now < due {
                self.clocks[c].due = due;
                continue;
            }
            if fired {
                *self.census.waited.entry(horizon).or_default() += 1;
                continue;
            }
            // The last tick at or before now is observed; the ones it passes over are counted. One
            // tick falls in each interval, so the last is in now's interval, or in the one before
            // where now's own falls after now: two digests, however long the tape was quiet.
            let here = now / spacing;
            let last = if here > index && self.due(&self.clocks[c], here)? > now {
                here - 1
            } else {
                here
            };
            let passed = last.checked_sub(index).ok_or("a tick before the clock's next")?;
            if passed > 0 {
                *self.census.passed_over.entry(horizon).or_default() += passed;
                index = last;
                due = self.due(&self.clocks[c], last)?;
            }
            fired = true;
            *self.census.ticks.entry(horizon).or_default() += 1;
            draws.extend(self.draw(horizon, spacing, index, due, admit)?);
            self.clocks[c].next = index + 1;
            self.clocks[c].due = self.due(&self.clocks[c], index + 1)?;
        }
        Ok(draws)
    }
    /// One tick's draws: in each stratum of the books a request labelled at their origin's last
    /// count, one block of `m` books at a time, each drawn put to a request's checks again.
    fn draw(
        &mut self,
        horizon: u64,
        spacing: u64,
        index: u64,
        due: u64,
        admit: &mut dyn FnMut(&str, &Agreement) -> Result<(), String>,
    ) -> Result<Vec<Draw>, String> {
        let (seed, run, budget, recount) = (self.seed, self.run, self.budget, self.recount);
        let any_recount_due = !self.dirty_parents.is_empty()
            && self.books.values().any(|books| {
                books
                    .counted
                    .is_none_or(|at| due.checked_sub(at).is_none_or(|ago| ago >= recount))
            });
        if any_recount_due {
            self.flush_dirty_parents();
        }
        let mut out = Vec::new();
        for (origin, books) in &mut self.books {
            let terms_epoch = *self
                .terms_epoch_by_origin
                .entry(origin.clone())
                .or_insert(1);
            // The origin's count, where its last is a count's interval of tape old or it has none.
            // Re-evaluate `admit` ONLY for books that are newly seen, dirtied by a listing or
            // lifecycle event, or older than this origin's `terms_epoch`.
            if books.counted.is_none_or(|at| due.checked_sub(at).is_none_or(|ago| ago >= recount)) {
                let mut checked = 0u64;
                for standing in &mut books.standing {
                    if standing.dirty || standing.checked_epoch != terms_epoch {
                        let verdict = admit(origin, &standing.listing);
                        note(&mut self.census, origin, standing, &verdict, due);
                        standing.admitted = verdict.is_ok();
                        standing.dirty = false;
                        standing.checked_epoch = terms_epoch;
                        checked += 1;
                    }
                }
                books.counted = Some(due);
                self.census.counts += 1;
                self.census.counted += checked;
            }
            // Each book admitted at the count, by whether it changed within the horizon before the
            // tick or since it: the active stratum, then the quiet one.
            let mut strata: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
            for (place, standing) in books.standing.iter().enumerate().filter(|(_, s)| s.admitted) {
                let recent = due
                    .checked_sub(standing.changed)
                    .is_none_or(|ago| ago <= horizon);
                strata[usize::from(!recent)].push(place);
            }
            for (active, stratum) in [(true, &strata[0]), (false, &strata[1])] {
                let n = u128::try_from(stratum.len()).map_err(|_| "a stratum's size")?;
                if n == 0 {
                    continue;
                }
                // m = ceil(n · hour / (budget · spacing)), at least one.
                let per = u128::from(budget) * u128::from(spacing);
                let m = (n * HOUR_NS).div_ceil(per).max(1);
                let m = u64::try_from(m).map_err(|_| "a chance past one in 2^64")?;
                let blocks = stratum
                    .len()
                    .div_ceil(usize::try_from(m).map_err(|_| "a chance past this machine's")?);
                for block in 0..blocks {
                    let block_u = u64::try_from(block).map_err(|_| "a block's index")?;
                    let offset = digest_u64(&[
                        &seed,
                        &run.to_le_bytes(),
                        &horizon.to_le_bytes(),
                        &index.to_le_bytes(),
                        origin.as_bytes(),
                        &[u8::from(active)],
                        &block_u.to_le_bytes(),
                    ]) % m;
                    let place = block_u
                        .checked_mul(m)
                        .and_then(|first| first.checked_add(offset))
                        .ok_or("a place past 2^64")?;
                    let drawn = match usize::try_from(place) {
                        Ok(p) => stratum.get(p).copied(),
                        Err(_) => None,
                    };
                    let Some(standing) = drawn.and_then(|at| books.standing.get_mut(at)) else {
                        continue;
                    };
                    // Admitted at the count; a request labels it now, or it is not issued.
                    let verdict = admit(origin, &standing.listing);
                    note(&mut self.census, origin, standing, &verdict, due);
                    if let Err(reason) = verdict {
                        standing.admitted = false;
                        *self.census.dropped.entry(format!("{origin}: {reason}")).or_default() += 1;
                        continue;
                    }
                    *self.census.drawn_by_origin.entry(origin.clone()).or_default() += 1;
                    out.push(Draw {
                        origin: origin.clone(),
                        listing: standing.listing.clone(),
                        horizon,
                        one_in: m,
                    });
                }
            }
        }
        *self.census.drawn.entry(horizon).or_default() +=
            u64::try_from(out.len()).map_err(|_| "a count of draws")?;
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every book's chance at a tick is exactly one in `m`: over every offset a block's digest can
    /// take, each book of a stratum is drawn in exactly one, whatever the stratum's size, and a
    /// block past the stratum's end draws nothing.
    #[test]
    fn a_block_draws_each_of_its_books_at_one_offset_in_m() {
        for (n, m) in [(1usize, 1u64), (7, 3), (9, 3), (10, 4), (3, 10)] {
            let mut drawn = vec![0u64; n];
            let blocks = n.div_ceil(usize::try_from(m).unwrap());
            for block in 0..blocks {
                for offset in 0..m {
                    let place = usize::try_from(u64::try_from(block).unwrap() * m + offset).unwrap();
                    if place < n {
                        drawn[place] += 1;
                    }
                }
            }
            assert!(drawn.iter().all(|&times| times == 1), "n={n} m={m}: {drawn:?}");
        }
    }

    /// The books of three listings, all standing on Kalshi since the clock's start.
    fn three_books(sampler: &mut Sampler) {
        use exact::name::Scoped;
        let books = sampler.books.entry("kalshi".into()).or_default();
        for code in [&b"A"[..], b"B", b"C"] {
            let listing = Agreement::of(Scoped::of(b"kalshi", code));
            books.upsert(
                scoped_key(listing.id()),
                Standing {
                    listing,
                    stream: 1,
                    changed: 0,
                    excluded: None,
                    admitted: false,
                    dirty: true,
                    checked_epoch: 0,
                },
                true,
            );
        }
    }
    fn at(step: u64) -> Transition {
        Transition {
            cut: step,
            stamp: view::Stamp {
                wall_ns: step * 50,
                monotonic_ns: step * 50,
            },
            ops: Vec::new(),
        }
    }

    /// A stratum holds only the books a request labelled at their origin's last count: a book a
    /// request refuses is never drawn, the chance a draw states is one in `m` over the books
    /// admitted at the count, a book admitted later joins at the next count, and the census holds
    /// that book once, under the reason it was first refused, and counts its admission.
    #[test]
    fn a_stratum_holds_only_books_a_request_labels() {
        let horizon = 1_000u64;
        let spacing = horizon / 4;
        // One book of a stratum an interval: m is the stratum's size, one draw a tick.
        let budget = u64::try_from(HOUR_NS / u128::from(spacing)).unwrap();
        let mut sampler = Sampler::new([7; 32], &[horizon], budget, 4, 1).unwrap();
        sampler.recount = 1_000;
        sampler.interrupt(0);
        three_books(&mut sampler);
        let mut drawn = BTreeMap::<Vec<u8>, u64>::new();
        let mut joined = false;
        for step in 0..400u64 {
            let declared = step >= 200;
            let mut transition = at(step);
            if step == 200 {
                use exact::name::{Scoped, Source};
                transition.ops.push(Op::Apply {
                    event: Event::ListingDeclared {
                        listing: Agreement::of(Scoped::of(b"kalshi", b"B")),
                        constituting_source: Source::of(Scoped::of(b"kalshi", b"catalog")),
                        params: Vec::new(),
                        legs: Vec::new(),
                    },
                    sequenced: false,
                    sending_wall_ns: None,
                });
            }
            let mut admit = |_: &str, l: &Agreement| -> Result<(), String> {
                if l.id().code() == b"B" && !declared {
                    Err("no declaration".into())
                } else {
                    Ok(())
                }
            };
            for draw in sampler.step(&transition, &mut admit).unwrap() {
                if declared {
                    assert!([2, 3].contains(&draw.one_in), "one in m over the frame, at {step}");
                } else {
                    assert_eq!(draw.one_in, 2, "one in m over the books admitted, at {step}");
                    assert!(draw.listing.id().code() != b"B", "a refused book drawn at {step}");
                }
                joined |= draw.one_in == 3;
                *drawn.entry(draw.listing.id().code().to_vec()).or_default() += 1;
            }
        }
        assert!(joined, "the book declared joins the frame at a later count");
        assert!(drawn.get(&b"B"[..]).is_some_and(|n| *n > 0), "admitted, it is drawn: {drawn:?}");
        let excluded = &sampler.census.excluded["kalshi"]["no declaration"];
        assert_eq!((excluded.books, excluded.admitted_later), (1, 1));
        assert_eq!(excluded.examples, vec!["B".to_owned()]);
        assert!(excluded.longest_ns > 0 && excluded.waited_ns == u128::from(excluded.longest_ns));
        assert!(sampler.census.dropped.is_empty() && sampler.census.counts > 1);
    }

    /// A book admitted at a count and refused before the next is not issued when drawn: the draw is
    /// dropped and counted by its reason, and the book leaves the frame.
    #[test]
    fn a_book_refused_since_its_count_is_dropped_when_drawn() {
        let horizon = 1_000u64;
        let budget = u64::try_from(HOUR_NS / u128::from(horizon / 4)).unwrap();
        let mut sampler = Sampler::new([7; 32], &[horizon], budget, 4, 1).unwrap();
        sampler.interrupt(0);
        three_books(&mut sampler);
        let mut after = 0u64;
        for step in 0..400u64 {
            let fixed = step >= 100;
            let mut admit = |_: &str, l: &Agreement| -> Result<(), String> {
                if l.id().code() == b"C" && fixed {
                    Err("a fixed listing".into())
                } else {
                    Ok(())
                }
            };
            for draw in sampler.step(&at(step), &mut admit).unwrap() {
                assert!(!(fixed && draw.listing.id().code() == b"C"), "a refused book issued at {step}");
                after += u64::from(fixed);
            }
        }
        // One count, at the first tick: 8 s of tape never pass here.
        assert_eq!(sampler.census.counts, 1);
        assert_eq!(sampler.census.dropped["kalshi: a fixed listing"], 1, "{:?}", sampler.census.dropped);
        assert!(after > 0, "the others are drawn on");
    }

    /// A quiet stretch of the tape costs two digests, not one a tick: every interval it spans
    /// holds exactly one tick, and each due by now is observed or counted as passed over.
    #[test]
    fn a_quiet_stretch_counts_its_ticks_without_walking_them() {
        let mut sampler = Sampler::new([7; 32], &[1_000], 1, 4, 1).unwrap();
        let at = |cut: u64, ns: u64| Transition {
            cut,
            stamp: view::Stamp {
                wall_ns: ns,
                monotonic_ns: ns,
            },
            ops: Vec::new(),
        };
        sampler.step(&at(0, 0), &mut |_, _| Ok(())).unwrap();
        // 4 · 10^12 intervals of 250 ns: walked a tick at a time, this step would not end.
        let quiet = 1_000_000_000_000_000u64;
        sampler.step(&at(1, quiet), &mut |_, _| Ok(())).unwrap();
        let seen = sampler.census.ticks[&1_000] + sampler.census.passed_over[&1_000];
        assert!((quiet / 250..=quiet / 250 + 1).contains(&seen), "{seen}");
        assert!(sampler.census.ticks[&1_000] <= 2);
    }

    /// The clocks: a tick is observed at the first transition at or after its instant, a quiet
    /// stretch's passed-over ticks are counted, and two clocks never tick at one transition.
    #[test]
    fn ticks_fall_once_an_interval_and_never_two_at_one_transition() {
        let mut sampler = Sampler::new([7; 32], &[1_000, 60_000], 1, 4, 1).unwrap();
        let mut ticks = BTreeMap::<u64, u64>::new();
        let mut at_once = 0;
        for step in 0..2_000u64 {
            let t = Transition {
                cut: step,
                stamp: view::Stamp {
                    wall_ns: step * 50,
                    monotonic_ns: step * 50,
                },
                ops: Vec::new(),
            };
            let before = sampler.census.ticks.clone();
            sampler.step(&t, &mut |_, _| Ok(())).unwrap();
            let fired = sampler
                .census
                .ticks
                .iter()
                .filter(|(h, n)| before.get(*h).is_none_or(|b| b < *n))
                .count();
            assert!(fired <= 1);
            at_once += u64::from(fired == 1);
            ticks = sampler.census.ticks.clone();
        }
        // 100,000 ns of clock: 400 intervals of the first horizon's 250 ns, 6 of the second's
        // 15,000 ns, less what waited past the end.
        let passed: u64 = sampler.census.passed_over.get(&1_000).copied().into_iter().sum();
        let first = ticks[&1_000] + passed;
        assert!((398..=400).contains(&first), "{first}");
        assert!((5..=7).contains(&ticks[&60_000]), "{:?}", ticks);
        assert_eq!(at_once, ticks.values().sum::<u64>());
    }

    /// `AgreementTerms` for an unrelated agreement must not force a global recount of standing
    /// books, while `AgreementTerms` on a declared parent agreement must dirty its descendant
    /// listing so it joins the frame on the next recount.
    #[test]
    fn agreement_terms_dirtied_only_targeted_listing_and_descendants_not_all_books() {
        use exact::name::{Quantity, Scoped, Source};

        let horizon = 1_000u64;
        let budget = u64::try_from(HOUR_NS / u128::from(horizon / 4)).unwrap();
        let mut sampler = Sampler::new([7; 32], &[horizon], budget, 4, 1).unwrap();
        sampler.recount = 1_000;
        sampler.interrupt(0);
        three_books(&mut sampler);

        let parent = Agreement::of(Scoped::of(b"kalshi", b"PARENT-SERIES"));
        let unrelated = Agreement::of(Scoped::of(b"kalshi", b"UNRELATED-MKT"));

        // Link B -> PARENT-SERIES on initial declaration at step 0, then advance through first tick.
        let mut t0 = at(0);
        t0.ops.push(Op::Apply {
            event: Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"kalshi", b"B")),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"catalog")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"series")),
                    value: ParamValue::Agreement {
                        agreement: parent.clone(),
                    },
                }],
                legs: Vec::new(),
            },
            sequenced: false,
            sending_wall_ns: None,
        });
        let mut admit = |_: &str, l: &Agreement| -> Result<(), String> {
            if l.id().code() == b"B" {
                Err("missing_listing_terms".into())
            } else {
                Ok(())
            }
        };
        let _ = sampler.step(&t0, &mut admit).unwrap();
        for step in 1..10u64 {
            let _ = sampler.step(&at(step), &mut admit).unwrap();
        }
        assert_eq!(sampler.census.counts, 1);
        assert_eq!(sampler.census.counted, 3, "initial count checks all 3 books");

        // Advance past recount interval (1000 ns = 20 steps) with unrelated AgreementTerms:
        // counts increments, but zero books are re-evaluated.
        let mut t_unrelated = at(15);
        t_unrelated.ops.push(Op::Apply {
            event: Event::AgreementTerms {
                agreement: unrelated,
                params: Vec::new(),
            },
            sequenced: false,
            sending_wall_ns: None,
        });
        let _ = sampler.step(&t_unrelated, &mut admit).unwrap();
        for step in 16..45u64 {
            let _ = sampler.step(&at(step), &mut admit).unwrap();
        }
        assert!(sampler.census.counts >= 2);
        assert_eq!(
            sampler.census.counted, 3,
            "unrelated AgreementTerms must not invalidate standing books"
        );

        // Now deliver AgreementTerms on PARENT-SERIES: ONLY descendant B is dirtied (+1).
        let mut t_parent = at(45);
        t_parent.ops.push(Op::Apply {
            event: Event::AgreementTerms {
                agreement: parent,
                params: Vec::new(),
            },
            sequenced: false,
            sending_wall_ns: None,
        });
        let mut admit_after = |_: &str, _: &Agreement| -> Result<(), String> { Ok(()) };
        let _ = sampler.step(&t_parent, &mut admit_after).unwrap();
        for step in 46..85u64 {
            let _ = sampler.step(&at(step), &mut admit_after).unwrap();
        }
        assert_eq!(
            sampler.census.counted, 4,
            "parent AgreementTerms must dirty only its descendant B, not A or C"
        );
        let excluded = &sampler.census.excluded["kalshi"]["missing_listing_terms"];
        assert_eq!((excluded.books, excluded.admitted_later), (1, 1));
    }
}
