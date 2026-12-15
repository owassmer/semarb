//! Which (listing, instant) pairs Z* reads at each horizon (`latent/HORIZONS.md`, section 1).
//!
//! Every listing with a standing book that a request labels (`markout::Fold::labelable`: its
//! declaration, its book and its venue's terms resolve), at every instant of a run, is the
//! population. A book a request would refuse is no member of any stratum, and the census states
//! each one, by the reason, and whether it was admitted later. For each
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
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use view::{scoped_key, Event, Key, Op, Transition};

// classified(wire_fact): nanoseconds in an hour, the unit budgets are stated per
const HOUR_NS: u128 = 3_600_000_000_000;

/// One draw: a book to read, at a horizon, with its chance.
pub(super) struct Draw {
    pub origin: String,
    pub listing: Agreement,
    pub horizon: u64,
    pub one_in: u64,
}

/// What sampling did, as the report states it.
#[derive(Default, serde::Serialize)]
pub(super) struct Census {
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
    /// Declarations read at tick zero, of those declared.
    pub declarations_read: u64,
    pub declarations: u64,
}

/// Books not admitted for one reason: each book once, under the reason it was first not admitted;
/// those admitted later, with the time from first not admitted to admitted, in all and at most;
/// and the codes of the first few.
#[derive(Default, serde::Serialize)]
pub(super) struct Excluded {
    pub books: u64,
    pub admitted_later: u64,
    pub waited_ns: u128,
    pub longest_ns: u64,
    pub examples: Vec<String>,
}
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
}

/// Each origin's standing books, in a place each so a block of them can be named in constant time.
#[derive(Default)]
struct Books {
    keys: Vec<Key>,
    standing: Vec<Standing>,
    at: BTreeMap<Key, usize>,
}
impl Books {
    fn upsert(&mut self, key: Key, standing: Standing) {
        match self.at.get(&key) {
            Some(&place) => {
                let excluded = self.standing[place].excluded.take();
                self.standing[place] = Standing { excluded, ..standing };
            }
            None => {
                self.at.insert(key.clone(), self.keys.len());
                self.keys.push(key);
                self.standing.push(standing);
            }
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

pub(super) struct Sampler {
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
    pub(super) fn new(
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
            census: Census::default(),
        })
    }
    /// A run began or ended at `cut`: its books are gone, and the clocks are laid again at the next
    /// run's first transition, under the name of the run that cut begins.
    pub(super) fn interrupt(&mut self, cut: u64) {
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
    pub(super) fn declared(&mut self, listing: &Key) -> Option<u64> {
        self.census.declarations += 1;
        let draw = digest_u64(&[&self.seed, &listing.0, &listing.1, b"declared"]);
        if draw.is_multiple_of(self.declared_one_in) {
            self.census.declarations_read += 1;
            Some(self.declared_one_in)
        } else {
            None
        }
    }
    /// Take the transition's book changes and retirements, then draw what each clock due at it
    /// asks for.
    /// `admit` says whether a request labels a standing book, and if not why
    /// (`markout::Fold::labelable`).
    pub(super) fn step(
        &mut self,
        t: &Transition,
        admit: &mut dyn FnMut(&str, &Agreement) -> Result<(), String>,
    ) -> Result<Vec<Draw>, String> {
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
            if let Event::BookSnapshot {
                origin,
                listing,
                stream_id,
                ..
            }
            | Event::BookUpdates {
                origin,
                listing,
                stream_id,
                ..
            } = event
            {
                self.books.entry(origin.clone()).or_default().upsert(
                    scoped_key(listing.id()),
                    Standing {
                        listing: listing.clone(),
                        stream: *stream_id,
                        changed: now,
                        excluded: None,
                    },
                );
            }
            if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } =
                event
            {
                let key = scoped_key(listing.id());
                for books in self.books.values_mut() {
                    books.remove(&key);
                }
            }
        }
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
    /// One tick's draws: in each stratum of the books a request labels, one block of `m` books at
    /// a time.
    fn draw(
        &mut self,
        horizon: u64,
        spacing: u64,
        index: u64,
        due: u64,
        admit: &mut dyn FnMut(&str, &Agreement) -> Result<(), String>,
    ) -> Result<Vec<Draw>, String> {
        let (seed, run, budget) = (self.seed, self.run, self.budget);
        let mut out = Vec::new();
        for (origin, books) in &mut self.books {
            // Each book a request labels, by whether it changed within the horizon before the
            // tick or since it: the active stratum, then the quiet one.
            let mut strata: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
            for (place, standing) in books.standing.iter_mut().enumerate() {
                let verdict = admit(origin, &standing.listing);
                note(&mut self.census, origin, standing, &verdict, due);
                if verdict.is_ok() {
                    let recent = due
                        .checked_sub(standing.changed)
                        .is_none_or(|ago| ago <= horizon);
                    strata[usize::from(!recent)].push(place);
                }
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
                        Ok(p) => stratum.get(p),
                        Err(_) => None,
                    };
                    let Some(standing) = drawn.and_then(|&at| books.standing.get(at)) else {
                        continue;
                    };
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

    /// A stratum holds only the books a request labels: a book a request would refuse is never
    /// drawn, the chance a draw states is one in `m` over the books admitted, and the census holds
    /// that book once, under the reason it was first refused, and counts it once it is admitted.
    #[test]
    fn a_stratum_holds_only_books_a_request_labels() {
        use exact::name::Scoped;
        let horizon = 1_000u64;
        let spacing = horizon / 4;
        // One book of a stratum an interval: m is the stratum's size, one draw a tick.
        let budget = u64::try_from(HOUR_NS / u128::from(spacing)).unwrap();
        let mut sampler = Sampler::new([7; 32], &[horizon], budget, 4, 1).unwrap();
        sampler.interrupt(0);
        let listing = |code: &[u8]| Agreement::of(Scoped::of(b"kalshi", code));
        let books = sampler.books.entry("kalshi".into()).or_default();
        for code in [&b"A"[..], b"B", b"C"] {
            books.upsert(
                scoped_key(listing(code).id()),
                Standing {
                    listing: listing(code),
                    stream: 1,
                    changed: 0,
                    excluded: None,
                },
            );
        }
        let at = |step: u64| Transition {
            cut: step,
            stamp: view::Stamp {
                wall_ns: step * 50,
                monotonic_ns: step * 50,
            },
            ops: Vec::new(),
        };
        let mut drawn = BTreeMap::<Vec<u8>, u64>::new();
        for step in 0..400u64 {
            let declared = step >= 200;
            let mut admit = |_: &str, l: &Agreement| -> Result<(), String> {
                if l.id().code() == b"B" && !declared {
                    Err("no declaration".into())
                } else {
                    Ok(())
                }
            };
            for draw in sampler.step(&at(step), &mut admit).unwrap() {
                let admitted = if declared { 3 } else { 2 };
                assert_eq!(draw.one_in, admitted, "one in m over the books admitted, at {step}");
                assert!(declared || draw.listing.id().code() != b"B", "a refused book drawn at {step}");
                *drawn.entry(draw.listing.id().code().to_vec()).or_default() += 1;
            }
        }
        assert!(drawn.get(&b"B"[..]).is_some_and(|n| *n > 0), "admitted, it is drawn: {drawn:?}");
        assert!(drawn.get(&b"A"[..]).is_some_and(|n| *n > 0));
        let excluded = &sampler.census.excluded["kalshi"]["no declaration"];
        assert_eq!((excluded.books, excluded.admitted_later), (1, 1));
        assert_eq!(excluded.examples, vec!["B".to_owned()]);
        assert!(excluded.longest_ns > 0 && excluded.waited_ns == u128::from(excluded.longest_ns));
        assert!(sampler.census.refused.is_empty());
    }

    /// A tick's instant is a function of the clock, the tape and the run, not of where a reading
    /// began: a sampler that starts reading later ticks at exactly the transitions an earlier one
    /// does, once both are past one of its longest intervals. So a shard of a tape draws what one
    /// pass over it draws. Started from another run's name, the same reading ticks elsewhere.
    #[test]
    fn a_later_start_ticks_where_an_earlier_one_does() {
        let horizons = [1_000, 60_000];
        let fired = |s: &mut Sampler, t: &Transition| -> Vec<u64> {
            let before = s.census.ticks.clone();
            s.step(t, &mut |_, _| Ok(())).unwrap();
            s.census
                .ticks
                .iter()
                .filter(|(h, n)| before.get(*h).is_none_or(|b| b < *n))
                .map(|(h, _)| *h)
                .collect()
        };
        let at = |step: u64| Transition {
            cut: step,
            stamp: view::Stamp {
                wall_ns: step * 50,
                monotonic_ns: step * 50,
            },
            ops: Vec::new(),
        };
        let mut early = Sampler::new([7; 32], &horizons, 1, 4, 1).unwrap();
        let mut late = Sampler::new([7; 32], &horizons, 1, 4, 1).unwrap();
        let mut other = Sampler::new([7; 32], &horizons, 1, 4, 1).unwrap();
        early.interrupt(3);
        late.interrupt(3);
        other.interrupt(4);
        // The late reader starts at 50,000 ns; the longest interval is 15,000 ns.
        let (start, settled) = (1_000u64, 1_300u64);
        let (mut compared, mut differ) = (0, 0);
        for step in 0..4_000u64 {
            let a = fired(&mut early, &at(step));
            if step >= start {
                let b = fired(&mut late, &at(step));
                let c = fired(&mut other, &at(step));
                if step >= settled {
                    assert_eq!(a, b, "at transition {step}");
                    compared += u64::from(!a.is_empty());
                    differ += u64::from(a != c);
                }
            }
        }
        assert!(compared > 100, "{compared}");
        assert!(differ > 0, "another run's name draws other instants");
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
}
