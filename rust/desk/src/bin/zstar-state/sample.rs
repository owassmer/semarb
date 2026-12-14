//! Which (listing, instant) pairs Z* reads at each horizon (`latent/HORIZONS.md`, section 1).
//!
//! Every listing with a standing book, at every instant of a run, is the population. For each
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
    /// Draws the panel refused, by its reason.
    pub refused: BTreeMap<String, u64>,
    /// Declarations read at tick zero, of those declared.
    pub declarations_read: u64,
    pub declarations: u64,
}

struct Clock {
    horizon: u64,
    spacing: u64,
    /// The next tick's index in this run, and its instant.
    next: u64,
    due: u64,
}

/// A standing book: its listing, the stream it stands on, and when it last changed.
struct Standing {
    listing: Agreement,
    stream: u64,
    changed: u64,
}

/// Each origin's standing books, indexable so a block of them can be named in constant time.
#[derive(Default)]
struct Books {
    keys: Vec<Key>,
    at: BTreeMap<Key, (usize, Standing)>,
}
impl Books {
    fn upsert(&mut self, key: Key, standing: Standing) {
        match self.at.get_mut(&key) {
            Some((_, held)) => *held = standing,
            None => {
                self.at.insert(key.clone(), (self.keys.len(), standing));
                self.keys.push(key);
            }
        }
    }
    fn remove(&mut self, key: &Key) {
        let Some((place, _)) = self.at.remove(key) else {
            return;
        };
        self.keys.swap_remove(place);
        if let Some(moved) = self.keys.get(place) {
            if let Some((at, _)) = self.at.get_mut(moved) {
                *at = place;
            }
        }
    }
    fn retain(&mut self, keep: impl Fn(&Standing) -> bool) {
        let gone: Vec<Key> = self
            .at
            .iter()
            .filter(|(_, (_, standing))| !keep(standing))
            .map(|(key, _)| key.clone())
            .collect();
        for key in gone {
            self.remove(&key);
        }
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
    pub(super) fn step(&mut self, t: &Transition) -> Result<Vec<Draw>, String> {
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
            // The last tick at or before now is observed; the ones it passes over are counted.
            loop {
                let later = self.due(&self.clocks[c], index + 1)?;
                if later > now {
                    break;
                }
                *self.census.passed_over.entry(horizon).or_default() += 1;
                index += 1;
                due = later;
            }
            fired = true;
            *self.census.ticks.entry(horizon).or_default() += 1;
            draws.extend(self.draw(horizon, spacing, index, due)?);
            self.clocks[c].next = index + 1;
            self.clocks[c].due = self.due(&self.clocks[c], index + 1)?;
        }
        Ok(draws)
    }
    /// One tick's draws: in each stratum, one block of `m` books at a time.
    fn draw(&mut self, horizon: u64, spacing: u64, index: u64, due: u64) -> Result<Vec<Draw>, String> {
        let mut out = Vec::new();
        for (origin, books) in &self.books {
            for active in [true, false] {
                let stratum: Vec<&Key> = books
                    .keys
                    .iter()
                    .filter(|key| {
                        books
                            .at
                            .get(*key)
                            .is_some_and(|(_, standing)| {
                                // Changed within the horizon before the tick, or since it.
                                let recent = due
                                    .checked_sub(standing.changed)
                                    .is_none_or(|ago| ago <= horizon);
                                recent == active
                            })
                    })
                    .collect();
                let n = u128::try_from(stratum.len()).map_err(|_| "a stratum's size")?;
                if n == 0 {
                    continue;
                }
                // m = ceil(n · hour / (budget · spacing)), at least one.
                let per = u128::from(self.budget) * u128::from(spacing);
                let m = (n * HOUR_NS).div_ceil(per).max(1);
                let m = u64::try_from(m).map_err(|_| "a chance past one in 2^64")?;
                let blocks = stratum
                    .len()
                    .div_ceil(usize::try_from(m).map_err(|_| "a chance past this machine's")?);
                for block in 0..blocks {
                    let block_u = u64::try_from(block).map_err(|_| "a block's index")?;
                    let offset = digest_u64(&[
                        &self.seed,
                        &self.run.to_le_bytes(),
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
                let key = match usize::try_from(place) {
                    Ok(p) => stratum.get(p),
                    Err(_) => None,
                };
                    let Some(key) = key else {
                        continue;
                    };
                    let Some((_, standing)) = books.at.get(*key) else {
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

    /// A tick's instant is a function of the clock, the tape and the run, not of where a reading
    /// began: a sampler that starts reading later ticks at exactly the transitions an earlier one
    /// does, once both are past one of its longest intervals. So a shard of a tape draws what one
    /// pass over it draws. Started from another run's name, the same reading ticks elsewhere.
    #[test]
    fn a_later_start_ticks_where_an_earlier_one_does() {
        let horizons = [1_000, 60_000];
        let fired = |s: &mut Sampler, t: &Transition| -> Vec<u64> {
            let before = s.census.ticks.clone();
            s.step(t).unwrap();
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
            sampler.step(&t).unwrap();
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
