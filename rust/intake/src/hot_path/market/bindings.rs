//! Compile the guards in an authorized order and its required liquidity into projections
//! on the ordered market feed. Slot numbers are local to a file and to its writer run.
use super::{units, Cursor, Depth, Publication, NO_VALID_TIME};
use crate::hot_path::{Authorization, Change, Condition, Reactor, Region, State, Trigger};
use exact::num::{Int, Sign, Q};
use std::collections::BTreeMap;
use std::ops::RangeInclusive;
use tape::shm::{
    cells::{CellRead, PreparedBook, SeriesValue},
    changes::Made,
};
use view::{scoped_key, Act, Decimal64, GuardSource, Key, MarketRead, OrderRequest, QuoteGuard};

// classified(wire_fact): decimal cell precision is twelve fractional digits
const CELL_SCALE: u8 = 12;

fn int_i128(i: &Int) -> Result<i128, &'static str> {
    match i {
        Int::Zero => Ok(0),
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): i128 holds at most two 64-bit magnitude limbs
            if m.limb_len() > 2 {
                return Err("an integer out of range");
            }
            let v = u128::from(m.limb_at(0)) | (u128::from(m.limb_at(1)) << 64);
            let v = i128::try_from(v).map_err(|_| "an integer out of range")?;
            Ok(match sign {
                Sign::Pos => v,
                Sign::Neg => -v,
            })
        }
    }
}

mod live;
pub use live::Live;

/// The initial sequence is the even seqlock value of the observation used for pricing.
/// A series' valid interval includes the publisher's clock uncertainty, when required.
#[derive(Clone)]
pub enum Input {
    Book {
        epoch: u64,
    },
    Series {
        stream_label: String,
        valid: Option<RangeInclusive<u64>>,
    },
}

impl Input {
    pub fn series(
        stream_label: String,
        valid_at: Option<&exact::instant::UtcInstant>,
    ) -> Result<Self, &'static str> {
        let valid = valid_at
            .map(|at| {
                let lower = u64::try_from(int_i128(at.ticks_ns())?)
                    .map_err(|_| "measurement time outside the publisher clock")?;
                Ok::<_, &'static str>(lower..=u64::MAX)
            })
            .transpose()?;
        Ok(Self::Series {
            stream_label,
            valid,
        })
    }
}

#[derive(Clone)]
pub struct Dependency {
    pub source: GuardSource,
    pub publication: Publication,
    pub sequence: u64,
    pub input: Input,
    pub max_age_ns: u64,
}

impl Dependency {
    pub fn to_market_read(&self) -> MarketRead {
        let (stream_label, epoch, valid_ns) = match &self.input {
            Input::Book { epoch } => (None, Some(*epoch), None),
            Input::Series {
                stream_label,
                valid,
            } => (
                Some(stream_label.clone()),
                None,
                valid.as_ref().map(|range| *range.start()),
            ),
        };
        MarketRead {
            source: self.source.clone(),
            stream_label,
            run: self.publication.run,
            slot: self.publication.slot,
            cell_sequence: self.sequence,
            epoch,
            stream_id: self.publication.stream_id,
            generation: self.publication.generation,
            version: self.publication.version,
            cut: self.publication.cut,
            stamp: self.publication.stamp,
            valid_ns,
            max_age_ns: self.max_age_ns,
        }
    }

    pub fn from_market_read(read: &MarketRead) -> Result<Self, &'static str> {
        let input = match &read.source {
            GuardSource::Book { .. } => match (read.epoch, &read.stream_label) {
                (Some(epoch), None) => Input::Book { epoch },
                (Some(_), Some(_)) | (None, Some(_) | None) => {
                    return Err("malformed market dependency");
                }
            },
            GuardSource::Stream { .. } => match (read.epoch, &read.stream_label) {
                (None, Some(stream_label)) => Input::Series {
                    stream_label: stream_label.clone(),
                    valid: read.valid_ns.map(|lower| lower..=u64::MAX),
                },
                (Some(_), Some(_) | None) | (None, None) => {
                    return Err("malformed market dependency");
                }
            },
        };
        Ok(Self {
            source: read.source.clone(),
            publication: Publication {
                run: read.run,
                slot: read.slot,
                stream_id: read.stream_id,
                generation: read.generation,
                version: read.version,
                cut: read.cut,
                stamp: read.stamp,
            },
            sequence: read.cell_sequence,
            input,
            max_age_ns: read.max_age_ns,
        })
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Source {
    Book(String, Key),
    Series(Key, Key),
}

impl Source {
    pub fn of(source: &GuardSource) -> Self {
        match source {
            GuardSource::Book { origin, listing } => {
                Self::Book(origin.clone(), scoped_key(listing.id()))
            }
            GuardSource::Stream { party, quantity } => {
                Self::Series(scoped_key(party.id()), scoped_key(quantity.id()))
            }
        }
    }
}

pub enum Update<'a> {
    Book(Publication, &'a CellRead),
    Published(Publication, &'a CellRead, &'a PreparedBook, Made),
    Series(Publication, &'a SeriesValue),
    WithdrawBook(Publication),
    WithdrawSeries(Publication),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Book(u32),
    Series(u32),
}

impl Update<'_> {
    fn address(&self) -> (Slot, Publication) {
        match self {
            Self::Book(p, _) | Self::Published(p, ..) | Self::WithdrawBook(p) => {
                (Slot::Book(p.slot), *p)
            }
            Self::Series(p, _) | Self::WithdrawSeries(p) => (Slot::Series(p.slot), *p),
        }
    }
}

struct Band {
    low: Option<i128>,
    high: Option<i128>,
}

impl Band {
    fn compile(guard: &QuoteGuard) -> Result<Self, &'static str> {
        // A partial fixing can leave a rational threshold, e.g. a sum divided by
        // three missing samples. For integer x, x >= a iff x >= -floor(-a).
        // classified(wire_fact): decimal cell precision is a power of ten
        let scale = Q::from_u64(10u64.pow(u32::from(CELL_SCALE)));
        let floor = |q: &Q| int_i128(&q.mul(&scale).floored().floor);
        let ceiling = |q: &Q| floor(&q.neg()).map(|v| -v);
        Ok(Self {
            low: guard.low.as_ref().map(ceiling).transpose()?,
            high: guard.high.as_ref().map(floor).transpose()?,
        })
    }

    fn contains(&self, bid: Option<Decimal64>, ask: Option<Decimal64>) -> Option<bool> {
        let scaled = |x: Decimal64| units(i128::from(x.units), x.scale, CELL_SCALE);
        if let Some(low) = self.low {
            if scaled(bid?)? < low {
                return Some(false);
            }
        }
        if let Some(high) = self.high {
            if scaled(ask?)? > high {
                return Some(false);
            }
        }
        Some(true)
    }

    fn book(&self, cell: &CellRead) -> Option<bool> {
        let best = |levels: &[(i64, i64)], scale| {
            let &(units, size) = levels.first()?;
            (size > 0).then_some(Decimal64 { units, scale })
        };
        self.contains(
            best(&cell.bids, cell.bid_scales.0),
            best(&cell.asks, cell.ask_scales.0),
        )
    }
}

enum Projection {
    Depth {
        epoch: u64,
        depth: Depth,
    },
    Touch {
        epoch: u64,
        band: Band,
    },
    Series {
        valid: Option<RangeInclusive<u64>>,
        band: Band,
    },
}

struct Subscription {
    cursor: Cursor,
    projection: Projection,
    condition: Condition,
    witness: usize,
    initialized: bool,
}

impl Subscription {
    fn read(&mut self, p: Publication, update: &Update<'_>, witness: &mut MarketRead) -> Change {
        let cursor = &mut self.cursor;
        let mut change = match (&self.projection, update) {
            (Projection::Depth { epoch, depth }, Update::Book(_, cell)) => {
                cursor.depth(p, cell, *epoch, depth)
            }
            (Projection::Depth { epoch, depth }, Update::Published(_, cell, mapping, made)) => {
                cursor.book(p, cell, *epoch, |book| {
                    depth.published(book, mapping, *made)
                })
            }
            (
                Projection::Touch { epoch, band },
                Update::Book(_, cell) | Update::Published(_, cell, ..),
            ) => cursor.book(p, cell, *epoch, |book| band.book(book)),
            (Projection::Series { valid, band }, Update::Series(_, cell)) => {
                let mut read = cursor.series(p, cell, cell.scale, valid.clone());
                let number = Decimal64 {
                    units: cell.value,
                    scale: cell.scale,
                };
                read.value = read
                    .value
                    .and_then(|_| band.contains(Some(number), Some(number)))
                    .map(i128::from);
                read
            }
            (Projection::Depth { .. } | Projection::Touch { .. }, Update::WithdrawBook(_))
            | (Projection::Series { .. }, Update::WithdrawSeries(_)) => {
                cursor.project(p, 0, 0, p.stamp, None)
            }
            (
                Projection::Depth { .. } | Projection::Touch { .. },
                Update::Series(..) | Update::WithdrawSeries(_),
            )
            | (
                Projection::Series { .. },
                Update::Book(..) | Update::Published(..) | Update::WithdrawBook(_),
            ) => {
                unreachable!("slot namespaces are disjoint")
            }
        };
        if p.stream_id != witness.stream_id
            || (!self.initialized && (p.cut != self.condition.min_cut || p.stamp != witness.stamp))
        {
            change.value = None;
        }
        if change.value.is_some() {
            self.initialized = true;
            witness.cut = p.cut;
            witness.stamp = p.stamp;
            match update {
                Update::Book(_, cell) | Update::Published(_, cell, ..) => {
                    witness.cell_sequence = cell.seq
                }
                Update::Series(_, cell) => {
                    witness.cell_sequence = cell.seq;
                    witness.valid_ns = (cell.flags & NO_VALID_TIME == 0).then_some(cell.valid_ns);
                }
                Update::WithdrawBook(_) | Update::WithdrawSeries(_) => {
                    unreachable!("withdrawal has no value")
                }
            }
        }
        change
    }
}

#[derive(Default)]
pub struct Bindings<'a> {
    dependencies: BTreeMap<Source, &'a Dependency>,
    subscriptions: Vec<Subscription>,
    reads: Vec<MarketRead>,
    by_slot: BTreeMap<Slot, Vec<usize>>,
    orders: BTreeMap<String, (Authorization, Vec<Condition>)>,
}

impl<'a> Bindings<'a> {
    pub fn new(inputs: &'a [Dependency]) -> Result<Self, &'static str> {
        let mut bindings = Self::default();
        for input in inputs {
            if bindings
                .dependencies
                .insert(Source::of(&input.source), input)
                .is_some()
            {
                return Err("ambiguous market dependency");
            }
        }
        Ok(bindings)
    }

    /// A conditional grant binds the ordered sources in addition to the order bytes.
    /// At exercise only the new observations and an earlier deadline may change.
    pub fn authorization(
        &self,
        id: &str,
    ) -> Result<(serde_json::Value, &[MarketRead]), &'static str> {
        let (grant, required) = self.orders.get(id).ok_or("unknown bound order")?;
        let mut value = grant.json();
        let start = required.first().ok_or("no conditional market reads")?.key;
        let start = usize::try_from(start).map_err(|_| "condition index overflow")?;
        let reads = &self.reads[start..start + required.len()];
        value["market_sha256"] = serde_json::json!(MarketRead::commitment(reads));
        Ok((value, reads))
    }

    /// Call once per order and concatenate the results in region order. Compilation
    /// rechecks membership so moving a guard to a different region cannot remove it.
    pub fn bind(&mut self, request: &OrderRequest) -> Result<Vec<Condition>, &'static str> {
        let binding = Authorization::new(request, request.deadline_monotonic_ns)?;
        if self.orders.contains_key(&request.client_order_id) {
            return Err("order already bound");
        }
        let find = |source: &GuardSource| {
            let d = *self
                .dependencies
                .get(&Source::of(source))
                .ok_or("missing market dependency")?;
            if d.sequence == 0
                || !d.sequence.is_multiple_of(2)
                // The ledger cut and its chain bind the decision. Each
                // independent market stream supplies its own receipt.
                || d.publication.generation != binding.decision.cut
                || d.publication.version != binding.decision.menu
                || d.publication.cut == 0
                || d.publication.stamp.monotonic_ns >= binding.expires_monotonic_ns
                || d.max_age_ns == 0
            {
                return Err("ambiguous or invalid market dependency");
            }
            Ok(d)
        };
        let mut pending = Vec::new();
        for guard in &request.guards {
            let d = find(&guard.source)?;
            let band = Band::compile(guard)?;
            let slot = d.publication.slot;
            match (&guard.source, &d.input) {
                (GuardSource::Book { .. }, Input::Book { epoch }) => pending.push((
                    Slot::Book(slot),
                    d,
                    Projection::Touch {
                        epoch: *epoch,
                        band,
                    },
                )),
                (GuardSource::Stream { .. }, Input::Series { valid, .. }) => pending.push((
                    Slot::Series(slot),
                    d,
                    Projection::Series {
                        valid: valid.clone(),
                        band,
                    },
                )),
                (GuardSource::Book { .. }, Input::Series { .. })
                | (GuardSource::Stream { .. }, Input::Book { .. }) => {
                    return Err("market dependency type mismatch")
                }
            }
        }
        if let Act::Enter {
            listing,
            immediate: true,
            ..
        } = &request.act
        {
            let d = find(&GuardSource::Book {
                origin: request.origin.clone(),
                listing: listing.clone(),
            })?;
            let Input::Book { epoch } = &d.input else {
                return Err("immediate order requires a book");
            };
            pending.push((
                Slot::Book(d.publication.slot),
                d,
                Projection::Depth {
                    epoch: *epoch,
                    depth: Depth::compile(request)?,
                },
            ));
        }
        let mut slots = BTreeMap::new();
        for (slot, d, _) in &pending {
            let existing = self
                .by_slot
                .get(slot)
                .and_then(|v| v.first())
                .map(|&i| &self.reads[i]);
            let (epoch, stream_label) = match &d.input {
                Input::Book { epoch } => (Some(*epoch), None),
                Input::Series { stream_label, .. } => (None, Some(stream_label.clone())),
            };
            let p = d.publication;
            let read = MarketRead {
                source: d.source.clone(),
                stream_label,
                run: p.run,
                slot: p.slot,
                cell_sequence: d.sequence,
                epoch,
                stream_id: p.stream_id,
                generation: p.generation,
                version: p.version,
                cut: p.cut,
                stamp: p.stamp,
                valid_ns: None,
                max_age_ns: d.max_age_ns,
            };
            if let Some(other) = existing.or_else(|| slots.get(slot)) {
                if other.source != read.source
                    || other.stream_label != read.stream_label
                    || other.epoch != read.epoch
                    || other.run != read.run
                    || other.stream_id != read.stream_id
                    || other.cell_sequence != read.cell_sequence
                    || other.cut != read.cut
                    || other.stamp != read.stamp
                    || other.generation != read.generation
                    || other.version != read.version
                {
                    return Err("conflicting observations on one slot");
                }
            }
            slots.insert(*slot, read);
        }
        let mut conditions = Vec::new();
        for (slot, d, projection) in pending {
            let p = d.publication;
            let idx = self.subscriptions.len();
            let key = u64::try_from(idx).map_err(|_| "subscription index out of range")?;
            let condition = Condition {
                key,
                generation: p.generation,
                version: p.version,
                min_cut: p.cut,
                max_age_ns: d.max_age_ns,
                low: 1,
                high: 1,
            };
            self.by_slot.entry(slot).or_default().push(idx);
            let mut read = slots[&slot].clone();
            read.max_age_ns = d.max_age_ns;
            self.reads.push(read);
            self.subscriptions.push(Subscription {
                cursor: Cursor::new(key, p.run, p.slot, d.sequence),
                projection,
                condition,
                witness: idx,
                initialized: false,
            });
            conditions.push(condition);
        }
        self.orders.insert(
            request.client_order_id.clone(),
            (binding, conditions.clone()),
        );
        Ok(conditions)
    }

    pub fn compile(mut self, regions: Vec<Region>) -> Result<Executor, &'static str> {
        let mut reads = Vec::with_capacity(self.reads.len());
        for region in &regions {
            let mut expected = Vec::new();
            for (order, _) in &region.orders {
                let (bound, required) = self
                    .orders
                    .remove(&order.client_order_id)
                    .ok_or("no binding for authorized order")?;
                if Authorization::new(order, order.deadline_monotonic_ns)? != bound {
                    return Err("market binding no longer matches order");
                }
                expected.extend(required);
            }
            if expected != region.conditions {
                return Err("policy omitted or changed a required observation");
            }
            for condition in expected {
                let idx = usize::try_from(condition.key).expect("compiled subscription index");
                self.subscriptions[idx].witness = reads.len();
                reads.push(self.reads[idx].clone());
            }
        }
        if !self.orders.is_empty() {
            return Err("bound orders absent from publication");
        }
        let count = self.subscriptions.len();
        Ok(Executor {
            reads,
            subscriptions: self.subscriptions,
            by_slot: self.by_slot,
            reactor: Reactor::compile(regions)?,
            pending: Vec::with_capacity(count),
            seen: vec![None; count],
        })
    }
}

pub struct Executor {
    reads: Vec<MarketRead>,
    subscriptions: Vec<Subscription>,
    by_slot: BTreeMap<Slot, Vec<usize>>,
    reactor: Reactor,
    pending: Vec<Change>,
    seen: Vec<Option<usize>>,
}

impl Executor {
    pub fn state(&self, index: usize) -> Option<State> {
        self.reactor.state(index)
    }

    /// A lapped reader cannot know which crossing(s) it missed. Require a fresh
    /// publication on the new snapshot before offering any affected order.
    pub fn gap(&mut self) {
        // Revocation is terminal. Leave the per-subscription indices to the reclaimer.
        self.reactor.withdraw();
        self.pending.clear();
    }

    /// Seed subscriptions with the observations used to publish the policy, one receipt
    /// at a time. A duplicate slot in one transition withdraws every affected plan.
    pub fn apply(
        &mut self,
        updates: &[Update<'_>],
        now_ns: u64,
        emit: impl FnMut(Trigger<'_>, &[MarketRead]),
    ) -> Result<(), &'static str> {
        if self.reactor.revoked() {
            return Ok(());
        }
        self.pending.clear();
        let mut duplicate = false;
        for update in updates {
            if update.address().1.cut != updates[0].address().1.cut {
                self.gap();
                return Err("mixed market receipts");
            }
            duplicate |= self.stage(update);
        }
        self.finish(now_ns, emit)?;
        if duplicate {
            return Err("duplicate slot in market transition");
        }
        Ok(())
    }

    fn stage(&mut self, update: &Update<'_>) -> bool {
        let (slot, p) = update.address();
        let mut duplicate = false;
        if let Some(indices) = self.by_slot.get(&slot) {
            for &idx in indices {
                if let Some(pos) = self.seen[idx] {
                    self.pending[pos].value = None;
                    duplicate = true;
                } else {
                    self.seen[idx] = Some(self.pending.len());
                    let subscription = &mut self.subscriptions[idx];
                    let witness = &mut self.reads[subscription.witness];
                    self.pending.push(subscription.read(p, update, witness));
                }
            }
        }
        duplicate
    }

    fn finish(
        &mut self,
        now_ns: u64,
        emit: impl FnMut(Trigger<'_>, &[MarketRead]),
    ) -> Result<(), &'static str> {
        for change in &self.pending {
            self.seen[usize::try_from(change.key).expect("compiled subscription index")] = None;
        }
        self.dispatch(now_ns, emit)
    }

    fn dispatch(
        &mut self,
        now_ns: u64,
        mut emit: impl FnMut(Trigger<'_>, &[MarketRead]),
    ) -> Result<(), &'static str> {
        for batch in self.pending.chunk_by(|a, b| a.cut == b.cut) {
            self.reactor.apply(batch, now_ns, |trigger| {
                let range = witness_range(&self.subscriptions, &trigger);
                emit(trigger, &self.reads[range]);
            })?;
        }
        Ok(())
    }
}

fn witness_range(subscriptions: &[Subscription], trigger: &Trigger<'_>) -> std::ops::Range<usize> {
    let idx = usize::try_from(trigger.reads[0].key).expect("compiled subscription index");
    let start = subscriptions[idx].witness;
    start..start + trigger.reads.len()
}
