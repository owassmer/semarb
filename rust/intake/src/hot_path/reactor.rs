//! Compile immutable conjunctions of economic predicates into reverse incidence lists.
//! A policy can publish multiple regions. Each order ID belongs to *one* region in this
//! publication; consumption across publications, processes and crashes belongs to custody.
use super::Authorization;
use std::collections::{BTreeMap, BTreeSet};
use view::OrderRequest;

/// Key is the producer's interned coordinate (including units, scale, route and role).
/// Version names the law/terms under which its integral value can be compared, not a tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Condition {
    pub key: u64,
    pub generation: u64,
    pub version: [u8; 32],
    pub min_cut: u64,
    pub max_age_ns: u64,
    pub low: i128,
    pub high: i128,
}

/// One change at a dependency-closed cut. The producer attests native continuity before
/// projecting; None withdraws authority (including gaps, halts and writer retirement).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
    pub key: u64,
    pub generation: u64,
    pub version: [u8; 32],
    pub cut: u64,
    pub observed_ns: u64,
    pub observed_wall_ns: u64,
    pub value: Option<i128>,
}

pub struct Region {
    pub orders: Vec<(OrderRequest, Authorization)>,
    pub conditions: Vec<Condition>,
    /// Digest of the strategic witness binding these predicates, resources and orders.
    pub certificate: [u8; 32],
    pub valid_from_ns: u64,
}

/// Only an instruction for admission, never evidence of a reservation, fill or release.
/// The borrowed read set is in predicate order. Revalidate at custody immediately pre-write.
pub struct Trigger<'a> {
    /// Arrival of the evidence that opened the current uninterrupted interval
    /// of eligibility. A later in-band refresh must not reset this clock.
    pub crossing_ns: u64,
    pub crossing_wall_ns: u64,
    pub region: usize,
    pub certificate: [u8; 32],
    pub orders: &'a [(OrderRequest, Authorization)],
    pub reads: &'a [Change],
    pub deadline_monotonic_ns: u64,
}

// Leaves are in publication order. A failed predicate contributes zero,
// otherwise its own exclusive freshness deadline. Updating one leaf repairs
// only its ancestors, including when the earliest deadline moves later.
struct Minimum<T> {
    nodes: Vec<T>,
}

impl<T: Copy + Ord> Minimum<T> {
    fn new(count: usize, initial: T) -> Self {
        Self {
            nodes: vec![initial; 2 * count.max(1)],
        }
    }

    fn set(&mut self, position: usize, value: T) {
        let mut node = self.nodes.len() / 2 + position;
        self.nodes[node] = value;
        while node > 1 {
            node /= 2;
            let next = self.nodes[node * 2].min(self.nodes[node * 2 + 1]);
            if self.nodes[node] == next {
                break;
            }
            self.nodes[node] = next;
        }
    }

    fn first(&self) -> T {
        self.nodes[1]
    }
}

struct Plan {
    deadlines: Minimum<u64>,
    index: usize,
    region: Region,
    expiry: u64,
    reads: Vec<Change>,
    dirty: bool,
    crossing_ns: u64,
    crossing_wall_ns: u64,
    last_cut: Option<u64>,
    state: State,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Armed,
    Withdrawn,
    Expired,
    Offered,
}

impl Plan {
    fn evaluate(&mut self, now: u64, emit: &mut impl FnMut(Trigger<'_>)) {
        if self.state != State::Armed {
            return;
        }
        if now >= self.expiry {
            self.state = State::Expired;
            return;
        }
        if now < self.region.valid_from_ns {
            return;
        }
        let deadline = self.expiry.min(self.deadlines.first());
        // The valuation cut includes unrelated receipts. A still-current set
        // of older, individually bound prices needs no invented extra tick.
        if now >= deadline {
            return;
        }
        self.state = State::Offered;
        for (request, _) in &mut self.region.orders {
            request.deadline_monotonic_ns = deadline;
        }
        emit(Trigger {
            region: self.index,
            crossing_ns: self.crossing_ns,
            crossing_wall_ns: self.crossing_wall_ns,
            certificate: self.region.certificate,
            orders: &self.region.orders,
            reads: &self.reads,
            deadline_monotonic_ns: deadline,
        });
    }
}

// A feed gap revokes the whole publication at once. Its predicates and
// timer tree can be reclaimed by the submitter after the handoff.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Publication {
    Preparing,
    Active,
    Revoked,
}

pub struct Reactor {
    // Only regions complete before acknowledgement or waiting for a clock
    // boundary enter this index. Atomic market updates take precedence.
    wake: Minimum<(u64, usize)>,
    publication: Publication,
    plans: Vec<Plan>,
    affected: BTreeMap<u64, Vec<(usize, usize)>>,
    dirty: Vec<usize>,
    last_ns: Option<u64>,
}

impl Reactor {
    /// All allocation, hashing and structural checks happen on the publisher. A region
    /// cannot combine orders from different decisions, nor edit any committed request.
    pub fn compile(regions: Vec<Region>) -> Result<Self, &'static str> {
        let mut plans = Vec::with_capacity(regions.len());
        let mut affected = BTreeMap::<u64, Vec<(usize, usize)>>::new();
        let mut ids = BTreeSet::new();
        for region in regions {
            let (_, first) = region.orders.first().ok_or("empty action")?;
            let mut expiry = first.expires_monotonic_ns;
            for (request, grant) in &region.orders {
                if grant.decision.menu != first.decision.menu
                    || grant.decision.cut != first.decision.cut
                    || grant.decision.chain != first.decision.chain
                {
                    return Err("mixed decision histories");
                }
                if !ids.insert(request.client_order_id.clone()) {
                    return Err("reused order identity");
                }
                if Authorization::new(request, grant.expires_monotonic_ns)? != *grant {
                    return Err("altered authorized order");
                }
                expiry = expiry
                    .min(grant.expires_monotonic_ns)
                    .min(request.deadline_monotonic_ns);
            }
            if expiry <= region.valid_from_ns {
                return Err("empty validity interval");
            }
            if region.conditions.is_empty() {
                return Err("no trigger dependencies");
            }
            let mut reads = Vec::with_capacity(region.conditions.len());
            for (position, c) in region.conditions.iter().enumerate() {
                if c.low > c.high || c.max_age_ns == 0 {
                    return Err("empty predicate");
                }
                affected
                    .entry(c.key)
                    .or_default()
                    .push((plans.len(), position));
                reads.push(Change {
                    key: c.key,
                    generation: c.generation,
                    version: c.version,
                    cut: 0,
                    observed_ns: 0,
                    observed_wall_ns: 0,
                    value: None,
                });
            }
            plans.push(Plan {
                deadlines: Minimum::new(reads.len(), 0),
                index: plans.len(),
                region,
                expiry,
                reads,
                dirty: false,
                crossing_ns: 0,
                crossing_wall_ns: 0,
                last_cut: None,
                state: State::Armed,
            });
        }
        Ok(Self {
            wake: Minimum::new(plans.len(), (u64::MAX, usize::MAX)),
            publication: Publication::Active,
            dirty: Vec::with_capacity(plans.len()),
            plans,
            affected,
            last_ns: None,
        })
    }

    pub fn state(&self, index: usize) -> Option<State> {
        let plan = self.plans.get(index)?;
        // Dormant predicates need no expiration sweep. Project the same
        // exclusive deadline for an idle clock tick and a dependency edit.
        if plan.state == State::Armed {
            if self.revoked() {
                return Some(State::Withdrawn);
            }
            if self.last_ns.is_some_and(|now| now >= plan.expiry) {
                return Some(State::Expired);
            }
        }
        Some(plan.state)
    }

    pub(super) fn revoked(&self) -> bool {
        self.publication == Publication::Revoked
    }

    /// A prepared policy tracks publications while custody records the grant.
    /// Its first admissible state is the one at acknowledgement.
    pub(super) fn prepare(&mut self) {
        if !self.revoked() {
            self.publication = Publication::Preparing;
        }
    }

    pub(super) fn authorize(
        &mut self,
        now: u64,
        mut emit: impl FnMut(Trigger<'_>),
    ) -> Result<(), &'static str> {
        if self.publication != Publication::Preparing || self.last_ns.is_some_and(|last| last > now) {
            self.withdraw();
            return Err("inconsistent authorization clock or repeated activation");
        }
        self.last_ns = Some(now);
        self.publication = Publication::Active;
        self.activate(now, &mut emit);
        Ok(())
    }

    pub(super) fn waiting(&self) -> bool {
        self.publication == Publication::Active && self.wake.first().1 != usize::MAX
    }

    fn activate(&mut self, now: u64, emit: &mut impl FnMut(Trigger<'_>)) {
        while self.waiting() {
            let (at, index) = self.wake.first();
            if at > now {
                break;
            }
            self.wake.set(index, (u64::MAX, usize::MAX));
            if !self.plans[index].dirty {
                self.dirty.push(index);
            }
        }
        // One ready set per atomic update, including simultaneous timer
        // crossings. Original region indices still bind the prepared sockets.
        self.dirty.retain(|&idx| {
            let plan = &mut self.plans[idx];
            plan.dirty = false;
            let start = plan.region.valid_from_ns;
            if self.publication == Publication::Active && now >= start {
                return plan.state == State::Armed && plan.deadlines.first() > now;
            }
            if plan.state == State::Armed && plan.deadlines.first() > start.max(now) {
                self.wake.set(idx, (start, idx));
            } else {
                self.wake.set(idx, (u64::MAX, usize::MAX));
            }
            false
        });
        self.dirty.sort_unstable_by_key(|&idx| {
            let plan = &self.plans[idx];
            (plan.expiry.min(plan.deadlines.first()), idx)
        });
        for idx in self.dirty.drain(..) {
            self.plans[idx].evaluate(now, emit);
        }
    }

    pub(super) fn withdraw_region(&mut self, index: usize) -> Result<(), &'static str> {
        let plan = self.plans.get_mut(index).ok_or("unknown reaction region")?;
        if plan.state == State::Armed {
            plan.state = State::Withdrawn;
        }
        self.wake.set(index, (u64::MAX, usize::MAX));
        Ok(())
    }

    pub(super) fn withdraw_key(&mut self, key: u64) {
        if let Some(edges) = self.affected.get(&key) {
            for &(index, _) in edges {
                let plan = &mut self.plans[index];
                if plan.state == State::Armed {
                    plan.state = State::Withdrawn;
                    self.wake.set(index, (u64::MAX, usize::MAX));
                }
            }
        }
    }

    pub(super) fn withdraw(&mut self) {
        self.publication = Publication::Revoked;
    }

    /// One atomic producer transition per call (including scheduled clock changes). Do not
    /// merge consecutive transitions: an intermediate price may already have crossed a guard.
    /// No polling, allocation, I/O, or lock on this path; emit must be nonblocking. An offer
    /// refused by transport needs fresh publication, never an implicit retry.
    pub fn apply(
        &mut self,
        changes: &[Change],
        now_ns: u64,
        mut emit: impl FnMut(Trigger<'_>),
    ) -> Result<(), &'static str> {
        if self.revoked() {
            return Ok(());
        }
        if self.last_ns.is_some_and(|last| last > now_ns) {
            self.withdraw();
            return Err("monotonic clock regression");
        }
        self.last_ns = Some(now_ns);
        let mixed = changes.iter().any(|change| change.cut != changes[0].cut);
        let mut fault = None;
        for change in changes {
            let Some(edges) = self.affected.get(&change.key) else {
                continue;
            };
            for &(idx, pos) in edges {
                let plan = &mut self.plans[idx];
                if plan.state != State::Armed {
                    continue;
                }
                // Concurrent sockets publish in reservation order. A slow socket's
                // receipt may precede another's, but never its own previous read.
                if now_ns >= plan.expiry {
                    plan.state = State::Expired;
                    self.wake.set(idx, (u64::MAX, usize::MAX));
                    continue;
                }
                if mixed {
                    plan.state = State::Withdrawn;
                    self.wake.set(idx, (u64::MAX, usize::MAX));
                    fault = Some("incoherent transition");
                    continue;
                }
                let old = &mut plan.reads[pos];
                if change.generation != old.generation
                    || change.version != old.version
                    || change.value.is_none()
                {
                    plan.state = State::Withdrawn;
                    self.wake.set(idx, (u64::MAX, usize::MAX));
                    continue;
                }
                if old.value.is_some() && change == old {
                    continue;
                }
                if change.observed_ns > now_ns
                    || (!plan.dirty && plan.last_cut == Some(change.cut))
                    || (old.value.is_some()
                        && (change.cut <= old.cut || change.observed_ns < old.observed_ns))
                {
                    plan.state = State::Withdrawn;
                    self.wake.set(idx, (u64::MAX, usize::MAX));
                    fault = Some("inconsistent dependency chronology");
                    continue;
                }
                plan.last_cut = Some(change.cut);
                *old = *change;
                let predicate = &plan.region.conditions[pos];
                let deadline = if change.cut >= predicate.min_cut
                    && change
                        .value
                        .is_some_and(|v| v >= predicate.low && v <= predicate.high)
                {
                    match change.observed_ns.checked_add(predicate.max_age_ns) {
                        Some(by) => by.min(plan.expiry),
                        // Every representable grant expires before this read.
                        None => plan.expiry,
                    }
                } else {
                    0
                };
                // Evaluate the previous conjunction once per atomic publication.
                // A gap in freshness starts a new interval even if the price
                // itself stayed inside the band throughout the gap.
                if !plan.dirty && plan.deadlines.first() <= change.observed_ns {
                    plan.crossing_ns = change.observed_ns;
                    plan.crossing_wall_ns = change.observed_wall_ns;
                }
                plan.deadlines.set(pos, deadline);
                if !plan.dirty {
                    plan.dirty = true;
                    self.dirty.push(idx);
                }
            }
        }
        self.activate(now_ns, &mut emit);
        if let Some(reason) = fault {
            return Err(reason);
        }
        Ok(())
    }
}
