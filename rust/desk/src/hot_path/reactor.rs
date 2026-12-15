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
    pub region: usize,
    pub certificate: [u8; 32],
    pub orders: &'a [(OrderRequest, Authorization)],
    pub reads: &'a [Change],
    pub deadline_monotonic_ns: u64,
}

struct Plan {
    index: usize,
    region: Region,
    expiry: u64,
    reads: Vec<Change>,
    dirty: bool,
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
        let mut deadline = self.expiry;
        for (condition, read) in self.region.conditions.iter().zip(&self.reads) {
            let Some(value) = read.value else { return };
            if read.cut < condition.min_cut || value < condition.low || value > condition.high {
                return;
            }
            // If age expiry would overflow, the representable policy expiry is earlier.
            if let Some(by) = read.observed_ns.checked_add(condition.max_age_ns) {
                deadline = deadline.min(by);
            }
        }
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
            certificate: self.region.certificate,
            orders: &self.region.orders,
            reads: &self.reads,
            deadline_monotonic_ns: deadline,
        });
    }
}

pub struct Reactor {
    enabled: bool,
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
                    value: None,
                });
            }
            plans.push(Plan {
                index: plans.len(),
                region,
                expiry,
                reads,
                dirty: false,
                last_cut: None,
                state: State::Armed,
            });
        }
        Ok(Self {
            enabled: true,
            dirty: Vec::with_capacity(plans.len()),
            plans,
            affected,
            last_ns: None,
        })
    }

    pub fn state(&self, index: usize) -> Option<State> {
        self.plans.get(index).map(|p| p.state)
    }

    /// A prepared policy tracks publications while custody records the grant.
    /// Its first admissible state is the one at acknowledgement.
    pub(super) fn prepare(&mut self) {
        self.enabled = false;
    }

    pub(super) fn authorize(
        &mut self,
        now: u64,
        mut emit: impl FnMut(Trigger<'_>),
    ) -> Result<(), &'static str> {
        if self.enabled || self.last_ns.is_some_and(|last| last > now) {
            self.withdraw();
            return Err("inconsistent authorization clock or repeated activation");
        }
        self.last_ns = Some(now);
        self.enabled = true;
        for plan in &mut self.plans {
            plan.evaluate(now, &mut emit);
        }
        Ok(())
    }

    pub(super) fn withdraw(&mut self) {
        for plan in &mut self.plans {
            if plan.state == State::Armed {
                plan.state = State::Withdrawn;
            }
        }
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
                if mixed {
                    plan.state = State::Withdrawn;
                    fault = Some("incoherent transition");
                    continue;
                }
                let old = &mut plan.reads[pos];
                if change.generation != old.generation
                    || change.version != old.version
                    || change.value.is_none()
                {
                    plan.state = State::Withdrawn;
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
                    fault = Some("inconsistent dependency chronology");
                    continue;
                }
                plan.last_cut = Some(change.cut);
                *old = *change;
                if !plan.dirty {
                    plan.dirty = true;
                    self.dirty.push(idx);
                }
            }
        }
        for idx in self.dirty.drain(..) {
            let plan = &mut self.plans[idx];
            plan.dirty = false;
            if self.enabled {
                plan.evaluate(now_ns, &mut emit);
            }
        }
        if let Some(reason) = fault {
            return Err(reason);
        }
        Ok(())
    }
}
