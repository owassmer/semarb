//! A depth index belongs to one receipt history. Each authoritative book
//! and every route governed by it form one indivisible capacity domain.
//! A snapshot owns its numbering, so an outstanding solve can still read
//! its original capacities after a replacement, retirement or rebind.
use super::*;

type BookKey = (String, Key);

#[derive(PartialEq, Eq)]
struct Evidence {
    observation: Option<BookObservation>,
    declaration: Option<(Vec<Mag>, bool)>,
}

impl Evidence {
    fn read(view: &View, market: &Market, at: &UtcInstant, origin: &str, id: &Agreement) -> Self {
        Self {
            observation: market
                .book(origin, id)
                .map(|book| BookObservation::of(origin, id, book)),
            declaration: view.listing(id).map(|listing| {
                let closed = retired(view, origin, &listing, at);
                (listing.records, closed)
            }),
        }
    }
}

#[derive(PartialEq, Eq)]
struct Native {
    listing: Agreement,
    reach: Option<OrderReach>,
    mirror: Result<Option<SharedBookMirrorBinding>, MirrorResolutionError>,
    alias: Option<Evidence>,
}

#[derive(PartialEq, Eq)]
struct Domain {
    authority: Evidence,
    routes: BTreeMap<Key, Native>,
    maintenance: bool,
    mirrored_origin: bool,
}

struct Compiled {
    inputs: Domain,
    depth: Arc<LiquidityInventory>,
}

/// Construct a fresh index when switching receipt histories. Stream, epoch,
/// cut and sequence identify a book revision within that history.
#[derive(Default)]
pub struct DepthIndex {
    live: BTreeMap<BookKey, Compiled>,
}

struct Segment {
    depth: Arc<LiquidityInventory>,
    route_base: u64,
    resource_base: u64,
}

#[derive(Default)]
pub struct PortfolioInventory {
    segments: Vec<Segment>,
    native: BTreeMap<BookKey, usize>,
    canonical: BTreeMap<BookKey, usize>,
    route_count: u64,
    resource_count: u64,
}

impl DepthIndex {
    /// Reconcile a full menu roster. Quantity reach includes every pool,
    /// pending depth and resting size. Re-evaluate effective terms and
    /// trading windows even where no price changed.
    pub fn snapshot(
        &mut self,
        view: &View,
        market: &Market,
        at: &UtcInstant,
        orders: impl IntoIterator<Item = (String, Agreement, Option<OrderReach>)>,
    ) -> Arc<PortfolioInventory> {
        let mirrors = mirror_origins(view);
        let mut domains = BTreeMap::new();
        for (origin, listings) in LiquidityInventory::order_scope(view, orders) {
            let mirrored_origin = mirrors.contains(origin.as_str());
            for (key, (listing, reach)) in listings {
                let mirror = if mirrored_origin {
                    view.shared_book_mirror_binding(&origin, &listing, at)
                } else {
                    Ok(None)
                };
                let authority = match &mirror {
                    Ok(Some(rule)) => &rule.canonical_listing,
                    Ok(None) | Err(_) => &listing,
                };
                let group = (origin.clone(), scoped_key(authority.id()));
                let domain = domains.entry(group).or_insert_with(|| Domain {
                    authority: Evidence::read(view, market, at, &origin, authority),
                    routes: BTreeMap::new(),
                    maintenance: view.is_in_maintenance(&origin),
                    mirrored_origin,
                });
                let alias = (authority != &listing)
                    .then(|| Evidence::read(view, market, at, &origin, &listing));
                domain.routes.insert(
                    key,
                    Native {
                        listing,
                        reach: if mirrored_origin { None } else { reach },
                        mirror,
                        alias,
                    },
                );
            }
        }
        self.live.retain(|key, _| domains.contains_key(key));
        let mut out = PortfolioInventory::default();
        for (group, inputs) in domains {
            if self.live.get(&group).is_none_or(|old| old.inputs != inputs) {
                let selected = inputs
                    .routes
                    .iter()
                    .map(|(key, native)| {
                        (key.clone(), (native.listing.clone(), native.reach.clone()))
                    })
                    .collect();
                let scope = Scope::from([(group.0.clone(), selected)]);
                let depth = LiquidityInventory::compile(view, market, at, Some(&scope), &mirrors);
                self.live.insert(
                    group.clone(),
                    Compiled {
                        inputs,
                        depth: Arc::new(depth),
                    },
                );
            }
            let compiled = &self.live[&group];
            let segment = out.segments.len();
            for key in compiled.inputs.routes.keys() {
                out.native.insert((group.0.clone(), key.clone()), segment);
            }
            out.canonical.insert(group, segment);
            out.push(compiled.depth.clone());
        }
        Arc::new(out)
    }
}

impl PortfolioInventory {
    fn push(&mut self, depth: Arc<LiquidityInventory>) {
        self.segments.push(Segment {
            route_base: self.route_count,
            resource_base: self.resource_count,
            depth: depth.clone(),
        });
        self.route_count += u64::try_from(depth.routes.len()).expect("inventory fits u64");
        self.resource_count += u64::try_from(depth.resources.len()).expect("inventory fits u64");
    }

    #[cfg(test)]
    pub(super) fn shares_book(&self, other: &Self, key: &NativeRouteKey) -> bool {
        let id = (key.origin.clone(), scoped_key(key.listing.id()));
        Arc::ptr_eq(
            &self.segments[self.native[&id]].depth,
            &other.segments[other.native[&id]].depth,
        )
    }

    pub fn obligations(&self) -> impl Iterator<Item = &LiquidityObligation> {
        self.segments.iter().flat_map(|s| &s.depth.obligations)
    }

    pub fn reserved_uses(&self, view: &View) -> Result<Vec<RouteUse>, ReservationBindingError> {
        rebind(view, self, &[])
    }

    pub fn route_id(&self, key: &NativeRouteKey) -> Option<u64> {
        self.lookup(key).map(|(id, _)| id)
    }

    pub fn route_capacity(&self, id: u64) -> Option<RouteCapacity> {
        let end = self.segments.partition_point(|s| s.route_base < id);
        let segment = self.segments.get(end.checked_sub(1)?)?;
        let mut route = segment
            .depth
            .route_capacity(id - segment.route_base)?
            .clone();
        route.id = id;
        route.resource_id += segment.resource_base;
        route.source += segment.resource_base;
        route.observation += segment.resource_base;
        Some(route)
    }

    pub fn resource_capacity(&self, id: u64) -> Option<ResourceCapacity> {
        let end = self.segments.partition_point(|s| s.resource_base < id);
        let segment = self.segments.get(end.checked_sub(1)?)?;
        let mut resource = segment
            .depth
            .resource_capacity(id - segment.resource_base)?
            .clone();
        resource.id = id;
        resource.source += segment.resource_base;
        resource.observation += segment.resource_base;
        Some(resource)
    }
}

impl InventoryRead for PortfolioInventory {
    fn lookup(&self, key: &NativeRouteKey) -> Option<(u64, &RouteBinding)> {
        let index = self
            .native
            .get(&(key.origin.clone(), scoped_key(key.listing.id())))?;
        let segment = &self.segments[*index];
        let route = segment.depth.route(key)?;
        Some((route.id + segment.route_base, route))
    }

    fn has_resource(&self, key: &SharedResourceKey) -> bool {
        self.canonical
            .get(&(key.origin.clone(), scoped_key(key.canonical_listing.id())))
            .is_some_and(|index| self.segments[*index].depth.resource(key).is_some())
    }

    fn capacity(&self, id: u64) -> Option<RouteCapacity> {
        self.route_capacity(id)
    }

    fn shared_capacity(&self, id: u64) -> Option<ResourceCapacity> {
        self.resource_capacity(id)
    }
}

impl From<LiquidityInventory> for PortfolioInventory {
    fn from(depth: LiquidityInventory) -> Self {
        let mut out = Self::default();
        for binding in &depth.route_bindings {
            let key = &binding.key;
            out.native
                .insert((key.origin.clone(), scoped_key(key.listing.id())), 0);
        }
        for binding in &depth.resource_bindings {
            let key = &binding.key;
            out.canonical.insert(
                (key.origin.clone(), scoped_key(key.canonical_listing.id())),
                0,
            );
        }
        out.push(Arc::new(depth));
        out
    }
}
