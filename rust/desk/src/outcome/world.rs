//! Universal world domain (`Γ`), joint settlement coupling across shared
//! fixings and governing bases, and full multi-pool / multi-numeraire bankroll
//! state.
//!
//! Every admissible world point specifies:
//! 1. The governing [`Resolution`] of every claim in the scope — preserving
//!    nominal awards, shared-fixing piecewise-affine strike refinements
//!    (`exact::payout::measured::partition`), delayed fallbacks, review
//!    intervals (`[lo, hi]`), and void / return-of-consideration branches
//!    with zero binary collapse;
//! 2. Multi-asset numeraire marks for non-numeraire pools and spot deliveries;
//! 3. Infinite tail-ray solvency verification via `#![no_std]`
//!    `exact::payout::measured::joint_basis` + `exact::certificate::check_multi_basis_payoff_infimum`
//!    so unbounded naked exposures are refuted over `Γ` while hedged verticals
//!    and spreads whose tail slopes cancel are admitted cleanly.
use super::{Holding, Resolution};
use crate::markout::{cash::Venue, Fold};
use exact::{
    certificate::{check_multi_basis_payoff_infimum, UnderlyingDomain, Verdict},
    funding::Funded,
    name::{Agreement, Scoped},
    num::{Cmp, PosQ, Q},
    opt::Opt,
    payout::measured::{joint_basis, partition, Measured},
    policy_certificate::{PolicyPool, PolicyState},
    schema::{ParamValue, Side},
};
use reading::outcome::{Compiler, Law, Settlement};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::{scoped_key, Key, View};

/// Positive MECE classification of which governing clause generated a claim's
/// resolution at a world point.
#[derive(Clone, PartialEq, Eq)]
pub enum RuleBasisTag {
    Nominal,
    FallbackDelayed { business_days: u32 },
    ReviewLower,
    ReviewUpper,
    VoidRefund,
}

/// The claims a shared fixing couples: the fixing, the domain of its
/// underlying, and each member's index with its award formula.
type FixingGroup = (view::terms::Fixing, UnderlyingDomain, Vec<(usize, Measured)>);

/// One factor of a world domain: the claims it determines jointly, and each
/// joint determination it admits.
type Factor = (Vec<usize>, Vec<Vec<(Resolution, RuleBasisTag)>>);

/// One claim registered in a coupled world scope.
#[derive(Clone)]
pub struct ClaimEntry {
    pub origin: String,
    pub listing: Key,
    pub venue: Arc<Venue>,
    pub settlement: Arc<Settlement>,
    /// Whether the claim can be voided with its consideration returned. Its compiled terms
    /// state no void basis either way, and no declaration excludes one, so every claim's worlds
    /// include its void: `Γ` holds every world the declarations do not rule out.
    pub admits_void_refund: bool,
    /// The latest instant its listing declares its award can be determined at (its latest
    /// expiration, or else its trading close), from which its release is counted; `None` where
    /// it declares neither.
    pub close: Option<exact::instant::UtcInstant>,
}

/// Valuation of a non-numeraire asset in the common numeraire at a world point.
#[derive(Clone, PartialEq, Eq)]
pub struct AssetMark {
    pub asset: Key,
    pub rate_in_numeraire: Q,
}

/// One complete world point `ω ∈ Γ`.
#[derive(Clone, PartialEq, Eq)]
pub struct WorldPoint {
    /// Per claim in [`WorldDomain::claims`].
    pub resolutions: Vec<Resolution>,
    /// Per claim in [`WorldDomain::claims`].
    pub basis_tags: Vec<RuleBasisTag>,
    /// Per non-numeraire asset in [`WorldDomain::assets`].
    pub asset_marks: Vec<AssetMark>,
}

/// Constitutive structural filter over joint nominal units (e.g., venue-enforced
/// mutual exclusivity or System One `WallAuthority::Constitutive` e-graph
/// relation). Applied strictly to nominal branches; never suppresses void or
/// review branches unless the constitutive terms prove them impossible.
pub struct ConstitutiveConstraint {
    /// Claim indices in [`WorldDomain::claims`] constrained together.
    pub claim_indices: Vec<usize>,
    /// Allowed joint `(Resolution, RuleBasisTag)` tuples over `claim_indices`.
    pub allowed: Vec<Vec<Resolution>>,
}

/// Coupled admissible world set `Γ` for a decision scope.
#[derive(Clone)]
pub struct WorldDomain {
    pub claims: Vec<ClaimEntry>,
    pub assets: Vec<Key>,
    pub worlds: Vec<WorldPoint>,
}

impl WorldDomain {
    /// Compile the exact admissible world set `Γ` from the claims' compiled
    /// settlement programs, coupling every group of claims that share a
    /// [`view::terms::Fixing`] via `exact::payout::measured::partition` (so a
    /// 20-strike ladder generates `O(strikes)` exact cells/knots rather than
    /// `2^20` impossible contradictory strike combinations!), retaining all
    /// delayed-fallback, review-interval, and void-refund branches, and
    /// crossing with any non-numeraire asset mark intervals.
    pub fn compile(
        claims: Vec<ClaimEntry>,
        constraints: &[ConstitutiveConstraint],
        asset_bounds: &[(Key, [Q; 2])],
    ) -> Result<Self, String> {
        for (asset, [lo, hi]) in asset_bounds {
            if asset.0.is_empty() || lo.is_negative() || lo.compare(hi) == Cmp::Greater {
                return Err("asset mark interval requires 0 <= lo <= hi".into());
            }
        }
        let assets: Vec<Key> = asset_bounds.iter().map(|(k, _)| k.clone()).collect();

        // Partition claims into shared-fixing groups vs standalone claims.
        let mut fixing_groups: Vec<FixingGroup> = Vec::new();
        let mut standalone: Vec<usize> = Vec::new();

        for (idx, entry) in claims.iter().enumerate() {
            if let Some(m) = entry.settlement.measurement() {
                if let Some((_, dom, members)) = fixing_groups
                    .iter_mut()
                    .find(|(fix, _, _)| *fix == m.fixing)
                {
                    if *dom != m.domain {
                        *dom = UnderlyingDomain::FullLine;
                    }
                    members.push((idx, m.normal.clone()));
                } else {
                    fixing_groups.push((m.fixing.clone(), m.domain, vec![(idx, m.normal.clone())]));
                }
            } else {
                standalone.push(idx);
            }
        }

        // Build per-group candidate factor tables: each factor is
        // `(claim_indices, Vec<Vec<(Resolution, RuleBasisTag)>>)`.
        let mut factors: Vec<Factor> = Vec::new();

        for (_, domain, members) in fixing_groups {
            let indices: Vec<usize> = members.iter().map(|(i, _)| *i).collect();
            let measured_legs: Vec<Measured> = members.iter().map(|(_, m)| m.clone()).collect();
            let Opt::Some { value: reports } = partition(domain, &measured_legs, &[]) else {
                return Err("empty shared-fixing partition".into());
            };
            let mut rows: Vec<Vec<(Resolution, RuleBasisTag)>> = Vec::new();
            for report in &reports {
                let mut tuple = Vec::with_capacity(members.len());
                for (col, &(claim_idx, ref leg)) in members.iter().enumerate() {
                    let _ = col;
                    let cell = report.award(leg);
                    // Include cell sample; unbounded extremes are separately
                    // verified by `check_tail_solvency` over `joint_basis`!
                    let unit = match (&cell.low, &cell.high) {
                        (Opt::Some { value: lo }, Opt::Some { value: hi }) if lo == hi => {
                            lo.clone()
                        }
                        _ => cell.sample,
                    };
                    let capped = match &claims[claim_idx].settlement.law {
                        Law::Complement { full, .. } => unit.max(&Q::zero()).min(full),
                        Law::Premium { measured, .. } => match &measured.upper {
                            Some(upper) => unit.max(&Q::zero()).min(upper),
                            None => unit.max(&Q::zero()),
                        },
                        Law::Exchange(_) => Q::zero(),
                    };
                    tuple.push((Resolution::Determined(capped), RuleBasisTag::Nominal));
                }
                if !rows.contains(&tuple) {
                    rows.push(tuple);
                }
                // Where cells are nonconstant bounded intervals, include both
                // low and high endpoint combinations across the group.
                let mut lo_tuple = Vec::with_capacity(members.len());
                let mut hi_tuple = Vec::with_capacity(members.len());
                let mut has_endpoints = false;
                for &(claim_idx, ref leg) in &members {
                    let cell = report.award(leg);
                    if let (Opt::Some { value: lo }, Opt::Some { value: hi }) =
                        (&cell.low, &cell.high)
                    {
                        if lo != hi {
                            has_endpoints = true;
                        }
                        let cap = |u: &Q| match &claims[claim_idx].settlement.law {
                            Law::Complement { full, .. } => u.max(&Q::zero()).min(full),
                            Law::Premium { measured, .. } => match &measured.upper {
                                Some(upper) => u.max(&Q::zero()).min(upper),
                                None => u.max(&Q::zero()),
                            },
                            Law::Exchange(_) => Q::zero(),
                        };
                        lo_tuple.push((Resolution::Determined(cap(lo)), RuleBasisTag::Nominal));
                        hi_tuple.push((Resolution::Determined(cap(hi)), RuleBasisTag::Nominal));
                    }
                }
                if has_endpoints && lo_tuple.len() == members.len() {
                    if !rows.contains(&lo_tuple) {
                        rows.push(lo_tuple);
                    }
                    if !rows.contains(&hi_tuple) {
                        rows.push(hi_tuple);
                    }
                }
            }

            // Shared-fixing fallback, review, and void branches:
            if members
                .iter()
                .any(|&(i, _)| claims[i].settlement.measurement().is_some_and(|m| m.delayed.is_some()))
            {
                let mut delayed_row = Vec::with_capacity(members.len());
                for &(i, ref leg) in &members {
                    if let Some((days, val)) =
                        claims[i].settlement.measurement().and_then(|m| m.delayed.clone())
                    {
                        delayed_row.push((
                            Resolution::Determined(val),
                            RuleBasisTag::FallbackDelayed {
                                business_days: days,
                            },
                        ));
                    } else {
                        delayed_row.push((
                            Resolution::Determined(leg.amount(&Q::zero()).max(&Q::zero())),
                            RuleBasisTag::Nominal,
                        ));
                    }
                }
                if !rows.contains(&delayed_row) {
                    rows.push(delayed_row);
                }
            }

            if members.iter().any(|&(i, _)| {
                claims[i]
                    .settlement
                    .measurement()
                    .is_some_and(|m| m.determination.is_some())
            }) {
                let mut rev_lo = Vec::with_capacity(members.len());
                let mut rev_hi = Vec::with_capacity(members.len());
                for &(i, ref leg) in &members {
                    if let Some((lo, hi)) = claims[i]
                        .settlement
                        .measurement()
                        .and_then(|m| m.determination.clone())
                    {
                        rev_lo.push((Resolution::Determined(lo), RuleBasisTag::ReviewLower));
                        rev_hi.push((Resolution::Determined(hi), RuleBasisTag::ReviewUpper));
                    } else {
                        let base = leg.amount(&Q::zero()).max(&Q::zero());
                        rev_lo.push((Resolution::Determined(base.clone()), RuleBasisTag::Nominal));
                        rev_hi.push((Resolution::Determined(base), RuleBasisTag::Nominal));
                    }
                }
                if !rows.contains(&rev_lo) {
                    rows.push(rev_lo);
                }
                if !rows.contains(&rev_hi) {
                    rows.push(rev_hi);
                }
            }

            if members.iter().any(|&(i, _)| claims[i].admits_void_refund) {
                let void_row: Vec<_> = members
                    .iter()
                    .map(|&(i, ref leg)| {
                        if claims[i].admits_void_refund {
                            (Resolution::VoidRefund, RuleBasisTag::VoidRefund)
                        } else {
                            (
                                Resolution::Determined(leg.amount(&Q::zero()).max(&Q::zero())),
                                RuleBasisTag::Nominal,
                            )
                        }
                    })
                    .collect();
                if !rows.contains(&void_row) {
                    rows.push(void_row);
                }
            }

            factors.push((indices, rows));
        }

        // A constitutive constraint over claims no fixing couples is a joint
        // factor of its own: its allowed determinations are its rows, so a
        // set of n exclusive claims has n + 1 worlds, never 2^n filtered
        // down. A claim that admits a void can be voided in any of them.
        let mut absorbed = vec![false; constraints.len()];
        let mut taken: BTreeSet<usize> = BTreeSet::new();
        for (c_idx, c) in constraints.iter().enumerate() {
            if c.claim_indices.is_empty()
                || c.claim_indices
                    .iter()
                    .any(|i| !standalone.contains(i) || taken.contains(i))
            {
                continue;
            }
            for tuple in &c.allowed {
                if tuple.len() != c.claim_indices.len() {
                    return Err("constraint tuple does not state every claim it constrains".into());
                }
            }
            let mut rows: Vec<Vec<(Resolution, RuleBasisTag)>> = c
                .allowed
                .iter()
                .map(|tuple| {
                    tuple
                        .iter()
                        .map(|r| (r.clone(), RuleBasisTag::Nominal))
                        .collect()
                })
                .collect();
            for (col, &i) in c.claim_indices.iter().enumerate() {
                if !claims[i].admits_void_refund {
                    continue;
                }
                let mut voided = Vec::new();
                for row in &rows {
                    let mut v = row.clone();
                    v[col] = (Resolution::VoidRefund, RuleBasisTag::VoidRefund);
                    if !rows.contains(&v) && !voided.contains(&v) {
                        voided.push(v);
                    }
                }
                rows.extend(voided);
            }
            taken.extend(c.claim_indices.iter().copied());
            absorbed[c_idx] = true;
            factors.push((c.claim_indices.clone(), rows));
        }
        standalone.retain(|i| !taken.contains(i));

        for idx in standalone {
            let entry = &claims[idx];
            let mut branches = Vec::new();
            match &entry.settlement.law {
                Law::Complement { full, .. } => {
                    branches.push(vec![(Resolution::Determined(Q::zero()), RuleBasisTag::Nominal)]);
                    if !full.is_zero() {
                        branches.push(vec![(
                            Resolution::Determined(full.clone()),
                            RuleBasisTag::Nominal,
                        )]);
                    }
                }
                Law::Premium { measured, .. } => {
                    branches.push(vec![(Resolution::Determined(Q::zero()), RuleBasisTag::Nominal)]);
                    if let Some(upper) = &measured.upper {
                        if !upper.is_zero() {
                            branches.push(vec![(
                                Resolution::Determined(upper.clone()),
                                RuleBasisTag::Nominal,
                            )]);
                        }
                    }
                }
                Law::Exchange(_) => {
                    branches.push(vec![(Resolution::Pending, RuleBasisTag::Nominal)]);
                }
            }
            if entry.admits_void_refund {
                branches.push(vec![(Resolution::VoidRefund, RuleBasisTag::VoidRefund)]);
            }
            factors.push((vec![idx], branches));
        }

        // Cross independent factors and filter by constitutive constraints.
        let n_claims = claims.len();
        let mut assignments: Vec<Vec<Option<(Resolution, RuleBasisTag)>>> =
            vec![vec![None; n_claims]];
        for (indices, rows) in &factors {
            let mut next = Vec::with_capacity(assignments.len() * rows.len());
            for prefix in &assignments {
                for row in rows {
                    let mut candidate = prefix.clone();
                    for (&claim_idx, val) in indices.iter().zip(row) {
                        candidate[claim_idx] = Some(val.clone());
                    }
                    // Prune immediately against any fully-bound constitutive constraint.
                    let permitted = constraints
                        .iter()
                        .zip(&absorbed)
                        .filter(|(_, done)| !**done)
                        .all(|(c, _)| {
                        if c.claim_indices.iter().any(|&i| candidate.get(i).and_then(Option::as_ref).is_none()) {
                            return true;
                        }
                        // Void/Review branches are only excluded if explicitly covered.
                        let all_nominal = c.claim_indices.iter().all(|&i| {
                            matches!(candidate[i], Some((_, RuleBasisTag::Nominal)))
                        });
                        if !all_nominal {
                            return true;
                        }
                        let tuple: Vec<Resolution> = c
                            .claim_indices
                            .iter()
                            .filter_map(|&i| candidate[i].as_ref().map(|(r, _)| r.clone()))
                            .collect();
                        c.allowed.contains(&tuple)
                    });
                    if permitted {
                        next.push(candidate);
                    }
                }
            }
            assignments = next;
        }

        if assignments.is_empty() {
            return Err("constitutive constraints left an empty world domain Γ".into());
        }

        // Cross with non-numeraire asset mark endpoints.
        let mut mark_combos: Vec<Vec<AssetMark>> = vec![Vec::new()];
        for (asset, [lo, hi]) in asset_bounds {
            let endpoints = if lo == hi {
                vec![lo.clone()]
            } else {
                vec![lo.clone(), hi.clone()]
            };
            let mut next = Vec::with_capacity(mark_combos.len() * endpoints.len());
            for prefix in &mark_combos {
                for rate in &endpoints {
                    let mut row = prefix.clone();
                    row.push(AssetMark {
                        asset: asset.clone(),
                        rate_in_numeraire: rate.clone(),
                    });
                    next.push(row);
                }
            }
            mark_combos = next;
        }

        let mut worlds = Vec::with_capacity(assignments.len() * mark_combos.len());
        for assign in &assignments {
            let mut resolutions = Vec::with_capacity(n_claims);
            let mut basis_tags = Vec::with_capacity(n_claims);
            for slot in assign {
                let (res, tag) = slot
                    .as_ref()
                    .ok_or("incomplete claim assignment in world domain")?;
                resolutions.push(res.clone());
                basis_tags.push(tag.clone());
            }
            for marks in &mark_combos {
                worlds.push(WorldPoint {
                    resolutions: resolutions.clone(),
                    basis_tags: basis_tags.clone(),
                    asset_marks: marks.clone(),
                });
            }
        }

        Ok(Self {
            claims,
            assets,
            worlds,
        })
    }

    /// Verify in `#![no_std]` `exact` (`joint_basis` + `check_multi_basis_payoff_infimum`)
    /// that a portfolio's net signed claim quantities (`signed_contracts` per
    /// claim in `self.claims`, including held inventory + executed legs) have
    /// a finite lower bound across every infinite tail ray of every shared
    /// [`view::terms::Fixing`] — refuting naked unbounded-loss tails while
    /// certifying hedged verticals and spreads whose tail slopes cancel!
    pub fn check_tail_solvency(&self, signed_contracts: &[Q]) -> Result<(), String> {
        if signed_contracts.len() != self.claims.len() {
            return Err("tail solvency vector length differs from world claims".into());
        }
        let mut by_fixing: Vec<(view::terms::Fixing, UnderlyingDomain, Vec<Measured>)> = Vec::new();
        for (entry, qty) in self.claims.iter().zip(signed_contracts) {
            if qty.is_zero() {
                continue;
            }
            let Some(m) = entry.settlement.measurement() else {
                continue;
            };
            let mult = match &entry.settlement.law {
                Law::Complement { .. } => Q::one(),
                Law::Premium { multiplier, .. } => multiplier.clone(),
                Law::Exchange(_) => continue,
            };
            let scaled = m.normal.scale(&qty.mul(&mult));
            if let Some((_, dom, legs)) = by_fixing.iter_mut().find(|(f, _, _)| *f == m.fixing) {
                if *dom != m.domain {
                    *dom = UnderlyingDomain::FullLine;
                }
                legs.push(scaled);
            } else {
                by_fixing.push((m.fixing.clone(), m.domain, vec![scaled]));
            }
        }
        for (_, domain, legs) in by_fixing {
            let basis = joint_basis(domain, &legs);
            // The kernel states the infimum of the joint payoff over the
            // whole underlying domain, tails included, or refutes it.
            match check_multi_basis_payoff_infimum(std::slice::from_ref(&basis)) {
                Verdict::Established { .. } => {}
                Verdict::Refuted { .. } => {
                    return Err("portfolio has unbounded loss along an underlying tail ray".into())
                }
                Verdict::Rejected { .. } => {
                    return Err("kernel rejected joint payoff infimum check".into())
                }
            }
        }
        Ok(())
    }

    /// Index of `(origin, listing)` in `self.claims`, if present.
    pub fn claim_index(&self, origin: &str, listing: &Key) -> Option<usize> {
        self.claims
            .iter()
            .position(|c| c.origin == origin && &c.listing == listing)
    }
}

/// One capital pool at a connected account and asset.
#[derive(Clone, PartialEq, Eq)]
pub struct PoolAccount {
    pub origin: String,
    pub account: String,
    pub asset: Key,
    pub available_cash: Q,
    pub numeraire_rate: Q,
    pub maintenance_floor: Q,
}

///Held claim position in the desk's live bankroll, paired with its compiled
/// settlement terms and venue fee schedule so untouched inventory is always
/// included in the log-wealth base and available for early-exit unwinding.
#[derive(Clone)]
pub struct HeldClaim {
    pub origin: String,
    pub account: String,
    pub holding: Holding,
    pub principal_basis: Q,
    pub venue: Arc<Venue>,
    pub settlement: Arc<Settlement>,
}

/// Working resting order currently open at a venue, eligible for cancel or
/// cancel-replace.
#[derive(Clone, PartialEq, Eq)]
pub struct WorkingOrder {
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub limit: Q,
    pub remaining_qty: Q,
}

/// Complete multi-pool, multi-asset bankroll state of the desk at a cut.
#[derive(Clone)]
pub struct BankrollState {
    pub numeraire: Key,
    pub pools: Vec<PoolAccount>,
    pub holdings: Vec<HeldClaim>,
    pub working_orders: Vec<WorkingOrder>,
    /// Ledgers, positions and orders the view holds that are not in this
    /// state, by reason. Nothing the view holds is left out unnamed.
    pub refusals: BTreeMap<String, u64>,
}

impl BankrollState {
    /// Construct a bankroll state directly from explicit pools and holdings
    /// (used both by live [`Self::from_view`] and deterministic controls).
    pub fn new(
        numeraire: Key,
        pools: Vec<PoolAccount>,
        holdings: Vec<HeldClaim>,
        working_orders: Vec<WorkingOrder>,
    ) -> Result<Self, String> {
        if pools.is_empty() {
            return Err("bankroll requires at least one capital pool".into());
        }
        for p in &pools {
            if p.available_cash.is_negative()
                || !p.numeraire_rate.is_positive()
                || p.maintenance_floor.is_negative()
                || p.available_cash.compare(&p.maintenance_floor) == Cmp::Less
            {
                return Err("pool violates positive numeraire rate or maintenance floor".into());
            }
        }
        Ok(Self {
            numeraire,
            pools,
            holdings,
            working_orders,
            refusals: BTreeMap::new(),
        })
    }

    /// Build the live production bankroll state from `View` across all accounts
    /// that pass funding and production clearing admission, deriving non-numeraire
    /// asset marks from live executable spot/exchange books where available.
    pub fn from_view(
        view: &View,
        compiler: &mut Compiler,
        numeraire: Key,
    ) -> Result<Self, String> {
        // Discover live executable bid marks into `numeraire` for non-numeraire assets.
        let mut spot_marks: BTreeMap<(String, Key), Q> = BTreeMap::new();
        for ((origin, _), book) in view.books() {
            let Some(declared) = view.listing(&book.listing) else {
                continue;
            };
            if let Ok(Some(delivery)) = intake::forecast::delivery(view, &declared) {
                let base_key = scoped_key(delivery.exchange.base.id());
                let quote_key = scoped_key(delivery.exchange.quote.id());
                if quote_key == numeraire {
                    if let Some(best_bid) = book.bids.first() {
                        if best_bid.price.is_positive() {
                            spot_marks.insert((origin.clone(), base_key), best_bid.price.clone());
                        }
                    }
                }
            }
        }

        let mut pools = Vec::new();
        let mut holdings = Vec::new();
        let mut seen_pools = BTreeSet::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut refuse = |reason: String| *refusals.entry(reason).or_default() += 1;

        for ledger in view.accounts().values() {
            let domain = match intake::clearing::domain(view, ledger) {
                Ok(domain) => domain,
                Err(reason) => {
                    refuse(format!("ledger: clearing domain: {reason}"));
                    continue;
                }
            };
            if domain.environment != "production" {
                refuse("ledger: not a production clearing domain".into());
                continue;
            }
            let Funded::Admits { left } =
                view.check_funded(&ledger.origin, &ledger.account, &ledger.asset, &Q::zero())
            else {
                refuse("ledger: funding not established".into());
                continue;
            };
            let asset_key = scoped_key(ledger.asset.id());
            let rate = if asset_key == numeraire {
                Q::one()
            } else if let Some(mark) = spot_marks.get(&(ledger.origin.clone(), asset_key.clone())) {
                mark.clone()
            } else {
                refuse("ledger: no executable bid for its asset in the numeraire".into());
                continue;
            };
            if left.is_negative() {
                refuse("ledger: funded balance below zero".into());
                continue;
            }
            let pool_id = (
                ledger.origin.clone(),
                ledger.account.clone(),
                asset_key.clone(),
            );
            if seen_pools.insert(pool_id) {
                pools.push(PoolAccount {
                    origin: ledger.origin.clone(),
                    account: ledger.account.clone(),
                    asset: asset_key,
                    available_cash: left,
                    numeraire_rate: rate,
                    maintenance_floor: Q::zero(),
                });
            }

            // Collect held claim positions on this production ledger.
            for pos in view.positions().into_values() {
                if pos.origin != ledger.origin || pos.account != ledger.account {
                    continue;
                }
                // A position is counted in the pool its asset names, once.
                if pos.asset.as_ref().is_some_and(|asset| *asset != ledger.asset) {
                    continue;
                }
                let instrument = &pos.listing;
                if pos.qty.is_zero() {
                    continue;
                }
                let Some(declared) = view.listing(instrument) else {
                    refuse("position: no listing declaration".into());
                    continue;
                };
                let settlement = match compiler.compile(view, &declared) {
                    Ok(settlement) => settlement,
                    Err(reason) => {
                        refuse(format!("position: settlement terms: {reason}"));
                        continue;
                    }
                };
                if matches!(settlement.law, Law::Exchange(_)) {
                    // An asset delivered is a balance of its pool, not a claim.
                    continue;
                }
                let venue = match Fold::venue(view, &ledger.origin, instrument) {
                    Ok((Ok(venue), ..)) => venue,
                    Ok((Err(reason), ..)) | Err(reason) => {
                        refuse(format!("position: venue terms: {reason}"));
                        continue;
                    }
                };
                let (side, qty) = if pos.qty.is_positive() {
                    (Side::Buy, pos.qty.clone())
                } else {
                    (Side::Sell, pos.qty.neg())
                };
                holdings.push(HeldClaim {
                    origin: ledger.origin.clone(),
                    account: ledger.account.clone(),
                    holding: Holding {
                        listing: scoped_key(instrument.id()),
                        side,
                        quantity: qty,
                    },
                    principal_basis: Q::zero(),
                    venue: Arc::new(venue),
                    settlement: Arc::new(settlement),
                });
            }
        }

        // Collect open working orders from open reserves where the listing is known.
        let mut working_orders = Vec::new();
        for ((origin, account, client_id), reserve) in view.open_reserves() {
            if let Some(order) = view
                .accounts()
                .get(&(origin.clone(), account.clone(), scoped_key(reserve.asset.id())))
                .and_then(|l| {
                    l.orders
                        .values()
                        .find(|o| o.client_order_id == *client_id && !o.terminal)
                })
            {
                let mut rem = order.qty.clone();
                if let Some(f) = &order.filled {
                    rem = rem.sub(f);
                }
                if rem.is_positive() {
                    working_orders.push(WorkingOrder {
                        origin: origin.clone(),
                        account: account.clone(),
                        client_order_id: client_id.clone(),
                        listing: order.listing.clone(),
                        side: order.side,
                        limit: order.limit.clone(),
                        remaining_qty: rem,
                    });
                }
            }
        }

        let mut state = Self::new(numeraire, pools, holdings, working_orders)?;
        state.refusals = refusals;
        Ok(state)
    }

    /// Total starting bankroll value in the common numeraire across all pools.
    pub fn total_liquid_numeraire(&self) -> Result<PosQ, String> {
        let mut sum = Q::zero();
        for p in &self.pools {
            sum = sum.add(&p.available_cash.mul(&p.numeraire_rate));
        }
        match sum {
            Q::Of {
                sign: exact::num::Sign::Pos,
                size,
            } => Ok(size),
            Q::Zero | Q::Of { .. } => {
                Err("total liquid bankroll in numeraire must be strictly positive".into())
            }
        }
    }

    /// Pool index for `(origin, asset)` (aggregating or selecting the active
    /// production pool holding `asset` on `origin`).
    pub fn pool_index(&self, origin: &str, asset: &Key) -> Result<usize, String> {
        self.pools
            .iter()
            .position(|p| p.origin == origin && &p.asset == asset)
            .ok_or_else(|| "no funded pool holds the asset at the origin".to_owned())
    }

    /// Project the pools into `#![no_std]` [`PolicyState`] at `information_class = 0`.
    pub fn policy_state(&self) -> PolicyState {
        PolicyState {
            information_class: 0,
            pools: self
                .pools
                .iter()
                .zip(1..)
                .map(|(p, id)| PolicyPool {
                    pool_id: id,
                    // Each pool is its own accounting unit: no two pools net.
                    unit_id: id,
                    opening_cash: p.available_cash.clone(),
                    numeraire_rate: p.numeraire_rate.clone(),
                })
                .collect(),
        }
    }

    /// Unique `(origin, asset)` keys of `self.pools`, in pool order.
    pub fn pool_keys(&self) -> Vec<(String, Key)> {
        self.pools
            .iter()
            .map(|p| (p.origin.clone(), p.asset.clone()))
            .collect()
    }

}

/// The agreement a listing is declared under (its `event`) when that
/// declaration, as the view resolves it, states `mutually_exclusive`: at most
/// one listing under it pays. Both are the venue's own parameters; where the
/// venue states neither, nothing is inferred.
pub fn exclusive_event(listing: &view::state::Listing) -> Option<Key> {
    let term = |param: &exact::schema::Param, code: &[u8]| {
        param.quantity.id().registry() == b"term" && param.quantity.id().code() == code
    };
    let exclusive = listing.params.iter().any(|p| {
        term(p, b"mutually_exclusive") && matches!(p.value, ParamValue::Flag { value: true })
    });
    if !exclusive {
        return None;
    }
    listing.params.iter().find_map(|p| {
        let ParamValue::Agreement { agreement } = &p.value else {
            return None;
        };
        term(p, b"event").then(|| scoped_key(agreement.id()))
    })
}

/// The venue's declared exclusivity, as constitutive constraints over
/// `claims`: claims under one exclusive event are determined so that at most
/// one pays its full award. Every allowed determination is all of them at
/// zero, or exactly one at its full award. Only claims whose law pays a fixed
/// full award are constrained.
pub fn declared_exclusivity(view: &View, claims: &[ClaimEntry]) -> Vec<ConstitutiveConstraint> {
    let mut groups: BTreeMap<Key, Vec<usize>> = BTreeMap::new();
    for (i, claim) in claims.iter().enumerate() {
        let Law::Complement { full, .. } = &claim.settlement.law else {
            continue;
        };
        if !full.is_positive() {
            continue;
        }
        let agreement = Agreement::of(Scoped::of(&claim.listing.0, &claim.listing.1));
        if let Some(event) = view.listing(&agreement).and_then(|l| exclusive_event(&l)) {
            groups.entry(event).or_default().push(i);
        }
    }
    let mut constraints = Vec::new();
    for members in groups.into_values() {
        if members.len() < 2 {
            continue;
        }
        let mut allowed = vec![vec![Resolution::Determined(Q::zero()); members.len()]];
        for (col, &i) in members.iter().enumerate() {
            let Law::Complement { full, .. } = &claims[i].settlement.law else {
                continue;
            };
            let mut one = vec![Resolution::Determined(Q::zero()); members.len()];
            one[col] = Resolution::Determined(full.clone());
            allowed.push(one);
        }
        constraints.push(ConstitutiveConstraint {
            claim_indices: members,
            allowed,
        });
    }
    constraints
}
