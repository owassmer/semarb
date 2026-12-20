//! Custody reconstructs quoted-resource consumption from the actual wire order.
//!
//! No proposer-supplied capacity, resource index or reservation list is trusted here. The
//! current canonical view supplies the source inventory and all outstanding durable uses.
//! Unfilled remainder of a resting limit order is not represented as already observed depth.

use codec::order_wire::{decode_order_wire, DecodedOrderWire, OrderQtyWire};
use exact::certificate::Verdict;
use exact::instant::UtcInstant;
use exact::liquidity::RouteUse;
use exact::name::Agreement;
use exact::num::{Cmp, Mag, Sign, Q};
use exact::schema::Side;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use tape::record::Seq;
use view::liquidity::{
    check_inventory_uses, reserved_uses_with_extra, RecordedLiquidityReservation, RecordedRouteUse,
};

/// Historical taking-order book witness schema retained for decoding legacy persisted `OrderIntent`
/// payloads in `capture::orders::audit::Auditor`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CellWitness {
    pub slot: u32,
    pub book_seq: u64,
    pub receipt_seq: u64,
    pub epoch: u64,
    pub flags: u8,
}

/// One solicitation can be accepted once. Check it before reading a
/// book, including the WAL entries that have yet to reach the fold.
fn bilateral(
    view: &view::View,
    origin: &str,
    wire: &DecodedOrderWire,
    extra: &[(view::ReserveKey, &RecordedLiquidityReservation)],
) -> Result<Option<CheckedLiquidity>, String> {
    let OrderQtyWire::RfqQuote { rfq_id, .. } = &wire.qty else {
        return Ok(None);
    };
    let record = view.open_rfqs().get(&(origin.to_owned(), rfq_id.clone()))
        .ok_or("unknown_rfq_id")?;
    if record.action != view::RfqAction::Created
        || record.listing.id().code() != wire.listing_code.as_bytes()
        || view.origin_state(origin).in_maintenance
    {
        return Err("inactive_rfq".into());
    }
    let claimed = |key: &view::ReserveKey, held: &RecordedLiquidityReservation| {
        key.0 == origin && held.solicitation.as_ref() == Some(rfq_id)
    };
    if extra.iter().any(|(key, held)| claimed(key, held))
        || view.solicitation_committed(origin, rfq_id)
    {
        return Err("rfq_already_committed".into());
    }
    Ok(Some(CheckedLiquidity {
        reservation: RecordedLiquidityReservation {
            solicitation: Some(rfq_id.clone()),
            cut: view.cut_u64(),
            uses: Vec::new(),
        },
        evidence_seqs: vec![Seq(record.cut)],
    }))
}

/// Frozen routing evidence for one native order. Market depth and local
/// commitments are supplied only at exercise. No custody mailbox is read.
pub struct PreparedBook {
    book: view::liquidity::PreparedBook,
}

impl PreparedBook {
    pub fn bind(
        folded: &view::Folded,
        origin: &str,
        wire: &DecodedOrderWire,
        at: &UtcInstant,
    ) -> Result<Self, String> {
        let state = folded.view.origin_state(origin);
        if state.in_maintenance {
            return Err("liquidity_origin_in_maintenance".into());
        }
        let listing = folded.view.resolved_listing_by_code(origin, &wire.listing_code)
            .ok_or("liquidity_listing_unestablished")?.agreement;
        let book = view::liquidity::PreparedBook::bind(&folded.view, origin, &listing, at)?;
        Ok(Self { book })
    }

    pub fn current(&self) -> bool {
        self.book.current()
    }

    pub fn on_invalidate(&self, dirty: &std::sync::Arc<std::sync::atomic::AtomicBool>) {
        self.book.on_invalidate(dirty);
    }

    /// Weak, enqueue-only subscription. A stale proof signals immediately.
    pub fn notify(&self, listener: &std::sync::Arc<dyn Fn() + Send + Sync>) {
        self.book.notify(listener);
    }

    pub fn valid_at(&self, at: &UtcInstant) -> bool {
        self.book.valid_at(at)
    }
}

#[derive(Clone)]
pub struct CheckedLiquidity {
    pub reservation: RecordedLiquidityReservation,
    pub evidence_seqs: Vec<Seq>,
}

/// Reconstruct the maximal displayed consumption at the limit (or quote amount), then check it
/// jointly with the custodian's recorded reservations. This is an observed-capacity bound, not a
/// promise of fills; the economic policy separately has to cover partial/no-fill trajectories.
pub fn admit_wire_liquidity(
    folded: &view::Folded,
    origin: &str,
    body: &Value,
    at: &UtcInstant,
) -> Result<CheckedLiquidity, String> {
    admit_wire_liquidity_with_overlay(folded, origin, body, at, &[])
}

/// Like [`admit_wire_liquidity`], additionally accounting for pending boundary reservations whose
/// intents were sequenced at or after `folded.view.cut_u64()` and have not yet reached the fold.
pub fn admit_wire_liquidity_with_overlay(
    folded: &view::Folded,
    origin: &str,
    body: &Value,
    at: &UtcInstant,
    extra: &[(view::ReserveKey, &RecordedLiquidityReservation)],
) -> Result<CheckedLiquidity, String> {
    let wire = decode_order_wire(origin, body, folded).map_err(str::to_owned)?;
    admit_wire_liquidity_with_overlay_decoded(folded, origin, &wire, at, extra)
}

/// Like [`admit_wire_liquidity_with_overlay`], accepting an already-decoded [`DecodedOrderWire`]
/// to avoid re-parsing the outbound wire body.
pub fn admit_wire_liquidity_with_overlay_decoded(
    folded: &view::Folded,
    origin: &str,
    wire: &DecodedOrderWire,
    at: &UtcInstant,
    extra: &[(view::ReserveKey, &RecordedLiquidityReservation)],
) -> Result<CheckedLiquidity, String> {
    let view = &folded.view;
    let listing = view
        .resolved_listing_by_code(origin, &wire.listing_code)
        .ok_or("liquidity_listing_unestablished")?;
    if let Some(quote) = bilateral(view, origin, wire, extra)? {
        return Ok(quote);
    }
    if wire.post_only {
        // A post-only order may only rest passively (the venue refuses it if it would cross the
        // spread), so it consumes no displayed liquidity and requires no market book read.
        return Ok(CheckedLiquidity {
            reservation: RecordedLiquidityReservation {
                solicitation: None,
                cut: view.cut_u64(),
                uses: Vec::new(),
            },
            evidence_seqs: Vec::new(),
        });
    }
    let inventory = view::liquidity::LiquidityInventory::for_orders(
        folded,
        at,
        std::iter::once((origin.to_owned(), listing.agreement.clone())).chain(extra.iter().flat_map(
            |(_, r)| {
                r.uses
                    .iter()
                    .map(|u| (u.native.origin.clone(), u.native.listing.clone()))
            },
        )),
    );
    let held = reserved_uses_with_extra(view, &inventory, extra)
        .map_err(|e| format!("liquidity_reservation_binding:{e:?}"))?;
    let (proposed, result) = project_decoded(view.cut_u64(), &listing.agreement, &inventory, origin, wire)?;
    match check_inventory_uses(&inventory.resources, &inventory.routes, &held, &proposed) {
        Verdict::Established { .. } => {}
        Verdict::Refuted { .. } => return Err("liquidity_capacity_exceeded".to_owned()),
        Verdict::Rejected { .. } => return Err("liquidity_inventory_rejected".to_owned()),
    }
    Ok(result)
}

impl CheckedLiquidity {
    pub fn encoded(&self) -> Result<Value, String> {
        codec::liquidity::encode_reservation(&self.reservation)
    }
}

/// Bind the native wire to the exact depth that would be consumed. The
/// callers independently verify it as proposed or already reserved, never both.
fn project_decoded(
    cut: u64,
    listing: &Agreement,
    inventory: &view::liquidity::LiquidityInventory,
    origin: &str,
    wire: &DecodedOrderWire,
) -> Result<(Vec<RouteUse>, CheckedLiquidity), String> {
    if wire.post_only {
        // A post-only order may only rest passively (the venue refuses it if it would cross the
        // spread), so it consumes no displayed liquidity and requires no market book read.
        return Ok((
            Vec::new(),
            CheckedLiquidity {
                reservation: RecordedLiquidityReservation {
                    solicitation: None,
                    cut,
                    uses: Vec::new(),
                },
                evidence_seqs: Vec::new(),
            },
        ));
    }
    let mut routes: Vec<_> = inventory
        .routes_for(origin, listing)
        .filter(|r| r.key.side == wire.side)
        .collect();
    routes.sort_by(|a, b| {
        let ordering = match a.key.price.compare(&b.key.price) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        };
        match wire.side {
            Side::Buy => ordering,
            Side::Sell => ordering.reverse(),
        }
    });
    // A known empty native side is different from missing source coverage or a retired book.
    if !inventory.has_native_book(origin, listing) {
        return Err("liquidity_authoritative_book_unestablished".to_owned());
    }
    if inventory
        .obligations
        .iter()
        .any(|gap| gap.origin == origin && &gap.listing == listing)
    {
        return Err("liquidity_source_obligation".to_owned());
    }
    let (mut quantity, mut quote, limit) = match &wire.qty {
        OrderQtyWire::ContractsAtLimit {
            qty, limit_price, ..
        } => (Some(qty.clone()), None, Some(limit_price)),
        OrderQtyWire::QuoteBuy { quote_size } => (None, Some(quote_size.clone()), None),
        OrderQtyWire::RfqQuote { .. } => return Err("bilateral_quote_on_book".into()),
    };
    let mut proposed = Vec::new();
    let mut recorded = Vec::new();
    let mut evidence = Vec::new();
    for route in routes {
        if let Some(limit) = limit {
            let outside = match wire.side {
                Side::Buy => matches!(route.key.price.compare(limit), Cmp::Greater),
                Side::Sell => matches!(route.key.price.compare(limit), Cmp::Less),
            };
            if outside {
                continue;
            }
        }
        let capacity = inventory
            .route_capacity(route.id)
            .ok_or("liquidity_route_inventory_mismatch")?;
        let mut take = capacity.capacity.clone();
        if let Some(remaining) = &quantity {
            if remaining.is_zero() {
                break;
            }
            if matches!(remaining.compare(&take), Cmp::Less) {
                take = remaining.clone();
            }
        }
        if let Some(remaining) = &quote {
            if remaining.is_zero() {
                break;
            }
            if let Q::Of {
                sign: Sign::Pos,
                size: price,
            } = &route.key.price
            {
                let affordable = remaining.mul(&price.reciprocal().to_q());
                if matches!(affordable.compare(&take), Cmp::Less) {
                    take = affordable;
                }
            }
        }
        if !take.is_positive() {
            continue;
        }
        if let Some(remaining) = &mut quantity {
            *remaining = remaining.sub(&take);
        }
        if let Some(remaining) = &mut quote {
            let cost = route.key.price.mul(&take);
            if cost.is_positive() {
                *remaining = remaining.sub(&cost);
            }
        }
        proposed.push(RouteUse {
            route_id: route.id,
            quantity: take.clone(),
        });
        recorded.push(RecordedRouteUse {
            native: route.key.clone(),
            resource: route.resource_key.clone(),
            observation: (*route.authoritative).clone(),
            quantity: take,
            mirror_term: route.mirror.as_ref().map(|m| m.term.clone()),
        });
        for record in route.records.iter() {
            match record {
                Mag::Small { value } => evidence.push(Seq(*value)),
                Mag::Wide { .. } => return Err("liquidity_record_sequence_overflow".to_owned()),
            }
        }
    }
    evidence.sort_unstable();
    evidence.dedup();
    // The reservation cites all liquidity observations it consumes. A socket
    // can have passed the ledger when it supplied those prices. Its evidence
    // ends at the exclusive receipt frontier, independently of the decision.
    let mut cut = cut;
    for used in &recorded {
        let through = used.observation.cut.checked_add(1)
            .ok_or("liquidity_record_sequence_overflow")?;
        cut = cut.max(through);
    }
    Ok((
        proposed,
        CheckedLiquidity {
            reservation: RecordedLiquidityReservation {
                solicitation: None,
                cut,
                uses: recorded,
            },
            evidence_seqs: evidence,
        },
    ))
}
