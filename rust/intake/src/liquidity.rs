//! Custody reconstructs quoted-resource consumption from the actual wire order.
//!
//! No proposer-supplied capacity, resource index or reservation list is trusted here. The
//! current canonical view supplies the source inventory and all outstanding durable uses.
//! Unfilled remainder of a resting limit order is not represented as already observed depth.

use codec::order_wire::{decode_order_wire, OrderQtyWire};
use exact::certificate::Verdict;
use exact::instant::UtcInstant;
use exact::liquidity::RouteUse;
use exact::num::{Cmp, Mag, Sign, Q};
use exact::schema::Side;
use serde_json::Value;
use tape::record::Seq;
use view::liquidity::{
    check_inventory_uses, reserved_uses_with_extra, RecordedLiquidityReservation, RecordedRouteUse,
};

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
    let view = &folded.view;
    let wire = decode_order_wire(origin, body, folded).map_err(str::to_owned)?;
    let listing = view
        .resolved_listing_by_code(origin, &wire.listing_code)
        .ok_or("liquidity_listing_unestablished")?;
    if wire.post_only {
        // A post-only order may only rest passively (the venue refuses it if it would cross the
        // spread), so it consumes no displayed liquidity and requires no market book read.
        return Ok(CheckedLiquidity {
            reservation: RecordedLiquidityReservation {
                cut: view.cut_u64(),
                uses: Vec::new(),
            },
            evidence_seqs: Vec::new(),
        });
    }
    let inventory = view::liquidity::LiquidityInventory::for_orders(
        folded,
        at,
        std::iter::once((origin.to_owned(), listing.agreement)).chain(extra.iter().flat_map(
            |(_, r)| {
                r.uses
                    .iter()
                    .map(|u| (u.native.origin.clone(), u.native.listing.clone()))
            },
        )),
    );
    let held = reserved_uses_with_extra(view, &inventory, extra)
        .map_err(|e| format!("liquidity_reservation_binding:{e:?}"))?;
    let (proposed, result) = project(folded, &inventory, origin, body)?;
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
pub(crate) fn project(
    folded: &view::Folded,
    inventory: &view::liquidity::LiquidityInventory,
    origin: &str,
    body: &Value,
) -> Result<(Vec<RouteUse>, CheckedLiquidity), String> {
    let view = &folded.view;
    let wire = decode_order_wire(origin, body, folded).map_err(str::to_owned)?;
    let listing = view
        .resolved_listing_by_code(origin, &wire.listing_code)
        .ok_or("liquidity_listing_unestablished")?;
    if wire.post_only {
        // A post-only order may only rest passively (the venue refuses it if it would cross the
        // spread), so it consumes no displayed liquidity and requires no market book read.
        return Ok((
            Vec::new(),
            CheckedLiquidity {
                reservation: RecordedLiquidityReservation {
                    cut: view.cut_u64(),
                    uses: Vec::new(),
                },
                evidence_seqs: Vec::new(),
            },
        ));
    }
    let mut routes: Vec<_> = inventory
        .routes_for(origin, &listing.agreement)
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
    if !inventory.has_native_book(origin, &listing.agreement) {
        return Err("liquidity_authoritative_book_unestablished".to_owned());
    }
    if inventory
        .obligations
        .iter()
        .any(|gap| gap.origin == origin && gap.listing == listing.agreement)
    {
        return Err("liquidity_source_obligation".to_owned());
    }
    let (mut quantity, mut quote, limit) = match &wire.qty {
        OrderQtyWire::ContractsAtLimit {
            qty, limit_price, ..
        } => (Some(qty.clone()), None, Some(limit_price)),
        OrderQtyWire::QuoteBuy { quote_size } => (None, Some(quote_size.clone()), None),
        OrderQtyWire::RfqQuote { .. } => {
            // Bilateral RFQ quotes respond to an open RFQ rather than consuming displayed CLOB
            // book depth; custody liquidity consumption is verified separately against RFQ capacity.
            return Ok((
                Vec::new(),
                CheckedLiquidity {
                    reservation: RecordedLiquidityReservation {
                        cut: view.cut_u64(),
                        uses: Vec::new(),
                    },
                    evidence_seqs: Vec::new(),
                },
            ));
        }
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
            observation: route.authoritative.clone(),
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
    Ok((
        proposed,
        CheckedLiquidity {
            reservation: RecordedLiquidityReservation {
                cut: view.cut_u64(),
                uses: recorded,
            },
            evidence_seqs: evidence,
        },
    ))
}
