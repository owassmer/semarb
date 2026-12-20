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
use exact::num::{Cmp, Mag, PosMag, Sign, Q};
use exact::schema::{BookExtent, Side};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use tape::record::Seq;
use tape::shm::cells::{CellRead, NO_BOOK, NO_SEQUENCE, NOT_INTEGER};
use view::liquidity::{
    check_inventory_uses, reserved_uses_with_extra, RecordedLiquidityReservation, RecordedRouteUse,
};
use view::{Ladder, OriginState, Stamp};

// classified(wire_fact): base-10 decimal radix for tape::shm::cells fixed-point book levels
const DECIMAL_BASE: u128 = 10;

/// Witness recording the exact Plane 2 shared-memory book cell read at taking-order admission,
/// persisted in `OrderIntent` so `capture::orders::audit::Auditor` verifies it strictly from tape
/// with zero live SHM dependency.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CellWitness {
    pub slot: u32,
    pub book_seq: u64,
    pub receipt_seq: u64,
    pub epoch: u64,
    pub flags: u8,
}

/// Convert one fixed-point `(units, scale)` decimal from [`CellRead`] into an exact rational `Q`.
pub fn scaled_i64_to_q(units: i64, scale: u8) -> Result<Q, String> {
    let denom = DECIMAL_BASE
        .checked_pow(u32::from(scale))
        .ok_or_else(|| format!("liquidity_cell_scale_overflow:{scale}"))?;
    let denom = PosMag::from_mag(Mag::from_u128(denom))
        .ok_or_else(|| "liquidity_cell_zero_denom".to_owned())?;
    let sign = if units < 0 { Sign::Neg } else { Sign::Pos };
    Ok(Q::from_ratio(sign, Mag::from_u64(units.unsigned_abs()), denom))
}

/// Project one Plane 2 shared-memory [`CellRead`] into a single-listing [`view::Market`] so the
/// exact canonical [`view::liquidity::LiquidityInventory`] and `exact::liquidity` verifier judge
/// taking orders against the exact same law with zero duplicated liquidity math.
pub fn cell_read_to_market(
    origin: &str,
    listing: &Agreement,
    cell: &CellRead,
) -> Result<view::Market, String> {
    let mut market = view::Market::default();
    apply_cell(&mut market, origin, listing, cell)?;
    Ok(market)
}

/// Apply the cell's complete decimal ladders in their own units. Both the
/// follower and custody use the fold's snapshot rules at the cell's receipt.
pub fn apply_cell(
    market: &mut view::Market,
    origin: &str,
    listing: &Agreement,
    cell: &CellRead,
) -> Result<(), &'static str> {
    if (cell.flags & NO_BOOK) != 0 {
        return Err("liquidity_authoritative_book_unestablished");
    }
    if (cell.flags & NOT_INTEGER) != 0 {
        return Err("liquidity_cell_not_integer");
    }
    let bids = Ladder::from_units(&cell.bids, cell.bid_scales, true).ok_or("liquidity_cell_invalid_bids")?;
    let asks = Ladder::from_units(&cell.asks, cell.ask_scales, false).ok_or("liquidity_cell_invalid_asks")?;
    let sequence = (cell.flags & NO_SEQUENCE == 0).then_some(cell.book_sequence);
    market.snapshot(
        origin, cell.stream_id, listing, BookExtent::Full, &[], &[], sequence,
        OriginState { epoch: cell.epoch, in_maintenance: false }, sequence.is_some(), None,
        cell.receipt, Stamp { wall_ns: cell.wall_ns, monotonic_ns: cell.monotonic_ns },
        Some((bids, asks)),
    );
    Ok(())
}

/// Convert a [`view::SocketBook`] replayed from tape into its exact [`CellRead`] representation:
/// every level of each side, as a book's shared-memory cell holds it (cells have no depth bound),
/// so `Auditor` replays taking orders against the same fixed-point book projection.
pub fn socket_book_to_cell_read(book: &view::SocketBook) -> CellRead {
    let (book_sequence, unsequenced) = match book.last_sequence {
        Some(sequence) => (sequence, 0),
        None => (0, NO_SEQUENCE),
    };
    match (book.bids.units(), book.asks.units()) {
        (Some((bid_price, bid_qty, bids)), Some((ask_price, ask_qty, asks))) => CellRead {
            seq: 0,
            book_sequence,
            receipt: book.cut,
            epoch: book.epoch,
            wall_ns: book.updated_at.wall_ns,
            monotonic_ns: book.updated_at.monotonic_ns,
            stream_id: book.stream_id,
            bid_scales: (bid_price, bid_qty),
            ask_scales: (ask_price, ask_qty),
            flags: unsequenced,
            bids: bids.collect(),
            asks: asks.collect(),
        },
        (None, _) | (_, None) => CellRead {
            seq: 0,
            book_sequence,
            receipt: book.cut,
            epoch: book.epoch,
            wall_ns: book.updated_at.wall_ns,
            monotonic_ns: book.updated_at.monotonic_ns,
            stream_id: book.stream_id,
            bid_scales: (0, 0),
            ask_scales: (0, 0),
            flags: NOT_INTEGER | unsequenced,
            bids: Vec::new(),
            asks: Vec::new(),
        },
    }
}

/// Verify taking-order displayed liquidity strictly from one Plane 2 shared-memory [`CellRead`]
/// against custody [`view::View`] terms and existing/pending reservations (zero universe `Market`,
/// zero `View` clone). Passive `post_only` orders return zero uses and `None` witness.
pub fn admit_wire_liquidity_from_cell(
    folded: &view::Folded,
    origin: &str,
    body: &Value,
    at: &UtcInstant,
    slot: u32,
    cell: &CellRead,
    extra: &[(view::ReserveKey, &RecordedLiquidityReservation)],
) -> Result<(CheckedLiquidity, Option<CellWitness>), String> {
    let wire = decode_order_wire(origin, body, folded).map_err(str::to_owned)?;
    admit_wire_liquidity_from_cell_decoded(folded, origin, &wire, at, slot, cell, extra)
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

/// Like [`admit_wire_liquidity_from_cell`], accepting an already-decoded [`DecodedOrderWire`] to
/// avoid re-parsing the outbound wire body.
pub fn admit_wire_liquidity_from_cell_decoded(
    folded: &view::Folded,
    origin: &str,
    wire: &DecodedOrderWire,
    at: &UtcInstant,
    slot: u32,
    cell: &CellRead,
    extra: &[(view::ReserveKey, &RecordedLiquidityReservation)],
) -> Result<(CheckedLiquidity, Option<CellWitness>), String> {
    let view = &folded.view;
    let listing = view
        .resolved_listing_by_code(origin, &wire.listing_code)
        .ok_or("liquidity_listing_unestablished")?;
    if let Some(quote) = bilateral(view, origin, wire, extra)? {
        return Ok((quote, None));
    }
    if wire.post_only {
        return Ok((
            CheckedLiquidity {
                reservation: RecordedLiquidityReservation {
                    solicitation: None,
                    cut: view.cut_u64(),
                    uses: Vec::new(),
                },
                evidence_seqs: Vec::new(),
            },
            None,
        ));
    }
    let origin_state = view.origin_state(origin);
    if origin_state.in_maintenance {
        return Err("liquidity_origin_in_maintenance".to_owned());
    }
    if cell.epoch != origin_state.epoch {
        return Err("liquidity_cell_stale_epoch".to_owned());
    }
    let local_market = cell_read_to_market(origin, &listing.agreement, cell)?;
    let inventory = view::liquidity::LiquidityInventory::for_orders_with_market(
        view,
        &local_market,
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
    check_cell(view.cut_u64(), &listing.agreement, &inventory, &held, origin, wire, slot, cell)
}

/// Frozen routing evidence for one native order. Market depth and local
/// commitments are supplied only at exercise. No custody mailbox is read.
pub struct PreparedBook {
    origin: String,
    listing: Agreement,
    cut: u64,
    epoch: u64,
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
        Ok(Self {
            origin: origin.to_owned(), listing, cut: folded.view.cut_u64(), epoch: state.epoch, book,
        })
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

    pub fn exercise(
        &self,
        wire: &DecodedOrderWire,
        slot: u32,
        cell: &CellRead,
        at: &UtcInstant,
        extra: &[(view::ReserveKey, &RecordedLiquidityReservation)],
    ) -> Result<(CheckedLiquidity, Option<CellWitness>), String> {
        if !self.current() || self.listing.id().code() != wire.listing_code.as_bytes() {
            return Err("liquidity_binding_changed".into());
        }
        if cell.epoch != self.epoch {
            return Err("liquidity_cell_stale_epoch".into());
        }
        let market = cell_read_to_market(&self.origin, &self.listing, cell)?;
        let (inventory, held) = self.book.exercise(&market, at, extra)?;
        check_cell(self.cut, &self.listing, &inventory, &held, &self.origin, wire, slot, cell)
    }
}

#[allow(clippy::too_many_arguments)]
fn check_cell(
    cut: u64,
    listing: &Agreement,
    inventory: &view::liquidity::LiquidityInventory,
    held: &[RouteUse],
    origin: &str,
    wire: &DecodedOrderWire,
    slot: u32,
    cell: &CellRead,
) -> Result<(CheckedLiquidity, Option<CellWitness>), String> {
    let (proposed, mut result) = project_decoded(cut, listing, inventory, origin, wire)?;
    match check_inventory_uses(&inventory.resources, &inventory.routes, held, &proposed) {
        Verdict::Established { .. } => {}
        Verdict::Refuted { .. } => return Err("liquidity_capacity_exceeded".to_owned()),
        Verdict::Rejected { .. } => return Err("liquidity_inventory_rejected".to_owned()),
    }
    let receipt_seq = Seq(cell.receipt);
    if !result.evidence_seqs.contains(&receipt_seq) {
        result.evidence_seqs.push(receipt_seq);
        result.evidence_seqs.sort_unstable();
    }
    Ok((
        result,
        Some(CellWitness {
            slot,
            book_seq: cell.book_sequence,
            receipt_seq: cell.receipt,
            epoch: cell.epoch,
            flags: cell.flags,
        }),
    ))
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
