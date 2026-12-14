//! Durable Plane 1 Custody listing pin records (`capture:custody/pin-listing`).
//!
//! One canonical wire type ([`view::PinListing`]) flows unchanged from Plane 3's `catalog` Unix
//! socket onto the trading tape as a permanent `Record::Frame` (`origin = "capture"`,
//! `channel = "custody/pin-listing"`) and into [`crate::Fold`] and `capture::orders::audit::Auditor`
//! for exact cold replay with zero live Plane 3 dependency.

use tape::record::{Direction, Envelope, Record};
use view::encoding::{decode_all, Encoded};
use view::{Event, Folded, Op, PinListing, Stamp, PIN_LISTING_CHANNEL};

/// Origin recorded on durable pin frames.
pub const ORIGIN: &str = "capture";

/// Channel recorded on durable pin frames (`capture:custody/pin-listing`).
pub const CHANNEL: &str = PIN_LISTING_CHANNEL;

// classified(wire_fact): frame kind version 1 for durable capture:custody/pin-listing records
/// Frame kind for durable `capture:custody/pin-listing` records.
pub const FRAME_KIND_PIN_LISTING: u16 = 1;

/// Encode a [`PinListing`] as a permanent tape [`Record::Frame`] (`capture:custody/pin-listing`).
pub fn encode_record(pin: &PinListing) -> Record {
    let mut payload = Vec::new();
    pin.encode(&mut payload);
    Record::Frame {
        stream_id: 0,
        origin: ORIGIN.to_owned(),
        channel: CHANNEL.to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: FRAME_KIND_PIN_LISTING,
        payload,
    }
}

/// Decode and fail-closed validate a [`PinListing`] payload.
pub fn decode_payload(payload: &[u8]) -> Result<PinListing, String> {
    let pin: PinListing = decode_all(payload)
        .map_err(|err| format!("malformed pin_listing payload: {err}"))?;
    pin.validate().map_err(str::to_owned)?;
    Ok(pin)
}

/// Apply a validated [`PinListing`] atomically onto `folded` at `(cut, stamp)`, appending every
/// canonical [`Op`] (`Op::PinListing` followed by `Op::Apply` for sources, declaration, parent
/// agreements, lifecycle, determination, and settlement finality) so live folds, step replicas,
/// and Plane 3's catalog fold stay bit-identical.
///
/// Fails closed before mutating `folded` if `pin` fails structural validation or conflicts with
/// already-held declaration/parent/final-determination state.
pub fn apply_pin(
    folded: &mut Folded,
    ops: &mut Vec<Op>,
    cut: u64,
    stamp: Stamp,
    pin: PinListing,
) -> Result<Vec<Event>, String> {
    pin.validate().map_err(str::to_owned)?;
    folded.view.check_pin_conflicts(&pin).map_err(str::to_owned)?;

    // Pin the listing and every chained parent agreement via `Op::PinListing` FIRST so
    // custody-only replicas apply every subsequent `IfPinned` event identically.
    let mut pin_targets = Vec::with_capacity(1 + pin.agreements.len());
    pin_targets.push(pin.listing.clone());
    for (agreement, _) in &pin.agreements {
        if agreement != &pin.listing {
            pin_targets.push(agreement.clone());
        }
    }
    for agreement in pin_targets {
        let op = Op::PinListing { agreement };
        folded.apply_op(cut, stamp, &op);
        ops.push(op);
    }

    let events = pin.into_events();
    for event in &events {
        let op = Op::Apply {
            event: event.clone(),
            sequenced: false,
            sending_wall_ns: None,
        };
        folded.apply_op(cut, stamp, &op);
        ops.push(op);
    }
    Ok(events)
}

/// Overlay a validated [`PinListing`] onto a cloned admission [`Folded`] without emitting ops
/// (used by the order boundary after committing `capture:custody/pin-listing` durably to tape so
/// admission never stalls waiting for the custody fold to catch up).
pub fn apply_pin_overlay(
    folded: &mut Folded,
    cut: u64,
    stamp: Stamp,
    pin: &PinListing,
) -> Result<(), String> {
    let mut scratch_ops = Vec::new();
    let _ = apply_pin(folded, &mut scratch_ops, cut, stamp, pin.clone())?;
    Ok(())
}

/// Decode, validate, and apply a durable `capture:custody/pin-listing` envelope in [`crate::Fold`].
pub(crate) fn accept(
    folded: &mut Folded,
    ops: &mut Vec<Op>,
    env: &Envelope,
) -> Result<Vec<Event>, String> {
    let Record::Frame {
        stream_id: 0,
        kind: FRAME_KIND_PIN_LISTING,
        direction: Direction::In,
        payload,
        ..
    } = &env.record
    else {
        return Err("invalid custody pin_listing envelope".to_owned());
    };
    let pin = decode_payload(payload)?;
    let stamp = Stamp {
        wall_ns: env.stamp.wall_ns,
        monotonic_ns: env.stamp.monotonic_ns,
    };
    apply_pin(folded, ops, env.seq.0, stamp, pin)
}
