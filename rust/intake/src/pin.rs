//! Durable Plane 1 Custody listing pin records (`capture:custody/pin-listing`).
//!
//! One canonical wire type ([`view::PinListing`]) flows unchanged from Plane 3's `catalog` Unix
//! socket onto the trading tape as a permanent `Record::Frame` (`origin = "capture"`,
//! `channel = "custody/pin-listing"`) and into [`crate::Fold`] and `capture::orders::audit::Auditor`
//! for exact cold replay with zero live Plane 3 dependency.

use exact::name::Agreement;
use tape::record::{Direction, Envelope, Record};
use view::encoding::{decode_all, Encoded};
use view::{scoped_key, Event, Folded, Op, PinListing, Pinned, Stamp, PIN_LISTING_CHANNEL};

/// Origin recorded on durable pin frames.
pub const ORIGIN: &str = "capture";

/// Channel recorded on durable pin frames (`capture:custody/pin-listing`).
pub const CHANNEL: &str = PIN_LISTING_CHANNEL;

// classified(wire_fact): frame kind version 1 for durable capture:custody/pin-listing records
/// Frame kind for durable `capture:custody/pin-listing` records.
pub const FRAME_KIND_PIN_LISTING: u16 = 1;

// classified(wire_fact): begin retaining events before the first catalog snapshot.
pub const FRAME_KIND_WATCH: u16 = 2;

// classified(wire_fact): a complete custody-history prefix and its scoped keys
pub const FRAME_KIND_RETENTION: u16 = 3;

pub fn retention(proof: &view::custody::CatalogRetention) -> Record {
    let mut bytes = Vec::new();
    proof.encode(&mut bytes);
    frame(FRAME_KIND_RETENTION, bytes)
}

/// Start retaining this agreement on every replica. This confers no
/// trading authority and contains no assertion about lifecycle or terms.
pub fn watch(listing: &Agreement) -> Record {
    let mut payload = Vec::new();
    listing.encode(&mut payload);
    frame(FRAME_KIND_WATCH, payload)
}

/// Encode a [`PinListing`] as a permanent tape [`Record::Frame`] (`capture:custody/pin-listing`).
pub fn encode_record(pin: &PinListing) -> Record {
    let mut payload = Vec::new();
    pin.encode(&mut payload);
    frame(FRAME_KIND_PIN_LISTING, payload)
}

fn frame(kind: u16, payload: Vec<u8>) -> Record {
    Record::Frame {
        stream_id: 0,
        origin: ORIGIN.to_owned(),
        channel: CHANNEL.to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind,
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
/// canonical [`Op`] so live folds, step replicas, and Plane 3's catalog fold stay bit-identical:
/// `Op::PinListing` for the listing, holding what custody now holds of it ([`Pinned`], whose life
/// custody's own view takes as stated), and for each parent agreement; then, in custody's own
/// view only, `Op::Apply` for sources, declaration and parent agreements' terms.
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
    if let Some(held) = folded.view.held_pin(&scoped_key(pin.listing.id())) {
        // Pins reach the tape from more than one sender, so one extracted earlier can be recorded
        // later: custody holds the newer, and nothing of the older one is taken, in any plane.
        if held.catalog_cut > pin.catalog_cut {
            let op = Op::Advance;
            folded.apply_op(cut, stamp, &op);
            ops.push(op);
            return Ok(Vec::new());
        }
        // The catalog states one thing at one cut.
        if held.catalog_cut == pin.catalog_cut && *held != pin.held() {
            return Err("pin_listing_differs_from_the_pin_held_at_its_catalog_cut".to_owned());
        }
    }
    folded.view.check_pin_conflicts(&pin).map_err(str::to_owned)?;

    // Pin the listing, holding what custody now holds of it, and every chained parent agreement
    // via `Op::PinListing` FIRST so custody-only replicas apply every subsequent `IfPinned` event
    // identically.
    let held: Pinned = pin.held();
    let mut marks = Vec::with_capacity(1 + pin.agreements.len());
    marks.push(Op::PinListing {
        agreement: pin.listing.clone(),
        held: Some(held),
    });
    for (agreement, _) in &pin.agreements {
        if agreement != &pin.listing {
            marks.push(Op::PinListing {
                agreement: agreement.clone(),
                held: None,
            });
        }
    }
    for op in marks {
        folded.apply_op(cut, stamp, &op);
        ops.push(op);
    }

    // Only custody's own view takes the pin's facts: it holds nothing of the catalog but its
    // pins, and it took the pin's life as stated with the mark above. Every other plane holds
    // them as the venue stated them, from the frames it folded through the pin's `catalog_cut`,
    // which precedes the record; stated again at the record's cut they would read as the newest
    // statement, so a pin extracted before a halt and recorded after it would read the listing as
    // open again.
    if !folded.view.is_custody_only() {
        return Ok(Vec::new());
    }
    let events = pin.into_terms();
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

/// Decode, validate, and apply a durable `capture:custody/pin-listing` envelope in [`crate::Fold`].
pub(crate) fn accept(
    folded: &mut Folded,
    ops: &mut Vec<Op>,
    env: &Envelope,
) -> Result<Vec<Event>, String> {
    let Record::Frame {
        stream_id: 0,
        kind,
        direction: Direction::In,
        payload,
        ..
    } = &env.record
    else {
        return Err("invalid custody pin_listing envelope".to_owned());
    };
    let stamp = Stamp {
        wall_ns: env.stamp.wall_ns,
        monotonic_ns: env.stamp.monotonic_ns,
    };
    match *kind {
        FRAME_KIND_RETENTION => {
            let proof = decode_all::<view::custody::CatalogRetention>(payload)
                .map_err(|err| format!("malformed retention proof: {err}"))?;
            folded.view.check_retention(env.seq.0, &proof).map_err(str::to_owned)?;
            if folded.view.is_custody_only() {
                folded.view.check_issued(&proof).map_err(str::to_owned)?;
            }
            let op = Op::CatalogRetention { proof: Box::new(proof) };
            folded.apply_op(env.seq.0, stamp, &op);
            ops.push(op);
            Ok(Vec::new())
        }
        FRAME_KIND_WATCH => {
            let agreement: Agreement = decode_all(payload)
                .map_err(|err| format!("malformed custody watch: {err}"))?;
            if agreement.id().code().is_empty() {
                return Err("empty custody watch".to_owned());
            }
            let op = Op::PinListing { agreement, held: None };
            folded.apply_op(env.seq.0, stamp, &op);
            ops.push(op);
            Ok(Vec::new())
        }
        FRAME_KIND_PIN_LISTING => apply_pin(folded, ops, env.seq.0, stamp, decode_payload(payload)?),
        other => Err(format!("unknown custody pin frame kind {other}")),
    }
}
