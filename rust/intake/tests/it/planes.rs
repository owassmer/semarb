//! Every frame of two recorded tapes goes to a plane of the desk (`codec::Codecs::plane`, and
//! `sent_plane` for a frame we sent), asked as a router asks it: of the bindings in force for the
//! receipt the fold takes next. The operating
//! prefix of 13 Dec holds the declarations, IBKR's TWS session and its contract lists; the excerpt
//! of 14 Dec holds Kalshi's, Polymarket US's and Coinbase's books, trades and account records.
//! Each frame's place is held to what the frame states, where its reader reads it alone: an
//! account's events go to custody, a book's, trade's or tick's to the market (the oracle of
//! codec's `tests/it/planes.rs`).
use std::collections::BTreeMap;

use codec::{Place, Plane, DECLARATIONS};
use intake::Fold;
use tape::record::{Direction, Envelope, Record};
use view::Event;

use crate::common;

/// The planes of which a frame stating `event` has to reach at least one.
fn required(event: &Event) -> &'static [Plane] {
    use Plane::{Catalog, Custody, Market};
    match event {
        Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::BalanceAttested { .. }
        | Event::PositionAttested { .. }
        | Event::CashPosting { .. }
        | Event::AccountEvidence { .. }
        | Event::PositionEvidence { .. }
        | Event::Fill { .. }
        | Event::OrderState { .. }
        | Event::AccountSourceServed { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. } => &[Custody],
        Event::BookSnapshot { .. }
        | Event::BookUpdates { .. }
        | Event::TradePrint { .. }
        | Event::StreamTick { .. } => &[Market],
        Event::RfqSignal { .. } => &[Market, Custody],
        Event::ListingDeclared { .. }
        | Event::AgreementTerms { .. }
        | Event::VenueTermDeclared(_)
        | Event::Determination { .. }
        | Event::SettlementFinalized { .. }
        | Event::OfficialRelease { .. }
        | Event::LifecycleSignal { .. }
        | Event::SourceServed { .. }
        | Event::SourceUnavailable { .. }
        | Event::Maintenance { .. }
        | Event::ClockReading { .. }
        | Event::ForecastIssued { .. } => &[Custody, Market, Catalog],
    }
}

/// How many frames of each origin and channel went to each plane.
type Placed = BTreeMap<(String, String, Plane), usize>;

/// Each frame's planes, by origin and channel; every frame a binding reads that goes nowhere; and
/// every channel whose frames state a fact of a plane they do not go to.
fn placed(records: &[Envelope]) -> (Placed, Vec<String>, std::collections::BTreeSet<String>) {
    let mut fold = Fold::declared().expect("checked-in declarations");
    let mut planes = BTreeMap::new();
    let mut nowhere = Vec::new();
    let mut misplaced = std::collections::BTreeSet::new();
    for env in records {
        if let Record::Frame { stream_id, origin, channel, account, direction, payload, .. } = &env.record {
            let codecs = fold.codecs().clone();
            if channel != DECLARATIONS && codecs.binding(origin, channel).is_ok() {
                let place = match direction {
                    Direction::In => codecs.plane(origin, channel, payload),
                    Direction::Out => codecs.sent_plane(origin, channel, payload),
                };
                match place {
                    Ok(place) if *direction == Direction::In => {
                        if let Some(why) = check(&codecs, &place, (origin, channel, account, *stream_id), payload) {
                            misplaced.insert(why);
                        }
                        for plane in place.planes() {
                            *planes.entry((origin.clone(), channel.clone(), plane)).or_default() += 1;
                        }
                    }
                    Ok(place) => {
                        for plane in place.planes() {
                            *planes.entry((origin.clone(), channel.clone(), plane)).or_default() += 1;
                        }
                    }
                    Err(why) => {
                        let opening = String::from_utf8_lossy(&payload[..payload.len().min(160)]);
                        nowhere.push(format!("{} {origin} {channel}: {why}: {opening:?}", env.seq.0));
                    }
                }
            }
        }
        let _ = fold.take(env);
    }
    (planes, nowhere, misplaced)
}

fn check(codecs: &codec::Codecs, place: &Place, frame: (&str, &str, &str, u64), payload: &[u8]) -> Option<String> {
    let (origin, channel, account, stream_id) = frame;
    if !codecs.reads_alone(origin, channel) {
        return None;
    }
    let Ok(events) = codecs.decode(origin, channel, account, stream_id, payload) else {
        return None;
    };
    events.iter().find_map(|event| {
        let planes = required(event);
        (!planes.iter().any(|plane| place.has(*plane)))
            .then(|| format!("{origin} {channel} goes to {:?}, and states a fact of {planes:?}", place.planes().collect::<Vec<_>>()))
    })
}

#[test]
fn every_frame_of_two_recorded_tapes_goes_to_a_plane() {
    let has = |planes: &Placed, origin: &str, channel: &str, plane: Plane| {
        planes
            .get(&(origin.to_owned(), channel.to_owned(), plane))
            .is_some_and(|count| *count > 0)
    };

    let (prefix, nowhere, misplaced) = placed(&common::records());
    assert!(nowhere.is_empty(), "{nowhere:#?}");
    assert!(misplaced.is_empty(), "{misplaced:#?}");
    assert!(has(&prefix, "ibkr", "tws/v228", Plane::Custody));
    assert!(has(&prefix, "ibkr", "tws/v228", Plane::Catalog));
    for plane in [Plane::Custody, Plane::Market, Plane::Catalog] {
        assert!(prefix.keys().any(|(_, _, placed)| *placed == plane), "nothing of the prefix went to {plane:?}");
    }

    let (excerpt, nowhere, misplaced) = placed(&common::excerpt());
    assert!(nowhere.is_empty(), "{nowhere:#?}");
    assert!(misplaced.is_empty(), "{misplaced:#?}");
    assert!(has(&excerpt, "kalshi", "ws/v2", Plane::Market));
    assert!(has(&excerpt, "polymarket-us", "ws/markets", Plane::Market));
    for plane in [Plane::Custody, Plane::Market, Plane::Catalog] {
        assert!(excerpt.keys().any(|(_, _, placed)| *placed == plane), "nothing of the excerpt went to {plane:?}");
    }
}
