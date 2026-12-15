//! A socket's series values read for its cells (`codec::message::ticks`) are the fold's, on
//! every frame of the recorded excerpt of 14 Dec: each frame's ticks, as the socket's tick reader
//! states them, are the ticks the fold applies from that frame, in the same order, each the same
//! series (publisher, measure, label), its value the quantity the tick's unit makes of the venue's
//! figure in the same digits, and the same instant.
use std::collections::{BTreeMap, HashMap};

use codec::message::ticks::TickReader;
use exact::instant::UtcInstant;
use exact::num::{Int, Mag, Sign};
use intake::Fold;
use tape::record::{Direction, Record};
use view::{Decimal64, Event, Op};

use crate::common;

/// A series value as both sides state it: the series, its digits, and its instant.
type Tick = (Vec<u8>, Vec<u8>, Vec<u8>, String, Option<Decimal64>, Option<u64>);

fn instant_ns(at: Option<&UtcInstant>) -> Option<u64> {
    match at.map(UtcInstant::ticks_ns) {
        Some(Int::Zero) => Some(0),
        Some(Int::Of { sign: Sign::Pos, mag }) => match mag.as_mag() {
            Mag::Small { value } => Some(*value),
            Mag::Wide { .. } => None,
        },
        Some(Int::Of { sign: Sign::Neg, .. }) | None => None,
    }
}

#[test]
fn a_socket_s_series_values_are_the_fold_s() {
    let records = common::excerpt();
    let mut fold = Fold::declared().expect("checked-in declarations");
    let mut readers: HashMap<(String, u64, String), Option<TickReader>> = HashMap::new();
    let mut compared: BTreeMap<String, usize> = BTreeMap::new();
    let mut differ = Vec::new();
    for env in &records {
        let outcome = fold.take(env);
        let Record::Frame { stream_id, origin, channel, account, direction: Direction::In, payload, .. } = &env.record else {
            continue;
        };
        let folded: Vec<Tick> = outcome
            .transition
            .ops
            .iter()
            .filter_map(|op| {
                let Op::Apply { event: Event::StreamTick { party, quantity, stream_label, value, unit, valid_at }, .. } = op else {
                    return None;
                };
                Some((
                    party.id().code().to_vec(),
                    quantity.id().registry().to_vec(),
                    quantity.id().code().to_vec(),
                    stream_label.clone(),
                    Decimal64::of(&unit.quantity(value)),
                    instant_ns(valid_at.as_ref()),
                ))
            })
            .collect();
        let Some(reader) = readers
            .entry((origin.clone(), *stream_id, channel.clone()))
            .or_insert_with(|| fold.codecs().tick_reader(origin, channel, account, *stream_id))
        else {
            if !folded.is_empty() {
                differ.push(format!("{origin} {channel} seq {}: the fold applies ticks of a channel with no tick reader", env.seq.0));
            }
            continue;
        };
        let read: Vec<Tick> = match reader.read(payload) {
            Ok(ticks) => ticks
                .iter()
                .map(|tick| {
                    (
                        tick.party.id().code().to_vec(),
                        tick.quantity.id().registry().to_vec(),
                        tick.quantity.id().code().to_vec(),
                        tick.label.clone(),
                        tick.value,
                        tick.valid_ns,
                    )
                })
                .collect(),
            Err(why) => {
                if outcome.decode_error.is_none() {
                    differ.push(format!("{origin} seq {}: the reader alone refused: {why}", env.seq.0));
                }
                continue;
            }
        };
        *compared.entry(origin.clone()).or_default() += folded.len();
        if read != folded {
            differ.push(format!("{origin} {channel} seq {}: {} read, {} folded", env.seq.0, read.len(), folded.len()));
        }
    }
    assert!(differ.is_empty(), "{} differ, the first {:?}", differ.len(), differ.iter().take(8).collect::<Vec<_>>());
    assert!(compared.values().sum::<usize>() > 0, "{compared:?}");
}
