//! Bind the exact figures used at valuation to the same publication in shared memory.
//! A newer cell is a different observation. Never give it the old price's authority.
use desk::hot_path::market::{Dependency, Input, Publication};
use exact::num::{Int, Mag, Sign};
use std::{
    path::{Path, PathBuf},
    sync::mpsc::Sender,
};
use tape::shm::cells::{CellRead, CellsReader, SeriesValue, NO_SEQUENCE, NO_STREAM, NO_VALID_TIME};
use view::{encoding::Encoded, GuardSource, Ladder, Market};

pub(crate) struct Snapshot {
    pub(super) cells: CellsReader,
    pub(super) feed: PathBuf,
    pub(super) prepare: Sender<super::Registration>,
    book: CellRead,
    series: SeriesValue,
}

fn same_levels(ladder: &Ladder, levels: &[(i64, i64)], scale: (u8, u8)) -> bool {
    if let Some((p, q, stated)) = ladder.units() {
        if (p, q) == scale {
            return stated.eq(levels.iter().copied());
        }
    }
    ladder.len() == levels.len()
        && ladder.iter().zip(levels).all(|(level, &(p, q))| {
            level.price == view::q_at(p, scale.0) && level.qty == view::q_at(q, scale.1)
        })
}

impl Snapshot {
    pub(super) fn open(ring: &Path, prepare: Sender<super::Registration>) -> Result<Self, String> {
        Ok(Self {
            feed: ring.with_extension("changes"),
            prepare,
            cells: CellsReader::open(&ring.with_extension("cells")).map_err(|e| e.to_string())?,
            book: CellRead::default(),
            series: SeriesValue::default(),
        })
    }

    pub(crate) fn read(
        &mut self,
        market: &Market,
        source: &GuardSource,
        generation: u64,
        version: [u8; 32],
        max_age_ns: u64,
    ) -> Result<Dependency, &'static str> {
        let (slot, stream_id, receipt, stamp, sequence, input) = match source {
            GuardSource::Book { origin, listing } => {
                let priced = market.book(origin, listing).ok_or("missing priced depth")?;
                let slot = self
                    .cells
                    .slot(origin, listing.id().registry(), listing.id().code())
                    .ok_or("no market slot for priced book")?;
                let now = &mut self.book;
                if !self.cells.read(slot, now)
                    || now.flags & !NO_SEQUENCE != 0
                    || now.stream_id != priced.stream_id
                    || now.epoch != priced.epoch
                    || now.receipt != priced.cut
                    || now.wall_ns != priced.updated_at.wall_ns
                    || now.monotonic_ns != priced.updated_at.monotonic_ns
                    || (now.flags & NO_SEQUENCE == 0).then_some(now.book_sequence)
                        != priced.last_sequence
                    || !same_levels(&priced.bids, &now.bids, now.bid_scales)
                    || !same_levels(&priced.asks, &now.asks, now.ask_scales)
                {
                    return Err("depth changed since valuation");
                }
                (
                    slot,
                    Some(now.stream_id),
                    now.receipt,
                    priced.updated_at,
                    now.seq,
                    Input::Book { epoch: now.epoch },
                )
            }
            GuardSource::Stream { party, quantity } => {
                let ticks = market.stream_ticks_of(quantity);
                let mut matching = ticks.into_iter().filter(|tick| tick.party == *party);
                let priced = matching.next().ok_or("missing priced measurement")?;
                if matching.next().is_some() {
                    return Err("ambiguous measurement label");
                }
                let slot = self
                    .cells
                    .series(
                        (party.id().registry(), party.id().code()),
                        (quantity.id().registry(), quantity.id().code()),
                        priced.stream_label.as_bytes(),
                    )
                    .ok_or("no slot for priced measurement")?;
                let mut unit = Vec::new();
                priced.unit.encode(&mut unit);
                if self.cells.series_unit(slot) != Some(unit.as_slice()) {
                    return Err("measurement unit changed since valuation");
                }
                let now = &mut self.series;
                if !self.cells.read_series(slot, now)
                    || now.receipt != priced.cut
                    || now.wall_ns != priced.stamp.wall_ns
                    || now.monotonic_ns != priced.stamp.monotonic_ns
                    || Some(priced.unit.quantity(&priced.value))
                        != intake::book_cells::series_quantity(now.value, now.scale, now.flags)
                {
                    return Err("measurement changed since valuation");
                }
                let valid = match (&priced.valid_at, now.flags & NO_VALID_TIME == 0) {
                    (Some(t), true)
                        if t.ticks_ns() == &Int::of(Sign::Pos, Mag::from_u64(now.valid_ns)) =>
                    {
                        Some(now.valid_ns..=u64::MAX)
                    }
                    (None, false) => None,
                    _ => return Err("measurement validity changed since valuation"),
                };
                let stream = (now.flags & NO_STREAM == 0).then_some(now.stream_id);
                (
                    slot,
                    stream,
                    now.receipt,
                    priced.stamp,
                    now.seq,
                    Input::Series {
                        stream_label: priced.stream_label.clone(),
                        valid,
                    },
                )
            }
        };
        Ok(Dependency {
            source: source.clone(),
            publication: Publication {
                run: self.cells.run(),
                slot,
                stream_id,
                generation,
                version,
                cut: receipt.checked_add(1).ok_or("market receipt overflow")?,
                stamp,
            },
            sequence,
            input,
            max_age_ns,
        })
    }
}
