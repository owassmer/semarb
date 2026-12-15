//! A socket's series values, read for its cells: each value a frame states of a series its
//! publisher states continuously, as the quantity the series' declared unit makes of the venue's
//! figure, in decimal digits.
//!
//! The reading is the channel's own: the reader its declaration binds states each value as the
//! fold reads it (`Event::StreamTick`, the venue's figure and its unit), and the value a cell
//! holds is that figure times the unit's scale, so a percent of 57.37 is held as 0.5737. A series
//! is one by its publisher, its measure and its label, as the fold keeps it.

use std::sync::Arc;

use exact::instant::UtcInstant;
use exact::name::{Party, Quantity};
use exact::num::{Int, Mag, PosQ, Sign};
use exact::unit::UnitSpec;
use view::{Decimal64, Event};

use crate::{Codecs, DecodeError};

/// One value of a series, as a frame states it.
#[derive(Clone)]
pub struct SeriesTick {
    pub party: Party,
    pub quantity: Quantity,
    pub label: String,
    /// The quantity: the venue's figure times its unit's scale, as whole units of 10^-scale.
    /// `None` where it is no decimal 64 bits hold in units no finer than 10^-18.
    pub value: Option<Decimal64>,
    /// The unit `value` is in: the declared unit's dimensions at scale one, since its scale is
    /// already applied. Reading `value` through it again leaves it as it is.
    pub unit: UnitSpec,
    /// When the publisher says it is the value, in nanoseconds since its clock's epoch. `None`
    /// where it states no instant, or one before the epoch or past 64 bits.
    pub valid_ns: Option<u64>,
}

/// The series values a socket of one origin on one channel states, frame by frame.
pub struct TickReader {
    codecs: Arc<Codecs>,
    origin: String,
    channel: String,
    account: String,
    stream_id: u64,
    ticks: Vec<SeriesTick>,
}

impl TickReader {
    /// A reader of what the reader `codecs` binds to `channel` states, for the socket
    /// `stream_id` of `origin`, signed in as `account` (empty for a public one).
    pub(crate) fn new(codecs: Arc<Codecs>, origin: &str, channel: &str, account: &str, stream_id: u64) -> Self {
        Self {
            codecs,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: account.to_owned(),
            stream_id,
            ticks: Vec::new(),
        }
    }

    /// Read one frame of the socket: every series value it states, in the order it states them.
    /// A refused frame states none.
    pub fn read(&mut self, payload: &[u8]) -> Result<&[SeriesTick], DecodeError> {
        self.ticks.clear();
        let events = self.codecs.decode(&self.origin, &self.channel, &self.account, self.stream_id, payload)?;
        for event in events {
            if let Event::StreamTick { party, quantity, stream_label, value, unit, valid_at } = event {
                let quantity_value = unit.quantity(&value);
                self.ticks.push(SeriesTick {
                    party,
                    quantity,
                    label: stream_label,
                    value: Decimal64::of(&quantity_value),
                    unit: UnitSpec::of(unit.numerator().clone(), unit.denominator().clone(), PosQ::one()),
                    valid_ns: valid_ns(valid_at.as_ref()),
                });
            }
        }
        Ok(&self.ticks)
    }
}

/// An instant as nanoseconds since its clock's epoch, where 64 bits hold it and it is not before.
fn valid_ns(at: Option<&UtcInstant>) -> Option<u64> {
    match at.map(UtcInstant::ticks_ns) {
        Some(Int::Zero) => Some(0),
        Some(Int::Of { sign: Sign::Pos, mag }) => match mag.as_mag() {
            Mag::Small { value } => Some(*value),
            Mag::Wide { .. } => None,
        },
        Some(Int::Of { sign: Sign::Neg, .. }) | None => None,
    }
}
