//! A missing primary receipt is excused only by observed, excluded prefixes.
//! Each plan walks the tape once, retaining the first cut past each deadline.
use super::{encode_envelope, sha256_bytes, Desk, Journal, View};
use exact::num::{Int, Mag, Sign};
use std::collections::btree_map::Entry;
use view::Event;

pub(in crate::settlement) enum Presence {
    Eligible,
    Excluded { depends_on_depth: bool },
}

#[derive(Debug, PartialEq, Eq)]
pub(in crate::settlement) enum Gap {
    Empty,
    Unobserved,
    Eligible(u64),
}

pub(super) struct Replay {
    desk: Desk,
    exclusion: Option<Exclusion>,
}

struct Exclusion {
    depends_on_depth: bool,
    next_change: Option<u64>,
}

impl Exclusion {
    fn at(view: &View, wall: u64, depends_on_depth: bool) -> Self {
        // A term or previously received lifecycle instruction can take
        // effect on an unrelated receipt, even with an unchanged book.
        let terms = view.venue_terms().values().flat_map(|t| {
            [t.effective_from.as_ref(), t.effective_until.as_ref()]
                .into_iter()
                .flatten()
        });
        let lifecycle = view
            .lifecycle_signals()
            .values()
            .flatten()
            .filter_map(|e| e.effective_at.as_ref());
        let next_change = terms
            .chain(lifecycle)
            .filter_map(|instant| {
                let Int::Of {
                    sign: Sign::Pos,
                    mag,
                } = instant.ticks_ns()
                else {
                    return None;
                };
                let Mag::Small { value } = mag.as_mag() else {
                    return None;
                };
                (*value > wall).then_some(*value)
            })
            .min();
        Self {
            depends_on_depth,
            next_change,
        }
    }

    // Only a proof of absence can be carried forward. A later deadline
    // cannot reopen an excluded close. New declarations and rulings can.
    fn invalidated(&self, view: &View, events: &[Event], books: usize) -> bool {
        if view.books().len() != books {
            return true; // includes stream retirement without a decoded book event
        }
        events.iter().any(|event| match event {
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::VenueTermDeclared(_)
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::LifecycleSignal { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. } => true,
            Event::BookSnapshot { .. } | Event::BookUpdates { .. } | Event::Maintenance { .. } => {
                self.depends_on_depth
            }
            Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::HistoryWindow { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::AccountSourceServed { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => false,
        })
    }
}

impl Replay {
    fn step(&mut self, tape: [u8; 32]) -> Result<(), String> {
        let expected = self.desk.view().cut_u64();
        let books = self.desk.view().books().len();
        let mut identity = None;
        let step = self
            .desk
            .step_observed(|env| {
                if expected == 0 {
                    identity = Some(encode_envelope(env).map(|bytes| sha256_bytes(&bytes)));
                }
                Ok(())
            })
            .map_err(|e| e.to_string())?
            .ok_or("truncated window replay")?;
        if identity
            .transpose()
            .map_err(|e| e.to_string())?
            .is_some_and(|id| id != tape)
            || step.cut != expected
            || self.desk.counts().decode_errors != 0
            || expected.checked_add(1) != Some(self.desk.view().cut_u64())
        {
            return Err("invalid empty-window tape prefix".into());
        }
        if self
            .exclusion
            .as_ref()
            .is_some_and(|proof| proof.invalidated(self.desk.view(), &step.events, books))
        {
            self.exclusion = None;
        }
        Ok(())
    }
}

impl Journal {
    pub(in crate::settlement) fn verify_empty(
        &mut self,
        plan: [u8; 32],
        index: u64,
        (start, end): (u64, u64),
        mut presence: impl FnMut(&View) -> Result<Presence, String>,
    ) -> Result<Gap, String> {
        if self.empty_windows.contains_key(&(plan, index)) {
            return Ok(Gap::Empty);
        }
        let replay = match self.window_replays.entry(plan) {
            Entry::Occupied(slot) => slot.into_mut(),
            Entry::Vacant(slot) => {
                let mut desk = match &self.archive {
                    Some(path) => Desk::open_view_only_with_archive(&self.dir, path),
                    None => Desk::open_view_only(&self.dir),
                }
                .map_err(|e| e.to_string())?;
                desk.set_blob_dir(self.desk.blob_store().root().to_owned());
                slot.insert(Replay {
                    desk,
                    exclusion: None,
                })
            }
        };
        let tail = self.desk.view().cut_u64();
        let mut first = None;
        loop {
            let view = replay.desk.view();
            let cut = view.cut_u64();
            if cut != 0 {
                // This is advance_rolling's running clock, including ties
                // and out-of-order raw stamps. The window is half open.
                let wall = view.last_stamp().ok_or("missing window clock")?.wall_ns;
                if wall >= end {
                    let Some(first) = first else {
                        return Ok(Gap::Unobserved);
                    };
                    self.empty_windows.insert((plan, index), (first, cut - 1));
                    return Ok(Gap::Empty);
                }
                if wall >= start {
                    first.get_or_insert(cut);
                    if replay
                        .exclusion
                        .as_ref()
                        .is_none_or(|proof| proof.next_change.is_some_and(|t| wall >= t))
                    {
                        match presence(view).map_err(|why| {
                            format!("unresolved native rolling window {index} at cut {cut}: {why}")
                        })? {
                            Presence::Eligible => return Ok(Gap::Eligible(cut)),
                            Presence::Excluded { depends_on_depth } => {
                                replay.exclusion =
                                    Some(Exclusion::at(view, wall, depends_on_depth));
                            }
                        }
                    }
                }
            }
            if cut >= tail {
                return Err("window replay has not reached the deadline".into());
            }
            if let Err(error) = replay.step(self.tape) {
                // A failed reader may already have consumed the bad record.
                self.window_replays.remove(&plan);
                return Err(error);
            }
        }
    }
}
