//! One prediction writer for ordered receipts and independent market drains.
//! The owner envelope binds its bytes to the publication chain, coverage,
//! exact drain witnesses, schema, code and exclusive successor.
use super::{scoped_key, source_risk, Fills, Folded, Markout, ObservationHead, Rewards, Routes};
use std::io::{self, BufReader, BufWriter, Read, Write};

pub struct State {
    pub(super) obs: ObservationHead,
    panel: Markout,
    pub(super) fills: Fills,
    pub(super) rewards: Rewards,
    next: u64,
    market: Option<(u64, u64)>,
}

#[cfg(test)]
pub struct Frozen(State);

#[cfg(test)]
impl Frozen {
    pub fn write_checkpoint(&self, writer: impl Write) -> Result<(), String> {
        self.0.write_checkpoint(writer)
    }
}

impl State {
    pub const CHECKPOINT_SCHEMA: &'static str = "semarb/prediction/10/sha2-0.11.3";

    pub fn new() -> Result<Self, String> {
        Ok(Self {
            obs: ObservationHead::new(&source_risk(1)),
            // Only issue counterfactual orders on routes with a measured delay, at that arrival
            // horizon alone (zero wasted burst work before latency reports arrive).
            panel: Markout::new(vec![1], Routes::default())?
                .fills_alone()
                .one_at_a_time()
                .at_arrival_only(),
            fills: Fills::default(),
            rewards: Rewards::default(),
            next: 0,
            market: None,
        })
    }

    pub(super) fn round_trips(&self) -> desk::markout::latency::RoundTrips {
        self.panel.round_trips(self.next)
    }

    pub fn next(&self) -> u64 {
        self.next
    }

    /// Only the consumer of a verified sparse publication can certify the
    /// intervening positions. A missing published step is a transport gap.
    pub(super) fn cover(&mut self, prior_next: u64, through: u64) -> Result<(), String> {
        if self.next != prior_next || through < prior_next {
            return Err(format!(
                "prediction at {} cannot cover {prior_next}..{through}",
                self.next
            ));
        }
        self.next = through;
        Ok(())
    }

    pub fn market_cursor(&self) -> Option<(u64, u64)> {
        self.market
    }

    /// Only the owner can establish a run change. Revoke every input
    /// that needs continuous quotes before accepting the replacement.
    /// Closed counts and settlement labels already awaiting a fix survive.
    pub fn replace_market(
        &mut self,
        previous: Option<(u64, u64)>,
        run: u64,
    ) -> Result<(), String> {
        if self.market != previous || previous.is_some_and(|(old, _)| old == run) {
            return Err("prediction market replacement has a different parent or the same run".into());
        }
        self.obs.interrupt_market();
        self.panel.interrupt(self.next);
        self.fills.interrupt();
        self.rewards.interrupt();
        self.market = Some((run, 0));
        Ok(())
    }

    /// A restart attaches to the books as they are now. Every observation
    /// that spanned the interval is interrupted, never carried across it.
    /// The fill laws learn of the interval from the first overlay's stated
    /// discontinuity, which says exactly which changes they did not see.
    pub fn interrupt(&mut self) {
        self.obs.interrupt_market();
        self.panel.interrupt(self.next);
        self.fills.drop_pending_labels();
        self.rewards.interrupt();
    }

    /// decide crossed the receipts from where this stands to `to` without taking them
    /// ([`super::jump`]), to the joined state `view` there: every observation that spanned them
    /// stops, as at a restart, and every index the crossed declarations and determinations would
    /// have built is read from `view` instead. Measured counts stay. The cursor stands at `to`.
    pub(super) fn jump(&mut self, to: u64, view: &Folded) -> Result<(), String> {
        if to < self.next {
            return Err(format!("prediction at {} cannot jump back to {to}", self.next));
        }
        self.next = to;
        self.interrupt();
        self.obs.reindex(view);
        self.rewards.reindex(&view.view);
        self.fills.settle_from(&view.view);
        self.panel.invalidate_terms();
        Ok(())
    }

    pub(super) fn market(&mut self, run: u64, end: u64) -> Result<(), String> {
        if self
            .market
            .is_some_and(|(prior, last)| prior != run || last > end)
        {
            return Err("prediction market cursor regressed or changed run".into());
        }
        self.market = Some((run, end));
        Ok(())
    }

    pub fn apply(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        if step.cut != self.next || step.transition.cut != step.cut {
            return Err(format!(
                "prediction expected receipt {}, got {}",
                self.next, step.cut
            ));
        }
        let next = step
            .cut
            .checked_add(1)
            .ok_or("prediction cursor exhausted")?;
        for event in &step.events {
            if let Err(reason) = self.obs.observe(event) {
                return Err(format!("observation head: {reason}"));
            }
        }
        self.obs.observe_market(view, step)?;
        self.panel.routes_mut().observe(receipt, step)?;
        self.fills.transition_books(view, &step.transition);
        self.fills.start_flow(step.stamp.monotonic_ns);
        let items = self
            .panel
            .step_with_prints(view, &step.transition, |event| {
                if let view::Event::TradePrint {
                    origin,
                    listing,
                    side,
                    price,
                    qty,
                    ..
                } = event
                {
                    self.fills
                        .print(origin, scoped_key(listing.id()), *side, price, qty);
                }
            })?;
        for item in &items {
            self.fills.observe(item, self.panel.routes_mut());
        }
        self.fills.observe_settlement(view, step);
        self.rewards.observe(view, step);
        self.next = next;
        Ok(())
    }

    #[cfg(test)]
    pub fn freeze(&self) -> Frozen {
        Frozen(Self {
            obs: self.obs.clone(),
            panel: self.panel.freeze_prediction(),
            fills: self.fills.clone(),
            rewards: self.rewards.clone(),
            next: self.next,
            market: self.market,
        })
    }

    pub fn write_checkpoint(&self, writer: impl Write) -> Result<(), String> {
        let mut out = BufWriter::new(writer);
        self.write_panel(&mut out).map_err(|e| e.to_string())?;
        self.obs.write_checkpoint(&mut out)?;
        out.flush().map_err(|e| e.to_string())
    }

    fn write_panel(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(Self::CHECKPOINT_SCHEMA.as_bytes())?;
        out.write_all(&self.next.to_le_bytes())?;
        out.write_all(&[u8::from(self.market.is_some())])?;
        if let Some((run, end)) = self.market {
            out.write_all(&run.to_le_bytes())?;
            out.write_all(&end.to_le_bytes())?;
        }
        self.panel.write_prediction(&self.fills, &self.rewards, out)
    }

    pub fn read_checkpoint(reader: impl Read) -> Result<Self, String> {
        let mut input = BufReader::new(reader);
        let mut schema = [0; Self::CHECKPOINT_SCHEMA.len()];
        input.read_exact(&mut schema).map_err(|e| e.to_string())?;
        if schema != Self::CHECKPOINT_SCHEMA.as_bytes() {
            return Err("prediction checkpoint schema mismatch".into());
        }
        fn word(input: &mut impl Read) -> Result<u64, String> {
            let mut bytes = [0; 8];
            input.read_exact(&mut bytes).map_err(|e| e.to_string())?;
            Ok(u64::from_le_bytes(bytes))
        }
        let next = word(&mut input)?;
        let mut present = [0];
        input.read_exact(&mut present).map_err(|e| e.to_string())?;
        let market = match present {
            [0] => None,
            [1] => Some((word(&mut input)?, word(&mut input)?)),
            _ => return Err("invalid prediction market cursor".into()),
        };
        let (panel, fills, rewards) =
            Markout::read_prediction(&mut input).map_err(|e| e.to_string())?;
        let obs = ObservationHead::read_checkpoint(input)?;
        Ok(Self {
            obs,
            panel,
            fills,
            rewards,
            next,
            market,
        })
    }
}

#[test]
fn market_replacement_binds_the_exact_predecessor_even_after_restore() {
    let mut state = State::new().unwrap();
    state.market(3, 14).unwrap();
    let pinned = state.freeze();
    assert!(state.replace_market(Some((3, 13)), 5).is_err());
    assert!(state.replace_market(Some((3, 14)), 3).is_err());
    assert!(state.market(5, 0).is_err());
    state.replace_market(Some((3, 14)), 5).unwrap();
    assert!(state.market(3, 15).is_err());
    state.market(5, 2).unwrap();
    let mut bytes = Vec::new();
    pinned.write_checkpoint(&mut bytes).unwrap();
    let mut restored = State::read_checkpoint(bytes.as_slice()).unwrap();
    assert_eq!(restored.market_cursor(), Some((3, 14)));
    restored.replace_market(Some((3, 14)), 5).unwrap();
    restored.market(5, 2).unwrap();
    let mut actual = Vec::new();
    let mut expected = Vec::new();
    restored.write_checkpoint(&mut actual).unwrap();
    state.write_checkpoint(&mut expected).unwrap();
    assert_eq!(actual, expected);
}
