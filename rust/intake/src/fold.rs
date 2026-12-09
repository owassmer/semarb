//! Deterministic tape-to-view fold and per-channel record accounting.

use std::collections::BTreeMap;

use codec::{decode_frame, DecodeError};
use exact::name::{Agreement, Asset, Scoped};
use exact::num::Q;
use tape::record::{Direction, Envelope, Record};
use view::{Event, Stamp, View};

/// Per-`(origin, channel)` accounting tally produced by [`Fold`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ChannelStats {
    pub frames_in: u64,
    pub frames_out: u64,
    pub events: u64,
    pub errors: u64,
    pub bytes: u64,
}

/// Complete record count summary of a folded tape prefix.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Count {
    pub records: u64,
    pub began: u64,
    pub stopped: u64,
    pub order_intents: u64,
    pub order_outcomes: u64,
    pub forecasts: u64,
    pub words: u64,
    pub channels: BTreeMap<(String, String), ChannelStats>,
}

/// Result of folding one tape [`Envelope`].
pub struct FoldOutcome {
    pub cut: u64,
    pub stamp: Stamp,
    pub events: Vec<Event>,
    pub decode_error: Option<DecodeError>,
}

/// The single fold composing `tape` → `codec` → `view::View` + `Count`.
pub struct Fold {
    view: View,
    count: Count,
}

impl Default for Fold {
    fn default() -> Self {
        Self::new()
    }
}

impl Fold {
    pub fn new() -> Self {
        Self {
            view: View::new(),
            count: Count::default(),
        }
    }

    pub fn view(&self) -> &View {
        &self.view
    }

    pub fn view_mut(&mut self) -> &mut View {
        &mut self.view
    }

    pub fn count(&self) -> &Count {
        &self.count
    }

    /// Fold one tape envelope into `self.view` and `self.count`, returning all emitted events.
    pub fn take(&mut self, env: &Envelope) -> FoldOutcome {
        let cut = env.seq.0;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        self.count.records += 1;
        let mut events = Vec::new();
        let mut decode_error = None;

        match &env.record {
            Record::Began { .. } => {
                self.count.began += 1;
                self.view.advance(cut, stamp);
            }
            Record::Stopped { .. } => {
                self.count.stopped += 1;
                self.view.advance(cut, stamp);
            }
            Record::Frame {
                origin,
                channel,
                account,
                direction,
                payload,
                ..
            } => {
                let stats = self
                    .count
                    .channels
                    .entry((origin.clone(), channel.clone()))
                    .or_default();
                stats.bytes += u64::try_from(payload.len()).expect("len fits u64");
                match direction {
                    Direction::Out => {
                        stats.frames_out += 1;
                        self.view.advance(cut, stamp);
                    }
                    Direction::In => {
                        stats.frames_in += 1;
                        match decode_frame(origin, channel, account, payload) {
                            Ok(decoded) => {
                                stats.events += u64::try_from(decoded.len()).expect("len fits u64");
                                if decoded.is_empty() {
                                    self.view.advance(cut, stamp);
                                } else {
                                    for ev in &decoded {
                                        self.view.apply(cut, stamp, ev);
                                    }
                                    events = decoded;
                                }
                            }
                            Err(err) => {
                                stats.errors += 1;
                                self.view.advance(cut, stamp);
                                decode_error = Some(err);
                            }
                        }
                    }
                }
            }
            Record::Word {
                bound_asset,
                bound_loss,
                acting,
                ..
            } => {
                self.count.words += 1;
                match codec::num::parse_q_str("desk", "word", "bound_loss", bound_loss) {
                    Ok(loss_q) => {
                        let ev = Event::WordStated {
                            bound_asset: Asset::of(Scoped::of(b"asset", bound_asset.as_bytes())),
                            bound_loss: loss_q,
                            acting: acting.clone(),
                        };
                        self.view.apply(cut, stamp, &ev);
                        events.push(ev);
                    }
                    Err(err) => {
                        self.view.advance(cut, stamp);
                        decode_error = Some(err);
                    }
                }
            }
            Record::OrderIntent {
                client_order_id,
                origin,
                account,
                ..
            } => {
                self.count.order_intents += 1;
                let ev = Event::OrderSubmitted {
                    client_order_id: client_order_id.clone(),
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: codec::num::usd_asset(),
                    worst_debit: Q::zero(),
                    worst_loss: Q::zero(),
                };
                self.view.apply(cut, stamp, &ev);
                events.push(ev);
            }
            Record::OrderOutcome {
                client_order_id,
                sent,
                ..
            } => {
                self.count.order_outcomes += 1;
                let ev = Event::OrderDispatched {
                    client_order_id: client_order_id.clone(),
                    sent: *sent,
                };
                self.view.apply(cut, stamp, &ev);
                events.push(ev);
            }
            Record::Forecast {
                cut: issued_cut,
                listing_registry,
                listing_code,
                ..
            } => {
                self.count.forecasts += 1;
                let ev = Event::ForecastIssued {
                    cut: issued_cut.0,
                    listing: Agreement::of(Scoped::of(
                        listing_registry.as_bytes(),
                        listing_code.as_bytes(),
                    )),
                    probabilities: Vec::new(),
                };
                self.view.apply(cut, stamp, &ev);
                events.push(ev);
            }
        }

        FoldOutcome {
            cut,
            stamp,
            events,
            decode_error,
        }
    }
}
