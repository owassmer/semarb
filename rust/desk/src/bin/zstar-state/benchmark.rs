//! Forecasts from the markout table at order issue. Each observed side of a quote contributes
//! its change in ticks of that side's initial quote. The counts can differ from the fill counts
//! because a bid or an ask can disappear before the horizon.
use desk::markout::Cell;
use latent::world::{dataset::Reference, value, Measure};
use std::collections::BTreeMap;

/// The nearest binary64 value of a count, retaining all its bits until the final addition.
pub(super) fn count(n: u64) -> f64 {
    let hi = u32::try_from(n >> u32::BITS).expect("upper half of a u64");
    let lo = u32::try_from(n & u64::from(u32::MAX)).expect("lower half of a u64");
    f64::from(hi) * (f64::from(u32::MAX) + 1.) + f64::from(lo)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Side {
    Bid,
    Ask,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fill {
    Empty,
    Whole,
}

/// Only these two conditional forecasts were issued before the order's fill was known.
fn condition(measure: Measure) -> Result<Option<(Side, Fill)>, String> {
    let (side, fraction) = match measure {
        Measure::BidGiven { fraction } => (Side::Bid, fraction),
        Measure::AskGiven { fraction } => (Side::Ask, fraction),
        Measure::Bid
        | Measure::Ask
        | Measure::Print
        | Measure::Settlement
        | Measure::Fill
        | Measure::Entry
        | Measure::Exit => return Ok(None),
    };
    if fraction == 0. {
        Ok(Some((side, Fill::Empty)))
    } else if fraction == 1. {
        Ok(Some((side, Fill::Whole)))
    } else if (0.0..1.0).contains(&fraction) {
        Ok(None)
    } else {
        Err("invalid conditional fill fraction".into())
    }
}

#[derive(Default)]
struct Changes {
    sum: f64,
    labels: u64,
}

/// A cell's permanent ordinal in its table already identifies the route, order terms, spread
/// and horizon. Store only the conditional quotes observed for that cell.
#[derive(Default)]
pub(super) struct Benchmarks {
    changes: BTreeMap<(u64, Side, Fill), Changes>,
}

impl Benchmarks {
    /// Copy the forecast at issue so that later observations cannot move it.
    pub(super) fn at(&self, cell: &Cell, measure: Measure) -> Result<Option<Reference>, String> {
        if measure == Measure::Fill {
            if cell.labels == 0 {
                return Ok(None);
            }
            let ratio = proposer::qmath::q_div(&cell.filled_quantity, &cell.quantity)
                .map_err(|e| e.to_string())?;
            return Ok(Some(Reference::Fill {
                fraction: value(&ratio)?,
                labels: cell.labels,
                filled: cell.filled,
                whole: cell.whole,
            }));
        }
        let Some((side, fill)) = condition(measure)? else {
            return Ok(None);
        };
        Ok(self
            .changes
            .get(&(cell.first, side, fill))
            .map(|changes| Reference::Price {
                steps: changes.sum / count(changes.labels),
                labels: changes.labels,
            }))
    }

    /// One uncensored mark with its own side quoted at issue and observed at maturity.
    pub(super) fn observe(
        &mut self,
        first: u64,
        measure: Measure,
        steps: f32,
    ) -> Result<(), String> {
        let Some((side, fill)) = condition(measure)? else {
            return Ok(());
        };
        if !steps.is_finite() {
            return Err("nonfinite change in the quote".into());
        }
        let changes = self.changes.entry((first, side, fill)).or_default();
        changes.labels = changes
            .labels
            .checked_add(1)
            .ok_or("quote count overflow")?;
        changes.sum += f64::from(steps);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::schema::BookLevel;
    use intake::forecast::number;

    #[test]
    fn a_partial_sweep_and_a_full_sweep_both_trade() -> Result<(), String> {
        let frame: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../../rows/evidence/fixtures/coinbase/ws_ticker_update.json"
        ))
        .map_err(|e| e.to_string())?;
        let ticker = &frame["payload"]["events"][0]["tickers"][0];
        let offer = BookLevel {
            price: number(ticker["best_ask"].as_str().ok_or("missing offer")?)?,
            qty: number(ticker["best_ask_quantity"].as_str().ok_or("missing size")?)?,
        };
        let table = Benchmarks::default();
        let mut cell = Cell {
            censored: 1,
            ..Cell::default()
        };
        assert_eq!(table.at(&cell, Measure::Fill)?, None);
        // Two separate immediate buys at the recorded offer, one for its size and one for twice it.
        for qty in [offer.qty.clone(), offer.qty.add(&offer.qty)] {
            let (filled, _) =
                desk::markout::sweep(std::slice::from_ref(&offer), true, &offer.price, &qty);
            cell.labels += 1;
            cell.filled += u64::from(filled.is_positive());
            cell.whole += u64::from(filled == qty);
            cell.quantity = cell.quantity.add(&qty);
            cell.filled_quantity = cell.filled_quantity.add(&filled);
        }
        let Some(Reference::Fill {
            fraction,
            labels,
            filled,
            whole,
        }) = table.at(&cell, Measure::Fill)?
        else {
            return Err("missing fill counts".into());
        };
        assert_eq!((labels, filled, whole), (2, 2, 1));
        assert!((fraction - 2. / 3.).abs() <= f32::EPSILON);
        Ok(())
    }

    #[test]
    fn conditional_quotes_are_separate_and_frozen_at_issue() -> Result<(), String> {
        let mut table = Benchmarks::default();
        let cell = Cell::default();
        let bid = Measure::BidGiven { fraction: 1. };
        let ask = Measure::AskGiven { fraction: 1. };
        let empty = Measure::BidGiven { fraction: 0. };
        let partial = Measure::BidGiven { fraction: 0.5 };
        assert_eq!(table.at(&cell, bid)?, None);
        table.observe(cell.first, bid, -3.)?;
        let issued = table.at(&cell, bid)?;
        assert_eq!(table.at(&cell, ask)?, None);
        assert_eq!(table.at(&cell, empty)?, None);
        table.observe(cell.first, ask, 0.)?;
        table.observe(cell.first, empty, 8.)?;
        table.observe(cell.first, partial, 20.)?;
        table.observe(cell.first + 1, bid, 6.)?;
        table.observe(cell.first, bid, 2.)?;
        assert!(table.observe(cell.first, bid, f32::NAN).is_err());
        assert_eq!(
            issued,
            Some(Reference::Price {
                steps: -3.,
                labels: 1
            })
        );
        assert_eq!(
            table.at(&cell, bid)?,
            Some(Reference::Price {
                steps: -0.5,
                labels: 2
            })
        );
        assert_eq!(
            table.at(&cell, ask)?,
            Some(Reference::Price {
                steps: 0.,
                labels: 1
            })
        );
        assert_eq!(
            table.at(&cell, empty)?,
            Some(Reference::Price {
                steps: 8.,
                labels: 1
            })
        );
        assert_eq!(table.at(&cell, partial)?, None);
        assert_eq!(table.at(&cell, Measure::Bid)?, None);
        Ok(())
    }
}
