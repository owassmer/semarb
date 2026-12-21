//! Continuation state for the desk's arrival-only prediction panel.
use super::*;
use crate::outcome::{
    fills::Fills,
    observation::checkpoint::{malformed, record, Store},
    reward::Rewards,
};
use exact::funding::AwardFunding;
use intake::order_wire::TimeInForce;
use std::io::{self, Read, Write};

record!(Stamp {
    wall_ns,
    monotonic_ns
});
record!(Action {
    cut,
    at,
    origin,
    listing,
    side,
    mode,
    limit,
    quantity,
    book_seq,
    arrival_ns,
    source,
    lot,
    first_lots,
    last_lots,
    horizons,
    one_in,
    inclusion_prob
});
record!(Depth { seq, bids, asks });
record!(Execution {
    quantity,
    paid,
    witness,
    terminated
});
record!(OwnFills { at_delay, pending });
record!(Trial {
    action,
    id,
    quantity,
    own,
    covered,
    witness,
    flow,
    through,
    cursor
});
record!(Window { extent, stream, epoch, run, stamp, depth, posting, lot, trials, due,
    own, bids, offers; derive venue, cached_terms });
macro_rules! panel {
    ($($field:ident),+; derive $($derived:ident),+) => {
        record!(Fold { $($field),+; derive $($derived),+ });
        impl Fold {
            pub fn freeze_prediction(&self) -> Self {
                Self {
                    $($field: self.$field.clone(),)+
                    $($derived: Default::default(),)+
                }
            }
        }
    };
}
panel!( horizons, routes, windows, serial, last, prints, print_order, max_horizon_ns,
    live, registered, orders, pending, last_grade, notice, refusals, unpriced, priced,
    overlapping, arrival_only, auto_issue, global_terms_epoch, origin_terms_epoch,
    agreement_epoch, term_boundaries, cited_term_sources, last_account_terms,
    last_maintenance, account_count; derive compiler, admitted);

impl Store for Limit {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.0.save(out)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        Q::load(input).map(Self)
    }
}

impl Store for LimitMode {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        let code = match self.time_in_force {
            TimeInForce::ImmediateOrCancel => 0u8,
            TimeInForce::GoodTillCanceled => 1,
            TimeInForce::Day => 2,
        };
        code.save(out)?;
        self.post_only.save(out)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let time_in_force = match u8::load(input)? {
            0 => TimeInForce::ImmediateOrCancel,
            1 => TimeInForce::GoodTillCanceled,
            2 => TimeInForce::Day,
            _ => return Err(malformed()),
        };
        Ok(Self {
            time_in_force,
            post_only: bool::load(input)?,
        })
    }
}

impl Store for Source {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        match self {
            Self::Counterfactual => 0u8.save(out),
            Self::Own { decision, client } => {
                1u8.save(out)?;
                decision.save(out)?;
                client.save(out)
            }
            Self::CounterfactualJoint { scope_tag } => {
                // classified(wire_fact): checkpoint tag 2 for Source::CounterfactualJoint
                2u8.save(out)?;
                scope_tag.save(out)
            }
        }
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        match u8::load(input)? {
            0 => Ok(Self::Counterfactual),
            1 => Ok(Self::Own {
                decision: Store::load(input)?,
                client: String::load(input)?,
            }),
            // classified(wire_fact): checkpoint tag 2 for Source::CounterfactualJoint
            2 => Ok(Self::CounterfactualJoint {
                scope_tag: u64::load(input)?,
            }),
            _ => Err(malformed()),
        }
    }
}

impl Store for Posting {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.grid.save(out)?;
        match &self.basis {
            Ok(PostingBasis::Claim(AwardFunding::Complement { full })) => {
                0u8.save(out)?;
                full.save(out)
            }
            Ok(PostingBasis::Claim(AwardFunding::Premium { multiplier })) => {
                1u8.save(out)?;
                multiplier.save(out)
            }
            Ok(PostingBasis::Delivery(size)) => {
                2u8.save(out)?;
                size.save(out)
            }
            Err(reason) => {
                3u8.save(out)?;
                reason.save(out)
            }
        }
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let grid = PosQ::load(input)?;
        let basis = match u8::load(input)? {
            0 => Ok(PostingBasis::Claim(AwardFunding::Complement {
                full: Q::load(input)?,
            })),
            1 => Ok(PostingBasis::Claim(AwardFunding::Premium {
                multiplier: Q::load(input)?,
            })),
            2 => Ok(PostingBasis::Delivery(Q::load(input)?)),
            3 => Err(String::load(input)?),
            _ => return Err(malformed()),
        };
        Ok(Self { grid, basis })
    }
}

impl Fold {
    // Cash valuation requires complete venue pricing. The predictive panel
    // only uses exact posting terms for private reports and otherwise labels
    // quantities. Its compiler memoizes immutable citations in the current view.
    fn prediction_mode(&self) -> io::Result<()> {
        if self.priced || self.overlapping || !self.arrival_only || !self.auto_issue {
            return Err(malformed());
        }
        Ok(())
    }

    pub fn write_prediction(
        &self,
        fills: &Fills,
        rewards: &Rewards,
        out: &mut impl Write,
    ) -> io::Result<()> {
        self.prediction_mode()?;
        self.save(out)?;
        fills.save(out)?;
        rewards.save(out)
    }

    pub fn read_prediction(input: &mut impl Read) -> io::Result<(Self, Fills, Rewards)> {
        let panel = Self::load(input)?;
        panel.prediction_mode()?;
        let mut fills = Fills::load(input)?;
        fills.replace_counts(fills.kinds().clone()).map_err(|_| malformed())?;
        let mut rewards = Rewards::load(input)?;
        rewards.replace_counts(rewards.kinds().clone()).map_err(|_| malformed())?;
        Ok((panel, fills, rewards))
    }
}

#[test]
fn restored_arrival_trials_score_once_on_the_same_successor() {
    let (mut intake, book) = super::tests::coinbase_book();
    let mut routes = Routes::default();
    routes
        .record(latency::Sample {
            origin: "coinbase".into(),
            cut: book.cut,
            at: Stamp {
                wall_ns: book.stamp.wall_ns,
                monotonic_ns: book.stamp.monotonic_ns,
            },
            rtt_ns: 1,
        })
        .unwrap();
    let mut panel = Fold::new(vec![1], routes)
        .unwrap()
        .fills_alone()
        .one_at_a_time()
        .at_arrival_only();
    let mut fills = Fills::default();
    let rewards = Rewards::default();
    let issued = panel.step(intake.folded(), &book).unwrap();
    assert!(issued
        .iter()
        .any(|item| matches!(item, Emitted::Action(..))));
    for item in &issued {
        fills.observe(item, panel.routes_mut());
    }
    let mut bytes = Vec::new();
    panel
        .freeze_prediction()
        .write_prediction(&fills, &rewards, &mut bytes)
        .unwrap();
    let (mut attached, mut counts, programs) =
        Fold::read_prediction(&mut bytes.as_slice()).unwrap();
    assert!(Fold::read_prediction(&mut &bytes[..bytes.len() - 1]).is_err());
    let listing = intake
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let ask = intake
        .folded()
        .market
        .book("coinbase", &listing)
        .unwrap()
        .asks.first().expect("recorded ask")
        .price
        .clone();
    let update = Transition {
        cut: book.cut + 1,
        stamp: view::Stamp {
            wall_ns: book.stamp.wall_ns + 1,
            monotonic_ns: book.stamp.monotonic_ns + 1,
        },
        ops: vec![Op::Apply {
            event: Event::BookUpdates {
                origin: "coinbase".into(),
                stream_id: 1,
                listing,
                updates: vec![view::LevelUpdate {
                    side: Side::Sell,
                    price: ask,
                    qty: Q::zero(),
                    op: view::LevelOp::SetLevel,
                }],
                sequence: Some(25),
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    intake.folded_mut().apply_transition(&update);
    let advance = |panel: &mut Fold, fills: &mut Fills, rewards: &Rewards| {
        for item in panel.step(intake.folded(), &update).unwrap() {
            fills.observe(&item, panel.routes_mut());
        }
        assert!(fills.kinds().values().any(|count| count.labels > 0));
        let mut out = Vec::new();
        panel.write_prediction(fills, rewards, &mut out).unwrap();
        out
    };
    assert_eq!(
        advance(&mut panel, &mut fills, &rewards),
        advance(&mut attached, &mut counts, &programs)
    );
}
