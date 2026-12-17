//! Priority of writes on independent sockets. This does not turn a
//! concurrent grant into a sequential stop-on-miss strategy or book the
//! sequential model's hypothetical savings as funded cash.
use super::*;
use crate::outcome::{
    fills::{spread, through, Count, Fills, Kind},
    joint::{Decision, Joint},
    Due,
};
use exact::num::Sign;
use proposer::{optimal_fragility_order, SequentialLegSpec};

type Ticket = (usize, usize, Leg);

#[derive(Default)]
pub struct DispatchOrder {
    books: BTreeMap<(String, Key, String), Arc<LiveBook>>,
    counts: Arc<BTreeMap<Kind, Count>>,
    inventory: Arc<PortfolioInventory>,
}

impl MenuState {
    fn active_book(&self, leg: &Leg) -> Option<&Arc<LiveBook>> {
        let account = leg.account.as_deref()?;
        self.directory
            .active(&(leg.origin.clone(), leg.listing.clone()))
            .find(|m| m.account == account)
    }

    pub(in crate::outcome) fn admits_take(&self, leg: &Leg) -> bool {
        self.active_book(leg).is_some_and(|m| admits(m, leg))
    }

    pub fn dispatch_order(&self, scoped: &Scoped, fills: &Fills) -> DispatchOrder {
        self.dispatch_order_counts(scoped, fills.kinds())
    }

    pub fn dispatch_order_counts(
        &self,
        scoped: &Scoped,
        counts: &Arc<BTreeMap<Kind, Count>>,
    ) -> DispatchOrder {
        let mut books = BTreeMap::new();
        for menu in &scoped.menus {
            for &id in menu.alternatives.baskets() {
                for leg in &menu.alternatives[id].legs {
                    if let Some(m) = self.active_book(leg) {
                        books.insert(
                            (m.origin.clone(), m.key.clone(), m.account.clone()),
                            Arc::clone(m),
                        );
                    }
                }
            }
        }
        DispatchOrder {
            books,
            counts: Arc::clone(counts),
            inventory: match scoped.menus.first() {
                Some(menu) => Arc::clone(&menu.inventory),
                None => Arc::default(),
            },
        }
    }
}

fn admits(m: &LiveBook, leg: &Leg) -> bool {
    if !m.immediate || !m.admits(leg.side) || !leg.mode.immediate() || leg.quote.is_some() {
        return false;
    }
    let Ok(terms) = view::terms::OrderConditions::read(&m.listing, &m.units) else {
        return false;
    };
    terms.limit_mode(leg.mode.post_only, true).is_ok()
        && terms.check_limit(&m.lot, &leg.limit, &leg.quantity).is_ok()
}

fn walk(levels: &[BookLevel], quantity: &Q) -> Option<Vec<BookLevel>> {
    let mut left = quantity.clone();
    let mut fills = Vec::new();
    for level in levels {
        let qty = left.min(&level.qty);
        left = left.sub(&qty);
        fills.push(BookLevel {
            price: level.price.clone(),
            qty,
        });
        if left.is_zero() {
            return Some(fills);
        }
    }
    None
}

fn kind(m: &LiveBook, leg: &Leg) -> Kind {
    let bid = m.bids.first().map(|level| &level.price);
    let ask = m.asks.first().map(|level| &level.price);
    let buy = leg.side == Side::Buy;
    Kind {
        origin: m.origin.clone(),
        buy,
        immediate: leg.mode.immediate(),
        post_only: leg.mode.post_only,
        through: through(buy, &leg.limit, bid, ask),
        spread: spread(bid, ask),
        quantity: format_ratio(&leg.quantity),
    }
}

impl DispatchOrder {
    fn spec(
        &self,
        ticket: &Ticket,
        bankroll: &BankrollState,
        reverse: &mut Vec<RouteUse>,
    ) -> Result<SequentialLegSpec, String> {
        let (_, id, leg) = ticket;
        let m = self
            .books
            .get(&(
                leg.origin.clone(),
                leg.listing.clone(),
                leg.account.clone().ok_or("unbound account")?,
            ))
            .ok_or("not an immediate native basket")?;
        if leg.closing || !admits(m, leg) {
            return Err("unsupported order".into());
        }
        let count = self
            .counts
            .get(&kind(m, leg))
            .ok_or("unmeasured order context")?;
        let fill_prob = Q::from_u64_ratio(
            Sign::Pos,
            count.whole,
            PosMag::from_u64(count.labels).ok_or("no arrival labels")?,
        );
        let (entry, exit, round) = if leg.side == Side::Buy {
            (&m.asks, &m.bids, Rounding::Down)
        } else {
            (&m.bids, &m.asks, Rounding::Up)
        };
        let bought = walk(entry, &leg.quantity).ok_or("insufficient entry depth")?;
        let sold = walk(exit, &leg.quantity).ok_or("insufficient reverse depth")?;
        let limit = round.apply(&m.tick, &sold.last().ok_or("empty reverse depth")?.price);
        let close = leg.close_leg(&leg.quantity, &limit, LimitMode::IOC)?;
        if !admits(m, &close) {
            return Err("unsupported reverse".into());
        }
        let opened = leg.cash_resolved(&bought, TermRole::Taker, &Resolution::Pending)?;
        let closed = close.cash_resolved(&sold, TermRole::Taker, &Resolution::Pending)?;
        let mut net = Q::zero();
        for posting in opened.postings.iter().chain(&closed.postings) {
            if !matches!(posting.due, Due::Execution) {
                return Err("deferred execution posting".into());
            }
            let k = bankroll.pool_index(&posting.origin, Some(&m.account), &posting.asset)?;
            net = net.add(&posting.amount.mul(&bankroll.pools[k].numeraire_rate));
        }
        for level in sold {
            let route_id = self
                .inventory
                .route_id(&NativeRouteKey {
                    origin: m.origin.clone(),
                    listing: m.agreement.clone(),
                    side: close.side,
                    price: level.price,
                })
                .ok_or("unbound reverse route")?;
            reverse.push(RouteUse {
                route_id,
                quantity: level.qty,
            });
        }
        Ok(SequentialLegSpec {
            id: *id,
            fill_prob,
            unwind_cost: net.neg().max(&Q::zero()),
        })
    }

    fn rank(
        &self,
        group: &[Ticket],
        joint: &Joint,
        decision: &Decision,
        bankroll: &BankrollState,
    ) -> Result<Vec<usize>, String> {
        let mut reverse = Vec::new();
        let specs = group
            .iter()
            .map(|t| self.spec(t, bankroll, &mut reverse))
            .collect::<Result<Vec<_>, _>>()?;
        if !joint.covers_reverse(decision, &self.inventory, &reverse)? {
            return Err("reverse consumes shared depth".into());
        }
        let (order, _) = optimal_fragility_order(&specs).map_err(|e| e.to_string())?;
        Ok(order)
    }

    /// Only permute writes inside a single grant. IDs, quantities, funding,
    /// independent groups, and the one-ticket RFQ exercise remain intact.
    pub fn prioritize(
        &self,
        send: &mut [Ticket],
        joint: &Joint,
        decision: &Decision,
        bankroll: &BankrollState,
        conditional: bool,
    ) {
        let (mut independent, mut excluded, mut evaluated, mut reordered) = (0, 0, 0, 0);
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        for group in send.chunk_by_mut(|a, b| a.0 == b.0) {
            if group.len() == 1 {
                independent += 1;
                continue;
            }
            if joint.columns[group[0].0].sequential {
                // Sequential baskets have a fixed probe-then-hedge ordering (leg 0 -> legs 1..).
                continue;
            }
            // A branch can replace the quoted market itself. Its realized
            // reverse book cannot be inferred from today's resting depth.
            let rank = if conditional {
                Err("contingent book".to_owned())
            } else {
                self.rank(group, joint, decision, bankroll)
            };
            let order = match rank {
                Ok(order) => order,
                Err(reason) => {
                    if profile {
                        eprintln!("dispatch excluded_column={} reason={reason}", group[0].0);
                    }
                    excluded += 1;
                    continue;
                }
            };
            evaluated += 1;
            if order.iter().copied().ne(0..group.len()) {
                let original = group.to_vec();
                for (to, from) in group.iter_mut().zip(order) {
                    *to = original[from].clone();
                }
                reordered += 1;
            }
        }
        if profile {
            eprintln!("dispatch independent={independent} evaluated={evaluated} reordered={reordered} unchanged={} excluded={excluded}", evaluated-reordered);
        }
    }
}

#[cfg(test)]
impl MenuState {
    pub(in crate::outcome) fn recorded_market(
        fold: &Folded,
        name: &Agreement,
        bankroll: &BankrollState,
    ) -> Self {
        let pool = &bankroll.pools[0];
        let book = fold.market.book(&pool.origin, name).unwrap();
        let (venue, lot, tick, units, admits_sell) = crate::markout::Fold::venue(fold, &pool.origin, name).unwrap();
        let listing = fold.listing(name).unwrap();
        let market = LiveBook {
            origin: pool.origin.clone(),
            account: pool.account.clone(),
            key: scoped_key(name.id()),
            agreement: name.clone(),
            settlement: Some(Arc::new(
                Compiler::default().compile(fold, &listing).unwrap(),
            )),
            listing: Arc::new(listing),
            bids: book.bids.iter().collect(),
            asks: book.asks.iter().collect(),
            venue: Arc::new(venue.unwrap()),
            lot,
            tick,
            units,
            admits_buy: true,
            admits_sell,
            immediate: true,
            resting: false,
            quotes: Vec::new(),
            plans: Arc::default(),
            compiled_scope: Default::default(),
            buy_routes: OnceLock::new(),
            sell_routes: OnceLock::new(),
        };
        let mut state = Self::default();
        state.directory.insert(
            (market.origin.clone(), market.key.clone()),
            directory::Entry {
                books: vec![Arc::new(market)],
                refused: BTreeMap::new(),
            },
        );
        state
    }

    pub(in crate::outcome) fn check_dispatch(&self, scoped: &Scoped, bankroll: &BankrollState) {
        use crate::outcome::joint::{assemble, decide, orders};
        let joint = assemble(scoped, bankroll, &Default::default(), &BTreeMap::new()).unwrap();
        let mut decision = decide(&joint).unwrap();
        // Probe a complete basket irrespective of the unconditioned hold.
        let i = joint
            .columns
            .iter()
            .position(|c| c.unit.len() == 2)
            .unwrap();
        decision.changed = vec![i];
        Arc::make_mut(&mut decision.units)[i] = Q::one();
        let (mut send, _) = orders(&joint, &decision).unwrap();
        let original = send.clone();
        let mut evidence = Fills::default();
        let none = self.dispatch_order(scoped, &evidence);
        assert!(none.rank(&send, &joint, &decision, bankroll).is_err());
        // Perturb arrival evidence only, preserving recorded depth and fees.
        let counts = send
            .iter()
            .map(|(_, id, leg)| {
                let m = self.active_book(leg).unwrap();
                (
                    kind(m, leg),
                    Count {
                        labels: 1,
                        whole: u64::from(*id == 0),
                        first: u64::try_from(*id).unwrap(),
                        paid_labels: 0,
                        paid_whole: 0,
                        unpaid_labels: 0,
                        unpaid_whole: 0,
                    },
                )
            })
            .collect();
        evidence.replace_counts(Arc::new(counts)).unwrap();
        let policy = self.dispatch_order(scoped, &evidence);
        let mut exit = Vec::new();
        assert!(policy
            .spec(&send[0], bankroll, &mut exit)
            .unwrap()
            .unwind_cost
            .is_positive());
        policy.prioritize(&mut send, &joint, &decision, bankroll, true);
        assert_eq!(send[0].1, 0);
        policy.prioritize(&mut send, &joint, &decision, bankroll, false);
        assert_eq!([send[0].1, send[1].1], [1, 0]);
        for (column, id, leg) in &send {
            assert_eq!(*column, i);
            assert!(leg.quantity == original[*id].2.quantity && leg.limit == original[*id].2.limit);
        }
        exit[0].quantity = policy
            .inventory
            .route_capacity(exit[0].route_id)
            .unwrap()
            .capacity;
        assert!(!joint
            .covers_reverse(&decision, &policy.inventory, &exit)
            .unwrap());
    }
}
