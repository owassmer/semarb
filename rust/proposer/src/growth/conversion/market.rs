//! Return to a named funding vertex. Every order consumes one physical
//! book, including across aliases. A vertex may be visited repeatedly.
//! The fee axis is a common, proportional all-in quote charge. A more
//! detailed fee law must first be bounded in that unit at the same size.
use super::*;
use exact::schema::Side;
use std::collections::BTreeMap;

#[path = "barrier.rs"]
mod barrier;
pub use barrier::Barrier;

pub struct Ladder {
    pub from: usize,
    pub to: usize,
    pub resource: usize,
    pub side: Side,
    /// Best rate first. Each limit carries its cumulative executable size.
    pub levels: Vec<Offer>,
}

pub struct Market {
    books: Vec<Ladder>,
    heads: Vec<Arc>,
    outgoing: Vec<Vec<usize>>,
}

/// Spend at most the available amount at the named vertex. During the
/// chain only the immediately preceding confirmed delivery may be used.
/// Surplus in any intermediate unit is retained at zero terminal credit.
pub struct Return {
    pub source: usize,
    pub available: Option<Q>,
    pub displacement: Q,
}

pub struct OrderChain {
    pub path: Vec<usize>,
    pub orders: Vec<usize>,
    pub sizing: Sizing,
}

pub struct Threshold {
    pub rate: Q,
    /// Equality can be profitable when an intermediate lot is binding.
    pub attained: bool,
    /// None exactly when the zero-charge problem has no improvement.
    pub witness: Option<OrderChain>,
    pub upper: Barrier,
}

fn charge(base: &Conversion, side: Side, rate: &Q) -> Result<Conversion> {
    match base.charged(side, rate) {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(invalid("no positive delivery at this charge")),
    }
}

impl Market {
    pub fn new(vertices: usize, books: Vec<Ladder>) -> Result<Self> {
        let mut heads = Vec::with_capacity(books.len());
        let mut outgoing = vec![Vec::new(); vertices];
        let mut ids = BTreeSet::new();
        for (i, book) in books.iter().enumerate() {
            let first = book
                .levels
                .first()
                .ok_or_else(|| invalid("empty conversion ladder"))?;
            if book.from >= vertices || book.to >= vertices {
                return Err(invalid("unbound conversion asset"));
            }
            let mut previous = None;
            for offer in &book.levels {
                let x = &offer.exchange;
                if !ids.insert(offer.id) || !x.valid() {
                    return Err(invalid("reused order or invalid lot range"));
                }
                if let Some(prior) = previous {
                    if improves(x, prior) {
                        return Err(invalid("conversion ladder skips a better rate"));
                    }
                }
                previous = Some(x);
            }
            heads.push(Arc {
                from: book.from,
                to: book.to,
                resource: book.resource,
                exchange: first.exchange.clone(),
            });
            outgoing[book.from].push(i);
        }
        Ok(Self {
            books,
            heads,
            outgoing,
        })
    }

    pub fn heads(&self) -> &[Arc] {
        &self.heads
    }

    fn check(&self, request: &Return, rate: &Q) -> Result<()> {
        if request.source >= self.outgoing.len()
            || request.available.as_ref().is_some_and(|q| q.is_negative())
            || request.displacement.is_negative()
            || rate.is_negative()
        {
            return Err(invalid("invalid return request"));
        }
        Ok(())
    }

    fn rates(&self, fee: &Q) -> Result<Vec<Q>> {
        self.books
            .iter()
            .map(|b| match b.levels[0].exchange.charged(b.side, fee) {
                Opt::Some { value } => q_div(&value.receive.to_q(), &value.spend.to_q()),
                Opt::None => Ok(Q::zero()),
            })
            .collect()
    }

    fn leg(
        &self,
        path: &[usize],
        i: usize,
        rate: &Q,
        other: &Q,
        open: bool,
    ) -> Result<orders::Leg> {
        let book = &self.books[path[i]];
        let strict = open
            && (book.side == Side::Buy || (i > 0 && self.books[path[i - 1]].side == Side::Sell));
        let mut levels = Vec::new();
        for offer in &book.levels {
            let exchange = charge(&offer.exchange, book.side, rate)?;
            // Even with zero rounding loss and the best limit on every
            // other leg, this level and all deeper prices cannot win.
            if !q_gt(&other.mul(&exchange.receive.to_q()), &exchange.spend.to_q()) {
                break;
            }
            levels.push(Offer {
                id: offer.id,
                exchange,
            });
        }
        Ok(orders::Leg { levels, strict })
    }

    pub fn size(&self, request: &Return, path: &[usize], rate: &Q) -> Result<Option<OrderChain>> {
        self.check(request, rate)?;
        self.check_path(request, path)?;
        let rates = self.rates(rate)?;
        self.at(
            request,
            path,
            Trial {
                fee: rate,
                rates: &rates,
                open: false,
                first: false,
            },
        )
    }

    fn check_path(&self, request: &Return, path: &[usize]) -> Result<()> {
        let mut current = request.source;
        let mut resources = BTreeSet::new();
        for &i in path {
            let book = self
                .books
                .get(i)
                .ok_or_else(|| invalid("unbound conversion"))?;
            if current != book.from || !resources.insert(book.resource) {
                return Err(invalid("disconnected route or repeated depth"));
            }
            current = book.to;
        }
        if path.is_empty() || current != request.source {
            return Err(invalid("foreign return asset"));
        }
        Ok(())
    }

    fn at(&self, request: &Return, path: &[usize], trial: Trial<'_>) -> Result<Option<OrderChain>> {
        let product = path.iter().fold(Q::one(), |p, &i| p.mul(&trial.rates[i]));
        if !q_gt(&product, &Q::one()) {
            return Ok(None);
        }
        let mut legs = Vec::with_capacity(path.len());
        for (i, &edge) in path.iter().enumerate() {
            let other = q_div(&product, &trial.rates[edge])?;
            legs.push(self.leg(path, i, trial.fee, &other, trial.open)?);
        }
        let best = orders::size(
            &legs,
            request.available.as_ref(),
            &request.displacement,
            trial.first,
        )?;
        Ok(best.map(|a| OrderChain {
            path: path.to_vec(),
            orders: a.orders,
            sizing: a.sizing,
        }))
    }

    fn at_sizes(&self, request: &Return, proposal: &OrderChain, rate: &Q) -> Result<OrderChain> {
        self.check(request, rate)?;
        self.check_path(request, &proposal.path)?;
        if proposal.path.len() != proposal.orders.len()
            || proposal.path.len() != proposal.sizing.steps.len()
        {
            return Err(invalid("unpaired order and quantity"));
        }
        let mut cash = request.available.clone();
        let mut steps = Vec::with_capacity(proposal.path.len());
        for ((&edge, id), flow) in proposal
            .path
            .iter()
            .zip(&proposal.orders)
            .zip(&proposal.sizing.steps)
        {
            let b = &self.books[edge];
            let offer = b
                .levels
                .iter()
                .find(|o| o.id == *id)
                .ok_or_else(|| invalid("foreign level"))?;
            let x = charge(&offer.exchange, b.side, rate)?;
            let Opt::Some { value } = x.at(&flow.lots) else {
                return Err(invalid("inadmissible conversion lot"));
            };
            if cash.as_ref().is_some_and(|c| q_gt(&value.paid, c)) {
                return Err(invalid("unfunded intermediate payment"));
            }
            cash = Some(value.delivered.clone());
            steps.push(value);
        }
        let gain = steps[steps.len() - 1].delivered.sub(&steps[0].paid);
        Ok(OrderChain {
            path: proposal.path.clone(),
            orders: proposal.orders.clone(),
            sizing: Sizing { steps, gain },
        })
    }

    /// Each intermediate transfer gives one closed linear inequality.
    /// Strict positivity at the end gives an open inequality. All the
    /// breakpoints are rational, including where two quote charges meet.
    fn breakpoint(&self, request: &Return, proposal: &OrderChain) -> Result<Q> {
        let raw = self.at_sizes(request, proposal, &Q::zero())?;
        let mut bound: Option<Q> = None;
        let mut restrict = |slack: Q, slope: Q| -> Result<()> {
            if slack.is_negative() {
                return Err(invalid("negative conversion slack"));
            }
            if slope.is_positive() {
                let cap = q_div(&slack, &slope)?;
                bound = Some(match &bound {
                    Some(best) => best.min(&cap),
                    None => cap,
                });
            }
            Ok(())
        };
        let steps = &raw.sizing.steps;
        let first = &steps[0];
        if let Some(cap) = &request.available {
            if self.books[raw.path[0]].side == Side::Buy {
                restrict(cap.sub(&first.paid), first.paid.clone())?;
            }
        }
        for (i, step) in steps.iter().enumerate() {
            let next = (i + 1) % steps.len();
            let debit = &steps[next].paid;
            let mut gap = step.delivered.sub(debit);
            if next == 0 {
                gap = gap.sub(&request.displacement);
            }
            let mut slope = Q::zero();
            if self.books[raw.path[i]].side == Side::Sell {
                slope = step.delivered.clone();
            }
            if self.books[raw.path[next]].side == Side::Buy {
                slope = slope.add(debit);
            }
            restrict(gap, slope)?;
        }
        bound.ok_or_else(|| invalid("route has no chargeable leg"))
    }
}

fn improves(x: &Conversion, prior: &Conversion) -> bool {
    q_gt(
        &x.receive.to_q().mul(&prior.spend.to_q()),
        &prior.receive.to_q().mul(&x.spend.to_q()),
    )
}

#[derive(Clone, Copy)]
struct Trial<'a> {
    fee: &'a Q,
    rates: &'a [Q],
    open: bool,
    first: bool,
}
