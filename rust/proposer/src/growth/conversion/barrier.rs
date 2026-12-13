//! An exact bound for all returns to the funding unit. Discounting
//! a physical resource by d >= 1 costs that factor only once along a
//! legal path. The remaining graph admits a price for every vertex in
//! units of the source. The prices bound entire unsearched suffixes.
use super::*;

pub struct Barrier {
    pub discounts: BTreeMap<usize, Q>,
    pub prices: Vec<Q>,
}

impl Barrier {
    fn discount(&self, book: usize) -> Q {
        match self.discounts.get(&book) {
            Some(d) => d.clone(),
            None => Q::one(),
        }
    }

    fn allowance(&self) -> Q {
        self.discounts.values().fold(Q::one(), |p, d| p.mul(d))
    }

    fn check(&self, market: &Market, source: usize, rates: &[Q]) -> Result<()> {
        if self.prices.len() != market.outgoing.len()
            || self.prices[source] != Q::one()
            || self.prices.iter().any(Q::is_negative)
            || self.discounts.values().any(|d| q_gt(&Q::one(), d))
        {
            return Err(invalid("invalid return potentials"));
        }
        for (book, r) in market.books.iter().zip(rates) {
            if q_gt(
                &self.prices[book.to].mul(r),
                &self.prices[book.from].mul(&self.discount(book.resource)),
            ) {
                return Err(invalid("uncovered conversion rate"));
            }
        }
        Ok(())
    }

    fn build(market: &Market, source: usize, rates: &[Q]) -> Result<Self> {
        let n = market.outgoing.len();
        let mut discounts = BTreeMap::<usize, Q>::new();
        let mut adjusted = rates.to_vec();
        // Every pivot eliminates at least this improving simple cycle.
        // Prefer a scarce link. The dual checker is indifferent to the
        // pivot choice and to the order in which cycles are discovered.
        while let Separation::Improve(cycle) = separate(n, &market.heads, &adjusted) {
            let pivot = cycle
                .iter()
                .map(|&i| &market.books[i])
                .min_by_key(|b| {
                    market.outgoing[b.from]
                        .len()
                        .min(market.outgoing[b.to].len())
                })
                .ok_or_else(|| invalid("empty improving circuit"))?;
            let factor = cycle.iter().fold(Q::one(), |p, &i| p.mul(&adjusted[i]));
            if !q_gt(&factor, &Q::one()) {
                return Err(invalid("invalid resource pivot"));
            }
            let paid = discounts.entry(pivot.resource).or_insert_with(Q::one);
            *paid = paid.mul(&factor);
            for (book, x) in market.books.iter().zip(&mut adjusted) {
                if book.resource == pivot.resource {
                    *x = q_div(x, &factor)?;
                }
            }
        }
        let mut prices = vec![Q::zero(); n];
        prices[source] = Q::one();
        loop {
            let mut changed = false;
            for (book, r) in market.books.iter().zip(&adjusted) {
                let value = r.mul(&prices[book.to]);
                if q_gt(&value, &prices[book.from]) {
                    prices[book.from] = value;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let result = Self { discounts, prices };
        result.check(market, source, rates)?;
        Ok(result)
    }
}

struct Prefix {
    vertex: usize,
    path: Vec<usize>,
    // Remaining multiplicative slack times the rates already traversed.
    allowance: Q,
}

impl Market {
    fn search(
        &self,
        request: &Return,
        trial: Trial<'_>,
        barrier: &Barrier,
    ) -> Result<Option<OrderChain>> {
        let mut best = None;
        let mut gain = request.displacement.clone();
        let mut queue = vec![Prefix {
            vertex: request.source,
            path: Vec::new(),
            allowance: barrier.allowance(),
        }];
        while let Some(prefix) = queue.pop() {
            for &i in &self.outgoing[prefix.vertex] {
                let book = &self.books[i];
                if prefix
                    .path
                    .iter()
                    .any(|&j| self.books[j].resource == book.resource)
                {
                    continue;
                }
                let allowance = q_div(
                    &prefix.allowance.mul(&trial.rates[i]),
                    &barrier.discount(book.resource),
                )?;
                let upper = allowance.mul(&barrier.prices[book.to]);
                if !q_gt(&upper, &Q::one())
                    || request
                        .available
                        .as_ref()
                        .is_some_and(|cash| !q_gt(&cash.mul(&upper.sub(&Q::one())), &gain))
                {
                    continue;
                }
                let mut path = prefix.path.clone();
                path.push(i);
                if book.to == request.source {
                    if let Some(chain) = self.at(request, &path, trial)? {
                        if trial.first {
                            return Ok(Some(chain));
                        }
                        if q_gt(&chain.sizing.gain, &gain) {
                            gain = chain.sizing.gain.clone();
                            best = Some(chain);
                        }
                    }
                }
                queue.push(Prefix {
                    vertex: book.to,
                    path,
                    allowance,
                });
            }
        }
        Ok(best)
    }

    fn probe(
        &self,
        request: &Return,
        fee: &Q,
        open: bool,
        first: bool,
    ) -> Result<(Option<OrderChain>, Barrier)> {
        self.check(request, fee)?;
        let rates = self.rates(fee)?;
        let barrier = Barrier::build(self, request.source, &rates)?;
        let trial = Trial {
            fee,
            rates: &rates,
            open,
            first,
        };
        Ok((self.search(request, trial, &barrier)?, barrier))
    }

    /// Maximize spendable return, including lot and activation minima.
    pub fn best(&self, request: &Return, fee: &Q) -> Result<(Option<OrderChain>, Barrier)> {
        self.probe(request, fee, false, false)
    }

    /// Advance to the exact first binding constraint of a winning chain.
    /// Bracketing steps accelerate the finite search but never decide it.
    /// At a right limit every fee-sensitive funding inequality is strict.
    /// If that search is empty, no greater fee can work.
    pub fn threshold(&self, request: &Return) -> Result<Threshold> {
        self.check(request, &Q::zero())?;
        let envelope = separate_conversions(self.outgoing.len(), &self.heads)?;
        // A fee f reduces every rate by at least 1/(1+f). By Bernoulli,
        // (1+f)^k >= 1+kf, so this is a continuous upper endpoint.
        let mut high = q_div(
            &envelope.product.sub(&Q::one()),
            &Q::from_u64(power(&envelope.circuit)?),
        )?;
        let two = Q::from_u64(2);
        let mut rate = q_div(&high, &two)?;
        let (probe, _) = self.probe(request, &rate, false, true)?;
        let mut chain = match probe {
            Some(c) => c,
            None => {
                high = rate;
                rate = Q::zero();
                let (option, upper) = self.probe(request, &rate, false, true)?;
                let Some(c) = option else {
                    return Ok(Threshold {
                        rate,
                        attained: false,
                        witness: None,
                        upper,
                    });
                };
                c
            }
        };
        let mut low = self.breakpoint(request, &chain)?;
        loop {
            if q_gt(&low, &high) {
                return Err(invalid("inverted quote charge bracket"));
            }
            let (next, upper) = self.probe(request, &low, true, true)?;
            let Some(better) = next else {
                let limit = self.at_sizes(request, &chain, &low)?;
                let witness = if q_gt(&limit.sizing.gain, &request.displacement) {
                    limit
                } else {
                    match self.probe(request, &low, false, true)?.0 {
                        Some(profitable) => profitable,
                        None => limit,
                    }
                };
                return Ok(Threshold {
                    rate: low,
                    attained: q_gt(&witness.sizing.gain, &request.displacement),
                    witness: Some(witness),
                    upper,
                });
            };
            chain = better;
            let next = self.breakpoint(request, &chain)?;
            if !q_gt(&next, &low) {
                return Err(invalid("breakpoint fails to advance"));
            }
            low = next;
            if q_gt(&high, &low) {
                let middle = q_div(&low.add(&high), &two)?;
                match self.probe(request, &middle, false, true)?.0 {
                    Some(c) => {
                        low = self.breakpoint(request, &c)?;
                        chain = c;
                    }
                    None => high = middle,
                }
            }
        }
    }
}

impl Threshold {
    /// Reconstruct every selected limit and strict funding comparison
    /// and cover all remaining paths from the supplied dual prices.
    pub fn verify(&self, market: &Market, request: &Return) -> Result<()> {
        market.check(request, &self.rate)?;
        let rates = market.rates(&self.rate)?;
        self.upper.check(market, request.source, &rates)?;
        let mut trial = Trial {
            fee: &self.rate,
            rates: &rates,
            open: self.witness.is_some(),
            first: true,
        };
        if market.search(request, trial, &self.upper)?.is_some() {
            return Err(invalid("higher feasible charge"));
        }
        let Some(witness) = &self.witness else {
            if self.rate.is_zero() && !self.attained {
                return Ok(());
            }
            return Err(invalid("empty charge frontier with a positive claim"));
        };
        let rebound = market.at_sizes(request, witness, &self.rate)?;
        let gain = &rebound.sizing.gain;
        if rebound.sizing.steps != witness.sizing.steps
            || *gain != witness.sizing.gain
            || q_gt(&request.displacement, gain)
            || self.attained != q_gt(gain, &request.displacement)
            || market.breakpoint(request, witness)? != self.rate
        {
            return Err(invalid("unverified limiting order chain"));
        }
        if !self.attained {
            let zero = market.at_sizes(request, witness, &Q::zero())?;
            if !q_gt(&zero.sizing.gain, &request.displacement) {
                return Err(invalid("no strict improvement below the limit"));
            }
            trial.open = false;
            if market.search(request, trial, &self.upper)?.is_some() {
                return Err(invalid("charge endpoint is attainable"));
            }
        }
        Ok(())
    }
}
