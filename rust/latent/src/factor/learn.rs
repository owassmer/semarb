//! Online conditional means, scored on the issued predictions. The optimizer
//! re-evaluates the gradient at the current parameters on the original inputs.
//! No delayed lesson can reconstruct features from a subsequent book.
use super::Error;
use exact::num::Q;
use view::OrderIntent;

pub(super) const WIDTH: usize = 12;
pub(super) type Inputs = [f64; WIDTH];

#[derive(Clone, Copy)]
pub(super) struct Prediction {
    pub x: Inputs,
    pub baseline: f64,
    pub mean: f64,
    pub at: u64,
}

#[derive(Clone, Default)]
pub(super) struct Head {
    weights: Inputs,
    squares: Inputs,
    successes: f64,
    trials: f64,
    score: Scores,
}

#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Scores {
    pub labels: u64,
    pub squared_error: f64,
    pub baseline_squared_error: f64,
    pub last_label: Option<u64>,
}

impl Head {
    /// The previous observation history supplies a prior, not scoring credit.
    /// Validate all coordinates before installing any of them.
    pub(super) fn read(bits: &mut impl Iterator<Item = u64>) -> Result<Self, Error> {
        let mut values = || {
            let value = f64::from_bits(bits.next().ok_or(Error::Dimension)?);
            if !value.is_finite() {
                return Err(Error::Numerical);
            }
            Ok(value)
        };
        let mut head = Head::default();
        for w in &mut head.weights {
            *w = values()?;
        }
        for s in &mut head.squares {
            *s = values()?;
        }
        head.successes = values()?;
        head.trials = values()?;
        if head.squares.iter().any(|s| *s < 0.0)
            || head.successes < 0.0
            || head.successes > head.trials
            || head.trials > 1.0 / (1.0 - 0.95)
            || !head
                .weights
                .iter()
                .map(|x| x.abs())
                .sum::<f64>()
                .is_finite()
        {
            return Err(Error::Numerical);
        }
        Ok(head)
    }

    // A market estimate is a log-odds offset, not a constraint. Exact zero
    // and one on fixed coordinates never go through a finite logit.
    pub(super) fn predict(&self, at: u64, x: Inputs, baseline: f64) -> Prediction {
        let shift: f64 = self.weights.iter().zip(x).map(|(w, u)| w * u).sum();
        let mean = if baseline == 0.0 || baseline == 1.0 || shift == 0.0 {
            baseline
        } else if shift >= 0.0 {
            baseline / (baseline + (1.0 - baseline) * (-shift).exp())
        } else {
            let t = baseline * shift.exp();
            t / (1.0 - baseline + t)
        };
        Prediction {
            x,
            baseline,
            mean,
            at,
        }
    }

    pub(super) fn observe(&mut self, p: Prediction, seq: u64, target: f64) -> Result<(), Error> {
        if seq <= p.at || self.score.last_label.is_some_and(|last| last > seq) {
            return Err(Error::Chronology);
        }
        if !(0.0..=1.0).contains(&target) {
            return Err(Error::Numerical);
        }
        let predicted = self.predict(p.at, p.x, p.baseline).mean;
        let gradient = predicted - target;
        for ((w, square), u) in self.weights.iter_mut().zip(&mut self.squares).zip(p.x) {
            let g = gradient * u;
            *square += g * g;
            *w -= 0.08 * g / (1.0 + *square).sqrt();
        }
        self.successes = 0.95 * self.successes + target;
        self.trials = 0.95 * self.trials + 1.0;
        self.score.last_label = Some(seq);
        self.score.labels += 1;
        self.score.squared_error += (p.mean - target).powi(2);
        self.score.baseline_squared_error += (p.baseline - target).powi(2);
        Ok(())
    }
    // A discounted Jeffreys estimate, updated only from earlier labels. In
    // particular a run of cancellations must not be compared to a fair coin.
    pub(super) fn rate(&self) -> f64 {
        (self.successes + 0.5) / (self.trials + 1.0)
    }
    pub(super) fn score(&self) -> Scores {
        self.score
    }
    pub(super) fn parameters(&self) -> impl Iterator<Item = f64> + '_ {
        self.weights
            .iter()
            .chain(&self.squares)
            .copied()
            .chain([self.successes, self.trials])
    }
}

/// Observable order characteristics only. Venue/account/order identifiers are
/// for exact lifecycle joins in the caller, never regressors. Absence of a
/// contemporaneous touch is distinct from an order exactly at the touch.
#[derive(Clone)]
pub struct Action {
    pub intent: OrderIntent,
    pub limit: Q,
    pub quantity: Q,
    pub touch: Option<(Q, Q)>,
}

/// First fill versus termination without a fill; and completion conditional
/// on some execution. A partially filled cancellation is a positive example
/// for the first head and a negative example for the second.
#[derive(Default, Clone)]
pub struct Execution {
    first_sequence: u64,
    any: Head,
    full: Head,
}

pub struct Exposure {
    any: Prediction,
    full: Prediction,
    quantity: Q,
}
impl Exposure {
    pub fn probabilities(&self) -> [f64; 3] {
        let p = self.any.mean;
        [1.0 - p, p * (1.0 - self.full.mean), p * self.full.mean]
    }
}

impl Execution {
    /// Warm start the order heads and optimizer, not outstanding orders.
    /// The caller binds the artifact to its independently checked chronology.
    pub fn warm(first_sequence: u64, parameters: &[u64]) -> Result<Self, Error> {
        let mut bits = parameters.iter().copied();
        let model = Self {
            first_sequence,
            any: Head::read(&mut bits)?,
            full: Head::read(&mut bits)?,
        };
        if bits.next().is_some() {
            return Err(Error::Dimension);
        }
        Ok(model)
    }
    pub fn issue(&self, seq: u64, action: &Action) -> Result<Exposure, Error> {
        if seq < self.first_sequence || self.any.score.last_label.is_some_and(|s| s > seq) {
            return Err(Error::Chronology);
        }
        let limit = super::unit(&action.limit)?;
        let qty = super::real(&action.quantity).map_err(|_| Error::Numerical)?;
        if qty <= 0.0 {
            return Err(Error::Dimension);
        }
        let buy = if action.intent.is_buy() { 1.0 } else { -1.0 };
        let short = if action.intent.is_short_leg() {
            1.0
        } else {
            -1.0
        };
        let size = (qty.ln_1p() / 4.0).tanh();
        let (present, distance, spread) = match &action.touch {
            Some((b, a)) => {
                let (b, a) = (super::unit(b)?, super::unit(a)?);
                if b > a {
                    return Err(Error::Numerical);
                }
                (1.0, buy * (limit - 0.5 * (b + a)), a - b)
            }
            None => (0.0, 0.0, 0.0),
        };
        let signed = buy * (2.0 * limit - 1.0);
        let x = [
            1.0,
            signed,
            signed.abs(),
            short,
            buy,
            size,
            signed * size,
            present,
            distance,
            spread,
            short * signed,
            size * buy,
        ];
        Ok(Exposure {
            any: self.any.predict(seq, x, self.any.rate()),
            full: self.full.predict(seq, x, self.full.rate()),
            quantity: action.quantity.clone(),
        })
    }

    /// Consume one terminal cumulative count, not the number of fill messages.
    /// The caller must verify that the supplied final count covers this order.
    pub fn resolve(&mut self, ticket: Exposure, seq: u64, filled: &Q) -> Result<(), Error> {
        if ticket.any.at < self.first_sequence {
            return Err(Error::Chronology);
        }
        if filled.is_negative() || ticket.quantity.sub(filled).is_negative() {
            return Err(Error::Dimension);
        }
        let any = !filled.is_zero();
        self.any.observe(ticket.any, seq, f64::from(any))?;
        if any {
            self.full
                .observe(ticket.full, seq, f64::from(*filled == ticket.quantity))?;
        }
        Ok(())
    }
    pub fn scores(&self) -> (Scores, Scores) {
        (self.any.score(), self.full.score())
    }
    pub fn parameters(&self) -> impl Iterator<Item = f64> + '_ {
        self.any.parameters().chain(self.full.parameters())
    }
}

/// A marked execution process. The unmarked order head updates on termination;
/// settlement-specific log odds residuals learn only after both labels arrive.
/// The contemporaneous base is frozen in each ticket, not recomputed from a
/// later execution regime. No private balances, pool IDs or fee amounts enter.
pub struct ResponseModel {
    base: Execution,
    residuals: Vec<(Head, Head)>,
    last_update: Option<u64>,
}

pub struct Intervention {
    ticket: Exposure,
    conditional: Vec<(Prediction, Prediction)>,
    marginal: Vec<f64>,
}

pub struct Marked {
    terminal: u64,
    conditional: Vec<(Prediction, Prediction)>,
    any: bool,
    full: bool,
}

impl ResponseModel {
    pub fn new(outcomes: usize) -> Result<Self, Error> {
        if outcomes == 0 {
            return Err(Error::Dimension);
        }
        Ok(Self {
            base: Execution::default(),
            residuals: vec![(Head::default(), Head::default()); outcomes],
            last_update: None,
        })
    }

    /// The input is one public settlement law on the declared rows. This
    /// model does not posit an independent payout draw per leg or per fill.
    pub fn issue(
        &self,
        seq: u64,
        action: &Action,
        probabilities: &[f64],
    ) -> Result<Intervention, Error> {
        if probabilities.len() != self.residuals.len()
            || probabilities.iter().any(|p| !(0.0..=1.0).contains(p))
            || (probabilities.iter().sum::<f64>() - 1.0).abs()
                > 16.0 * f64::EPSILON * super::count(probabilities.len())
        {
            return Err(Error::Dimension);
        }
        if self.last_update.is_some_and(|s| s >= seq) {
            return Err(Error::Chronology);
        }
        let ticket = self.base.issue(seq, action)?;
        let mut conditional = Vec::new();
        for ((any, full), &mass) in self.residuals.iter().zip(probabilities) {
            let mut x = ticket.any.x;
            // The base keeps the size × buy interaction. In the residual
            // head that slot instead carries the public probability of the mark.
            x[11] = 2.0 * mass - 1.0;
            conditional.push((
                any.predict(seq, x, ticket.any.mean),
                full.predict(seq, x, ticket.full.mean),
            ));
        }
        Ok(Intervention {
            ticket,
            conditional,
            marginal: probabilities.to_vec(),
        })
    }

    pub fn terminate(
        &mut self,
        issued: Intervention,
        seq: u64,
        filled: &Q,
    ) -> Result<Marked, Error> {
        if issued.conditional.len() != self.residuals.len() {
            return Err(Error::Dimension);
        }
        if self.last_update.is_some_and(|s| s > seq) {
            return Err(Error::Chronology);
        }
        let full = *filled == issued.ticket.quantity;
        self.base.resolve(issued.ticket, seq, filled)?;
        self.last_update = Some(seq);
        Ok(Marked {
            terminal: seq,
            conditional: issued.conditional,
            any: !filled.is_zero(),
            full,
        })
    }

    pub fn settle(&mut self, ticket: Marked, seq: u64, row: usize) -> Result<(), Error> {
        if seq < ticket.terminal || self.last_update.is_some_and(|s| s > seq) {
            return Err(Error::Chronology);
        }
        if ticket.conditional.len() != self.residuals.len() {
            return Err(Error::Dimension);
        }
        let (any, full) = self.residuals.get_mut(row).ok_or(Error::Dimension)?;
        let (a, f) = ticket.conditional[row];
        any.observe(a, seq, f64::from(ticket.any))?;
        if ticket.any {
            full.observe(f, seq, f64::from(ticket.full))?;
        }
        self.last_update = Some(seq);
        Ok(())
    }

    pub fn parameters(&self) -> impl Iterator<Item = f64> + '_ {
        self.base.parameters().chain(
            self.residuals
                .iter()
                .flat_map(|(a, b)| a.parameters().chain(b.parameters())),
        )
    }
}

impl Intervention {
    /// Rows: settlement. Columns: no fill, partial, full. This coarse read is
    /// for learning and scoring only: it omits prices, timing and exact size.
    pub fn joint(&self) -> Vec<[f64; 3]> {
        self.conditional
            .iter()
            .zip(&self.marginal)
            .map(|((a, f), &p)| {
                [
                    p * (1.0 - a.mean),
                    p * a.mean * (1.0 - f.mean),
                    p * a.mean * f.mean,
                ]
            })
            .collect()
    }

    /// Matched ablation: same action, fast base and settlement probabilities,
    /// but no settlement-specific execution response.
    pub fn independent(&self) -> Vec<[f64; 3]> {
        let base = self.ticket.probabilities();
        self.marginal.iter().map(|&p| base.map(|x| p * x)).collect()
    }
}

/// Working-order exposures. The first known live state must be unfilled;
/// terminal-only history is not an issue. Changing an action censors it.
/// Private identifiers are used only as join keys, never as model features.
#[derive(Default)]
pub struct WorkingOrders {
    model: Execution,
    active: std::collections::BTreeMap<(String, String, String), Working>,
    observed: std::collections::BTreeSet<(String, String, String)>,
    pub censored: u64,
    pub unpaired: u64,
}
struct Working {
    listing: view::Key,
    action: Action,
    last_filled: Q,
    ticket: Exposure,
}
impl WorkingOrders {
    pub(crate) fn warm(model: Execution) -> Self {
        Self {
            model,
            ..Self::default()
        }
    }
    pub fn model(&self) -> &Execution {
        &self.model
    }
    pub fn open(&self) -> usize {
        self.active.len()
    }
    pub fn observe(&mut self, seq: u64, event: &view::Event) -> Result<(), Error> {
        let view::Event::OrderState {
            origin,
            account,
            order_id,
            listing,
            intent,
            limit,
            qty,
            filled,
            terminal,
            ..
        } = event
        else {
            return Ok(());
        };
        let key = (origin.clone(), account.clone(), order_id.clone());
        let claim = view::scoped_key(listing.id());
        if let Some(mut prior) = self.active.remove(&key) {
            let valid = prior.listing == claim
                && prior.action.intent == *intent
                && prior.action.limit == *limit
                && prior.action.quantity == *qty;
            if !valid
                || filled.as_ref().is_none_or(|q| {
                    q.sub(&prior.last_filled).is_negative() || qty.sub(q).is_negative()
                })
            {
                self.censored += 1;
                return Ok(());
            }
            let q = filled.as_ref().ok_or(Error::Dimension)?;
            if *terminal {
                if prior.ticket.any.at >= seq {
                    self.censored += 1;
                    return Ok(());
                }
                self.model.resolve(prior.ticket, seq, q)?;
            } else {
                prior.last_filled = q.clone();
                self.active.insert(key, prior);
            }
        } else if order_id.is_empty()
            || !self.observed.insert(key.clone())
            || *terminal
            || !filled.as_ref().is_some_and(Q::is_zero)
            || claim.1.is_empty()
        {
            self.unpaired += 1;
        } else {
            let action = Action {
                intent: *intent,
                limit: limit.clone(),
                quantity: qty.clone(),
                touch: None,
            };
            let ticket = self.model.issue(seq, &action)?;
            self.active.insert(
                key,
                Working {
                    listing: claim,
                    action,
                    last_filled: Q::zero(),
                    ticket,
                },
            );
        }
        Ok(())
    }
}
