//! Cold-start assumptions for execution, separate from custody and the
//! sequential evidence against each source. Inputs to these models are
//! measurements available before the evaluated order. The intervals are
//! model sensitivity bands, not frequentist coverage guarantees.
use super::sleeve::u64_to_f64;

// classified(estimated_band): inherited six-trial launch distribution
const STRENGTH: f64 = 6.0;
// classified(estimated_band): launch sensitivity in posterior standard deviations
const WIDTH: f64 = 1.5;
// classified(estimated_band): whole displayed IOC at the observed arrival
pub(super) const IOC: f64 = 0.72;
// classified(estimated_band): fraction retained by a program-eligible resting order at short horizons
pub(super) const RETENTION: f64 = 0.55;

/// Horizon-decayed cold-start retention center for unobserved reward octaves.
/// Resting orders face continuous-time cancel/dilution hazard, so unobserved multi-hour or
/// multi-day horizons cannot assume the same retention as a 1-second window.
pub(super) fn retention_prior(hours: f64) -> f64 {
    if !hours.is_finite() || hours < 0.0 {
        return 0.0;
    }
    RETENTION * (-hours).exp()
}

#[derive(Clone, Copy, Default)]
pub(super) struct Trials {
    pub n: f64,
    pub hits: f64,
}

impl Trials {
    pub fn counts(trials: u64, hits: u64) -> Self {
        Self {
            n: u64_to_f64(trials),
            hits: u64_to_f64(hits),
        }
    }

    pub fn include(&mut self, other: Self) {
        self.hits += other.hits;
        self.n += other.n;
    }

    fn mean(self, center: f64) -> f64 {
        (center + (self.hits - center * self.n) / (self.n + STRENGTH)).clamp(0.0, 1.0)
    }

    /// Estimate the shrinkage target from sibling strata. Remove the
    /// local sample first so no contact becomes its own prior evidence.
    pub fn siblings(self, local: Self, initial: f64) -> f64 {
        let n = (self.n - local.n).max(0.0);
        let hits = (self.hits - local.hits).clamp(0.0, n);
        Self { n, hits }.mean(initial)
    }

    /// Lower sensitivity in log-odds coordinates for sparse passive fills.
    /// An observed queue has a continuous response even in the thin tail.
    pub fn contact_floor(self, center: f64) -> f64 {
        let p = self.mean(center);
        let shift = (WIDTH / (self.n + STRENGTH).sqrt()).exp();
        p / (p + (1.0 - p) * shift)
    }

    pub fn band(self, center: f64) -> (f64, f64) {
        let mean = self.mean(center);
        let deviation = (mean * (1.0 - mean) / (self.n + STRENGTH + 1.0)).sqrt();
        let half = WIDTH * deviation;
        ((mean - half).max(0.0), (mean + half).min(1.0))
    }
}

/// Gamma–Poisson probability of at least one depleting print. Express
/// exposure as a fraction of the observed span. The prior has one
/// event-equivalent at the sample rate. Under exponential print marks the
/// chance that one print can clear the queue is exp(-required / mean_size).
/// Ignoring fills across multiple smaller trades makes this a conservative
/// launch model. Neither the mark law nor its uncertainty constrains Γ.
pub(super) fn print_probability(prints: u64, volume: f64, required: f64, span: f64) -> f64 {
    let n = u64_to_f64(prints);
    if n == 0.0 || volume <= 0.0 || !volume.is_finite() || span <= 0.0 {
        return 0.0;
    }
    let shape = n + 1.0;
    let weight = (-required * n / volume).exp();
    let relative_rate = n / shape;
    -(-shape * (span * relative_rate * weight).ln_1p()).exp_m1()
}

/// Upper probability of contact over this exposure. A Gamma prior with
/// one event-equivalent has a cold upper intensity equal to the launch
/// intensity. An observed event immediately widens to include the rate
/// measured on the actual exposure, even for a very thin prior.
pub(super) fn adverse_contact(tail: bool, hours: f64, windows: u64, contacts: u64) -> f64 {
    // classified(estimated_band): launch adverse-contact intensity per hour for guarded quotes
    let hourly = if tail { 0.01 } else { 0.05 };
    let exposure = u64_to_f64(windows) * hours;
    let events = u64_to_f64(contacts);
    let shape = 1.0 + events;
    let mut rate = (shape + WIDTH * shape.sqrt()) / (exposure + (1.0 + WIDTH) / hourly);
    if events > 0.0 && exposure > 0.0 {
        rate = rate.max((events + WIDTH * events.sqrt()) / exposure);
    }
    -(-rate * hours).exp_m1()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn passive_contact_responds_to_size_time_flow_and_first_label() {
        let small = print_probability(3, 90.0, 10.0, 0.1);
        assert!(small > 0.0 && small < 1.0);
        assert!(print_probability(3, 90.0, 20.0, 0.1) < small);
        assert!(print_probability(3, 90.0, 10.0, 0.2) > small);
        assert!(print_probability(3, 120.0, 10.0, 0.1) > small);
        assert_eq!(print_probability(3, 90.0, 10.0, 0.0), 0.0);
        let cold = Trials::default().contact_floor(small);
        assert!(cold > 0.0 && cold < small);
        assert!(Trials::counts(1, 1).contact_floor(small) > cold);
        assert!(Trials::counts(1, 0).contact_floor(small) < cold);
    }

    #[test]
    fn continuous_launch_first_contact_and_exposure() {
        let base = Trials::default().band(IOC);
        assert!(base.0 > 0.0 && base.1 <= 1.0);
        assert!(Trials::counts(1, 0).band(IOC).0 < base.0);
        assert!(Trials::counts(1, 1).band(IOC).0 > base.0);
        let first = Trials::counts(1, 1);
        assert_eq!(first.siblings(first, IOC), IOC);
        let hour = adverse_contact(true, 1.0, 0, 0);
        let second = adverse_contact(true, 1.0 / 3600.0, 0, 0);
        assert!(second > 0.0 && second < hour);
        assert!(adverse_contact(true, 1.0, 1, 0) < hour);
        assert!(adverse_contact(true, 1.0, 1, 1) > 0.8);
    }
}
