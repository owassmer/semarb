//! Prospective settlement supervision from the same desk and payout law that govern execution.

use std::collections::BTreeMap;

use exact::history::FixBasis;
use exact::num::{Mag, PosQ, Q};
use exact::opt::Opt;
use intake::forecast::Forecast;
pub use intake::forecast::Target;
use latent::{Fit, IssuedPayout, LatentError, Paid, Payout, PayoutLesson, Refused};
use tape::record::{Cut, Digest, Seq, Stamp};
use tape::source::Source;

use crate::{Desk, Reached, Stopped};

fn fixed(target: &Target, desk: &Desk) -> Option<Q> {
    match desk.view().payout_fix_named(&target.listing, &target.under, &target.asset) {
        Opt::None => None,
        Opt::Some { value } => Some(value),
    }
}

/// A previously issued forecast as it stood when the desk could act on it.
pub struct Issued<Forecast> {
    pub target: Target,
    pub issued: Cut,
    pub forecast: Forecast,
    pub resolution: Option<Resolution>,
}

pub struct Resolution {
    pub observed: Cut,
    pub amount: Q,
}

/// Which issued reads changed their settlement assessment at this cut. A contradiction from
/// a later authority can take a resolution away, so a score is a projection of this state.
pub struct Revisions {
    pub reached: Reached,
    pub changed: Vec<usize>,
}

#[derive(Debug)]
pub enum IssueFault<ReadError> {
    Prefix,
    NoListing,
    Fixed,
    Read(ReadError),
}

pub struct Fitted {
    pub through: Cut,
    pub fit: Fit,
}

/// An evaluator owns one desk for the entire observation. Its marks therefore authenticate
/// both issuance and supervision against one tape, including across writer restarts.
pub struct Prospective<Forecast> {
    desk: Desk,
    issued: Vec<Issued<Forecast>>,
}

impl<Forecast> Prospective<Forecast> {
    pub fn new(desk: Desk) -> Self {
        Self {
            desk,
            issued: Vec::new(),
        }
    }

    pub fn desk(&self) -> &Desk {
        &self.desk
    }

    pub fn issued(&self) -> &[Issued<Forecast>] {
        &self.issued
    }

    /// Issue from the current state, before its authoritative outcome is available.
    pub fn issue<E>(
        &mut self,
        target: Target,
        read: impl FnOnce(&Desk) -> Result<Forecast, E>,
    ) -> Result<usize, IssueFault<E>> {
        let prefix = self.desk.cut().ok_or(IssueFault::Prefix)?;
        if self.desk.view().listing_named(&target.listing).is_none() {
            return Err(IssueFault::NoListing);
        }
        if fixed(&target, &self.desk).is_some() {
            return Err(IssueFault::Fixed);
        }
        let place = self.issued.len();
        self.issued.push(Issued {
            issued: prefix,
            forecast: read(&self.desk).map_err(IssueFault::Read)?,
            target,
            resolution: None,
        });
        Ok(place)
    }

    pub fn next_mark(&mut self) -> Result<Revisions, Stopped> {
        let reached = self.desk.next_mark()?;
        let mut changed = Vec::new();
        if let Reached::Mark { cut, .. } = reached {
            for (place, issued) in self.issued.iter_mut().enumerate() {
                let fixed = fixed(&issued.target, &self.desk);
                if fixed.as_ref() == issued.resolution.as_ref().map(|known| &known.amount) {
                    continue;
                }
                issued.resolution = fixed.map(|amount| Resolution {
                    observed: cut,
                    amount,
                });
                changed.push(place);
            }
        }
        Ok(Revisions { reached, changed })
    }
}

impl Prospective<IssuedPayout> {
    pub fn payout(&mut self, target: Target, whole: PosQ) -> Result<usize, IssueFault<Refused>> {
        let listing = self.desk.view().listing_named(&target.listing).ok_or(IssueFault::NoListing)?;
        self.issue(target, move |desk| {
            let question = Payout { listing: listing.agreement, whole, branch: None };
            desk.latent()
                .issue_payout(desk.state(), desk.view(), &question)
        })
    }

    pub fn fit(&self, rate: f64) -> Result<Option<Fitted>, LatentError> {
        let mut through: Option<Cut> = None;
        let mut lessons = Vec::new();
        for issued in &self.issued {
            if let Some(outcome) = &issued.resolution {
                if through.is_none_or(|prior| prior.next < outcome.observed.next) {
                    through = Some(outcome.observed);
                }
                lessons.push(PayoutLesson {
                    issued: &issued.forecast,
                    amount: &outcome.amount,
                    basis: None,
                });
            }
        }
        let Some(through) = through else {
            return Ok(None);
        };
        let fit = self
            .desk
            .latent()
            .fit_payouts(&lessons, &Mag::from_u64(through.next.0), rate)?;
        Ok(Some(Fitted { through, fit }))
    }
}

struct Mark {
    digest: Digest,
    written: Stamp,
}

/// Evidence of a frozen forecast and the first durable mark that covers it.
pub struct Published {
    pub forecast: Forecast,
    pub record: Seq,
    pub covered: Cut,
    pub eligible: bool,
}

/// Inspect one settlement target from the beginning of its tape, including any past fix which
/// an authority subsequently withdrew. Both the desk's input cut and the later receipt must be
/// authenticated, and the receipt must have a mark of its own strictly before the first fix.
pub struct History {
    target: Target,
    marks: BTreeMap<Seq, Mark>,
    first_listing: Option<Seq>,
    first_fix: Option<Mark>,
    last: Option<Cut>,
    pub resolution: Option<Resolution>,
    pub published: Vec<Published>,
}

impl History {
    pub fn new(target: Target) -> Self {
        Self {
            target,
            marks: BTreeMap::new(),
            first_listing: None,
            first_fix: None,
            last: None,
            resolution: None,
            published: Vec::new(),
        }
    }

    pub fn next(&mut self, desk: &mut Desk) -> Result<Reached, Stopped> {
        // An observer must consume its desk from the beginning without skipping marks.
        assert_eq!(desk.cut().filter(|cut| cut.next.0 > 0), self.last);
        let reached = desk.next_mark()?;
        let Reached::Mark { cut, written } = reached else { return Ok(reached) };
        self.last = Some(cut);
        self.marks.insert(cut.next, Mark { digest: cut.digest, written });
        if self.first_listing.is_none() && desk.view().listing_named(&self.target.listing).is_some() {
            self.first_listing = Some(cut.next);
        }
        let amount = fixed(&self.target, desk);
        if amount.is_some() && self.first_fix.is_none() {
            self.first_fix = Some(Mark { digest: cut.digest, written });
        }
        if amount.as_ref() != self.resolution.as_ref().map(|known| &known.amount) {
            self.resolution = amount.map(|amount| Resolution { observed: cut, amount });
        }
        for (record, forecast) in desk.take_forecasts() {
            if forecast.target == self.target {
                let eligible = self.eligible(&forecast, record, written);
                self.published.push(Published { forecast: *forecast, record, covered: cut, eligible });
            }
        }
        Ok(reached)
    }

    fn mark(&self, cut: Cut) -> Option<&Mark> {
        self.marks.get(&cut.next).filter(|mark| mark.digest == cut.digest)
    }

    fn eligible(&self, forecast: &Forecast, record: Seq, written: Stamp) -> bool {
        self.first_fix.is_none()
            && self.first_listing.is_some_and(|listed| listed <= forecast.issued.next)
            && forecast.issued.next <= record
            && self.mark(forecast.issued).is_some()
            && forecast.fitted.is_none_or(|cut| self.mark(cut).is_some())
            && written.wall_ns < forecast.through_wall_ns
    }

    /// Prepare the actual current desk read for submission. Marking still decides eligibility.
    pub fn prepare(
        &self,
        desk: &Desk,
        whole: PosQ,
        through_wall_ns: u64,
        source: Source,
    ) -> Result<Forecast, String> {
        let issued = self.last.filter(|cut| Some(*cut) == desk.cut()).ok_or("no observed mark")?;
        let mark = self.mark(issued).expect("the last mark is in the history");
        if self.first_fix.is_some() { return Err("the authority already fixed this payout".into()) }
        if through_wall_ns <= mark.written.wall_ns { return Err("the horizon has already ended".into()) }
        let listing = desk.view().listing_named(&self.target.listing).ok_or("the venue owes a listing declaration")?;
        let question = Payout { listing: listing.agreement, whole: whole.clone(), branch: None };
        let read = desk.latent().payout(desk.state(), desk.view(), &question).map_err(|err| err.to_string())?;
        let fitted = read.evidence.fitted_through.as_ref().map(|ordinal| {
            let next = Seq(ordinal.limb_at(0));
            let mark = self.marks.get(&next).filter(|_| ordinal.limb_len() <= 1).ok_or("the model's fitted cut is not marked on this tape")?;
            Ok::<_, &str>(Cut { next, digest: mark.digest })
        }).transpose()?;
        let bases = [FixBasis::Nominal, FixBasis::Fallback, FixBasis::Review];
        let paid = [Paid::Nothing, Paid::Part, Paid::Whole];
        let law = std::array::from_fn(|i| read.answer.p(bases[i / paid.len()], paid[i % paid.len()]).clone());
        Ok(Forecast { source, issued, fitted, weights: Digest(read.evidence.weights), target: self.target.clone(), through_wall_ns, whole, law })
    }

    /// Exact multiclass Brier loss of the frozen grade law against the usable payout. When the
    /// authority leaves its basis unstated, sum over the basis before scoring the grade.
    pub fn brier(&self, published: &Published) -> Option<Q> {
        let resolution = self.resolution.as_ref()?;
        let fix = self.first_fix.as_ref()?;
        if !published.eligible || fix.written.wall_ns > published.forecast.through_wall_ns {
            return None;
        }
        let written = self.mark(resolution.observed)?.written;
        if written.wall_ns > published.forecast.through_wall_ns { return None }
        let grade = Paid::of(&resolution.amount, &published.forecast.whole)?;
        let law = &published.forecast.law;
        let mut loss = Q::zero();
        for (i, part) in [Paid::Nothing, Paid::Part, Paid::Whole].into_iter().enumerate() {
            let probability = law[i].add(&law[3 + i]).add(&law[6 + i]);
            let residual = probability.sub(&Q::from_u64(u64::from(grade == part)));
            loss = loss.add(&residual.mul(&residual));
        }
        Some(loss)
    }
}
