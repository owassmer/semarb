//! Prospective settlement supervision from the same desk and payout law that govern execution.

use exact::description::Code;
use exact::name::Agreement;
use exact::num::{Mag, PosQ, Q};
use exact::opt::Opt;
use exact::terms::FixedUnder;
use latent::{Fit, IssuedPayout, LatentError, Payout, PayoutLesson, Refused};
use tape::record::Cut;

use crate::{Desk, Reached, Stopped};

/// The fixed quantity a forecast reads, in the unit an individual contract pays.
pub struct Target {
    pub listing: Agreement,
    pub under: FixedUnder,
    pub asset: Code,
}

impl Target {
    fn fixed(&self, desk: &Desk) -> Option<Q> {
        match desk
            .view()
            .payout_fix(&self.listing, &self.under, &self.asset)
        {
            Opt::None => None,
            Opt::Some { value } => Some(value),
        }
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
        if self.desk.view().listing(&target.listing).is_none() {
            return Err(IssueFault::NoListing);
        }
        if target.fixed(&self.desk).is_some() {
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
                let fixed = issued.target.fixed(&self.desk);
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
        let question = Payout {
            listing: target.listing.clone(),
            whole,
            branch: None,
        };
        self.issue(target, |desk| {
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
