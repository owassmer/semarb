//! Prospective payout forecast issuance and post-determination supervision.
//!
//! Enforces strict temporal causality: every forecast is issued strictly before the listing's
//! payout determination arrives on the tape, retains its pre-settlement prepared inputs, and is
//! scored/trained only once an authoritative `Event::Determination` fixes the payout.

use exact::name::Agreement;
use exact::num::{Mag, PosQ, Q};
use exact::schema::FixBasis;
use latent::{Fit, IssuedPayout, LatentError, Payout, PayoutLesson, Refused};

use crate::{Desk, DeskError};

/// A prospectively issued payout forecast and its subsequently observed settlement, if any.
pub struct Issued {
    pub listing: Agreement,
    pub issued_cut: Mag,
    pub forecast: IssuedPayout,
    pub resolution: Option<Resolution>,
}

/// Authoritative settlement observed after a forecast was issued.
pub struct Resolution {
    pub observed_cut: Mag,
    pub amount: Q,
    pub basis: Option<FixBasis>,
}

#[derive(Debug)]
pub enum IssueFault {
    NoListing,
    AlreadyFixed,
    Read(Refused),
}

pub struct Fitted {
    pub through: Mag,
    pub fit: Fit,
}

/// Prospective evaluator owning one [`Desk`] across the observation tape.
pub struct Prospective {
    desk: Desk,
    issued: Vec<Issued>,
}

impl Prospective {
    pub fn new(desk: Desk) -> Self {
        Self {
            desk,
            issued: Vec::new(),
        }
    }

    pub fn desk(&self) -> &Desk {
        &self.desk
    }

    pub fn desk_mut(&mut self) -> &mut Desk {
        &mut self.desk
    }

    pub fn issued(&self) -> &[Issued] {
        &self.issued
    }

    /// Issue a prospective payout forecast strictly before settlement for `listing`.
    pub fn issue_payout(&mut self, listing: Agreement, whole: PosQ) -> Result<usize, IssueFault> {
        if self.desk.view().listing(&listing).is_none() {
            return Err(IssueFault::NoListing);
        }
        if self.desk.view().payout_fix(&listing).is_some() {
            return Err(IssueFault::AlreadyFixed);
        }
        let question = Payout {
            listing: listing.clone(),
            whole,
            branch: None,
        };
        let forecast = self
            .desk
            .latent()
            .issue_payout(self.desk.state(), self.desk.view(), &question)
            .map_err(IssueFault::Read)?;
        let idx = self.issued.len();
        self.issued.push(Issued {
            listing,
            issued_cut: self.desk.cut(),
            forecast,
            resolution: None,
        });
        Ok(idx)
    }

    /// Advance one tape record and attach any newly arrived authoritative payout determinations.
    pub fn step_one(&mut self) -> Result<Option<u64>, DeskError> {
        let res = self.desk.step_one()?;
        if res.is_some() {
            let cut = self.desk.cut();
            for item in &mut self.issued {
                if item.resolution.is_none() {
                    if let Some(fix) = self.desk.view().payout_fix(&item.listing) {
                        if !fix.preliminary {
                            item.resolution = Some(Resolution {
                                observed_cut: cut.clone(),
                                amount: fix.value.clone(),
                                basis: fix.basis,
                            });
                        }
                    }
                }
            }
        }
        Ok(res)
    }

    /// Catch up the tape and attach all authoritative resolutions observed along the way.
    pub fn catch_up(&mut self) -> Result<u64, DeskError> {
        let mut n = 0u64;
        while self.step_one()?.is_some() {
            n += 1;
        }
        Ok(n)
    }

    /// Fit the payout head on all prospectively issued & subsequently resolved lessons.
    pub fn fit(&self, rate: f64) -> Result<Option<Fitted>, LatentError> {
        let mut through: Option<Mag> = None;
        let mut lessons = Vec::new();
        for item in &self.issued {
            if let Some(res) = &item.resolution {
                let newer = match &through {
                    None => true,
                    Some(prev) => prev.compare(&res.observed_cut) == exact::num::Cmp::Less,
                };
                if newer {
                    through = Some(res.observed_cut.clone());
                }
                lessons.push(PayoutLesson {
                    issued: &item.forecast,
                    amount: &res.amount,
                    basis: res.basis,
                });
            }
        }
        let Some(through) = through else {
            return Ok(None);
        };
        let fit = self.desk.latent().fit_payouts(&lessons, &through, rate)?;
        Ok(Some(Fitted { through, fit }))
    }
}
