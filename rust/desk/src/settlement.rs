//! Prospective payout forecast issuance and post-determination supervision.
//!
//! Enforces strict temporal causality:
//! - Every forecast is issued strictly before the listing's payout determination AND before its
//!   declared `close time` (preventing post-close lookahead).
//! - Each forecast records the model weights' `model_training_cut` (`<= issued_cut <
//!   observed_cut`) so models trained on future outcomes can never score retroactively.
//! - `fit()` installs the fitted head and consumes its lessons together. Outstanding forecasts
//!   retain their original law, cut and features, even if another listing resolves first.

use exact::name::Agreement;
use exact::num::{Cmp, Int, Mag, PosQ, Sign, Q};
use exact::schema::FixBasis;
use latent::{Fit, IssuedPayout, LatentError, Paid, Payout, PayoutLesson, Refused};
use view::ScheduledTradingClose;

use crate::{Desk, DeskError};

pub mod arm;
pub mod calibration;
pub mod continuation;
pub mod journal;
mod market;
pub mod observation;
pub mod reader;
pub mod response;
pub mod score;
pub mod support;
pub mod success;

/// A prospectively issued payout forecast and its subsequently observed settlement, if any.
pub struct Issued {
    pub listing: Agreement,
    pub issued_cut: Mag,
    pub model_training_cut: Mag,
    pub forecast: IssuedPayout,
    pub resolution: Option<Resolution>,
    pub consumed: bool,
}

/// Authoritative settlement observed after a forecast was issued.
pub struct Resolution {
    pub observed_cut: Mag,
    pub amount: Q,
    pub basis: Option<FixBasis>,
}

#[derive(Debug)]
pub enum IssueFault {
    NoLatent,
    NoListing,
    AlreadyFixed,
    AfterClose,
    ConflictingClose,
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

    /// Issue a prospective payout forecast strictly before settlement and declared close time.
    pub fn issue_payout(&mut self, listing: Agreement, whole: PosQ) -> Result<usize, IssueFault> {
        let Some(latent) = self.desk.latent() else {
            return Err(IssueFault::NoLatent);
        };
        let Some(state) = self.desk.state() else {
            return Err(IssueFault::NoLatent);
        };
        let Some(_resolved) = self.desk.view().listing(&listing) else {
            return Err(IssueFault::NoListing);
        };
        if self.desk.view().payout_fix(&listing).is_some() {
            return Err(IssueFault::AlreadyFixed);
        }
        // Reject post-close or conflicting-close issuance via canonical scheduled trading close.
        match self.desk.view().scheduled_trading_close(&listing) {
            ScheduledTradingClose::Declared(value) => {
                if let Some(last_stamp) = self.desk.view().last_stamp() {
                    let now_wall = Int::of(Sign::Pos, Mag::from_u64(last_stamp.wall_ns));
                    if !matches!(now_wall.compare(value.ticks_ns()), Cmp::Less) {
                        return Err(IssueFault::AfterClose);
                    }
                }
            }
            ScheduledTradingClose::Conflicting(_) => return Err(IssueFault::ConflictingClose),
            ScheduledTradingClose::Absent => {}
        }
        let question = Payout {
            listing: listing.clone(),
            whole,
            branch: None,
        };
        let forecast = latent
            .issue_payout(state, self.desk.view(), &question)
            .map_err(IssueFault::Read)?;
        let model_training_cut = match latent.fitted_through() {
            Some(c) => c.clone(),
            None => Mag::zero(),
        };
        let idx = self.issued.len();
        self.issued.push(Issued {
            listing,
            issued_cut: self.desk.cut(),
            model_training_cut,
            forecast,
            resolution: None,
            consumed: false,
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
                        if !fix.preliminary
                            && !fix.disputed
                            && matches!(item.issued_cut.compare(&cut), Cmp::Less)
                            && matches!(item.model_training_cut.compare(&cut), Cmp::Less)
                        {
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

    /// Fit the payout head idempotently on all newly resolved, strictly causal, in-range lessons.
    pub fn fit(&mut self, rate: f64) -> Result<Option<Fitted>, LatentError> {
        let Some(latent) = self.desk.latent() else {
            return Ok(None);
        };
        let mut through: Option<Mag> = None;
        let mut eligible_indices: Vec<usize> = Vec::new();
        for (idx, item) in self.issued.iter().enumerate() {
            if item.consumed {
                continue;
            }
            if let Some(res) = &item.resolution {
                if Paid::of(&res.amount, &item.forecast.reading.question.whole).is_none() {
                    continue;
                }
                let newer = match &through {
                    None => true,
                    Some(prev) => prev.compare(&res.observed_cut) == Cmp::Less,
                };
                if newer {
                    through = Some(res.observed_cut.clone());
                }
                eligible_indices.push(idx);
            }
        }
        let Some(through) = through else {
            return Ok(None);
        };
        let lessons: Vec<PayoutLesson<'_>> = eligible_indices
            .iter()
            .map(|&idx| {
                let item = &self.issued[idx];
                let res = item.resolution.as_ref().expect("eligible has resolution");
                PayoutLesson {
                    issued: &item.forecast,
                    amount: &res.amount,
                    basis: res.basis,
                }
            })
            .collect();
        let fit = latent.fit_payouts(&lessons, &through, rate)?;
        // fit_payouts checks encoder identity. The recurrent state therefore remains valid;
        // no state replay is needed to publish this head. No lesson is consumed on failure.
        let (current, _) = self.desk.latent.as_mut().expect("latent checked above");
        *current = fit.model.clone();
        for idx in eligible_indices {
            self.issued[idx].consumed = true;
        }
        Ok(Some(Fitted { through, fit }))
    }
}
