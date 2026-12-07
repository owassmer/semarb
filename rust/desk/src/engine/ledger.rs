//! Exact rational multi-venue account ledger and decimal string ↔ `exact::num::Q` codec.
//!
//! Realizes exact cash conservation, worst-prefix encumbrance tracking, open-lot worst-case floor,
//! and live balance reconciliation with ZERO floating-point rounding.

use std::collections::BTreeMap;

use exact::funding::{
    check_prefix_funded, fee_and_worst_prefix, unit_outlay, FeeSchedule, FundingStep,
    PrefixFundingVerdict, Side,
};
use exact::num::{Cmp, Mag, PosMag, Sign, Q};

/// Parse a signed or unsigned decimal string (`"155.4499"`, `"-0.50"`, `"20"`, `"10.37"`) into an
/// exact `exact::num::Q` without floating-point intermediaries.
pub fn parse_decimal_q(raw: &str) -> Result<Q, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty decimal string".to_owned());
    }
    let (sign, rest) = if let Some(stripped) = s.strip_prefix('-') {
        (Sign::Neg, stripped)
    } else if let Some(stripped) = s.strip_prefix('+') {
        (Sign::NonNeg, stripped)
    } else {
        (Sign::NonNeg, s)
    };
    if rest.is_empty() {
        return Err(format!("invalid decimal {raw:?}"));
    }

    // Also accept rational form `a/b` directly.
    if let Some((num_s, den_s)) = rest.split_once('/') {
        let num = parse_u128_digits(num_s)?;
        let den = parse_u128_digits(den_s)?;
        let pos_den = PosMag::from_mag(mag_from_u128(den))
            .ok_or_else(|| format!("zero denominator in {raw:?}"))?;
        return Ok(Q::from_ratio(sign, mag_from_u128(num), pos_den));
    }

    let (int_part, frac_part) = match rest.split_once('.') {
        Some((i, f)) => (i, f),
        None => (rest, ""),
    };
    if int_part.is_empty() && frac_part.is_empty() {
        return Err(format!("invalid decimal {raw:?}"));
    }
    let mut digits = String::with_capacity(int_part.len() + frac_part.len());
    for ch in int_part.chars().chain(frac_part.chars()) {
        if !ch.is_ascii_digit() {
            return Err(format!("non-digit {ch:?} in decimal {raw:?}"));
        }
        digits.push(ch);
    }
    let mut numer = Mag::zero();
    let ten = Mag::from_u64(10);
    for b in digits.bytes() {
        let d = u64::from(b - b'0');
        numer = numer.mul(&ten).add(&Mag::from_u64(d));
    }
    let mut denom = Mag::one();
    for _ in 0..frac_part.len() {
        denom = denom.mul(&ten);
    }
    let pos_den = PosMag::from_mag(denom).ok_or_else(|| "internal non-positive denom".to_owned())?;
    Ok(Q::from_ratio(sign, numer, pos_den))
}

fn parse_u128_digits(s: &str) -> Result<u128, String> {
    let t = s.trim();
    if t.is_empty() {
        return Err("empty integer".to_owned());
    }
    t.parse::<u128>()
        .map_err(|err| format!("invalid integer {t:?}: {err}"))
}

pub fn mag_from_u128(v: u128) -> Mag {
    let lo_bytes = v.to_le_bytes();
    let lo = u64::from_le_bytes([
        lo_bytes[0],
        lo_bytes[1],
        lo_bytes[2],
        lo_bytes[3],
        lo_bytes[4],
        lo_bytes[5],
        lo_bytes[6],
        lo_bytes[7],
    ]);
    let hi = u64::from_le_bytes([
        lo_bytes[8],
        lo_bytes[9],
        lo_bytes[10],
        lo_bytes[11],
        lo_bytes[12],
        lo_bytes[13],
        lo_bytes[14],
        lo_bytes[15],
    ]);
    if hi == 0 {
        Mag::from_u64(lo)
    } else {
        let shift = Mag::from_u64(1u64 << 32).mul(&Mag::from_u64(1u64 << 32));
        Mag::from_u64(hi).mul(&shift).add(&Mag::from_u64(lo))
    }
}

/// Format `exact::num::Q` to a fixed decimal string with `places` fractional digits (exact
/// truncation toward zero after exact `10^places` scaling; returns `Err` if non-terminating when
/// `require_exact` is true).
pub fn format_decimal_q(q: &Q, places: usize, require_exact: bool) -> Result<String, String> {
    let mut scale = Mag::one();
    let ten = Mag::from_u64(10);
    for _ in 0..places {
        scale = scale.mul(&ten);
    }
    let scaled_q = q.abs().mul(&Q::from_ratio(
        Sign::NonNeg,
        scale.clone(),
        PosMag::one(),
    ));
    let decomp = scaled_q.floor_decomp();
    if require_exact && !decomp.rem.is_zero() {
        return Err(format!(
            "rational is not representable with exact {places} decimal places"
        ));
    }
    let scaled_digits = mag_to_decimal_string(&decomp.floor.mag);
    let prefix = if q.is_negative() && !decomp.floor.mag.is_zero() {
        "-"
    } else {
        ""
    };
    if places == 0 {
        return Ok(format!("{prefix}{scaled_digits}"));
    }
    let padded = if scaled_digits.len() <= places {
        let zeros = "0".repeat(places + 1 - scaled_digits.len());
        format!("{zeros}{scaled_digits}")
    } else {
        scaled_digits
    };
    let split = padded.len() - places;
    Ok(format!("{prefix}{}.{}", &padded[..split], &padded[split..]))
}

/// Total fixed-decimal formatting of `exact::num::Q` (truncated toward zero at `places` digits).
pub fn format_decimal_q_lossy(q: &Q, places: usize) -> String {
    let mut scale = Mag::one();
    let ten = Mag::from_u64(10);
    for _ in 0..places {
        scale = scale.mul(&ten);
    }
    let scaled_q = q.abs().mul(&Q::from_ratio(
        Sign::NonNeg,
        scale,
        PosMag::one(),
    ));
    let decomp = scaled_q.floor_decomp();
    let scaled_digits = mag_to_decimal_string(&decomp.floor.mag);
    let prefix = if q.is_negative() && !decomp.floor.mag.is_zero() {
        "-"
    } else {
        ""
    };
    if places == 0 {
        return format!("{prefix}{scaled_digits}");
    }
    let padded = if scaled_digits.len() <= places {
        let zeros = "0".repeat(places + 1 - scaled_digits.len());
        format!("{zeros}{scaled_digits}")
    } else {
        scaled_digits
    };
    let split = padded.len() - places;
    format!("{prefix}{}.{}", &padded[..split], &padded[split..])
}

fn mag_to_decimal_string(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = Mag::from_u64(10);
    let mut cur = m.clone();
    let mut rev_digits: Vec<u8> = Vec::new();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let rem_u64 = dr.rem.limb_at(0);
        let digit = u8::try_from(rem_u64).expect("remainder mod 10 fits u8");
        rev_digits.push(b'0' + digit);
        cur = dr.quot;
    }
    rev_digits.reverse();
    match String::from_utf8(rev_digits) {
        Ok(s) => s,
        Err(_) => "0".to_owned(),
    }
}

/// Convert `exact::num::Q` to a decimal string trimmed of trailing fractional zeros (for PMUS API).
pub fn format_decimal_q_trimmed(q: &Q, max_places: usize) -> Result<String, String> {
    let raw = format_decimal_q(q, max_places, false)?;
    if raw.contains('.') {
        let trimmed = raw.trim_end_matches('0').trim_end_matches('.');
        Ok(if trimmed.is_empty() {
            "0".to_owned()
        } else {
            trimmed.to_owned()
        })
    } else {
        Ok(raw)
    }
}

/// Approximate `exact::num::Q` as `f64` strictly for read-only logging / telemetry (NEVER used in
/// funding, fees, authority, or cash conservation!).
pub fn q_to_f64_telemetry(q: &Q) -> f64 {
    let s = format_decimal_q_lossy(q, 8);
    s.parse::<f64>().expect("formatted decimal parses as f64")
}

/// Lifecycle state of an encumbered position lot on the ledger.
#[derive(Clone, PartialEq, Eq)]
pub enum LotStatus {
    /// Order committed/working on venue; fill not yet confirmed by venue evidence.
    Working,
    /// Venue-confirmed execution of `filled_qty` contracts (`0 < filled_qty <= qty`).
    Filled { filled_qty: Q },
}

/// One open or working position lot tracked at exact rational cost & fee basis.
#[derive(Clone, PartialEq, Eq)]
pub struct PositionLot {
    pub lot_id: String,
    pub account_key: String,
    pub instrument_id: String,
    pub settlement_group_id: String,
    pub side: Side,
    pub qty: Q,
    pub fill_price: Q,
    pub fee_paid: Q,
    pub reserved_outlay: Q,
    pub status: LotStatus,
    /// Quantity committed by currently in-flight hedge orders referencing this lot.
    pub pending_hedge_qty: Q,
    /// Quantity confirmed filled by terminal/executed hedge orders referencing this lot.
    pub filled_hedge_qty: Q,
    /// If this lot is itself a hedge of an earlier filled lot, records that parent `lot_id`.
    pub parent_hedged_lot_id: Option<String>,
}

/// One reconciled venue/shard account state in exact `exact::num::Q`.
#[derive(Clone)]
pub struct AccountState {
    pub account_key: String,
    pub initial_cash: Q,
    pub free_cash: Q,
    pub encumbered_cash: Q,
    pub realized_pnl: Q,
    pub total_fees_paid: Q,
    pub buy_only: bool,
}

impl AccountState {
    pub fn new(account_key: impl Into<String>, initial_cash: Q, buy_only: bool) -> Self {
        Self {
            account_key: account_key.into(),
            initial_cash: initial_cash.clone(),
            free_cash: initial_cash,
            encumbered_cash: Q::zero(),
            realized_pnl: Q::zero(),
            total_fees_paid: Q::zero(),
            buy_only,
        }
    }

    /// Exact cash conservation check:
    /// `free_cash + encumbered_cash == initial_cash + realized_pnl - total_fees_paid`
    /// (with realized_pnl already net of fees, `free_cash + encumbered_cash == initial_cash + realized_pnl`).
    pub fn conservation_residual(&self) -> Q {
        let lhs = self.free_cash.add(&self.encumbered_cash);
        let rhs = self.initial_cash.add(&self.realized_pnl);
        lhs.sub(&rhs)
    }
}

/// Unified exact multi-venue bankroll ledger.
#[derive(Clone, Default)]
pub struct DeskLedger {
    pub accounts: BTreeMap<String, AccountState>,
    pub open_lots: Vec<PositionLot>,
    pub settled_count: u64,
    pub filled_count: u64,
}

impl DeskLedger {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_account(&mut self, account: AccountState) {
        self.accounts.insert(account.account_key.clone(), account);
    }

    pub fn free_cash(&self, account_key: &str) -> Option<&Q> {
        self.accounts.get(account_key).map(|a| &a.free_cash)
    }

    pub fn total_free_cash(&self) -> Q {
        let mut acc = Q::zero();
        for a in self.accounts.values() {
            acc = acc.add(&a.free_cash);
        }
        acc
    }

    pub fn total_realized_pnl(&self) -> Q {
        let mut acc = Q::zero();
        for a in self.accounts.values() {
            acc = acc.add(&a.realized_pnl);
        }
        acc
    }

    pub fn total_fees_paid(&self) -> Q {
        let mut acc = Q::zero();
        for a in self.accounts.values() {
            acc = acc.add(&a.total_fees_paid);
        }
        acc
    }

    /// Full-denominator worst-case floor across all open lots (`realized_pnl - sum(open_lot_outlays)`).
    pub fn full_denominator_floor(&self) -> Q {
        let mut open_risk = Q::zero();
        for lot in &self.open_lots {
            open_risk = open_risk.add(&lot.reserved_outlay);
        }
        self.total_realized_pnl().sub(&open_risk)
    }

    /// Verify exact zero cash-conservation drift across EVERY account.
    pub fn verify_conservation(&self) -> Result<(), String> {
        for (k, a) in &self.accounts {
            let resid = a.conservation_residual();
            if !resid.is_zero() {
                return Err(format!(
                    "cash conservation drift on {k}: residual={}",
                    format_decimal_q_lossy(&resid, 8)
                ));
            }
        }
        Ok(())
    }

    /// Reserve worst-prefix cash for an order via `exact::funding::check_prefix_funded`.
    /// Note: does NOT increment `filled_count` (fills are counted ONLY on confirmed venue fills!).
    #[allow(clippy::too_many_arguments)]
    pub fn reserve_order(
        &mut self,
        lot_id: String,
        account_key: &str,
        instrument_id: String,
        settlement_group_id: String,
        side: Side,
        limit_price: Q,
        qty: Q,
        schedule: FeeSchedule,
        parent_hedged_lot_id: Option<String>,
    ) -> Result<Q, String> {
        let Some(acct) = self.accounts.get_mut(account_key) else {
            return Err(format!("unknown ledger account {account_key:?}"));
        };
        let step = FundingStep {
            buy_only_venue: acct.buy_only,
            side,
            limit_price: limit_price.clone(),
            qty: qty.clone(),
            schedule: schedule.clone(),
        };
        match check_prefix_funded(&acct.free_cash, &step) {
            PrefixFundingVerdict::Funded {
                next_free_cash,
                act_worst_loss,
                expected_fee,
                ..
            } => {
                acct.free_cash = next_free_cash;
                acct.encumbered_cash = acct.encumbered_cash.add(&act_worst_loss);
                self.open_lots.push(PositionLot {
                    lot_id,
                    account_key: account_key.to_owned(),
                    instrument_id,
                    settlement_group_id,
                    side,
                    qty,
                    fill_price: limit_price,
                    fee_paid: expected_fee,
                    reserved_outlay: act_worst_loss.clone(),
                    status: LotStatus::Working,
                    pending_hedge_qty: Q::zero(),
                    filled_hedge_qty: Q::zero(),
                    parent_hedged_lot_id,
                });
                Ok(act_worst_loss)
            }
            PrefixFundingVerdict::RefusedBuyOnlyVenue => {
                Err(format!("{account_key} refuses SELL (buy-only venue)"))
            }
            PrefixFundingVerdict::RefusedInvalidPrice => {
                Err("limit price outside (0, 1)".to_owned())
            }
            PrefixFundingVerdict::RefusedNonPositiveQty => {
                Err("quantity must be strictly positive".to_owned())
            }
            PrefixFundingVerdict::RefusedPrefixCashDeficit { shortfall } => Err(format!(
                "prefix cash deficit on {account_key}: shortfall=${}",
                format_decimal_q_lossy(&shortfall, 6)
            )),
        }
    }

    /// Look up an open/working lot by its `lot_id`.
    pub fn get_lot(&self, lot_id: &str) -> Option<&PositionLot> {
        self.open_lots.iter().find(|l| l.lot_id == lot_id)
    }

    /// Record venue-confirmed filled quantity on a reserved lot (required before any paired hedge
    /// may invoke `CertifiedHedgeOfOpenLot` against this lot!).
    pub fn mark_lot_filled(&mut self, lot_id: &str, filled_qty: Q) -> Result<(), String> {
        if !filled_qty.is_positive() {
            return Err("mark_lot_filled requires strictly positive filled_qty".to_owned());
        }
        let Some(lot) = self.open_lots.iter_mut().find(|l| l.lot_id == lot_id) else {
            return Err(format!("lot {lot_id:?} not found"));
        };
        if matches!(filled_qty.compare(&lot.qty), Cmp::Greater) {
            return Err(format!(
                "filled_qty exceeds reserved lot qty on {lot_id:?}"
            ));
        }
        let was_working = matches!(lot.status, LotStatus::Working);
        lot.status = LotStatus::Filled { filled_qty };
        if was_working {
            self.filled_count += 1;
        }
        Ok(())
    }

    /// Record in-flight pending hedge commitment against an already-filled lot.
    /// Separated strictly from `filled_hedge_qty` so a terminal zero-fill IOC hedge frees capacity
    /// cleanly for a replacement hedge!
    pub fn record_lot_pending_hedge(&mut self, lot_id: &str, hedge_qty: &Q) -> Result<(), String> {
        let Some(lot) = self.open_lots.iter_mut().find(|l| l.lot_id == lot_id) else {
            return Err(format!("lot {lot_id:?} not found"));
        };
        let filled_qty = match &lot.status {
            LotStatus::Filled { filled_qty } => filled_qty,
            LotStatus::Working => {
                return Err(format!("cannot hedge unfilled Working lot {lot_id:?}"));
            }
        };
        let next_total = lot
            .filled_hedge_qty
            .add(&lot.pending_hedge_qty)
            .add(hedge_qty);
        if matches!(next_total.compare(filled_qty), Cmp::Greater) {
            return Err(format!(
                "hedge_qty exceeds unhedged filled qty on {lot_id:?}"
            ));
        }
        lot.pending_hedge_qty = lot.pending_hedge_qty.add(hedge_qty);
        Ok(())
    }

    /// Finalize a terminal hedge lot against its venue-confirmed `confirmed_filled_qty`
    /// (`0 <= confirmed_filled_qty <= hedge_lot.qty`). Releases `pending_hedge_qty` on the parent
    /// lot and promotes ONLY `confirmed_filled_qty` into `filled_hedge_qty`! If `confirmed_filled_qty == 0`,
    /// removes the unfilled hedge lot and restores 100% of its encumbered cash, allowing immediate
    /// replacement hedging (`sierra-prelive-0f4e914.md` §6)!
    pub fn finalize_hedge_lot(
        &mut self,
        hedge_lot_id: &str,
        confirmed_filled_qty: Q,
    ) -> Result<(), String> {
        let Some(pos) = self.open_lots.iter().position(|l| l.lot_id == hedge_lot_id) else {
            return Err(format!("hedge lot {hedge_lot_id:?} not found"));
        };
        if matches!(confirmed_filled_qty.compare(&Q::zero()), Cmp::Less)
            || matches!(
                confirmed_filled_qty.compare(&self.open_lots[pos].qty),
                Cmp::Greater
            )
        {
            return Err(format!(
                "confirmed_filled_qty out of bounds on hedge lot {hedge_lot_id:?}"
            ));
        }
        let requested_qty = self.open_lots[pos].qty.clone();
        let parent_id = self.open_lots[pos].parent_hedged_lot_id.clone();

        if confirmed_filled_qty.is_zero() {
            let lot = self.open_lots.remove(pos);
            let Some(acct) = self.accounts.get_mut(&lot.account_key) else {
                return Err(format!("missing account {}", lot.account_key));
            };
            acct.encumbered_cash = acct.encumbered_cash.sub(&lot.reserved_outlay);
            acct.free_cash = acct.free_cash.add(&lot.reserved_outlay);
        } else {
            let was_working = matches!(self.open_lots[pos].status, LotStatus::Working);
            self.open_lots[pos].status = LotStatus::Filled {
                filled_qty: confirmed_filled_qty.clone(),
            };
            if was_working {
                self.filled_count += 1;
            }
        }

        if let Some(pid) = parent_id {
            if let Some(parent) = self.open_lots.iter_mut().find(|l| l.lot_id == pid) {
                if matches!(parent.pending_hedge_qty.compare(&requested_qty), Cmp::Less) {
                    return Err(format!("pending_hedge_qty underflow on parent lot {pid:?}"));
                }
                parent.pending_hedge_qty = parent.pending_hedge_qty.sub(&requested_qty);
                parent.filled_hedge_qty = parent.filled_hedge_qty.add(&confirmed_filled_qty);
            }
        }
        Ok(())
    }

    /// Remaining unhedged filled quantity on `lot_id` (`filled_qty - filled_hedge_qty - pending_hedge_qty`).
    pub fn unhedged_filled_qty(&self, lot_id: &str) -> Q {
        let Some(lot) = self.get_lot(lot_id) else {
            return Q::zero();
        };
        let LotStatus::Filled { filled_qty } = &lot.status else {
            return Q::zero();
        };
        let committed = lot.filled_hedge_qty.add(&lot.pending_hedge_qty);
        if matches!(filled_qty.compare(&committed), Cmp::Greater) {
            filled_qty.sub(&committed)
        } else {
            Q::zero()
        }
    }

    /// Cancel an unfilled `Working` reserved lot, releasing 100% of its encumbered cash back to
    /// free cash AND releasing any `pending_hedge_qty` on its parent lot! Refuses to cancel a lot
    /// that has confirmed fills!
    pub fn cancel_unfilled_lot(&mut self, lot_id: &str) -> Result<(), String> {
        let Some(pos) = self.open_lots.iter().position(|l| l.lot_id == lot_id) else {
            return Err(format!("lot {lot_id:?} not found"));
        };
        if matches!(self.open_lots[pos].status, LotStatus::Filled { .. }) {
            return Err(format!(
                "refused to cancel_unfilled_lot on filled lot {lot_id:?}"
            ));
        }
        let lot = self.open_lots.remove(pos);
        if let Some(pid) = &lot.parent_hedged_lot_id {
            if let Some(parent) = self.open_lots.iter_mut().find(|l| l.lot_id == *pid) {
                if !matches!(parent.pending_hedge_qty.compare(&lot.qty), Cmp::Less) {
                    parent.pending_hedge_qty = parent.pending_hedge_qty.sub(&lot.qty);
                }
            }
        }
        let Some(acct) = self.accounts.get_mut(&lot.account_key) else {
            return Err(format!("missing account {}", lot.account_key));
        };
        acct.encumbered_cash = acct.encumbered_cash.sub(&lot.reserved_outlay);
        acct.free_cash = acct.free_cash.add(&lot.reserved_outlay);
        Ok(())
    }

    /// Settle all confirmed `Filled` open lots for `instrument_id` at binary determination outcome
    /// `y_yes` (`0` or `1` or scalar `[0, 1]`), releasing encumbered collateral and crediting exact
    /// after-fee cash. Refuses to settle while an unresolved `Working` lot exists on the instrument!
    pub fn settle_instrument(
        &mut self,
        instrument_id: &str,
        y_yes: &Q,
        actual_schedule: Option<&FeeSchedule>,
    ) -> Result<Q, String> {
        for lot in &self.open_lots {
            if lot.instrument_id == instrument_id && matches!(lot.status, LotStatus::Working) {
                return Err(format!(
                    "cannot settle {instrument_id:?}: unresolved Working lot {} must be confirmed filled or canceled first",
                    lot.lot_id
                ));
            }
        }
        let mut net_cash_delta = Q::zero();
        let mut remaining = Vec::with_capacity(self.open_lots.len());
        for lot in self.open_lots.drain(..) {
            if lot.instrument_id != instrument_id {
                remaining.push(lot);
                continue;
            }
            let filled_qty = match &lot.status {
                LotStatus::Filled { filled_qty } => filled_qty.clone(),
                LotStatus::Working => {
                    remaining.push(lot);
                    continue;
                }
            };
            let Some(acct) = self.accounts.get_mut(&lot.account_key) else {
                return Err(format!("missing account {}", lot.account_key));
            };
            let fee = match actual_schedule {
                Some(sched) => fee_and_worst_prefix(sched, &lot.fill_price, &filled_qty).expected_fee,
                None => {
                    // Pro-rata fee if partially filled and no schedule override was given.
                    if filled_qty == lot.qty {
                        lot.fee_paid.clone()
                    } else {
                        lot.fee_paid.mul(&filled_qty).div_or(&lot.qty, &lot.fee_paid)
                    }
                }
            };
            let uo = unit_outlay(lot.side, &lot.fill_price);
            let cost = filled_qty.mul(&uo);
            let payout = match lot.side {
                Side::Buy => filled_qty.mul(y_yes),
                Side::Sell => filled_qty.mul(&Q::one().sub(y_yes)),
            };
            let net_pnl = payout.sub(&cost).sub(&fee);

            // Release full encumbrance and credit `reserved_outlay + net_pnl` to free_cash.
            acct.encumbered_cash = acct.encumbered_cash.sub(&lot.reserved_outlay);
            acct.free_cash = acct.free_cash.add(&lot.reserved_outlay).add(&net_pnl);
            acct.realized_pnl = acct.realized_pnl.add(&net_pnl);
            acct.total_fees_paid = acct.total_fees_paid.add(&fee);
            net_cash_delta = net_cash_delta.add(&net_pnl);
            self.settled_count += 1;
        }
        self.open_lots = remaining;
        Ok(net_cash_delta)
    }

    /// Reconcile an observed live venue balance against expected free cash within `max_drift`.
    pub fn check_reconciled_balance(
        &self,
        account_key: &str,
        observed_free_cash: &Q,
        max_drift: &Q,
    ) -> Result<Q, String> {
        let Some(acct) = self.accounts.get(account_key) else {
            return Err(format!("unknown account {account_key:?}"));
        };
        let drift = observed_free_cash.sub(&acct.free_cash).abs();
        if matches!(drift.compare(max_drift), Cmp::Greater) {
            return Err(format!(
                "RECONCILIATION DRIFT on {account_key}: expected=${} observed=${} drift=${}",
                format_decimal_q_lossy(&acct.free_cash, 6),
                format_decimal_q_lossy(observed_free_cash, 6),
                format_decimal_q_lossy(&drift, 6),
            ));
        }
        Ok(drift)
    }
}
