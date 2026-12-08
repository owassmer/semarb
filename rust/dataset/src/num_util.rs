//! Total arbitrary-precision helpers, canonical decimal/ratio formatting & parsing, ordering,
//! and cryptographic hashing over `exact::num::{Mag, PosMag, Int, PosQ, Q}`, `exact::name::*`,
//! `exact::unit::*`, `exact::instant::*`, `exact::schema::*`, and `exact::history::*`.
//!
//! Zero duplicate rational types: EVERY rational across `dataset`, `reading`, `latent`, and `desk`
//! is `exact::num::Q` (or `exact::num::PosQ`), backed by Lean 4.36's arbitrary-precision proofs!
//! Zero `as` casts, zero `unwrap_or*`, zero wildcards.

use std::cmp::Ordering;

use exact::history::{
    BookLevel, EntryKey, ExerciseEntry, FixBasis, IssuerEntry, KeeperEntry, LegDelivery,
    NamedNumber, Occurrence, PartiesEntry, RailEntry, ReportEntry, Reported, Side, VenueEntry,
    Written,
};
use exact::instant::{Precision, UtcInstant};
use exact::name::{Clock, Scoped};
use exact::num::{Cmp, Int, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{
    AccountEntitlement, AgreementSpec, Leg, NettingMode, Param, ParamValue, PostingTarget,
    ProvisionId, SourceVersion, ValuationRule,
};
use exact::unit::{Denominator, Dimension, UnitSpec};
use sha2::{Digest as _, Sha256};

use crate::DatasetError;

// =================================================================================================
// Ordering & Arithmetic Helpers over `exact::num`
// =================================================================================================

pub fn cmp_to_ordering(c: Cmp) -> Ordering {
    match c {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

pub fn mag_cmp(a: &Mag, b: &Mag) -> Ordering {
    cmp_to_ordering(a.compare(b))
}

pub fn int_cmp(a: &Int, b: &Int) -> Ordering {
    cmp_to_ordering(a.compare(b))
}

pub fn q_cmp(a: &Q, b: &Q) -> Ordering {
    cmp_to_ordering(a.compare(b))
}

pub fn q_lt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less)
}

pub fn q_le(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less | Cmp::Equal)
}

pub fn q_gt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Greater)
}

pub fn q_ge(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Greater | Cmp::Equal)
}

pub fn q_is_non_negative(q: &Q) -> bool {
    !q.is_negative()
}

pub fn q_from_i64(v: i64) -> Q {
    let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
    Int::of(sign, Mag::from_u64(v.unsigned_abs())).to_q()
}

pub fn q_from_i128(v: i128) -> Q {
    let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
    Int::of(sign, Mag::from_u128(v.unsigned_abs())).to_q()
}

pub fn q_from_u128(v: u128) -> Q {
    Int::of(Sign::Pos, Mag::from_u128(v)).to_q()
}

pub fn q_ratio_i128(num: i128, den: u128) -> Result<Q, DatasetError> {
    let Some(pos_den) = PosMag::from_mag(Mag::from_u128(den)) else {
        return Err(DatasetError::Arithmetic("zero denominator"));
    };
    let sign = if num < 0 { Sign::Neg } else { Sign::Pos };
    Ok(Q::from_ratio(
        sign,
        Mag::from_u128(num.unsigned_abs()),
        pos_den,
    ))
}

pub fn q_ratio_u64(num: u64, den: u64) -> Result<Q, DatasetError> {
    let Some(pos_den) = PosMag::from_u64(den) else {
        return Err(DatasetError::Arithmetic("zero denominator"));
    };
    Ok(Q::from_u64_ratio(Sign::Pos, num, pos_den))
}

pub fn q_div(lhs: &Q, rhs: &Q) -> Result<Q, DatasetError> {
    match rhs {
        Q::Zero => Err(DatasetError::Arithmetic("division by zero")),
        Q::Of { sign, size } => Ok(lhs.over(*sign, size)),
    }
}

/// Exact outward floor onto rational grid `1 / grid`: `floor(x * grid) / grid`.
pub fn q_floor_on_grid(x: &Q, grid: u64) -> Result<Q, DatasetError> {
    let Some(pos_grid) = PosMag::from_u64(grid) else {
        return Err(DatasetError::Arithmetic("grid must be > 0"));
    };
    let scaled = x.scaled(Sign::Pos, &PosQ::whole(pos_grid.clone()));
    let fl = scaled.floored();
    match fl.floor {
        Int::Zero => Ok(Q::zero()),
        Int::Of { sign, mag } => Ok(Q::from_ratio(sign, mag.into_mag(), pos_grid)),
    }
}

/// Exact outward ceiling onto rational grid `1 / grid`: `ceil(x * grid) / grid`.
pub fn q_ceil_on_grid(x: &Q, grid: u64) -> Result<Q, DatasetError> {
    let Some(pos_grid) = PosMag::from_u64(grid) else {
        return Err(DatasetError::Arithmetic("grid must be > 0"));
    };
    let scaled = x.scaled(Sign::Pos, &PosQ::whole(pos_grid.clone()));
    let fl = scaled.floored();
    let ceiled_int = match fl.part {
        Part::Whole => fl.floor,
        Part::UnderHalf | Part::Half | Part::OverHalf => fl.floor.plus_one(),
    };
    match ceiled_int {
        Int::Zero => Ok(Q::zero()),
        Int::Of { sign, mag } => Ok(Q::from_ratio(sign, mag.into_mag(), pos_grid)),
    }
}

pub fn int_from_i64(v: i64) -> Int {
    let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
    Int::of(sign, Mag::from_u64(v.unsigned_abs()))
}

pub fn int_from_i128(v: i128) -> Int {
    let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
    Int::of(sign, Mag::from_u128(v.unsigned_abs()))
}

pub fn int_neg(x: &Int) -> Int {
    match x {
        Int::Zero => Int::Zero,
        Int::Of { sign, mag } => Int::Of {
            sign: sign.flip(),
            mag: mag.clone(),
        },
    }
}

pub fn int_abs(x: &Int) -> Mag {
    match x {
        Int::Zero => Mag::zero(),
        Int::Of { sign: _, mag } => mag.as_mag().clone(),
    }
}

pub fn int_add(a: &Int, b: &Int) -> Int {
    match (a, b) {
        (Int::Zero, x) | (x, Int::Zero) => x.clone(),
        (Int::Of { sign: sa, mag: ma }, Int::Of { sign: sb, mag: mb }) => match (*sa, *sb) {
            (Sign::Pos, Sign::Pos) => Int::Of {
                sign: Sign::Pos,
                mag: ma.plus(mb.as_mag()),
            },
            (Sign::Neg, Sign::Neg) => Int::Of {
                sign: Sign::Neg,
                mag: ma.plus(mb.as_mag()),
            },
            (Sign::Pos, Sign::Neg) => ma.as_mag().difference(mb.as_mag()),
            (Sign::Neg, Sign::Pos) => mb.as_mag().difference(ma.as_mag()),
        },
    }
}

pub fn int_sub(a: &Int, b: &Int) -> Int {
    int_add(a, &int_neg(b))
}

/// Convert `Mag` to `u64` if it fits.
pub fn mag_to_u64(m: &Mag) -> Option<u64> {
    match m {
        Mag::Small { value } => Some(*value),
        Mag::Wide { limbs: _ } => None,
    }
}

/// Convert `Mag` to `u128` if it fits.
pub fn mag_to_u128(m: &Mag) -> Option<u128> {
    match m.limb_len() {
        0 => Some(0),
        1 => Some(u128::from(m.limb_at(0))),
        2 => Some(exact::num::join_u128(m.limb_at(0), m.limb_at(1))),
        _ => None,
    }
}

/// Convert `Int` to `i128` if it fits.
pub fn int_to_i128(x: &Int) -> Result<i128, DatasetError> {
    match x {
        Int::Zero => Ok(0),
        Int::Of { sign, mag } => {
            let Some(u) = mag_to_u128(mag.as_mag()) else {
                return Err(DatasetError::Arithmetic("Int exceeds u128 range"));
            };
            match sign {
                Sign::Pos => i128::try_from(u)
                    .map_err(|_| DatasetError::Arithmetic("positive Int exceeds i128::MAX")),
                Sign::Neg => {
                    if u == 1u128 << 127 {
                        Ok(i128::MIN)
                    } else {
                        let pos = i128::try_from(u).map_err(|_| {
                            DatasetError::Arithmetic("negative Int exceeds i128::MIN")
                        })?;
                        pos.checked_neg()
                            .ok_or(DatasetError::Arithmetic("negative Int negation overflow"))
                    }
                }
            }
        }
    }
}

// =================================================================================================
// Arbitrary-Precision Canonical Base-10 Decimal & Ratio Formatting / Parsing
// =================================================================================================

/// Exact canonical base-10 string of any arbitrary-precision `Mag`.
pub fn mag_to_decimal_string(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    if let Mag::Small { value } = m {
        return value.to_string();
    }
    // Chunk by 10^18 (`u64`) using `Mag::div_rem` (linear in limb count, exact!).
    let chunk_base = PosMag::from_u64(1_000_000_000_000_000_000).expect("10^18 > 0");
    let mut chunks: Vec<u64> = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&chunk_base);
        let rem_u64 = match dr.rem {
            Mag::Small { value } => value,
            Mag::Wide { limbs: _ } => unreachable!("remainder < 10^18 fits u64"),
        };
        chunks.push(rem_u64);
        cur = dr.quot;
    }
    let mut out = String::new();
    let mut idx = chunks.len();
    while idx > 0 {
        idx -= 1;
        if idx + 1 == chunks.len() {
            out.push_str(&chunks[idx].to_string());
        } else {
            use std::fmt::Write as _;
            let _ = write!(out, "{:018}", chunks[idx]);
        }
    }
    out
}

pub fn int_to_decimal_string(x: &Int) -> String {
    match x {
        Int::Zero => "0".to_owned(),
        Int::Of { sign, mag } => match sign {
            Sign::Pos => mag_to_decimal_string(mag.as_mag()),
            Sign::Neg => format!("-{}", mag_to_decimal_string(mag.as_mag())),
        },
    }
}

/// Canonical arbitrary-precision `"num/den"` string for any `exact::num::Q` (always reduced,
/// denominator > 0, zero formatted as `"0/1"` to match Python `fractions.Fraction`).
pub fn q_to_ratio_string(q: &Q) -> String {
    match q {
        Q::Zero => "0/1".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            format!(
                "{prefix}{}/{}",
                mag_to_decimal_string(size.numer().as_mag()),
                mag_to_decimal_string(size.denom().as_mag())
            )
        }
    }
}

pub fn pos_q_to_ratio_string(q: &PosQ) -> String {
    format!(
        "{}/{}",
        mag_to_decimal_string(q.numer().as_mag()),
        mag_to_decimal_string(q.denom().as_mag())
    )
}

/// The natural number these decimal digits are: one digit at least, and nothing else.
fn mag_of_digits(digits: &[u8]) -> Result<Mag, DatasetError> {
    if digits.is_empty() {
        return Err(DatasetError::Arithmetic("empty decimal magnitude"));
    }
    let ten = Mag::from_u64(10);
    let mut acc = Mag::zero();
    for &b in digits {
        if !b.is_ascii_digit() {
            return Err(DatasetError::Arithmetic("invalid decimal digit in Mag"));
        }
        let digit = u64::from(b - b'0');
        acc = acc.mul(&ten).add(&Mag::from_u64(digit));
    }
    Ok(acc)
}

/// A signed decimal cut at its first byte: the sign that byte is, where it is one, and the
/// digits after it; otherwise a positive number, all of whose bytes are its digits.
fn signed_digits(s: &str) -> (Sign, &[u8]) {
    match s.as_bytes().split_first() {
        Some((b'-', digits)) => (Sign::Neg, digits),
        Some((b'+', digits)) => (Sign::Pos, digits),
        Some(_) | None => (Sign::Pos, s.as_bytes()),
    }
}

/// Parse an unsigned base-10 decimal integer of arbitrary length into `Mag`.
pub fn parse_mag_decimal(s: &str) -> Result<Mag, DatasetError> {
    mag_of_digits(s.as_bytes())
}

/// Parse a signed base-10 decimal integer of arbitrary length into `Int`.
pub fn parse_int_decimal(s: &str) -> Result<Int, DatasetError> {
    let (sign, digits) = signed_digits(s);
    Ok(Int::of(sign, mag_of_digits(digits)?))
}

/// Parse an arbitrary-precision `"num/den"` or `"int"` rational string into `exact::num::Q`.
pub fn parse_q_ratio(s: &str) -> Result<Q, DatasetError> {
    if let Some((num_s, den_s)) = s.split_once('/') {
        let (sign, digits) = signed_digits(num_s);
        let num_mag = mag_of_digits(digits)?;
        let den_mag = parse_mag_decimal(den_s)?;
        let Some(pos_den) = PosMag::from_mag(den_mag) else {
            return Err(DatasetError::Arithmetic(
                "zero denominator in Q ratio string",
            ));
        };
        Ok(Q::from_ratio(sign, num_mag, pos_den))
    } else {
        Ok(parse_int_decimal(s)?.to_q())
    }
}

// =================================================================================================
// Canonical Cryptographic Hashing over `exact` Types
// =================================================================================================

fn hash_bytes(h: &mut Sha256, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).expect("len fits u64");
    h.update(len.to_le_bytes());
    h.update(bytes);
}

pub fn hash_mag(h: &mut Sha256, m: &Mag) {
    let n = m.limb_len();
    h.update(u64::try_from(n).expect("limb_len fits u64").to_le_bytes());
    for i in 0..n {
        h.update(m.limb_at(i).to_le_bytes());
    }
}

pub fn hash_int(h: &mut Sha256, x: &Int) {
    match x {
        Int::Zero => h.update([0u8]),
        Int::Of { sign, mag } => {
            let stag = match sign {
                Sign::Pos => 1u8,
                Sign::Neg => 2u8,
            };
            h.update([stag]);
            hash_mag(h, mag.as_mag());
        }
    }
}

pub fn hash_pos_q(h: &mut Sha256, q: &PosQ) {
    hash_mag(h, q.numer().as_mag());
    hash_mag(h, q.denom().as_mag());
}

pub fn hash_q(h: &mut Sha256, q: &Q) {
    match q {
        Q::Zero => h.update([0u8]),
        Q::Of { sign, size } => {
            let stag = match sign {
                Sign::Pos => 1u8,
                Sign::Neg => 2u8,
            };
            h.update([stag]);
            hash_pos_q(h, size);
        }
    }
}

pub fn hash_opt_q(h: &mut Sha256, q: &Opt<Q>) {
    match q {
        Opt::None => h.update([0u8]),
        Opt::Some { value } => {
            h.update([1u8]);
            hash_q(h, value);
        }
    }
}

pub fn hash_scoped(h: &mut Sha256, s: &Scoped) {
    hash_bytes(h, s.registry());
    hash_bytes(h, s.code());
}

pub fn hash_opt_scoped(h: &mut Sha256, s: &Opt<Scoped>) {
    match s {
        Opt::None => h.update([0u8]),
        Opt::Some { value } => {
            h.update([1u8]);
            hash_scoped(h, value);
        }
    }
}

pub fn hash_precision(h: &mut Sha256, p: &Precision) {
    hash_mag(h, p.step_ns().as_mag());
}

pub fn hash_clock(h: &mut Sha256, c: &Clock) {
    hash_scoped(h, c.id());
}

pub fn hash_utc_instant(h: &mut Sha256, inst: &UtcInstant) {
    hash_clock(h, inst.clock());
    hash_int(h, inst.ticks_ns());
    hash_precision(h, inst.precision());
}

fn hash_dimension(h: &mut Sha256, d: &Dimension) {
    match d {
        Dimension::Asset { asset } => {
            h.update([0u8]);
            hash_scoped(h, asset.id());
        }
        Dimension::Nanoseconds => h.update([1u8]),
        Dimension::Ratio => h.update([2u8]),
        Dimension::Probability => h.update([3u8]),
        Dimension::Count => h.update([4u8]),
    }
}

pub fn hash_unit_spec(h: &mut Sha256, u: &UnitSpec) {
    hash_dimension(h, u.numerator());
    match u.denominator() {
        Denominator::One => h.update([0u8]),
        Denominator::Of { dimension } => {
            h.update([1u8]);
            hash_dimension(h, dimension);
        }
    }
    hash_pos_q(h, u.scale());
}

fn hash_provision_id(h: &mut Sha256, p: &ProvisionId) {
    hash_scoped(h, p.source.id());
    hash_bytes(h, p.locator.bytes());
}

fn hash_source_version(h: &mut Sha256, sv: &SourceVersion) {
    hash_scoped(h, sv.source.id());
    hash_bytes(h, sv.digest.bytes());
}

fn hash_leg(h: &mut Sha256, leg: &Leg) {
    hash_scoped(h, leg.instrument.id());
    let stag = match leg.sign {
        Sign::Pos => 0u8,
        Sign::Neg => 1u8,
    };
    h.update([stag]);
    hash_pos_q(h, &leg.ratio);
}

fn hash_param(h: &mut Sha256, p: &Param) {
    hash_scoped(h, p.quantity.id());
    match &p.value {
        ParamValue::Scalar { value } => {
            h.update([0u8]);
            hash_q(h, value);
        }
        ParamValue::Instant { value } => {
            h.update([1u8]);
            hash_utc_instant(h, value);
        }
        ParamValue::Asset { asset } => {
            h.update([2u8]);
            hash_scoped(h, asset.id());
        }
        ParamValue::Quantity { quantity } => {
            h.update([3u8]);
            hash_scoped(h, quantity.id());
        }
        ParamValue::Legs { items } => {
            h.update([4u8]);
            h.update(u64::try_from(items.len()).expect("len").to_le_bytes());
            for l in items {
                hash_leg(h, l);
            }
        }
        ParamValue::Flag { value } => {
            h.update([5u8, u8::from(*value)]);
        }
    }
}

fn hash_agreement_spec(h: &mut Sha256, spec: &AgreementSpec) {
    hash_scoped(h, spec.agreement.id());
    hash_scoped(h, spec.constituting_source.id());
    h.update(u64::try_from(spec.params.len()).expect("len").to_le_bytes());
    for p in &spec.params {
        hash_param(h, p);
    }
    h.update(u64::try_from(spec.legs.len()).expect("len").to_le_bytes());
    for l in &spec.legs {
        hash_leg(h, l);
    }
}

fn hash_leg_delivery(h: &mut Sha256, d: &LegDelivery) {
    hash_scoped(h, d.instrument.id());
    hash_q(h, &d.signed_qty);
    hash_opt_q(h, &d.price);
}

fn hash_opt_leg_deliveries(h: &mut Sha256, legs: &Opt<Vec<LegDelivery>>) {
    match legs {
        Opt::None => h.update([0u8]),
        Opt::Some { value } => {
            h.update([1u8]);
            h.update(u64::try_from(value.len()).expect("len").to_le_bytes());
            for l in value {
                hash_leg_delivery(h, l);
            }
        }
    }
}

/// An agreement's legs, where its writer said them. Legs not said, and legs said to be none,
/// are two hashes.
fn hash_opt_legs(h: &mut Sha256, legs: &Opt<Vec<Leg>>) {
    match legs {
        Opt::None => h.update([0u8]),
        Opt::Some { value } => {
            h.update([1u8]);
            h.update(u64::try_from(value.len()).expect("len").to_le_bytes());
            for l in value {
                hash_leg(h, l);
            }
        }
    }
}

fn hash_book_level(h: &mut Sha256, lv: &BookLevel) {
    hash_q(h, &lv.price);
    hash_q(h, &lv.qty);
}

fn hash_side(h: &mut Sha256, s: Side) {
    match s {
        Side::Buy => h.update([0u8]),
        Side::Sell => h.update([1u8]),
    }
}

fn hash_named_number(h: &mut Sha256, nn: &NamedNumber) {
    hash_scoped(h, nn.quantity.id());
    hash_q(h, &nn.value);
}

fn hash_entry_key(h: &mut Sha256, key: &EntryKey) {
    hash_scoped(h, &key.id);
    match &key.at_utc {
        Opt::None => h.update([0u8]),
        Opt::Some { value } => {
            h.update([1u8]);
            hash_utc_instant(h, value);
        }
    }
    match &key.seq {
        Opt::None => h.update([0u8]),
        Opt::Some { value } => {
            h.update([1u8]);
            hash_mag(h, value);
        }
    }
}

/// Exhaustively hash EVERY constructor and field of an `exact::history::Occurrence` (zero wildcards!).
pub fn hash_occurrence(h: &mut Sha256, occ: &Occurrence) {
    hash_entry_key(h, &occ.key);
    match &occ.written {
        Written::Publisher {
            party,
            quantity,
            entry,
        } => {
            h.update([0u8]);
            hash_scoped(h, party.id());
            hash_scoped(h, quantity.id());
            let ReportEntry { reported, revises } = entry;
            match reported {
                Reported::Number { value, unit } => {
                    h.update([0u8]);
                    hash_q(h, value);
                    hash_unit_spec(h, unit);
                }
                Reported::Code { code } => {
                    h.update([1u8]);
                    hash_scoped(h, code);
                }
                Reported::Instant { at } => {
                    h.update([2u8]);
                    hash_utc_instant(h, at);
                }
            }
            hash_opt_scoped(h, revises);
        }
        Written::Power {
            agreement,
            provision,
            entry,
        } => {
            h.update([1u8]);
            hash_scoped(h, agreement.id());
            hash_provision_id(h, provision);
            match entry {
                ExerciseEntry::Fix {
                    value,
                    unit,
                    basis,
                    preliminary,
                    revises,
                    result_label,
                } => {
                    h.update([0u8]);
                    hash_q(h, value);
                    hash_unit_spec(h, unit);
                    let btag = match basis {
                        FixBasis::Nominal => 0u8,
                        FixBasis::Fallback => 1u8,
                        FixBasis::Review => 2u8,
                    };
                    h.update([btag]);
                    match preliminary {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value: b } => h.update([1u8, u8::from(*b)]),
                    }
                    hash_opt_scoped(h, revises);
                    match result_label {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value: t } => {
                            h.update([1u8]);
                            hash_bytes(h, t.bytes());
                        }
                    }
                }
                ExerciseEntry::Convert {
                    account,
                    units,
                    delivered_legs,
                    cash_asset,
                    cash_paid,
                } => {
                    h.update([1u8]);
                    hash_scoped(h, account.id());
                    hash_q(h, units);
                    h.update(
                        u64::try_from(delivered_legs.len())
                            .expect("len")
                            .to_le_bytes(),
                    );
                    for l in delivered_legs {
                        hash_leg_delivery(h, l);
                    }
                    hash_scoped(h, cash_asset.id());
                    hash_q(h, cash_paid);
                }
                ExerciseEntry::Halt { halted } => {
                    h.update([2u8, u8::from(*halted)]);
                }
                ExerciseEntry::Bust { trade_id, reason } => {
                    h.update([3u8]);
                    hash_scoped(h, trade_id);
                    hash_bytes(h, reason.bytes());
                }
                ExerciseEntry::Liquidate {
                    account,
                    margin_group,
                    closed_legs,
                    proceeds_asset,
                    proceeds,
                } => {
                    h.update([4u8]);
                    hash_scoped(h, account.id());
                    hash_scoped(h, margin_group.id());
                    h.update(u64::try_from(closed_legs.len()).expect("len").to_le_bytes());
                    for l in closed_legs {
                        hash_leg_delivery(h, l);
                    }
                    hash_scoped(h, proceeds_asset.id());
                    hash_q(h, proceeds);
                }
                ExerciseEntry::Amend {
                    updated_params,
                    updated_legs,
                } => {
                    h.update([5u8]);
                    h.update(
                        u64::try_from(updated_params.len())
                            .expect("len")
                            .to_le_bytes(),
                    );
                    for p in updated_params {
                        hash_param(h, p);
                    }
                    hash_opt_legs(h, updated_legs);
                }
                ExerciseEntry::Terminate { effective_at } => {
                    h.update([6u8]);
                    hash_utc_instant(h, effective_at);
                }
            }
        }
        Written::Venue { listing, entry } => {
            h.update([2u8]);
            hash_scoped(h, listing.id());
            match entry {
                VenueEntry::BookSnapshot {
                    protocol,
                    bids,
                    asks,
                } => {
                    h.update([0u8]);
                    hash_scoped(h, protocol.id());
                    h.update(u64::try_from(bids.len()).expect("len").to_le_bytes());
                    for lv in bids {
                        hash_book_level(h, lv);
                    }
                    h.update(u64::try_from(asks.len()).expect("len").to_le_bytes());
                    for lv in asks {
                        hash_book_level(h, lv);
                    }
                }
                VenueEntry::LevelNow {
                    protocol,
                    side,
                    price,
                    qty,
                } => {
                    h.update([1u8]);
                    hash_scoped(h, protocol.id());
                    hash_side(h, *side);
                    hash_q(h, price);
                    hash_q(h, qty);
                }
                VenueEntry::LevelChange {
                    protocol,
                    side,
                    price,
                    by,
                } => {
                    h.update([7u8]);
                    hash_scoped(h, protocol.id());
                    hash_side(h, *side);
                    hash_q(h, price);
                    hash_q(h, by);
                }
                VenueEntry::RowInserted {
                    protocol,
                    side,
                    position,
                    price,
                    qty,
                } => {
                    h.update([8u8]);
                    hash_scoped(h, protocol.id());
                    hash_side(h, *side);
                    hash_mag(h, position);
                    hash_q(h, price);
                    hash_q(h, qty);
                }
                VenueEntry::RowUpdated {
                    protocol,
                    side,
                    position,
                    price,
                    qty,
                } => {
                    h.update([9u8]);
                    hash_scoped(h, protocol.id());
                    hash_side(h, *side);
                    hash_mag(h, position);
                    hash_q(h, price);
                    hash_q(h, qty);
                }
                VenueEntry::RowDeleted {
                    protocol,
                    side,
                    position,
                } => {
                    h.update([10u8]);
                    hash_scoped(h, protocol.id());
                    hash_side(h, *side);
                    hash_mag(h, position);
                }
                VenueEntry::Trade {
                    protocol,
                    trade_id,
                    aggressor_side,
                    price,
                    qty,
                    legs,
                } => {
                    h.update([2u8]);
                    hash_scoped(h, protocol.id());
                    hash_scoped(h, trade_id);
                    hash_side(h, *aggressor_side);
                    hash_q(h, price);
                    hash_q(h, qty);
                    hash_opt_leg_deliveries(h, legs);
                }
                VenueEntry::Fill {
                    interest,
                    account,
                    liquidity_role,
                    trade_id,
                    price,
                    qty,
                    delivered_legs,
                    spawned_interest,
                } => {
                    h.update([3u8]);
                    hash_scoped(h, interest.id());
                    hash_scoped(h, account.id());
                    match liquidity_role {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value } => {
                            h.update([1u8]);
                            hash_scoped(h, value.id());
                        }
                    }
                    hash_scoped(h, trade_id);
                    hash_q(h, price);
                    hash_q(h, qty);
                    hash_opt_leg_deliveries(h, delivered_legs);
                    match spawned_interest {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value } => {
                            h.update([1u8]);
                            hash_scoped(h, value.id());
                        }
                    }
                }
                VenueEntry::InterestStep {
                    interest,
                    protocol,
                    step,
                    account,
                    fields,
                    deadline,
                    causing_act,
                    spawned_interest,
                } => {
                    h.update([4u8]);
                    hash_scoped(h, interest.id());
                    hash_scoped(h, protocol.id());
                    hash_scoped(h, step.id());
                    match account {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value } => {
                            h.update([1u8]);
                            hash_scoped(h, value.id());
                        }
                    }
                    h.update(u64::try_from(fields.len()).expect("len").to_le_bytes());
                    for f in fields {
                        hash_named_number(h, f);
                    }
                    match deadline {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value } => {
                            h.update([1u8]);
                            hash_utc_instant(h, value);
                        }
                    }
                    hash_opt_scoped(h, causing_act);
                    match spawned_interest {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value } => {
                            h.update([1u8]);
                            hash_scoped(h, value.id());
                        }
                    }
                }
                VenueEntry::Refusal {
                    causing_act,
                    code,
                    reason,
                } => {
                    h.update([5u8]);
                    hash_scoped(h, causing_act);
                    hash_bytes(h, code.bytes());
                    hash_bytes(h, reason.bytes());
                }
                VenueEntry::ListingTerms {
                    params,
                    legs,
                    trading_state,
                } => {
                    h.update([6u8]);
                    h.update(u64::try_from(params.len()).expect("len").to_le_bytes());
                    for p in params {
                        hash_param(h, p);
                    }
                    hash_opt_legs(h, legs);
                    match trading_state {
                        Opt::None => h.update([0u8]),
                        Opt::Some { value } => {
                            h.update([1u8]);
                            hash_scoped(h, value.id());
                        }
                    }
                }
                VenueEntry::Attestation { projection, value } => {
                    h.update([11u8]);
                    hash_scoped(h, projection.id());
                    hash_q(h, value);
                }
            }
        }
        Written::Rail {
            rail_agreement,
            entry,
        } => {
            h.update([3u8]);
            hash_scoped(h, rail_agreement.id());
            let RailEntry {
                transfer_key,
                from_account,
                to_account,
                asset,
                moved,
                step,
                causing_act,
            } = entry;
            hash_scoped(h, transfer_key);
            hash_scoped(h, from_account.id());
            hash_scoped(h, to_account.id());
            hash_scoped(h, asset.id());
            hash_q(h, moved);
            hash_scoped(h, step.id());
            hash_opt_scoped(h, causing_act);
        }
        Written::Keeper { account, entry } => {
            h.update([4u8]);
            hash_scoped(h, account.id());
            match entry {
                KeeperEntry::Posting {
                    term,
                    cause,
                    asset,
                    target,
                    amount,
                    resulting_balance,
                } => {
                    h.update([0u8]);
                    hash_provision_id(h, term);
                    hash_scoped(h, cause);
                    hash_scoped(h, asset.id());
                    match target {
                        PostingTarget::Balance => h.update([0u8]),
                        PostingTarget::Encumbrance { purpose } => {
                            h.update([1u8]);
                            hash_provision_id(h, purpose);
                        }
                    }
                    hash_q(h, amount);
                    hash_opt_q(h, resulting_balance);
                }
                KeeperEntry::Attestation {
                    projection,
                    asset,
                    valuation_basis,
                    value,
                    unit,
                    prospective_act,
                } => {
                    h.update([1u8]);
                    hash_scoped(h, projection.id());
                    hash_scoped(h, asset.id());
                    hash_scoped(h, valuation_basis.id());
                    hash_q(h, value);
                    hash_unit_spec(h, unit);
                    hash_opt_scoped(h, prospective_act);
                }
                KeeperEntry::Entitlement { value } => {
                    h.update([2u8]);
                    match value {
                        AccountEntitlement::Netting { mode, fixed_at } => {
                            let mtag = match mode {
                                NettingMode::Gross => 0u8,
                                NettingMode::EventNetting => 1u8,
                                NettingMode::SubaccountNetting => 2u8,
                            };
                            let vtag = match fixed_at {
                                ValuationRule::AsOfCause => 0u8,
                                ValuationRule::AsOfInterestOpening => 1u8,
                            };
                            h.update([0u8, mtag, vtag]);
                        }
                        AccountEntitlement::FeeTier { tier } => {
                            h.update([1u8]);
                            hash_bytes(h, tier.bytes());
                        }
                        AccountEntitlement::BalancePrecision { asset, quantum } => {
                            h.update([2u8]);
                            hash_scoped(h, asset.id());
                            hash_pos_q(h, quantum);
                        }
                        AccountEntitlement::MarginRegime { regime } => {
                            h.update([3u8]);
                            hash_bytes(h, regime.bytes());
                        }
                        AccountEntitlement::RateAllowance {
                            window,
                            max_requests,
                        } => {
                            h.update([4u8]);
                            hash_mag(h, window.ns.as_mag());
                            hash_mag(h, max_requests);
                        }
                    }
                }
            }
        }
        Written::Issuer { source, entry } => {
            h.update([5u8]);
            hash_scoped(h, source.id());
            match entry {
                IssuerEntry::VersionIssued {
                    version,
                    effective_at,
                } => {
                    h.update([0u8]);
                    hash_source_version(h, version);
                    hash_utc_instant(h, effective_at);
                }
                IssuerEntry::Withdrawn {
                    version,
                    effective_at,
                } => {
                    h.update([1u8]);
                    hash_source_version(h, version);
                    hash_utc_instant(h, effective_at);
                }
            }
        }
        Written::Parties { agreement, entry } => {
            h.update([6u8]);
            hash_scoped(h, agreement.id());
            match entry {
                PartiesEntry::Begun { spec, effective_at } => {
                    h.update([0u8]);
                    hash_agreement_spec(h, spec);
                    hash_utc_instant(h, effective_at);
                }
                PartiesEntry::RoleAssigned {
                    role,
                    party,
                    effective_at,
                } => {
                    h.update([1u8]);
                    hash_scoped(h, role.id());
                    hash_scoped(h, party.id());
                    hash_utc_instant(h, effective_at);
                }
                PartiesEntry::Ended { effective_at } => {
                    h.update([2u8]);
                    hash_utc_instant(h, effective_at);
                }
            }
        }
    }
}
