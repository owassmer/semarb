//! A desk's frozen settlement forecast. The custodian marks the statement on the same tape
//! that subsequently carries the resolution. A forecast is never an instruction.

use exact::description::Code;
use exact::num::{Mag, PosMag, PosQ, Sign, Q};
use exact::terms::FixedUnder;
use exact::text::Text;
use tape::encoding::{put_varint, Fault, In, Out};
use tape::record::{Cut, Digest, Seq};
use tape::source::Source;

pub const CHANNEL: &str = "desk/payout-forecast";

#[derive(Clone, PartialEq, Eq)]
pub struct Target {
    pub listing: Code,
    pub under: FixedUnder,
    pub asset: Code,
}

pub struct Forecast {
    pub source: Source,
    pub issued: Cut,
    pub fitted: Option<Cut>,
    pub weights: Digest,
    pub target: Target,
    /// Last custodian wall-clock nanosecond at which a fix is in the forecast's horizon.
    pub through_wall_ns: u64,
    pub whole: PosQ,
    /// Nominal, fallback and review, each in nothing, part, whole order.
    pub law: [Q; 9],
}

impl Forecast {
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_cut(&mut out, self.issued);
        match self.fitted {
            Some(fitted) => {
                out.put_byte(1);
                put_cut(&mut out, fitted);
            }
            None => out.put_byte(0),
        }
        out.put_bytes(&self.weights.0);
        put_code(&mut out, &self.target.listing);
        put_text(&mut out, &self.target.under.source);
        put_text(&mut out, &self.target.under.locator);
        put_code(&mut out, &self.target.asset);
        put_varint(&mut out, self.through_wall_ns);
        put_q(&mut out, &self.whole.to_q());
        for p in &self.law {
            put_q(&mut out, p);
        }
        out.put_bytes(&self.source.bytes());
        out
    }

    pub fn of(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let issued = cut(&mut input)?;
        let fitted = match input.byte()? {
            0 => None,
            1 => Some(cut(&mut input)?),
            tag => return Err(Fault::Tag(tag)),
        };
        if issued.next == Seq(0)
            || fitted.is_some_and(|cut| cut.next == Seq(0) || cut.next > issued.next)
        {
            return Err(Fault::Order);
        }
        let weights = input.digest()?;
        let target = Target {
            listing: code(&mut input)?,
            under: FixedUnder {
                source: read_text(&mut input)?,
                locator: read_text(&mut input)?,
            },
            asset: code(&mut input)?,
        };
        let through_wall_ns = input.varint()?;
        let Q::Of { sign: Sign::Pos, size: whole } = q(&mut input)? else {
            return Err(Fault::Number);
        };
        let mut law = std::array::from_fn(|_| Q::zero());
        for p in &mut law {
            *p = q(&mut input)?;
        }
        if law.iter().fold(Q::zero(), |sum, p| sum.add(p)) != Q::one() {
            return Err(Fault::Number);
        }
        let source = Source::of(input.rest())?;
        Ok(Self { source, issued, fitted, weights, target, through_wall_ns, whole, law })
    }
}

fn put_cut(out: &mut Vec<u8>, cut: Cut) {
    put_varint(out, cut.next.0);
    out.put_bytes(&cut.digest.0);
}

fn cut(input: &mut In<'_>) -> Result<Cut, Fault> {
    Ok(Cut { next: Seq(input.varint()?), digest: input.digest()? })
}

fn put_text(out: &mut Vec<u8>, text: &Text) {
    put_varint(out, u64::try_from(text.bytes().len()).expect("a length in memory fits 64 bits"));
    out.put_bytes(text.bytes());
}

fn read_text(input: &mut In<'_>) -> Result<Text, Fault> {
    let len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
    Ok(Text::from_bytes(input.take(len)?))
}

fn put_code(out: &mut Vec<u8>, code: &Code) {
    put_text(out, &code.registry);
    put_text(out, &code.code);
}

fn code(input: &mut In<'_>) -> Result<Code, Fault> {
    Ok(Code { registry: read_text(input)?, code: read_text(input)? })
}

fn put_mag(out: &mut Vec<u8>, m: &Mag) {
    put_varint(out, u64::try_from(m.limb_len()).expect("a count in memory fits 64 bits"));
    for i in 0..m.limb_len() {
        put_varint(out, m.limb_at(i));
    }
}

fn mag(input: &mut In<'_>) -> Result<Mag, Fault> {
    let len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
    if len > input.bytes.len() {
        return Err(Fault::Short);
    }
    let mut limbs = Vec::new();
    for _ in 0..len {
        limbs.push(input.varint()?);
    }
    if limbs.last() == Some(&0) {
        return Err(Fault::Number);
    }
    Ok(Mag::from_limbs(limbs))
}

fn put_q(out: &mut Vec<u8>, q: &Q) {
    match q {
        Q::Zero => put_varint(out, 0),
        Q::Of { sign: Sign::Pos, size } => {
            put_mag(out, size.numer().as_mag());
            put_mag(out, size.denom().as_mag());
        }
        Q::Of { sign: Sign::Neg, .. } => unreachable!("a forecast uses nonnegative amounts"),
    }
}

fn q(input: &mut In<'_>) -> Result<Q, Fault> {
    let numer = mag(input)?;
    if numer.is_zero() {
        return Ok(Q::zero());
    }
    let denom = PosMag::from_mag(mag(input)?).ok_or(Fault::Number)?;
    let value = Q::from_ratio(Sign::Pos, numer.clone(), denom.clone());
    match &value {
        Q::Of { size, .. } if size.numer().as_mag() == &numer && size.denom() == &denom => Ok(value),
        _ => Err(Fault::Number),
    }
}
