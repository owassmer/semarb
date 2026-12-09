//! The schema: what an entry of the world's logs is built from.
//!
//! These are `Schema.lean`'s types, one for one, for the part of the schema an entry holds: a
//! source's version and a passage of it, a leg, a parameter, an agreement's specification, a
//! route, where a posting lands, an account's entitlement. Nothing here names a venue, an asset
//! class or a wire format; each enters as rows of these types.
//!
//! What a term says (a provision's conduct, a protocol's states and steps) is the rest of
//! `Schema.lean`, and comes with the laws that read it.
//!
//! Where a type here differs from the Lean, it is to hold by its form what the Lean holds by a
//! proof beside the value:
//!
//! - a leg's ratio is a sign and a positive rational, which is `ratio ≠ 0`;
//! - a digest is made only from 32 bytes, which is `bytes.length = 32`;
//! - a span is made only with its start at or before its stop;
//! - a duration is a `PosMag` of nanoseconds, which is `0 < ns`.
//!
//! And one thing a venue's own catalog states that the Lean's parameter cannot hold: a term that
//! is a flag (an event's markets are mutually exclusive, or are not). Entered as a number it would
//! be a 0 or a 1 nobody wrote, so `ParamValue` has `Flag` (met in Kalshi's events, 2026-12-07).
//! And a term that names another agreement the listing is under: a Kalshi market's event, an
//! event's series. The Lean's parameter names an asset or a quantity, and an event is neither,
//! so `ParamValue` has `Agreement` (met in Kalshi's markets and events, 2026-12-09).
//!
//! And a string the Lean reads in a law is a name here: a parameter is named by a `Quantity`.
//! A string no law reads (a locator as its issuer wrote it, a fee tier's label) is `Text`.

use alloc::vec::Vec;

use crate::instant::UtcInstant;
use crate::name::{Agreement, Asset, Quantity, Source};
use crate::num::{Mag, PosMag, PosQ, Sign, Q};
use crate::text::Text;

/// A SHA-256 digest: 32 bytes. `Schema.lean`'s `Digest`.
#[derive(Clone, PartialEq, Eq)]
pub struct Digest {
    bytes: Text,
}

impl Digest {
    /// These bytes as a digest, where there are 32 of them.
    pub fn from_bytes(bytes: &[u8]) -> Option<Digest> {
        if bytes.len() == 32 {
            Some(Digest {
                bytes: Text::from_bytes(bytes),
            })
        } else {
            None
        }
    }

    pub fn bytes(&self) -> &[u8] {
        self.bytes.bytes()
    }

    /// The digest 64 lowercase hexadecimal digits are, each byte as two digits, the high one
    /// first; where they are that and nothing else.
    pub fn from_lower_hex(written: &[u8]) -> Option<Digest> {
        if written.len() != 64 {
            return None;
        }
        let mut bytes: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < 32 {
            match hex_pair(written[2 * i], written[2 * i + 1]) {
                Some(byte) => {
                    bytes.push(byte);
                    i += 1;
                }
                None => return None,
            }
        }
        Digest::from_bytes(&bytes)
    }

    /// The digest's 64 lowercase hexadecimal digits, each byte as two, the high one first.
    pub fn lower_hex(&self) -> Vec<u8> {
        let bytes = self.bytes();
        let mut written: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < bytes.len() {
            written.push(hex_digit(bytes[i] / 16));
            written.push(hex_digit(bytes[i] % 16));
            i += 1;
        }
        written
    }
}

/// The value of a lowercase hexadecimal digit.
fn hex_value(byte: u8) -> Option<u8> {
    if byte < 48 {
        None
    } else if byte <= 57 {
        Some(byte - 48)
    } else if byte < 97 {
        None
    } else if byte <= 102 {
        Some(byte - 87)
    } else {
        None
    }
}

/// The byte two hexadecimal digits are.
fn hex_pair(high: u8, low: u8) -> Option<u8> {
    match hex_value(high) {
        Some(sixteens) => match hex_value(low) {
            Some(ones) => Some(sixteens * 16 + ones),
            None => None,
        },
        None => None,
    }
}

/// The lowercase hexadecimal digit of a number under sixteen. Half a byte is under sixteen, and
/// of such a number the remainder taken here is the number.
fn hex_digit(half: u8) -> u8 {
    if half < 10 {
        48 + half
    } else {
        87 + half % 16
    }
}

/// One version of a source: the source, and the digest of the version's exact bytes.
#[derive(Clone, PartialEq, Eq)]
pub struct SourceVersion {
    pub source: Source,
    pub digest: Digest,
}

/// A run of bytes within a source version, from `start` up to `stop`.
#[derive(Clone, PartialEq, Eq)]
pub struct ByteSpan {
    start: Mag,
    stop: Mag,
}

impl ByteSpan {
    /// The span from `start` up to `stop`, where `start` is not after `stop`.
    pub fn of(start: Mag, stop: Mag) -> Option<ByteSpan> {
        match stop.minus(&start) {
            Some(_) => Some(ByteSpan { start, stop }),
            None => None,
        }
    }

    pub fn start(&self) -> &Mag {
        &self.start
    }

    pub fn stop(&self) -> &Mag {
        &self.stop
    }
}

/// A passage: a span of one version of a source.
#[derive(Clone, PartialEq, Eq)]
pub struct Passage {
    pub version: SourceVersion,
    pub span: ByteSpan,
}

/// What a provision is called across the versions of its source: the source, and the issuer's
/// own locator for it, as written.
#[derive(Clone, PartialEq, Eq)]
pub struct ProvisionId {
    pub source: Source,
    pub locator: Text,
}

/// One leg of a combination or a package: an instrument, and how much of it to one unit of the
/// whole, which is not zero.
#[derive(Clone, PartialEq, Eq)]
pub struct Leg {
    pub instrument: Asset,
    pub sign: Sign,
    pub ratio: PosQ,
}

/// What a parameter of an agreement holds.
#[derive(Clone, PartialEq, Eq)]
pub enum ParamValue {
    Scalar {
        value: Q,
    },
    Instant {
        value: UtcInstant,
    },
    Asset {
        asset: Asset,
    },
    Quantity {
        quantity: Quantity,
    },
    Flag {
        value: bool,
    },
    Legs {
        items: Vec<Leg>,
    },
    /// Another agreement the listing is under, by its name: the event a market is listed in,
    /// the series an event belongs to.
    Agreement {
        agreement: Agreement,
    },
    /// A document the listing's terms name, by its name: a series' contract terms, the filing
    /// that certifies its product. A document is a source, whose versions are read; it is no
    /// agreement the listing is under.
    Source {
        source: Source,
    },
    /// A named source whose passage the writer states in the message itself.
    Inline {
        source: Source,
        text: Text,
    },
}

/// A parameter of an agreement: the quantity it is, by name, and what it holds.
#[derive(Clone, PartialEq, Eq)]
pub struct Param {
    pub quantity: Quantity,
    pub value: ParamValue,
}

/// What an agreement is: the source that constitutes it, its parameters, and its legs, of which
/// an agreement on one instrument has none.
#[derive(Clone, PartialEq, Eq)]
pub struct AgreementSpec {
    pub agreement: Agreement,
    pub constituting_source: Source,
    pub params: Vec<Param>,
    pub legs: Vec<Leg>,
}

/// The agreements an act passes through, from an account to a listing.
#[derive(Clone, PartialEq, Eq)]
pub struct Route {
    pub account: Agreement,
    pub agreements: Vec<Agreement>,
    pub listing: Agreement,
}

/// Where a posting lands: the free balance, or an encumbrance held for a purpose.
#[derive(Clone, PartialEq, Eq)]
pub enum PostingTarget {
    Balance,
    Encumbrance { purpose: ProvisionId },
}

/// A length of time that is not nothing, in nanoseconds.
#[derive(Clone, PartialEq, Eq)]
pub struct PosDuration {
    pub ns: PosMag,
}

/// When a term's parameters and an account's entitlements are taken: as of the cause, or as of
/// the opening of the interest.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ValuationRule {
    AsOfCause,
    AsOfInterestOpening,
}

/// How an account nets opposite holdings, as its keeper states.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NettingMode {
    Gross,
    EventNetting,
    SubaccountNetting,
}

/// What an account is entitled to, as its keeper states it.
#[derive(Clone, PartialEq, Eq)]
pub enum AccountEntitlement {
    Netting {
        mode: NettingMode,
        fixed_at: ValuationRule,
    },
    FeeTier {
        tier: Text,
    },
    BalancePrecision {
        asset: Asset,
        quantum: PosQ,
    },
    MarginRegime {
        regime: Text,
    },
    RateAllowance {
        window: PosDuration,
        max_requests: Mag,
    },
}

/// A code in a registry, as a provision or payout cites one.
#[derive(Clone, PartialEq, Eq)]
pub struct Code {
    pub registry: Text,
    pub code: Text,
}

/// A passage of a version of a source, as a provision or payout cites one.
#[derive(Clone, PartialEq, Eq)]
pub struct Citation {
    pub source: Code,
    pub version: Digest,
    pub span: ByteSpan,
}

/// The side of an order or resting book level.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Buy,
    Sell,
}

/// One level of a resting order book.
#[derive(Clone, PartialEq, Eq)]
pub struct BookLevel {
    pub price: Q,
    pub qty: Q,
}

/// How far a venue's statement of a book reaches on each side.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BookExtent {
    Full,
    Top,
}

/// The contractual basis on which a claim's payout was fixed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FixBasis {
    Nominal,
    Fallback,
    Review,
}
