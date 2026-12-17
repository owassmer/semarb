//! A reader edition's witness: real settled venue replies of every family whose fixing a
//! publisher's series settles, stored as raw venue payloads (never encoded `view::Event`s, so
//! encoding changes never break a pinned pack) together with the publisher values covering their
//! windows, pinned by SHA-256 in the edition's manifest ([`crate::semantic::native`]).
//!
//! At open, the caller decodes each raw reply under the build's own venue declarations and folds
//! it in a scratch [`crate::semantic::live::SystemOne`] before receipt 0, keeping only its
//! [`crate::semantic::observed::Observed`]. Every family's settlements are trials from the tape's
//! first receipt, and witnessed markets are never listed or published.
use crate::semantic::observed::Carried;
use view::encoding::Encoded;
use view::Stamp;

/// Decode one raw venue reply `(origin, channel, seq, payload)` into canonical `view::Event`s.
pub type FrameDecoder<'a> = dyn FnMut(&str, &str, u64, &[u8]) -> Result<Vec<view::Event>, String> + 'a;

/// The form a raw-reply witness is written in, and its name in the bytes.
pub const WITNESS_FORMAT: &str = "semarb/system-one/witness/v2";

/// One raw venue reply carried by a witness: its origin, channel, recorded stamp, and raw payload.
#[derive(Clone, PartialEq, Eq)]
pub struct RawFrame {
    pub origin: String,
    pub channel: String,
    pub stamp: Stamp,
    pub payload: Vec<u8>,
}

type RawTuple = (String, String, Stamp, Vec<u8>);
type Parts = (String, Vec<String>, Vec<RawTuple>, Carried);

pub struct Witness {
    /// Where each part was recorded: tapes and venue requests that served the replies.
    pub sources: Vec<String>,
    /// Each raw reply in the order folded, decoded at open under the edition's own declarations.
    pub frames: Vec<RawFrame>,
    /// The publisher values of every window the settlements were tried against.
    pub carried: Carried,
}

impl Witness {
    /// Its bytes, exactly.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let raw: Vec<RawTuple> = self
            .frames
            .iter()
            .map(|f| (f.origin.clone(), f.channel.clone(), f.stamp, f.payload.clone()))
            .collect();
        (WITNESS_FORMAT.to_owned(), self.sources.clone(), raw, self.carried.clone()).encode(&mut out);
        out
    }

    /// A witness from its bytes; bytes of another form are refused.
    pub fn read(bytes: &[u8]) -> Result<Self, String> {
        let (form, sources, raw, carried): Parts =
            view::encoding::decode_all(bytes).map_err(|e| format!("witness: {e}"))?;
        if form != WITNESS_FORMAT {
            return Err(format!("a witness of form {form}, not {WITNESS_FORMAT}"));
        }
        let frames = raw
            .into_iter()
            .map(|(origin, channel, stamp, payload)| RawFrame {
                origin,
                channel,
                stamp,
                payload,
            })
            .collect();
        Ok(Self { sources, frames, carried })
    }
}
