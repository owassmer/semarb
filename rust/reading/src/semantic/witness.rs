//! A reader edition's witness: real settled markets of each family whose fixing a publisher's
//! series settles, with every whole-second value the publisher stated over their windows,
//! recorded once and shipped beside the edition's document index, pinned by its SHA-256 in the
//! edition's manifest ([`crate::semantic::native`]).
//!
//! A fresh tape holds no window of a settlement that came before it, so its fold read no fixing
//! until a family settled on it. The witness is folded before the tape's first receipt
//! ([`crate::semantic::live::SystemOne::witness`]): each family's settlements are trials of its
//! windows from the start, and every listing of the family reads the term they leave at its own
//! instant. It is evidence, as a tape's own receipts are: the venue's replies decoded as the
//! venue's declarations read them, and the publisher's values as the venue relayed them.
use crate::semantic::observed::Carried;
use view::encoding::Encoded;
use view::{Event, Stamp};

/// The form a witness is written in, and its name in the bytes.
pub const WITNESS_FORMAT: &str = "semarb/system-one/witness/v1";

/// A witness's parts as its bytes state them: its form, sources, frames and carried values.
type Parts = (String, Vec<String>, Vec<(Stamp, Vec<Event>)>, Carried);

pub struct Witness {
    /// Where each part was recorded: tapes, and the venue requests that served the replies.
    pub sources: Vec<String>,
    /// Each frame's events as the declarations in force decoded them, in the order folded.
    pub frames: Vec<(Stamp, Vec<Event>)>,
    /// The publisher values of every window the settlements were tried against.
    pub carried: Carried,
}

impl Witness {
    /// Its bytes, exactly.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        (WITNESS_FORMAT.to_owned(), self.sources.clone(), self.frames.clone(), self.carried.clone()).encode(&mut out);
        out
    }

    /// A witness from its bytes; bytes of another form are refused.
    pub fn read(bytes: &[u8]) -> Result<Self, String> {
        let (form, sources, frames, carried): Parts =
            view::encoding::decode_all(bytes).map_err(|e| format!("witness: {e}"))?;
        if form != WITNESS_FORMAT {
            return Err(format!("a witness of form {form}, not {WITNESS_FORMAT}"));
        }
        Ok(Self { sources, frames, carried })
    }
}
