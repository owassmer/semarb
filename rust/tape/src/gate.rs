//! The one use of the right to put an act's bytes on the wire.
//!
//! The custodian may write an act's bytes only after the act's tie is with the drive
//! ([`receipt::Synced`](crate::receipt::Synced)) and its own fold has given the tie as eligible at
//! its place. What it holds then is a right with two uses, and it spends exactly one of them:
//!
//! - an attempt: the transport takes a reading after its last wait, the right is judged at that
//!   reading, and on a permit the transport enters the write at once;
//! - a withhold: the act is ruled out before any byte leaves, either because the right was not
//!   permitted at the reading or because the transport found it could not enter the write, and
//!   said why.
//!
//! The right is its maker's: it is built from the tie's witness and the verdict, which the
//! transport never sees. The transport that writes takes it as a [`Gate`] and spends it by value,
//! so a right is asked once and answers once, and whatever it answers goes back to its maker to be
//! stated on the tape.

use crate::record::Stamp;

/// A right to enter one write, spent by exactly one of its two uses.
///
/// A right is spent by its use, and so cannot be asked twice:
///
/// ```compile_fail,E0382
/// use tape::gate::Gate;
/// use tape::record::Stamp;
///
/// struct Right;
///
/// impl Gate for Right {
///     type Permit = Stamp;
///     type Withheld = ();
///     fn permit(self, reading: Stamp) -> Result<Stamp, ()> {
///         Ok(reading)
///     }
///     fn withhold(self, _reason: String) {}
/// }
///
/// let right = Right;
/// let _ = right.permit(tape::this_run::now());
/// right.withhold("the stream ended".to_owned());
/// ```
///
/// One use of it is all there is:
///
/// ```
/// use tape::gate::Gate;
/// use tape::record::Stamp;
///
/// struct Right;
///
/// impl Gate for Right {
///     type Permit = Stamp;
///     type Withheld = ();
///     fn permit(self, reading: Stamp) -> Result<Stamp, ()> {
///         Ok(reading)
///     }
///     fn withhold(self, _reason: String) {}
/// }
///
/// let right = Right;
/// let _ = right.permit(tape::this_run::now());
/// ```
pub trait Gate {
    /// What a permitted attempt gives back to the right's maker: what its statement of the
    /// attempt carries, the reading the write was permitted at among it.
    type Permit;
    /// What a right spent without a write gives back: why no byte left.
    type Withheld;

    /// Judge the write at `reading`, taken after the transport's last wait. On `Ok` the transport
    /// enters the write at once; on `Err` it writes no byte.
    fn permit(self, reading: Stamp) -> Result<Self::Permit, Self::Withheld>;

    /// Spend the right without a write: before taking its reading, the transport found it cannot
    /// enter the write (its stream ended, or the connection that was to carry it failed), for the
    /// reason it gives in its own words.
    fn withhold(self, reason: String) -> Self::Withheld;
}
