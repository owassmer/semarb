//! The one use of the right to put an act's bytes on the wire.
//!
//! The custodian may write an act's bytes only after the act's tie is with the drive
//! ([`receipt::Synced`](crate::receipt::Synced)) and its own fold has given the tie as eligible at
//! its place. What it holds then is a right with two uses, and it spends exactly one of them:
//!
//! - an attempt: after its last wait the transport enters the write on its stream
//!   ([`receipt::Stream::enter`](crate::receipt::Stream::enter)), which the run does not stop
//!   while it is held, and takes a reading of the run's own clock within that entry, a
//!   [`Reading`] that only such an entry makes and that names its tape and run; the right is
//!   judged at that reading, a reading of another run's stream refused, and on a permit the
//!   transport enters the write at once;
//! - a withhold: the act is ruled out before any byte leaves, either because the right was not
//!   permitted at the reading or because the transport found it could not enter the write, and
//!   said why.
//!
//! The right is its maker's: it is built from the tie's witness and the verdict, which the
//! transport never sees. The transport that writes takes it as a [`Gate`] and spends it by value,
//! so a right is asked once and answers once, and whatever it answers goes back to its maker to be
//! stated on the tape.

use crate::receipt::Reading;

/// A right to enter one write, spent by exactly one of its two uses.
///
/// A right is spent by its use, and so cannot be used twice:
///
/// ```compile_fail,E0382
/// use tape::gate::Gate;
/// use tape::receipt::Reading;
///
/// struct Right;
///
/// impl Gate for Right {
///     type Permit = ();
///     type Withheld = ();
///     fn permit(self, reading: Reading<'_>) -> Result<(), ()> {
///         Ok(())
///     }
///     fn withhold(self, _reason: String) {}
/// }
///
/// let right = Right;
/// right.withhold("the stream ended".to_owned());
/// right.withhold("the stream ended".to_owned());
/// ```
///
/// One use of it is all there is:
///
/// ```
/// use tape::gate::Gate;
/// use tape::receipt::Reading;
///
/// struct Right;
///
/// impl Gate for Right {
///     type Permit = ();
///     type Withheld = ();
///     fn permit(self, reading: Reading<'_>) -> Result<(), ()> {
///         Ok(())
///     }
///     fn withhold(self, _reason: String) {}
/// }
///
/// let right = Right;
/// right.withhold("the stream ended".to_owned());
/// ```
pub trait Gate {
    /// What a permitted attempt gives back to the right's maker: what its statement of the
    /// attempt carries, the reading the write was permitted at among it.
    type Permit;
    /// What a right spent without a write gives back: why no byte left.
    type Withheld;

    /// Judge the write at `reading`, taken after the transport's last wait within a write entered
    /// on the stream that is to carry it. A right judges only a reading of its own tape and run.
    /// On `Ok` the transport enters the write at once; on `Err` it writes no byte.
    fn permit(self, reading: Reading<'_>) -> Result<Self::Permit, Self::Withheld>;

    /// Spend the right without a write: before taking its reading, the transport found it cannot
    /// enter the write (its stream ended, or the connection that was to carry it failed), for the
    /// reason it gives in its own words.
    fn withhold(self, reason: String) -> Self::Withheld;
}
