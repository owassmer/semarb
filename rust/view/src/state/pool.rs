//! Why a pool is not established: the step of the conservation law (ACCEPTANCE B2) that does
//! not hold, with the figures it compared, as the law's own walk finds it
//! ([`super::View::pool_cause`]). There is one walk; the verdict and the cause are two readings
//! of where it stops.
use exact::num::Q;

/// The first step of the conservation law that does not hold for a pool.
#[derive(Clone, PartialEq, Eq)]
pub enum PoolCause {
    /// The venue has stated no total cash for the pool.
    NoStatement,
    /// Its listings settle by a delivery the desk cannot establish.
    PhysicalDelivery(&'static str),
    /// The account's own records contradict each other.
    Conflict,
    /// No word names the origin: custody has not begun.
    NoCustody,
    /// No statement of total cash since custody began places every posting: how many there are,
    /// and the postings the latest of them does not place.
    NoOpening {
        statements: usize,
        unplaced: Vec<String>,
    },
    /// The opening statement's source is not retained.
    OpeningSourceMissing { opening: u64 },
    /// A total stated after the opening is not the one before it plus the postings between.
    Unexplained(Box<Unexplained>),
    /// Two postings since the opening apply one term to one occurrence.
    DuplicateApplication,
    /// A posting since the opening does not hold to the term that governs it.
    Posting { id: String, amount: Q },
    /// A settlement since the opening has no cash applied to it.
    SettlementUnapplied,
    /// The positions are not established from their opening inventory.
    Positions,
}

/// A total the postings do not explain: the statement before it (or the opening), the postings
/// received between the two, the figure they give, the figure the venue states, and the
/// difference, stated less expected.
#[derive(Clone, PartialEq, Eq)]
pub struct Unexplained {
    pub opening: u64,
    /// The cut the unexplained total was received at.
    pub cut: u64,
    pub previous: Q,
    pub postings: Vec<(String, Q)>,
    pub expected: Q,
    pub stated: Q,
    pub difference: Q,
}
