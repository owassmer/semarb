//! The world's logs: the mechanisms, and what each writes.
//!
//! The world is a set of independent mechanisms, each writing its own log under its own keys: a
//! publisher reporting a quantity, the holder of a power exercising it, a venue for a listing, a
//! rail, the keeper of an account, the issuer of a source, the parties to an agreement. These
//! are `History.lean`'s `Mechanism`, its `EntryKey` and its entry types, one constructor for one.
//!
//! This file holds the entries a counterparty writes, which are what a message can establish,
//! and the desk's own request, which a frame it sends establishes of what it asks. What arrived
//! and what the desk read are written by the desk's statements and the tape's structure, and
//! come with the view; so does an issuer's `issued` entry that carries a version's definitions,
//! which is the reader's and is built of the terms.
//!
//! What the types hold:
//!
//! - **An entry is what its writer wrote.** It holds no arrival order, no force and no time of
//!   use; those are the view's.
//! - **An occurrence is a mechanism and an entry of that mechanism's kind**, as one value
//!   (`Written`). A venue's log cannot hold a keeper's posting, because there is no value that
//!   says so.
//! - **A part the writer may leave unsaid is an `Opt`**, and unsaid is not zero, false or empty.
//! - **A number is bare where the subject's terms fix what it is in** (a venue's price and
//!   quantity), is of the asset the entry names where it names one (a posting's amount), and
//!   carries its unit where nothing else fixes it (a report, a fix, an attestation).
//! - **A liquidity role is a role** the venue's source names, never a flag, and it is said only
//!   where the venue says it.
//!
//! Where these differ from `History.lean`, it is because a venue's own message could not be
//! entered as written (each case met in the venues' documents, 2026-12-07):
//!
//! - **A book is updated in three ways, and an entry says which its venue wrote**: a level's
//!   quantity as it now stands, a change to a level's quantity, or an operation on a ranked row.
//!   The Lean has the first alone, so a venue that writes a change ("-54.00") could only be
//!   entered as a level of that size.
//! - **A statement of a book says how far it reaches, and a venue may hide its book or reset its
//!   rows.** Kalshi states its whole book, PMUS's markets socket its top levels, TWS the rows a
//!   request asks for; PMUS can state that it hides a book, and TWS that a client empties its rows
//!   and takes them again. The Lean's snapshot is the whole book, so a top could only be entered as
//!   a whole book nobody stated, and a hidden book or a reset as a book of no levels.
//! - **A fill has no route.** No venue states one. The route is the interest's, said when the
//!   desk opened it.
//! - **A report's value is a number in a unit, a code, or an instant.** A status a publisher
//!   announces is not a number, and entering one as 1 states a value nobody reported.
//! - **A venue states quantities that its own logs determine**: the last trade's price, the best
//!   bid, the volume traded, the interest open. That is what a ticker is. The Lean has such a
//!   statement for a keeper alone, so a last price could only be entered as a parameter of the
//!   listing, which is a term nobody set.
//! - **A listing's legs, and an amendment's, are said or not said.** A message that publishes
//!   a tick or a trading state and lists no legs has not said that the listing has none. The
//!   Lean has a list, whose empty value would state exactly that.

use alloc::vec::Vec;

use crate::instant::UtcInstant;
use crate::name::{
    Agreement, Asset, Interest, MarginGroup, Party, Protocol, Quantity, Role, Scoped, Source,
    State, Step,
};
use crate::num::{Mag, Q};
use crate::opt::Opt;
use crate::schema::{
    AccountEntitlement, AgreementSpec, Leg, Param, PostingTarget, ProvisionId, SourceVersion,
};
use crate::text::Text;
use crate::unit::UnitSpec;

/// An independent mechanism of the world, which writes its own log.
#[derive(Clone, PartialEq, Eq)]
pub enum Mechanism {
    /// A publisher reporting values of a quantity.
    Publisher { party: Party, quantity: Quantity },
    /// The holder of a power under a provision, exercising it on an agreement.
    Power {
        agreement: Agreement,
        provision: ProvisionId,
    },
    /// A venue, for a listing.
    Venue { listing: Agreement },
    /// A rail that moves an asset, under its agreement.
    Rail { rail_agreement: Agreement },
    /// The keeper of an account.
    Keeper { account: Agreement },
    /// The issuer of a source.
    Issuer { source: Source },
    /// The parties who constitute an agreement.
    Parties { agreement: Agreement },
    /// The desk, dispatching acts and doing its own work.
    Desk,
    /// The desk's receipt of records.
    Arrival,
    /// The desk's reading, checking and reconciling.
    Reader,
}

/// The key a writer files an entry under: its own identifier, and the instant and the sequence
/// number it states with it, where it states them. The order of arrival on the desk's tape is
/// no part of a key.
#[derive(Clone, PartialEq, Eq)]
pub struct EntryKey {
    pub id: Scoped,
    pub at_utc: Opt<UtcInstant>,
    pub seq: Opt<Mag>,
}

/// A side of a book, or of a trade's aggressor.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Buy,
    Sell,
}

/// One level of a resting book.
#[derive(Clone, PartialEq, Eq)]
pub struct BookLevel {
    pub price: Q,
    pub qty: Q,
}

/// How far a venue's statement of a book reaches on each side: every level it rests there, or
/// its best levels through the last one stated, where the venue gives only the top of its book
/// (a depth it fixes, or one the desk's request asks for). Beyond the last level of a top, what
/// rests is not said.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BookExtent {
    Whole,
    Top,
}

/// What one leg of a trade or a fill delivered.
#[derive(Clone, PartialEq, Eq)]
pub struct LegDelivery {
    pub instrument: Asset,
    pub signed_qty: Q,
    pub price: Opt<Q>,
}

/// A named number of an interest's step: the step's field, and what it holds.
#[derive(Clone, PartialEq, Eq)]
pub struct NamedNumber {
    pub quantity: Quantity,
    pub value: Q,
}

/// What a publisher says a quantity is.
#[derive(Clone, PartialEq, Eq)]
pub enum Reported {
    /// A number, in the unit the report states.
    Number { value: Q, unit: UnitSpec },
    /// One of the publisher's own codes for a state of the thing: a status, a category.
    Code { code: Scoped },
    /// An instant: when a thing is scheduled, or happened.
    Instant { at: UtcInstant },
}

/// What a publisher writes of a quantity.
#[derive(Clone, PartialEq, Eq)]
pub struct ReportEntry {
    pub reported: Reported,
    pub revises: Opt<Scoped>,
}

/// On what basis a claim's payout was fixed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FixBasis {
    Nominal,
    Fallback,
    Review,
}

/// What the holder of a power writes when it exercises it.
#[derive(Clone, PartialEq, Eq)]
pub enum ExerciseEntry {
    /// A claim's payout fixed. The label its source gives the result is kept apart from the
    /// value, and the basis it was fixed on and whether it is preliminary are each said only
    /// where the source says them.
    Fix {
        value: Q,
        unit: UnitSpec,
        basis: Opt<FixBasis>,
        preliminary: Opt<bool>,
        revises: Opt<Scoped>,
        result_label: Opt<Text>,
    },
    /// Holdings converted or extinguished.
    Convert {
        account: Agreement,
        units: Q,
        delivered_legs: Vec<LegDelivery>,
        cash_asset: Asset,
        cash_paid: Q,
    },
    /// Trading on the agreement halted, or resumed.
    Halt { halted: bool },
    /// A matched trade busted.
    Bust { trade_id: Scoped, reason: Text },
    /// Positions of a margin group liquidated.
    Liquidate {
        account: Agreement,
        margin_group: MarginGroup,
        closed_legs: Vec<LegDelivery>,
        proceeds_asset: Asset,
        proceeds: Q,
    },
    /// The agreement's parameters or legs amended. The legs are said only where the amendment
    /// speaks of them.
    Amend {
        updated_params: Vec<Param>,
        updated_legs: Opt<Vec<Leg>>,
    },
    /// The agreement terminated early.
    Terminate { effective_at: UtcInstant },
}

/// What a venue writes for a listing.
#[derive(Clone, PartialEq, Eq)]
pub enum VenueEntry {
    /// The resting book: each side's levels, as far as the extent the venue states.
    BookSnapshot {
        protocol: Protocol,
        bids: Vec<BookLevel>,
        asks: Vec<BookLevel>,
        extent: BookExtent,
    },
    /// The venue's statement that it hides the book: what rests is not shown, which is not a book
    /// of no levels and not a book the desk failed to read.
    BookHidden { protocol: Protocol },
    /// One level's quantity as it now stands, of which zero removes the level.
    LevelNow {
        protocol: Protocol,
        side: Side,
        price: Q,
        qty: Q,
    },
    /// One level's quantity changed by this much, of either sign.
    LevelChange {
        protocol: Protocol,
        side: Side,
        price: Q,
        by: Q,
    },
    /// A row put into a side's ranked rows at a position. The rows at and after it move one
    /// place on.
    RowInserted {
        protocol: Protocol,
        side: Side,
        position: Mag,
        price: Q,
        qty: Q,
    },
    /// The row at a position of a side's ranked rows, as it now stands.
    RowUpdated {
        protocol: Protocol,
        side: Side,
        position: Mag,
        price: Q,
        qty: Q,
    },
    /// The row at a position taken out of a side's ranked rows. The rows after it move one
    /// place back.
    RowDeleted {
        protocol: Protocol,
        side: Side,
        position: Mag,
    },
    /// Every ranked row stated before this is void, and the rows stated after it build the book
    /// again from none: the venue's statement that a client empties its copy and takes what
    /// follows. Not a statement that the book rests nothing.
    RowsReset { protocol: Protocol },
    /// A trade printed.
    Trade {
        protocol: Protocol,
        trade_id: Scoped,
        aggressor_side: Side,
        price: Q,
        qty: Q,
        /// What each leg delivered, where the print says. A print that lists no legs has not
        /// said that there are none.
        legs: Opt<Vec<LegDelivery>>,
    },
    /// A trade allotted to an interest and an account.
    Fill {
        interest: Interest,
        account: Agreement,
        liquidity_role: Opt<Role>,
        trade_id: Scoped,
        price: Q,
        qty: Q,
        delivered_legs: Opt<Vec<LegDelivery>>,
        spawned_interest: Opt<Interest>,
    },
    /// A step in the life of an interest.
    InterestStep {
        interest: Interest,
        protocol: Protocol,
        step: Step,
        account: Opt<Agreement>,
        fields: Vec<NamedNumber>,
        deadline: Opt<UtcInstant>,
        causing_act: Opt<Scoped>,
        spawned_interest: Opt<Interest>,
    },
    /// The venue's own statement of where an interest stands: the state of its protocol it is
    /// in, with the named numbers the venue states of it (filled, remaining, average price,
    /// fees). A statement of the state, not of the step that brought the interest there: one
    /// state may be reached by several steps. Filed under the interest at the venue's update
    /// time; whether it is terminal is its state's own flag in the protocol.
    InterestState {
        interest: Interest,
        protocol: Protocol,
        state: State,
        account: Opt<Agreement>,
        fields: Vec<NamedNumber>,
    },
    /// The venue's statement that two names are one interest's: the name the desk gave it (a
    /// client order id, known at the act) and the name the venue gave it (its order id), filed
    /// where a statement carries both. A fill or a read that names only the venue's name is the
    /// interest's under the desk's through it. The same pair stated again is the same entry; two
    /// names of the venue's for one of the desk's, or the reverse, disagree. Not a field of the
    /// interest's state: a state is where the interest stands, and this is what it is called.
    Alias { interest: Interest, alias: Interest },
    /// An act refused.
    Refusal {
        causing_act: Scoped,
        code: Text,
        reason: Text,
    },
    /// The listing's terms published or changed: the parameters the message says, its legs
    /// where the message says them, and the state of trading where it says that.
    ListingTerms {
        params: Vec<Param>,
        legs: Opt<Vec<Leg>>,
        trading_state: Opt<State>,
    },
    /// Terms the venue states of a governing agreement, such as an event or a series.
    AgreementTerms { params: Vec<Param> },
    /// The venue's own statement of a quantity of the listing that its logs determine, in
    /// what the listing's terms make that quantity.
    Attestation { projection: Quantity, value: Q },
}

/// What a rail writes: one step of a transfer.
#[derive(Clone, PartialEq, Eq)]
pub struct RailEntry {
    pub transfer_key: Scoped,
    pub from_account: Agreement,
    pub to_account: Agreement,
    pub asset: Asset,
    pub moved: Q,
    pub step: Step,
    pub causing_act: Opt<Scoped>,
}

/// What the keeper of an account writes.
#[derive(Clone, PartialEq, Eq)]
pub enum KeeperEntry {
    /// A posting to the balance or to an encumbrance, performing a term on a cause.
    Posting {
        term: ProvisionId,
        cause: Scoped,
        asset: Asset,
        target: PostingTarget,
        amount: Q,
        resulting_balance: Opt<Q>,
    },
    /// The keeper's own statement of a quantity of the account.
    Attestation {
        projection: Quantity,
        asset: Asset,
        valuation_basis: Quantity,
        value: Q,
        unit: UnitSpec,
        prospective_act: Opt<Scoped>,
    },
    /// The keeper's statement of what the account is entitled to.
    Entitlement { value: AccountEntitlement },
}

/// What the issuer of a source writes that a message can establish: a version issued, or
/// withdrawn. What a version says is the reader's to enter.
#[derive(Clone, PartialEq, Eq)]
pub enum IssuerEntry {
    VersionIssued {
        version: SourceVersion,
        effective_at: UtcInstant,
    },
    Withdrawn {
        version: SourceVersion,
        effective_at: UtcInstant,
    },
    /// A version a host served: the bytes its reply held, at the reply's instant. A fetch states
    /// what was being served then, and not when that version took effect; a later fetch serving
    /// other bytes is how an amendment shows.
    Served { version: SourceVersion },
}

/// What the parties to an agreement write.
#[derive(Clone, PartialEq, Eq)]
pub enum PartiesEntry {
    Begun {
        spec: AgreementSpec,
        effective_at: UtcInstant,
    },
    RoleAssigned {
        role: Role,
        party: Party,
        effective_at: UtcInstant,
    },
    Ended {
        effective_at: UtcInstant,
    },
}

/// What the desk's log holds: what a frame the desk sends asks of its origin, as the frame's row
/// reads it (`establish::requested`). One step of one protocol; on the interest the step acts
/// on, where it acts on one; for the account the origin acts for, where it acts for one; on a
/// listing and a side, where the frame names them; with the step's named numbers the frame says;
/// and with the terms the step asks the interest to have, each a parameter as a listing's are,
/// those the frame says. `History.lean`'s `DeskEntry`. The desk's own work has no kind of entry of its own: a read, a
/// computation bought from an origin, a transfer, are each a step of the origin's protocol.
#[derive(Clone, PartialEq, Eq)]
pub enum DeskEntry {
    Requested {
        protocol: Protocol,
        step: Step,
        interest: Opt<Interest>,
        account: Opt<Agreement>,
        listing: Opt<Agreement>,
        side: Opt<Side>,
        fields: Vec<NamedNumber>,
        terms: Vec<Param>,
    },
}

/// A counterparty's mechanism with an entry of its kind: `History.lean`'s `MechanismEntry`, as
/// the pairs that exist.
#[derive(Clone, PartialEq, Eq)]
pub enum Written {
    Publisher {
        party: Party,
        quantity: Quantity,
        entry: ReportEntry,
    },
    Power {
        agreement: Agreement,
        provision: ProvisionId,
        entry: ExerciseEntry,
    },
    Venue {
        listing: Agreement,
        entry: VenueEntry,
    },
    Rail {
        rail_agreement: Agreement,
        entry: RailEntry,
    },
    Keeper {
        account: Agreement,
        entry: KeeperEntry,
    },
    Issuer {
        source: Source,
        entry: IssuerEntry,
    },
    Parties {
        agreement: Agreement,
        entry: PartiesEntry,
    },
}

impl Written {
    /// The mechanism whose log this is an entry of.
    pub fn mechanism(&self) -> Mechanism {
        match self {
            Written::Publisher {
                party,
                quantity,
                entry: _,
            } => Mechanism::Publisher {
                party: party.clone(),
                quantity: quantity.clone(),
            },
            Written::Power {
                agreement,
                provision,
                entry: _,
            } => Mechanism::Power {
                agreement: agreement.clone(),
                provision: provision.clone(),
            },
            Written::Venue { listing, entry: _ } => Mechanism::Venue {
                listing: listing.clone(),
            },
            Written::Rail {
                rail_agreement,
                entry: _,
            } => Mechanism::Rail {
                rail_agreement: rail_agreement.clone(),
            },
            Written::Keeper { account, entry: _ } => Mechanism::Keeper {
                account: account.clone(),
            },
            Written::Issuer { source, entry: _ } => Mechanism::Issuer {
                source: source.clone(),
            },
            Written::Parties {
                agreement,
                entry: _,
            } => Mechanism::Parties {
                agreement: agreement.clone(),
            },
        }
    }
}

/// One occurrence in the world: a mechanism writing one entry under its writer's key.
#[derive(Clone, PartialEq, Eq)]
pub struct Occurrence {
    pub key: EntryKey,
    pub written: Written,
}

#[cfg(test)]
mod tests {
    //! Claims about entries, on names only this crate can give.

    use super::{EntryKey, KeeperEntry, Mechanism, Occurrence, Written};
    use crate::name::{Agreement, Asset, Scoped};
    use crate::num::{Mag, Q};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Digest, PostingTarget, ProvisionId};
    use crate::text::Text;

    fn scoped(code: &str) -> Scoped {
        Scoped::of(b"a registry", code.as_bytes())
    }

    fn posting(amount: Q, resulting_balance: Opt<Q>) -> KeeperEntry {
        KeeperEntry::Posting {
            term: ProvisionId {
                source: crate::name::Source::of(scoped("a fee schedule")),
                locator: Text::from_bytes(b"section 2"),
            },
            cause: scoped("a fill"),
            asset: Asset::of(scoped("USD")),
            target: PostingTarget::Balance,
            amount,
            resulting_balance,
        }
    }

    /// A balance the keeper did not state is not a balance of zero.
    #[test]
    fn unsaid_is_not_zero() {
        let unsaid = posting(Q::one(), Opt::None);
        let zero = posting(Q::one(), Opt::Some { value: Q::zero() });
        assert!(unsaid != zero);
        assert!(unsaid == posting(Q::one(), Opt::None));
    }

    /// An occurrence's mechanism is the one its entry is of.
    #[test]
    fn an_entry_is_of_its_mechanism() {
        let account = Agreement::of(scoped("an account"));
        let occurrence = Occurrence {
            key: EntryKey {
                id: scoped("posting 1"),
                at_utc: Opt::None,
                seq: Opt::Some {
                    value: Mag::from_u64(7),
                },
            },
            written: Written::Keeper {
                account: account.clone(),
                entry: posting(Q::one(), Opt::None),
            },
        };
        assert!(occurrence.written.mechanism() == Mechanism::Keeper { account });
        let other = Agreement::of(scoped("another account"));
        assert!(occurrence.written.mechanism() != Mechanism::Keeper { account: other });
    }

    #[test]
    fn a_digest_is_thirty_two_bytes() {
        assert!(Digest::from_bytes(&[7u8; 32]).is_some());
        assert!(Digest::from_bytes(&[7u8; 31]).is_none());
        assert!(Digest::from_bytes(&[7u8; 33]).is_none());
        assert!(Digest::from_bytes(&[]).is_none());
        let digest = Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest");
        assert_eq!(digest.bytes(), &[7u8; 32]);
    }

    #[test]
    fn a_span_starts_at_or_before_its_stop() {
        let n = Mag::from_u64;
        assert!(ByteSpan::of(n(3), n(9)).is_some());
        assert!(ByteSpan::of(n(9), n(9)).is_some());
        assert!(ByteSpan::of(n(10), n(9)).is_none());
    }
}
