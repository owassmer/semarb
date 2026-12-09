//! Canonical domain events emitted by typed venue/source decoders and folded into [`crate::View`].

use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Digest, FixBasis, Leg, Param, Side};
use exact::unit::UnitSpec;

/// Host receipt clock stamp accompanying each event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stamp {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

/// One typed domain occurrence across every connected venue, external primary source, and desk act.
#[derive(Clone, PartialEq, Eq)]
pub enum Event {
    /// A venue or publisher declares a tradable listing with its governing parameters and legs.
    ListingDeclared {
        listing: Agreement,
        constituting_source: Source,
        params: Vec<Param>,
        legs: Vec<Leg>,
    },
    /// Shared governing terms on a parent agreement (e.g. Kalshi series or event) above listings.
    AgreementTerms {
        agreement: Agreement,
        params: Vec<Param>,
    },
    /// Full or top-of-book snapshot for a listing.
    BookSnapshot {
        origin: String,
        listing: Agreement,
        extent: BookExtent,
        bids: Vec<BookLevel>,
        asks: Vec<BookLevel>,
        sequence: Option<u64>,
    },
    /// Incremental price-level quantity delta for a listing.
    BookDelta {
        origin: String,
        listing: Agreement,
        side: Side,
        price: Q,
        delta_qty: Q,
        sequence: Option<u64>,
    },
    /// Public trade print on a listing.
    TradePrint {
        origin: String,
        listing: Agreement,
        side: Option<Side>,
        price: Q,
        qty: Q,
        trade_id: String,
    },
    /// Official payout determination or settlement fix for a listing.
    Determination {
        listing: Agreement,
        value: Q,
        unit: UnitSpec,
        basis: Option<FixBasis>,
        label: String,
        preliminary: bool,
    },
    /// Authoritative external measurement or index tick (CF Benchmarks, BLS, NWS, SEC, NTP).
    Report {
        party: Party,
        quantity: Quantity,
        period: String,
        value: Q,
        unit: UnitSpec,
        valid_at: Option<UtcInstant>,
    },
    /// Keeper balance attestation for an account and asset.
    BalanceAttested {
        origin: String,
        account: String,
        asset: Asset,
        balance: Q,
        available: Q,
        hold: Q,
    },
    /// One signed cash posting (fill debit/credit, fee, settlement, rebate, deposit, withdrawal).
    CashPosting {
        origin: String,
        account: String,
        asset: Asset,
        posting_id: String,
        amount: Q,
        kind: String,
        effective_at: Option<UtcInstant>,
    },
    /// One confirmed execution fill on an order.
    Fill {
        origin: String,
        account: String,
        listing: Agreement,
        order_id: String,
        trade_id: String,
        side: Side,
        price: Q,
        qty: Q,
        fee: Q,
    },
    /// Authoritative order state update from a venue.
    OrderState {
        origin: String,
        account: String,
        listing: Agreement,
        order_id: String,
        client_order_id: String,
        side: Side,
        limit: Q,
        qty: Q,
        filled: Q,
        terminal: bool,
        status: String,
    },
    /// An issuer served exact bytes of a governing source document identified by SHA-256 digest.
    SourceServed {
        source: Source,
        digest: Digest,
    },
    /// Operator maintenance state transition invalidating open books on that origin.
    Maintenance {
        origin: String,
        active: bool,
    },
    /// Operator authorization word binding the worst-case loss cap for a live run.
    WordStated {
        bound_asset: Asset,
        bound_loss: Q,
        acting: Vec<String>,
    },
    /// Durable order intent recorded (`F_FULLFSYNC`) before leaving the wire.
    OrderSubmitted {
        client_order_id: String,
        origin: String,
        account: String,
        asset: Asset,
        worst_debit: Q,
        worst_loss: Q,
    },
    /// Outcome recorded after attempting or withholding an `OrderSubmitted`.
    OrderDispatched {
        client_order_id: String,
        sent: bool,
    },
    /// Prospective forecast recorded before the listing's settlement determination.
    ForecastIssued {
        cut: u64,
        listing: Agreement,
        probabilities: Vec<Q>,
    },
}

/// Ordered byte key for indexing `exact::name::Scoped` identifiers in `BTreeMap`s.
pub fn scoped_key(id: &Scoped) -> (Vec<u8>, Vec<u8>) {
    (id.registry().to_vec(), id.code().to_vec())
}
