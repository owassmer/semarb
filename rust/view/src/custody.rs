//! Plane 1 Custody pin record and Plane 3 `catalog` socket protocol envelope.
//!
//! [`PinListing`] is the single canonical wire type shared verbatim between:
//! 1. Plane 3's mode-`0600` `catalog` Unix socket (`CatalogRequest::Pin` -> `CatalogReply::Pinned`);
//! 2. Durable permanent `Record::Frame` records on the trading tape (`origin = "capture"`,
//!    `channel = "custody/pin-listing"`, `StorageClass::Permanent`);
//! 3. `intake::Fold` and `capture::orders::audit::Auditor` cold replay with zero Plane 3 socket.
//!
//! Re-pinning: what custody holds of a pinned listing is what the tape's pin records state
//! ([`Pinned`]), which every plane that folds them keeps. Where the life Plane 3's catalog states
//! for a pinned listing ([`PinListing::life`]: its lifecycle, determination and settlement
//! finality) differs from the life custody holds, the catalog submits a fresh [`PinListing`] at
//! its current cut, so Plane 1 Custody and cold replay stay exact through one record kind.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::instant::UtcInstant;
use exact::name::{Agreement, Source};
use exact::num::Mag;
use exact::schema::{Digest, Leg, Param, ParamValue};

use crate::encoding::{choice, record, Encoded, Forms};
use crate::event::{scoped_key, Event};
use crate::source::sha256_digest;
use crate::state::{Key, LifecycleRecord, PayoutFix};

/// Tape channel name (`origin = "capture"`) for durable [`PinListing`] records.
pub const PIN_LISTING_CHANNEL: &str = "custody/pin-listing";

/// Custody's public retention projection. One completed history for every required
/// account stream covers the receipts strictly before `through`. The custody head
/// authenticates when this projection was issued. Only scoped keys leave custody.
#[derive(Clone, PartialEq, Eq)]
pub struct CatalogRetention {
    pub origin: String,
    pub through: u64,
    pub custody_cut: u64,
    pub custody_chain: [u8; 32],
    pub pins: Vec<Key>,
}
record!(CatalogRetention { origin, through, custody_cut, custody_chain, pins });

/// One governing source document carried inside a [`PinListing`], verified by SHA-256 digest.
#[derive(Clone, PartialEq, Eq)]
pub struct PinnedSource {
    pub source: Source,
    pub digest: Digest,
    pub content_type: Option<String>,
    pub version_tag: Option<String>,
    pub published_at: Option<UtcInstant>,
    pub effective_at: Option<UtcInstant>,
    pub body: Vec<u8>,
}

impl PinnedSource {
    /// Whether `self.body` hashes to `self.digest`.
    pub fn verify_digest(&self) -> bool {
        sha256_digest(&self.body) == self.digest
    }

    /// Lower into the canonical [`Event::SourceServed`] retaining the verified bytes.
    pub fn into_event(self) -> Event {
        let body_len = u64::try_from(self.body.len()).expect("pinned source body length fits u64");
        Event::SourceServed {
            source: self.source,
            digest: self.digest,
            version_tag: self.version_tag,
            published_at: self.published_at,
            effective_at: self.effective_at,
            supersedes: None,
            content_type: self.content_type,
            body: Some(self.body),
            body_len: Some(body_len),
            body_stored: false,
        }
    }
}

/// Complete, self-contained declaration of one pinned listing for Plane 1 Custody.
///
/// Carries the listing's own declaration, its full parent agreement chain (`market -> event ->
/// series`, etc.), any governing source documents cited by those agreements, and the listing's
/// current lifecycle/determination/settlement state as of `catalog_cut`.
///
/// Venue-wide `VenueTermDeclared` rules stay out of `PinListing` because Plane 1 Custody receives
/// the `declarations` channel directly.
#[derive(Clone, PartialEq, Eq)]
pub struct PinListing {
    pub origin: String,
    pub listing: Agreement,
    pub constituting_source: Source,
    pub params: Vec<Param>,
    pub legs: Vec<Leg>,
    /// Parent/agreement chain (`market -> event -> series`, etc.) needed for
    /// `View::resolve_venue_terms`. Every agreement here must be reachable from `listing` via
    /// `ParamValue::Agreement` references.
    pub agreements: Vec<(Agreement, Vec<Param>)>,
    /// Governing source documents cited by `listing` or its chained `agreements`.
    pub sources: Vec<PinnedSource>,
    /// Latest lifecycle signal for `listing` at `catalog_cut`, if any.
    pub lifecycle: Option<LifecycleRecord>,
    /// Latest payout determination for `listing` at `catalog_cut`, if any.
    pub payout_fix: Option<PayoutFix>,
    /// Whether settlement finality (`Event::SettlementFinalized`) stood at `catalog_cut`.
    pub settlement_finalized: bool,
    /// Catalog cut at which this pin was extracted.
    pub catalog_cut: u64,
    /// Publisher chain digest at `catalog_cut`.
    pub catalog_chain: [u8; 32],
}

impl PinListing {
    /// Fail-closed structural validation of a [`PinListing`].
    ///
    /// Enforces:
    /// 1. Non-empty `origin`.
    /// 2. No duplicate agreements in `agreements`, and every agreement in `agreements` is
    ///    strictly reachable from `listing` via `ParamValue::Agreement` links (rejects unchained
    ///    or injected unrelated agreements).
    /// 3. Every `PinnedSource` in `sources` has `sha256(body) == digest` AND is cited by
    ///    `constituting_source` or a `ParamValue::Source` on `listing` or a chained agreement.
    /// 4. Optional `lifecycle` matches `origin` and `listing`; optional `payout_fix` matches
    ///    `listing`.
    pub fn validate(&self) -> Result<(), &'static str> {
        if self.origin.is_empty() {
            return Err("pin_listing_empty_origin");
        }
        let root_key = scoped_key(self.listing.id());
        let mut by_key: BTreeMap<Key, &[Param]> = BTreeMap::new();
        for (agreement, params) in &self.agreements {
            let key = scoped_key(agreement.id());
            if by_key.insert(key, params.as_slice()).is_some() {
                return Err("pin_listing_duplicate_agreement");
            }
        }

        // BFS from `self.listing` through `ParamValue::Agreement` references.
        let mut reachable: BTreeSet<Key> = BTreeSet::new();
        let mut queue: VecDeque<Key> = VecDeque::new();
        reachable.insert(root_key.clone());
        queue.push_back(root_key.clone());

        let mut cited_sources: BTreeSet<Key> = BTreeSet::new();
        cited_sources.insert(scoped_key(self.constituting_source.id()));
        for p in &self.params {
            match &p.value {
                ParamValue::Agreement { agreement } => {
                    let k = scoped_key(agreement.id());
                    if reachable.insert(k.clone()) {
                        queue.push_back(k);
                    }
                }
                ParamValue::Source { source } => {
                    cited_sources.insert(scoped_key(source.id()));
                }
                ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Quantity { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Inline { .. } => {}
            }
        }
        while let Some(key) = queue.pop_front() {
            if let Some(params) = by_key.get(&key) {
                for p in *params {
                    match &p.value {
                        ParamValue::Agreement { agreement } => {
                            let k = scoped_key(agreement.id());
                            if reachable.insert(k.clone()) {
                                queue.push_back(k);
                            }
                        }
                        ParamValue::Source { source } => {
                            cited_sources.insert(scoped_key(source.id()));
                        }
                        ParamValue::Scalar { .. }
                        | ParamValue::Instant { .. }
                        | ParamValue::Asset { .. }
                        | ParamValue::Quantity { .. }
                        | ParamValue::Flag { .. }
                        | ParamValue::Legs { .. }
                        | ParamValue::Inline { .. } => {}
                    }
                }
            }
        }

        for (agreement, _) in &self.agreements {
            if !reachable.contains(&scoped_key(agreement.id())) {
                return Err("pin_listing_unchained_agreement");
            }
        }

        for src in &self.sources {
            if !src.verify_digest() {
                return Err("pin_listing_source_digest_mismatch");
            }
            if !cited_sources.contains(&scoped_key(src.source.id())) {
                return Err("pin_listing_uncited_source");
            }
        }

        if let Some(lc) = &self.lifecycle {
            if lc.target != self.listing {
                return Err("pin_listing_lifecycle_target_mismatch");
            }
            if lc.origin != self.origin {
                return Err("pin_listing_lifecycle_origin_mismatch");
            }
        }
        if let Some(pf) = &self.payout_fix {
            if pf.listing != self.listing {
                return Err("pin_listing_payout_fix_listing_mismatch");
            }
        }
        // A pin states the catalog as of its catalog_cut, so none of its facts was stated later.
        if self
            .lifecycle
            .as_ref()
            .is_some_and(|record| record.cut > self.catalog_cut)
        {
            return Err("pin_listing_lifecycle_after_catalog_cut");
        }
        if self.payout_fix.as_ref().is_some_and(
            |fix| !matches!(fix.record, Mag::Small { value } if value <= self.catalog_cut),
        ) {
            return Err("pin_listing_payout_fix_after_catalog_cut");
        }
        Ok(())
    }

    /// What this pin states of its listing's life, as the venue stated it: its lifecycle,
    /// determination and settlement finality, as events. The cuts and stamps they were stated at
    /// are not among them, so two pins of a listing state the same life exactly when these are
    /// equal.
    pub fn life(&self) -> Vec<Event> {
        life_of(
            &self.listing,
            self.lifecycle.as_ref(),
            self.payout_fix.as_ref(),
            self.settlement_finalized,
        )
    }

    /// What custody holds once it takes this pin: all the pin states of its listing but the
    /// bodies of the documents it cites. The source identities and the catalog chain stay.
    pub fn held(&self) -> Pinned {
        Pinned {
            origin: self.origin.clone(),
            listing: self.listing.clone(),
            constituting_source: self.constituting_source.clone(),
            params: self.params.clone(),
            legs: self.legs.clone(),
            agreements: self.agreements.clone(),
            lifecycle: self.lifecycle.clone(),
            payout_fix: self.payout_fix.clone(),
            settlement_finalized: self.settlement_finalized,
            catalog_cut: self.catalog_cut,
            catalog_chain: self.catalog_chain,
            terms_count: u64::try_from(self.sources.len() + 1 + self.agreements.len())
                .expect("a pin fits a tape receipt"),
            terms_digest: Pinned::digest_terms(&self.clone().into_terms()),
        }
    }

    /// Lower this validated pin's terms into canonical domain events: its sources, its
    /// declaration and its parent agreements' terms. Its life is not among them: custody takes it
    /// as it was stated, at the cut and stamp it was stated at ([`crate::View::pinned`]).
    pub fn into_terms(self) -> Vec<Event> {
        let mut events = Vec::with_capacity(self.sources.len() + 1 + self.agreements.len());
        for src in self.sources {
            events.push(src.into_event());
        }
        events.push(Event::ListingDeclared {
            listing: self.listing,
            constituting_source: self.constituting_source,
            params: self.params,
            legs: self.legs,
        });
        for (agreement, params) in self.agreements {
            events.push(Event::AgreementTerms { agreement, params });
        }
        events
    }
}

/// A listing's life as statements: its lifecycle, determination and settlement finality, as the
/// events that state them.
fn life_of(
    listing: &Agreement,
    lifecycle: Option<&LifecycleRecord>,
    payout_fix: Option<&PayoutFix>,
    settlement_finalized: bool,
) -> Vec<Event> {
    let mut events = Vec::new();
    if let Some(lc) = lifecycle {
        events.push(Event::LifecycleSignal {
            origin: lc.origin.clone(),
            target: lc.target.clone(),
            kind: lc.kind,
            detail: lc.detail.clone(),
            effective_at: lc.effective_at.clone(),
        });
    }
    if let Some(pf) = payout_fix {
        events.push(Event::Determination {
            listing: pf.listing.clone(),
            value: pf.value.clone(),
            unit: pf.unit.clone(),
            basis: pf.basis,
            label: pf.label.clone(),
            preliminary: pf.preliminary,
            stated_underlying: pf.stated_underlying.clone(),
        });
    }
    if settlement_finalized {
        events.push(Event::SettlementFinalized {
            listing: listing.clone(),
        });
    }
    events
}

/// What custody holds of one pinned listing: the newest pin of it on the tape, by the catalog cut
/// it was extracted at, as it states the listing (its declaration, its parent agreements' terms,
/// and its life with the cuts and stamps it was stated at). Every plane that folds pin records
/// keeps it ([`crate::View::pinned`]) and a checkpoint carries it, so every plane accepts a pin by
/// the same rule, and Plane 3's catalog compares what custody admits on with what it states, from
/// the tape alone, across restarts.
#[derive(Clone, PartialEq, Eq)]
pub struct Pinned {
    pub origin: String,
    pub listing: Agreement,
    pub constituting_source: Source,
    pub params: Vec<Param>,
    pub legs: Vec<Leg>,
    pub agreements: Vec<(Agreement, Vec<Param>)>,
    pub lifecycle: Option<LifecycleRecord>,
    pub payout_fix: Option<PayoutFix>,
    pub settlement_finalized: bool,
    /// Exclusive prefix, including any receipts skipped by the catalog.
    pub catalog_cut: u64,
    /// Catalog publisher's authenticated head at that prefix.
    pub catalog_chain: [u8; 32],
    /// What the custody expansion must state, including the exact source documents.
    pub terms_count: u64,
    pub terms_digest: Digest,
}

impl Pinned {
    pub fn digest_terms<'a>(events: impl IntoIterator<Item = &'a Event>) -> Digest {
        let mut bytes = b"semarb/pinned/terms/1".to_vec();
        for event in events {
            event.encode(&mut bytes);
        }
        sha256_digest(&bytes)
    }

    /// What it states of the listing's life, as [`PinListing::life`] states a pin's.
    pub fn life(&self) -> Vec<Event> {
        life_of(
            &self.listing,
            self.lifecycle.as_ref(),
            self.payout_fix.as_ref(),
            self.settlement_finalized,
        )
    }
}

/// A semantic publication on one exact source history. The prefix covers
/// receipts strictly before next, including any sparse tail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticCursor {
    pub epoch: [u8; 32],
    pub next: u64,
    pub chain: [u8; 32],
    pub revision: u64,
    /// Opaque transport handle for resuming this publisher generation.
    pub continuation: [u8; 32],
}

/// Request envelope for Plane 3's mode-`0600` `catalog` Unix socket.
///
/// Framed with u32-LE length prefix and `view::encoding` after the server's forms handshake
/// ([`catalog_forms`]).
#[derive(Clone, PartialEq, Eq)]
pub enum CatalogRequest {
    /// Request a complete [`PinListing`] for `(origin, listing)`, answered once the catalog's
    /// fold has taken every receipt below `at_least` (an exclusive bound: a custody watch record's
    /// seq + 1, or the asker's next seq), so a pin never states the catalog short of the asker's
    /// own cut.
    Pin {
        origin: String,
        listing: Agreement,
        at_least: u64,
    },
    /// Search active/open catalog listings matching optional filters.
    Search {
        issuer: Option<String>,
        kind: Option<String>,
        parent: Option<Box<Agreement>>,
        open_at: Option<Box<UtcInstant>>,
        expiring_before: Option<Box<UtcInstant>>,
    },
    /// Request lowered System One readings, coordinate classes, and factors naming `claims`.
    Factors {
        claims: Vec<Agreement>,
        /// Exclusive receipt bound fixed when the subscriber asks.
        at_least: u64,
    },
    /// Request incremental changed-factor deltas since an attached publication.
    FactorsSince {
        from: SemanticCursor,
        /// Exclusive receipt bound for the new publication.
        at_least: u64,
    },
}

impl CatalogRequest {
    /// The publisher can answer only after covering this many receipts.
    pub fn at_least(&self) -> u64 {
        match self {
            Self::Search { .. } => 0,
            Self::Pin { at_least, .. } | Self::Factors { at_least, .. } => *at_least,
            Self::FactorsSince { from, at_least } => from.next.max(*at_least),
        }
    }
}

/// Reply envelope for Plane 3's mode-`0600` `catalog` Unix socket.
#[derive(Clone, PartialEq, Eq)]
pub enum CatalogReply {
    /// Complete pin for the requested listing at `catalog_cut`.
    Pinned(Box<PinListing>),
    /// Listing or request could not be answered at `cut`.
    Unknown {
        why: String,
        cut: u64,
    },
    /// Matching listings found at `cut`, plus `complete` naming every issuer whose latest listing
    /// walk stated its whole set at or before `cut` (`@montuno #3007`).
    Found {
        cut: u64,
        listings: Vec<Agreement>,
        complete: Vec<String>,
    },
    /// Lowered System One relation (`reading::semantic::LoweredJointRelation`) at `cut`, tagged
    /// with the digest `form` of its `view::encoding::Forms` so mismatched builds fail closed.
    Lowered {
        cursor: SemanticCursor,
        complete: bool,
        digest: [u8; 32],
        form: [u8; 32],
        census: Vec<u8>,
        relation: Vec<u8>,
    },
    /// Incremental changed-factor delta across `(from, to]` (`removed` = encoded
    /// `BTreeSet<ClauseId>`, `replaced` = encoded replacement entries, tagged with `form`).
    Changes {
        from: SemanticCursor,
        to: SemanticCursor,
        digest: [u8; 32],
        form: [u8; 32],
        census: Vec<u8>,
        removed: Vec<u8>,
        replaced: Vec<u8>,
    },
}

/// The `view::encoding` forms identity announced by Plane 3's `catalog` socket on connect.
pub fn catalog_forms() -> Forms {
    Forms::of(&[CatalogRequest::form, CatalogReply::form])
}

record!(PinnedSource {
    source,
    digest,
    content_type,
    version_tag,
    published_at,
    effective_at,
    body
});
record!(Pinned {
    origin,
    listing,
    constituting_source,
    params,
    legs,
    agreements,
    lifecycle,
    payout_fix,
    settlement_finalized,
    catalog_cut,
    catalog_chain,
    terms_count,
    terms_digest
});
record!(PinListing {
    origin,
    listing,
    constituting_source,
    params,
    legs,
    agreements,
    sources,
    lifecycle,
    payout_fix,
    settlement_finalized,
    catalog_cut,
    catalog_chain
});
record!(SemanticCursor { epoch, next, chain, revision, continuation });
choice!(CatalogRequest {
    0 => Pin { origin, listing, at_least },
    1 => Search { issuer, kind, parent, open_at, expiring_before },
    2 => Factors { claims, at_least },
    3 => FactorsSince { from, at_least },
});
choice!(CatalogReply {
    0 => Pinned(f0),
    1 => Unknown { why, cut },
    2 => Found { cut, listings, complete },
    3 => Lowered { cursor, complete, digest, form, census, relation },
    4 => Changes { from, to, digest, form, census, removed, replaced },
});

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoding::{decode_all, Encoded};
    use crate::event::{LifecycleKind, Stamp};
    use exact::name::{Quantity, Scoped};
    use exact::num::{Mag, PosQ, Q};
    use exact::unit::{Denominator, Dimension, UnitSpec};

    fn ag(reg: &[u8], code: &[u8]) -> Agreement {
        Agreement::of(Scoped::of(reg, code))
    }

    fn src(code: &[u8]) -> Source {
        Source::of(Scoped::of(b"url", code))
    }

    fn valid_pin() -> PinListing {
        let market = ag(b"kalshi market", b"KX-TEST-1");
        let event = ag(b"kalshi event", b"EV-TEST");
        let series = ag(b"kalshi series", b"SER-TEST");
        let doc_src = src(b"https://example.com/rules.pdf");
        let body = b"canonical governing rule bytes".to_vec();
        let digest = sha256_digest(&body);
        PinListing {
            origin: "kalshi".to_owned(),
            listing: market.clone(),
            constituting_source: Source::of(Scoped::of(b"source", b"kalshi_markets")),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"event")),
                value: ParamValue::Agreement { agreement: event.clone() },
            }],
            legs: Vec::new(),
            agreements: vec![
                (
                    event,
                    vec![Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"series")),
                        value: ParamValue::Agreement { agreement: series.clone() },
                    }],
                ),
                (
                    series,
                    vec![Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"rules_pdf")),
                        value: ParamValue::Source { source: doc_src.clone() },
                    }],
                ),
            ],
            sources: vec![PinnedSource {
                source: doc_src,
                digest,
                content_type: Some("application/pdf".to_owned()),
                version_tag: Some("v1".to_owned()),
                published_at: None,
                effective_at: None,
                body,
            }],
            lifecycle: Some(LifecycleRecord {
                origin: "kalshi".to_owned(),
                target: market.clone(),
                kind: LifecycleKind::Halted,
                detail: "paused".to_owned(),
                effective_at: None,
                stamp: Stamp { wall_ns: 100, monotonic_ns: 100 },
                cut: 42,
            }),
            payout_fix: Some(PayoutFix {
                listing: market,
                value: Q::one(),
                unit: UnitSpec::of(
                    Dimension::Asset {
                        asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
                    },
                    Denominator::One,
                    PosQ::one(),
                ),
                basis: None,
                label: "yes".to_owned(),
                preliminary: true,
                disputed: false,
                stated_underlying: None,
                record: Mag::from_u64(42),
                stamp: Stamp { wall_ns: 100, monotonic_ns: 100 },
            }),
            settlement_finalized: false,
            catalog_cut: 42,
            catalog_chain: [7u8; 32],
        }
    }

    #[test]
    fn pin_listing_and_catalog_envelope_roundtrip_and_validate() {
        let pin = valid_pin();
        assert_eq!(pin.validate(), Ok(()));

        let cursor = SemanticCursor { epoch: [1; 32], next: 42, chain: [2; 32], revision: 7, continuation: [8; 32] };
        let reqs = [
            CatalogRequest::Pin {
                origin: "kalshi".to_owned(),
                listing: pin.listing.clone(),
                at_least: 7,
            },
            CatalogRequest::Search {
                issuer: Some("kalshi".to_owned()),
                kind: None,
                parent: None,
                open_at: None,
                expiring_before: None,
            },
            CatalogRequest::Factors {
                claims: vec![pin.listing.clone()],
                at_least: 7,
            },
            CatalogRequest::FactorsSince { from: cursor, at_least: 11 },
        ];
        for req in &reqs {
            let mut buf = Vec::new();
            req.encode(&mut buf);
            let back: CatalogRequest = decode_all(&buf).expect("decode CatalogRequest");
            assert!(back == *req);
        }

        let replies = [
            CatalogReply::Pinned(Box::new(pin.clone())),
            CatalogReply::Unknown {
                why: "not_listed".to_owned(),
                cut: 42,
            },
            CatalogReply::Found {
                cut: 42,
                listings: vec![pin.listing.clone()],
                complete: vec!["kalshi".to_owned()],
            },
            CatalogReply::Lowered {
                cursor,
                complete: true,
                digest: [9; 32],
                form: [3u8; 32],
                census: vec![4],
                relation: vec![1, 2, 3, 4],
            },
            CatalogReply::Changes {
                from: SemanticCursor { next: 40, ..cursor },
                to: cursor,
                digest: [8; 32],
                form: [3u8; 32],
                census: vec![4],
                removed: vec![5, 6],
                replaced: vec![7, 8, 9],
            },
        ];
        for reply in &replies {
            let mut buf = Vec::new();
            reply.encode(&mut buf);
            let back: CatalogReply = decode_all(&buf).expect("decode CatalogReply");
            assert!(back == *reply);
        }

        let forms = catalog_forms();
        assert_eq!(forms.roots.len(), 2);
    }

    #[test]
    fn pin_listing_validation_fails_closed_on_unchained_agreements_tampered_sources_and_mismatches() {
        // 1. Unchained foreign agreement injected.
        let mut unchained = valid_pin();
        unchained.agreements.push((ag(b"kalshi event", b"EV-FOREIGN"), Vec::new()));
        assert_eq!(unchained.validate(), Err("pin_listing_unchained_agreement"));

        // 2. Tampered source bytes failing SHA-256 digest check.
        let mut bad_digest = valid_pin();
        bad_digest.sources[0].body.push(b'!');
        assert_eq!(bad_digest.validate(), Err("pin_listing_source_digest_mismatch"));

        // 3. Uncited source smuggled into sources.
        let mut uncited = valid_pin();
        let extra_body = b"smuggled".to_vec();
        uncited.sources.push(PinnedSource {
            source: src(b"https://evil.example/unreferenced.pdf"),
            digest: sha256_digest(&extra_body),
            content_type: None,
            version_tag: None,
            published_at: None,
            effective_at: None,
            body: extra_body,
        });
        assert_eq!(uncited.validate(), Err("pin_listing_uncited_source"));

        // 4. Lifecycle target mismatch.
        let mut bad_lc = valid_pin();
        bad_lc.lifecycle.as_mut().expect("lc").target = ag(b"kalshi market", b"KX-OTHER");
        assert_eq!(bad_lc.validate(), Err("pin_listing_lifecycle_target_mismatch"));

        // 5. PayoutFix listing mismatch.
        let mut bad_pf = valid_pin();
        bad_pf.payout_fix.as_mut().expect("pf").listing = ag(b"kalshi market", b"KX-OTHER");
        assert_eq!(bad_pf.validate(), Err("pin_listing_payout_fix_listing_mismatch"));
    }
}
