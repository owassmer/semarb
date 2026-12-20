//! Direct in-process System One reading ONE canonical [`view::View`] at the exact same cut.
//!
//! Because `DirectSystemOne` and the decision engine share ONE [`view::View`] at the exact same
//! exclusive cut, client-side lag withholding (`depends.rs`) is structurally zero (`withheld == 0`
//! by construction), with zero separate `semarb-catalog` process, zero duplicate `View`, and zero
//! SHM ring or Meaning-root IPC.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use view::{Event, View};

use super::egraph::{ClaimKey, ClauseId, LoweredJointRelation};
use super::live::{DecisionCensus, SystemOne};
use super::publication::{Delta, Publication};
use super::semgen::semgen_for_claims;

/// Immutable semantic snapshot shared zero-copy with `desk::Engine` and `Z*` at `cut`.
#[derive(Clone, Default)]
pub struct SemanticSnapshot {
    /// Exclusive tape cut through which ONE canonical `View` and `DirectSystemOne` have folded.
    pub cut: u64,
    /// Complete lowered joint relation at `cut` (`withheld == 0` by construction).
    pub lowered: Arc<LoweredJointRelation>,
    /// Incremental incidence and `changed_claims` delta for the most recent semantic revision.
    /// Non-semantic market/account ticks advance `cut` without incrementing `delta.revision`, so
    /// downstream consumers (e.g. `desk::Engine`) MUST gate incremental semantic updates on
    /// `delta.revision != last_seen_revision` rather than `!delta.changed_claims.is_empty()`.
    pub delta: Arc<Delta>,
    /// Exact System One decision census at `cut`.
    pub census: DecisionCensus,
}

/// Exhaustive check for whether an event can alter System One's compiled semantic state.
/// Non-semantic high-frequency market/account events (`BookUpdates`, `BookSnapshot`, `TradePrint`,
/// `ClockReading`, `BalanceAttested`, `OrderState`, etc.) bypass System One in nanoseconds.
fn event_touches_system_one(event: &Event) -> bool {
    match event {
        Event::ListingDeclared { .. }
        | Event::AgreementTerms { .. }
        | Event::VenueTermDeclared(_)
        | Event::Determination { .. }
        | Event::SettlementFinalized { .. }
        | Event::StreamTick { .. }
        | Event::LifecycleSignal { .. }
        | Event::SourceServed { .. }
        | Event::SourceUnavailable { .. } => true,
        Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::BookSnapshot { .. }
        | Event::BookUpdates { .. }
        | Event::TradePrint { .. }
        | Event::RfqSignal { .. }
        | Event::OfficialRelease { .. }
        | Event::ClockReading { .. }
        | Event::BalanceAttested { .. }
        | Event::PositionAttested { .. }
        | Event::CashPosting { .. }
        | Event::AccountEvidence { .. }
        | Event::PositionEvidence { .. }
        | Event::Fill { .. }
        | Event::OrderState { .. }
        | Event::AccountSourceServed { .. }
        | Event::Maintenance { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. }
        | Event::ForecastIssued { .. } => false,
    }
}

/// Incremental `SemGen` digest update drained in `O(|Delta|)` from [`DirectSystemOne`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SemGenDelta {
    pub cut: u64,
    pub upserts: Vec<(u64, u64)>,
    pub removals: Vec<u64>,
}

/// Single in-process System One engine bound directly to ONE canonical [`View`].
pub struct DirectSystemOne {
    one: SystemOne,
    publication: Publication,
    cut: u64,
    last_semgen_rev: u64,
    semgens: BTreeMap<u64, u64>,
    pending_upserts: BTreeMap<u64, u64>,
    pending_removals: BTreeSet<u64>,
}

impl DirectSystemOne {
    /// Open System One directly on ONE canonical [`View`] at its current exclusive cut
    /// (whether `cut == 0` on a fresh fold or `cut > 0` on an already-folded view).
    pub fn open(mut one: SystemOne, view: &View, evict_ended: bool) -> Result<Self, String> {
        one.set_evict_ended(evict_ended)?;
        let cut = view.cut_u64();
        if cut > 0 {
            one.boot_from_view(view, cut)?;
        }
        let publication = Publication::start(&mut one)?;
        let last_semgen_rev = publication.delta().revision;
        let semgens: BTreeMap<u64, u64> = semgen_for_claims(publication.snapshot(), None)
            .into_values()
            .collect();
        let pending_upserts = semgens.clone();
        Ok(Self {
            one,
            publication,
            cut,
            last_semgen_rev,
            semgens,
            pending_upserts,
            pending_removals: BTreeSet::new(),
        })
    }

    /// Advance System One by one fold transition already applied to `view` at exclusive `cut`.
    /// Returns the set of clauses whose lowered representation changed.
    pub fn apply_step(
        &mut self,
        view: &View,
        cut: u64,
        events: &[Event],
    ) -> Result<BTreeSet<ClauseId>, String> {
        let relevant =
            events.iter().any(event_touches_system_one) || self.one.term_clock_crosses(view);
        if !relevant {
            self.cut = cut;
            return Ok(BTreeSet::new());
        }
        self.one.apply_transition(view, events.iter())?;
        let changed = self.publication.update(&mut self.one)?;
        self.cut = cut;
        let rev = self.publication.delta().revision;
        if rev != self.last_semgen_rev {
            self.last_semgen_rev = rev;
            let (upserts, removals) = self
                .publication
                .semgens_for_changed(&self.publication.delta().changed_claims);
            for key_hash in removals {
                self.semgens.remove(&key_hash);
                self.pending_upserts.remove(&key_hash);
                self.pending_removals.insert(key_hash);
            }
            for (key_hash, digest) in upserts {
                self.semgens.insert(key_hash, digest);
                self.pending_removals.remove(&key_hash);
                self.pending_upserts.insert(key_hash, digest);
            }
        }
        Ok(changed)
    }

    /// Current immutable semantic snapshot (`withheld == 0` by construction).
    pub fn snapshot(&mut self) -> SemanticSnapshot {
        SemanticSnapshot {
            cut: self.cut,
            lowered: Arc::clone(self.publication.snapshot()),
            delta: Arc::clone(self.publication.delta()),
            census: self.one.decision_census().clone(),
        }
    }

    /// Incrementally maintained `SemGen` table (`key_hash -> state_digest`) updated in `O(|Delta|)`
    /// on every semantic revision — bit-identical to `semgen_for_claims(snapshot, None)`.
    pub fn semgens_table(&self) -> &BTreeMap<u64, u64> {
        &self.semgens
    }

    /// Drain pending incremental `(upserts, removals)` since the last call, returning `None` when
    /// no claim's `SemGen` changed.
    pub fn take_semgen_delta(&mut self) -> Option<SemGenDelta> {
        if self.pending_upserts.is_empty() && self.pending_removals.is_empty() {
            return None;
        }
        let upserts: Vec<(u64, u64)> = std::mem::take(&mut self.pending_upserts)
            .into_iter()
            .collect();
        let removals: Vec<u64> = std::mem::take(&mut self.pending_removals)
            .into_iter()
            .collect();
        Some(SemGenDelta {
            cut: self.cut,
            upserts,
            removals,
        })
    }

    /// Compute content-derived `(key_hash, state_digest)` pairs for `filter` (or all claims)
    /// directly from the live in-process lowering, with zero SHM `catalog.semgen` file.
    pub fn semgens_for_claims(
        &self,
        filter: Option<&BTreeSet<ClaimKey>>,
    ) -> BTreeMap<ClaimKey, (u64, u64)> {
        semgen_for_claims(self.publication.snapshot(), filter)
    }

    pub fn cut(&self) -> u64 {
        self.cut
    }

    pub fn one(&self) -> &SystemOne {
        &self.one
    }

    pub fn one_mut(&mut self) -> &mut SystemOne {
        &mut self.one
    }

    pub fn publication(&self) -> &Publication {
        &self.publication
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use view::{Folded, Stamp};

    const KXHIGHNY_REPLY: &[u8] =
        include_bytes!("../../tests/fixtures/kalshi_kxhighny_markets_reply.json");

    #[test]
    fn direct_system_one_tracks_one_view_with_zero_withholding_and_cold_parity() {
        let mut folded = Folded::default();
        let mut direct = DirectSystemOne::open(
            SystemOne::new("direct-test").expect("one"),
            &folded.view,
            false,
        )
        .expect("open on blank view");
        assert_eq!(direct.cut(), 0);
        assert_eq!(direct.snapshot().census.listings, 0);

        let dir = codec::terms::locate_sources_dir().expect("rows/sources");
        let mut seq = 0u64;
        let wall_ns = 1_797_134_400_000_000_000u64;
        for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
            .expect("venue declarations")
            .frames
        {
            let events =
                codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).expect("frame");
            let stamp = Stamp {
                monotonic_ns: seq,
                wall_ns,
            };
            for ev in &events {
                folded.apply(seq, stamp, ev);
            }
            seq += 1;
            direct
                .apply_step(&folded.view, folded.view.cut_u64(), &events)
                .expect("declaration step");
        }

        let market_events =
            codec::declared_frame("kalshi", "rest/markets", "", 1, KXHIGHNY_REPLY)
                .expect("kalshi markets frame");
        let market_stamp = Stamp {
            monotonic_ns: seq,
            wall_ns,
        };
        for ev in &market_events {
            folded.apply(seq, market_stamp, ev);
        }
        let changed = direct
            .apply_step(&folded.view, folded.view.cut_u64(), &market_events)
            .expect("markets step");
        assert!(!changed.is_empty(), "120 real Kalshi markets lower into clauses");

        let rev_before_tick = direct.snapshot().delta.revision;
        let tick_seq = folded.view.cut_u64();
        let tick = Event::Maintenance {
            origin: "kalshi".to_owned(),
            active: false,
        };
        folded.apply(
            tick_seq,
            Stamp {
                monotonic_ns: tick_seq,
                wall_ns,
            },
            &tick,
        );
        let c_tick = direct
            .apply_step(&folded.view, folded.view.cut_u64(), &[tick])
            .expect("non-semantic step");
        assert!(c_tick.is_empty());

        let snap = direct.snapshot();
        assert_eq!(snap.cut, folded.view.cut_u64());
        assert_eq!(snap.delta.revision, rev_before_tick);
        assert!(
            snap.lowered.claims.len() >= 120,
            "expected >= 120 lowered Kalshi claims, got {}",
            snap.lowered.claims.len()
        );
        assert!(
            !snap.lowered.credal_factors.is_empty(),
            "real KXHIGHNY markets must produce inferred credal joint factors"
        );
        let semgens = direct.semgens_for_claims(None);
        assert_eq!(semgens.len(), snap.lowered.claims.len());
        let expected_table: BTreeMap<u64, u64> = semgens.values().copied().collect();
        assert_eq!(
            direct.semgens_table(),
            &expected_table,
            "incremental O(|Delta|) SemGen table must match full semgen_for_claims bit-for-bit"
        );
        let delta = direct
            .take_semgen_delta()
            .expect("initial declarations must populate pending semgen delta");
        assert_eq!(delta.upserts.len(), expected_table.len());
        assert!(delta.removals.is_empty());
        assert!(direct.take_semgen_delta().is_none());

        // Cold parity: opening a fresh DirectSystemOne on the exact same View yields identical
        // lowered claims, factors, credal_factors, and semgen digests (`withheld == 0` by construction).
        let mut cold = DirectSystemOne::open(
            SystemOne::new("direct-test").expect("cold"),
            &folded.view,
            false,
        )
        .expect("open cold");
        let cold_snap = cold.snapshot();
        assert_eq!(cold_snap.cut, folded.view.cut_u64());
        assert_eq!(cold_snap.census.listings, snap.census.listings);
        assert_eq!(cold_snap.lowered.claims.len(), snap.lowered.claims.len());
        assert_eq!(cold_snap.lowered.factors.len(), snap.lowered.factors.len());
        assert_eq!(
            cold_snap.lowered.credal_factors.len(),
            snap.lowered.credal_factors.len()
        );
        assert_eq!(semgens, cold.semgens_for_claims(None));
    }
}
