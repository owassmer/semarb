"""Source-grounded market, rulebook and external-signal candidate discovery.

Local pretrained passage vectors rank candidate relations. Governing-source
certificates and venue observations are checked separately by their consumers.
"""
from __future__ import annotations

from dataclasses import dataclass, field, replace
import json
from semarb.latent.semantic_memory import semantic_memory
import math
import re
import time
from typing import Any, Mapping, Sequence

import numpy as np

from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_seam import ProvenanceTag
from semarb.growth.sequence_financing import (
    CardinalityBound,
    EntailmentCoverGraph,
    EntailmentEdge,
)
from semarb.universe.models import (
    ExternalSignalRecord,
    OPRACrossAssetSnapshot,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    is_event_cardinality_certified,
    sha256_canonical,
)


def _tokenize_canonical(text: str) -> list[str]:
    """Tokens for source-name matching and overlap reporting."""
    return re.findall(r"\w+|[^\w\s]", text.casefold())


class LatentEntityEncoder:
    """Local pretrained passage embeddings with a certificate-trained diagonal metric.

    Retrieval consumes a shared context vector. Source passages remain individually
    addressable in the encoder and the tape for subsequent reasoning and checking.
    """

    def __init__(self, *, lr: float = 0.05) -> None:
        self.dim = 384
        self.lr = lr
        self.metric_weights = np.ones(self.dim, dtype=np.float64)
        self.updates_applied = 0

    @staticmethod
    def market_texts(market: UniversalMarket, event: UniversalEvent | None,
                     rulebook: RulebookDocument | None) -> tuple[str, ...]:
        proposition = "\n".join(filter(None, (
            event.title if event else "", market.title, market.subtitle, market.subcategory,
        )))
        sources = [proposition, market.rules_text, market.metadata.get("listing_description"),
                   *market.settlement_sources]
        if rulebook:
            sources.extend((rulebook.title, rulebook.raw_text, *rulebook.source_agencies))
        if market.metadata.get("typed_terms"):
            sources.append(json.dumps(market.metadata["typed_terms"], sort_keys=True, default=str))
        return tuple(dict.fromkeys(str(text) for text in sources if text))

    def _shared_context(self, texts: tuple[str, ...]) -> np.ndarray:
        vectors = [p.embedding for text in texts for p in semantic_memory().passages(text)]
        return np.mean(vectors, axis=0) if vectors else np.zeros(self.dim)

    def _adapt(self, context: np.ndarray) -> np.ndarray:
        vec = context * self.metric_weights
        norm = np.linalg.norm(vec)
        return vec / norm if norm else vec

    def encode_market(
        self, market: UniversalMarket, *, event: UniversalEvent | None = None,
        rulebook: RulebookDocument | None = None,
    ) -> np.ndarray:
        return self._adapt(self._shared_context(self.market_texts(market, event, rulebook)))

    def encode_event(
        self, event: UniversalEvent, *, rulebooks: Mapping[str, RulebookDocument] | None = None,
    ) -> np.ndarray:
        docs = rulebooks or {}
        contexts = [self._shared_context(self.market_texts(m, event, docs.get(m.contract_terms_url)))
                    for m in sorted(event.markets, key=lambda m: m.market_id)]
        return self._adapt(np.mean(contexts, axis=0) if contexts else self._shared_context((event.title,)))

    def encode_passages(self, texts: Sequence[str]) -> tuple[tuple[tuple[str, int, int], ...], np.ndarray]:
        """Retain each source address and adapt its pretrained vector independently."""
        memory = semantic_memory()
        addresses, vectors = [], []
        for text in dict.fromkeys(texts):
            digest = sha256_canonical(text)
            for passage in memory.passages(text):
                addresses.append((digest, passage.start, passage.stop))
                vectors.append(self._adapt(passage.embedding))
        return tuple(addresses), np.asarray(vectors, dtype=np.float32).reshape(-1, self.dim)

    def update_from_certificate_feedback(
        self,
        z_a: np.ndarray,
        z_b: np.ndarray,
        *,
        is_verified_relation: bool,
        certificate_source: str = "formal_verifier",
    ) -> None:
        """Online contrastive metric update driven STRICTLY by independent verified certificates.

        Rejects heuristic/self-grading supervision (`certificate_source` must be one of
        `"formal_verifier"`, `"s1_rulebook"`, or `"realized_settlement"`).
        """
        allowed_sources = {"formal_verifier", "s1_rulebook", "realized_settlement"}
        if certificate_source not in allowed_sources:
            raise ValueError(
                f"Self-grading blocked: certificate_source={certificate_source!r} not in {sorted(allowed_sources)}"
            )
        prod = z_a * z_b
        sim = float(np.dot(z_a, z_b))
        target = 1.0 if is_verified_relation else 0.0
        err = target - max(0.0, min(1.0, 0.5 * (sim + 1.0)))
        self.metric_weights = np.clip(self.metric_weights + self.lr * err * prod, 0.25, 3.0)
        self.updates_applied += 1


# --------------------------------------------------------------------------- #
# 2. Discovered Cross-Venue, Cross-Asset & External-Signal Links
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CrossVenueClashCandidate:
    """Discovered `PMUS <-> Kalshi` semantic link preserving continuous legal-clash divergence."""

    candidate_id: str
    pmus_market: UniversalMarket
    kalshi_market: UniversalMarket
    pmus_event_title: str
    kalshi_event_title: str
    latent_cosine: float
    token_overlap_jaccard: float
    close_time_gap_hours: float | None
    source_agency_jaccard: float
    graded_clash_divergence: float  # Continuous [0, 1] legal divergence mass (ZERO binary collapse!)
    is_novel_involved: bool


@dataclass(frozen=True, slots=True)
class CrossAssetOPRALink:
    """Link connecting a live US OPRA model-free digital surface to a price-anchored prediction market.

    `executable_hedge` is strictly `False` until a US options brokerage rail is wired; OPRA
    surfaces serve strictly as valuation/pricing signals, NEVER as phantom funded hedge legs.
    """

    link_id: str
    underlying: str
    market: UniversalMarket
    event_title: str
    surface: OPRACrossAssetSnapshot
    alignment_score: float
    matched_strike: float | None
    opra_prob_above_lo: float | None
    opra_prob_above_hi: float | None
    market_mid: float | None
    envelope_violation_usd: float  # > 0 iff prediction market quote lies outside OPRA no-arb digital interval!
    executable_hedge: bool = False


@dataclass(frozen=True, slots=True)
class ExternalPassageMatch:
    """Addressed retrieval evidence for including a listing in an inquiry."""

    instrument: tuple[VenueKind, str]
    source_version: str
    source_passage: tuple[str, int, int]
    listing_passage: tuple[str, int, int]
    cosine: float


@dataclass(frozen=True, slots=True)
class ExternalScopeProposal:
    """A source-inward or listing-outward proposal over the same passage matches."""

    sources: tuple[ExternalSignalRecord, ...]
    instruments: tuple[tuple[VenueKind, str], ...]
    matches: tuple[ExternalPassageMatch, ...]
    originating_listing: tuple[VenueKind, str] | None = None

    @property
    def scope_id(self) -> str:
        return "external:" + sha256_canonical((
            self.originating_listing, tuple(source.obs_dep_key for source in self.sources),
            tuple((venue.value, market_id) for venue, market_id in self.instruments),
        ))


# Canonical entity alias anchor table for exact US OPRA underlying <-> real-world asset grounding
# (strictly factual corporate/index entity definitions, NOT category or title regex filters!).
_OPRA_ENTITY_TERMS: Mapping[str, frozenset[str]] = {
    "SPY": frozenset({"s&p", "sp500", "spx", "spy", "usa500", "s&p500"}),
    "QQQ": frozenset({"nasdaq", "ndx", "qqq", "usa100", "nasdaq100"}),
    "TLT": frozenset({"treasury", "20-year", "tlt", "10-year", "yield", "bond"}),
    "GLD": frozenset({"gold", "gld", "xau", "bullion"}),
    "USO": frozenset({"oil", "crude", "wti", "brent", "uso", "gasoline"}),
    "TSLA": frozenset({"tesla", "tsla", "musk", "elon"}),
    "NVDA": frozenset({"nvidia", "nvda", "blackwell"}),
    "META": frozenset({"meta", "facebook", "zuckerberg", "llama"}),
    "GOOGL": frozenset({"google", "alphabet", "googl", "gemini", "deepmind"}),
    "MSFT": frozenset({"microsoft", "msft", "azure"}),
    "JPM": frozenset({"jpmorgan", "jpm", "dimon", "chase"}),
    "COIN": frozenset({"coinbase"}),  # Note: NEVER match generic PMUS subcategory="COIN" (used for BTC/ETH)!
    "IBIT": frozenset({"bitcoin", "btc", "ibit", "brti"}),
}


# --------------------------------------------------------------------------- #
# 3. Exact 3-Axis ATMS Provenance Certificate Cache (`WorkspaceDynamics.lean`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CachedCertificateEntry:
    cache_key: str
    provenance_tag: ProvenanceTag
    payload: Any
    created_at_ms: int


class ATMSDecisionCache:
    """Exact 3-axis `(obs_deps, rule_deps, hyp_deps)` certificate cache (`atmsSoundCacheReuse`).

    A cached certificate is reused **if and only if** all three provenance axes match
    identically AND none of its dependencies appear in the active invalidation delta.
    """

    def __init__(self) -> None:
        self._entries: dict[str, CachedCertificateEntry] = {}
        self.hits: int = 0
        self.misses: int = 0
        self.invalidations: int = 0

    def invalidate_deltas(
        self,
        *,
        invalidated_rule_deps: frozenset[str] = frozenset(),
        invalidated_obs_deps: frozenset[str] = frozenset(),
        invalidated_hyp_deps: frozenset[str] = frozenset(),
    ) -> int:
        if not invalidated_rule_deps and not invalidated_obs_deps and not invalidated_hyp_deps:
            return 0
        removed = 0
        for key in list(self._entries.keys()):
            tag = self._entries[key].provenance_tag
            if (
                (invalidated_rule_deps and not tag.rule_deps.isdisjoint(invalidated_rule_deps))
                or (invalidated_obs_deps and not tag.obs_deps.isdisjoint(invalidated_obs_deps))
                or (invalidated_hyp_deps and not tag.hyp_deps.isdisjoint(invalidated_hyp_deps))
            ):
                del self._entries[key]
                removed += 1
        self.invalidations += removed
        return removed

    def get_if_sound(self, cache_key: str, active_tag: ProvenanceTag) -> Any | None:
        entry = self._entries.get(cache_key)
        if entry is not None and entry.provenance_tag.matches_for_cache_reuse(active_tag):
            self.hits += 1
            return entry.payload
        self.misses += 1
        return None

    def store(self, cache_key: str, tag: ProvenanceTag, payload: Any, *, now_ms: int = 0) -> None:
        self._entries[cache_key] = CachedCertificateEntry(
            cache_key=cache_key,
            provenance_tag=tag,
            payload=payload,
            created_at_ms=now_ms,
        )

    def __len__(self) -> int:
        return len(self._entries)


# --------------------------------------------------------------------------- #
# 4. Universal Latent World-Model Discovery Engine (`UniversalLatentWorldModel`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class SemanticSearchPublication:
    """Proposals published against named listing and source versions."""

    available_at_ms: int
    snapshot_id: str
    listing_versions: Mapping[tuple[VenueKind, str], str]
    cross_venue_clashes: tuple[CrossVenueClashCandidate, ...]
    external_scopes: tuple[ExternalScopeProposal, ...]
    unexplored_event_pairs_count: int
    unexplored_candidate_pairs_count: int
    max_unexplored_cosine: float
    external_pairs_outside_selection: int


@dataclass(frozen=True, slots=True)
class LatentDiscoveryReport:
    """Complete cross-venue, cross-asset & external-signal discovery output for one snapshot.

    Retains explicit unexplored-search accounting (`unexplored_event_pairs_count`,
    `unexplored_candidate_pairs_count`, `max_unexplored_cosine`) whenever compute caps
    leave above-threshold cross-venue pairs uninspected.
    """

    snapshot_id: str
    cross_venue_clashes: tuple[CrossVenueClashCandidate, ...]
    opra_links: tuple[CrossAssetOPRALink, ...]
    external_scopes: tuple[ExternalScopeProposal, ...]
    novel_market_discoveries: int
    atms_invalidated_entries: int
    unexplored_event_pairs_count: int = 0
    unexplored_candidate_pairs_count: int = 0
    max_unexplored_cosine: float = 0.0
    entailment_graph: EntailmentCoverGraph | None = None
    entailment_edges_count: int = 0
    cardinality_bounds_count: int = 0
    proposed_entailment_edges_count: int = 0
    external_pairs_outside_selection: int = 0
    search_publication_id: str | None = None


class UniversalLatentWorldModel:
    """Continuous latent researcher discovering cross-venue clashes, OPRA bridges & external groundings."""

    def __init__(
        self,
        *,
        encoder: LatentEntityEncoder | None = None,
        atms_cache: ATMSDecisionCache | None = None,
        cross_venue_min_cosine: float = 0.42,
        cross_venue_min_token_jaccard: float = 0.20,
        cross_venue_max_time_gap_hours: float = 2160.0,  # 90 days max horizon gap (prevents 2027 vs 2036 collisions!)
        external_min_cosine: float = 0.24,
    ) -> None:
        self.encoder = encoder or LatentEntityEncoder()
        self.atms_cache = atms_cache or ATMSDecisionCache()
        self.cross_venue_min_cosine = float(cross_venue_min_cosine)
        self.cross_venue_min_token_jaccard = float(cross_venue_min_token_jaccard)
        self.cross_venue_max_time_gap_hours = float(cross_venue_max_time_gap_hours)
        self.external_min_cosine = float(external_min_cosine)
        # Incremental ATMS embedding caches (zero re-encoding of unchanged events/markets across cycles!)
        self._event_vec_cache: dict[tuple[str, str], tuple[frozenset[str], tuple, np.ndarray]] = {}
        self._market_vec_cache: dict[tuple[str, str], tuple[frozenset[str], tuple, np.ndarray]] = {}
        self.incremental_cache_hits: int = 0
        self.incremental_cache_misses: int = 0
        self.last_unexplored_event_pairs_count: int = 0
        self.last_unexplored_candidate_pairs_count: int = 0
        self.last_max_unexplored_cosine: float = 0.0

    def _get_or_encode_event(
        self,
        ev: UniversalEvent,
        rulebooks: Mapping[str, RulebookDocument],
    ) -> np.ndarray:
        key = (ev.venue.value, ev.event_id)
        entry = self._event_vec_cache.get(key)
        enc_ver = self.encoder.updates_applied
        content = (ev.title, tuple(sorted(
            (m.market_id, self.encoder.market_texts(m, ev, rulebooks.get(m.contract_terms_url)))
            for m in ev.markets
        )))
        if entry is not None and entry[0] == ev.rule_doc_deps and entry[1] == (enc_ver, content):
            self.incremental_cache_hits += 1
            return entry[2]
        self.incremental_cache_misses += 1
        vec = self.encoder.encode_event(ev, rulebooks=rulebooks).astype(np.float32)
        self._event_vec_cache[key] = (ev.rule_doc_deps, (enc_ver, content), vec)
        return vec

    def _get_or_encode_market(
        self,
        m: UniversalMarket,
        ev: UniversalEvent,
        rulebooks: Mapping[str, RulebookDocument],
    ) -> np.ndarray:
        key = (m.venue.value, m.market_id)
        entry = self._market_vec_cache.get(key)
        enc_ver = self.encoder.updates_applied
        content = self.encoder.market_texts(m, ev, rulebooks.get(m.contract_terms_url))
        if entry is not None and entry[0] == m.rule_doc_deps and entry[1] == (enc_ver, content):
            self.incremental_cache_hits += 1
            return entry[2]
        self.incremental_cache_misses += 1
        vec = self.encoder.encode_market(
            m, event=ev, rulebook=rulebooks.get(m.contract_terms_url)
        ).astype(np.float32)
        self._market_vec_cache[key] = (m.rule_doc_deps, (enc_ver, content), vec)
        return vec

    def _invalidate_embedding_caches(self, invalidated_rule_deps: frozenset[str]) -> None:
        if not invalidated_rule_deps:
            return
        for cache in (self._event_vec_cache, self._market_vec_cache):
            for k in [k for k, (rdeps, _, _) in cache.items() if rdeps and not rdeps.isdisjoint(invalidated_rule_deps)]:
                del cache[k]

    @staticmethod
    def _compute_graded_clash_divergence(
        pm: UniversalMarket,
        km: UniversalMarket,
        token_jacc: float,
    ) -> tuple[float | None, float, float]:
        """Compute continuous graded legal-clash divergence in `[0.01, 0.90]` (ZERO binary collapse!).

        Combines three objective observable divergence dimensions:
          1. Close-time gap `|t_pmus - t_kalshi|` (hours): a 24h+ cutoff mismatch creates real
             resolution-window divergence mass (e.g., Dec 24 vs Dec 31 BoJ / year-end deadlines).
          2. Authoritative source-agency Jaccard overlap between PMUS CFTC terms and Kalshi sources.
          3. Proposition/clause token mismatch (`1 - token_jacc`).
        """
        gap_hours: float | None = None
        time_div = 0.05
        if pm.close_time_ms is not None and km.close_time_ms is not None:
            gap_hours = abs(pm.close_time_ms - km.close_time_ms) / 3_600_000.0
            # Smooth saturating horizon divergence: 0h -> 0.0, 24h -> ~0.12, 168h (7d) -> ~0.35
            time_div = min(0.45, 0.45 * (1.0 - math.exp(-gap_hours / 120.0)))

        pm_src = {s.lower().strip() for s in pm.settlement_sources if s.strip()}
        km_src = {s.lower().strip() for s in km.settlement_sources if s.strip()}
        if pm_src and km_src:
            src_jacc = len(pm_src & km_src) / max(1, len(pm_src | km_src))
            src_div = 0.20 * (1.0 - src_jacc)
        else:
            src_jacc = 0.0
            src_div = 0.08  # Unconfirmed agency parity retains honest small clash mass

        prop_div = 0.25 * (1.0 - max(0.0, min(1.0, token_jacc)))
        total_div = max(0.01, min(0.90, time_div + src_div + prop_div))
        return (round(gap_hours, 2) if gap_hours is not None else None), round(src_jacc, 4), round(total_div, 4)

    def discover_cross_venue_clashes(
        self,
        snapshot: UniversalSnapshot,
        *,
        max_candidates: int = 40,
        max_stage1_event_pairs: int = 300,
        top_matches_per_event: int = 3,
    ) -> list[CrossVenueClashCandidate]:
        """Full-universe 100%-coverage multi-match vectorized latent retrieval linking PMUS <-> Kalshi.

        - Multi-match retrieval (`top_matches_per_event`, NEVER top-1 `argmax`-only!) so a PMUS event
          relating to multiple Kalshi deadline/series events retains ALL matching pairs above threshold.
        - Retains explicit unexplored-search accounting (`last_unexplored_event_pairs_count`,
          `last_unexplored_candidate_pairs_count`, `last_max_unexplored_cosine`) whenever compute caps
          leave above-threshold pairs uninspected.
        """
        self.last_unexplored_event_pairs_count = 0
        self.last_unexplored_candidate_pairs_count = 0
        self.last_max_unexplored_cosine = 0.0

        pm_events: list[tuple[UniversalEvent, list[UniversalMarket]]] = []
        ka_events: list[tuple[UniversalEvent, list[UniversalMarket]]] = []
        pm_total_mkts = 0
        ka_total_mkts = 0
        for ev in snapshot.events:
            q_mkts = [m for m in ev.markets if m.executable and (m.best_bid is not None or m.best_ask is not None)]
            if not q_mkts:
                continue
            if ev.venue == VenueKind.PMUS:
                pm_events.append((ev, q_mkts))
                pm_total_mkts += len(q_mkts)
            elif ev.venue == VenueKind.KALSHI:
                ka_events.append((ev, q_mkts))
                ka_total_mkts += len(q_mkts)
        if not pm_events or not ka_events:
            return []

        top_r = max(1, int(top_matches_per_event))
        scored_pairs: list[tuple[float, UniversalMarket, UniversalEvent, UniversalMarket, UniversalEvent]] = []

        if pm_total_mkts <= 900 and ka_total_mkts <= 900:
            pm_sel = [(m, ev) for ev, ms in pm_events for m in ms]
            ka_sel = [(m, ev) for ev, ms in ka_events for m in ms]
            pm_mat = np.vstack([self._get_or_encode_market(m, ev, snapshot.rulebooks) for m, ev in pm_sel])
            ka_mat = np.vstack([self._get_or_encode_market(m, ev, snapshot.rulebooks) for m, ev in ka_sel])
            sim_mat = pm_mat @ ka_mat.T
            for i in range(len(pm_sel)):
                row = sim_mat[i]
                above_js = np.flatnonzero(row >= self.cross_venue_min_cosine)
                if len(above_js) == 0:
                    continue
                if len(above_js) > top_r:
                    ord_idx = np.argsort(-row[above_js])
                    kept_js = above_js[ord_idx[:top_r]]
                    dropped_js = above_js[ord_idx[top_r:]]
                    self.last_unexplored_candidate_pairs_count += int(len(dropped_js))
                    self.last_max_unexplored_cosine = max(
                        self.last_max_unexplored_cosine, float(row[int(dropped_js[0])])
                    )
                else:
                    kept_js = above_js
                pm, pev = pm_sel[i]
                for j in kept_js:
                    cos_val = float(row[int(j)])
                    km, kev = ka_sel[int(j)]
                    scored_pairs.append((cos_val, pm, pev, km, kev))
            scored_pairs.sort(key=lambda t: t[0], reverse=True)
        else:
            # Stage A: 100%-coverage multi-match event-level BLAS matmul in float32 chunks
            pm_ev_mat = np.vstack([self._get_or_encode_event(ev, snapshot.rulebooks) for ev, _ in pm_events])
            ka_ev_mat = np.vstack([self._get_or_encode_event(ev, snapshot.rulebooks) for ev, _ in ka_events])
            ev_hits: list[tuple[float, int, int]] = []
            chunk_sz = 1000
            ev_floor = max(0.28, self.cross_venue_min_cosine - 0.12)
            for start in range(0, len(pm_events), chunk_sz):
                sub = pm_ev_mat[start : start + chunk_sz] @ ka_ev_mat.T
                for r_i in range(sub.shape[0]):
                    row = sub[r_i]
                    above_js = np.flatnonzero(row >= ev_floor)
                    if len(above_js) == 0:
                        continue
                    if len(above_js) > top_r:
                        ord_idx = np.argsort(-row[above_js])
                        kept_js = above_js[ord_idx[:top_r]]
                        dropped_js = above_js[ord_idx[top_r:]]
                        self.last_unexplored_event_pairs_count += int(len(dropped_js))
                        self.last_max_unexplored_cosine = max(
                            self.last_max_unexplored_cosine, float(row[int(dropped_js[0])])
                        )
                    else:
                        kept_js = above_js
                    for j in kept_js:
                        ev_hits.append((float(row[int(j)]), start + r_i, int(j)))
            ev_hits.sort(key=lambda t: t[0], reverse=True)

            if len(ev_hits) > max_stage1_event_pairs:
                self.last_unexplored_event_pairs_count += len(ev_hits) - max_stage1_event_pairs
                self.last_max_unexplored_cosine = max(
                    self.last_max_unexplored_cosine, float(ev_hits[max_stage1_event_pairs][0])
                )

            # Stage B: Multi-match child-market scoring inside top matched event pairs
            for _, pi, ki in ev_hits[:max_stage1_event_pairs]:
                pev, pm_ms = pm_events[pi]
                kev, ka_ms = ka_events[ki]
                pm_m = np.vstack([self._get_or_encode_market(m, pev, snapshot.rulebooks) for m in pm_ms])
                ka_m = np.vstack([self._get_or_encode_market(m, kev, snapshot.rulebooks) for m in ka_ms])
                sm = pm_m @ ka_m.T
                for r_i in range(sm.shape[0]):
                    row = sm[r_i]
                    above_js = np.flatnonzero(row >= self.cross_venue_min_cosine)
                    if len(above_js) == 0:
                        continue
                    if len(above_js) > top_r:
                        ord_idx = np.argsort(-row[above_js])
                        kept_js = above_js[ord_idx[:top_r]]
                        dropped_js = above_js[ord_idx[top_r:]]
                        self.last_unexplored_candidate_pairs_count += int(len(dropped_js))
                        self.last_max_unexplored_cosine = max(
                            self.last_max_unexplored_cosine, float(row[int(dropped_js[0])])
                        )
                    else:
                        kept_js = above_js
                    for j in kept_js:
                        scored_pairs.append(
                            (float(row[int(j)]), pm_ms[r_i], pev, ka_ms[int(j)], kev)
                        )
            scored_pairs.sort(key=lambda t: t[0], reverse=True)

        candidates: list[CrossVenueClashCandidate] = []
        seen_cids: set[str] = set()
        for cos_val, pm, pev, km, kev in scored_pairs:
            cid = f"clash:{pm.market_id}::{km.market_id}"
            if cid in seen_cids:
                continue
            toks_pm = set(_tokenize_canonical(f"{pev.title} {pm.title} {pm.subtitle}"))
            toks_km = set(_tokenize_canonical(f"{kev.title} {km.title} {km.subtitle}"))
            if not toks_pm or not toks_km:
                continue
            inter = len(toks_pm & toks_km)
            jacc = inter / max(1, len(toks_pm | toks_km))
            if jacc < self.cross_venue_min_token_jaccard or inter < 2:
                continue

            gap_h, src_jacc, clash_div = self._compute_graded_clash_divergence(pm, km, jacc)
            if gap_h is not None and gap_h > self.cross_venue_max_time_gap_hours:
                continue
            seen_cids.add(cid)
            if len(candidates) >= max_candidates:
                self.last_unexplored_candidate_pairs_count += 1
                self.last_max_unexplored_cosine = max(self.last_max_unexplored_cosine, float(cos_val))
                continue
            candidates.append(
                CrossVenueClashCandidate(
                    candidate_id=cid,
                    pmus_market=pm,
                    kalshi_market=km,
                    pmus_event_title=pev.title,
                    kalshi_event_title=kev.title,
                    latent_cosine=round(cos_val, 4),
                    token_overlap_jaccard=round(jacc, 4),
                    close_time_gap_hours=gap_h,
                    source_agency_jaccard=src_jacc,
                    graded_clash_divergence=clash_div,
                    is_novel_involved=bool(pm.is_novel_listing or km.is_novel_listing),
                )
            )
        return candidates

    def discover_opra_links(
        self,
        snapshot: UniversalSnapshot,
        *,
        max_links: int = 40,
    ) -> list[CrossAssetOPRALink]:
        """Connect live US OPRA model-free digital surfaces strictly to financial/price-anchored markets.

        Prevents surface token collisions (e.g. `TSLA` options linking to non-equity propositions
        such as "TIME Person of the Year" or "Presidential Run") by requiring either a numeric
        strike/threshold OR an explicit financial/macro/equity/crypto category!
        """
        if not snapshot.opra_surfaces:
            return []
        fin_cats = {"finance", "macro", "crypto", "financials", "economics", "companies"}
        links: list[CrossAssetOPRALink] = []
        for ev in snapshot.events:
            ev_cat_l = ev.category.lower()
            ev_tokens = set(_tokenize_canonical(f"{ev.title} {ev.category}"))
            for m in ev.markets:
                if not m.executable or (m.best_bid is None and m.best_ask is None):
                    continue
                if m.numeric_threshold is None and ev_cat_l not in fin_cats:
                    continue
                m_tokens = ev_tokens | set(_tokenize_canonical(f"{m.title} {m.subtitle} {m.subcategory}"))
                sub_up = str(m.subcategory or "").upper()
                for u, surf in snapshot.opra_surfaces.items():
                    anchors = _OPRA_ENTITY_TERMS.get(u, frozenset({u.lower()}))
                    # Guard against PMUS using eventSubcategory="COIN" for all crypto tokens (BTC/ETH/SOL)
                    direct_sub = (sub_up == u and u != "COIN")
                    overlap = len(m_tokens & anchors)
                    if not direct_sub and overlap == 0:
                        continue
                    score = 1.0 if direct_sub else min(0.95, 0.45 + 0.25 * overlap)

                    matched_strike: float | None = None
                    p_lo: float | None = None
                    p_hi: float | None = None
                    violation = 0.0
                    m_mid = float(m.midpoint) if m.midpoint is not None else None

                    # If contract has a numeric threshold on the same price scale AND matching fixing horizon
                    # (`<= 36h` maturity gap — NEVER comparing Dec 2027 options to Dec 2026 contracts!),
                    # check exact Breeden-Litzenberger digital envelope!
                    fixing_match = True
                    if m.close_time_ms is not None and len(str(surf.expiration_date or "")) >= 10:
                        try:
                            from datetime import datetime, timezone

                            opt_dt = datetime.strptime(str(surf.expiration_date)[:10], "%Y-%m-%d").replace(
                                hour=21, minute=0, second=0, tzinfo=timezone.utc
                            )
                            gap_h = abs(int(opt_dt.timestamp() * 1000) - int(m.close_time_ms)) / 3_600_000.0
                            fixing_match = gap_h <= 36.0
                        except ValueError:
                            fixing_match = False
                    if fixing_match and m.numeric_threshold is not None and surf.digital_bounds and surf.spot_price > 0:
                        k_f = float(m.numeric_threshold)
                        spot_f = float(surf.spot_price)
                        if 0.3 * spot_f <= k_f <= 3.0 * spot_f:
                            # Find closest OPRA strike or enclosing monotone bounds
                            below = [b for b in surf.digital_bounds if float(b.strike) <= k_f]
                            above = [b for b in surf.digital_bounds if float(b.strike) >= k_f]
                            if below or above:
                                p_hi_raw = float(below[-1].prob_above_hi) if below else 1.0
                                p_lo_raw = float(above[0].prob_above_lo) if above else 0.0
                                if p_lo_raw <= p_hi_raw:
                                    matched_strike = k_f
                                    if m.threshold_direction == "below":
                                        # P(S_T <= K) = 1 - P(S_T >= K)
                                        p_lo, p_hi = round(1.0 - p_hi_raw, 6), round(1.0 - p_lo_raw, 6)
                                    else:
                                        p_lo, p_hi = round(p_lo_raw, 6), round(p_hi_raw, 6)
                                    if m.best_ask is not None and float(m.best_ask) < p_lo:
                                        violation = round(p_lo - float(m.best_ask), 6)
                                    elif m.best_bid is not None and float(m.best_bid) > p_hi:
                                        violation = round(float(m.best_bid) - p_hi, 6)

                    links.append(
                        CrossAssetOPRALink(
                            link_id=f"opra:{u}:{m.venue.value}:{m.market_id}",
                            underlying=u,
                            market=m,
                            event_title=ev.title,
                            surface=surf,
                            alignment_score=round(score, 4),
                            matched_strike=matched_strike,
                            opra_prob_above_lo=p_lo,
                            opra_prob_above_hi=p_hi,
                            market_mid=round(m_mid, 4) if m_mid is not None else None,
                            envelope_violation_usd=violation,
                        )
                    )
                    break  # strongest underlying match per market

        links.sort(key=lambda x: (-x.envelope_violation_usd, -x.alignment_score))
        return links[:max_links]

    def discover_external_scopes(
        self, snapshot: UniversalSnapshot,
    ) -> tuple[tuple[ExternalScopeProposal, ...], int]:
        """Propose scopes over unpooled passages and count incidences left outside them."""
        def source_texts(value: Any) -> list[str]:
            if isinstance(value, str):
                return [value] if value.strip() else []
            if isinstance(value, Mapping):
                return [text for item in value.values() for text in source_texts(item)]
            if isinstance(value, (tuple, list)):
                return [text for item in value for text in source_texts(item)]
            return []

        def by_instrument(item: tuple[VenueKind, str]) -> tuple[str, str]:
            return item[0].value, item[1]

        sources = {s.obs_dep_key: s for s in snapshot.visible_external_signals}
        listings = sorted(((ev, m) for ev in snapshot.events for m in ev.markets),
                          key=lambda e_m: by_instrument((e_m[1].venue, e_m[1].market_id)))
        novel = {(m.venue, m.market_id) for ev, m in listings if ev.is_novel_listing or m.is_novel_listing}
        matches: dict[str, list[ExternalPassageMatch]] = {version: [] for version in sources}
        sources_encoded = {
            version: self.encoder.encode_passages((
                signal.entity_key, *source_texts(signal.payload),
                json.dumps(dict(signal.payload), sort_keys=True, ensure_ascii=False, default=str),
            ))
            for version, signal in sorted(sources.items()) if listings
        }
        # Blocks bound matrix memory. Every block and every source passage is scored.
        for start in range(0, len(listings), 256) if sources_encoded else ():
            block = listings[start:start + 256]
            texts = [self.encoder.market_texts(m, ev, snapshot.rulebooks.get(m.contract_terms_url)) for ev, m in block]
            encoded = {text: self.encoder.encode_passages((text,)) for text in dict.fromkeys(t for ts in texts for t in ts)}
            entries = [tuple(encoded[t] for t in ts) for ts in texts]
            flat_addresses = tuple(addr for entry in entries for addresses, _ in entry for addr in addresses)
            matrices = [matrix for entry in entries for _, matrix in entry if len(matrix)]
            if not matrices:
                continue
            flat_vectors = np.concatenate(matrices, axis=0)
            cuts = np.cumsum([0, *(sum(len(addresses) for addresses, _ in entry) for entry in entries)])
            for version, (source_addresses, source_vectors) in sources_encoded.items():
                best_scores = np.full(len(flat_addresses), -np.inf)
                best_source = np.zeros(len(flat_addresses), dtype=int)
                columns = np.arange(len(flat_addresses))
                for offset in range(0, len(source_vectors), 128):
                    similarities = source_vectors[offset:offset + 128] @ flat_vectors.T
                    indices = similarities.argmax(axis=0)
                    scores = similarities[indices, columns]
                    higher = scores > best_scores
                    best_scores[higher] = scores[higher]
                    best_source[higher] = offset + indices[higher]
                for (_, market), first, last in zip(block, cuts[:-1], cuts[1:], strict=True):
                    if first == last:
                        continue
                    best = first + best_scores[first:last].argmax()
                    if best_scores[best] >= self.external_min_cosine:
                        matches[version].append(ExternalPassageMatch(
                            (market.venue, market.market_id), version, source_addresses[best_source[best]],
                            flat_addresses[best], float(best_scores[best]),
                        ))

        by_novel: dict[tuple[VenueKind, str], list[ExternalPassageMatch]] = {key: [] for key in novel}
        inward = []
        for version, group in sorted(matches.items()):
            ranked = tuple(sorted(group, key=lambda match: (-match.cosine, by_instrument(match.instrument))))
            inward.append(ExternalScopeProposal((sources[version],), tuple(match.instrument for match in ranked), ranked))
            for match in ranked:
                if match.instrument in by_novel:
                    by_novel[match.instrument].append(match)
        outward = tuple(
            ExternalScopeProposal(
                tuple(sources[m.source_version] for m in group), (key,), tuple(group), originating_listing=key,
            )
            for key, group in sorted(by_novel.items(), key=lambda item: by_instrument(item[0]))
        )
        return (*inward, *outward), len(listings) * len(sources) - sum(map(len, matches.values()))

    def build_universe_entailment_graph(
        self,
        snapshot: UniversalSnapshot,
        *,
        clashes: Sequence[CrossVenueClashCandidate] = (),
        extra_licensed_edges: Sequence[EntailmentEdge] = (),
        extra_cardinality_bounds: Sequence[CardinalityBound] = (),
    ) -> EntailmentCoverGraph:
        """Compile generalized governing-evidence entailment & cardinality graph across ALL markets in `snapshot`.

        - Governing-evidence licensed edges (`licensed_by_governing_evidence=True`, `delta == 0`):
          1. Same-event / same-fixing monotone `above` ladders (`K_1 < K_2` => `K_1` covers `K_2` + contrapositive).
          2. Same-event / same-fixing monotone `below` ladders (`K_1 < K_2` => `K_2` covers `K_1` + contrapositive).
          3. Same-event cumulative deadline ladders (`PMUS_TIME_LADDER`: `T_1 < T_2` => `T_2` covers `T_1`).
          4. General governing-evidence linear cardinality bounds `∑_{m in E} y_m <= K_max` for ANY `K_max >= 1`
             (single-winner `k = 1`, multi-winner Top-k, and open-world `max(admissible_k_bounds)` — ZERO `k == 1` collapse!).
          5. Any caller/S1-supplied `extra_licensed_edges` & `extra_cardinality_bounds`.
        - Latent semantic cross-venue proposals (`licensed_by_governing_evidence=False`):
          High-similarity `clashes` are attached strictly to `proposed_unlicensed_edges` so fast semantic
          retrieval proposes new relations across the universe without EVER certifying a floor until verified
          (`unverified_semantic_proposal_cannot_certify_floor`).
        """
        graph = EntailmentCoverGraph()

        for ev in snapshot.events:
            exec_mkts = [m for m in ev.markets if m.executable]
            if len(exec_mkts) < 2:
                continue

            # 1 & 2. Monotone numeric threshold ladders (`above` & `below`) grouped by (fixing horizon, subcategory)
            above_groups: dict[tuple[int | None, str], list[UniversalMarket]] = {}
            below_groups: dict[tuple[int | None, str], list[UniversalMarket]] = {}
            for m in exec_mkts:
                if m.numeric_threshold is None:
                    continue
                t_bucket = (int(m.close_time_ms) // 60_000) if m.close_time_ms is not None else None
                gkey = (t_bucket, str(m.subcategory or ""))
                if m.threshold_direction == "above":
                    above_groups.setdefault(gkey, []).append(m)
                elif m.threshold_direction == "below":
                    below_groups.setdefault(gkey, []).append(m)

            for mkts in above_groups.values():
                if len(mkts) < 2:
                    continue
                by_k: dict[float, list[UniversalMarket]] = {}
                for m in mkts:
                    by_k.setdefault(float(m.numeric_threshold), []).append(m)  # type: ignore[arg-type]
                ks = sorted(by_k.keys())
                for k_val in ks:
                    same_k = by_k[k_val]
                    if len(same_k) > 1:
                        anchor = same_k[0]
                        for other in same_k[1:]:
                            graph.add_edge(
                                EntailmentEdge(
                                    covering_lit=(anchor.market_id, "SIDE_BUY"),
                                    covered_lit=(other.market_id, "SIDE_BUY"),
                                    shortfall_bound_delta=0.0,
                                    licensed_by_governing_evidence=True,
                                    provenance=f"same_strike_above:{ev.event_id}:{k_val}",
                                    relation_family="monotone_strike_above",
                                )
                            )
                            graph.add_edge(
                                EntailmentEdge(
                                    covering_lit=(other.market_id, "SIDE_BUY"),
                                    covered_lit=(anchor.market_id, "SIDE_BUY"),
                                    shortfall_bound_delta=0.0,
                                    licensed_by_governing_evidence=True,
                                    provenance=f"same_strike_above:{ev.event_id}:{k_val}",
                                    relation_family="monotone_strike_above",
                                )
                            )
                for k_lo, k_hi in zip(ks, ks[1:]):
                    # Above ladder: `S_T >= k_hi` implies `S_T >= k_lo`, so `k_lo` covers `k_hi`!
                    m_lo = by_k[k_lo][0]
                    m_hi = by_k[k_hi][0]
                    graph.add_edge(
                        EntailmentEdge(
                            covering_lit=(m_lo.market_id, "SIDE_BUY"),
                            covered_lit=(m_hi.market_id, "SIDE_BUY"),
                            shortfall_bound_delta=0.0,
                            licensed_by_governing_evidence=True,
                            provenance=f"monotone_above:{ev.event_id}:{k_lo}<={k_hi}",
                            relation_family="monotone_strike_above",
                        )
                    )

            for mkts in below_groups.values():
                if len(mkts) < 2:
                    continue
                by_k_b: dict[float, list[UniversalMarket]] = {}
                for m in mkts:
                    by_k_b.setdefault(float(m.numeric_threshold), []).append(m)  # type: ignore[arg-type]
                ks_b = sorted(by_k_b.keys())
                for k_val in ks_b:
                    same_k = by_k_b[k_val]
                    if len(same_k) > 1:
                        anchor = same_k[0]
                        for other in same_k[1:]:
                            graph.add_edge(
                                EntailmentEdge(
                                    covering_lit=(anchor.market_id, "SIDE_BUY"),
                                    covered_lit=(other.market_id, "SIDE_BUY"),
                                    shortfall_bound_delta=0.0,
                                    licensed_by_governing_evidence=True,
                                    provenance=f"same_strike_below:{ev.event_id}:{k_val}",
                                    relation_family="monotone_strike_below",
                                )
                            )
                            graph.add_edge(
                                EntailmentEdge(
                                    covering_lit=(other.market_id, "SIDE_BUY"),
                                    covered_lit=(anchor.market_id, "SIDE_BUY"),
                                    shortfall_bound_delta=0.0,
                                    licensed_by_governing_evidence=True,
                                    provenance=f"same_strike_below:{ev.event_id}:{k_val}",
                                    relation_family="monotone_strike_below",
                                )
                            )
                for k_lo, k_hi in zip(ks_b, ks_b[1:]):
                    # Below ladder: `S_T <= k_lo` implies `S_T <= k_hi`, so `k_hi` covers `k_lo`!
                    m_lo = by_k_b[k_lo][0]
                    m_hi = by_k_b[k_hi][0]
                    graph.add_edge(
                        EntailmentEdge(
                            covering_lit=(m_hi.market_id, "SIDE_BUY"),
                            covered_lit=(m_lo.market_id, "SIDE_BUY"),
                            shortfall_bound_delta=0.0,
                            licensed_by_governing_evidence=True,
                            provenance=f"monotone_below:{ev.event_id}:{k_lo}<={k_hi}",
                            relation_family="monotone_strike_below",
                        )
                    )

            # 3. Monotone cumulative deadline ladders (`PMUS_TIME_LADDER`: "by Dec 31" covers "by Jun 30")
            if ev.collateral_return_type == "PMUS_TIME_LADDER" or bool(ev.metadata.get("is_time_ladder")):
                dated = [m for m in exec_mkts if m.close_time_ms is not None]
                if len(dated) >= 2:
                    by_t: dict[int, list[UniversalMarket]] = {}
                    for m in dated:
                        by_t.setdefault(int(m.close_time_ms), []).append(m)  # type: ignore[arg-type]
                    ts = sorted(by_t.keys())
                    for t_lo, t_hi in zip(ts, ts[1:]):
                        m_early = by_t[t_lo][0]
                        m_late = by_t[t_hi][0]
                        graph.add_edge(
                            EntailmentEdge(
                                covering_lit=(m_late.market_id, "SIDE_BUY"),
                                covered_lit=(m_early.market_id, "SIDE_BUY"),
                                shortfall_bound_delta=0.0,
                                licensed_by_governing_evidence=True,
                                provenance=f"time_ladder:{ev.event_id}:{t_lo}<={t_hi}",
                                relation_family="monotone_deadline",
                            )
                        )

            # 4. General governing-evidence linear cardinality bounds `∑_{m in E} y_m <= K_max` (ALL k >= 1!)
            #    Never collapses to binary `k == 1`, NEVER emits an upper bound from `"at_least"` lower
            #    bounds (Lean `lower_bound_cannot_certify_short_basket`), and NEVER emits from unverified
            #    PMUS guesses! Always respects `max(admissible_k_bounds)` when surviving bounds exist.
            k_max_bound: float | None = None
            bound_prov = ""
            ev_rel = str(ev.metadata.get("cardinality_relation") or "")
            card_cert, card_cert_src = is_event_cardinality_certified(ev)
            adm_k = ev.metadata.get("admissible_k_bounds")
            if ev_rel == "at_least":
                k_max_bound = None
            elif ev.metadata.get("verified_payout_sum_bound") is not None:
                k_max_bound = float(ev.metadata["verified_payout_sum_bound"])
                if isinstance(adm_k, (list, tuple)) and adm_k:
                    k_max_bound = max(k_max_bound, float(max(adm_k)))
                bound_prov = f"verified_payout_sum_bound:{ev.event_id}"
            elif card_cert and isinstance(adm_k, (list, tuple)) and adm_k:
                k_max_bound = float(max(adm_k))
                bound_prov = f"admissible_k_bounds:{card_cert_src}:{ev.event_id}"
            elif card_cert and ev.metadata.get("cardinality_k") is not None:
                k_max_bound = float(ev.metadata["cardinality_k"])
                bound_prov = f"cardinality_k:{card_cert_src}:{ev.event_id}"
            elif card_cert and ev.mutually_exclusive:
                # Certified exchange clearing (`MECNET`) or mathematically disjoint typed numeric ranges
                k_max_bound = 1.0
                bound_prov = f"{card_cert_src}:{ev.event_id}"

            if k_max_bound is not None and 0.0 < k_max_bound < len(exec_mkts):
                graph.add_cardinality_bound(
                    CardinalityBound(
                        event_id=ev.event_id,
                        venue=ev.venue,
                        market_ids=tuple(m.market_id for m in exec_mkts),
                        max_payout_sum_k=k_max_bound,
                        licensed_by_governing_evidence=True,
                        provenance=bound_prov,
                    )
                )

        # 5. Caller/S1-verified governing-evidence edges & cardinality bounds
        for e in extra_licensed_edges:
            graph.add_edge(e)
        for cb in extra_cardinality_bounds:
            graph.add_cardinality_bound(cb)

        # 6. Latent semantic cross-venue proposals (`licensed_by_governing_evidence=False` -> research VoI only!)
        for clash in clashes:
            if clash.latent_cosine < 0.45:
                continue
            graph.add_edge(
                EntailmentEdge(
                    covering_lit=(clash.pmus_market.market_id, "SIDE_BUY"),
                    covered_lit=(clash.kalshi_market.market_id, "SIDE_BUY"),
                    shortfall_bound_delta=float(clash.graded_clash_divergence),
                    licensed_by_governing_evidence=False,
                    provenance=f"latent_clash:{clash.candidate_id}:cos={clash.latent_cosine:.3f}",
                    relation_family="latent_cross_venue_proposal",
                )
            )
            graph.add_edge(
                EntailmentEdge(
                    covering_lit=(clash.kalshi_market.market_id, "SIDE_BUY"),
                    covered_lit=(clash.pmus_market.market_id, "SIDE_BUY"),
                    shortfall_bound_delta=float(clash.graded_clash_divergence),
                    licensed_by_governing_evidence=False,
                    provenance=f"latent_clash:{clash.candidate_id}:cos={clash.latent_cosine:.3f}",
                    relation_family="latent_cross_venue_proposal",
                )
            )

        return graph

    def search_market_proposals(self, snapshot: UniversalSnapshot) -> SemanticSearchPublication:
        """Run corpus retrieval outside the funded decision, then stamp the publication."""
        self._invalidate_embedding_caches(snapshot.invalidated_rule_deps)
        clashes = tuple(self.discover_cross_venue_clashes(snapshot))
        external_scopes, outside = self.discover_external_scopes(snapshot)
        instruments = {(m.venue, m.market_id) for c in clashes for m in (c.pmus_market, c.kalshi_market)}
        instruments.update(key for p in external_scopes for key in p.instruments)
        versions = snapshot.listing_versions(instruments)
        return SemanticSearchPublication(
            time.time_ns() // 1_000_000, snapshot.snapshot_id, {key: version for key, (_, version) in versions.items()},
            clashes, external_scopes, self.last_unexplored_event_pairs_count,
            self.last_unexplored_candidate_pairs_count, self.last_max_unexplored_cosine, outside,
        )

    def analyze_snapshot(
        self,
        snapshot: UniversalSnapshot,
        *,
        extra_licensed_edges: Sequence[EntailmentEdge] = (),
        extra_cardinality_bounds: Sequence[CardinalityBound] = (),
        semantic_search: SemanticSearchPublication | None = None,
        search_inline: bool = True,
    ) -> LatentDiscoveryReport:
        """Run full universal latent discovery, generalized entailment graph compilation & 3-axis ATMS invalidation."""
        inv_cnt = self.atms_cache.invalidate_deltas(
            invalidated_rule_deps=snapshot.invalidated_rule_deps,
            invalidated_obs_deps=snapshot.invalidated_obs_deps,
        )
        if search_inline and semantic_search is None:
            semantic_search = replace(self.search_market_proposals(snapshot), available_at_ms=snapshot.as_of_ms)
        publication = semantic_search if semantic_search and semantic_search.available_at_ms <= snapshot.as_of_ms else None
        clashes: tuple[CrossVenueClashCandidate, ...] = ()
        external_scopes: tuple[ExternalScopeProposal, ...] = ()
        if publication is not None:
            current = snapshot.listing_versions(set(publication.listing_versions))
            matched = {key: m for key, (m, version) in current.items() if publication.listing_versions[key] == version}
            rebound = []
            for c in publication.cross_venue_clashes:
                pm = matched.get((c.pmus_market.venue, c.pmus_market.market_id))
                ka = matched.get((c.kalshi_market.venue, c.kalshi_market.market_id))
                if pm is not None and ka is not None:
                    rebound.append(replace(c, pmus_market=pm, kalshi_market=ka))
            clashes = tuple(rebound)
            source_versions = {source.obs_dep_key for source in snapshot.visible_external_signals}
            external_scopes = tuple(scope for scope in publication.external_scopes
                if all(k in matched for k in scope.instruments)
                and all(source.obs_dep_key in source_versions for source in scope.sources))
        opra_links = tuple(self.discover_opra_links(snapshot))
        ent_graph = self.build_universe_entailment_graph(
            snapshot,
            clashes=clashes,
            extra_licensed_edges=extra_licensed_edges,
            extra_cardinality_bounds=extra_cardinality_bounds,
        )
        novel_hits = (
            sum(1 for c in clashes if c.is_novel_involved)
            + sum(1 for scope in external_scopes if scope.originating_listing is not None and scope.matches)
        )
        return LatentDiscoveryReport(
            snapshot_id=snapshot.snapshot_id,
            cross_venue_clashes=clashes,
            opra_links=opra_links,
            external_scopes=external_scopes,
            external_pairs_outside_selection=publication.external_pairs_outside_selection if publication else 0,
            novel_market_discoveries=novel_hits,
            atms_invalidated_entries=inv_cnt,
            unexplored_event_pairs_count=publication.unexplored_event_pairs_count if publication else 0,
            unexplored_candidate_pairs_count=publication.unexplored_candidate_pairs_count if publication else 0,
            max_unexplored_cosine=round(publication.max_unexplored_cosine, 4) if publication else 0.0,
            entailment_graph=ent_graph,
            entailment_edges_count=len(ent_graph.licensed_edges),
            cardinality_bounds_count=len(ent_graph.cardinality_bounds),
            proposed_entailment_edges_count=len(ent_graph.proposed_unlicensed_edges),
            search_publication_id=publication.snapshot_id if publication else None,
        )
