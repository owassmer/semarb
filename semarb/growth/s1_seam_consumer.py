"""Canonical `s1-lab` ↔ `semarb` Seam Consumer & Settlement-Scope Resolution Bridge.

Checkably faithful Python realization of `lean/SemArb/S1SeamBridge.lean` (5 zero-`sorryAx`
theorems verified strictly on `[propext, Classical.choice, Quot.sound]`), wired directly to
`s1-lab`'s canonical wire contracts (`s1lab.cumulative.{CredalState, PublishedDerivation,
ReadTrace, ProvenanceStratum}` and `s1lab.quantitative_credal.{RandomSet, PBox}`) via both
native JSON dicts and duck-typed Python objects — with ZERO prose pattern matching, ZERO binary
`{0, 1}` collapse, ZERO slow-reader `UNEXAMINED` states, and ZERO mutation of `s1-lab`.

Core guarantees enforced by construction:
1. **Theorem S1.1 (`s1_derivation_stratum_and_trace_sound`):**
   - Rejects any `query_hyp` derivation unconditionally (`ProvenanceFlowError` / `PermissionError`,
     Goguen–Meseguer non-interference).
   - Replays EVERY `ReadTrace` entry — explicitly including empty governance lookups
     `("gov", (domain,))` — so a newly added governance rule, exchange clarification, or PDF
     revision immediately invalidates cached derivations.
   - Verifies 100% SHA-256 listing-set coverage (`listing_fingerprint`) and governing PDF hashes.
2. **Theorem S1.2 (`prorata_tie_preserves_unit_payout_cap`):**
   - Distinguishes pro-rata `$1 / m` tie splits (which preserve `∑ y_i <= 1` for every `m >= 1`)
     from independent multi-winner payouts (`∑ y_i <= k`).
3. **Theorem S1.3 (`credal_pbox_settlement_short_basket_floor`):**
   - Retains the full non-convex surviving payout-cap family `admissible_payout_caps` and optional
     exact rational `RandomSet` / `PBox` (`S1PayoutRandomSet`) without collapsing to a single mode.
   - Governs short-basket structural certification strictly by `K_sup = max(admissible_payout_caps)`
     (honoring `admissible_upper_bound_family_governed_by_max` and `losslessDisagreementCollapse`)
     while simultaneously exposing exact Choquet / `RandomSet` lower expected surplus bounds.
4. **End-to-End Automated Consumer for `settlement_scope` Inquiries:**
   - Extracts priced `settlement_scope` inquiries (`break_even_total_payout`, `pnl_at_unit_total_payout`,
     `pnl_if_all_pay`, verbatim governing PDF text + SHA-256, listing fingerprints) from
     `ControllerCycleSummary.ranked_information_actions`, resolves them against a verified
     `s1-lab` derivation store or live `s1-lab` resolver callback, and feeds ONLY cryptographically
     validated certificates straight back into `UniversalSnapshot` and `UniversalBothSidesController`
     on the SAME portfolio and bankroll!
"""

from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from dataclasses import asdict, dataclass, field, replace
from fractions import Fraction
import json
import math
from pathlib import Path
from typing import TYPE_CHECKING, Any, Callable, Iterable, Mapping, Protocol, Sequence, runtime_checkable

from semarb.core.epistemic import as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_seam import (
    CredalAmbiguitySpec,
    LinearLawConstraint,
    ProvenanceTag,
    S1BeliefPacket,
    SeamContract,
    WorldAtom,
)
from semarb.universe.models import (
    ExternalSignalRecord,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    sha256_canonical,
)
from semarb.universe.settlement_bindings import SettlementBound, listing_fingerprint

if TYPE_CHECKING:
    from semarb.latent.world_model import ExternalScopeProposal

VALID_PUBLIC_STRATA: frozenset[str] = frozenset({"record_obs", "corpus_decl", "def_eq", "norm_conseq"})
FORBIDDEN_PUBLISH_STRATUM: str = "query_hyp"
VALID_TIE_SPLIT_MODES: frozenset[str] = frozenset({"prorata_unit_sum", "full_dollar_per_winner", "open"})


class S1ProvenanceViolation(PermissionError):
    """Raised on illicit `query_hyp` publication or broken provenance flow across the `s1-lab` seam."""


def _to_exact_fraction(val: Any) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, bool):
        return Fraction(1) if val else Fraction(0)
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, dict) and "__fraction__" in val:
        num, den = val["__fraction__"]
        return Fraction(int(num), int(den))
    if isinstance(val, (list, tuple)) and len(val) == 2 and all(isinstance(x, int) for x in val):
        return Fraction(val[0], val[1])
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float {val!r} cannot enter exact rational seam")
        return Fraction(str(val))
    return as_fraction(val)


def _decode_state_value(value: Any) -> Any:
    if isinstance(value, Mapping):
        if "__fraction__" in value:
            return _to_exact_fraction(value)
        if "__tuple__" in value:
            return tuple(_decode_state_value(item) for item in value["__tuple__"])
    if isinstance(value, (list, tuple)):
        return tuple(_decode_state_value(item) for item in value)
    return value


def _canonical_state_key(state: Any) -> tuple[tuple[str, Any], ...]:
    """Normalize an `s1-lab` State (sorted `(coord, val)` tuple or JSON list/dict) into a canonical key."""
    state = _decode_state_value(state)
    if isinstance(state, Mapping):
        items = state.items()
    elif isinstance(state, (list, tuple)):
        items = []
        for entry in state:
            if isinstance(entry, (list, tuple)) and len(entry) == 2:
                items.append((str(entry[0]), entry[1]))
            else:
                raise ValueError(f"Invalid s1-lab State coordinate pair: {entry!r}")
    else:
        raise ValueError(f"Unsupported s1-lab State representation: {type(state).__name__}")
    return tuple(sorted(((str(k), _decode_state_value(v)) for k, v in items), key=lambda kv: kv[0]))


def canonical_reply_digest(reply: Any) -> str:
    """Stable SHA-256 reply digest aligned with `s1lab.cumulative.canonical_digest`."""
    return sha256_canonical(reply)


EMPTY_GOVERNANCE_REPLY_DIGEST: str = canonical_reply_digest([])


# --------------------------------------------------------------------------- #
# 1. ReadTrace Certificates (Including Empty Governance Lookups, Thm S1.1)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class S1ReadTraceEntry:
    """One recorded `(accessor_kind, accessor_key, reply_digest)` read from `s1-lab`."""

    accessor_kind: str  # "block" | "gov" | "obs" | "pub" | "hyp" | "coord"
    accessor_key: tuple[Any, ...]
    reply_digest: str
    reply_summary: Any = None

    @classmethod
    def from_any(cls, obj: Any) -> "S1ReadTraceEntry":
        if isinstance(obj, cls):
            return obj
        if isinstance(obj, Mapping):
            raw_key = obj.get("accessor_key") or ()
            key_t = tuple(raw_key) if isinstance(raw_key, (list, tuple)) else (raw_key,)
            return cls(
                accessor_kind=str(obj["accessor_kind"]),
                accessor_key=key_t,
                reply_digest=str(obj["reply_digest"]),
                reply_summary=obj.get("reply_summary"),
            )
        # Duck-typed `s1lab.cumulative.ReadEntry`
        return cls(
            accessor_kind=str(getattr(obj, "accessor_kind")),
            accessor_key=tuple(getattr(obj, "accessor_key")),
            reply_digest=str(getattr(obj, "reply_digest")),
            reply_summary=getattr(obj, "reply_summary", None),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "accessor_kind": self.accessor_kind,
            "accessor_key": list(self.accessor_key),
            "reply_digest": self.reply_digest,
            "reply_summary": self.reply_summary,
        }


@dataclass(frozen=True, slots=True)
class S1ReadTrace:
    """Immutable self-adjusting read-trace certificate mirroring `s1lab.cumulative.ReadTrace`."""

    entries: tuple[S1ReadTraceEntry, ...] = ()

    @classmethod
    def from_any(cls, obj: Any) -> "S1ReadTrace":
        if obj is None:
            return cls()
        if isinstance(obj, cls):
            return obj
        if isinstance(obj, (list, tuple)):
            return cls(entries=tuple(S1ReadTraceEntry.from_any(e) for e in obj))
        if isinstance(obj, Mapping) and "entries" in obj:
            return cls(entries=tuple(S1ReadTraceEntry.from_any(e) for e in (obj.get("entries") or ())))
        # Duck-typed `s1lab.cumulative.ReadTrace`
        raw_entries = getattr(obj, "entries", ())
        return cls(entries=tuple(S1ReadTraceEntry.from_any(e) for e in raw_entries))

    def has_governance_read(self, domain: str) -> bool:
        return any(
            e.accessor_kind == "gov" and len(e.accessor_key) >= 1 and str(e.accessor_key[0]) == domain
            for e in self.entries
        )

    def validate(
        self,
        reader: Callable[[str, tuple[Any, ...]], str | None],
    ) -> tuple[bool, tuple[S1ReadTraceEntry, ...]]:
        """Replay EVERY recorded accessor read (including empty governance reads `('gov', (domain,))`).

        Returns `(is_valid, changed_entries)`.
        """
        changed: list[S1ReadTraceEntry] = []
        for entry in self.entries:
            cur_dig = reader(entry.accessor_kind, entry.accessor_key)
            if cur_dig is None or cur_dig != entry.reply_digest:
                changed.append(entry)
        return (len(changed) == 0), tuple(changed)

    def to_provenance_tag(
        self,
        *,
        source_blocks: Sequence[tuple[str, str, int]] = (),
        extra_obs_deps: Iterable[str] = (),
        extra_rule_deps: Iterable[str] = (),
        extra_hyp_deps: Iterable[str] = (),
        strata_version: str = "s1_seam_bridge_v1",
    ) -> ProvenanceTag:
        obs: set[str] = set(extra_obs_deps)
        rules: set[str] = set(extra_rule_deps)
        hyps: set[str] = set(extra_hyp_deps)
        for doc_id, blk_sha, nth in source_blocks:
            rules.add(f"s1block:{doc_id}:{blk_sha}:{nth}")
        for e in self.entries:
            token = f"s1read:{e.accessor_kind}:{':'.join(str(x) for x in e.accessor_key)}:{e.reply_digest[:16]}"
            if e.accessor_kind == "obs":
                obs.add(token)
            elif e.accessor_kind == "hyp":
                hyps.add(token)
            else:
                # "block", "gov", "pub", "coord" all govern corpus/rule provenance
                rules.add(token)
        return ProvenanceTag(
            obs_deps=frozenset(obs),
            rule_deps=frozenset(rules),
            hyp_deps=frozenset(hyps),
            strata_version=strata_version,
        )

    def to_dict(self) -> list[dict[str, Any]]:
        return [e.to_dict() for e in self.entries]


# --------------------------------------------------------------------------- #
# 2. Exact Rational Payout RandomSet / PBox (Theorem S1.3)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class S1PayoutRandomSet:
    """Exact rational `RandomSet` over aggregate event payout caps `K ∈ ℝ≥0`.

    Directly interoperable with `s1lab.quantitative_credal.RandomSet` and `PBox`:
    - `focals`: `((sorted_caps_tuple, mass_fraction), ...)` with `mass >= 0`, `∑ mass == 1`.
    - Preserves non-convexity and fractional/dispute payout caps without binary collapse.
    """

    focals: tuple[tuple[tuple[Fraction, ...], Fraction], ...]

    def __post_init__(self) -> None:
        if not self.focals:
            raise ValueError("S1PayoutRandomSet requires at least one focal element")
        tot = Fraction(0)
        for vals, mass in self.focals:
            if not vals:
                raise ValueError("Focal element in S1PayoutRandomSet must be nonempty")
            if any(v < 0 for v in vals):
                raise ValueError(f"Negative payout cap in focal set: {vals!r}")
            if mass < 0:
                raise ValueError(f"Negative focal mass: {mass}")
            tot += mass
        if tot != Fraction(1):
            raise ValueError(f"S1PayoutRandomSet focal masses must sum to 1, got {tot}")

    @classmethod
    def from_focals(cls, focals: Sequence[tuple[Iterable[Any], Any]]) -> "S1PayoutRandomSet":
        merged: dict[tuple[Fraction, ...], Fraction] = {}
        for raw_vals, raw_m in focals:
            m = _to_exact_fraction(raw_m)
            if m == 0:
                continue
            key = tuple(sorted({_to_exact_fraction(v) for v in raw_vals}))
            if not key:
                raise ValueError("Focal element must be nonempty")
            merged[key] = merged.get(key, Fraction(0)) + m
        ordered = tuple(sorted(merged.items(), key=lambda kv: kv[0]))
        return cls(focals=ordered)

    @classmethod
    def from_s1lab_random_set(cls, rs: Any) -> "S1PayoutRandomSet":
        """Convert a duck-typed `s1lab.quantitative_credal.RandomSet` or JSON dict."""
        if isinstance(rs, cls):
            return rs
        if isinstance(rs, Mapping) and "focals" in rs:
            return cls.from_focals([(f, m) for f, m in rs["focals"]])
        raw_focals = getattr(rs, "focals", None)
        if raw_focals is None:
            raise TypeError(f"Object {type(rs).__name__} is not a RandomSet")
        return cls.from_focals([(f, m) for f, m in raw_focals])

    @classmethod
    def from_s1lab_pbox(cls, pbox: Any) -> "S1PayoutRandomSet":
        """Convert an exact rational `s1lab.quantitative_credal.PBox` (grid, lo_cdf, hi_cdf)
        into its canonical quantile-slice `S1PayoutRandomSet` preserving exact `[min, max]` bounds
        and exact Choquet upper/lower expectations (`∫ (1 - F) dx`)."""
        if isinstance(pbox, Mapping):
            grid = tuple(sorted(_to_exact_fraction(t) for t in pbox["grid"]))
            lo_cdf = {_to_exact_fraction(k): _to_exact_fraction(v) for k, v in pbox["lo_cdf"].items()}
            hi_cdf = {_to_exact_fraction(k): _to_exact_fraction(v) for k, v in pbox["hi_cdf"].items()}
        else:
            grid = tuple(sorted(_to_exact_fraction(t) for t in getattr(pbox, "grid")))
            lo_cdf = {_to_exact_fraction(k): _to_exact_fraction(v) for k, v in getattr(pbox, "lo_cdf").items()}
            hi_cdf = {_to_exact_fraction(k): _to_exact_fraction(v) for k, v in getattr(pbox, "hi_cdf").items()}
        if not grid:
            raise ValueError("PBox grid must be nonempty")
        # Exact probability-box quantile-level discretization: break [0, 1] at all CDF breakpoints
        # u ∈ {0, 1} ∪ lo_cdf.values() ∪ hi_cdf.values(). On each slice (u_i, u_{i+1}], the exact
        # lower/upper inverse-CDF values are:
        #   x_lo = min{t ∈ grid : hi_cdf[t] >= u_{i+1}}, x_hi = min{t ∈ grid : lo_cdf[t] >= u_{i+1}}.
        breaks = sorted({Fraction(0), Fraction(1)} | set(lo_cdf.values()) | set(hi_cdf.values()))
        focals: list[tuple[tuple[Fraction, ...], Fraction]] = []
        for u0, u1 in zip(breaks[:-1], breaks[1:]):
            dm = u1 - u0
            if dm <= 0:
                continue
            x_lo = next((t for t in grid if hi_cdf.get(t, Fraction(0)) >= u1), grid[-1])
            x_hi = next((t for t in grid if lo_cdf.get(t, Fraction(0)) >= u1), grid[-1])
            vals = (x_lo,) if x_lo == x_hi else (x_lo, x_hi)
            focals.append((vals, dm))
        return cls.from_focals(focals)

    @property
    def supremum_cap(self) -> Fraction:
        return max(vals[-1] for vals, _ in self.focals)

    @property
    def infimum_cap(self) -> Fraction:
        return min(vals[0] for vals, _ in self.focals)

    @property
    def all_admissible_caps(self) -> tuple[Fraction, ...]:
        return tuple(sorted({v for vals, _ in self.focals for v in vals}))

    def choquet_expectation_bounds(self) -> tuple[Fraction, Fraction]:
        """Exact Choquet expectation interval `[∑ m_j min(F_j), ∑ m_j max(F_j)]`."""
        lo = sum((m * vals[0] for vals, m in self.focals), Fraction(0))
        hi = sum((m * vals[-1] for vals, m in self.focals), Fraction(0))
        return lo, hi

    def short_basket_certified_floor(
        self,
        *,
        net_proceeds_usd: Fraction | float,
        max_leg_qty: Fraction | float,
    ) -> Fraction:
        """Theorem S1.3(1): unconditional structural floor `P_net - K_sup * q_max`."""
        return _to_exact_fraction(net_proceeds_usd) - self.supremum_cap * _to_exact_fraction(max_leg_qty)

    def short_basket_choquet_lower_ev(
        self,
        *,
        net_proceeds_usd: Fraction | float,
        max_leg_qty: Fraction | float,
    ) -> Fraction:
        """Theorem S1.3(2): exact Choquet / RandomSet lower expected surplus `P_net - E_hi[K] * q_max`."""
        _, k_hi_exp = self.choquet_expectation_bounds()
        return _to_exact_fraction(net_proceeds_usd) - k_hi_exp * _to_exact_fraction(max_leg_qty)

    def to_dict(self) -> dict[str, Any]:
        return {
            "focals": [
                [[[v.numerator, v.denominator] for v in vals], [m.numerator, m.denominator]]
                for vals, m in self.focals
            ]
        }


# --------------------------------------------------------------------------- #
# 3. S1SettlementCertificate (Generalizes SettlementBound Without Collapse)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class S1SettlementCertificate:
    """Cryptographically scoped `s1-lab` governing-settlement certificate (Theorems S1.1–S1.3).

    Unifies `s1-lab.PublishedDerivation` + `CredalState` + `RandomSet`/`PBox` + `ReadTrace` with
    `semarb.universe.settlement_bindings.SettlementBound` without binary `{0, 1}` collapse:
    - Never admits `stratum == "query_hyp"` (hard `S1ProvenanceViolation`),
    - Retains ALL surviving aggregate payout upper caps `admissible_payout_caps` (fractional or integer),
    - Distinguishes pro-rata `$1 / m` tie splits (`prorata_unit_sum`) from full-dollar multi-winners,
    - Verifies 100% of active listing fingerprints, governing PDF SHA-256 hashes, AND every
      `ReadTrace` entry (including empty governance lookups `("gov", (domain,))`).
    """

    event_id: str
    derivation_id: str
    slot_key: str
    credal_law_digest: str
    stratum: str
    admissible_payout_caps: tuple[Fraction, ...]
    payout_relation: str  # "at_most" | "exact" | "at_least"
    tie_split_mode: str  # "prorata_unit_sum" | "full_dollar_per_winner" | "open"
    listings: frozenset[str]
    rule_hashes: Mapping[str, str]
    read_trace: S1ReadTrace = field(default_factory=S1ReadTrace)
    source_blocks: tuple[tuple[str, str, int], ...] = ()
    payout_random_set: S1PayoutRandomSet | None = None
    provenance: str = ""
    notes: str = ""

    def __post_init__(self) -> None:
        if self.stratum == FORBIDDEN_PUBLISH_STRATUM or self.stratum not in VALID_PUBLIC_STRATA:
            raise S1ProvenanceViolation(
                f"S1SettlementCertificate {self.derivation_id!r} cannot publish stratum {self.stratum!r}; "
                f"must be one of {sorted(VALID_PUBLIC_STRATA)} (never 'query_hyp')"
            )
        if not self.admissible_payout_caps:
            raise ValueError("admissible_payout_caps must be nonempty")
        if any(k <= 0 for k in self.admissible_payout_caps):
            raise ValueError(f"admissible_payout_caps must be strictly positive, got {self.admissible_payout_caps!r}")
        if self.payout_relation not in ("at_most", "exact", "at_least"):
            raise ValueError(f"Invalid payout_relation {self.payout_relation!r}")
        if self.tie_split_mode not in VALID_TIE_SPLIT_MODES:
            raise ValueError(f"Invalid tie_split_mode {self.tie_split_mode!r}")
        if not self.listings:
            raise ValueError("S1SettlementCertificate requires non-empty listings fingerprint set")
        if not self.rule_hashes:
            raise ValueError("S1SettlementCertificate requires non-empty governing rule_hashes")
        if not self.provenance:
            dig = sha256_canonical(
                {
                    "event_id": self.event_id,
                    "derivation_id": self.derivation_id,
                    "slot_key": self.slot_key,
                    "credal_law_digest": self.credal_law_digest,
                    "stratum": self.stratum,
                    "caps": [[k.numerator, k.denominator] for k in self.admissible_payout_caps],
                    "relation": self.payout_relation,
                    "tie_split_mode": self.tie_split_mode,
                    "listings": sorted(self.listings),
                    "rule_hashes": dict(sorted(self.rule_hashes.items())),
                    "read_trace": self.read_trace.to_dict(),
                }
            )
            object.__setattr__(self, "provenance", f"settlement_binding:s1:{dig}")

    @property
    def supremum_payout_cap(self) -> Fraction:
        """Exact worst-case aggregate payout upper bound `K_sup` across ALL surviving interpretations."""
        k_sup = max(self.admissible_payout_caps)
        if self.payout_random_set is not None:
            k_sup = max(k_sup, self.payout_random_set.supremum_cap)
        return k_sup

    @property
    def integer_admissible_k_bounds(self) -> tuple[int, ...]:
        """Exact conservative integer ceiling bounds `(ceil(k) for k in all surviving caps)`."""
        all_caps = set(self.admissible_payout_caps)
        if self.payout_random_set is not None:
            all_caps.update(self.payout_random_set.all_admissible_caps)
        return tuple(sorted({max(1, int(math.ceil(float(k)))) for k in all_caps}))

    @property
    def can_certify_short_basket(self) -> bool:
        return self.payout_relation in ("at_most", "exact") and self.stratum in VALID_PUBLIC_STRATA

    def applies(
        self,
        markets: Sequence[Mapping[str, Any] | UniversalMarket],
        current_rules: Mapping[str, str],
        *,
        governance_digests: Mapping[str, str] | None = None,
        trace_reader: Callable[[str, tuple[Any, ...]], str | None] | None = None,
    ) -> tuple[bool, str]:
        """Exact realization of Lean Theorem S1.1 (`s1_derivation_stratum_and_trace_sound`).

        Returns `(True, "ok")` iff:
          1. `stratum` is public (`!= "query_hyp"`),
          2. EVERY active listing's `(slug, description, contractTermsUrl)` fingerprint is in `listings`,
          3. EVERY listing's governing PDF SHA-256 matches `rule_hashes`, AND
          4. EVERY `ReadTrace` entry (including empty `"gov"` reads!) matches current digests.
        """
        if self.stratum == FORBIDDEN_PUBLISH_STRATUM or self.stratum not in VALID_PUBLIC_STRATA:
            return False, f"forbidden_stratum:{self.stratum}"
        if not markets:
            return False, "empty_markets"
        for raw_m in markets:
            m = market_to_listing_dict(raw_m) if isinstance(raw_m, UniversalMarket) else raw_m
            fp = listing_fingerprint(m)
            if fp not in self.listings:
                return False, f"unscoped_listing:{m.get('slug') or fp[:12]}"
            uri = str(m.get("contractTermsUrl") or "").strip()
            if uri not in self.rule_hashes:
                return False, f"unscoped_rule_uri:{uri}"
            cur_h = current_rules.get(uri)
            if cur_h != self.rule_hashes.get(uri):
                return False, f"rule_hash_changed:{uri}"

        if self.read_trace.entries:
            def _default_reader(kind: str, key: tuple[Any, ...]) -> str | None:
                if kind == "gov" and key and governance_digests is not None:
                    return governance_digests.get(str(key[0]))
                return None

            rdr = trace_reader or _default_reader
            ok_tr, changed = self.read_trace.validate(rdr)
            if not ok_tr:
                first = changed[0]
                return False, f"read_trace_invalidated:{first.accessor_kind}:{first.accessor_key}"

        return True, "ok"

    def to_settlement_bound(self) -> SettlementBound:
        """Project to `SettlementBound` strictly using `ceil(supremum_payout_cap)` (NEVER collapsing!)."""
        if not self.can_certify_short_basket:
            raise ValueError(
                f"Cannot project payout_relation={self.payout_relation!r} to short-certifying SettlementBound"
            )
        return SettlementBound(
            maximum=max(1, int(math.ceil(float(self.supremum_payout_cap)))),
            listings=self.listings,
            rule_hashes=dict(self.rule_hashes),
            provenance=self.provenance,
        )

    def to_provenance_tag(self) -> ProvenanceTag:
        return self.read_trace.to_provenance_tag(
            source_blocks=self.source_blocks,
            extra_rule_deps=[self.provenance, *(f"rule:{u}:{h}" for u, h in self.rule_hashes.items())],
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "event_id": self.event_id,
            "derivation_id": self.derivation_id,
            "slot_key": self.slot_key,
            "credal_law_digest": self.credal_law_digest,
            "stratum": self.stratum,
            "admissible_payout_caps": [[k.numerator, k.denominator] for k in self.admissible_payout_caps],
            "payout_relation": self.payout_relation,
            "tie_split_mode": self.tie_split_mode,
            "listings": sorted(self.listings),
            "rule_hashes": dict(sorted(self.rule_hashes.items())),
            "read_trace": self.read_trace.to_dict(),
            "source_blocks": [list(b) for b in self.source_blocks],
            "payout_random_set": self.payout_random_set.to_dict() if self.payout_random_set is not None else None,
            "provenance": self.provenance,
            "notes": self.notes,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "S1SettlementCertificate":
        raw_rs = data.get("payout_random_set")
        rs = S1PayoutRandomSet.from_s1lab_random_set(raw_rs) if raw_rs is not None else None
        raw_caps = data.get("admissible_payout_caps")
        if raw_caps is None and "maximum" in data:
            raw_caps = [data["maximum"]]
        caps = tuple(sorted({_to_exact_fraction(x) for x in (raw_caps or ())}))
        return cls(
            event_id=str(data["event_id"]),
            derivation_id=str(data.get("derivation_id") or f"s1_deriv:{data['event_id']}"),
            slot_key=str(data.get("slot_key") or f"{data['event_id']}::joint_payout_cap"),
            credal_law_digest=str(data.get("credal_law_digest") or ""),
            stratum=str(data.get("stratum") or "norm_conseq"),
            admissible_payout_caps=caps,
            payout_relation=str(data.get("payout_relation") or "at_most"),
            tie_split_mode=str(data.get("tie_split_mode") or "open"),
            listings=frozenset(str(x) for x in (data.get("listings") or ())),
            rule_hashes={str(k): str(v) for k, v in (data.get("rule_hashes") or {}).items()},
            read_trace=S1ReadTrace.from_any(data.get("read_trace")),
            source_blocks=tuple((str(b[0]), str(b[1]), int(b[2])) for b in (data.get("source_blocks") or ())),
            payout_random_set=rs,
            provenance=str(data.get("provenance") or ""),
            notes=str(data.get("notes") or ""),
        )


# --------------------------------------------------------------------------- #
# 4. Exact 1-to-1 Converters From Live/JSON `s1-lab` Objects Into `semarb`
# --------------------------------------------------------------------------- #


def credal_state_to_s1_belief_packet(
    *,
    packet_id: str,
    credal_state: Any,
    contracts: Sequence[SeamContract],
    margin_structure: str = "standalone",
    timestamp_ms: int = 0,
    read_trace: Any = None,
    source_blocks: Sequence[tuple[str, str, int]] = (),
    extra_provenance: Mapping[str, Any] | None = None,
    kl_radius: float = 0.0,
) -> S1BeliefPacket:
    """Translate an actual `s1-lab` `CredalState` (live object OR `.to_dict()` JSON) directly into
    a canonical `semarb.growth.s1_seam.S1BeliefPacket`.

    Preserves without collapse:
      - Every world state in `credal_state.support` (in canonical sorted order),
      - Every explicit non-convex law in `credal_state.laws` (`is_non_convex_family=True` when >1 law),
      - Every H-rep `marginal_constraints` row as exact `LinearLawConstraint` equality pairs (`<= p` and `<= -p`),
      - Charnes–Cooper `evidence_likelihood` reweighting on explicit laws (exact rational normalization),
      - Every `ReadTrace` + `source_blocks` dependency in `ProvenanceTag`.
    """
    state = deepcopy(dict(credal_state) if isinstance(credal_state, Mapping) else credal_state.to_dict())
    raw_supp = state["support"]
    raw_laws = state.get("laws") or ()
    raw_labels = state.get("model_labels") or ()
    raw_mc = state.get("marginal_constraints") or ()
    raw_lik = state.get("evidence_likelihood") or ()
    base_key = str(state.get("base_key") or "")

    states = sorted({_canonical_state_key(s) for s in raw_supp}, key=repr)
    if not states:
        raise ValueError("s1-lab CredalState has empty support")
    n_w = len(states)
    state_to_idx = {s: i for i, s in enumerate(states)}

    worlds = tuple(
        WorldAtom(
            world_id=f"w{i}:{sha256_canonical(dict(st))[:12]}",
            description=", ".join(f"{k}={v}" for k, v in st),
            metadata=dict(st),
        )
        for i, st in enumerate(states)
    )

    # Parse optional evidence likelihood map L(s) >= 0
    lik_map: dict[tuple[tuple[str, Any], ...], Fraction] = {}
    for pair in raw_lik:
        st_k = _canonical_state_key(pair[0])
        lik_map[st_k] = _to_exact_fraction(pair[1])

    # Extract explicit laws (applying exact Bayesian likelihood conditioning if `evidence_likelihood` is present)
    explicit_laws: list[tuple[Fraction, ...]] = []
    for raw_law in raw_laws:
        if isinstance(raw_law, Mapping) and "probs" in raw_law:
            items = raw_law["probs"].items()
        elif isinstance(raw_law, (list, tuple)):
            items = raw_law
        elif hasattr(raw_law, "items"):
            items = raw_law.items()
        else:
            raise TypeError(f"Unsupported s1-lab FiniteLaw representation: {type(raw_law).__name__}")
        vec_f = [Fraction(0)] * n_w
        for raw_s, raw_p in items:
            st_k = _canonical_state_key(raw_s)
            idx = state_to_idx.get(st_k)
            p_val = _to_exact_fraction(raw_p)
            if idx is None:
                if p_val:
                    raise ValueError("A public law assigns mass outside the published support")
                continue
            if lik_map:
                p_val *= lik_map.get(st_k, Fraction(0))
            vec_f[idx] += p_val
        z_tot = sum(vec_f, Fraction(0))
        if z_tot <= 0:
            continue
        explicit_laws.append(tuple(v / z_tot for v in vec_f))

    # Extract H-rep marginal constraints (`E_q[1_{coord=val}] == p` -> two exact `LinearLawConstraint` half-spaces)
    lin_cons: list[LinearLawConstraint] = []
    for coord, dist_pairs in raw_mc:
        coord_s = str(coord)
        for val_raw, p_raw in dist_pairs:
            val_dec = _decode_state_value(val_raw)
            probability = _to_exact_fraction(p_raw)
            indicator = tuple(
                1 if dict(st).get(coord_s) == val_dec else 0
                for st in states
            )
            neg_ind = tuple(-x for x in indicator)
            lin_cons.append(LinearLawConstraint(row=indicator, rhs=probability, label=f"s1_mc_hi:{coord_s}={val_dec}"))
            lin_cons.append(LinearLawConstraint(row=neg_ind, rhs=-probability, label=f"s1_mc_lo:{coord_s}={val_dec}"))

    p_s1 = explicit_laws[0] if len(explicit_laws) == 1 else None

    law_ids = tuple(str(x) for x in raw_labels)
    if law_ids and len(law_ids) != len(explicit_laws):
        law_ids = tuple(f"s1_law_{i}" for i in range(len(explicit_laws)))

    trace_obj = S1ReadTrace.from_any(read_trace)
    prov_tag = trace_obj.to_provenance_tag(
        source_blocks=source_blocks,
        extra_rule_deps=([f"s1_base:{base_key}"] if base_key else ()),
    )

    ambiguity = CredalAmbiguitySpec(
        kl_radius=float(kl_radius),
        explicit_laws=tuple(explicit_laws),
        explicit_law_ids=law_ids,
        linear_constraints=tuple(lin_cons),
        is_non_convex_family=(len(explicit_laws) > 1),
        include_p_s1=p_s1 is not None,
    )
    prov_meta = {"source": "s1_lab_credal_state", "base_key": base_key}
    if extra_provenance:
        prov_meta.update(dict(extra_provenance))

    return S1BeliefPacket(
        packet_id=packet_id,
        worlds=worlds,
        contracts=tuple(contracts),
        p_s1=p_s1,
        ambiguity=ambiguity,
        margin_structure=margin_structure,
        timestamp_ms=int(timestamp_ms),
        provenance_tag=prov_tag,
        provenance=prov_meta,
        credal_state=state,
    )


def published_derivation_to_settlement_certificate(
    *,
    derivation: Any,
    event_id: str,
    markets: Sequence[Mapping[str, Any]],
    rule_hashes: Mapping[str, str],
    admissible_payout_caps: Sequence[Any] | None = None,
    payout_relation: str = "at_most",
    tie_split_mode: str = "open",
    payout_random_set: Any = None,
    payout_pbox: Any = None,
    notes: str = "",
) -> S1SettlementCertificate:
    """Translate an actual `s1-lab` `PublishedDerivation` (live object OR `.to_dict()` JSON) plus
    exact listing fingerprints, PDF SHA-256 hashes, and optional `RandomSet` / `PBox` into a
    cryptographically verified `S1SettlementCertificate` (enforcing Theorems S1.1–S1.3)."""
    if isinstance(derivation, Mapping):
        d_id = str(derivation["derivation_id"])
        slot = str(derivation.get("slot_key") or f"{derivation.get('publisher_qid', event_id)}::{derivation.get('symbol', 'payout_cap')}")
        digest_law = str(derivation.get("credal_law_digest") or "")
        stratum_raw = derivation["stratum"]
        stratum = stratum_raw.value if hasattr(stratum_raw, "value") else str(stratum_raw)
        trace = S1ReadTrace.from_any(derivation.get("read_trace"))
        src_blocks = tuple((str(b[0]), str(b[1]), int(b[2])) for b in (derivation.get("source_blocks") or ()))
        pvals = dict(derivation.get("partial_values") or {})
    else:
        d_id = str(getattr(derivation, "derivation_id"))
        slot = str(getattr(derivation, "slot_key", "") or f"{event_id}::payout_cap")
        digest_law = str(getattr(derivation, "credal_law_digest", "") or "")
        st_attr = getattr(derivation, "stratum")
        stratum = st_attr.value if hasattr(st_attr, "value") else str(st_attr)
        trace = S1ReadTrace.from_any(getattr(derivation, "read_trace", None))
        src_blocks = tuple((str(b[0]), str(b[1]), int(b[2])) for b in (getattr(derivation, "source_blocks", ()) or ()))
        pvals = dict(getattr(derivation, "partial_values", {}) or {})

    rs_obj: S1PayoutRandomSet | None = None
    if payout_random_set is not None:
        rs_obj = S1PayoutRandomSet.from_s1lab_random_set(payout_random_set)
    elif payout_pbox is not None:
        rs_obj = S1PayoutRandomSet.from_s1lab_pbox(payout_pbox)

    caps_list: list[Fraction] = []
    if admissible_payout_caps is not None:
        caps_list.extend(_to_exact_fraction(x) for x in admissible_payout_caps)
    elif "admissible_payout_caps" in pvals:
        caps_list.extend(_to_exact_fraction(x) for x in pvals["admissible_payout_caps"])
    elif "max_aggregate_payout" in pvals:
        caps_list.append(_to_exact_fraction(pvals["max_aggregate_payout"]))
    elif rs_obj is not None:
        caps_list.extend(rs_obj.all_admissible_caps)

    if not caps_list:
        raise ValueError(
            f"PublishedDerivation {d_id!r} supplied no admissible_payout_caps, max_aggregate_payout, or RandomSet/PBox"
        )

    listing_fps = frozenset(
        listing_fingerprint(market_to_listing_dict(m) if isinstance(m, UniversalMarket) else m)
        for m in markets
    )
    return S1SettlementCertificate(
        event_id=event_id,
        derivation_id=d_id,
        slot_key=slot,
        credal_law_digest=digest_law,
        stratum=stratum,
        admissible_payout_caps=tuple(sorted(set(caps_list))),
        payout_relation=payout_relation,
        tie_split_mode=tie_split_mode,
        listings=listing_fps,
        rule_hashes={str(k): str(v) for k, v in rule_hashes.items()},
        read_trace=trace,
        source_blocks=src_blocks,
        payout_random_set=rs_obj,
        notes=notes,
    )


# --------------------------------------------------------------------------- #
# 5. Automated Consumer for Priced `settlement_scope` Inquiries
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class S1SettlementScopeQuery:
    """Structured `settlement_scope` inquiry handed across the `semarb → s1-lab` seam.

    Carries verbatim listing identities, verbatim governing rulebook text + SHA-256, and
    the exact break-even payout & funded VoI stakes computed by `UniversalBothSidesController`
    (zero regexes, zero prose scraping inside `semarb`).
    """

    event_id: str
    venue: VenueKind
    category: str
    title: str
    market_ids: tuple[str, ...]
    listings: tuple[dict[str, Any], ...]  # exact `(slug, description, contractTermsUrl, fingerprint)`
    rule_hashes: Mapping[str, str]
    rulebook_texts: Mapping[str, str]  # verbatim PDF/rule text keyed by URI
    equal_quantity: float
    break_even_total_payout: float
    pnl_at_unit_total_payout: float
    pnl_if_all_pay: float
    funded_voi_nats: float = 0.0
    decision_id: str = ""


@dataclass(frozen=True, slots=True)
class S1JointScopePublication:
    """Public workspace judgment over joint cash completions and exact evidence versions."""

    packet: S1BeliefPacket
    listing_versions: Mapping[tuple[VenueKind, str], str]
    source_versions: frozenset[str]
    read_trace: S1ReadTrace
    stratum: str
    inputs_as_of_ms: int
    available_at_ms: int

    @property
    def commitment(self) -> str:
        """Exact public coordinate commitment to the scope and ordered joint cash rows."""
        return sha256_canonical({
            "packet": self.packet.packet_id, "stratum": self.stratum, "inputs_as_of_ms": self.inputs_as_of_ms,
            "available_at_ms": self.available_at_ms,
            "listings": sorted((venue.value, mid, version) for (venue, mid), version in self.listing_versions.items()),
            "sources": sorted(self.source_versions), "trace": self.read_trace.to_dict(),
            "worlds": [(world.world_id, world.metadata) for world in self.packet.worlds],
            "contracts": sorted((c.venue.value, c.contract_id, c.executable, c.margin_structure,
                                 c.payoff_by_world, c.payoff_hi_by_world or c.payoff_by_world)
                                for c in self.packet.contracts),
            "physical_reference": self.packet.p_s1,
            "ambiguity": asdict(self.packet.ambiguity),
            "credal_state": self.packet.credal_state,
        })

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> S1JointScopePublication:
        """Read the guarded cash coordinates of an upstream s1-lab CredalState."""
        credal = data["credal_state"]
        states = sorted({_canonical_state_key(state) for state in credal["support"]}, key=repr)
        contracts, versions = [], {}
        for listing in data["listings"]:
            key = VenueKind(listing["venue"]), str(listing["market_id"])
            if key in versions:
                raise ValueError(f"Repeated listing in joint publication: {key}")
            lower = listing["cash_coordinate"]
            upper = listing.get("cash_upper_coordinate", lower)
            values = tuple(_to_exact_fraction(dict(state)[lower]) for state in states)
            highs = tuple(_to_exact_fraction(dict(state)[upper]) for state in states) if upper != lower else None
            contracts.append(SeamContract(key[1], key[0], values, payoff_hi_by_world=highs))
            versions[key] = str(listing["listing_version"])
        trace = S1ReadTrace.from_any(data["read_trace"])
        as_of_ms = int(data["inputs_as_of_ms"])
        packet = credal_state_to_s1_belief_packet(
            packet_id=str(data["scope_id"]), credal_state=credal, contracts=contracts,
            timestamp_ms=as_of_ms, read_trace=trace,
        )
        return cls(packet, versions, frozenset(data["source_versions"]), trace, str(data["stratum"]),
                   as_of_ms, int(data["available_at_ms"]))


class S1PublicationStore:
    """Read the current file of versioned scope publications from the S1 publisher."""

    def __init__(self, path: Path) -> None:
        self.path = path
        self._contents: bytes | None = None
        self._publications: tuple[S1JointScopePublication, ...] = ()
        self.error: str | None = None

    def available(self, as_of_ms: int) -> tuple[S1JointScopePublication, ...]:
        # The publisher replaces the file atomically. Parse each installed version once.
        try:
            contents = self.path.read_bytes()
        except FileNotFoundError:
            self._contents, self._publications = None, ()
            self.error = None
            return ()
        except OSError as exc:
            self._contents, self._publications = None, ()
            self.error = str(exc)
            return ()
        if contents != self._contents:
            self._contents = contents
            try:
                versions = {}
                for record in json.loads(contents)["joint_scopes"]:
                    publication = S1JointScopePublication.from_dict(record)
                    identity = publication.packet.packet_id, publication.available_at_ms
                    if not 0 <= publication.inputs_as_of_ms <= publication.available_at_ms:
                        raise ValueError(f"Invalid knowledge and publication clocks for {identity}")
                    if identity in versions and versions[identity].commitment != publication.commitment:
                        raise ValueError(f"Conflicting publications for {identity}")
                    versions[identity] = publication
                self._publications = tuple(versions[k] for k in sorted(versions))
            except (ValueError, TypeError, KeyError, ArithmeticError) as exc:
                self.error = str(exc)
                self._publications = ()
            else:
                self.error = None
        scopes = {}
        for publication in self._publications:
            if publication.available_at_ms <= as_of_ms:
                scopes[publication.packet.packet_id] = publication
        return tuple(scopes.values())


class S1SnapshotReads:
    """Resolve listing, governance and source reads against an independent capture."""

    def __init__(self, snapshot: UniversalSnapshot, keys: set[tuple[VenueKind, str]]) -> None:
        self.snapshot = snapshot
        self.listings = snapshot.listing_versions(keys)
        self.sources = {source.obs_dep_key: source for source in snapshot.visible_external_signals}
        self._by_identity: dict[tuple[str, str], list[ExternalSignalRecord]] = defaultdict(list)
        self._revisions: dict[tuple[str, str], set[str]] = defaultdict(set)
        for source in self.sources.values():
            self._by_identity[source.source_family, source.signal_id].append(source)
            for predecessor in source.revises:
                self._revisions[source.source_family, predecessor].add(source.signal_id)

    def source_heads(self, family: str, identity: str) -> tuple[str, ...]:
        heads, visited, pending = [], set(), [identity]
        while pending:
            current = pending.pop()
            if current in visited:
                continue
            visited.add(current)
            revisions = self._revisions.get((family, current))
            if revisions:
                pending.extend(revisions)
            else:
                heads.extend(source.obs_dep_key for source in self._by_identity.get((family, current), ()))
        return tuple(sorted(heads))

    def read(self, kind: str, key: tuple[Any, ...]) -> tuple[str, Any]:
        if kind == "block" and len(key) == 2:
            bound = self.listings.get((VenueKind(key[0]), key[1]))
            value = bound[1] if bound else None
        elif kind == "gov" and len(key) == 1:
            doc = self.snapshot.rulebooks.get(key[0])
            value = doc.version_id if doc and doc.retrieved_at_ms <= self.snapshot.as_of_ms else None
        elif kind == "obs" and len(key) == 1:
            value = (key[0],) if key[0] in self.sources else ()
        elif kind == "obs" and len(key) == 2:
            value = self.source_heads(key[0], key[1])
        else:
            raise ValueError(f"Unsupported snapshot read {kind!r} {key!r}")
        return canonical_reply_digest((kind, key, value)), value

    def verifies(self, publication: S1JointScopePublication) -> bool:
        read_listings, read_sources = set(), set()
        for entry in publication.read_trace.entries:
            try:
                digest, value = self.read(entry.accessor_kind, entry.accessor_key)
            except (TypeError, ValueError):
                return False
            if digest != entry.reply_digest:
                return False
            if entry.accessor_kind == "block":
                read_listings.add((VenueKind(entry.accessor_key[0]), entry.accessor_key[1]))
            elif entry.accessor_kind == "obs":
                read_sources.update(value)
        return (set(publication.listing_versions) <= read_listings
                and publication.source_versions == read_sources)

    def bind_scope(
        self, *, scope_id: str, credal_state: Any,
        cash_coordinates: Mapping[tuple[VenueKind, str], tuple[str, str]],
        trace: Any, stratum: str, available_at_ms: int,
    ) -> dict[str, Any]:
        """Bind the S1 producer's cash coordinates and actual reads to the scope."""
        if stratum not in ("def_eq", "norm_conseq"):
            raise S1ProvenanceViolation(f"{stratum!r} cannot publish operative cash judgments")
        read_trace = S1ReadTrace.from_any(trace)
        source_versions = set()
        for entry in read_trace.entries:
            digest, value = self.read(entry.accessor_kind, entry.accessor_key)
            if digest != entry.reply_digest:
                raise ValueError("A source changed during scope evaluation")
            if entry.accessor_kind == "obs":
                source_versions.update(value)
        record = {
            "scope_id": scope_id, "stratum": stratum,
            "inputs_as_of_ms": self.snapshot.as_of_ms, "available_at_ms": available_at_ms,
            "source_versions": sorted(source_versions), "read_trace": read_trace.to_dict(),
            "credal_state": credal_state if isinstance(credal_state, Mapping) else credal_state.to_dict(),
            "listings": [{
                "venue": key[0].value, "market_id": key[1], "listing_version": self.listings[key][1],
                "cash_coordinate": lower, "cash_upper_coordinate": upper,
            } for key, (lower, upper) in cash_coordinates.items()],
        }
        return record


@runtime_checkable
class S1SemanticResolver(Protocol):
    """Provider for public judgments over the desk's evidence and settlement inquiries."""

    def resolve_settlement_scope(
        self,
        query: S1SettlementScopeQuery,
    ) -> S1SettlementCertificate | None: ...

    def resolve_external_scope(
        self, proposal: ExternalScopeProposal, snapshot: UniversalSnapshot,
    ) -> S1JointScopePublication | None: ...


@dataclass(frozen=True, slots=True)
class S1ResolutionBatchReport:
    """Audit report for one automated `settlement_scope` resolution pass."""

    queries_extracted: int
    queries_attempted: int
    certificates_validated: int
    certificates_rejected: int
    rejected_reasons: Mapping[str, str]
    applied_event_ids: tuple[str, ...]


def load_s1_settlement_certificates(path: Path) -> dict[str, S1SettlementCertificate]:
    """Load persisted `S1SettlementCertificate` (or `PublishedDerivation`-backed) records from JSON."""
    raw = json.loads(path.read_text(encoding="utf-8"))
    items = raw if isinstance(raw, list) else (raw.get("certificates") or [])
    by_event: dict[str, S1SettlementCertificate] = {}
    for rec in items:
        cert = S1SettlementCertificate.from_dict(rec)
        if cert.event_id in by_event:
            raise ValueError(f"Duplicate S1SettlementCertificate for event {cert.event_id!r}")
        by_event[cert.event_id] = cert
    return by_event


def market_to_listing_dict(m: UniversalMarket) -> dict[str, Any]:
    """Canonical listing dict matching `ingestor.py` & `settlement_bindings.listing_fingerprint` bit-for-bit."""
    terms_url = str(
        m.contract_terms_url
        or m.metadata.get("contractTermsUrl")
        or m.metadata.get("terms_url")
        or m.metadata.get("product_terms_url")
        or ""
    ).strip()
    if "listing_description" in m.metadata:
        desc = str(m.metadata.get("listing_description") or "")
    elif "description" in m.metadata:
        desc = str(m.metadata.get("description") or "")
    else:
        desc = str(m.title or "")
    row = {
        "slug": m.market_id,
        "description": desc,
        "contractTermsUrl": terms_url,
    }
    row["fingerprint"] = listing_fingerprint(row)
    return row


_market_to_listing_dict = market_to_listing_dict


def extract_settlement_scope_queries(
    *,
    decisions: Sequence[Any] = (),
    ranked_information_actions: Sequence[Any] = (),
    snapshot: UniversalSnapshot,
    max_queries: int | None = None,
) -> list[S1SettlementScopeQuery]:
    """Extract & prioritize every `settlement_scope` inquiry emitted by `UniversalBothSidesController`.

    Accepts `ControllerCycleSummary.decisions` (carrying full `diagnostics`: `market_ids`,
    `equal_quantity`, `break_even_total_payout`, `pnl_at_unit_total_payout`, `pnl_if_all_pay`,
    and `funded_voi_nats`) and/or `ranked_information_actions`. Attaches exact listing
    fingerprints and verbatim rulebook text with SHA-256 from the decision's snapshot.
    """
    ev_by_id = {ev.event_id: ev for ev in snapshot.events}
    rb_by_uri: dict[str, RulebookDocument] = {}
    for doc in snapshot.rulebooks.values():
        if doc.uri:
            rb_by_uri[doc.uri] = doc
        rb_by_uri[doc.doc_id] = doc

    queries: list[S1SettlementScopeQuery] = []
    seen_evs: set[str] = set()
    items_iter = list(decisions) + list(ranked_information_actions)
    for info_dec in items_iter:
        if getattr(info_dec, "strategy_family", "") != "settlement_scope":
            continue
        rec_q = str(
            getattr(info_dec, "recommended_signal_query", None)
            or getattr(info_dec, "signal_query", "")
            or ""
        )
        ev_id = rec_q.split(":", 1)[1] if ":" in rec_q else ""
        if not ev_id or ev_id in seen_evs:
            continue
        ev = ev_by_id.get(ev_id)
        if ev is None:
            continue
        seen_evs.add(ev_id)
        diag = getattr(info_dec, "diagnostics", None) or {}
        listings = tuple(_market_to_listing_dict(m) for m in ev.markets)
        rule_hashes: dict[str, str] = {}
        rule_texts: dict[str, str] = {}
        for l_row in listings:
            uri = l_row["contractTermsUrl"]
            if not uri or uri in rule_hashes:
                continue
            doc = rb_by_uri.get(uri)
            if doc is not None:
                rule_hashes[uri] = doc.content_sha256
                rule_texts[uri] = doc.raw_text
        queries.append(
            S1SettlementScopeQuery(
                event_id=ev_id,
                venue=ev.venue,
                category=ev.category,
                title=ev.title,
                market_ids=tuple(str(x) for x in (diag.get("market_ids") or [m.market_id for m in ev.markets])),
                listings=listings,
                rule_hashes=rule_hashes,
                rulebook_texts=rule_texts,
                equal_quantity=float(diag.get("equal_quantity", 0.0)),
                break_even_total_payout=float(diag.get("break_even_total_payout", 0.0)),
                pnl_at_unit_total_payout=float(diag.get("pnl_at_unit_total_payout", 0.0)),
                pnl_if_all_pay=float(diag.get("pnl_if_all_pay", 0.0)),
                funded_voi_nats=float(getattr(info_dec, "funded_voi_nats", 0.0)),
                decision_id=str(getattr(info_dec, "decision_id", "")),
            )
        )

    queries.sort(key=lambda q: (q.pnl_at_unit_total_payout, q.funded_voi_nats), reverse=True)
    if max_queries is not None and max_queries >= 0:
        return queries[:max_queries]
    return queries


def apply_s1_certificates_to_snapshot(
    snapshot: UniversalSnapshot,
    certificates: Mapping[str, S1SettlementCertificate],
    *,
    governance_digests: Mapping[str, str] | None = None,
    trace_reader: Callable[[str, tuple[Any, ...]], str | None] | None = None,
) -> tuple[UniversalSnapshot, dict[str, str], tuple[str, ...]]:
    """Immutably apply ONLY cryptographically validated `S1SettlementCertificate`s onto `snapshot`.

    Enforces ALL Lean Theorem S1.1–S1.3 invariants:
      - Unvalidated / trace-invalidated / listing-mismatched / `query_hyp` certificates are REJECTED
        cleanly, leaving those events strictly open-world (`unbound_payout_group = True`).
      - Validated certificates preserve ALL surviving `admissible_k_bounds` (NEVER collapsing
        `[1, 5]` to `1`!) and preserve `cardinality_relation` (`"at_least"` can NEVER certify shorts).
      - Exposes Choquet `RandomSet` / `PBox` bounds & `tie_split_mode` in `event.metadata` so
        downstream `UniversalBothSidesController` consumes exact pre-collapse semantics!
    """
    rb_hashes: dict[str, str] = {
        doc.uri: doc.content_sha256 for doc in snapshot.rulebooks.values() if doc.uri
    }
    rejected: dict[str, str] = {}
    applied_ids: list[str] = []
    new_events: list[UniversalEvent] = []

    for ev in snapshot.events:
        cert = certificates.get(ev.event_id)
        if cert is None:
            new_events.append(ev)
            continue
        if cert.event_id != ev.event_id:
            rejected[ev.event_id] = "scope_event_changed"
            new_events.append(ev)
            continue
        listings = [_market_to_listing_dict(m) for m in ev.markets]
        ok, reason = cert.applies(
            listings,
            rb_hashes,
            governance_digests=governance_digests,
            trace_reader=trace_reader,
        )
        if not ok:
            rejected[ev.event_id] = reason
            new_events.append(ev)
            continue

        new_meta = dict(ev.metadata)
        adm_ks = cert.integer_admissible_k_bounds
        k_min = min(adm_ks)
        k_sup_int = max(adm_ks)
        new_meta["cardinality_k"] = k_min
        new_meta["admissible_k_bounds"] = list(adm_ks)
        new_meta["cardinality_relation"] = cert.payout_relation
        new_meta["s1_derivation_id"] = cert.derivation_id
        new_meta["s1_slot_key"] = cert.slot_key
        new_meta["s1_credal_law_digest"] = cert.credal_law_digest
        new_meta["s1_stratum"] = cert.stratum
        new_meta["s1_tie_split_mode"] = cert.tie_split_mode
        new_meta["s1_supremum_payout_cap"] = float(cert.supremum_payout_cap)
        if cert.payout_random_set is not None:
            c_lo, c_hi = cert.payout_random_set.choquet_expectation_bounds()
            new_meta["s1_choquet_payout_cap_bounds"] = (float(c_lo), float(c_hi))
        # Honor Lean `prorata_tie_preserves_unit_payout_cap`: pro-rata unit sum does NOT add tie buffer!
        if cert.tie_split_mode == "prorata_unit_sum" and k_sup_int == 1 and cert.payout_relation in ("at_most", "exact"):
            new_meta["has_explicit_tie_clause"] = False
        if cert.can_certify_short_basket:
            new_meta["cardinality_bound_source"] = cert.provenance
            new_meta["cardinality_verified"] = True
            new_meta["unbound_payout_group"] = False
        else:
            # Lower-bound-only (`at_least`) NEVER certifies a short basket!
            new_meta["cardinality_verified"] = False

        new_rule_deps = ev.rule_doc_deps | frozenset({cert.provenance})
        new_events.append(
            replace(
                ev,
                rule_doc_deps=new_rule_deps,
                metadata=new_meta,
            )
        )
        applied_ids.append(ev.event_id)

    if not applied_ids:
        return snapshot, rejected, ()

    updated_snap = replace(snapshot, events=tuple(new_events))
    return updated_snap, rejected, tuple(applied_ids)


class S1SettlementInquiryConsumer:
    """Canonical automated consumer closing the `ACQUIRE_EXTERNAL_SIGNAL (settlement_scope)` loop.

    Reads priced `settlement_scope` inquiries from `ControllerCycleSummary.ranked_information_actions`,
    resolves them against a verified `s1-lab` derivation store and/or live `S1SemanticResolver`,
    validates every certificate cryptographically (stratum, listing SHA-256s, PDF SHA-256s, and
    full `ReadTrace` including empty governance lookups), and applies validated certificates back
    onto the `UniversalSnapshot` so the SAME controller & bankroll re-evaluate immediately.
    """

    def __init__(
        self,
        *,
        certificate_store: Mapping[str, S1SettlementCertificate] | None = None,
        resolver: S1SemanticResolver | None = None,
        governance_digests: Mapping[str, str] | None = None,
        trace_reader: Callable[[str, tuple[Any, ...]], str | None] | None = None,
        publication_store: S1PublicationStore | None = None,
    ) -> None:
        self.certificate_store: dict[str, S1SettlementCertificate] = dict(certificate_store or {})
        self.resolver = resolver
        self.governance_digests: dict[str, str] = dict(governance_digests or {})
        self.trace_reader = trace_reader
        self.publication_store = publication_store

    def resolve_external_scopes(
        self, snapshot: UniversalSnapshot, proposals: Sequence[ExternalScopeProposal],
    ) -> tuple[S1BeliefPacket, ...]:
        """Consume current cash judgments from the publisher and from resolved search proposals."""
        publications = [(publication, None) for publication in (
            self.publication_store.available(snapshot.as_of_ms) if self.publication_store else ()
        )]
        resolve = getattr(self.resolver, "resolve_external_scope", None)
        if resolve is not None and self.trace_reader is not None:
            for proposal in proposals:
                if (publication := resolve(proposal, snapshot)) is not None:
                    publications.append((publication, proposal))
        if not publications:
            return ()
        keys_to_read = {key for publication, _ in publications for key in publication.listing_versions}
        venues = {venue.value: venue for venue in VenueKind}
        keys_to_read.update(
            (venues[entry.accessor_key[0]], entry.accessor_key[1])
            for publication, proposal in publications if proposal is None
            for entry in publication.read_trace.entries
            if entry.accessor_kind == "block" and len(entry.accessor_key) == 2
            and entry.accessor_key[0] in venues
        )
        reads = S1SnapshotReads(snapshot, keys_to_read)
        sources = reads.sources
        accepted: dict[str, S1BeliefPacket] = {}
        for publication, proposal in publications:
            if publication.stratum not in ("def_eq", "norm_conseq"):
                continue
            if (not 0 <= publication.inputs_as_of_ms <= publication.available_at_ms <= snapshot.as_of_ms
                    or not publication.read_trace.entries):
                continue
            packet = publication.packet
            keys = {(c.venue, c.contract_id) for c in packet.contracts}
            if not keys or len(keys) != len(packet.contracts) or keys != publication.listing_versions.keys():
                continue
            if not keys <= reads.listings.keys() or not publication.source_versions <= sources.keys():
                continue
            if proposal is not None:
                if proposal.originating_listing is not None:
                    if proposal.originating_listing not in keys or not publication.source_versions:
                        continue
                elif not any(s.obs_dep_key in publication.source_versions for s in proposal.sources):
                    continue
            if any(sources[v].observed_at_ms > publication.inputs_as_of_ms or (
                sources[v].published_at_ms is not None and sources[v].published_at_ms > publication.inputs_as_of_ms
            ) for v in publication.source_versions):
                continue
            if any(reads.listings[k][1] != v for k, v in publication.listing_versions.items()):
                continue
            if any(doc is not None and doc.retrieved_at_ms > publication.inputs_as_of_ms
                   for doc in (snapshot.rulebooks.get(reads.listings[key][0].contract_terms_url) for key in keys)):
                continue
            if proposal is None:
                if not reads.verifies(publication):
                    continue
            else:
                valid, _ = publication.read_trace.validate(self.trace_reader)
                if not valid or self.trace_reader("pub", (packet.packet_id,)) != publication.commitment:
                    continue
            tag = publication.read_trace.to_provenance_tag(
                extra_obs_deps=packet.provenance_tag.obs_deps | publication.source_versions,
                extra_rule_deps=packet.provenance_tag.rule_deps | {
                    f"rule:listing:{version}" for version in publication.listing_versions.values()
                } | set().union(*(reads.listings[key][0].rule_doc_deps for key in keys)),
                extra_hyp_deps=packet.provenance_tag.hyp_deps,
                strata_version=publication.stratum,
            )
            accepted[packet.packet_id] = replace(
                packet,
                contracts=tuple(replace(c, executable=c.executable and reads.listings[c.key][0].executable)
                                for c in packet.contracts),
                provenance_tag=tag,
                provenance={**packet.provenance, "publication_commitment": publication.commitment,
                            "source_versions": sorted(publication.source_versions),
                            "inputs_as_of_ms": publication.inputs_as_of_ms,
                            "available_at_ms": publication.available_at_ms},
            )
        return tuple(accepted.values())

    def consume_and_apply(
        self,
        *,
        snapshot: UniversalSnapshot,
        decisions: Sequence[Any] = (),
        ranked_information_actions: Sequence[Any] = (),
        max_queries: int | None = None,
    ) -> tuple[UniversalSnapshot, S1ResolutionBatchReport]:
        queries = extract_settlement_scope_queries(
            decisions=decisions,
            ranked_information_actions=ranked_information_actions,
            snapshot=snapshot,
            max_queries=max_queries,
        )
        candidate_certs: dict[str, S1SettlementCertificate] = {}
        reused: dict[str, S1SettlementScopeQuery] = {}
        attempted = 0
        for q in queries:
            cert = self.certificate_store.get(q.event_id)
            if cert is not None:
                reused[q.event_id] = q
                attempted += 1
            elif self.resolver is not None:
                attempted += 1
                cert = self.resolver.resolve_settlement_scope(q)
            if cert is not None:
                candidate_certs[q.event_id] = cert

        updated_snap, rejected, applied_ids = apply_s1_certificates_to_snapshot(
            snapshot,
            candidate_certs,
            governance_digests=self.governance_digests,
            trace_reader=self.trace_reader,
        )
        for event_id in applied_ids:
            self.certificate_store[event_id] = candidate_certs[event_id]
        if self.resolver is not None:
            replacements = {}
            for event_id, query in reused.items():
                if event_id not in rejected:
                    continue
                self.certificate_store.pop(event_id)
                attempted += 1
                replacement = self.resolver.resolve_settlement_scope(query)
                if replacement is not None:
                    replacements[event_id] = replacement
            if replacements:
                updated_snap, replacement_rejections, reapplied = apply_s1_certificates_to_snapshot(
                    updated_snap, replacements, governance_digests=self.governance_digests,
                    trace_reader=self.trace_reader,
                )
                for event_id in reapplied:
                    self.certificate_store[event_id] = replacements[event_id]
                    rejected.pop(event_id)
                rejected.update(replacement_rejections)
                applied_ids += reapplied
        report = S1ResolutionBatchReport(
            queries_extracted=len(queries),
            queries_attempted=attempted,
            certificates_validated=len(applied_ids),
            certificates_rejected=len(rejected),
            rejected_reasons=rejected,
            applied_event_ids=applied_ids,
        )
        return updated_snap, report


__all__ = [
    "EMPTY_GOVERNANCE_REPLY_DIGEST",
    "FORBIDDEN_PUBLISH_STRATUM",
    "S1PayoutRandomSet",
    "S1JointScopePublication",
    "S1ProvenanceViolation",
    "S1ReadTrace",
    "S1ReadTraceEntry",
    "S1ResolutionBatchReport",
    "S1SemanticResolver",
    "S1SettlementCertificate",
    "S1SettlementInquiryConsumer",
    "S1SettlementScopeQuery",
    "VALID_PUBLIC_STRATA",
    "VALID_TIE_SPLIT_MODES",
    "apply_s1_certificates_to_snapshot",
    "canonical_reply_digest",
    "credal_state_to_s1_belief_packet",
    "extract_settlement_scope_queries",
    "load_s1_settlement_certificates",
    "market_to_listing_dict",
    "published_derivation_to_settlement_certificate",
]
