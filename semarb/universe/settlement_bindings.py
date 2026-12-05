"""Listing-scoped upper bounds for a family of settlement payouts.

Carries exact cryptographic provenance for reviewed settlement constraints without
prose pattern matching:
- Every active listing's `(slug, description, contractTermsUrl)` fingerprint must be
  covered by `listings`.
- Every listing's governing `contractTermsUrl` SHA-256 hash must match `rule_hashes`.
- Every cited local source artifact in `sources` is SHA-256 verified at load time.

Any listing addition, description edit, or governing PDF revision automatically
invalidates the binding (`applies(...) -> False`), reverting the event cleanly to
open-world `unbound_payout_group` status.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from semarb.universe.models import sha256_canonical


def listing_fingerprint(market: Mapping[str, Any]) -> str:
    """Canonical SHA-256 fingerprint of one listing's identity and governing terms URI."""
    return sha256_canonical([market.get(k) for k in ("slug", "description", "contractTermsUrl")])


@dataclass(frozen=True, slots=True)
class SettlementBound:
    """Cryptographically scoped joint payout upper bound `∑_{m in E} y_m <= maximum`."""

    maximum: int
    listings: frozenset[str]
    rule_hashes: Mapping[str, str]
    provenance: str

    def applies(
        self,
        markets: Sequence[Mapping[str, Any]],
        current_rules: Mapping[str, str],
    ) -> bool:
        """Return True iff EVERY listing and governing PDF SHA-256 matches this bound."""
        if not markets:
            return False
        return all(
            listing_fingerprint(m) in self.listings
            and m.get("contractTermsUrl") in self.rule_hashes
            and current_rules.get(m.get("contractTermsUrl"))
            == self.rule_hashes.get(m.get("contractTermsUrl"))
            for m in markets
        )


def load_settlement_bounds(path: Path) -> dict[str, SettlementBound]:
    """Load reviewed listing-scoped payout bounds and SHA-256 verify every cited artifact."""
    records = json.loads(path.read_text(encoding="utf-8"))
    by_event: dict[str, SettlementBound] = {}
    file_hashes: dict[Path, str] = {}
    for record in records:
        k = record.get("maximum")
        if (
            type(k) is not int
            or k < 1
            or not record.get("listings")
            or not record.get("rule_hashes")
            or not record.get("sources")
        ):
            raise ValueError("Incomplete listing settlement bound")
        for source in record["sources"]:
            src_file = path.parent / source["file"]
            if src_file not in file_hashes:
                file_hashes[src_file] = hashlib.sha256(src_file.read_bytes()).hexdigest()
            if file_hashes[src_file] != source["sha256"]:
                raise ValueError(f"Settlement source changed: {src_file}")
        event = str(record["event"])
        if event in by_event:
            raise ValueError(f"Duplicate settlement bound for {event}")
        by_event[event] = SettlementBound(
            maximum=k,
            listings=frozenset(record["listings"]),
            rule_hashes=dict(record["rule_hashes"]),
            provenance="settlement_binding:" + sha256_canonical(record),
        )
    return by_event


__all__ = [
    "SettlementBound",
    "listing_fingerprint",
    "load_settlement_bounds",
]
