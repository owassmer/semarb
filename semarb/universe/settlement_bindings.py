"""Listing-scoped upper bounds for a family of settlement payouts."""

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from semarb.universe.models import sha256_canonical


def listing_fingerprint(market: Mapping[str, Any]) -> str:
    return sha256_canonical([market.get(k) for k in ("slug", "description", "contractTermsUrl")])


@dataclass(frozen=True, slots=True)
class SettlementBound:
    maximum: int
    listings: frozenset[str]
    rule_hashes: Mapping[str, str]
    provenance: str

    def applies(self, markets: Sequence[Mapping[str, Any]], current_rules: Mapping[str, str]) -> bool:
        return all(
            listing_fingerprint(m) in self.listings
            and current_rules.get(m.get("contractTermsUrl"))
            == self.rule_hashes.get(m.get("contractTermsUrl"))
            and m.get("contractTermsUrl") in self.rule_hashes
            for m in markets
        )


def load_settlement_bounds(path: Path) -> dict[str, SettlementBound]:
    """Load reviewed bounds and verify every cited source artifact before use."""
    records = json.loads(path.read_text())
    by_event = {}
    file_hashes = {}
    for record in records:
        k = record["maximum"]
        if (
            type(k) is not int
            or k < 1
            or not record["listings"]
            or not record["rule_hashes"]
            or not record["sources"]
        ):
            raise ValueError("Incomplete listing settlement bound")
        for source in record["sources"]:
            file = path.parent / source["file"]
            if file not in file_hashes:
                file_hashes[file] = hashlib.sha256(file.read_bytes()).hexdigest()
            if file_hashes[file] != source["sha256"]:
                raise ValueError(f"Settlement source changed: {file}")
        event = record["event"]
        if event in by_event:
            raise ValueError(f"Duplicate settlement bound for {event}")
        by_event[event] = SettlementBound(
            k,
            frozenset(record["listings"]),
            record["rule_hashes"],
            "settlement_binding:" + sha256_canonical(record),
        )
    return by_event
