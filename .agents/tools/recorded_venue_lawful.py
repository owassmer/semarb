"""On the desk's recorded Polymarket US history: does `venue_allows` admit each fill the venue wrote?

Usage: recorded_venue_lawful.py

Read-only. Builds the account's world from tests/fixtures/exchange_truth/pmus_activities.json.gz
as semarb/ontology/recorded.py writes it, and walks its occurrences in order. Before each fill
joins the history, it asks the law whether the venue may write it on the world as it then stands,
and counts the answers. It also counts the book levels the history holds, since a fill under a
protocol that serves price first is checked against the standing book.
"""

from __future__ import annotations

import collections
import gzip
import json
import pathlib
import sys
from fractions import Fraction as F

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from semarb.ontology import instances, law  # noqa: E402
from semarb.ontology.recorded import pmus_account  # noqa: E402
from semarb.ontology.types import MarketEvent, Mechanism  # noqa: E402
from semarb.ontology.world import World  # noqa: E402


def main() -> None:
    path = ROOT / "tests" / "fixtures" / "exchange_truth" / "pmus_activities.json.gz"
    activities = json.loads(gzip.decompress(path.read_bytes()))
    v = pmus_account(activities, instances.pmus_fee_as_published(F("0.0695")))
    world = World.start(v.rows.all_facts())
    answers: collections.Counter = collections.Counter()
    empty_book = levels = 0
    for mechanism, name, entry in v.rows.occurrences:
        if isinstance(mechanism, Mechanism.venue):
            if isinstance(entry.what, MarketEvent.level):
                levels += 1
            if isinstance(entry.what, MarketEvent.fill):
                answers[law.venue_allows(world, mechanism.listing, entry)] += 1
                empty_book += not law.book_at(world, entry.instant, mechanism.listing)
        world.after(mechanism, name, entry)
    total = sum(answers.values())
    print(f"{total} fills the venue wrote; venue_allows answered: {dict(answers)}")
    print(f"book levels in the history: {levels}; fills checked against an empty book: {empty_book}")


if __name__ == "__main__":
    main()
