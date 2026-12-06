"""The laws on the desk's own recorded account histories.

tests/fixtures/exchange_truth holds the venues' own records of the desk's accounts: the raw
responses of their read endpoints. semarb/ontology/recorded.py writes each history as a world, and
these tests run the cash law on it and compare with what the keeper charged and what the venue
states. This is the tie-out of docs/ONTOLOGY_SPEC.md, section 7, on real data.
"""

from __future__ import annotations

import gzip
import json
import pathlib
from fractions import Fraction as F

import pytest

from semarb.ontology import instances, law
from semarb.ontology.recorded import fee_on, kalshi_account, keep_books, pmus_account

FIX = pathlib.Path(__file__).resolve().parent / "fixtures" / "exchange_truth"
CENT = F(1, 100)


def load(name: str):
    path = FIX / name
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes())


@pytest.fixture(scope="module")
def activities() -> list:
    return load("pmus_activities.json.gz")


@pytest.fixture(scope="module")
def pmus(activities):
    """The Polymarket US account under the fee term as published, with what the terms provide."""
    v = pmus_account(activities, instances.pmus_fee_as_published(F("0.0695")))
    v.due = law.dues(v.rows.world(), v.last, v.account)
    v.fees = {m.fee for m in v.markets.values()}
    return v


@pytest.fixture(scope="module")
def books(activities):
    """The same account with the keeper's books written from the venue's history."""
    v = pmus_account(activities, instances.pmus_fee_as_published(F("0.0695")))
    keep_books(v)
    v.world = v.rows.world()
    v.postings = law.postings_at(v.world, v.last, v.account)
    return v


def test_the_history_is_the_whole_account(pmus):
    assert len(pmus.charged) == 1258 and sum(c.taker for c in pmus.charged) == 244
    assert len(pmus.resolutions) == 154 and len(pmus.markets) == 228
    assert pmus.credited == F(10) + F(65) + F(10) + F("21.5") + F(25)


def test_the_published_fee_term_gives_what_polymarket_us_collected_on_1255_of_1258_fills(pmus):
    differing = [c for c in pmus.charged if fee_on(pmus.due, c.fill, pmus.fees) != c.collected]
    assert len(differing) == 3
    # Each is a taking fill of an order with several fills, charged one cent above the term.
    for c in differing:
        assert c.taker and c.collected - fee_on(pmus.due, c.fill, pmus.fees) == CENT
    assert {c.order for c in differing} == {"E3Q9FS8015P6", "E3KDFGY015P1", "E3HJ6Z3G15P9"}


def test_the_catalogs_fee_coefficient_gives_fewer(activities):
    v = pmus_account(activities, instances.pmus_fee_as_published(F("0.11")))
    due = law.dues(v.rows.world(), v.last, v.account)
    fees = {m.fee for m in v.markets.values()}
    assert sum(fee_on(due, c.fill, fees) == c.collected for c in v.charged) == 1028


def test_the_keepers_books_come_to_the_balance_polymarket_us_states(books):
    stated = F(str(load("pmus_account_balances.json")["balances"][0]["currentBalance"]))
    assert stated == F("155.4499")
    assert law.balance_of(books.postings, instances.USD) == stated
    assert all(law.balance_of(books.postings, m.held) == 0 for m in books.markets.values())
    assert load("pmus_portfolio_positions.json").get("positions") in ({}, [], None)


def test_every_posting_of_the_books_is_due_under_one_term_apart_from_three(books):
    missing, extra = law.unposted(books.world, books.last, books.account)
    credits = [p for p in extra if p.performs == books.adjust]
    charged = [p for p in extra if p.performs != books.adjust]
    # The cash the keeper credited is within its discretion: a power to pay, held by a legal person.
    assert sum(p.amount for p in credits) == books.credited and len(credits) == 5
    assert law.may_adjust(books.world, books.last, books.account, books.adjust) is True
    # Three fee postings stand one cent above what their term provides.
    assert len(missing) == len(charged) == 3
    due = {p.cause: p for p in missing}
    for p in charged:
        assert p.performs == due[p.cause].performs and due[p.cause].amount - p.amount == CENT
        assert law.may_adjust(books.world, books.last, books.account, p.performs) is False


def test_the_tie_out_fails_when_one_fill_is_missing(activities):
    """Control: with one trade taken out of the history, the books miss the stated balance by that
    trade's cash and by what its contracts paid at resolution."""
    trades = [i for i, a in enumerate(activities) if a["type"] == "ACTIVITY_TYPE_TRADE"]
    dropped = activities[trades[100]]["trade"]
    ours = dropped["aggressorExecution"] if dropped["isAggressor"] else dropped["passiveExecution"]
    v = pmus_account(activities[: trades[100]] + activities[trades[100] + 1 :], instances.pmus_fee_as_published(F("0.0695")))
    keep_books(v)
    postings = law.postings_at(v.rows.world(), v.last, v.account)
    sign = 1 if ours["order"]["side"] == "ORDER_SIDE_BUY" else -1
    quantity, price = F(ours["lastShares"]), F(ours["lastPx"]["value"])
    paid = sign * quantity * price + F(ours["commissionNotionalCollected"]["value"])
    resolved = next(
        (a["positionResolution"]["side"] for a in activities
         if a["type"] == "ACTIVITY_TYPE_POSITION_RESOLUTION" and a["positionResolution"]["marketSlug"] == dropped["marketSlug"]),
        None,
    )
    settled = sign * quantity * {"POSITION_RESOLUTION_SIDE_LONG": 1, "POSITION_RESOLUTION_SIDE_SHORT": 0, None: 0}[resolved]
    difference = law.balance_of(postings, instances.USD) - F("155.4499")
    assert difference == paid - settled and difference != 0
    held = v.markets[dropped["marketSlug"]].held
    assert law.balance_of(postings, held) == (0 if resolved else -sign * quantity)


@pytest.fixture(scope="module")
def kalshi():
    return load("kalshi_fills.json.gz"), load("kalshi_orders.json.gz")


def charged_as(kalshi, **terms):
    fills, orders = kalshi
    v = kalshi_account(fills, orders, **terms)
    due = law.dues(v.rows.world(), v.last, v.account)
    fees = {m.fee for m in v.markets.values()} | {v.rounding}
    by_order: dict[str, list] = {}
    for c in v.charged:
        by_order.setdefault(c.order, []).append(c)
    differing = [c for c in v.charged if fee_on(due, c.fill, fees) != c.collected]
    whole = sum(
        sum(fee_on(due, c.fill, fees) for c in cs) == sum(c.collected for c in cs) for cs in by_order.values()
    )
    return v, differing, whole, len(by_order)


def test_kalshis_two_fee_terms_give_what_it_collected_on_every_order(kalshi):
    """A direct member's terms: a taker coefficient of 0.07 and a maker coefficient of zero on these
    series, and a balance precision of $0.0001. Every order is charged the venue's total. Four
    fills differ: two pairs, each of one order at one timestamp, whose sequence the venue's
    listing leaves open."""
    v, differing, whole, orders = charged_as(kalshi, taker=F(7, 100), maker=F(0), precision=F(1, 10_000))
    assert len(v.charged) == 208 and orders == 179 and whole == 179
    assert len(differing) == 4
    pairs: dict[tuple[str, str], int] = {}
    for c in differing:
        pairs[(c.order, c.when)] = pairs.get((c.order, c.when), 0) + 1
    assert sorted(pairs.values()) == [2, 2]


def test_other_kalshi_terms_give_fewer(kalshi):
    _, differing, _, _ = charged_as(kalshi, taker=F(7, 100), maker=F(175, 10_000), precision=F(1, 10_000))
    assert 208 - len(differing) == 116  # these series charge a standing fill nothing
    _, differing, _, _ = charged_as(kalshi, taker=F(7, 100), maker=F(0), precision=F(1, 100))
    assert 208 - len(differing) < 204  # an account carried by an intermediary is rounded to the cent
