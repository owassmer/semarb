"""Gate 4: contextual cycle recovery (Thm. 9.2-9.3).

Soundness: nothing is certified on a family that has a global probability
measure, and every certified portfolio is re-checked on every world by
enumeration.  Completeness: on locally consistent families with no global
measure the pairwise relaxation reports zero while the separator returns the
exact negativity and a Bell-type or Farkas Dutch book.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as Fr

import pytest

from semarb.core.contextual_sep import (
    ContextualCertificate,
    ContextualRegime,
    is_locally_consistent,
    pairwise_relaxation_negativity,
    separate,
    verify_certificate,
)
from semarb.core.epistemic import FactualContradiction
from semarb.core.factor_graph import CliqueAdditiveOracle, SemanticFactorGraph

from .reference import dense_negativity, enumerate_worlds, random_graph


def cycle_graph(n: int, alphabet: int = 2) -> SemanticFactorGraph:
    return SemanticFactorGraph.with_full_tables([alphabet] * n, [(i, (i + 1) % n) for i in range(n)])


def chsh_graph() -> SemanticFactorGraph:
    """Variables A0, A1, B0, B1 and the four contexts (A_i, B_j): a 4-cycle."""
    return SemanticFactorGraph.with_full_tables([2] * 4, [(0, 2), (0, 3), (1, 2), (1, 3)])


def frustrated_family(graph: SemanticFactorGraph, strength: Fr) -> list[Fr]:
    """Correlated on every clique but the last, anti-correlated on the last, mixed with noise.

    ``strength = 1`` on the CHSH graph is the Popescu-Rohrlich box.
    """
    nu = []
    last = graph.num_cliques - 1
    for k, (a, b) in graph.states():
        favoured = (a == b) == (k != last)
        nu.append(strength * (Fr(1, 2) if favoured else Fr(0)) + (1 - strength) * Fr(1, 4))
    return nu


def brute_force_check(graph: SemanticFactorGraph, nu, certificate: ContextualCertificate) -> None:
    """Re-derive the certificate's claims by enumerating every world."""
    worlds = enumerate_worlds(graph)
    if certificate.regime is ContextualRegime.NON_CONTEXTUAL:
        measure = dict(certificate.extension_plus)
        assert all(m > 0 for m in measure.values()) and sum(measure.values()) == 1
        assert graph.marginalize(measure) == tuple(nu)
        assert len(measure) <= graph.num_states
        return
    payoffs = [graph.settle(certificate.portfolio, w) for w in worlds]
    price = sum(u * p for u, p in zip(certificate.portfolio, nu))
    assert price == certificate.price < 0
    assert min(payoffs) == certificate.payoff_min and max(payoffs) == certificate.payoff_max
    if certificate.regime is ContextualRegime.AFFINELY_CONTEXTUAL:
        assert set(payoffs) == {0}
        assert certificate.negativity == math.inf
    else:
        assert min(payoffs) >= 0 and max(payoffs) <= 1
        assert -price == certificate.negativity > 0
        # Riskless: pay `price` (negative) now, receive at least 0 in every world.
        assert all(p - price >= certificate.negativity for p in payoffs)
        assert certificate.guaranteed_profit >= certificate.negativity
        support = len(certificate.extension_plus) + len(certificate.extension_minus)
        assert support <= graph.num_states  # Caratheodory, Thm. 9.3(1)


# --------------------------------------------------------------------------- #
# The gate: CHSH
# --------------------------------------------------------------------------- #


@pytest.mark.parametrize("strength", [Fr(1), Fr(3, 4), Fr(2, 3), Fr(51, 100)])
def test_chsh_pairwise_relaxation_is_blind_and_separation_recovers_the_bell_dutch_book(strength):
    graph = chsh_graph()
    nu = frustrated_family(graph, strength)
    # Locally consistent, so every clique and every spanning tree looks arbitrage-free...
    assert is_locally_consistent(graph, nu)
    assert pairwise_relaxation_negativity(graph, nu) == 0
    # ...yet there is no global measure.
    certificate = separate(graph, nu)
    assert certificate.regime is ContextualRegime.PROBABILISTICALLY_CONTEXTUAL
    assert certificate.negativity == strength - Fr(1, 2)
    assert certificate.negativity == dense_negativity(graph, nu)
    assert certificate.negativity > pairwise_relaxation_negativity(graph, nu)
    verify_certificate(graph, nu, certificate)
    brute_force_check(graph, nu, certificate)
    assert certificate.telemetry.worlds_generated < 16  # never held all of Omega


def test_chsh_pr_box_and_the_three_quarter_mixture():
    graph = chsh_graph()
    assert separate(graph, frustrated_family(graph, Fr(1))).negativity == Fr(1, 2)
    assert separate(graph, frustrated_family(graph, Fr(3, 4))).negativity == Fr(1, 4)


@pytest.mark.parametrize("strength", [Fr(1, 2), Fr(2, 5), Fr(0)])
def test_chsh_inside_the_local_polytope_nothing_is_certified(strength):
    graph = chsh_graph()
    nu = frustrated_family(graph, strength)
    certificate = separate(graph, nu)
    assert certificate.regime is ContextualRegime.NON_CONTEXTUAL
    assert certificate.negativity == 0 and not certificate.is_arbitrage
    assert certificate.portfolio is None and certificate.guaranteed_profit == 0
    verify_certificate(graph, nu, certificate)
    brute_force_check(graph, nu, certificate)


def test_contextuality_of_1e_minus_14_is_found_and_its_absence_is_not_invented():
    """A float LP with 1e-7 tolerances cannot tell these two families apart."""
    graph = chsh_graph()
    eps = Fr(1, 10**14)
    above = frustrated_family(graph, Fr(1, 2) + eps)
    certificate = separate(graph, above)
    assert certificate.regime is ContextualRegime.PROBABILISTICALLY_CONTEXTUAL
    assert certificate.negativity == eps
    brute_force_check(graph, above, certificate)
    below = frustrated_family(graph, Fr(1, 2) - eps)
    certificate = separate(graph, below)
    assert certificate.regime is ContextualRegime.NON_CONTEXTUAL
    brute_force_check(graph, below, certificate)


# --------------------------------------------------------------------------- #
# Without enumerating Omega
# --------------------------------------------------------------------------- #


@pytest.mark.parametrize("n", [6, 10, 14])
def test_frustrated_cycles_are_separated_from_a_sliver_of_the_world_set(n):
    graph = cycle_graph(n)
    nu = frustrated_family(graph, Fr(1))
    assert is_locally_consistent(graph, nu)
    assert pairwise_relaxation_negativity(graph, nu) == 0
    oracle = CliqueAdditiveOracle(graph)
    certificate = separate(graph, nu, oracle=oracle)
    assert certificate.regime is ContextualRegime.PROBABILISTICALLY_CONTEXTUAL
    assert certificate.negativity == Fr(1, n - 2)
    verify_certificate(graph, nu, certificate, oracle=oracle)
    # The certificate proves itself: a signed extension of cost N and a portfolio of value N.
    signed = dict(certificate.extension_plus)
    for world, mass in certificate.extension_minus:
        signed[world] = signed.get(world, Fr(0)) - mass
    assert graph.marginalize(signed) == tuple(nu)
    assert sum(m for _, m in certificate.extension_minus) == -certificate.price == certificate.negativity
    generated = certificate.telemetry.worlds_generated
    assert generated <= 4 * graph.num_states
    if n >= 10:
        assert generated * 8 < 2**n
    if n <= 10:
        brute_force_check(graph, nu, certificate)
        assert certificate.negativity == dense_negativity(graph, nu)


@pytest.mark.slow
def test_twenty_cycle_with_a_million_worlds():
    graph = cycle_graph(20)
    nu = frustrated_family(graph, Fr(1))
    certificate = separate(graph, nu)
    assert certificate.negativity == Fr(1, 18)
    assert certificate.telemetry.worlds_generated < 2**20 // 1000
    verify_certificate(graph, nu, certificate)


# --------------------------------------------------------------------------- #
# Soundness and exactness on random graphs
# --------------------------------------------------------------------------- #


def test_marginals_of_a_probability_measure_are_never_flagged():
    rng = random.Random(9)
    checked = 0
    for _ in range(60):
        graph = random_graph(rng)
        worlds = enumerate_worlds(graph)
        if not worlds:
            continue
        support = rng.sample(worlds, min(len(worlds), rng.randint(1, 5)))
        weights = [Fr(rng.randint(1, 9)) for _ in support]
        if rng.random() < 0.3:
            weights[0] = Fr(1, 10**14)  # a world carrying almost no mass still counts
        total = sum(weights)
        nu = graph.marginalize({w: m / total for w, m in zip(support, weights)})
        certificate = separate(graph, nu)
        assert certificate.regime is ContextualRegime.NON_CONTEXTUAL
        assert pairwise_relaxation_negativity(graph, nu) == 0
        brute_force_check(graph, nu, certificate)
        checked += 1
    assert checked > 40


def test_signed_families_match_the_dense_lp_and_dominate_the_pairwise_relaxation():
    rng = random.Random(23)
    regimes = {regime: 0 for regime in ContextualRegime}
    for _ in range(70):
        graph = random_graph(rng, max_vars=5)
        worlds = enumerate_worlds(graph)
        if len(worlds) < 2:
            continue
        # Marginals of a signed measure of total mass one: in im(P), usually outside M_glob.
        support = rng.sample(worlds, min(len(worlds), rng.randint(2, 6)))
        masses = [Fr(rng.randint(-3, 6), rng.randint(1, 4)) for _ in support]
        if sum(masses) == 0:
            masses[0] += 1
        total = sum(masses)
        nu = list(graph.marginalize({w: m / total for w, m in zip(support, masses)}))
        if rng.random() < 0.25:  # knock the family out of im(P)
            i, j = rng.sample(range(graph.num_states), 2)
            nu[i] += Fr(1, 7)
            nu[j] -= Fr(1, 7)
        certificate = separate(graph, nu)
        verify_certificate(graph, nu, certificate)
        brute_force_check(graph, nu, certificate)
        dense = dense_negativity(graph, nu)
        if dense is None:
            assert certificate.regime is ContextualRegime.AFFINELY_CONTEXTUAL
        else:
            assert certificate.negativity == dense
        assert pairwise_relaxation_negativity(graph, nu) <= certificate.negativity
        regimes[certificate.regime] += 1
    assert all(count > 0 for count in regimes.values()), regimes


def test_random_cyclic_families_are_invisible_to_the_pairwise_relaxation():
    """Mixtures of a parity pattern on a cycle with the marginals of a random probability measure.

    Each edge is perfectly correlated or anti-correlated.  With an odd number
    of anti-correlated edges no world satisfies the pattern, yet the family is
    locally consistent; with an even number some world does.
    """
    rng = random.Random(77)
    contextual = classical = 0
    for _ in range(40):
        n = rng.randint(3, 7)
        graph = cycle_graph(n)
        flipped = [rng.random() < 0.5 for _ in range(n)]
        pattern = [Fr(1, 2) if (a == b) != flipped[k] else Fr(0) for k, (a, b) in graph.states()]
        worlds = enumerate_worlds(graph)
        support = rng.sample(worlds, rng.randint(1, 4))
        weights = [Fr(rng.randint(1, 5)) for _ in support]
        background = graph.marginalize({w: m / sum(weights) for w, m in zip(support, weights)})
        strength = Fr(rng.randint(0, 10), 10)
        nu = [strength * a + (1 - strength) * b for a, b in zip(pattern, background)]
        assert is_locally_consistent(graph, nu)
        assert pairwise_relaxation_negativity(graph, nu) == 0
        certificate = separate(graph, nu)
        verify_certificate(graph, nu, certificate)
        brute_force_check(graph, nu, certificate)
        assert certificate.negativity == dense_negativity(graph, nu)
        assert certificate.regime is not ContextualRegime.AFFINELY_CONTEXTUAL  # full tables
        if sum(flipped) % 2 == 0:
            assert certificate.negativity == 0  # the pattern itself has a global measure
            classical += 1
        contextual += certificate.negativity > 0
    assert contextual >= 5 and classical >= 5, (contextual, classical)  # both branches exercised


# --------------------------------------------------------------------------- #
# The affine regime
# --------------------------------------------------------------------------- #


def test_affinely_contextual_family_yields_a_farkas_dutch_book_and_no_finite_optimum():
    """A = B and B = C are verified, so (A, C) = (0, 1) is impossible, yet it is priced at 1/4."""
    equal = ((0, 0), (1, 1))
    free = tuple(itertools.product(range(2), repeat=2))
    graph = SemanticFactorGraph((2, 2, 2), ((0, 1), (1, 2), (0, 2)), (equal, equal, free))
    nu = [Fr(1, 2)] * 4 + [Fr(1, 4)] * 4
    assert is_locally_consistent(graph, nu)
    assert pairwise_relaxation_negativity(graph, nu) == 0  # blind here too
    assert dense_negativity(graph, nu) is None  # no signed extension at all
    certificate = separate(graph, nu)
    assert certificate.regime is ContextualRegime.AFFINELY_CONTEXTUAL
    assert certificate.negativity == math.inf
    assert certificate.extension_plus == () and certificate.extension_minus == ()
    assert certificate.payoff_min == 0 == certificate.payoff_max
    assert certificate.price < 0 and certificate.guaranteed_profit == -certificate.price
    verify_certificate(graph, nu, certificate)
    brute_force_check(graph, nu, certificate)
    # Scaling the ray scales the profit without bound: there is no finite primal-dual pair.
    for scale in (10, 10**6):
        scaled = [scale * u for u in certificate.portfolio]
        assert {graph.settle(scaled, w) for w in enumerate_worlds(graph)} == {0}
        assert sum(u * p for u, p in zip(scaled, nu)) == scale * certificate.price


def test_locally_inconsistent_prices_are_caught_by_both():
    graph = chsh_graph()
    nu = frustrated_family(graph, Fr(0))
    nu[0] += Fr(1, 10)
    nu[1] -= Fr(1, 10)  # context (A0, B0) now disagrees with (A0, B1) about A0... and with (A1, B0) about B0
    assert not is_locally_consistent(graph, nu)
    assert pairwise_relaxation_negativity(graph, nu) == math.inf
    certificate = separate(graph, nu)
    assert certificate.regime is ContextualRegime.AFFINELY_CONTEXTUAL
    brute_force_check(graph, nu, certificate)


def test_a_forged_certificate_is_rejected():
    graph = chsh_graph()
    nu = frustrated_family(graph, Fr(1))
    good = separate(graph, nu)
    fields = {name: getattr(good, name) for name in good.__dataclass_fields__}
    doubled = tuple(2 * u for u in good.portfolio)
    forged = ContextualCertificate(**{**fields, "portfolio": doubled, "price": 2 * good.price})
    with pytest.raises(ValueError):
        verify_certificate(graph, nu, forged)
    inflated = ContextualCertificate(**{**fields, "negativity": good.negativity + Fr(1, 10**14)})
    with pytest.raises(ValueError):
        verify_certificate(graph, nu, inflated)


def test_an_empty_world_set_is_k_fact():
    graph = SemanticFactorGraph((2, 2), ((0, 1), (0, 1)), (((0, 0),), ((1, 1),)))
    with pytest.raises(FactualContradiction):
        separate(graph, [Fr(1), Fr(1)])
