#!/usr/bin/env python3
"""Finite semantic cross-checks for the mathematical foundation corpus.

Run with Python 3.11+; no third-party packages or venue access are needed. The Lean
kernel proofs establish the universal statements. This script independently compares
their formulas with explicit outcomes, enumerated paths, and Decimal.ln. It is a test
oracle, not an execution or certificate-verification component.

Every named negative control checks that weakened assumptions really admit a false
conclusion. Standard output is one deterministic JSON report; a failed check raises.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from random import Random
import json


DECIMAL_PRECISION = 80
NEGATIVE_CONTROLS = []


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def negative_control(name, weakened_assumptions, false_conclusion):
    require(weakened_assumptions, f"negative control has no admissible witness: {name}")
    require(not false_conclusion, f"negative control failed to reject: {name}")
    NEGATIVE_CONTROLS.append(name)


def partial_profit(profit, ticket, fraction):
    return fraction * profit - (ticket if fraction > 0 else 0)


def check_payoffs():
    continuous_cases = discrete_cases = 0
    for profit, ticket in product((Q(k, 4) for k in range(-8, 9)),
                                  (Q(k, 4) for k in range(5))):
        lower = min(Q(0), profit) - ticket
        for k in range(101):
            require(lower <= partial_profit(profit, ticket, Q(k, 100)),
                    "fractional-fill lower bound")
            continuous_cases += 1
        for lots in range(1, 31):
            formula = min(Q(0), min(profit / lots, profit) - ticket)
            outcomes = [partial_profit(profit, ticket, Q(k, lots))
                        for k in range(lots + 1)]
            require(min(outcomes) == formula, "integer-lot attained minimum")
            discrete_cases += len(outcomes)

    zero, full, tiny = (partial_profit(Q(1), Q(1, 10), f)
                        for f in (Q(0), Q(1), Q(1, 100)))
    negative_control("ticket_endpoint_only_minimum", zero >= 0 and full >= 0, tiny >= 0)
    discrete_min = min(partial_profit(Q(1), Q(1, 10), Q(k, 5)) for k in range(6))
    negative_control("continuous_infimum_is_discrete_minimum",
                     discrete_min == 0, discrete_min == -Q(1, 10))
    support = [(Q(k, 100), 1 - Q(k, 100)) for k in range(101)]
    separate = min(x for x, _ in support) + min(y for _, y in support)
    joint = min(x + y for x, y in support)
    negative_control("coordinate_names_imply_product_support", separate == 0, joint == separate)
    return {"fractional_lower_bound_cases": continuous_cases,
            "integer_lot_outcomes": discrete_cases}


def check_piecewise():
    segment_cases = 0
    # Enumerate interior values directly; the proposed floor uses limiting values.
    for intercept, slope, interval in product((Q(-1), Q(0), Q(2)),
                                              (Q(-2), Q(-1, 2), Q(0), Q(1, 2), Q(2)),
                                              ((Q(-2), Q(-1)), (Q(-1), Q(2)),
                                               (Q(0), Q(1)), (Q(1), Q(3)))):
        left, right = interval
        lower = min(intercept + slope * left, intercept + slope * right)
        for k in range(1, 20):
            x = left + Q(k, 20) * (right - left)
            require(left < x < right and lower <= intercept + slope * x,
                    "open affine segment bound")
            segment_cases += 1
        for denominator in (10, 100, 1000):
            x = (left + (right - left) / denominator if slope >= 0
                 else right - (right - left) / denominator)
            require(intercept + slope * x - lower == abs(slope) * (right - left) / denominator,
                    "attainable values approach the endpoint infimum")
    tail_cases = 0
    for intercept, start, magnitude, distance in product((Q(-1), Q(0), Q(2)),
                                                         (Q(-2), Q(0), Q(1)),
                                                         (Q(0), Q(1, 2), Q(2)),
                                                         (Q(0), Q(1, 10), Q(1), Q(10))):
        for slope, x in ((magnitude, start + distance), (-magnitude, start - distance)):
            require(intercept + slope * start <= intercept + slope * x, "affine tail floor")
            tail_cases += 1
    negative_control("knots_alone_cover_discontinuous_payoff",
                     min(Q(10), Q(20)) == 10, Q(1) + Q(1, 100) >= 10)
    negative_control("boundary_value_replaces_tail_slope_check", Q(1) >= 0, Q(1) - Q(2) >= 0)
    return {"open_segment_values": segment_cases, "tail_values": tail_cases}


def reserve(successors, horizon, start, pools=2):
    @lru_cache(None)
    def go(n, state):
        if n == 0:
            return (Q(0),) * pools
        return tuple(max([Q(0)] + [debit[p] + go(n - 1, target)[p]
                                   for target, debit in successors[state]])
                     for p in range(pools))
    return go(horizon, start)


def enumerate_prefixes(successors, horizon, start, pools=2):
    # Retain whole paths' debit vectors, independently of componentwise maximization.
    current = [(start, (Q(0),) * pools)]
    outcomes = [(Q(0),) * pools]
    for _ in range(horizon):
        following = []
        for state, paid in current:
            for target, debit in successors[state]:
                total = tuple(x + y for x, y in zip(paid, debit, strict=True))
                following.append((target, total))
                outcomes.append(total)
        current = following
    return outcomes


def check_reserves():
    choices = [None] + list(product((Q(-1), Q(1)), repeat=2))
    cases = 0
    for edge_values in product(choices, repeat=4):
        successors = [[], []]
        for (source, target), debit in zip(product(range(2), repeat=2), edge_values, strict=True):
            if debit is not None:
                successors[source].append((target, debit))
        for horizon, start in product(range(5), range(2)):
            computed = reserve(successors, horizon, start)
            outcomes = enumerate_prefixes(successors, horizon, start)
            exact = tuple(max(d[p] for d in outcomes) for p in range(2))
            require(computed == exact, "Bellman reserve versus actual prefix enumeration")
            for p in range(2):
                require(all(d[p] <= computed[p] for d in outcomes), "reserve sufficiency")
                require(any(d[p] == computed[p] for d in outcomes), "reserve attainment")
                require(any(computed[p] - 1 - d[p] < 0 for d in outcomes), "reserve necessity")
            cases += 1

    credit_first = [[(1, (Q(-7),))], [(2, (Q(10),))], []]
    debit_first = [[(1, (Q(10),))], [(2, (Q(-7),))], []]
    require(reserve(credit_first, 2, 0, 1) == (Q(3),), "credit-before-debit funding")
    require(reserve(debit_first, 2, 0, 1) == (Q(10),), "debit-before-credit funding")
    negative_control("terminal_net_cash_covers_intermediate_debits",
                     Q(10) - 7 == 3, reserve(debit_first, 2, 0, 1)[0] <= 3)
    cycle = [[(0, (Q(1),))]]
    require(all(reserve(cycle, n, 0, 1) == (Q(n),) for n in range(10)), "positive debit cycle")
    negative_control("finite_horizon_covers_unlimited_postings",
                     reserve(cycle, 1, 0, 1)[0] == 1,
                     all(d[0] <= 1 for d in enumerate_prefixes(cycle, 2, 0, 1)))
    separate = [[(1, (Q(3), Q(0))), (1, (Q(0), Q(4)))], []]
    require(reserve(separate, 1, 0) == (Q(3), Q(4)), "segregated-pool requirements")
    negative_control("poolwise_maxima_share_one_path", True,
                     (Q(3), Q(4)) in enumerate_prefixes(separate, 1, 0))
    return {"finite_graphs": len(choices) ** 4, "state_horizon_cases": cases,
            "pool_bound_and_attainment_checks": 2 * cases}


def check_maintenance():
    rng = Random(49382)
    comparisons = prefixes = 0
    for _ in range(120):
        graph = [[(rng.randrange(3), tuple(Q(rng.randrange(-9, 13), rng.randrange(1, 5))
                                          for _ in range(2)))
                  for _ in range(rng.randrange(4))] for _ in range(3)]
        maintenance = [tuple(Q(rng.randrange(10), rng.randrange(1, 5)) for _ in range(2))
                       for _ in range(3)]
        adjusted = [[(target, tuple(debit[p] + maintenance[target][p] - maintenance[state][p]
                                    for p in range(2)))
                     for target, debit in graph[state]] for state in range(3)]
        previous = maintenance
        transformed = [(Q(0), Q(0))] * 3
        for horizon in range(6):
            for start in range(3):
                layer = [(start, (Q(0), Q(0)))]
                observed = list(layer)
                for _ in range(horizon):
                    layer = [(target, tuple(paid[p] + debit[p] for p in range(2)))
                             for state, paid in layer for target, debit in graph[state]]
                    observed.extend(layer)
                prefixes += len(observed)
                for pool in range(2):
                    exact = max(paid[pool] + maintenance[target][pool]
                                for target, paid in observed)
                    require(previous[start][pool] == exact, "maintenance Bellman recurrence")
                    require(maintenance[start][pool] + transformed[start][pool] == exact,
                            "maintenance potential transformation")
                    comparisons += 1
            previous = [tuple(max([maintenance[state][pool]] +
                                  [debit[pool] + previous[target][pool]
                                   for target, debit in graph[state]]) for pool in range(2))
                        for state in range(3)]
            transformed = [tuple(max([Q(0)] + [debit[pool] + transformed[target][pool]
                                               for target, debit in adjusted[state]])
                                 for pool in range(2)) for state in range(3)]
    negative_control("positive_cash_alone_covers_maintenance", Q(3) >= 2, Q(3) >= max(Q(2), Q(0) + 7))
    return {"seeded_graphs": 120, "seed": 49382, "coordinate_comparisons": comparisons,
            "enumerated_prefixes": prefixes}


def check_numeraire():
    amounts = tuple(map(Q, (-3, -1, 0, 1, 3)))
    bands = ((Q(1, 2), Q(1)), (Q(1), Q(2)), (Q(2), Q(3)))
    scales = (Q(1, 10), Q(1), Q(7, 2))
    factors = (Q(0), Q(1, 4), Q(1, 2), Q(1))
    signed_cases = portfolio_cases = rescaling_cases = collateral_cases = 0

    def bounds(holdings, intervals):
        lower = sum((min(amount * low, amount * high)
                     for amount, (low, high) in zip(holdings, intervals, strict=True)), Q(0))
        upper = sum((max(amount * low, amount * high)
                     for amount, (low, high) in zip(holdings, intervals, strict=True)), Q(0))
        return lower, upper

    def collateral(factor, amount, rate):
        return factor * amount * rate if amount >= 0 else amount * rate

    for amount, (low, high), k in product(amounts, bands, range(5)):
        rate = low + Q(k, 4) * (high - low)
        value = amount * rate
        lower = amount * (low if amount >= 0 else high)
        upper = amount * (high if amount >= 0 else low)
        require(lower <= value <= upper, "signed FX interval endpoints")
        signed_cases += 1
        for factor in factors:
            credited = collateral(factor, amount, rate)
            # Independently charge the quoted haircut only against positive market value.
            expected = value - (1 - factor) * max(Q(0), value)
            require(credited == expected and credited <= value, "declared collateral factor")
            require(amount >= 0 or credited == value, "liabilities charged without discount")
            adverse_rate = low if amount >= 0 else high
            require(collateral(factor, amount, adverse_rate) <= credited,
                    "conservative FX and collateral-factor composition")
            collateral_cases += 1

    for holdings, intervals in product(product(amounts, repeat=2), product(bands, repeat=2)):
        lower, upper = bounds(holdings, intervals)
        rates = [tuple(low + Q(k, 4) * (high - low)
                       for k, (low, high) in zip(indices, intervals, strict=True))
                 for indices in product(range(5), repeat=2)]
        outcomes = [dot(holdings, rate) for rate in rates]
        require(min(outcomes) == lower and max(outcomes) == upper,
                "jointly attainable rectangular FX extrema")
        portfolio_cases += len(outcomes)
        for scale in scales:
            scaled_intervals = tuple((scale * low, scale * high) for low, high in intervals)
            require(bounds(holdings, scaled_intervals) == (scale * lower, scale * upper),
                    "FX bound rescaling")
            for rate, value in zip(rates, outcomes, strict=True):
                scaled_value = dot(holdings, tuple(scale * r for r in rate))
                require(scaled_value == scale * value, "portfolio valuation rescaling")
                require((scaled_value >= scale * 2) == (value >= 2), "solvency under rescaling")
                require(scale * lower / (scale * 7) == lower / 7, "bound-to-capital ratio")
                rescaling_cases += 1

    coupled = [(Q(1) + Q(k, 4), Q(2) - Q(k, 4)) for k in range(5)]
    coupled_attainments = coupled_strict_bounds = 0
    for holdings in product(amounts, repeat=2):
        lower, upper = bounds(holdings, ((Q(1), Q(2)),) * 2)
        outcomes = [dot(holdings, rate) for rate in coupled]
        require(lower <= min(outcomes) <= max(outcomes) <= upper, "coupled FX support bounds")
        low_corner = tuple(Q(1) if amount >= 0 else Q(2) for amount in holdings)
        high_corner = tuple(Q(2) if amount >= 0 else Q(1) for amount in holdings)
        if low_corner in coupled:
            require(min(outcomes) == lower, "joint adverse FX corner attains the bound")
            coupled_attainments += 1
        if high_corner in coupled:
            require(max(outcomes) == upper, "joint favorable FX corner attains the bound")
            coupled_attainments += 1
        coupled_strict_bounds += lower < min(outcomes) or max(outcomes) < upper

    transfers = 0
    for quantity, conversion, destination_rate, source_fee, destination_fee in product(
            (Q(1, 4), Q(1), Q(3)), (Q(1, 2), Q(1), Q(3, 2), Q(2)),
            (Q(1, 3), Q(1), Q(3)), (Q(0), Q(1, 8)), (Q(0), Q(1, 10))):
        source, destination = Q(8), Q(5)
        source_rate = conversion * destination_rate
        before = source * source_rate + destination * destination_rate
        source_after = source - quantity - source_fee
        escrow = quantity * source_rate
        transit = source_after * source_rate + destination * destination_rate + escrow
        settled = source_after * source_rate + (
            destination + quantity * conversion - destination_fee) * destination_rate
        require(transit == before - source_fee * source_rate, "principal in transit counted once")
        require(settled == transit - destination_fee * destination_rate,
                "destination credit replaces escrow at conversion-consistent rates")
        transfers += 1

    negative_control("liability_uses_asset_lower_fx_endpoint", Q(-10) < 0 and Q(1) <= 2,
                     Q(-10) * 1 <= Q(-10) * 2)
    negative_control("marginal_fx_endpoints_imply_joint_attainment",
                     all(1 <= x <= 2 and 1 <= y <= 2 for x, y in coupled),
                     min(x + y for x, y in coupled) == 2)
    negative_control("collateral_factor_discounts_debt", 0 <= Q(1, 2) <= 1,
                     Q(1, 2) * -10 <= collateral(Q(1, 2), Q(-10), Q(1)))
    source, destination, quantity, conversion = Q(8), Q(5), Q(3), Q(2)
    source_rate, destination_rate, source_fee, destination_fee = Q(2), Q(1), Q(1, 4), Q(1, 2)
    before = source * source_rate + destination * destination_rate
    settled = (source - quantity - source_fee) * source_rate + (
        destination + quantity * conversion - destination_fee) * destination_rate
    fees = source_fee * source_rate + destination_fee * destination_rate
    require(settled == before - fees, "explicit two-currency fee control")
    negative_control("settlement_retains_transit_escrow", quantity * source_rate > 0,
                     settled + quantity * source_rate == before - fees)
    source_rate = Q(3)  # Value the source currency differently from the execution cross-rate.
    before = source * source_rate + destination * destination_rate
    after = (source - quantity - source_fee) * source_rate + (
        destination + quantity * conversion - destination_fee) * destination_rate
    fees = source_fee * source_rate + destination_fee * destination_rate
    require(after - before == quantity * (conversion * destination_rate - source_rate) - fees,
            "conversion-basis gain or loss remains explicit")
    negative_control("execution_rate_implies_arbitrary_valuation_conservation",
                     conversion > 0 and source_rate > 0 and destination_rate > 0,
                     after == before - fees)
    negative_control("converted_aggregate_wealth_funds_empty_source_pool",
                     Q(0) * 2 + 10 - 1 * 2 >= 0, Q(0) - 1 >= 0)
    return {"signed_endpoint_cases": signed_cases, "portfolio_rate_outcomes": portfolio_cases,
            "positive_rescaling_cases": rescaling_cases, "collateral_factor_cases": collateral_cases,
            "coupled_support_portfolios": len(amounts) ** 2,
            "coupled_endpoint_attainments": coupled_attainments,
            "coupled_strict_bound_portfolios": coupled_strict_bounds,
            "conversion_and_escrow_cases": transfers}


def tv(p, q):
    return sum((abs(a - b) for a, b in zip(p, q, strict=True)), Q(0)) / 2


def event_mass(p, event):
    return sum((a for a, inside in zip(p, event, strict=True) if inside), Q(0))


def conditional(p, event):
    mass = event_mass(p, event)
    require(mass > 0, "conditioning requires positive event mass")
    return tuple(a / mass if inside else Q(0) for a, inside in zip(p, event, strict=True))


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def check_conditioning():
    denominator = 12
    laws = [(Q(a, denominator), Q(b, denominator), Q(denominator - a - b, denominator))
            for a in range(denominator + 1) for b in range(denominator - a + 1)]
    events = [e for e in product((False, True), repeat=3) if any(e) and not all(e)]
    checked = amplified = sharp = 0
    for p, q in product(laws, repeat=2):
        prior = tv(p, q)
        for event in events:
            a, b = event_mass(p, event), event_mass(q, event)
            require(abs(a - b) <= prior, "event-mass total-variation bound")
            if a > 0 and b > 0:
                posterior = tv(conditional(p, event), conditional(q, event))
                require(posterior <= prior / max(a, b), "conditional total-variation bound")
                checked += 1
                amplified += posterior > prior
                sharp += posterior == prior / max(a, b) and posterior > 0
    require(sharp > 0, "conditioning enumeration exercises sharp nonzero bounds")
    negative_control("conditioning_never_amplifies_radius", checked > 0, amplified == 0)
    p, q, event = (Q(0), Q(1)), (Q(1, 2), Q(1, 2)), (True, False)
    negative_control("positive_anchor_mass_alone_permits_conditioning",
                     0 < event_mass(q, event) == tv(p, q), event_mass(p, event) > 0)
    q, event, payoff = (Q(7, 8), Q(1, 8)), (False, True), (Q(1), Q(-1))
    negative_control("unconditional_value_survives_observed_event",
                     dot(q, payoff) == Q(3, 4), dot(conditional(q, event), payoff) >= 0)
    require(dot(q, (Q(0), Q(1))) == Q(1, 8), "prior downside")
    require(dot(conditional(q, event), (Q(0), Q(1))) == 1, "posterior downside")
    return {"laws": len(laws), "events": len(events), "conditional_tv_cases": checked,
            "posterior_radius_amplifications": amplified, "sharp_nonzero_cases": sharp}


def matrix_vector(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def transpose_vector(matrix, vector):
    return tuple(dot(column, vector) for column in zip(*matrix, strict=True))


def primal_feasible(matrix, rhs, point):
    return all(x >= 0 for x in point) and matrix_vector(matrix, point) == tuple(rhs)


def dual_feasible(matrix, objective, dual):
    return all(x <= c for x, c in zip(transpose_vector(matrix, dual), objective, strict=True))


def check_linear_certificates():
    matrix, rhs, objective = ((Q(1), Q(1)),), (Q(1),), (Q(1), Q(2))
    candidate, dual = (Q(1), Q(0)), (Q(1),)
    require(primal_feasible(matrix, rhs, candidate), "optimal primal feasibility")
    require(dual_feasible(matrix, objective, dual), "optimal dual feasibility")
    require(dot(objective, candidate) == dot(dual, rhs) == 1, "zero objective gap")
    points = [(Q(k, 20), 1 - Q(k, 20)) for k in range(21)]
    require(all(primal_feasible(matrix, rhs, x) and dot(dual, rhs) <= dot(objective, x)
                for x in points), "weak duality on a feasible segment")
    negative_control("reversing_dual_inequality_certifies_optimum",
                     all(x >= c for x, c in zip(transpose_vector(matrix, (Q(2),)), objective)),
                     2 <= dot(objective, candidate))

    # Kernel Farkas convention: A^T y >= 0, b^T y < 0.
    matrix, rhs, ray = ((Q(1),),), (Q(-1),), (Q(1),)
    require(all(x >= 0 for x in transpose_vector(matrix, ray)) and dot(rhs, ray) < 0,
            "known infeasible nonnegative variable equal to minus one")
    extended, restored = ((Q(1), Q(-1)),), (Q(0), Q(1))
    require(primal_feasible(extended, rhs, restored), "new column restores feasibility")
    negative_control("old_farkas_certificate_survives_unchecked_column", dot(rhs, ray) < 0,
                     all(x >= 0 for x in transpose_vector(extended, ray)))
    negative_control("farkas_column_sign_can_be_omitted",
                     dot((Q(1),), (Q(-1),)) < 0,
                     not primal_feasible(((Q(1),),), (Q(1),), (Q(1),)))

    matrix, rhs, objective = ((Q(1), Q(-1)),), (Q(0),), (Q(-1), Q(0))
    point, direction = (Q(0), Q(0)), (Q(1), Q(1))
    require(primal_feasible(matrix, rhs, point) and all(d >= 0 for d in direction), "ray domain")
    require(matrix_vector(matrix, direction) == (0,) and dot(objective, direction) < 0,
            "improving null ray")
    for target in map(Q, (-10, -1, 0, 1)):
        scale = (max(Q(0), dot(objective, point) - target) + 1) / -dot(objective, direction)
        trial = tuple(x + scale * d for x, d in zip(point, direction, strict=True))
        require(primal_feasible(matrix, rhs, trial) and dot(objective, trial) < target,
                "explicit unboundedness witness")
    bad_direction = (Q(1), Q(0))
    negative_control("improving_direction_without_nullness_is_feasible",
                     all(d >= 0 for d in bad_direction) and dot(objective, bad_direction) < 0,
                     primal_feasible(matrix, rhs, bad_direction))

    # A gap of exactly one quantum admits a suboptimal integer point.
    lattice_matrix, lattice_rhs, lattice_cost = ((Q(1), Q(1)),), (Q(1),), (Q(0), Q(1))
    worse, better, lattice_dual = (Q(0), Q(1)), (Q(1), Q(0)), (Q(0),)
    require(primal_feasible(lattice_matrix, lattice_rhs, worse) and
            primal_feasible(lattice_matrix, lattice_rhs, better), "integer lattice witnesses")
    require(dual_feasible(lattice_matrix, lattice_cost, lattice_dual), "integer lattice dual")
    negative_control("lattice_gap_may_equal_one_quantum",
                     dot(lattice_cost, worse) - dot(lattice_dual, lattice_rhs) <= 1,
                     dot(lattice_cost, worse) <= dot(lattice_cost, better))
    return {"feasible_segment_points": len(points), "infeasible_systems": 1,
            "improving_ray_targets": 4, "new_column_feasibility_controls": 1}


def log_enclosure(x, order):
    require(x > 0, "log wealth must be strictly positive")
    require(order >= 0, "series order must be nonnegative")
    z = (x - 1) / (x + 1)
    center = 2 * sum((z ** (2 * i + 1) / Q(2 * i + 1) for i in range(order)), Q(0))
    radius = 2 * abs(z) ** (2 * order + 1) / (1 - z * z)
    return center - radius, center + radius


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def decimal_utility(law, wealth):
    return sum((decimal(p) * decimal(w).ln() for p, w in zip(law, wealth, strict=True)), Decimal(0))


def check_logs():
    values = tuple(map(Q, (Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4), 1,
                          Q(5, 4), Q(3, 2), 2, 3, 4, 8)))
    cases = dyadic_cases = 0
    with localcontext() as context:
        context.prec = DECIMAL_PRECISION
        for x, order in product(values, (0, 1, 2, 4, 8)):
            lower, upper = log_enclosure(x, order)
            reference = decimal(x).ln()
            require(decimal(lower) <= reference <= decimal(upper), "log enclosure versus Decimal.ln")
            cases += 1
        lower_two, upper_two = log_enclosure(Q(2), 8)
        for exponent, reduced in product(range(-8, 9), (Q(1), Q(5, 4), Q(3, 2), Q(7, 4))):
            lower_y, upper_y = log_enclosure(reduced, 8)
            x = Q(2) ** exponent * reduced
            lower = min(exponent * lower_two, exponent * upper_two) + lower_y
            upper = max(exponent * lower_two, exponent * upper_two) + upper_y
            require(decimal(lower) <= decimal(x).ln() <= decimal(upper), "signed dyadic range reduction")
            dyadic_cases += 1
        lower, upper = log_enclosure(Q(2), 1)
        center = (lower + upper) / 2
        negative_control("discarding_log_remainder_keeps_upper_bound", Q(2) > 0,
                         decimal(Q(2)).ln() <= decimal(center))
        law, wealth = (Q(1, 2), Q(1, 2)), (Q(2), Q(1, 4))
        negative_control("positive_mean_implies_positive_log_growth", dot(law, wealth) == Q(9, 8),
                         decimal_utility(law, wealth) >= 0)
        negative_control("optimistic_information_gap_establishes_positive_net_value",
                         Q(2) <= 10 and Q(1) < 2,
                         decimal(Q(99, 100)).ln() >= 0)
    return {"Decimal_precision": DECIMAL_PRECISION, "log_interval_cases": cases,
            "dyadic_range_reduction_cases": dyadic_cases,
            "reference": "Decimal.ln; numerical cross-check, not a proof oracle"}


def check_portfolio():
    law, exposures, order = (Q(1, 2), Q(1, 2)), (Q(1), Q(-1, 2)), 8
    candidate_wealth = (Q(3, 2), Q(3, 4))
    intervals = [log_enclosure(w, order) for w in candidate_wealth]
    lower = dot(law, tuple(interval[0] for interval in intervals))
    candidate_upper = dot(law, tuple(interval[1] for interval in intervals))
    # The probability LP fixes the whole law, so its dual is the lower log vector.
    probability_matrix = ((Q(1), Q(0)), (Q(0), Q(1)))
    probability_dual = tuple(interval[0] for interval in intervals)
    require(dual_feasible(probability_matrix, probability_dual, probability_dual), "probability LP dual")
    require(dot(probability_dual, law) == lower, "candidate lower certificate")
    require(candidate_upper - lower < Q(3, 10**12), "nonlinear portfolio certificate precision")
    references = (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    cases, signs = 0, set()
    with localcontext() as context:
        context.prec = DECIMAL_PRECISION
        optimum = decimal_utility(law, candidate_wealth)
        require(decimal(lower) <= optimum <= decimal(candidate_upper), "candidate log bracket")
        for q_ref in references:
            reference = (1 + q_ref, 1 - q_ref / 2)
            gradient = sum((p * exposure / wealth for p, exposure, wealth
                            in zip(law, exposures, reference, strict=True)), Q(0))
            signs.add((gradient > 0) - (gradient < 0))
            constant = sum((p * (log_enclosure(wealth, order)[1] + (1 - wealth) / wealth)
                            for p, wealth in zip(law, reference, strict=True)), Q(0))
            # q + slack = 1; minimizing the negated tangent has cost (-gradient, 0).
            dual = min(-gradient, Q(0))
            require(dual_feasible(((Q(1), Q(1)),), (-gradient, Q(0)), (dual,)), "portfolio LP dual sign")
            upper = constant - dual
            require(decimal(upper) >= optimum, "global tangent and dual upper certificate")
            if q_ref == Q(1, 2):
                require(gradient == 0 and upper == candidate_upper, "stationary nonlinear optimum")
            if q_ref == 0:
                negative_control("negated_tangent_dual_uses_wrong_sign", dual <= -gradient and dual <= 0,
                                 optimum <= decimal(constant + dual))
            for k in range(101):
                q = Q(k, 100)
                wealth = (1 + q, 1 - q / 2)
                direct_tangent = sum((p * (log_enclosure(r, order)[1] + (w - r) / r)
                                      for p, r, w in zip(law, reference, wealth, strict=True)), Q(0))
                require(direct_tangent == constant + gradient * q, "exact tangent linearization")
                require(direct_tangent <= upper, "exact portfolio dual bound")
                require(decimal_utility(law, wealth) <= decimal(upper), "nonlinear objective versus certificate")
                cases += 1
        require(signs == {-1, 0, 1}, "both tangent gradient signs and stationarity exercised")
        return {"candidate_quantity": "1/2", "candidate_wealth": [str(x) for x in candidate_wealth],
                "reference_portfolios": len(references), "nonlinear_comparisons": cases,
                "lower_rational": str(lower), "upper_rational": str(candidate_upper),
                "gap_rational": str(candidate_upper - lower), "gap_decimal": str(decimal(candidate_upper - lower)),
                "Decimal_objective": str(optimum)}


def main():
    NEGATIVE_CONTROLS.clear()
    report = {
        "scope": "Finite semantic checks; universal results are established by the Lean proofs.",
        "payoffs": check_payoffs(),
        "piecewise_payoffs": check_piecewise(),
        "continuation_reserves": check_reserves(),
        "maintenance_reserves": check_maintenance(),
        "numeraire_bounds": check_numeraire(),
        "credal_conditioning": check_conditioning(),
        "linear_certificates": check_linear_certificates(),
        "log_enclosures": check_logs(),
        "portfolio_certificate": check_portfolio(),
    }
    report["negative_controls_rejected"] = NEGATIVE_CONTROLS
    report["negative_control_count"] = len(NEGATIVE_CONTROLS)
    report["status"] = "pass"
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
