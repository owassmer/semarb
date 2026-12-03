"""Pre-collapse epistemic and normative algebra.

Five layers, each closed and exact:

1. ``N4``: world-level normative verdicts (Def. 10.1) with the non-idempotent
   exception combination ``op_norm``, the prioritized ``override`` and ``guard``.
2. ``B3`` / ``B3Subset``: the settlement domain and its 8-element powerset, the
   venue dispute map ``rho : N4 -> B3`` and the pre-collapse payout hull
   ``Phi(S) = conv(U_{s in S} phi(s))`` (Def. 10.2).  The empty subset is
   ``K_fact``; ``B3.disp`` is the realizable ``K_rule`` dispute state.
3. ``V5``: the 5-state Myhill-Nerode quotient for McCarthy sequential partiality
   (FF Thm. 4A) and the commutative Kleene-strong conjunction ``kand5``.
   ``D`` is projected to ``unsettled`` only by ``observe_root``.
4. Observations: ``intersect_observations`` is factual accumulation (the
   ``oplus_ev`` of FF section 1.2) over scalars, intervals, finite sets and finite
   unions of those.
5. Dimension-checked relational assertions ``A rel alpha*B + beta`` over exact
   rationals, decided by Fourier-Motzkin elimination with rational witnesses.

Payout evaluation takes a ``B3Subset`` and never a ``V5``: by Prop. 10.3(2) any
sound evaluator on ``V5`` must send ``D`` to ``[0, 1]``.
"""

from __future__ import annotations

import datetime as _dt
import enum
import itertools
import math
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from typing import Callable, Iterable, Mapping, Sequence, Union

__all__ = [
    "as_fraction",
    "FactualContradiction",
    "DimensionError",
    # N4
    "N4",
    "op_norm",
    "override",
    "guard",
    "default_clause",
    # B3 and pre-collapse settlement
    "B3",
    "B3Subset",
    "ALL_B3_SUBSETS",
    "PayoffInterval",
    "VenueDisputeMap",
    "Settlement",
    "collect",
    "payoff_hull",
    "world_payoff",
    # McCarthy / Kleene on B3 and the V5 quotient
    "neg_m",
    "and_m",
    "or_m",
    "if_m",
    "and_k",
    "lift",
    "V5",
    "q5",
    "neg5",
    "and5",
    "or5",
    "if5",
    "kand5",
    "kand5_all",
    "RootLabel",
    "observe_root",
    # observations
    "Unknown",
    "Contradiction",
    "UNKNOWN",
    "K_FACT",
    "Scalar",
    "Interval",
    "FiniteSet",
    "Family",
    "Observation",
    "family",
    "intersect_observations",
    "observation_contains",
    # dimensions and relational assertions
    "Dimension",
    "DIMENSIONLESS",
    "Magnitude",
    "percent",
    "Quantity",
    "Measurement",
    "Rel",
    "RelationalAssertion",
    "RelationalFacts",
    "RelationalDecision",
    "decide",
]


# --------------------------------------------------------------------------- #
# Exact scalars and errors
# --------------------------------------------------------------------------- #

Number = Union[int, Fraction, Decimal, str, float]


def as_fraction(x: Number) -> Fraction:
    """Convert to an exact rational.

    A ``float`` is taken at its exact binary value (``0.1`` is not ``1/10``);
    pass a ``str``, ``Decimal`` or ``Fraction`` to state a decimal exactly.
    """
    if isinstance(x, bool):
        raise TypeError("bool is not a number here")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, float):
        if not math.isfinite(x):
            raise ValueError(f"non-finite scalar {x!r}")
        return Fraction(x)
    if isinstance(x, (int, Decimal, str)):
        return Fraction(x)
    raise TypeError(f"not an exact scalar: {x!r}")


class FactualContradiction(Exception):
    """``K_fact``: the factual record admits no world, so nothing settles."""


class DimensionError(TypeError):
    """A value was bound across incompatible dimensions."""


def _require(value: object, kind: type, what: str) -> None:
    if not isinstance(value, kind):
        raise TypeError(f"{what} must be {kind.__name__}, got {type(value).__name__}")


# --------------------------------------------------------------------------- #
# 1. Normative verdict algebra N4 (Def. 10.1)
# --------------------------------------------------------------------------- #


class N4(enum.Enum):
    """World-level normative verdict."""

    uGap = 0  # no rule fired
    top = 1
    bot = 2
    kRule = 3  # unprioritized exceptions clashed inside a realizable world


def op_norm(x: N4, y: N4) -> N4:
    """Normative exception combination: ``uGap`` is the identity, anything else clashes.

    Non-idempotent: ``op_norm(top, top) is kRule``.
    """
    _require(x, N4, "x")
    _require(y, N4, "y")
    if x is N4.uGap:
        return y
    if y is N4.uGap:
        return x
    return N4.kRule


def override(exception: N4, base: N4) -> N4:
    """Prioritized override: the exception wins unless it is ``uGap``."""
    _require(exception, N4, "exception")
    _require(base, N4, "base")
    return base if exception is N4.uGap else exception


def guard(fires: bool, consequence: N4) -> N4:
    """``guard(true, c) = c`` and ``guard(false, c) = uGap``."""
    _require(fires, bool, "fires")
    _require(consequence, N4, "consequence")
    return consequence if fires else N4.uGap


def default_clause(exceptions: Iterable[N4], fires: bool, consequence: N4) -> N4:
    """Evaluate ``<e_1, ..., e_m | j |- c>`` inside one complete world."""
    combined = N4.uGap
    for e in exceptions:
        combined = op_norm(combined, e)
    return override(combined, guard(fires, consequence))


# --------------------------------------------------------------------------- #
# 2. Settlement domain B3, its powerset, and pre-collapse payout hulls
# --------------------------------------------------------------------------- #


class B3(enum.Enum):
    """Settlement value: true, false, or dispute/void."""

    T = 0
    F = 1
    disp = 2


@dataclass(frozen=True, slots=True)
class B3Subset:
    """One of the 8 subsets of ``B3``.  The empty subset is ``K_fact``."""

    has_T: bool
    has_F: bool
    has_disp: bool

    def __post_init__(self) -> None:
        _require(self.has_T, bool, "has_T")
        _require(self.has_F, bool, "has_F")
        _require(self.has_disp, bool, "has_disp")

    @property
    def mask(self) -> int:
        return int(self.has_T) | (int(self.has_F) << 1) | (int(self.has_disp) << 2)

    @classmethod
    def from_mask(cls, mask: int) -> "B3Subset":
        if isinstance(mask, bool) or not isinstance(mask, int) or not 0 <= mask < 8:
            raise ValueError(f"mask must be an int in 0..7, got {mask!r}")
        return cls(bool(mask & 1), bool(mask & 2), bool(mask & 4))

    @classmethod
    def of(cls, *members: B3) -> "B3Subset":
        for m in members:
            _require(m, B3, "member")
        return cls(B3.T in members, B3.F in members, B3.disp in members)

    @property
    def is_empty(self) -> bool:
        return not (self.has_T or self.has_F or self.has_disp)

    def members(self) -> tuple[B3, ...]:
        out = []
        if self.has_T:
            out.append(B3.T)
        if self.has_F:
            out.append(B3.F)
        if self.has_disp:
            out.append(B3.disp)
        return tuple(out)

    def __contains__(self, item: object) -> bool:
        return isinstance(item, B3) and item in self.members()

    def __len__(self) -> int:
        return len(self.members())

    def __or__(self, other: "B3Subset") -> "B3Subset":
        return B3Subset.from_mask(self.mask | other.mask)

    def __and__(self, other: "B3Subset") -> "B3Subset":
        return B3Subset.from_mask(self.mask & other.mask)

    def __le__(self, other: "B3Subset") -> bool:
        return self.mask & ~other.mask == 0


ALL_B3_SUBSETS: tuple[B3Subset, ...] = tuple(B3Subset.from_mask(m) for m in range(8))


@dataclass(frozen=True, slots=True)
class PayoffInterval:
    """Closed interval ``[lo, hi]`` of exact rationals."""

    lo: Fraction
    hi: Fraction

    def __init__(self, lo: Number, hi: Number) -> None:
        lo_f, hi_f = as_fraction(lo), as_fraction(hi)
        if lo_f > hi_f:
            raise ValueError(f"empty payoff interval [{lo_f}, {hi_f}]")
        object.__setattr__(self, "lo", lo_f)
        object.__setattr__(self, "hi", hi_f)

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def hull(self, other: "PayoffInterval") -> "PayoffInterval":
        return PayoffInterval(min(self.lo, other.lo), max(self.hi, other.hi))

    def issubset(self, other: "PayoffInterval") -> bool:
        return other.lo <= self.lo and self.hi <= other.hi


@dataclass(frozen=True, slots=True)
class VenueDisputeMap:
    """``rho : N4 -> B3`` with ``top -> T``, ``bot -> F``, ``kRule -> disp``.

    Only the image of ``uGap`` is the venue's choice (closed-world ``F``,
    ``T``, or void ``disp``).
    """

    u_gap_target: B3

    def __post_init__(self) -> None:
        _require(self.u_gap_target, B3, "u_gap_target")

    def __call__(self, verdict: N4) -> B3:
        _require(verdict, N4, "verdict")
        if verdict is N4.top:
            return B3.T
        if verdict is N4.bot:
            return B3.F
        if verdict is N4.kRule:
            return B3.disp
        return self.u_gap_target


@dataclass(frozen=True, slots=True)
class Settlement:
    """Settlement correspondence ``phi : B3 -> intervals`` of one venue."""

    disp: PayoffInterval
    t_payout: Fraction
    f_payout: Fraction

    def __init__(self, disp: PayoffInterval, t_payout: Number = 1, f_payout: Number = 0) -> None:
        _require(disp, PayoffInterval, "disp")
        object.__setattr__(self, "disp", disp)
        object.__setattr__(self, "t_payout", as_fraction(t_payout))
        object.__setattr__(self, "f_payout", as_fraction(f_payout))

    @classmethod
    def binary(cls, delta_lo: Number, delta_hi: Number) -> "Settlement":
        """A 0/1 binary whose dispute pays in ``[delta_lo, delta_hi]``, a subinterval of ``[0, 1]``."""
        disp = PayoffInterval(delta_lo, delta_hi)
        if disp.lo < 0 or disp.hi > 1:
            raise ValueError("dispute payout of a binary must lie in [0, 1]")
        return cls(disp, 1, 0)

    def __call__(self, value: B3) -> PayoffInterval:
        _require(value, B3, "value")
        if value is B3.T:
            return PayoffInterval(self.t_payout, self.t_payout)
        if value is B3.F:
            return PayoffInterval(self.f_payout, self.f_payout)
        return self.disp


def collect(rho: VenueDisputeMap, verdicts: Iterable[N4]) -> B3Subset:
    """Collecting image ``S(Gamma) = {rho(R(w)) : w in Gamma}``.

    An empty ``verdicts`` is the empty world set and yields the empty subset
    (``K_fact``).  A world whose verdict is ``kRule`` contributes ``disp``; it
    is never dropped.
    """
    mask = 0
    for verdict in verdicts:
        mask |= B3Subset.of(rho(verdict)).mask
    return B3Subset.from_mask(mask)


def payoff_hull(subset: B3Subset, phi: Settlement) -> PayoffInterval:
    """``Phi(S) = conv(U_{s in S} phi(s))`` for a non-empty ``S``.

    Raises ``FactualContradiction`` on the empty subset and ``TypeError`` on
    anything that is not a ``B3Subset`` (in particular a ``V5``).
    """
    if not isinstance(subset, B3Subset):
        raise TypeError(
            f"payout hulls are evaluated on B3Subset before any collapse, got {type(subset).__name__}"
        )
    _require(phi, Settlement, "phi")
    if subset.is_empty:
        raise FactualContradiction("no world survives the factual record (K_fact)")
    intervals = [phi(s) for s in subset.members()]
    return PayoffInterval(min(i.lo for i in intervals), max(i.hi for i in intervals))


def world_payoff(verdict: N4, rho: VenueDisputeMap, phi: Settlement) -> PayoffInterval:
    """``I(w) = phi(rho(R(w)))`` at one complete world."""
    return phi(rho(verdict))


# --------------------------------------------------------------------------- #
# 3. McCarthy sequential logic on B3, its powerset lift, and the V5 quotient
# --------------------------------------------------------------------------- #
#
# In the logical layer the third element of B3 plays McCarthy's "undefined".


def neg_m(a: B3) -> B3:
    if a is B3.T:
        return B3.F
    if a is B3.F:
        return B3.T
    return B3.disp


def and_m(a: B3, b: B3) -> B3:
    """McCarthy conjunction: the left operand is read first."""
    if a is B3.F:
        return B3.F
    if a is B3.disp:
        return B3.disp
    return b


def or_m(a: B3, b: B3) -> B3:
    """McCarthy disjunction: the left operand is read first."""
    if a is B3.T:
        return B3.T
    if a is B3.disp:
        return B3.disp
    return b


def if_m(c: B3, t: B3, e: B3) -> B3:
    if c is B3.T:
        return t
    if c is B3.F:
        return e
    return B3.disp


def and_k(a: B3, b: B3) -> B3:
    """Kleene-strong conjunction: ``F`` absorbs from either side."""
    if a is B3.F or b is B3.F:
        return B3.F
    if a is B3.T and b is B3.T:
        return B3.T
    return B3.disp


def lift(op: Callable[..., B3], *subsets: B3Subset) -> B3Subset:
    """Collecting-semantics lift of ``op`` to subsets.

    The image is taken over the product of the arguments, so one empty
    argument (no world) makes the result empty.
    """
    for s in subsets:
        _require(s, B3Subset, "subset")
    return B3Subset.of(*(op(*args) for args in itertools.product(*(s.members() for s in subsets))))


class V5(enum.Enum):
    """The five classes of ``2^B3`` under McCarthy congruence and root observability."""

    top = 0  # {T}
    bot = 1  # {F}
    U = 2  # {T, F}
    D = 3  # any subset containing the undefined element
    K = 4  # the empty subset


def q5(subset: B3Subset) -> V5:
    """Quotient map ``2^B3 -> V5``."""
    _require(subset, B3Subset, "subset")
    if subset.is_empty:
        return V5.K
    if subset.has_disp:
        return V5.D
    if subset.has_T and subset.has_F:
        return V5.U
    return V5.top if subset.has_T else V5.bot


def neg5(x: V5) -> V5:
    _require(x, V5, "x")
    if x is V5.top:
        return V5.bot
    if x is V5.bot:
        return V5.top
    return x


def and5(x: V5, y: V5) -> V5:
    """Sequential conjunction on ``V5``; not commutative when ``D`` is involved."""
    _require(x, V5, "x")
    _require(y, V5, "y")
    if x is V5.K or y is V5.K:
        return V5.K
    if x is V5.bot:
        return V5.bot
    if x is V5.D:
        return V5.D
    if x is V5.top:
        return y
    # x is U: the F branch stops, the T branch continues into y.
    if y is V5.bot:
        return V5.bot
    if y is V5.D:
        return V5.D
    return V5.U


def or5(x: V5, y: V5) -> V5:
    """Sequential disjunction on ``V5``; not commutative when ``D`` is involved."""
    _require(x, V5, "x")
    _require(y, V5, "y")
    if x is V5.K or y is V5.K:
        return V5.K
    if x is V5.top:
        return V5.top
    if x is V5.D:
        return V5.D
    if x is V5.bot:
        return y
    # x is U: the T branch stops, the F branch continues into y.
    if y is V5.top:
        return V5.top
    if y is V5.D:
        return V5.D
    return V5.U


def if5(c: V5, t: V5, e: V5) -> V5:
    _require(c, V5, "c")
    _require(t, V5, "t")
    _require(e, V5, "e")
    if c is V5.K or t is V5.K or e is V5.K:
        return V5.K
    if c is V5.D:
        return V5.D
    if c is V5.top:
        return t
    if c is V5.bot:
        return e
    # c is U: both branches are reachable.
    if t is V5.D or e is V5.D:
        return V5.D
    if t is V5.top and e is V5.top:
        return V5.top
    if t is V5.bot and e is V5.bot:
        return V5.bot
    return V5.U


def kand5(x: V5, y: V5) -> V5:
    """Kleene-strong conjunction on ``V5``: commutative and associative.

    ``bot`` absorbs ``D`` from either side.  Dominance order is
    ``K > bot > D > U > top``.
    """
    _require(x, V5, "x")
    _require(y, V5, "y")
    for dominant in (V5.K, V5.bot, V5.D, V5.U):
        if x is dominant or y is dominant:
            return dominant
    return V5.top


def kand5_all(values: Iterable[V5]) -> V5:
    """Universal conjunction; the empty conjunction is ``top``."""
    out = V5.top
    for v in values:
        out = kand5(out, v)
    return out


class RootLabel(enum.Enum):
    yes = "yes"
    no = "no"
    unsettled = "unsettled"
    inconsistent = "inconsistent"


def observe_root(x: V5) -> RootLabel:
    """Observable answer at the root of a logical formula.

    This is the only place where ``D`` is read as ``unsettled``.
    """
    _require(x, V5, "x")
    if x is V5.top:
        return RootLabel.yes
    if x is V5.bot:
        return RootLabel.no
    if x is V5.K:
        return RootLabel.inconsistent
    return RootLabel.unsettled


# --------------------------------------------------------------------------- #
# 4. Observations and factual accumulation
# --------------------------------------------------------------------------- #
#
# An observation denotes the set of values the record leaves possible for one
# quantity.  Ordered domains (exact numbers, dates) admit intervals; every
# other hashable value is an atom and admits only scalars and finite sets.


@dataclass(frozen=True, slots=True)
class Unknown:
    """Nothing stated: every value remains possible."""

    def __repr__(self) -> str:
        return "UNKNOWN"


@dataclass(frozen=True, slots=True)
class Contradiction:
    """``K_fact`` for one quantity: no value satisfies the record."""

    def __repr__(self) -> str:
        return "K_FACT"


UNKNOWN = Unknown()
K_FACT = Contradiction()


def _domain(value: object) -> str:
    if isinstance(value, bool):
        return "atom"
    if isinstance(value, Fraction):
        return "number"
    if isinstance(value, _dt.datetime):
        return "datetime"
    if isinstance(value, _dt.date):
        return "date"
    return "atom"


def _normalize_value(value: object) -> object:
    if isinstance(value, bool):
        return value
    if isinstance(value, (int, Fraction, Decimal, float)):
        return as_fraction(value)
    hash(value)
    return value


@dataclass(frozen=True, slots=True)
class Scalar:
    value: object

    def __init__(self, value: object) -> None:
        object.__setattr__(self, "value", _normalize_value(value))


@dataclass(frozen=True, slots=True)
class Interval:
    """Interval over an ordered domain; ``None`` is an infinite endpoint."""

    lo: object
    hi: object
    lo_closed: bool
    hi_closed: bool

    def __init__(self, lo: object, hi: object, lo_closed: bool = True, hi_closed: bool = True) -> None:
        _require(lo_closed, bool, "lo_closed")
        _require(hi_closed, bool, "hi_closed")
        lo_n = None if lo is None else _normalize_value(lo)
        hi_n = None if hi is None else _normalize_value(hi)
        domains = {_domain(v) for v in (lo_n, hi_n) if v is not None}
        if "atom" in domains:
            raise TypeError("intervals need an ordered domain (exact numbers or dates)")
        if len(domains) > 1:
            raise TypeError(f"interval endpoints from different domains: {sorted(domains)}")
        object.__setattr__(self, "lo", lo_n)
        object.__setattr__(self, "hi", hi_n)
        object.__setattr__(self, "lo_closed", lo_closed and lo_n is not None)
        object.__setattr__(self, "hi_closed", hi_closed and hi_n is not None)


@dataclass(frozen=True, slots=True)
class FiniteSet:
    values: frozenset

    def __init__(self, values: Iterable[object]) -> None:
        object.__setattr__(self, "values", frozenset(_normalize_value(v) for v in values))


@dataclass(frozen=True, slots=True)
class Family:
    """A finite union of observations over one ordered domain.

    Use ``family(...)`` to build one: it expands the members into sorted,
    disjoint, merged pieces, so equal sets have equal representations.
    """

    pieces: tuple[Union[Scalar, Interval], ...]


Observation = Union[Unknown, Contradiction, Scalar, Interval, FiniteSet, Family]

# A piece is (lo, lo_closed, hi, hi_closed) on an ordered domain, with None for
# an infinite endpoint.  The keys below order lower and upper endpoints.
_Piece = tuple[object, bool, object, bool]


def _lower_key(piece: _Piece) -> tuple:
    lo, lo_closed = piece[0], piece[1]
    return (0, 0, 0) if lo is None else (1, lo, 0 if lo_closed else 1)


def _upper_key(piece: _Piece) -> tuple:
    hi, hi_closed = piece[2], piece[3]
    return (2, 0, 0) if hi is None else (1, hi, 1 if hi_closed else 0)


def _piece_nonempty(piece: _Piece) -> bool:
    lo, lo_closed, hi, hi_closed = piece
    if lo is None or hi is None:
        return True
    if lo < hi:
        return True
    return lo == hi and lo_closed and hi_closed


def _touches(left: _Piece, right: _Piece) -> bool:
    """``right`` starts no later than where ``left`` ends, with no gap between them."""
    hi, hi_closed = left[2], left[3]
    lo, lo_closed = right[0], right[1]
    if hi is None or lo is None:
        return True
    if lo < hi:
        return True
    return lo == hi and (lo_closed or hi_closed)


def _decompose(obs: Observation) -> tuple[str, object]:
    """Return ``(domain, content)``: sorted disjoint pieces, or a frozenset of atoms."""
    if isinstance(obs, Scalar):
        domain = _domain(obs.value)
        if domain == "atom":
            return domain, frozenset({obs.value})
        return domain, [(obs.value, True, obs.value, True)]
    if isinstance(obs, Interval):
        anchor = obs.lo if obs.lo is not None else obs.hi
        domain = "any-ordered" if anchor is None else _domain(anchor)
        piece = (obs.lo, obs.lo_closed, obs.hi, obs.hi_closed)
        return domain, [piece] if _piece_nonempty(piece) else []
    if isinstance(obs, FiniteSet):
        domains = {_domain(v) for v in obs.values}
        if len(domains) > 1:
            raise TypeError(f"finite set mixes domains: {sorted(domains)}")
        if not domains:
            return "empty", []
        (domain,) = domains
        if domain == "atom":
            return domain, obs.values
        return domain, _merge([(v, True, v, True) for v in obs.values])
    if isinstance(obs, Family):
        parts = [_decompose(p) for p in obs.pieces]
        domain = _join_domains([d for d, _ in parts])
        if domain == "atom":
            raise TypeError("a Family is a union over an ordered domain")
        return domain, _merge([piece for _, pieces in parts for piece in pieces])
    raise TypeError(f"not an observation: {obs!r}")


def _join_domains(domains: Sequence[str]) -> str:
    concrete = {d for d in domains if d not in ("any-ordered", "empty")}
    if len(concrete) > 1:
        raise TypeError(f"observations from different domains: {sorted(concrete)}")
    if concrete:
        (domain,) = concrete
        if domain == "atom" and "any-ordered" in domains:
            raise TypeError("an interval cannot be combined with atoms")
        return domain
    return "any-ordered" if "any-ordered" in domains else "empty"


def _merge(pieces: list[_Piece]) -> list[_Piece]:
    out: list[_Piece] = []
    for piece in sorted((p for p in pieces if _piece_nonempty(p)), key=_lower_key):
        if out and _touches(out[-1], piece):
            last = out[-1]
            if _upper_key(piece) > _upper_key(last):
                out[-1] = (last[0], last[1], piece[2], piece[3])
        else:
            out.append(piece)
    return out


def _from_pieces(pieces: list[_Piece]) -> Observation:
    if not pieces:
        return K_FACT

    def is_point(p: _Piece) -> bool:
        return p[0] is not None and p[2] is not None and p[0] == p[2]

    if all(is_point(p) for p in pieces):
        if len(pieces) == 1:
            return Scalar(pieces[0][0])
        return FiniteSet(p[0] for p in pieces)
    if len(pieces) == 1:
        lo, lo_closed, hi, hi_closed = pieces[0]
        if lo is None and hi is None:
            return UNKNOWN
        return Interval(lo, hi, lo_closed, hi_closed)
    return Family(
        tuple(Scalar(p[0]) if is_point(p) else Interval(p[0], p[2], p[1], p[3]) for p in pieces)
    )


def _from_atoms(atoms: frozenset) -> Observation:
    if not atoms:
        return K_FACT
    if len(atoms) == 1:
        (only,) = atoms
        return Scalar(only)
    return FiniteSet(atoms)


def _canonical(obs: Observation) -> Observation:
    if isinstance(obs, (Unknown, Contradiction)):
        return obs
    domain, content = _decompose(obs)
    if domain == "atom":
        return _from_atoms(content)  # type: ignore[arg-type]
    return _from_pieces(content)  # type: ignore[arg-type]


def family(*members: Observation) -> Observation:
    """The union of ``members`` in canonical form."""
    if any(isinstance(m, Unknown) for m in members):
        return UNKNOWN
    live = [m for m in members if not isinstance(m, Contradiction)]
    parts = [_decompose(m) for m in live]
    domain = _join_domains([d for d, _ in parts])
    if domain == "atom":
        return _from_atoms(frozenset().union(*(content for _, content in parts)))
    return _from_pieces(_merge([piece for _, pieces in parts for piece in pieces]))


def _intersect_two(a: Observation, b: Observation) -> Observation:
    if isinstance(a, Contradiction) or isinstance(b, Contradiction):
        return K_FACT
    if isinstance(a, Unknown):
        return _canonical(b)
    if isinstance(b, Unknown):
        return _canonical(a)
    domain_a, content_a = _decompose(a)
    domain_b, content_b = _decompose(b)
    domain = _join_domains([domain_a, domain_b])
    if domain == "atom":
        return _from_atoms(frozenset(content_a) & frozenset(content_b))  # type: ignore[call-overload]
    out: list[_Piece] = []
    i = j = 0
    pieces_a, pieces_b = content_a, content_b  # sorted and disjoint
    while i < len(pieces_a) and j < len(pieces_b):  # type: ignore[arg-type]
        pa, pb = pieces_a[i], pieces_b[j]  # type: ignore[index]
        lower = pa if _lower_key(pa) >= _lower_key(pb) else pb
        upper = pa if _upper_key(pa) <= _upper_key(pb) else pb
        candidate = (lower[0], lower[1], upper[2], upper[3])
        if _piece_nonempty(candidate):
            out.append(candidate)
        if _upper_key(pa) <= _upper_key(pb):
            i += 1
        else:
            j += 1
    return _from_pieces(out)


def intersect_observations(*observations: Observation) -> Observation:
    """Factual accumulation: the set of values every observation allows.

    ``UNKNOWN`` is the identity, ``K_FACT`` is absorbing, and an empty
    intersection is returned as ``K_FACT``.  The result is in canonical form.
    Mixing domains (a number with a string, say) is a ``TypeError``.
    """
    out: Observation = UNKNOWN
    for obs in observations:
        out = _intersect_two(out, obs)
    return _canonical(out)


def observation_contains(obs: Observation, value: object) -> bool:
    """Whether ``value`` is among the values ``obs`` leaves possible."""
    if isinstance(obs, Unknown):
        return True
    if isinstance(obs, Contradiction):
        return False
    v = _normalize_value(value)
    domain, content = _decompose(obs)
    if domain == "atom":
        return v in content  # type: ignore[operator]
    if domain not in ("any-ordered", "empty") and _domain(v) != domain:
        raise TypeError(f"value {value!r} is not in the observation's domain ({domain})")
    for lo, lo_closed, hi, hi_closed in content:  # type: ignore[union-attr]
        above = lo is None or lo < v or (lo == v and lo_closed)
        below = hi is None or v < hi or (hi == v and hi_closed)
        if above and below:
            return True
    return False


# --------------------------------------------------------------------------- #
# 5. Dimensions and relational assertions  A rel alpha*B + beta
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class Dimension:
    """A product of base units with integer exponents, e.g. ``USD`` or ``USD/share``."""

    exponents: tuple[tuple[str, int], ...]

    def __init__(self, exponents: Mapping[str, int] | Iterable[tuple[str, int]] = ()) -> None:
        items = dict(exponents)
        for base, power in items.items():
            _require(base, str, "base unit")
            if isinstance(power, bool) or not isinstance(power, int):
                raise TypeError("dimension exponents are integers")
        object.__setattr__(
            self, "exponents", tuple(sorted((b, p) for b, p in items.items() if p != 0))
        )

    @classmethod
    def base(cls, name: str) -> "Dimension":
        return cls({name: 1})

    @property
    def is_dimensionless(self) -> bool:
        return not self.exponents

    def _combine(self, other: "Dimension", sign: int) -> "Dimension":
        out = dict(self.exponents)
        for base, power in other.exponents:
            out[base] = out.get(base, 0) + sign * power
        return Dimension(out)

    def __mul__(self, other: "Dimension") -> "Dimension":
        return self._combine(other, 1)

    def __truediv__(self, other: "Dimension") -> "Dimension":
        return self._combine(other, -1)

    def __str__(self) -> str:
        if not self.exponents:
            return "1"
        return "*".join(b if p == 1 else f"{b}^{p}" for b, p in self.exponents)


DIMENSIONLESS = Dimension()


@dataclass(frozen=True, slots=True)
class Magnitude:
    """An exact rational with a dimension: a coefficient, an offset, or a stated value."""

    value: Fraction
    dimension: Dimension

    def __init__(self, value: Number, dimension: Dimension = DIMENSIONLESS) -> None:
        _require(dimension, Dimension, "dimension")
        object.__setattr__(self, "value", as_fraction(value))
        object.__setattr__(self, "dimension", dimension)


def percent(value: Number) -> Magnitude:
    """A percentage as a dimensionless ratio: ``percent(35)`` is ``7/20``."""
    return Magnitude(as_fraction(value) / 100, DIMENSIONLESS)


@dataclass(frozen=True, slots=True)
class Quantity:
    name: str
    dimension: Dimension

    def __post_init__(self) -> None:
        _require(self.name, str, "name")
        _require(self.dimension, Dimension, "dimension")


@dataclass(frozen=True, slots=True)
class Measurement:
    """What a record states about a quantity: an observation in a stated dimension."""

    observation: Observation
    dimension: Dimension

    def __post_init__(self) -> None:
        _require(self.dimension, Dimension, "dimension")
        if not isinstance(
            self.observation, (Unknown, Contradiction, Scalar, Interval, FiniteSet, Family)
        ):
            raise TypeError(f"not an observation: {self.observation!r}")


class Rel(enum.Enum):
    LT = "<"
    LE = "<="
    EQ = "=="
    GE = ">="
    GT = ">"
    NE = "!="


def _rel(rel: Rel | str) -> Rel:
    return rel if isinstance(rel, Rel) else Rel(rel)


_REL_TEST: dict[Rel, Callable[[Fraction, Fraction], bool]] = {
    Rel.LT: lambda a, b: a < b,
    Rel.LE: lambda a, b: a <= b,
    Rel.EQ: lambda a, b: a == b,
    Rel.GE: lambda a, b: a >= b,
    Rel.GT: lambda a, b: a > b,
    Rel.NE: lambda a, b: a != b,
}

_REL_NEGATION = {
    Rel.LT: Rel.GE,
    Rel.LE: Rel.GT,
    Rel.EQ: Rel.NE,
    Rel.GE: Rel.LT,
    Rel.GT: Rel.LE,
    Rel.NE: Rel.EQ,
}


@dataclass(frozen=True, slots=True)
class RelationalAssertion:
    """``lhs rel alpha * rhs + beta``, or ``lhs rel beta`` when ``rhs`` is ``None``.

    The form is division-free: ``A >= alpha * B`` is never rewritten as
    ``A / B >= alpha``, so it stays defined at ``B = 0`` and carries no sign
    assumption on ``B``.

    Dimensions are checked on construction: ``alpha`` must carry
    ``dim(lhs) / dim(rhs)`` and a non-zero ``beta`` must carry ``dim(lhs)``.
    """

    lhs: Quantity
    rel: Rel
    alpha: Magnitude
    rhs: Quantity | None
    beta: Magnitude

    def __init__(
        self,
        lhs: Quantity,
        rel: Rel | str,
        alpha: Magnitude | Number = 0,
        rhs: Quantity | None = None,
        beta: Magnitude | Number = 0,
    ) -> None:
        _require(lhs, Quantity, "lhs")
        if rhs is not None:
            _require(rhs, Quantity, "rhs")
        alpha_m = alpha if isinstance(alpha, Magnitude) else Magnitude(alpha)
        if isinstance(beta, Magnitude):
            beta_m = beta
        else:
            # A bare zero offset has every dimension; a bare non-zero one has none.
            beta_f = as_fraction(beta)
            beta_m = Magnitude(beta_f, lhs.dimension if beta_f == 0 else DIMENSIONLESS)
        if rhs is None:
            if alpha_m.value != 0:
                raise ValueError("alpha needs a right-hand quantity")
            alpha_m = Magnitude(0, lhs.dimension)
        elif alpha_m.dimension * rhs.dimension != lhs.dimension:
            raise DimensionError(
                f"{lhs.name} [{lhs.dimension}] cannot be related to "
                f"alpha [{alpha_m.dimension}] * {rhs.name} [{rhs.dimension}]"
            )
        if beta_m.value != 0 and beta_m.dimension != lhs.dimension:
            raise DimensionError(
                f"offset [{beta_m.dimension}] cannot be added to {lhs.name} [{lhs.dimension}]"
            )
        object.__setattr__(self, "lhs", lhs)
        object.__setattr__(self, "rel", _rel(rel))
        object.__setattr__(self, "alpha", alpha_m)
        object.__setattr__(self, "rhs", rhs)
        object.__setattr__(self, "beta", Magnitude(beta_m.value, lhs.dimension))

    def quantities(self) -> tuple[Quantity, ...]:
        return (self.lhs,) if self.rhs is None else (self.lhs, self.rhs)

    def negated(self) -> "RelationalAssertion":
        return RelationalAssertion(self.lhs, _REL_NEGATION[self.rel], self.alpha, self.rhs, self.beta)

    def holds(self, assignment: Mapping[str, Fraction]) -> bool:
        """Evaluate at a rational point, using multiplication and addition only."""
        right = self.beta.value
        if self.rhs is not None:
            right = right + self.alpha.value * assignment[self.rhs.name]
        return _REL_TEST[self.rel](assignment[self.lhs.name], right)


# A linear constraint  sum(coeffs[v] * v)  (<= | < | ==)  const.
_LinCon = tuple[tuple[tuple[str, Fraction], ...], str, Fraction]


def _lincon(coeffs: Mapping[str, Fraction], kind: str, const: Fraction) -> _LinCon:
    return (tuple(sorted((v, c) for v, c in coeffs.items() if c != 0)), kind, const)


def _assertion_branches(assertion: RelationalAssertion) -> list[list[_LinCon]]:
    """The assertion as a disjunction of conjunctions of linear constraints."""
    coeffs: dict[str, Fraction] = {assertion.lhs.name: Fraction(1)}
    if assertion.rhs is not None:
        coeffs[assertion.rhs.name] = coeffs.get(assertion.rhs.name, Fraction(0)) - assertion.alpha.value
    const = assertion.beta.value
    negated = {v: -c for v, c in coeffs.items()}
    rel = assertion.rel
    if rel is Rel.LE:
        return [[_lincon(coeffs, "<=", const)]]
    if rel is Rel.LT:
        return [[_lincon(coeffs, "<", const)]]
    if rel is Rel.EQ:
        return [[_lincon(coeffs, "==", const)]]
    if rel is Rel.GE:
        return [[_lincon(negated, "<=", -const)]]
    if rel is Rel.GT:
        return [[_lincon(negated, "<", -const)]]
    return [[_lincon(coeffs, "<", const)], [_lincon(negated, "<", -const)]]


def _observation_branches(name: str, obs: Observation) -> list[list[_LinCon]]:
    if isinstance(obs, Unknown):
        return [[]]
    if isinstance(obs, Contradiction):
        return []
    domain, content = _decompose(obs)
    if domain not in ("number", "any-ordered", "empty"):
        raise TypeError(f"relational assertions need numeric observations; {name} is {domain}")
    branches: list[list[_LinCon]] = []
    one = Fraction(1)
    for lo, lo_closed, hi, hi_closed in content:  # type: ignore[union-attr]
        if lo is not None and hi is not None and lo == hi:
            branches.append([_lincon({name: one}, "==", lo)])
            continue
        cons: list[_LinCon] = []
        if lo is not None:
            cons.append(_lincon({name: -one}, "<=" if lo_closed else "<", -lo))
        if hi is not None:
            cons.append(_lincon({name: one}, "<=" if hi_closed else "<", hi))
        branches.append(cons)
    return branches


def _substitute(con: _LinCon, var: str, expr: Mapping[str, Fraction], expr_const: Fraction) -> _LinCon:
    """Replace ``var`` by ``sum(expr) + expr_const`` in ``con``."""
    coeffs = dict(con[0])
    c = coeffs.pop(var, None)
    if c is None:
        return con
    for v, e in expr.items():
        coeffs[v] = coeffs.get(v, Fraction(0)) + c * e
    return _lincon(coeffs, con[1], con[2] - c * expr_const)


def _feasible_point(constraints: list[_LinCon], variables: Sequence[str]) -> dict[str, Fraction] | None:
    """A rational point satisfying every constraint, or ``None`` if there is none.

    Equalities are removed by substitution and inequalities by Fourier-Motzkin
    elimination.  Back-substitution picks the midpoint of each variable's
    feasible range, so the point is in the relative interior of the region.
    """
    cons = list(dict.fromkeys(constraints))
    definitions: list[tuple[str, dict[str, Fraction], Fraction]] = []
    while True:
        equality = next((c for c in cons if c[1] == "==" and c[0]), None)
        if equality is None:
            break
        var, coeff = equality[0][0]
        expr = {v: -c / coeff for v, c in equality[0][1:]}
        expr_const = equality[2] / coeff
        definitions.append((var, expr, expr_const))
        cons = list(
            dict.fromkeys(_substitute(c, var, expr, expr_const) for c in cons if c is not equality)
        )
    defined = {var for var, _, _ in definitions}
    eliminated: list[tuple[str, list[_LinCon], list[_LinCon]]] = []
    for var in sorted(v for v in variables if v not in defined):
        lower = [c for c in cons if dict(c[0]).get(var, 0) < 0]
        upper = [c for c in cons if dict(c[0]).get(var, 0) > 0]
        rest = [c for c in cons if dict(c[0]).get(var, 0) == 0]
        eliminated.append((var, lower, upper))
        for lo_con in lower:
            lo_coeffs, lo_scale = dict(lo_con[0]), -dict(lo_con[0])[var]
            for up_con in upper:
                up_coeffs, up_scale = dict(up_con[0]), dict(up_con[0])[var]
                combined: dict[str, Fraction] = {}
                for v, c in lo_coeffs.items():
                    combined[v] = combined.get(v, Fraction(0)) + c / lo_scale
                for v, c in up_coeffs.items():
                    combined[v] = combined.get(v, Fraction(0)) + c / up_scale
                kind = "<" if "<" in (lo_con[1], up_con[1]) else "<="
                rest.append(_lincon(combined, kind, lo_con[2] / lo_scale + up_con[2] / up_scale))
        cons = list(dict.fromkeys(rest))
    for coeffs, kind, const in cons:
        assert not coeffs
        if kind == "==" and const != 0:
            return None
        if kind == "<=" and const < 0:
            return None
        if kind == "<" and const <= 0:
            return None
    point: dict[str, Fraction] = {}
    for var, lower, upper in reversed(eliminated):

        def bound(con: _LinCon) -> Fraction:
            coeffs = dict(con[0])
            own = coeffs.pop(var)
            return (con[2] - sum(c * point[v] for v, c in coeffs.items())) / own

        lo = max((bound(c) for c in lower), default=None)
        hi = min((bound(c) for c in upper), default=None)
        if lo is None and hi is None:
            point[var] = Fraction(0)
        elif lo is None:
            point[var] = hi - 1
        elif hi is None:
            point[var] = lo + 1
        else:
            point[var] = (lo + hi) / 2
    for var, expr, expr_const in reversed(definitions):
        point[var] = expr_const + sum(c * point[v] for v, c in expr.items())
    for var in variables:
        point.setdefault(var, Fraction(0))
    return point


@dataclass(frozen=True, slots=True)
class RelationalFacts:
    """The factual record over numeric quantities: observations and relational assertions.

    Nothing is assumed beyond what is stated; in particular no quantity is
    taken to be positive or non-negative because of its dimension.
    """

    observations: tuple[tuple[Quantity, Observation], ...] = ()
    assertions: tuple[RelationalAssertion, ...] = ()

    def observe(self, quantity: Quantity, measurement: Measurement) -> "RelationalFacts":
        """Accumulate a stated value, range or set for ``quantity``.

        Raises ``DimensionError`` unless the measurement is in the quantity's
        dimension: a percentage is not a value of a dollar amount.
        """
        _require(quantity, Quantity, "quantity")
        _require(measurement, Measurement, "measurement")
        if measurement.dimension != quantity.dimension:
            raise DimensionError(
                f"a [{measurement.dimension}] measurement cannot be bound to "
                f"{quantity.name} [{quantity.dimension}]"
            )
        current = dict(self.observations)
        for known in current:
            if known.name == quantity.name and known != quantity:
                raise DimensionError(f"{quantity.name} is already declared as [{known.dimension}]")
        merged = intersect_observations(current.get(quantity, UNKNOWN), measurement.observation)
        current[quantity] = merged
        return RelationalFacts(tuple(current.items()), self.assertions)

    def relate(self, assertion: RelationalAssertion) -> "RelationalFacts":
        _require(assertion, RelationalAssertion, "assertion")
        return RelationalFacts(self.observations, self.assertions + (assertion,))

    def quantities(self) -> tuple[Quantity, ...]:
        seen: dict[str, Quantity] = {}
        candidates = [q for q, _ in self.observations]
        candidates += [q for a in self.assertions for q in a.quantities()]
        for q in candidates:
            if seen.setdefault(q.name, q) != q:
                raise DimensionError(f"{q.name} is used with two dimensions")
        return tuple(seen.values())

    def witness(self, *extra: RelationalAssertion) -> dict[str, Fraction] | None:
        """A rational assignment satisfying the record and ``extra``, or ``None``."""
        quantities = RelationalFacts(self.observations, self.assertions + tuple(extra)).quantities()
        names = [q.name for q in quantities]
        alternatives: list[list[list[_LinCon]]] = []
        for q, obs in self.observations:
            alternatives.append(_observation_branches(q.name, obs))
        for a in self.assertions + tuple(extra):
            alternatives.append(_assertion_branches(a))
        for choice in itertools.product(*alternatives):
            point = _feasible_point([c for cons in choice for c in cons], names)
            if point is not None:
                return point
        return None


@dataclass(frozen=True, slots=True)
class RelationalDecision:
    """Verdict on a query with the rational points that establish it.

    ``top``: the record entails the query (``witness_yes`` satisfies both).
    ``bot``: the record entails its negation.  ``U``: both are admissible and
    both witnesses are given.  ``K``: the record itself is unsatisfiable.
    """

    verdict: V5
    witness_yes: Mapping[str, Fraction] | None
    witness_no: Mapping[str, Fraction] | None

    @property
    def label(self) -> RootLabel:
        return observe_root(self.verdict)


def decide(facts: RelationalFacts, query: RelationalAssertion) -> RelationalDecision:
    """Decide ``query`` over every rational assignment the record admits."""
    _require(facts, RelationalFacts, "facts")
    _require(query, RelationalAssertion, "query")
    yes = facts.witness(query)
    no = facts.witness(query.negated())
    if yes is not None and no is not None:
        verdict = V5.U
    elif yes is not None:
        verdict = V5.top
    elif no is not None:
        verdict = V5.bot
    else:
        verdict = V5.K
    return RelationalDecision(verdict, yes, no)
