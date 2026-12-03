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
from dataclasses import dataclass, field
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
    "CalendarDate",
    "Timestamp",
    "observation_witness",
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


@dataclass(frozen=True, slots=True, order=True)
class CalendarDate:
    """An exact Gregorian calendar date, represented by its integer ordinal.

    Python dates are accepted at ingestion.  Keeping the ordinal internally
    makes calendar arithmetic independent of the host date type's year limits.
    ``to_date`` returns a Python date when it is representable there.
    """

    ordinal: int

    def __init__(self, value: _dt.date | int) -> None:
        if isinstance(value, _dt.datetime):
            raise TypeError("a timestamp is not a calendar date")
        ordinal = value.toordinal() if isinstance(value, _dt.date) else value
        if type(ordinal) is not int:
            raise TypeError("a calendar date needs an integer ordinal")
        object.__setattr__(self, "ordinal", ordinal)

    def to_date(self) -> _dt.date:
        """Return a Python date without rounding or clipping its ordinal."""
        return _dt.date.fromordinal(self.ordinal)


@dataclass(frozen=True, slots=True)
class Timestamp:
    """An exact point on a dense time line, in rational seconds from the epoch.

    Aware datetimes are normalized to UTC; naive datetimes retain a separate
    domain.  Rational seconds can describe points between adjacent Python
    datetime values.  ``to_datetime`` never rounds such a point to another one.
    """

    seconds: Fraction
    aware: bool

    def __init__(self, value: _dt.datetime | Timestamp | Number, *, aware: bool | None = None) -> None:
        if aware is not None and type(aware) is not bool:
            raise TypeError("aware must be a bool")
        if isinstance(value, Timestamp):
            seconds, inferred = value.seconds, value.aware
        elif isinstance(value, _dt.datetime):
            offset = value.utcoffset()
            inferred = value.tzinfo is not None and offset is not None
            seconds = Fraction((value.toordinal() - _dt.date(1970, 1, 1).toordinal()) * 86400)
            seconds += value.hour * 3600 + value.minute * 60 + value.second
            seconds += Fraction(value.microsecond, 1_000_000)
            if inferred:
                seconds -= Fraction(offset.days * 86400 + offset.seconds)
                seconds -= Fraction(offset.microseconds, 1_000_000)
        else:
            seconds, inferred = as_fraction(value), False if aware is None else aware
        if aware is not None and aware != inferred:
            raise TypeError("timestamp awareness disagrees with its value")
        object.__setattr__(self, "seconds", seconds)
        object.__setattr__(self, "aware", inferred)

    def to_datetime(self) -> _dt.datetime:
        """Return a datetime only when the exact point is representable."""
        micros = self.seconds * 1_000_000
        if micros.denominator != 1:
            raise ValueError("timestamp lies between datetime's representable points")
        epoch = _dt.datetime(1970, 1, 1, tzinfo=_dt.timezone.utc if self.aware else None)
        return epoch + _dt.timedelta(microseconds=micros.numerator)

    def _other(self, other: object) -> Timestamp | None:
        if isinstance(other, _dt.datetime):
            other = Timestamp(other)
        if not isinstance(other, Timestamp):
            return None
        if self.aware != other.aware:
            raise TypeError("naive and aware timestamps have different domains")
        return other

    def __lt__(self, other: object) -> bool:
        point = self._other(other)
        return NotImplemented if point is None else self.seconds < point.seconds

    def __le__(self, other: object) -> bool:
        point = self._other(other)
        return NotImplemented if point is None else self.seconds <= point.seconds

    def __gt__(self, other: object) -> bool:
        point = self._other(other)
        return NotImplemented if point is None else self.seconds > point.seconds

    def __ge__(self, other: object) -> bool:
        point = self._other(other)
        return NotImplemented if point is None else self.seconds >= point.seconds


# Ordered domains have named coordinates; atoms retain their actual Python type
# as the domain, so equality between values in different types cannot merge them.
_Domain = Union[str, type]
_ORDERED_DOMAINS = frozenset({"number", "date", "datetime-naive", "datetime-aware", "any-ordered"})


def _domain(value: object) -> _Domain:
    if isinstance(value, Fraction):
        return "number"
    if isinstance(value, Timestamp):
        return "datetime-aware" if value.aware else "datetime-naive"
    if isinstance(value, CalendarDate):
        return "date"
    return type(value)


def _normalize_value(value: object) -> object:
    if isinstance(value, bool):
        return value
    if isinstance(value, (int, Fraction, Decimal, float)):
        return as_fraction(value)
    if isinstance(value, _dt.datetime):
        return Timestamp(value)
    if isinstance(value, _dt.date):
        return CalendarDate(value)
    hash(value)
    return value


def _join_domains(domains: Sequence[_Domain]) -> _Domain:
    concrete = {d for d in domains if d not in ("any-ordered", "empty")}
    if len(concrete) > 1:
        raise TypeError(f"observations from different domains: {sorted(map(str, concrete))}")
    if concrete:
        domain = next(iter(concrete))
        if isinstance(domain, type) and "any-ordered" in domains:
            raise TypeError("an interval cannot be combined with atoms")
        return domain
    return "any-ordered" if "any-ordered" in domains else "empty"


@dataclass(frozen=True, slots=True)
class Scalar:
    value: object
    domain: _Domain

    def __init__(self, value: object) -> None:
        normalized = _normalize_value(value)
        object.__setattr__(self, "value", normalized)
        object.__setattr__(self, "domain", _domain(normalized))


@dataclass(frozen=True, slots=True)
class Interval:
    """Interval over an ordered domain; ``None`` is an infinite endpoint.

    A fully unbounded interval still states an ordered domain; it is not
    ``UNKNOWN``.  ``domain`` can specify that domain when neither endpoint does.
    """

    lo: object
    hi: object
    lo_closed: bool
    hi_closed: bool
    domain: _Domain

    def __init__(
        self, lo: object, hi: object, lo_closed: bool = True, hi_closed: bool = True,
        *, domain: str | None = None,
    ) -> None:
        _require(lo_closed, bool, "lo_closed")
        _require(hi_closed, bool, "hi_closed")
        lo_n = None if lo is None else _normalize_value(lo)
        hi_n = None if hi is None else _normalize_value(hi)
        endpoint_domains = [_domain(v) for v in (lo_n, hi_n) if v is not None]
        if any(d not in _ORDERED_DOMAINS for d in endpoint_domains):
            raise TypeError("intervals need an ordered domain (exact numbers or dates)")
        if domain is not None and domain not in _ORDERED_DOMAINS:
            raise TypeError(f"invalid ordered interval domain: {domain!r}")
        resolved = _join_domains(endpoint_domains + ([domain] if domain is not None else []))
        if resolved == "empty":
            resolved = "any-ordered"
        object.__setattr__(self, "lo", lo_n)
        object.__setattr__(self, "hi", hi_n)
        object.__setattr__(self, "lo_closed", lo_closed and lo_n is not None)
        object.__setattr__(self, "hi_closed", hi_closed and hi_n is not None)
        object.__setattr__(self, "domain", resolved)


@dataclass(frozen=True, slots=True)
class FiniteSet:
    values: frozenset
    domain: _Domain

    def __init__(self, values: Iterable[object]) -> None:
        normalized = [_normalize_value(v) for v in values]
        # Validate before constructing a frozenset: Python equality can identify
        # values from different domains before their types can be recovered.
        domain = _join_domains([_domain(v) for v in normalized])
        object.__setattr__(self, "values", frozenset(normalized))
        object.__setattr__(self, "domain", domain)


@dataclass(frozen=True, slots=True)
class Family:
    """A finite union of observations over one ordered domain.

    Use ``family(...)`` to build one: it expands the members into sorted,
    disjoint, merged pieces, so equal sets have equal representations.
    Direct construction also validates and normalizes its pieces.
    """

    pieces: tuple[Union[Scalar, Interval], ...]
    domain: _Domain

    def __init__(self, pieces: Iterable[Scalar | Interval], *, domain: str | None = None) -> None:
        members = tuple(pieces)
        if any(not isinstance(p, (Scalar, Interval)) for p in members):
            raise TypeError("Family pieces must be scalars or intervals")
        parts = [_decompose(p) for p in members]
        domains = [d for d, _ in parts]
        if domain is not None:
            if domain not in _ORDERED_DOMAINS:
                raise TypeError(f"invalid ordered family domain: {domain!r}")
            domains.append(domain)
        resolved = _join_domains(domains)
        if isinstance(resolved, type):
            raise TypeError("a Family is a union over an ordered domain")
        merged = _merge([p for _, content in parts for p in content], resolved)
        object.__setattr__(self, "pieces", tuple(_piece_observation(p, resolved) for p in merged))
        object.__setattr__(self, "domain", resolved)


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
    return lo is None or hi is None or lo < hi or (lo == hi and lo_closed and hi_closed)


def _normalize_piece(piece: _Piece, domain: _Domain) -> _Piece | None:
    lo, lo_closed, hi, hi_closed = piece
    if domain == "date":
        if lo is not None and not lo_closed:
            lo, lo_closed = CalendarDate(lo.ordinal + 1), True
        if hi is not None and not hi_closed:
            hi, hi_closed = CalendarDate(hi.ordinal - 1), True
    normalized = (lo, lo_closed, hi, hi_closed)
    return normalized if _piece_nonempty(normalized) else None


def _touches(left: _Piece, right: _Piece, domain: _Domain) -> bool:
    """``right`` starts no later than where ``left`` ends, with no gap between them."""
    hi, hi_closed = left[2], left[3]
    lo, lo_closed = right[0], right[1]
    if hi is None or lo is None:
        return True
    if lo < hi or (lo == hi and (lo_closed or hi_closed)):
        return True
    return domain == "date" and lo.ordinal == hi.ordinal + 1


def _merge(pieces: list[_Piece], domain: _Domain) -> list[_Piece]:
    normalized = [p for raw in pieces if (p := _normalize_piece(raw, domain)) is not None]
    out: list[_Piece] = []
    for piece in sorted(normalized, key=_lower_key):
        if out and _touches(out[-1], piece, domain):
            last = out[-1]
            if _upper_key(piece) > _upper_key(last):
                out[-1] = (last[0], last[1], piece[2], piece[3])
        else:
            out.append(piece)
    return out


def _decompose(obs: Observation) -> tuple[_Domain, object]:
    """Return ``(domain, content)``: sorted disjoint pieces, or a frozenset of atoms."""
    if isinstance(obs, Scalar):
        if isinstance(obs.domain, type):
            return obs.domain, frozenset({obs.value})
        return obs.domain, [(obs.value, True, obs.value, True)]
    if isinstance(obs, Interval):
        return obs.domain, _merge([(obs.lo, obs.lo_closed, obs.hi, obs.hi_closed)], obs.domain)
    if isinstance(obs, FiniteSet):
        if isinstance(obs.domain, type):
            return obs.domain, obs.values
        return obs.domain, _merge([(v, True, v, True) for v in obs.values], obs.domain)
    if isinstance(obs, Family):
        pieces = [piece for member in obs.pieces for piece in _decompose(member)[1]]
        return obs.domain, pieces
    raise TypeError(f"not an observation: {obs!r}")


def _piece_observation(piece: _Piece, domain: _Domain) -> Scalar | Interval:
    lo, lo_closed, hi, hi_closed = piece
    if lo is not None and lo == hi:
        return Scalar(lo)
    return Interval(lo, hi, lo_closed, hi_closed, domain=domain)


def _from_pieces(pieces: list[_Piece], domain: _Domain) -> Observation:
    pieces = _merge(pieces, domain)
    if not pieces:
        return K_FACT
    points = [p[0] is not None and p[0] == p[2] for p in pieces]
    if all(points):
        return Scalar(pieces[0][0]) if len(pieces) == 1 else FiniteSet(p[0] for p in pieces)
    if len(pieces) == 1:
        return _piece_observation(pieces[0], domain)
    return Family((_piece_observation(p, domain) for p in pieces), domain=domain)


def _from_atoms(atoms: frozenset) -> Observation:
    if not atoms:
        return K_FACT
    return Scalar(next(iter(atoms))) if len(atoms) == 1 else FiniteSet(atoms)


def _canonical(obs: Observation) -> Observation:
    if isinstance(obs, (Unknown, Contradiction)):
        return obs
    domain, content = _decompose(obs)
    if isinstance(domain, type):
        return _from_atoms(content)
    return _from_pieces(content, domain)


def family(*members: Observation) -> Observation:
    """The union of ``members`` in canonical form."""
    if any(not isinstance(m, (Unknown, Contradiction, Scalar, Interval, FiniteSet, Family)) for m in members):
        raise TypeError("family members must be observations")
    if any(isinstance(m, Unknown) for m in members):
        return UNKNOWN
    parts = [_decompose(m) for m in members if not isinstance(m, Contradiction)]
    domain = _join_domains([d for d, _ in parts])
    if isinstance(domain, type):
        return _from_atoms(frozenset().union(*(content for _, content in parts)))
    return _from_pieces([p for _, content in parts for p in content], domain)


def _intersect_two(a: Observation, b: Observation) -> Observation:
    kinds = (Unknown, Contradiction, Scalar, Interval, FiniteSet, Family)
    if not isinstance(a, kinds) or not isinstance(b, kinds):
        raise TypeError("intersection arguments must be observations")
    if isinstance(a, Contradiction) or isinstance(b, Contradiction):
        return K_FACT
    if isinstance(a, Unknown):
        return _canonical(b)
    if isinstance(b, Unknown):
        return _canonical(a)
    domain_a, content_a = _decompose(a)
    domain_b, content_b = _decompose(b)
    domain = _join_domains([domain_a, domain_b])
    if isinstance(domain, type):
        return _from_atoms(frozenset(content_a) & frozenset(content_b))
    out: list[_Piece] = []
    i = j = 0
    while i < len(content_a) and j < len(content_b):
        pa, pb = content_a[i], content_b[j]
        lower = pa if _lower_key(pa) >= _lower_key(pb) else pb
        upper = pa if _upper_key(pa) <= _upper_key(pb) else pb
        candidate = _normalize_piece((lower[0], lower[1], upper[2], upper[3]), domain)
        if candidate is not None:
            out.append(candidate)
        if _upper_key(pa) <= _upper_key(pb):
            i += 1
        else:
            j += 1
    return _from_pieces(out, domain)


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
    """Whether ``value`` is among the values ``obs`` leaves possible.

    Values from another domain are not members, even when Python compares
    their underlying representations equal.
    """
    if isinstance(obs, Unknown):
        return True
    if isinstance(obs, Contradiction):
        return False
    v = _normalize_value(value)
    domain, content = _decompose(obs)
    actual = _domain(v)
    if domain == "any-ordered":
        if actual not in _ORDERED_DOMAINS:
            return False
    elif domain != actual:
        return False
    if isinstance(domain, type):
        return v in content
    for lo, lo_closed, hi, hi_closed in content:
        above = lo is None or lo < v or (lo == v and lo_closed)
        below = hi is None or v < hi or (hi == v and hi_closed)
        if above and below:
            return True
    return False


def observation_witness(obs: Observation) -> object:
    """Return an exact member, raising ``FactualContradiction`` for the empty set.

    Dense timestamp witnesses use ``Timestamp`` and may be finer than a host
    datetime tick.  This operation never rounds a witness onto an open endpoint.
    """
    canonical = _canonical(obs)
    if isinstance(canonical, Contradiction):
        raise FactualContradiction("the observation has no value")
    if isinstance(canonical, Unknown):
        return Fraction(0)
    if isinstance(canonical, Scalar):
        return canonical.value
    domain, content = _decompose(canonical)
    if isinstance(domain, type):
        return min(content, key=repr)
    lo, lo_closed, hi, hi_closed = content[0]
    if lo is not None and lo_closed:
        return lo
    if hi is not None and hi_closed:
        return hi
    if domain == "date":
        # Calendar intervals were normalized to closed, integer day endpoints.
        return CalendarDate(0)
    if domain in ("datetime-naive", "datetime-aware"):
        low = None if lo is None else lo.seconds
        high = None if hi is None else hi.seconds
        point = Fraction(0) if low is None and high is None else (
            high - 1 if low is None else low + 1 if high is None else (low + high) / 2
        )
        return Timestamp(point, aware=domain == "datetime-aware")
    return Fraction(0) if lo is None and hi is None else (
        hi - 1 if lo is None else lo + 1 if hi is None else (lo + hi) / 2
    )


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
class _FactComponent:
    names: tuple[str, ...]
    alternatives: tuple[tuple[tuple[_LinCon, ...], ...], ...]


def _solve_component(component: _FactComponent) -> tuple[tuple[str, Fraction], ...] | None:
    """Solve one connected conjunction of disjunctions, without unrelated choices."""
    for choice in itertools.product(*component.alternatives):
        point = _feasible_point([con for branch in choice for con in branch], component.names)
        if point is not None:
            return tuple(sorted(point.items()))
    return None


@dataclass(frozen=True, slots=True)
class RelationalFacts:
    """The factual record over numeric quantities: observations and relational assertions.

    Nothing is assumed beyond what is stated; in particular no quantity is
    taken to be positive or non-negative because of its dimension.

    Immutable revisions share exact component solutions.  A change to one
    connected component does not resolve the independent components again.
    Cache keys contain the complete constraints, not an assertion of validity.
    """

    observations: tuple[tuple[Quantity, Observation], ...] = ()
    assertions: tuple[RelationalAssertion, ...] = ()
    _declared: tuple[Quantity, ...] = field(init=False, repr=False, compare=False)
    _components: tuple[_FactComponent, ...] | None = field(init=False, default=None, repr=False, compare=False)
    _witness_cache: dict[_FactComponent, tuple[tuple[str, Fraction], ...] | None] = field(
        init=False, default_factory=dict, repr=False, compare=False, hash=False
    )

    def __post_init__(self) -> None:
        declarations: dict[str, Quantity] = {}

        def declare(quantity: Quantity) -> None:
            _require(quantity, Quantity, "quantity")
            if declarations.setdefault(quantity.name, quantity) != quantity:
                raise DimensionError(f"{quantity.name} is used with two dimensions")

        observations: dict[Quantity, Observation] = {}
        for quantity, observation in self.observations:
            declare(quantity)
            # Validate the incoming assertion before contradiction absorption can
            # hide a malformed binding to the quantity's numeric domain.
            _observation_branches(quantity.name, observation)
            canonical = intersect_observations(observations.get(quantity, UNKNOWN), observation)
            observations[quantity] = canonical
        assertions = tuple(dict.fromkeys(self.assertions))
        for assertion in assertions:
            _require(assertion, RelationalAssertion, "assertion")
            for quantity in assertion.quantities():
                declare(quantity)
        object.__setattr__(self, "observations", tuple(sorted(observations.items(), key=lambda pair: pair[0].name)))
        object.__setattr__(self, "assertions", assertions)
        object.__setattr__(self, "_declared", tuple(declarations[name] for name in sorted(declarations)))

    def _revision(
        self, observations: tuple[tuple[Quantity, Observation], ...], assertions: tuple[RelationalAssertion, ...]
    ) -> RelationalFacts:
        revised = RelationalFacts(observations, assertions)
        object.__setattr__(revised, "_witness_cache", self._witness_cache)
        return revised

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
        for known in self._declared:
            if known.name == quantity.name and known != quantity:
                raise DimensionError(f"{quantity.name} is already declared as [{known.dimension}]")
        _observation_branches(quantity.name, measurement.observation)
        current = dict(self.observations)
        merged = intersect_observations(current.get(quantity, UNKNOWN), measurement.observation)
        if quantity in current and merged == current[quantity]:
            return self
        current[quantity] = merged
        return self._revision(tuple(current.items()), self.assertions)

    def relate(self, assertion: RelationalAssertion) -> "RelationalFacts":
        _require(assertion, RelationalAssertion, "assertion")
        if assertion in self.assertions:
            return self
        return self._revision(self.observations, self.assertions + (assertion,))

    def quantities(self) -> tuple[Quantity, ...]:
        return self._declared

    def _partition(self) -> tuple[_FactComponent, ...]:
        """Partition on the variables actually coupled by nonzero coefficients."""
        if self._components is not None:
            return self._components
        parents = {q.name: q.name for q in self._declared}

        def find(name: str) -> str:
            root = name
            while parents[root] != root:
                root = parents[root]
            while parents[name] != name:
                previous = parents[name]
                parents[name] = root
                name = previous
            return root

        def union(left: str, right: str) -> None:
            a, b = find(left), find(right)
            if a != b:
                parents[max(a, b)] = min(a, b)

        factors: list[tuple[tuple[str, ...], tuple[tuple[_LinCon, ...], ...]]] = []
        for quantity, observation in self.observations:
            branches = _observation_branches(quantity.name, observation)
            factors.append(((quantity.name,), tuple(tuple(branch) for branch in branches)))
        for assertion in self.assertions:
            branches = _assertion_branches(assertion)
            names = tuple(sorted({name for branch in branches for con in branch for name, _ in con[0]}))
            for name in names[1:]:
                union(names[0], name)
            factors.append((names, tuple(tuple(branch) for branch in branches)))
        variables: dict[str | None, list[str]] = {}
        alternatives: dict[str | None, list[tuple[tuple[_LinCon, ...], ...]]] = {}
        for name in parents:
            variables.setdefault(find(name), []).append(name)
        for names, branches in factors:
            root = find(names[0]) if names else None
            alternatives.setdefault(root, []).append(branches)
        roots = sorted(set(variables) | set(alternatives), key=lambda root: "" if root is None else root)
        components = tuple(
            _FactComponent(tuple(sorted(variables.get(root, ()))), tuple(alternatives.get(root, ())))
            for root in roots
        )
        object.__setattr__(self, "_components", components)
        return components

    def witness(self, *extra: RelationalAssertion) -> dict[str, Fraction] | None:
        """A rational assignment satisfying the record and ``extra``, or ``None``.

        Each connected component is solved independently.  Exact cached
        witnesses are reused across queries and compatible factual revisions;
        the returned dictionary is a copy so callers cannot alter that cache.
        """
        target = self if not extra else self._revision(self.observations, self.assertions + tuple(extra))
        point: dict[str, Fraction] = {}
        for component in target._partition():
            if component not in self._witness_cache:
                self._witness_cache[component] = _solve_component(component)
            cached = self._witness_cache[component]
            if cached is None:
                return None
            point.update(cached)
        return point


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
