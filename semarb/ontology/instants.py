"""Instants from the formats sources write them in.

An RFC 3339 timestamp has one grammar: a date, `T`, a time of day with an optional fraction of a
second, and `Z` or an offset from UTC. `rfc3339` reads it exactly, to the last digit it carries,
as a whole number of ticks of a clock that counts a stated number of ticks a second on UTC. A
timestamp outside the grammar, or finer than the clock's tick, is refused.
"""

from __future__ import annotations

import calendar
import datetime
from fractions import Fraction

from semarb.ontology.types import Instant, Name


def _digits(text: str, length: int | None, what: str) -> int:
    if not text.isascii() or not text.isdigit() or (length is not None and len(text) != length):
        raise ValueError(f"{what} {text!r} is outside RFC 3339")
    return int(text)


def rfc3339(text: str, clock: Name, per_second: int) -> Instant:
    """The instant an RFC 3339 timestamp names, on a clock of `per_second` ticks a second of UTC."""
    date, separator, rest = text.partition("T")
    if not separator:
        date, separator, rest = text.partition("t")
    if not separator:
        raise ValueError(f"{text!r} has no time of day")
    if rest.endswith(("Z", "z")):
        of_day, offset = rest[:-1], 0
    else:
        at = max(rest.rfind("+"), rest.rfind("-"))
        if at < 0:
            raise ValueError(f"{text!r} names no offset from UTC")
        of_day, zone = rest[:at], rest[at:]
        hours, colon, minutes = zone[1:].partition(":")
        if not colon:
            raise ValueError(f"offset {zone!r} is outside RFC 3339")
        hours, minutes = _digits(hours, 2, "offset hour"), _digits(minutes, 2, "offset minute")
        if hours > 23 or minutes > 59:
            raise ValueError(f"offset {zone!r} is outside RFC 3339")
        offset = (hours * 3600 + minutes * 60) * (1 if zone[0] == "+" else -1)
    whole, point, fraction = of_day.partition(".")
    if point and not fraction:
        raise ValueError(f"{text!r} has a decimal point and no fraction")
    of_date, of_time = date.split("-"), whole.split(":")
    if len(of_date) != 3 or len(of_time) != 3:
        raise ValueError(f"{text!r} is outside RFC 3339")
    (year, month, day), (hour, minute, second) = of_date, of_time
    y, mo, d = _digits(year, 4, "year"), _digits(month, 2, "month"), _digits(day, 2, "day")
    h, mi, s = _digits(hour, 2, "hour"), _digits(minute, 2, "minute"), _digits(second, 2, "second")
    datetime.date(y, mo, d)  # a date the calendar has
    if h > 23 or mi > 59 or s > 60:
        raise ValueError(f"time of day {whole!r} is outside RFC 3339")
    seconds = calendar.timegm((y, mo, d, h, mi, s, 0, 0, 0)) - offset
    part = Fraction(_digits(fraction, None, "fraction"), 10 ** len(fraction)) if fraction else Fraction(0)
    ticks = (seconds + part) * per_second
    if ticks.denominator != 1:
        raise ValueError(f"{text!r} is finer than a clock of {per_second} ticks a second")
    return Instant(clock, int(ticks))
