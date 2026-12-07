"""Write the cases `tests/arithmetic.rs` holds `exact::num` and `exact::amount::Rounding` to.

Every expected value here comes from Python's own integers and `fractions.Fraction`, which share
no code with the crate, so a case that passes is two routes agreeing.

Usage: arithmetic.py OUT

One case a line, tokens separated by spaces, `=` before what is expected:

    diff A B = I            naturals A and B, the integer A − B
    add A B = C             naturals
    mul A B = C             naturals
    divrem A B = Q R        naturals, B not zero: A = Q·B + R and R < B
    ratio S N D = X         the sign S (+ or -), naturals N and D, D not zero: the rational ±N/D
    qadd X Y = Z            rationals
    qsub X Y = Z
    qmul X Y = Z
    qover X Y = Z           Y not zero
    qcmp X Y = C            C is one of < = >
    floor X = I P           the integer at or below X, and where X stands above it:
                            W on it, U under a half, H a half, O over a half
    round M G X = Z         X to a multiple of the positive rational G, by the mode M:
                            down, up, halfup, halfeven

A natural is hexadecimal. An integer is a natural, with `-` before it where it is negative. A
rational is an integer, `/`, and a natural that is not zero, in lowest terms.

The numbers are drawn at the sizes where the crate's representation changes (one word, two, and
several) and at the values on either side of each, with a fixed seed.
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction
from pathlib import Path

WORD = 1 << 64
EDGES = [0, 1, 2, WORD - 1, WORD, WORD + 1, (1 << 128) - 1, 1 << 128, (1 << 128) + 1, (1 << 192) - 1, 1 << 192]
BITS = [1, 7, 32, 63, 64, 65, 100, 127, 128, 129, 190, 256, 320]


def natural(rng: random.Random) -> int:
    if rng.random() < 0.25:
        return rng.choice(EDGES)
    return rng.getrandbits(rng.choice(BITS))


def positive(rng: random.Random) -> int:
    while True:
        value = natural(rng)
        if value:
            return value


def rational(rng: random.Random) -> Fraction:
    roll = rng.random()
    if roll < 0.08:
        return Fraction(0)
    sign = -1 if rng.random() < 0.5 else 1
    if roll < 0.2:
        # A whole number, and a half past one: where rounding's cases meet.
        whole = rng.getrandbits(rng.choice([1, 3, 64, 70]))
        return sign * (Fraction(whole) + rng.choice([Fraction(0), Fraction(1, 2)]))
    return Fraction(sign * natural(rng), positive(rng))


def nat(value: int) -> str:
    return format(value, "x")


def integer(value: int) -> str:
    return ("-" if value < 0 else "") + format(abs(value), "x")


def rat(value: Fraction) -> str:
    return f"{integer(value.numerator)}/{nat(value.denominator)}"


def part(value: Fraction) -> str:
    above = value - math.floor(value)
    if above == 0:
        return "W"
    if above < Fraction(1, 2):
        return "U"
    if above == Fraction(1, 2):
        return "H"
    return "O"


def steps(mode: str, value: Fraction) -> int:
    if mode == "down":
        return math.floor(value)
    if mode == "up":
        return math.ceil(value)
    if mode == "halfup":
        return math.floor(value + Fraction(1, 2))
    if mode == "halfeven":
        # Python rounds a Fraction's half to the even integer.
        return round(value)
    raise ValueError(mode)


def cases(rng: random.Random):
    for _ in range(80):
        a, b = natural(rng), natural(rng)
        yield f"diff {nat(a)} {nat(b)} = {integer(a - b)}"
    # Differences that borrow across every limb, and that are nothing.
    for a, b in [(1 << 192, 1), (1, 1 << 192), (1 << 128, (1 << 128) - 1), (WORD, WORD), ((1 << 256) - 1, (1 << 256) - 1), (0, 0), (0, 1 << 130)]:
        yield f"diff {nat(a)} {nat(b)} = {integer(a - b)}"
    for _ in range(40):
        a, b = natural(rng), natural(rng)
        yield f"add {nat(a)} {nat(b)} = {nat(a + b)}"
    for _ in range(40):
        a, b = natural(rng), natural(rng)
        yield f"mul {nat(a)} {nat(b)} = {nat(a * b)}"
    for _ in range(90):
        a, b = natural(rng), positive(rng)
        yield f"divrem {nat(a)} {nat(b)} = {nat(a // b)} {nat(a % b)}"
    # A dividend that is the divisor a whole number of times, and one less than that.
    for _ in range(20):
        b, times = positive(rng), natural(rng)
        yield f"divrem {nat(b * times)} {nat(b)} = {nat(times)} 0"
        if b * times:
            a = b * times - 1
            yield f"divrem {nat(a)} {nat(b)} = {nat(a // b)} {nat(a % b)}"
    for _ in range(70):
        # A common factor on purpose: the reader must bring it to lowest terms.
        common = positive(rng)
        n, d = natural(rng) * common, positive(rng) * common
        sign = rng.choice("+-")
        value = Fraction(-n if sign == "-" else n, d)
        yield f"ratio {sign} {nat(n)} {nat(d)} = {rat(value)}"
    for a, b in [(1, 1), (WORD, WORD), (1, WORD), (WORD, 1), (6, 4), (4, 6), (1 << 200, 1 << 100), (3 * (1 << 130), 9 * (1 << 70))]:
        yield f"ratio + {nat(a)} {nat(b)} = {rat(Fraction(a, b))}"
    for name, apply in [("qadd", lambda x, y: x + y), ("qsub", lambda x, y: x - y), ("qmul", lambda x, y: x * y)]:
        for _ in range(50):
            x, y = rational(rng), rational(rng)
            yield f"{name} {rat(x)} {rat(y)} = {rat(apply(x, y))}"
    for _ in range(20):
        # A number and its negative, and a number and itself.
        x = rational(rng)
        yield f"qadd {rat(x)} {rat(-x)} = {rat(Fraction(0))}"
        yield f"qsub {rat(x)} {rat(x)} = {rat(Fraction(0))}"
    for _ in range(50):
        x, y = rational(rng), rational(rng)
        if y == 0:
            continue
        yield f"qover {rat(x)} {rat(y)} = {rat(x / y)}"
    for _ in range(60):
        x, y = rational(rng), rational(rng)
        if rng.random() < 0.2:
            y = x
        yield f"qcmp {rat(x)} {rat(y)} = {'<' if x < y else '>' if x > y else '='}"
    for _ in range(100):
        x = rational(rng)
        yield f"floor {rat(x)} = {integer(math.floor(x))} {part(x)}"
    for mode in ["down", "up", "halfup", "halfeven"]:
        for _ in range(50):
            quantum = Fraction(positive(rng), positive(rng)) if rng.random() < 0.5 else Fraction(1, rng.choice([1, 100, 10_000, 1_000_000]))
            x = rational(rng)
            if rng.random() < 0.3:
                # On a multiple, and a half step past one.
                x = quantum * (rng.getrandbits(8) - 128) + rng.choice([Fraction(0), quantum / 2])
            yield f"round {mode} {rat(quantum)} {rat(x)} = {rat(steps(mode, x / quantum) * quantum)}"


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    lines = list(cases(random.Random(20261207)))
    Path(sys.argv[1]).write_text("\n".join(lines) + "\n", encoding="ascii")
    print(f"{len(lines)} cases")


if __name__ == "__main__":
    main()
