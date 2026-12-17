"""Enclose the two finite EndpointTest inputs from CataldoCompact with rational intervals."""

from fractions import Fraction as F
from math import isqrt

SCALE = 2**192
COUNT = 120
CHECK_COUNT = 24
LOW = F(5629881613719, 1717986918400)
HIGH = F(11259763227441, 3435973836800)
Box = tuple[F, F]


def round_out(lo: F, hi: F) -> Box:
    if lo > hi:
        raise ValueError("inverted interval")
    return F((lo * SCALE) // 1, SCALE), F(-((-hi * SCALE) // 1), SCALE)


def add(x: Box, y: Box) -> Box:
    return x[0] + y[0], x[1] + y[1]


def mul(x: Box, y: Box) -> Box:
    products = [a * b for a in x for b in y]
    return round_out(min(products), max(products))


def scale(z: F, x: Box) -> Box:
    return mul((z, z), x)


def negate(x: Box) -> Box:
    return -x[1], -x[0]


def widen(x: Box, error: F) -> Box:
    return round_out(x[0] - error, x[1] + error)


def overlaps(x: Box, y: Box) -> bool:
    return x[0] <= y[1] and y[0] <= x[1]


def parameters(c: F, far: bool) -> tuple[Box, F, F, F, F]:
    if far:
        rad = 6 + (c - 4) ** 2 / 64
        k = isqrt((rad * SCALE**2) // 1)
        s = F(1, 2) + F(k, SCALE), F(1, 2) + F(k + 1, SCALE)
        return s, (6 * c + 43) / 96, F(5, 16), (78 * c + 587) / 288, F(-1, 3)
    s = F(-1, 4), F(-1, 4)
    return (
        s,
        -(9 * c * c - 64 * c + 3872) / 288,
        (c * c - 8 * c + 384) / 64,
        (13 * c + 164) / 36,
        F(1, 4),
    )


def inverse_denominator(s: Box, n: int) -> Box:
    lo, hi = (n * (n - 1 + 2 * z) for z in s)
    if lo <= 0 <= hi:
        raise ValueError("resonant denominator")
    return 1 / hi, 1 / lo


def advance(z: F, hist: tuple[Box, Box], last: Box) -> tuple[Box, Box]:
    g, h = hist
    return scale(z, add(last, g)), scale(z, add(add(scale(F(2), last), g), h))


def direct_coefficients(s: Box, a: F, b: F, d: F, r: F, count: int) -> list[Box]:
    p = [a + b * (j + 1) + (d + F(397, 144) * (j + 1)) * r**j for j in range(count)]
    coeff: list[Box] = [(F(1), F(1))]
    for n in range(1, count):
        total = F(0), F(0)
        for j in range(1, n + 1):
            total = add(total, scale(p[j], coeff[n - j]))
        coeff.append(mul(total, inverse_denominator(s, n)))
    return coeff


def column(c: F, far: bool) -> tuple[Box, Box]:
    if not 24 <= CHECK_COUNT <= COUNT:
        raise ValueError("majorant requires the first 24 coefficients")
    s, a, b, d, r = parameters(c, far)
    last = value = F(1), F(1)
    prefix: list[Box] = [last]
    moment = F(0), F(0)
    bound = F(1)
    zero = F(0), F(0)
    first = second = (zero, zero)
    for n in range(1, COUNT):
        first = advance(F(1), first, last)
        second = advance(r, second, last)
        total = add(
            add(scale(a, first[0]), scale(b, first[1])),
            add(scale(d, second[0]), scale(F(397, 144), second[1])),
        )
        last = mul(total, inverse_denominator(s, n))
        if n < CHECK_COUNT:
            prefix.append(last)
            bound = max(bound, max(map(abs, last)) * F(3, 4) ** n)
        value = add(value, scale(F(1, 2**n), last))
        moment = add(moment, scale(F(n, 2**n), last))
    direct = direct_coefficients(s, a, b, d, r, CHECK_COUNT)
    for n, (fast, slow) in enumerate(zip(prefix, direct, strict=True)):
        if not overlaps(fast, slow):
            raise ValueError(f"coefficient {n} mismatch: {fast} vs {slow}")
    tail = bound * F(2, 3) ** COUNT
    value = widen(value, 3 * tail)
    return value, add(mul(s, value), widen(moment, (6 + 3 * COUNT) * tail))


def main() -> None:
    for c, sign, margin in ((LOW, -1, 4), (HIGH, 1, 5)):
        a, b = column(c, False)
        g, h = column(c, True)
        x, y = mul(a, h), mul(b, g)
        result = negate(add(x, y))
        if min(sign * z for z in result) <= F(margin, 10**13):
            raise ValueError(f"unresolved endpoint {c}: {result}")
        if sign == -1 and min(add(x, negate(y))) <= 0:
            raise ValueError("reversed derivative must give a positive lower mismatch")
        print(c, "scaled mismatch in", *result)


if __name__ == "__main__":
    main()
