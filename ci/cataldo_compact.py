"""Enclose the two finite EndpointTest inputs from CataldoCompact with rational intervals."""

from fractions import Fraction as F
from math import isqrt

SCALE = 2**192
COUNT = 120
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


def negate(x: Box) -> Box:
    return -x[1], -x[0]


def column(c: F, far: bool) -> tuple[Box, Box]:
    if far:
        rad = 6 + (c - 4) ** 2 / 64
        k = isqrt((rad * SCALE**2) // 1)
        s = F(1, 2) + F(k, SCALE), F(1, 2) + F(k + 1, SCALE)
        a, b, d, r = (6 * c + 43) / 96, F(5, 16), (78 * c + 587) / 288, F(-1, 3)
    else:
        s = F(-1, 4), F(-1, 4)
        a, b, d, r = -(9 * c * c - 64 * c + 3872) / 288, (c * c - 8 * c + 384) / 64, (13 * c + 164) / 36, F(1, 4)
    p = [a + b * (j + 1) + (d + F(397, 144) * (j + 1)) * r**j for j in range(COUNT)]
    coeff = [(F(1), F(1))]
    for n in range(1, COUNT):
        total = F(0), F(0)
        for j in range(1, n + 1):
            total = add(total, mul((p[j], p[j]), coeff[n - j]))
        lo, hi = (n * (n - 1 + 2 * z) for z in s)
        if lo <= 0 <= hi:
            raise ValueError("resonant denominator")
        coeff.append(mul(total, (1 / hi, 1 / lo)))
    bound = max(max(map(abs, coeff[j])) * F(3, 4) ** j for j in range(24))
    tail = bound * F(2, 3) ** COUNT

    def moment(order: int, error: F) -> Box:
        lo, hi = (sum(n**order * x[i] / 2**n for n, x in enumerate(coeff)) for i in range(2))
        return round_out(lo - error, hi + error)

    value = moment(0, 3 * tail)
    return value, add(mul(s, value), moment(1, (6 + 3 * COUNT) * tail))


def main() -> None:
    for c, sign, margin in ((LOW, -1, 4), (HIGH, 1, 5)):
        a, b = column(c, False)
        g, h = column(c, True)
        x, y = mul(a, h), mul(b, g)
        result = negate(add(x, y))
        if min(sign * z for z in result) <= F(margin, 10**13):
            raise ValueError(f"unresolved endpoint {c}: {result}")
        if min(sign * z for z in add(x, negate(y))) > 0 and sign == -1:
            raise ValueError("reversed derivative passes the lower endpoint")
        print(c, "scaled mismatch in", *result)


if __name__ == "__main__":
    main()
