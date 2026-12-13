"""Reproduce C-178 with recursive pair products and exact matrix ranks.

The sparse coordinates of vectors use basis indices. Each operator row
uses (input, output) keys. Elimination over the rationals preserves the
real rank of an integer matrix. Run with Python 3.10 or later.
"""

from fractions import Fraction
from functools import cache
from itertools import combinations


def add(*xs):
    out = {}
    for x in xs:
        for k, v in x.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def neg(x):
    return {k: -v for k, v in x.items()}


def star(x):
    return {k: -v if k else v for k, v in x.items()}


def mul(n, u, v):
    """Multiply (a,b) by (c,d) as (ac - star(d)b, da + b star(c))."""
    if not u or not v:
        return {}
    if n == 1:
        return {0: u[0] * v[0]}
    m = n // 2

    def split(x):
        return ({i: t for i, t in x.items() if i < m}, {i - m: t for i, t in x.items() if i >= m})

    a, b = split(u)
    c, d = split(v)
    low = add(mul(m, a, c), neg(mul(m, star(d), b)))
    high = add(mul(m, d, a), mul(m, b, star(c)))
    return low | {m + i: t for i, t in high.items()}


class Space(dict):
    """Store one normalized row per leading coordinate."""

    def push(self, row):
        while row:
            k = min(row)
            if k not in self:
                self[k] = {i: Fraction(v, row[k]) for i, v in row.items()}
                return
            row = add(row, {i: -v * row[k] for i, v in self[k].items()})


def check(n, expected):
    @cache
    def product(i, j):
        return mul(n, {i: 1}, {j: 1})

    def p(u, v):
        return add(*({k: a * b * t for k, t in product(i, j).items()} for i, a in u.items() for j, b in v.items()))

    def assoc(u, v, w):
        return add(p(p(u, v), w), neg(p(u, p(v, w))))

    def matrix(fn):
        return {(i, j): t for i, x in enumerate(basis) for j, t in fn(x).items()}

    basis = [{i: 1} for i in range(n)]
    spaces = [Space() for _ in range(7)]
    forward, reverse, full, alt, sym, skew, both = spaces
    for u in basis:
        if matrix(lambda x, u=u: assoc(x, u, u)):
            raise ValueError("basis diagonal")
    for u, v in combinations(basis, 2):
        a = matrix(lambda x, u=u, v=v: add(assoc(u, v, x), neg(assoc(v, u, x))))
        f = add(a, matrix(lambda x, u=u, v=v: assoc(x, u, v)))
        r = add(neg(a), matrix(lambda x, u=u, v=v: assoc(x, v, u)))
        if r != {(j, i): t for (i, j), t in f.items()}:
            raise ArithmeticError("transpose mismatch")
        s, h = add(f, r), add(f, neg(r))
        w = add(u, v)
        if s != matrix(lambda x, w=w: assoc(x, w, w)):
            raise ValueError("polarization")
        for space, col in zip(spaces, [f, r, f, a, s, h, s], strict=True):
            space.push(col)
        full.push(r)
        both.push(h)
    if len(full) != len(both) or len(sym) + len(skew) != len(full):
        raise ArithmeticError("direct sum mismatch")
    if len(alt) != len(skew) or len(forward) != len(reverse):
        raise ArithmeticError("orientation or skew rank mismatch")
    if (len(forward), len(sym), len(skew), len(full)) != expected:
        raise ArithmeticError(f"rank mismatch in dimension {n}")
    print(n, *map(len, spaces), len(sym) + len(skew) - len(full), flush=True)
    if n == 16:
        w = add(basis[1], basis[10])
        if assoc(basis[4], w, w) != {15: -2}:
            raise ArithmeticError("diagonal witness mismatch")
        print("witness", assoc(basis[4], w, w), flush=True)


if __name__ == "__main__":
    control = Space()
    control.push({0: 2, 1: 3})
    control.push({0: 4, 1: 6})
    if len(control) != 1:
        raise ArithmeticError("dependent rows")
    control.push({0: 3, 1: 5})
    if len(control) != 2:
        raise ArithmeticError("independent rows")
    control.push({0: 5, 1: 8})
    if len(control) != 2:
        raise ArithmeticError("dependent sum after two reductions")
    print("n forward reverse full alt sym skew both overlap")
    # Regression values from an independent integer elimination grouped by XOR shift.
    for size, ranks in {
        4: (0, 0, 0, 0),
        8: (21, 0, 21, 21),
        16: (91, 21, 77, 98),
        32: (361, 126, 257, 383),
        64: (1415, 591, 877, 1468),
    }.items():
        check(size, ranks)
