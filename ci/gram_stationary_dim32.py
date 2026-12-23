"""Check exact stationary points of the normalized Gram moment in dimension 32.

Claim. Each of 32, 40, 296/7, 488/11, 136/3, 48, 56, 304/5, 64 and 88 is a
stationary value of R, at the points listed in POINTS. The script says nothing
about other values. exists_stationary_ratio_five of
lean/GororobaMath/CayleyDickson/GramStationaryPathion.lean proves the claim at
these points, without the point of value 488/11 that has square roots of 2.

Definitions. R(x) = tr((L_x^T L_x)^2) / |x|^4 for left multiplication L_x of the
real Cayley-Dickson algebra of dimension 32 with (a, b)(c, d) = (ac - d* b,
da + b c*), the product of Tower.mk_mul_mk in lean/GororobaMath. With F the
numerator, a nonzero x is stationary for R exactly when |x|^2 grad F(x) = 4 F(x) x.

Arithmetic. A coordinate is a rational combination of square roots of squarefree
positive integers, held as a map from the integer to its Fraction. Square roots
of distinct squarefree integers are linearly independent over Q, so a value is
zero exactly when its map is empty. No float and no random draw enters.

Two products. The table route builds L_x from a bitwise sign rule and reads F and
grad F from the matrices. The doubling route multiplies by recursive halving and
uses that conjugation gives the adjoint. The routes share the coordinate
arithmetic alone; their 1024 products of basis units are compared.

Origin of the points for the values 296/7, 488/11 and 136/3. For pure p
and q, R((p, q)) is unchanged when (p, q) is rotated, and the automorphisms G2 of
the octonions act on the four octonion parts at once. Binary64 stationary points
were moved along these symmetries to few nonzero coordinates, and the squares of
the coordinates were read as fractions. That search is not part of the check.

    python3 -I -B -W error ci/gram_stationary_dim32.py --check
    python3 -I -B -W error ci/gram_stationary_dim32.py --self-test
"""

import argparse
from fractions import Fraction
from math import gcd

DIM = 32


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Surd:
    """A finite sum of c * sqrt(m) over squarefree positive m, with c a nonzero Fraction."""

    __slots__ = ("terms",)

    def __init__(self, terms=()):
        self.terms = {m: c for m, c in dict(terms).items() if c}

    def __bool__(self):
        return bool(self.terms)

    def __eq__(self, other):
        return self.terms == other.terms

    __hash__ = None

    def __neg__(self):
        return Surd({m: -c for m, c in self.terms.items()})

    def __add__(self, other):
        out = dict(self.terms)
        for m, c in other.terms.items():
            out[m] = out.get(m, 0) + c
        return Surd(out)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        out = {}
        for m, c in self.terms.items():
            for n, d in other.terms.items():
                g = gcd(m, n)
                key = m * n // (g * g)
                out[key] = out.get(key, 0) + c * d * g
        return Surd(out)

    def __str__(self):
        if not self.terms:
            return "0"
        return " + ".join(str(c) if m == 1 else f"{c}*sqrt({m})" for m, c in sorted(self.terms.items()))


ZERO = Surd()


def surd(coefficient, radicand=1):
    require(radicand > 0 and all(radicand % (p * p) for p in range(2, radicand + 1)), "squarefree radicand")
    return Surd({radicand: Fraction(coefficient)})


def total(values):
    out = ZERO
    for value in values:
        out = out + value
    return out


def dot(x, y):
    return total(a * b for a, b in zip(x, y, strict=True) if a and b)


def scale(c, x):
    return [c * a if a else ZERO for a in x]


def table_sign(p, q):
    """Sign of e_p e_q, read from the top bit down."""
    sign, half = 1, DIM // 2
    while half:
        p_high, q_high = p >= half, q >= half
        p, q = p % half, q % half
        if p_high and q_high:
            if q == 0:
                return -sign
            p, q = q, p
        elif q_high:
            p, q = q, p
        elif p_high and q:
            sign = -sign
        half //= 2
    return sign


SIGNS = [[table_sign(p, q) for q in range(DIM)] for p in range(DIM)]


def table_route(x):
    """F and grad F from the matrices L, L^T L and L L^T L; row r, column q of L is s(r^q, q) x[r^q]."""
    n = range(DIM)
    left = [[x[r ^ q] if SIGNS[r ^ q][q] > 0 else -x[r ^ q] for q in n] for r in n]
    columns = [[left[r][q] for r in n] for q in n]
    gram = [[dot(columns[p], columns[q]) for q in n] for p in n]
    moment = total(dot(row, row) for row in gram)
    cubic = [[dot(left[r], gram[q]) for q in n] for r in n]
    four = surd(4)
    gradient = [four * total(cubic[p ^ q][q] if SIGNS[p][q] > 0 else -cubic[p ^ q][q] for q in n) for p in n]
    return moment, gradient


def conjugate(a):
    return [a[0], *(-t for t in a[1:])]


def multiply(x, y):
    """(a, b)(c, d) = (ac - d* b, da + b c*) down to the coordinates."""
    if not any(x) or not any(y):
        return [ZERO] * len(x)
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    low = [s - t for s, t in zip(multiply(a, c), multiply(conjugate(d), b), strict=True)]
    high = [s + t for s, t in zip(multiply(d, a), multiply(b, conjugate(c)), strict=True)]
    return low + high


def unit(i):
    return [surd(1) if j == i else ZERO for j in range(DIM)]


def doubling_route(x, product=multiply):
    """F = sum |x* (x e)|^2 and grad_j F = 4 sum <x (x* (x e)), e_j e> over the basis e."""
    basis = [unit(i) for i in range(DIM)]
    star = conjugate(x)
    images = [product(star, product(x, e)) for e in basis]
    moment = total(dot(g, g) for g in images)
    cubic = [product(x, g) for g in images]
    four = surd(4)
    gradient = [four * total(dot(c, product(u, e)) for c, e in zip(cubic, basis, strict=True)) for u in basis]
    return moment, gradient


def is_stationary(x, value, route):
    """Both identities, exactly: F = value |x|^4 and |x|^2 grad F = 4 F x."""
    norm = dot(x, x)
    require(bool(norm), "nonzero point")
    moment, gradient = route(x)
    return moment == surd(value) * norm * norm and scale(norm, gradient) == scale(surd(4) * moment, x)


def point(support):
    return [surd(*support[i]) if i in support else ZERO for i in range(DIM)]


# value, {index: (coefficient, radicand)}
POINTS = (
    (Fraction(32), {1: (1,)}),
    (Fraction(40), {1: (1,), 26: (1,)}),
    (Fraction(296, 7), {1: (-1, 3), 2: (1, 3), 9: (1, 3), 25: (2,), 26: (1,)}),
    (
        Fraction(488, 11),
        {1: (3,), 2: (2, 2), 9: (-1,), 15: (-2,), 17: (-1,), 23: (2,), 25: (-3,), 28: (2, 2)},
    ),
    (
        Fraction(488, 11),
        {1: (4,), 9: (3,), 10: (-3,), 12: (3,), 15: (1,), 17: (-3,), 18: (3,), 20: (1,), 23: (3,), 26: (-4,)},
    ),
    (Fraction(136, 3), {2: (1,), 3: (-2,), 9: (-1,), 17: (-1,), 26: (-1,), 27: (-2,)}),
    (Fraction(48), {1: (1,), 10: (1,)}),
    (Fraction(56), {1: (1,), 18: (1,)}),
    (Fraction(304, 5), {8: (-2,), 18: (-1,), 19: (-1,), 23: (1,), 27: (-1,), 29: (-1,), 31: (-1,)}),
    (Fraction(64), {1: (1,), 10: (1,), 20: (1,), 31: (1,)}),
    (Fraction(88), {1: (1,), 10: (1,), 18: (1,), 25: (-1,)}),
)


def check_tables(product=multiply):
    for p in range(DIM):
        for q in range(DIM):
            expected = unit(p ^ q) if SIGNS[p][q] > 0 else scale(surd(-1), unit(p ^ q))
            require(product(unit(p), unit(q)) == expected, f"product of units {p} and {q}")


def check():
    check_tables()
    print("1024 products of basis units agree between the two routes")
    values = {value for value, _ in POINTS}
    require(len(values) == 10, "ten distinct values")
    for value, support in POINTS:
        x = point(support)
        require(not x[0] and not x[DIM // 2], f"R = {value}: orthogonal to e_0 and e_16")
        for name, route in (("table", table_route), ("doubling", doubling_route)):
            require(is_stationary(x, value, route), f"R = {value}: {name} route")
        text = ", ".join(f"{i}: {x[i]}" for i in sorted(support))
        print(f"R = {value}, residual 0 by both routes, |x|^2 = {dot(x, x)}, x = {{{text}}}")


def wrong_multiply(x, y):
    """The mutant product: + d* b in the low half."""
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    low = [s + t for s, t in zip(wrong_multiply(a, c), wrong_multiply(conjugate(d), b), strict=True)]
    high = [s + t for s, t in zip(wrong_multiply(d, a), wrong_multiply(b, conjugate(c)), strict=True)]
    return low + high


def rejects(function):
    try:
        function()
    except ValueError:
        return True
    return False


def self_test():
    """Each route accepts the points of fractional value and rejects a changed value and a tripled coordinate."""
    for value, support in (entry for entry in POINTS if entry[0].denominator > 1):
        first = min(support)
        coefficient, *radicand = support[first]
        changed = point({**support, first: (3 * coefficient, *radicand)})
        norm = dot(changed, changed)
        for name, route in (("table", table_route), ("doubling", doubling_route)):
            require(is_stationary(point(support), value, route), f"{name}: point of {value}")
            require(not is_stationary(point(support), value + 1, route), f"{name}: changed value of {value}")
            moment, gradient = route(changed)
            residual = [s - t for s, t in zip(scale(norm, gradient), scale(surd(4) * moment, changed), strict=True)]
            require(any(residual), f"{name}: changed point of {value} has a nonzero residual")
    require(rejects(lambda: check_tables(wrong_multiply)), "changed product sign")
    require(surd(1, 6) * surd(1, 10) == surd(2, 15), "surd product")
    require(rejects(lambda: surd(1, 12)), "radicand with a square factor")
    print("self-test passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="check every recorded point by both routes")
    mode.add_argument("--self-test", action="store_true", help="run the controls that must fail")
    if parser.parse_args().check:
        check()
    else:
        self_test()


if __name__ == "__main__":
    main()
