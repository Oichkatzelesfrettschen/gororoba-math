"""Exact checks beside JordanTripleIdentity.lean, standard library only: python3 -I checks.py (about 30 s, exit 0).

1. The eight-term certificate of IsAlternative.triple_identity in the free nonassociative algebra.
2. The Jordan triple identity against the alternative laws on the 67 spans of basis elements of the 16D algebra
   that are closed under the product.
3. The 4-dimensional subalgebra over the complex numbers that satisfies the identity and is not alternative.

The product is (a, b)(c, d) = (a c - d* b, d a + b c*), and T(x, y, z) = (x y*) z + (z y*) x.
"""

import itertools
import sys


def require(condition, message):
    if not condition:
        sys.exit(f"FAIL: {message}")
    print(f"ok: {message}")


# 1. Elements of the free nonassociative algebra: dictionaries from nested pairs to integers.


def combine(*terms):
    out = {}
    for sign, poly in terms:
        for word, coefficient in poly.items():
            out[word] = out.get(word, 0) + sign * coefficient
    return {word: coefficient for word, coefficient in out.items() if coefficient}


def times(p, q):
    return combine(*((c * d, {(u, v): 1}) for u, c in p.items() for v, d in q.items()))


def triple(x, y, z):
    return combine((1, times(times(x, y), z)), (1, times(times(z, y), x)))


def right_triple(x, y, z):
    return combine((1, times(x, times(y, z))), (1, times(z, times(y, x))))


def moufang(x, y, z, c):
    left = combine((1, times(times(times(c, x), y), z)), (1, times(times(times(c, z), y), x)))
    return combine((1, left), (-1, times(c, right_triple(x, y, z))))


def flexible(x, y, z):
    return combine((1, triple(x, y, z)), (-1, right_triple(x, y, z)))


def certificate():
    a, b, x, y, z = ({name: 1} for name in "abxyz")
    goal = combine(
        (1, triple(a, b, triple(x, y, z))),
        (-1, triple(triple(a, b, x), y, z)),
        (1, triple(x, right_triple(y, a, b), z)),
        (-1, triple(x, y, triple(a, b, z))),
    )
    total = combine(
        (1, moufang(a, b, x, times(z, y))),
        (1, moufang(a, b, z, times(x, y))),
        (-1, moufang(x, y, z, times(a, b))),
        (-1, times(times(z, y), flexible(a, b, x))),
        (-1, times(times(x, y), flexible(a, b, z))),
        (1, times(times(a, b), flexible(x, y, z))),
        (-1, times(moufang(b, a, y, x), z)),
        (-1, times(moufang(b, a, y, z), x)),
    )
    require(goal and goal == total, f"certificate: 8 terms sum to the identity ({len(goal)} monomials)")


# 2 and 3. Coordinate vectors over the Gaussian integers, as lists of (real, imaginary) pairs.


def conj(x):
    return [x[0]] + [(-re, -im) for re, im in x[1:]]


def add(x, y, sign=1):
    return [(p + sign * r, q + sign * s) for (p, q), (r, s) in zip(x, y, strict=True)]


def mul(x, y):
    if len(x) == 1:
        (p, q), (r, s) = x[0], y[0]
        return [(p * r - q * s, p * s + q * r)]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return add(mul(a, c), mul(conj(d), b), -1) + add(mul(d, a), mul(b, conj(c)))


def star_triple(x, y, z):
    return add(mul(mul(x, conj(y)), z), mul(mul(z, conj(y)), x))


def vector(entries):
    return [entries.get(i, (0, 0)) for i in range(16)]


ZERO = vector({})


def basis_spans():
    unit = [vector({i: (1, 0)}) for i in range(16)]

    def term(v):
        hits = [(i, re) for i, (re, im) in enumerate(v) if re or im]
        return hits[0] if hits else (0, 0)

    product = [[term(mul(x, y))[1] for y in unit] for x in unit]
    table = [[[term(star_triple(x, y, z))[1] for z in unit] for y in unit] for x in unit]

    def nested(coefficient, outer):
        return coefficient * outer if coefficient else 0

    violating = set()
    for a, b, x, y, z in itertools.product(range(16), repeat=5):
        # Every nested product of basis elements lies on the basis element of index a ^ b ^ x ^ y ^ z.
        inner, first, mid, last = table[x][y][z], table[a][b][x], table[b][a][y], table[a][b][z]
        defect = (
            nested(inner, table[a][b][x ^ y ^ z])
            - nested(first, table[a ^ b ^ x][y][z])
            + nested(mid, table[x][a ^ b ^ y][z])
            - nested(last, table[x][y][a ^ b ^ z])
        )
        if defect:
            violating.add((1 << a) | (1 << b) | (1 << x) | (1 << y) | (1 << z))

    def associator(i, j, k):
        return product[i][j] * product[i ^ j][k] - product[j][k] * product[i][j ^ k]

    alternating = {
        (1 << i) | (1 << j) | (1 << k)
        for i, j, k in itertools.product(range(16), repeat=3)
        if associator(i, j, k) + associator(j, i, k) or associator(i, j, k) + associator(i, k, j)
    }
    groups = {frozenset([0])}
    for _ in range(4):
        groups |= {frozenset(g | {i ^ k for i in g}) for g in groups for k in range(16)}
    agree, both = 0, {}
    for group in groups:
        outside = ~sum(1 << i for i in group)
        identity = not any(mask & outside == 0 for mask in violating)
        alternative = not any(mask & outside == 0 for mask in alternating)
        agree += identity == alternative
        both.setdefault(len(group), []).append(identity)
    require(agree == len(groups) == 67, "basis spans: the identity and the alternative laws agree on 67 of 67")
    counts = {size: (sum(held), len(held)) for size, held in sorted(both.items())}
    expected = {1: (1, 1), 2: (15, 15), 4: (35, 35), 8: (8, 15), 16: (0, 1)}
    require(counts == expected, f"basis spans: identity holds on (held, spans) by dimension {counts}")


def complex_subalgebra():
    basis = [
        vector({0: (1, 0), 1: (0, 1)}),
        vector({10: (1, 0), 11: (0, -1)}),
        vector({12: (1, 0), 13: (0, -1)}),
        vector({6: (1, 0), 7: (0, -1)}),
    ]

    def in_span(w):
        rebuilt = ZERO
        for b, lead in zip(basis, (0, 10, 12, 6), strict=True):
            p, q = w[lead]
            rebuilt = add(rebuilt, [(p * r - q * s, p * s + q * r) for r, s in b])
        return rebuilt == w

    require(all(in_span(mul(x, y)) for x in basis for y in basis), "complex span: closed under the product")
    bad = 0
    for a, b, x, y, z in itertools.product(basis, repeat=5):
        left = add(star_triple(a, b, star_triple(x, y, z)), star_triple(star_triple(a, b, x), y, z), -1)
        right = add(star_triple(x, star_triple(b, a, y), z), star_triple(x, y, star_triple(a, b, z)), -1)
        bad += add(left, right) != ZERO
    require(bad == 0, "complex span: 0 of 1024 basis 5-tuples violate the identity")
    x, y = add(basis[0], basis[1]), basis[2]
    alternator = add(mul(mul(x, x), y), mul(x, mul(x, y)), -1)
    require(alternator == vector({6: (4, 0), 7: (0, -4)}), "complex span: (x x) y - x (x y) = 4 e6 - 4 i e7")


if __name__ == "__main__":
    certificate()
    basis_spans()
    complex_subalgebra()
