"""Exact checks beside OctonionAssociatorKernel.lean, standard library only.

Run: python3 -I checks.py [p] (p = 7 by default; exit 0).

1. The four identities [x, x v, z] = [x, v, z] x, [x, v, x z] = [x, v, z] x, [z, v x, x] = x [z, v, x]
   and [z x, v, x] = x [z, v, x] on random integer triples.
2. On the row of nullity 6 over F_p (pure a, b with 1, a, b independent and the pure part of a b in
   span {a, b}): a b = l a + m b + r 1, the relations N(a) = -m^2, N(b) = -l^2, r = -m l, the product
   x y = 0 for x = a - m 1 and y = b - l 1, x O + O y inside ker T and range T inside x O ∩ O y, with
   T u = [a, u, b]. For odd p also dim ker T = 6, rank T = 2, dim (x O + O y) = 5 and
   dim (span {1} + x O + O y) = 6; for p = 2, T = 0 and dim (span {1} + x O + O y) <= 5.
3. On the generic row at G = N(a) N(b) - dot(a, b)^2 = 0 over F_p: ker T = span {1, a, b, a b} for odd p,
   and T = 0 for p = 2.

Each sampling loop stops at 200 or 300 samples or after 400000 tries and reports the count it reached.
The product is (a, b)(c, d) = (a c - d* b, d a + b c*). These are finite checks, not proofs.
"""

import itertools
import random
import sys

P = int(sys.argv[1]) if len(sys.argv) > 1 else 7


def require(condition, message):
    if not condition:
        sys.exit(f"FAIL: {message}")
    print(f"ok: {message}")


def conj(x):
    if len(x) == 1:
        return x[:]
    h = len(x) // 2
    return conj(x[:h]) + [-v for v in x[h:]]


def mul(x, y):
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    left = [s - t for s, t in zip(mul(a, c), mul(conj(d), b), strict=True)]
    right = [s + t for s, t in zip(mul(d, a), mul(b, conj(c)), strict=True)]
    return left + right


def assoc(x, u, z):
    return [s - t for s, t in zip(mul(mul(x, u), z), mul(x, mul(u, z)), strict=True)]


def mod(x):
    return [v % P for v in x]


def rank(rows):
    m = [mod(r) for r in rows]
    r = 0
    for c in range(len(m[0]) if m else 0):
        piv = next((i for i in range(r, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], P - 2, P)
        m[r] = [v * inv % P for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [(s - f * t) % P for s, t in zip(m[i], m[r], strict=True)]
        r += 1
    return r


def solve(cols, target):
    """Coefficients c with sum c_i cols_i = target mod P, or None."""
    n = len(cols)
    for c in itertools.product(range(P), repeat=n):
        if mod([sum(ci * col[k] for ci, col in zip(c, cols, strict=True)) - target[k] for k in range(8)]) == [0] * 8:
            return c
    return None


E = [[int(i == j) for j in range(8)] for i in range(8)]
ONE = E[0]
rng = random.Random(465)  # noqa: S311 - reproducible samples, not secrets

bad = [0, 0, 0, 0]
for _ in range(1000):
    x, v, z = ([rng.randint(-20, 20) for _ in range(8)] for _ in range(3))
    bad[0] += assoc(x, mul(x, v), z) != mul(assoc(x, v, z), x)
    bad[1] += assoc(x, v, mul(x, z)) != mul(assoc(x, v, z), x)
    bad[2] += assoc(z, mul(v, x), x) != mul(x, assoc(z, v, x))
    bad[3] += assoc(mul(z, x), v, x) != mul(x, assoc(z, v, x))
require(bad == [0, 0, 0, 0], "the four identities hold on 1000 integer triples")


def norm(x):
    return sum(t * t for t in x) % P


def dot(x, y):
    return sum(s * t for s, t in zip(x, y, strict=True)) % P


def pure():
    return [0] + [rng.randrange(P) for _ in range(7)]


def t_matrix(a, b):
    return [mod(assoc(a, e, b)) for e in E]


CAP = 400000
ODD = P % 2 == 1
row = 0
tries = 0
facts = {
    "relations": 0,
    "zero product": 0,
    "sum in ker": 0,
    "range in meet": 0,
    "ker 6": 0,
    "rank 2": 0,
    "sum 5": 0,
    "with 1: 6": 0,
    "T = 0": 0,
    "with 1: at most 5": 0,
}
while row < 200 and tries < CAP:
    tries += 1
    a, b = pure(), pure()
    w = mod(mul(a, b))
    wp = [0] + w[1:]
    if rank([ONE, a, b]) != 3 or rank([a, b, wp]) != 2:
        continue
    lc, mc, _ = solve([a, b, ONE], w)
    r = w[0]
    row += 1
    facts["relations"] += norm(a) == (-mc * mc) % P and norm(b) == (-lc * lc) % P and r == (-mc * lc) % P
    x = mod([s - mc * t for s, t in zip(a, ONE, strict=True)])
    y = mod([s - lc * t for s, t in zip(b, ONE, strict=True)])
    facts["zero product"] += mod(mul(x, y)) == [0] * 8
    t = t_matrix(a, b)
    rk = rank(t)
    xo = [mod(mul(x, e)) for e in E]
    oy = [mod(mul(e, y)) for e in E]
    facts["sum in ker"] += all(mod(assoc(a, u, b)) == [0] * 8 for u in xo + oy)
    rx, ry = rank(xo), rank(oy)
    facts["range in meet"] += all(rank(xo + [v]) == rx and rank(oy + [v]) == ry for v in t)
    facts["ker 6"] += 8 - rk == 6
    facts["rank 2"] += rk == 2
    facts["sum 5"] += rank(xo + oy) == 5
    with_one = rank([ONE] + xo + oy)
    facts["with 1: 6"] += with_one == 6
    facts["T = 0"] += rk == 0
    facts["with 1: at most 5"] += with_one <= 5
require(row > 0, f"row of nullity 6 over F_{P}: {row} samples in {tries} tries (cap {CAP})")
expected = ["relations", "zero product", "sum in ker", "range in meet"]
expected += ["ker 6", "rank 2", "sum 5", "with 1: 6"] if ODD else ["T = 0", "with 1: at most 5"]
for name in expected:
    require(facts[name] == row, f"row of nullity 6 over F_{P}, {name}: {facts[name]} of {row} samples")

generic = 0
tries = 0
facts = {"ker = span {1, a, b, a b}": 0, "T = 0": 0}
while generic < 300 and tries < CAP:
    tries += 1
    a, b = pure(), pure()
    w = mod(mul(a, b))
    wp = [0] + w[1:]
    if rank([a, b, wp]) != 3 or (norm(a) * norm(b) - dot(a, b) ** 2) % P:
        continue
    generic += 1
    t = t_matrix(a, b)
    span = [ONE, a, b, w]
    facts["ker = span {1, a, b, a b}"] += (
        8 - rank(t) == 4 and rank(span) == 4 and all(mod(assoc(a, u, b)) == [0] * 8 for u in span)
    )
    facts["T = 0"] += rank(t) == 0
require(generic > 0, f"generic row at G = 0 over F_{P}: {generic} samples in {tries} tries (cap {CAP})")
name = "ker = span {1, a, b, a b}" if ODD else "T = 0"
require(facts[name] == generic, f"generic row at G = 0 over F_{P}, {name}: {facts[name]} of {generic} samples")
