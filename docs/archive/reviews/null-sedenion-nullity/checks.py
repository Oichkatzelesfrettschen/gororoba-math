"""Finite checks of the nullity of null sedenions over F_3, F_5 and F_7.

For x = (a, b) with N(x) = 0 the script compares dim ker(u -> [a, u, b]) and dim ker L_x, both by
elimination, with the values that the ranks of (1, a', b') and (1, a', b', a' b') predict.
Exit status 0 means every sample agrees; a disagreement raises and exits with status 1.
"""

import random
from collections import Counter

PREDICTED = "dim assocSpace is 8, 6 or 4; nullity equals it unless a, b are pure and isotropic"


def star(x):
    n = len(x)
    return x if n == 1 else star(x[: n // 2]) + [-t for t in x[n // 2 :]]


def add(x, y, s=1):
    return [u + s * v for u, v in zip(x, y, strict=True)]


def mul(x, y):
    n = len(x)
    if n == 1:
        return [x[0] * y[0]]
    h = n // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return add(mul(a, c), mul(star(d), b), -1) + add(mul(d, a), mul(b, star(c)))


def rank(rows, p):
    rows = [[t % p for t in r] for r in rows]
    r = 0
    for c in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = pow(rows[r][c], -1, p)
        rows[r] = [t * inv % p for t in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(s - f * t) % p for s, t in zip(rows[i], rows[r], strict=True)]
        r += 1
    return r


def unit(i, n):
    return [int(k == i) for k in range(n)]


def sample(rng, p):
    """A nonzero null sedenion; pure and sparse halves are drawn often to reach the small rows."""
    while True:
        a = [rng.randrange(p) for _ in range(8)]
        b = [rng.randrange(p) for _ in range(8)]
        m = rng.random()
        if m < 0.6:
            a[0] = 0
        if m < 0.4:
            b[0] = 0
        if rng.random() < 0.5:
            for t in rng.sample(range(1, 8), 3):
                a[t] = b[t] = 0
        if any(a + b) and sum(t * t for t in a + b) % p == 0:
            return a, b


def check(p, count, seed):
    rng = random.Random(seed)  # noqa: S311 - reproducible samples, not a secret
    seen = Counter()
    for _ in range(count):
        a, b = sample(rng, p)
        pa, pb = [0] + a[1:], [0] + b[1:]
        one = unit(0, 8)
        r3 = rank([one, pa, pb], p)
        r4 = rank([one, pa, pb, mul(pa, pb)], p)
        images = []
        for j in range(8):
            u = unit(j, 8)
            images.append(add(mul(mul(a, u), b), mul(a, mul(u, b)), -1))
        space = 8 - rank(images, p)
        nullity = 16 - rank([mul(a + b, unit(j, 16)) for j in range(16)], p)
        expected = 8 if r3 < 3 else 6 if r4 == 3 else 4
        pairs = ((a, a), (a, b), (b, b))
        dots = [sum(s * t for s, t in zip(x, y, strict=True)) % p for x, y in pairs]
        isotropic = a[0] == 0 and b[0] == 0 and not any(dots)
        if space != expected:
            raise SystemExit(f"F_{p}: dim assocSpace {space}, expected {expected}: {a} {b}")
        if r4 == 4 and nullity != 4 or not isotropic and nullity != space:
            raise SystemExit(f"F_{p}: nullity {nullity}, dim assocSpace {space}: {a} {b}")
        if isotropic and r3 == r4 == 3 and nullity != 8:
            raise SystemExit(f"F_{p}: isotropic row nullity {nullity}: {a} {b}")
        seen[(isotropic, r3, r4, space, nullity)] += 1
    return seen


if __name__ == "__main__":
    print("prediction:", PREDICTED)
    for prime in (3, 5, 7):
        table = check(prime, 6000, 5)
        for (iso, r3, r4, space, nullity), n in sorted(table.items()):
            print(f"F_{prime} isotropic={iso} ranks={r3},{r4} {space=} {nullity=} count={n}")
