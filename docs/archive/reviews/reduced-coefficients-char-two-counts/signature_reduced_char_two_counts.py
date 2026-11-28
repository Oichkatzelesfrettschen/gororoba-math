"""Signature, reduced-ring and characteristic-two counts of the Cayley-Dickson tower.

The record tests three pool rows of the A-tower program by exhaustive enumeration.

- PROOF-77 (signature invariance of gororoba-quantum's findings row A5-662): over F_q with q odd
  and n >= 2, every signature gives q^(2^n - 2) square-zero elements and
  q^(2^n - 2) + q^(2^(n-1) - 1) idempotents other than 0 and 1. Enumerated: A_3 over F_3 for all
  8 signatures, A_2 over F_5 and F_7 for all 16 and 36 signatures. At n = 1 the idempotent count
  is 1 + eta(g) for the quadratic character eta, so the signature changes it; that control shows
  the enumeration reads the signature.
- PROOF-78 (reduced coefficients): over a reduced commutative ring, (x x)(x x) = 0 only when
  x x = 0. Enumerated: A_1 and A_2 over F_3 x F_3, Z/6 and F_2 x F_2 with g = -1 and g = 1, where
  Z/6 has 2 != 0 and 2 a zero divisor. Controls: over Z/4 and Z/8, which carry nilpotents, the
  element 1 + e_1 (Z/4) and 2 (Z/8) square to a nonzero element whose square is zero.
- PROOF-79 (1) (characteristic two): over F_q with q even, A_n has q^(2^n - 1) square-zero
  elements and no idempotent other than 0 and 1. Enumerated: A_1 to A_4 over F_2, A_1 to A_3
  over F_4 with the signatures (1, 1, 1) and (t, 1, t), A_2 over F_8.

The doubling is that of the Rocq split tower (rocq/quantum/SplitDoublingTower.v):
(a, b)(c, d) = (ac + g_k d* b, da + b c*) at the doubling from level k to level k + 1, with the
identity as the star of the coefficients; g = (-1, ..., -1) is the tower of Tower.mk_mul_mk in
Lean. Each table passes N(xy) = N(x) N(y): on every pair for the two A_2 tables over F_3, on 3,000
seeded pairs for the two A_3 tables over F_3, and on 20,000 seeded pairs for A_2 over F_5, with
N(x) the coordinate of 1 in x x*, and x x* is checked to be a scalar. Control: the product with da
replaced by ad at the top doubling fails that check at n = 3, and the product with b c* replaced by
b c fails it at n = 2 and n = 3; ad for da cannot fail at n = 2, since the halves lie in the
commutative A_1. Arithmetic is exact over integer tables of each ring; the only random draws are
the seeded pair samples.
"""

from __future__ import annotations

import itertools
import random
import sys
from collections.abc import Callable, Iterator, Sequence

Elem = tuple[int, ...]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


class Ring:
    """A finite commutative ring on the integers 0 .. size - 1, with 0 the zero and 1 the unit."""

    def __init__(self, name: str, add: list[list[int]], mul: list[list[int]]) -> None:
        self.name = name
        self.size = len(add)
        self.add = add
        self.mul = mul
        self.neg = [next(b for b in range(self.size) if add[a][b] == 0) for a in range(self.size)]
        elems = range(self.size)
        require(all(add[0][a] == a and mul[1][a] == a for a in elems), f"{name}: 0 or 1 misplaced")
        require(
            all(mul[a][b] == mul[b][a] and add[a][b] == add[b][a] for a in elems for b in elems),
            f"{name}: not commutative",
        )

    def is_reduced(self) -> bool:
        return all(self.mul[a][a] != 0 for a in range(1, self.size))


def residues(m: int) -> Ring:
    return Ring(
        f"Z/{m}",
        [[(a + b) % m for b in range(m)] for a in range(m)],
        [[(a * b) % m for b in range(m)] for a in range(m)],
    )


def product_ring(r: Ring, s: Ring) -> Ring:
    """r x s on the indices of a pair list that starts with (0, 0) and (1, 1), so 0 is the zero and 1 the unit."""
    pairs = [(0, 0), (1, 1)] + [(a, b) for a in range(r.size) for b in range(s.size) if (a, b) not in ((0, 0), (1, 1))]
    index = {p: i for i, p in enumerate(pairs)}

    def op(f: Callable[[int, int, int, int], tuple[int, int]]) -> list[list[int]]:
        return [[index[f(*x, *y)] for y in pairs] for x in pairs]

    return Ring(
        f"{r.name} x {s.name}",
        op(lambda a, b, c, d: (r.add[a][c], s.add[b][d])),
        op(lambda a, b, c, d: (r.mul[a][c], s.mul[b][d])),
    )


def field(p: int, low: Sequence[int]) -> Ring:
    """F_(p^e) as F_p[t]/(t^e + low[e-1] t^(e-1) + ... + low[0]); base-p digits lowest first."""
    e = len(low)
    elems = [v[::-1] for v in itertools.product(range(p), repeat=e)]
    index = {v: i for i, v in enumerate(elems)}

    def mul(a: Elem, b: Elem) -> Elem:
        prod = [0] * (2 * e - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                prod[i + j] += ai * bj
        for d in range(2 * e - 2, e - 1, -1):
            c = prod[d]
            prod[d] = 0
            for j, lj in enumerate(low):
                prod[d - e + j] -= c * lj
        return tuple(x % p for x in prod[:e])

    ring = Ring(
        f"F_{p**e}",
        [[index[tuple((x + y) % p for x, y in zip(a, b, strict=True))] for b in elems] for a in elems],
        [[index[mul(a, b)] for b in elems] for a in elems],
    )
    nonzero = range(1, ring.size)
    require(all(any(ring.mul[a][b] == 1 for b in nonzero) for a in nonzero), f"{ring.name}: not a field")
    return ring


class Tower:
    """A_n over a ring with the signature g = (g_0, ..., g_(n-1)) of ring indices."""

    def __init__(self, ring: Ring, g: Sequence[int], mutate: str = "") -> None:
        self.r = ring
        self.g = tuple(g)
        self.n = len(g)
        self.dim = 1 << self.n
        self.mutate = mutate

    def vadd(self, x: Elem, y: Elem) -> Elem:
        return tuple(self.r.add[a][b] for a, b in zip(x, y, strict=True))

    def scale(self, s: int, x: Elem) -> Elem:
        return tuple(self.r.mul[s][a] for a in x)

    def conj(self, x: Elem) -> Elem:
        return (x[0],) + tuple(self.r.neg[a] for a in x[1:])

    def mul(self, x: Elem, y: Elem, level: int | None = None) -> Elem:
        k = self.n if level is None else level
        if k == 0:
            return (self.r.mul[x[0]][y[0]],)
        h = len(x) // 2
        a, b, c, d = x[:h], x[h:], y[:h], y[h:]
        # The conjugate of a half is the conjugate at its own level: the first coordinate kept and
        # the others negated, so self.conj serves every level.
        left = self.vadd(self.mul(a, c, k - 1), self.scale(self.g[k - 1], self.mul(self.conj(d), b, k - 1)))
        top = k == self.n
        da = self.mul(a, d, k - 1) if top and self.mutate == "ad" else self.mul(d, a, k - 1)
        bc = self.mul(b, c, k - 1) if top and self.mutate == "bc" else self.mul(b, self.conj(c), k - 1)
        right = self.vadd(da, bc)
        return left + right

    def elements(self) -> Iterator[Elem]:
        return itertools.product(range(self.r.size), repeat=self.dim)

    def zero(self) -> Elem:
        return (0,) * self.dim

    def one(self) -> Elem:
        return (1,) + (0,) * (self.dim - 1)

    def norm(self, x: Elem) -> int:
        nx = self.mul(x, self.conj(x))
        require(all(c == 0 for c in nx[1:]), f"{self.r.name} {self.g}: x x* is not a scalar at {x}")
        return nx[0]


def norm_check(t: Tower, sample: int | None, seed: int = 20261128) -> bool:
    """N(xy) = N(x) N(y) on every pair, or on a seeded sample of pairs; x x* scalar throughout."""
    elems = list(t.elements())
    if sample is None:
        pairs: Sequence[tuple[Elem, Elem]] = [(x, y) for x in elems for y in elems]
    else:
        rng = random.Random(seed)  # noqa: S311 - reproducible sample, not secrets
        pairs = [(rng.choice(elems), rng.choice(elems)) for _ in range(sample)]
    try:
        return all(t.norm(t.mul(x, y)) == t.r.mul[t.norm(x)][t.norm(y)] for x, y in pairs)
    except RuntimeError:
        return False


def counts(t: Tower) -> dict[str, int]:
    zero, one = t.zero(), t.one()
    nil2 = nil4_only = idem = 0
    for x in t.elements():
        sq = t.mul(x, x)
        nil2 += sq == zero
        nil4_only += sq != zero and t.mul(sq, sq) == zero
        idem += sq == x and x not in (zero, one)
    return {"nil2": nil2, "nil4_not_nil2": nil4_only, "idempotents": idem}


def eta(ring: Ring, a: int) -> int:
    """Quadratic character of a nonzero element of a finite field of odd order."""
    return 1 if any(ring.mul[b][b] == a for b in range(1, ring.size)) else -1


def main() -> int:
    failures: list[str] = []
    lines: list[str] = []

    def record(label: str, got: dict[str, int], want: dict[str, int]) -> None:
        ok = all(got[key] == value for key, value in want.items())
        lines.append(f"{'ok  ' if ok else 'FAIL'} {label}: {got} predicted {want}")
        if not ok:
            failures.append(label)

    f2, f3, f5, f7 = residues(2), residues(3), residues(5), residues(7)
    f4 = field(2, (1, 1))
    f8 = field(2, (1, 1, 0))

    # Table checks and the mutation control.
    for ring, g, sample in (
        (f3, (2, 2), None),
        (f3, (1, 2), None),
        (f3, (2, 2, 2), 3000),
        (f3, (1, 1, 2), 3000),
        (f5, (2, 3), 20000),
    ):
        ok = norm_check(Tower(ring, g), sample)
        lines.append(f"{'ok  ' if ok else 'FAIL'} norm multiplicative: {ring.name} g={g}")
        if not ok:
            failures.append(f"norm {ring.name} {g}")
    # At n = 2 the halves lie in the commutative A_1, so ad for da changes nothing there; the
    # control runs that mutation at n = 3, and drops the conjugate of c at n = 2.
    for mode, g, sample in (("ad", (2, 2, 2), 3000), ("bc", (2, 2), None), ("bc", (2, 2, 2), 3000)):
        mutated_ok = norm_check(Tower(f3, g, mutate=mode), sample)
        lines.append(
            f"{'ok  ' if not mutated_ok else 'FAIL'} control: product mutated by {mode} at g={g} fails the norm check"
        )
        if mutated_ok:
            failures.append(f"mutation control {mode} {g}")

    # PROOF-77: signature invariance for n >= 2 over odd q; n = 1 as the sensitivity control.
    for ring in (f3, f5, f7):
        q = ring.size
        for g0 in range(1, q):
            record(
                f"PROOF-77 n=1 {ring.name} g=({g0},)",
                counts(Tower(ring, (g0,))),
                {"nil2": 1, "idempotents": 1 + eta(ring, g0)},
            )
    for ring, n in ((f5, 2), (f7, 2), (f3, 2), (f3, 3)):
        q = ring.size
        want = {"nil2": q ** (2**n - 2), "idempotents": q ** (2**n - 2) + q ** (2 ** (n - 1) - 1)}
        for g in itertools.product(range(1, q), repeat=n):
            record(f"PROOF-77 n={n} {ring.name} g={g}", counts(Tower(ring, g)), want)

    # PROOF-78: reduced rings, then the nilpotent controls.
    f2x2, f3x3 = product_ring(f2, f2), product_ring(f3, f3)
    z6 = residues(6)
    for ring in (f3x3, z6, f2x2):
        require(ring.is_reduced(), f"{ring.name} is not reduced")
        for n in (1, 2):
            for g in ((ring.neg[1],) * n, (1,) * n):
                record(f"PROOF-78 n={n} {ring.name} g={g}", counts(Tower(ring, g)), {"nil4_not_nil2": 0})
    for m in (4, 8):
        ring = residues(m)
        require(not ring.is_reduced(), f"Z/{m} is reduced")
        got = counts(Tower(ring, (m - 1,)))
        ok = got["nil4_not_nil2"] > 0
        lines.append(f"{'ok  ' if ok else 'FAIL'} control PROOF-78 n=1 Z/{m}: {got} (nil4_not_nil2 must be positive)")
        if not ok:
            failures.append(f"control Z/{m}")
    t4 = Tower(residues(4), (3,))
    x = (1, 1)
    sq = t4.mul(x, x)
    require(sq != (0, 0) and t4.mul(sq, sq) == (0, 0), "Z/4: 1 + e_1 is not the witness")
    lines.append(f"ok   witness over Z/4: (1 + e_1)^2 = {sq}, its square 0")

    # CRT prediction for the square-zero count over Z/6 = F_2 x F_3 at n = 2, g = -1.
    # CRT predictions at n = 2, g = -1: Z/6 = F_2 x F_3 has 2^3 * 3^2 square-zero elements and
    # 2 * 14 - 2 idempotents other than 0 and 1; F_3 x F_3 has 9^2 and 14^2 - 2.
    record("PROOF-78 CRT Z/6 n=2 g=(5, 5)", counts(Tower(z6, (5, 5))), {"nil2": 2**3 * 3**2, "idempotents": 2 * 14 - 2})
    record(
        "PROOF-78 CRT F_3 x F_3 n=2 g=-1",
        counts(Tower(f3x3, (f3x3.neg[1],) * 2)),
        {"nil2": 9**2, "idempotents": 14**2 - 2},
    )

    # PROOF-79 (1): characteristic two.
    t = 2  # index of the generator t of F_4 (digits lowest first: 0, 1, t, t + 1)
    for ring, n, g in (
        (f2, 1, (1,)),
        (f2, 2, (1, 1)),
        (f2, 3, (1, 1, 1)),
        (f2, 4, (1, 1, 1, 1)),
        (f4, 1, (1,)),
        (f4, 2, (1, 1)),
        (f4, 3, (1, 1, 1)),
        (f4, 2, (t, 1)),
        (f4, 3, (t, 1, t)),
        (f8, 2, (1, 1)),
    ):
        q = ring.size
        record(
            f"PROOF-79 n={n} {ring.name} g={g}",
            counts(Tower(ring, g)),
            {"nil2": q ** (2**n - 1), "nil4_not_nil2": 0, "idempotents": 0},
        )

    print("\n".join(lines))
    print(f"{len(lines)} lines, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
