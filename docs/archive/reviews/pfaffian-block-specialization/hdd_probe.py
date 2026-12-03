"""Exact probe of the zero-diagonal hypothesis hDd of Matrix.schur_pfaffian_six_universal (review of PR 169).

The theorem assumes alternating B (6 x 6) and D: skew with zero diagonal. Reviewers argued that the identity

    Pf_4(det(B) D + X^T adj(B) X; q) = Pf(B)^3 Pf_10(T; 0..5, 6 + q),   T = [[B, X], [-X^T, D]],

also holds for skew D whose diagonal is 2-torsion, for every index list q of length 4 with repeats. pf below is
pfaffianAux of GororobaMath.LinearAlgebra.Pfaffian: expansion along the first index of the list, the k-th remaining
index with sign (-1)^k, no skewness assumed.

Predictions written before the run:
1. Both sides agree on every case with a 2-torsion diagonal of D over Z/2, Z/4, Z/8 and Z/6 (all 256 lists q). The
   step counts its decisive cases (a repeated index u with D[u][u] != 0 and a nonzero side); a count near zero would
   leave the hypothesis untested.
2. Known-bad control: a 2-torsion nonzero diagonal of B (hBd dropped) gives some mismatch over Z/2 and Z/4.
3. Known-bad control: the Schur correction subtracted gives a mismatch in every case modulo 97.
4. A diagonal of D that is not 2-torsion (D no longer skew on the diagonal) gives some mismatch on lists with a
   repeated index over Z/4 and Z/8. The first run refuted it (0 of 1392), so step 4 now checks the measured
   outcome, agreement.
5. Known-bad control for step 4: D[u][u] + 1 on the T side alone, the W side unchanged, gives some mismatch on lists
   with a repeated index, so the probe reads the diagonal entries step 4 varies.
6. The fixed reviewer cases agree: grok's ZMod 2 case on [0, 0, 1, 2] and opencode's ZMod 4 case on [0, 1, 3, 0].
Written after a scratch run that found agreement with an arbitrary diagonal and with one non-skew entry:
7. Both sides agree with every entry of D drawn at random (16 entries, no skewness) on all 256 lists, over Z/4, Z/5,
   Z/8 and Z/9.
Mechanism (hypothesis): pf on a list reads a[q_i][q_j] only for i < j in list position; the W side reads D only
through W[q_i][q_j] = det(B) D[q_i][q_j] + (X^T adj(B) X)[q_i][q_j], and the T side, on the list 0..5 followed by
6 + q, reads D only at the same list positions, so both sides are one polynomial in those entries whatever D is, and
hDs and hDd would both be removable.
The script exits 1 when a prediction fails. Usage: python3 -I hdd_probe.py [SEED [TRIALS]] (defaults 20261203, 3).
"""

from __future__ import annotations

import itertools
import random
import sys

Matrix = list[list[int]]


def pf(a: Matrix, idx: list[int]) -> int:
    """pfaffianAux over the integers on the list idx, in list order."""
    if not idx:
        return 1
    first, rest = idx[0], idx[1:]
    total = 0
    for k, j in enumerate(rest):
        total += (-1) ** k * a[first][j] * pf(a, rest[:k] + rest[k + 1 :])
    return total


def det(m: Matrix) -> int:
    """Determinant over the integers by Bareiss elimination."""
    n = len(m)
    if n == 0:
        return 1
    a = [row[:] for row in m]
    sign, prev = 1, 1
    for c in range(n - 1):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            sign = -sign
        for r in range(c + 1, n):
            for k in range(c + 1, n):
                a[r][k] = (a[r][k] * a[c][c] - a[r][c] * a[c][k]) // prev
        prev = a[c][c]
    return sign * a[n - 1][n - 1]


def adjugate(m: Matrix) -> Matrix:
    n = len(m)
    return [
        [(-1) ** (i + j) * det([[m[r][c] for c in range(n) if c != i] for r in range(n) if r != j]) for j in range(n)]
        for i in range(n)
    ]


def sides(
    n: int, b: Matrix, x: Matrix, d: Matrix, q: tuple[int, ...], sign: int = 1, d_t: Matrix | None = None
) -> tuple[int, int]:
    """The two sides modulo n; sign = -1 subtracts the Schur correction; d_t replaces D on the T side alone."""
    k = len(d)
    det_b, adj_b = det(b), adjugate(b)
    w = [
        [
            det_b * d[r][s] + sign * sum(x[i][r] * adj_b[i][j] * x[j][s] for i in range(6) for j in range(6))
            for s in range(k)
        ]
        for r in range(k)
    ]
    t = [[0] * (6 + k) for _ in range(6 + k)]
    for i in range(6):
        for j in range(6):
            t[i][j] = b[i][j]
        for s in range(k):
            t[i][6 + s] = x[i][s]
            t[6 + s][i] = -x[i][s]
    for r in range(k):
        for s in range(k):
            t[6 + r][6 + s] = (d if d_t is None else d_t)[r][s]
    lhs = pf(w, list(q)) % n
    rhs = pf(b, list(range(6))) ** 3 * pf(t, list(range(6)) + [6 + v for v in q]) % n
    return lhs, rhs


def skew(rng: random.Random, n: int, size: int, diagonal: list[int]) -> Matrix:
    m = [[0] * size for _ in range(size)]
    for i in range(size):
        m[i][i] = rng.choice(diagonal)
        for j in range(i + 1, size):
            v = rng.randrange(n)
            m[i][j], m[j][i] = v, -v
    return m


def main() -> int:
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261203
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    rng = random.Random(seed)  # noqa: S311 - a seeded sample, not a secret
    ok = True

    cases = fails = decisive = 0
    for n in (2, 4, 8, 6):
        torsion = [v for v in range(n) if 2 * v % n == 0]
        for _ in range(trials):
            b = skew(rng, n, 6, [0])
            d = skew(rng, n, 4, torsion)
            x = [[rng.randrange(n) for _ in range(4)] for _ in range(6)]
            for q in itertools.product(range(4), repeat=4):
                lhs, rhs = sides(n, b, x, d, q)
                cases += 1
                fails += lhs != rhs
                repeated = {v for v in q if q.count(v) > 1}
                decisive += any(d[v][v] % n for v in repeated) and (lhs != 0 or rhs != 0)
    print(f"prediction 1: {cases} cases, {fails} mismatches (predicted 0); {decisive} decisive cases")
    ok &= cases > 0 and fails == 0 and decisive > 0

    cases = fails = 0
    for n in (2, 4):
        for _ in range(trials):
            b = skew(rng, n, 6, [n // 2])
            d = skew(rng, n, 4, [0])
            x = [[rng.randrange(n) for _ in range(4)] for _ in range(6)]
            for q in itertools.permutations(range(4)):
                lhs, rhs = sides(n, b, x, d, q)
                cases += 1
                fails += lhs != rhs
    print(f"prediction 2: {cases} cases, {fails} mismatches (predicted at least 1)")
    ok &= fails > 0

    cases = fails = 0
    for _ in range(5):
        b = skew(rng, 97, 6, [0])
        d = skew(rng, 97, 4, [0])
        x = [[rng.randrange(97) for _ in range(4)] for _ in range(6)]
        lhs, rhs = sides(97, b, x, d, (0, 1, 2, 3), sign=-1)
        cases += 1
        fails += lhs != rhs
    print(f"prediction 3: {cases} cases, {fails} mismatches (predicted {cases})")
    ok &= fails == cases

    cases = fails = 0
    for n in (4, 8):
        for _ in range(trials):
            b = skew(rng, n, 6, [0])
            d = skew(rng, n, 4, [1])
            x = [[rng.randrange(n) for _ in range(4)] for _ in range(6)]
            for q in itertools.product(range(4), repeat=4):
                if len(set(q)) == 4:
                    continue
                lhs, rhs = sides(n, b, x, d, q)
                cases += 1
                fails += lhs != rhs
    print(f"prediction 4 (refuted, now agreement): {cases} cases, {fails} mismatches (expected 0)")
    ok &= cases > 0 and fails == 0

    cases = fails = 0
    for n in (4, 8):
        for _ in range(trials):
            b = skew(rng, n, 6, [0])
            d = skew(rng, n, 4, [0])
            d_t = [[d[r][s] + (r == s) for s in range(4)] for r in range(4)]
            x = [[rng.randrange(n) for _ in range(4)] for _ in range(6)]
            for q in itertools.product(range(4), repeat=4):
                if len(set(q)) == 4:
                    continue
                lhs, rhs = sides(n, b, x, d, q, d_t=d_t)
                cases += 1
                fails += lhs != rhs
    print(f"prediction 5: {cases} cases, {fails} mismatches (predicted at least 1)")
    ok &= fails > 0

    def std(p: int, q: int, r: int) -> Matrix:
        m = [[0] * 6 for _ in range(6)]
        for i, v in ((0, p), (2, q), (4, r)):
            m[i][i + 1], m[i + 1][i] = v, -v
        return m

    grok = sides(
        2,
        std(1, 1, 1),
        [[1, 0, 0], [0, 1, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]],
        [[1, 0, 0], [0, 0, 1], [0, 1, 0]],
        (0, 0, 1, 2),
    )
    opencode = sides(
        4,
        std(2, 1, 1),
        [[1, 0, 0, 0], [1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[2, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, -1, 0, 0]],
        (0, 1, 3, 0),
    )
    print(f"prediction 6: grok {grok}, opencode {opencode} (predicted equal sides)")
    ok &= grok[0] == grok[1] and opencode[0] == opencode[1]

    cases = fails = 0
    for n in (4, 5, 8, 9):
        for _ in range(trials):
            b = skew(rng, n, 6, [0])
            d = [[rng.randrange(n) for _ in range(4)] for _ in range(4)]
            x = [[rng.randrange(n) for _ in range(4)] for _ in range(6)]
            for q in itertools.product(range(4), repeat=4):
                lhs, rhs = sides(n, b, x, d, q)
                cases += 1
                fails += lhs != rhs
    print(f"prediction 7: {cases} cases, {fails} mismatches (predicted 0)")
    ok &= cases > 0 and fails == 0

    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
