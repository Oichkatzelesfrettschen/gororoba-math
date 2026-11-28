"""Probes of the reviewer conjectures of gororoba-math PR 156, with predictions written before the run.

1. Characteristic-two signatures (agy): over F_4 every signature of A_2 (9 choices) keeps 4^3 = 64
   square-zero elements. Prediction: 64 for all 9.
2. Finite characteristic-two rings (codex): over R = F_2[e]/(e^2) at k = 1 the square-zero count is
   |R|^(2^k - 1) times #{a : a^2 = 0}. Prediction from the conjecture: 4 * 2 = 8.
3. Phase constancy on three-spaces (codex): assocPhase is constant on the ordered bases of each
   three-dimensional index subspace of BitVec k; then 672 / 168 = 4 phase-false subspaces at D = 16
   and 10,080 / 168 = 60 at D = 32. Prediction: constant, 4 and 60.
   Control: the phase-true count equals (D - 2)(D - 4)(D + 6)/2 (card_assocPhase_true).
4. Signature sensitivity of A_4 (agy): over F_3 the histogram of rank(L_x) on the elements with
   N(x) = 0 differs between signatures. Prediction: no prediction (exploratory); the histograms of
   g = (-1, -1, -1, -1), (1, 1, 1, 1) and (1, -1, 1, -1) are recorded over 2,000 seeded isotropic
   elements each.

The product is the split doubling (a, b)(c, d) = (ac + g_k d* b, da + b c*) of
rocq/quantum/SplitDoublingTower.v, as in signature_reduced_char_two_counts.py.
"""

from __future__ import annotations

import itertools
import random
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from signature_reduced_char_two_counts import Ring, Tower, counts, field, residues  # noqa: E402


def dual_numbers_f2() -> Ring:
    """F_2[e]/(e^2) on 0, 1, e, 1 + e (indices 0, 1, 2, 3 as a + 2b for a + b e)."""

    def enc(a: int, b: int) -> int:
        return a + 2 * b

    def dec(i: int) -> tuple[int, int]:
        return i % 2, i // 2

    add = [[enc((dec(x)[0] + dec(y)[0]) % 2, (dec(x)[1] + dec(y)[1]) % 2) for y in range(4)] for x in range(4)]
    mul = [
        [enc(dec(x)[0] * dec(y)[0] % 2, (dec(x)[0] * dec(y)[1] + dec(x)[1] * dec(y)[0]) % 2) for y in range(4)]
        for x in range(4)
    ]
    return Ring("F_2[e]/(e^2)", add, mul)


def sign_table(n: int) -> list[list[int]]:
    """e_i e_j = s(i, j) e_(i ^ j) in the standard tower (g = -1) over the integers."""

    def conj(x: list[int]) -> list[int]:
        return [x[0]] + [-c for c in x[1:]]

    def mult(x: list[int], y: list[int]) -> list[int]:
        if len(x) == 1:
            return [x[0] * y[0]]
        h = len(x) // 2
        a, b, c, d = x[:h], x[h:], y[:h], y[h:]
        left = [u - v for u, v in zip(mult(a, c), mult(conj(d), b), strict=True)]
        right = [u + v for u, v in zip(mult(d, a), mult(b, conj(c)), strict=True)]
        return left + right

    dim = 1 << n
    basis = [[int(i == j) for j in range(dim)] for i in range(dim)]
    return [[mult(basis[i], basis[j])[i ^ j] for j in range(dim)] for i in range(dim)]


def phase(s: list[list[int]], p: int, q: int, x: int) -> bool:
    """assocPhase: (e_p e_q) e_x and e_p (e_q e_x) carry opposite signs."""
    left = s[p][q] * s[p ^ q][x]
    right = s[q][x] * s[p][q ^ x]
    return left != right


def span(p: int, q: int, x: int) -> frozenset[int]:
    return frozenset({p, q, x, p ^ q, p ^ x, q ^ x, p ^ q ^ x})


def rank_mod(rows: list[list[int]], m: int) -> int:
    rows = [r[:] for r in rows]
    rank, ncol = 0, len(rows[0])
    for c in range(ncol):
        piv = next((r for r in range(rank, len(rows)) if rows[r][c] % m), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][c], -1, m)
        rows[rank] = [v * inv % m for v in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][c] % m:
                f = rows[r][c]
                rows[r] = [(a - f * b) % m for a, b in zip(rows[r], rows[rank], strict=True)]
        rank += 1
    return rank


def main() -> int:
    out: list[str] = []
    f4 = field(2, (1, 1))
    got1 = {g: counts(Tower(f4, g))["nil2"] for g in itertools.product(range(1, 4), repeat=2)}
    out.append(f"probe 1 F_4 A_2 nil2 by signature: {got1} (predicted 64 for all 9)")

    r = dual_numbers_f2()
    nil_scalars = sum(1 for a in range(r.size) if r.mul[a][a] == 0)
    got2 = counts(Tower(r, (1,)))["nil2"]
    out.append(f"probe 2 F_2[e]/(e^2) k=1 nil2 = {got2}; conjecture |R| * #(a^2=0) = {r.size * nil_scalars}")

    for n in (4, 5):
        s = sign_table(n)
        dim = 1 << n
        by_span: dict[frozenset[int], set[bool]] = {}
        for p, q, x in itertools.product(range(1, dim), repeat=3):
            if len({p, q, x}) < 3 or p ^ q == x:
                continue
            by_span.setdefault(span(p, q, x), set()).add(phase(s, p, q, x))
        true_all = sum(1 for p, q, x in itertools.product(range(dim), repeat=3) if phase(s, p, q, x))
        require_count = (dim - 2) * (dim - 4) * (dim + 6) // 2
        out.append(
            f"probe 3 control D={dim}: {true_all} phase-true triples, card_assocPhase_true gives {require_count}"
        )
        if true_all != require_count:
            print("\n".join(out))
            return 1
        mixed = sum(1 for v in by_span.values() if len(v) > 1)
        false_spaces = sum(1 for v in by_span.values() if v == {False})
        out.append(
            f"probe 3 D={dim}: {len(by_span)} three-spaces, {mixed} with both phases, "
            f"{false_spaces} phase-false (predicted 0 mixed, {4 if n == 4 else 60} phase-false)"
        )

    f3 = residues(3)
    rng = random.Random(20261128)  # noqa: S311 - reproducible sample, not secrets
    for g in ((2, 2, 2, 2), (1, 1, 1, 1), (1, 2, 1, 2)):
        t = Tower(f3, g)
        basis = [tuple(int(a == i) for a in range(16)) for i in range(16)]
        hist: dict[int, int] = {}
        found = 0
        while found < 2000:
            x = tuple(rng.randrange(3) for _ in range(16))
            if x == t.zero() or t.norm(x) != 0:
                continue
            found += 1
            cols = [t.mul(x, b) for b in basis]
            rk = rank_mod([list(c) for c in cols], 3)
            hist[rk] = hist.get(rk, 0) + 1
        out.append(f"probe 4 A_4 over F_3 g={g}: rank(L_x) histogram on 2000 isotropic x: {dict(sorted(hist.items()))}")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
