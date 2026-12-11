"""Exhaustive square-zero and idempotent counts of A_n over F_q for q odd and n >= 2.

The row A5-662 of gororoba-quantum states that A_n over an odd field F_q holds q^(2^n - 2)
elements with x * x = 0 and q^(2^n - 2) + q^(2^(n-1) - 1) idempotents other than 0 and 1. This
script enumerates every element of A_n over F_q and counts both sets, for q prime or q = p^2.

A_n is the Cayley-Dickson algebra built by the doubling (a, b)(c, d) = (ac - d* b, da + b c*)
from F_q with the identity as its star. The square x * x is read as a quadratic map: the
multiplication table of the doubling over the integers gives, per output index k, the monomials
x_i x_j with integer coefficients, and the field enters only afterwards. F_q for q = p^2 is
F_p[t] / (t^2 - r) with r a nonresidue; an element is the pair (a, b) of coordinate arrays
a + b t, and one coordinate costs two integer digits. No norm identity enters a count.

Controls, run by --self-test:

- the collected square form equals the recursive doubling on random integer vectors at
  dimensions 2, 4, 8 and 16;
- x * (x * y) = (x * x) * y holds on random integer vectors at dimension 8 and fails at 16, so
  the table is the octonion table and the sedenion table, not a lookalike;
- A_2 over F_3 reads (9, 12) and A_2 over F_9 reads (81, 90), the closed forms;
- A_1 over F_3 reads (1, 0) against the closed form (1, 2), so the comparison can fail: the
  closed forms hold for n >= 2 only;
- a sign flip in the square form changes a count, so the enumeration reads the table;
- the index ranges of one case sum to the whole count;
- every row of results.json agrees with the closed forms recomputed from its n and q.

The default run counts the cases that fit in about 10 s on one core, through A_3 over F_9 (43,046,721
elements). results.json retains the larger cases with platform and seconds: it is a record of
computations on those cases and a finite check, and the Lean statement of A5-662 stays owed.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from pathlib import Path

DEFAULT_CASES = "2:3,2:5,2:7,2:9,2:11,2:13,2:25,3:3,3:5,3:7,3:9"
NONRESIDUE = {9: (3, 2), 25: (5, 2)}  # q -> (p, r) with t^2 = r irreducible over F_p
RESULTS = Path(__file__).with_name("results.json")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def cd_mul(x: list[int], y: list[int]) -> list[int]:
    """Product of the doubling (a, b)(c, d) = (ac - d* b, da + b c*) on integer vectors."""
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]

    def conj(v: list[int]) -> list[int]:
        return [v[0]] + [-t for t in v[1:]]

    left = [s - t for s, t in zip(cd_mul(a, c), cd_mul(conj(d), b), strict=True)]
    right = [s + t for s, t in zip(cd_mul(d, a), cd_mul(b, conj(c)), strict=True)]
    return left + right


def square_form(dim: int) -> list[list[tuple[int, int, int]]]:
    """x * x as a quadratic map: per output index k, the monomials (i, j, c) with i <= j."""
    coeff: dict[tuple[int, int, int], int] = {}
    for i in range(dim):
        for j in range(dim):
            ei = [int(t == i) for t in range(dim)]
            ej = [int(t == j) for t in range(dim)]
            nonzero = [(k, s) for k, s in enumerate(cd_mul(ei, ej)) if s]
            require(len(nonzero) == 1 and abs(nonzero[0][1]) == 1, "basis product is not a signed basis vector")
            k, s = nonzero[0]
            key = (k, min(i, j), max(i, j))
            coeff[key] = coeff.get(key, 0) + s
    terms: list[list[tuple[int, int, int]]] = [[] for _ in range(dim)]
    for (k, i, j), c in sorted(coeff.items()):
        if c:
            terms[k].append((i, j, c))
    return terms


def square_by_form(x: list[int], terms: list[list[tuple[int, int, int]]]) -> list[int]:
    return [sum(c * x[i] * x[j] for i, j, c in tk) for tk in terms]


def predicted(n: int, q: int) -> tuple[int, int]:
    """A5-662: (square-zero count, nontrivial idempotent count), stated for odd q and n >= 2."""
    dim = 1 << n
    return q ** (dim - 2), q ** (dim - 2) + q ** (dim // 2 - 1)


def count(
    n: int,
    q: int,
    lo: int = 0,
    hi: int | None = None,
    chunk: int = 1 << 20,
    terms: list[list[tuple[int, int, int]]] | None = None,
) -> tuple[int, int]:
    """Counts over the element indices lo .. hi - 1 of F_q^(2^n), base-q digits lowest first.

    Returns (square-zero count, idempotent count including 0 and 1 when the range holds them).
    Index digit v of an element is a + p b for q = p^2 and v itself for q = p."""
    import numpy as np

    dim = 1 << n
    total = q**dim
    hi = total if hi is None else hi
    form = square_form(dim) if terms is None else terms
    p, r = NONRESIDUE.get(q, (q, 0))
    ext = q != p
    require(ext or all(q % d for d in range(2, int(q**0.5) + 1)), f"q = {q} is neither a prime nor 9 or 25")
    if ext:
        require(all((t * t - r) % p for t in range(p)), "t^2 = r is reducible")
    n_zero = n_idem = 0
    for start in range(lo, hi, chunk):
        idx = np.arange(start, min(start + chunk, hi), dtype=np.int64)
        a, b = [], []
        for _ in range(dim):
            v = idx % q
            idx = idx // q
            a.append((v % p).astype(np.int32) if ext else v.astype(np.int32))
            if ext:
                b.append((v // p).astype(np.int32))
        zero_mask = np.ones(len(a[0]), dtype=bool)
        idem_mask = np.ones(len(a[0]), dtype=bool)
        for k in range(dim):
            ra = a[0] * 0
            rb = a[0] * 0
            for i, j, c in form[k]:
                if ext:
                    ra = ra + c * (a[i] * a[j] + r * b[i] * b[j])
                    rb = rb + c * (a[i] * b[j] + b[i] * a[j])
                else:
                    ra = ra + c * (a[i] * a[j])
            ra = ra % p
            z = ra == 0
            e = ra == a[k]
            if ext:
                rb = rb % p
                z = z & (rb == 0)
                e = e & (rb == b[k])
            zero_mask &= z
            idem_mask &= e
        n_zero += int(zero_mask.sum())
        n_idem += int(idem_mask.sum())
    return n_zero, n_idem


def nontrivial(n: int, q: int, raw: int) -> int:
    """Idempotent count of the whole space without 0 and 1."""
    return raw - 2


def check_results(path: Path) -> int:
    """Checks every row of the retained results file against the closed forms."""
    doc = json.loads(path.read_text(encoding="utf-8"))
    rows = doc["rows"]
    require(len(rows) > 0, "results file holds no row")
    for row in rows:
        n, q = row["n"], row["q"]
        want = predicted(n, q)
        require(row["elements"] == q ** (1 << n), f"{row}: element count")
        require((row["predicted_square_zero"], row["predicted_idempotent_nontrivial"]) == want, f"{row}: prediction")
        got = (row["square_zero"], row["idempotent_nontrivial"])
        require(got == want, f"{row}: counted {got} against {want}")
        require(row["seconds"] >= 0, f"{row}: seconds")
    return len(rows)


def self_test() -> None:
    rng = random.Random(20261211)  # noqa: S311  fixed-seed test vectors, no secret
    for dim in (2, 4, 8, 16):
        terms = square_form(dim)
        for _ in range(100):
            x = [rng.randrange(-9, 10) for _ in range(dim)]
            require(square_by_form(x, terms) == cd_mul(x, x), f"square form differs from the doubling at dim {dim}")

    def alternativity_defects(dim: int) -> int:
        bad = 0
        for _ in range(50):
            x = [rng.randrange(-3, 4) for _ in range(dim)]
            y = [rng.randrange(-3, 4) for _ in range(dim)]
            bad += cd_mul(cd_mul(x, x), y) != cd_mul(x, cd_mul(x, y))
        return bad

    require(alternativity_defects(8) == 0, "the dimension 8 table must be alternative")
    require(alternativity_defects(16) > 0, "the dimension 16 table must fail alternativity")

    for n, q in ((2, 3), (2, 9)):
        z, i = count(n, q)
        require((z, nontrivial(n, q, i)) == predicted(n, q), f"A_{n} over F_{q}: {(z, i - 2)}")
    z1, i1 = count(1, 3)
    require((z1, nontrivial(1, 3, i1)) == (1, 0), f"the n = 1 control read {(z1, i1 - 2)}")
    require((1, 0) != predicted(1, 3), "the n = 1 control must differ from the closed form")

    flipped = square_form(4)
    k, (i, j, c) = 1, flipped[1][0]
    flipped[k][0] = (i, j, -c)
    z, i2 = count(2, 3, terms=flipped)
    require((z, i2 - 2) != predicted(2, 3), "a flipped sign kept the counts")

    whole = count(3, 5)
    parts = [count(3, 5, lo=390625 * s // 3, hi=390625 * (s + 1) // 3) for s in range(3)]
    require(tuple(map(sum, zip(*parts, strict=True))) == whole, "index ranges do not sum to the whole count")
    check_results(RESULTS)


def parse_case(text: str) -> tuple[int, int]:
    n, q = (int(t) for t in text.split(":"))
    require(n >= 1 and q >= 2, f"bad case {text}")
    return n, q


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Square-zero and idempotent counts of A_n over F_q.")
    ap.add_argument("--cases", default=DEFAULT_CASES, help="comma-separated n:q cases, q prime, 9 or 25")
    ap.add_argument("--range", default="", help="lo:hi element indices, for one case, to split a large count")
    ap.add_argument("--chunk", type=int, default=1 << 20)
    ap.add_argument("--out", default="", help="write the rows as JSON to this path")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        print("self-test pass")
        return 0
    ok = True
    rows: list[dict[str, object]] = []
    for case in args.cases.split(","):
        n, q = parse_case(case)
        want = predicted(n, q)
        t0 = time.monotonic()
        if args.range:
            lo, hi = (int(t) for t in args.range.split(":"))
            z, i = count(n, q, lo, hi, args.chunk)
            row: dict[str, object] = {"n": n, "q": q, "lo": lo, "hi": hi, "square_zero": z, "idempotent_raw": i}
        else:
            z, i = count(n, q, chunk=args.chunk)
            got = (z, nontrivial(n, q, i))
            ok = ok and got == want
            row = {
                "n": n,
                "q": q,
                "elements": q ** (1 << n),
                "square_zero": z,
                "idempotent_nontrivial": got[1],
                "predicted_square_zero": want[0],
                "predicted_idempotent_nontrivial": want[1],
                "status": "match" if got == want else "MISMATCH",
            }
        row["seconds"] = round(time.monotonic() - t0, 3)
        rows.append(row)
        print(json.dumps(row, sort_keys=True), flush=True)
    if args.out:
        Path(args.out).write_text(json.dumps({"rows": rows}, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    if not args.range and args.cases == DEFAULT_CASES:
        print(f"results.json: {check_results(RESULTS)} rows agree with the closed forms")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
