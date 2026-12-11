"""Exhaustive square-zero and idempotent counts of A_n over F_q, q odd.

The row A5-662 of gororoba-quantum states, for every odd prime p and n >= 2, that A_n over F_p
holds p^(2^n - 2) elements with x * x = 0 and p^(2^n - 2) + p^(2^(n-1) - 1) idempotents other
than 0 and 1. The same expressions in q are a conjecture for the fields F_9 and F_25 here, which
the record of PR 154 and the prediction record of the first run of 2026-12-11 state; the row does
not. This script enumerates every element of A_n over F_q and counts both sets, for q an odd prime, 9 or 25.

A_n is the Cayley-Dickson algebra built by the doubling (a, b)(c, d) = (ac - d* b, da + b c*)
from F_q with the identity as its star. The square x * x is read as a quadratic map: the
multiplication table of the doubling over the integers gives, per output index k, the monomials
x_i x_j with integer coefficients, and the field enters only afterwards. F_q for q = p^2 is
F_p[t] / (t^2 - r) with r a nonresidue; an element is the pair (a, b) of coordinate arrays
a + b t, and one coordinate costs two integer digits. No norm identity enters a count. The
arithmetic runs in int32, so count() rejects a q whose largest accumulated sum reaches 2^31, and
it rejects an index range outside 0 .. q^(2^n).

Controls, run by --self-test:

- the collected square form equals the recursive doubling on 100 seeded integer vectors with
  entries in -9 .. 9 at each of the dimensions 2, 4, 8 and 16;
- the left-alternative identity (x * x) * y = x * (x * y) holds on 50 seeded pairs with entries
  in -3 .. 3 at dimension 8 and fails on some of them at dimension 16. This samples one identity;
  it does not fix the sign convention of the table, and x * x is the same under the reversed
  product, so no count depends on that convention;
- A_2 over F_3 reads (9, 12) and A_2 over F_9 reads (81, 90), the closed forms;
- A_1 over F_3 reads (1, 0) against the closed form (1, 2), so the comparison can fail; A_1 over F_5
  reads (1, 2) and agrees with it, so the control shows a difference where -1 is a non-square and
  does not show that n >= 2 is the bound of the claim;
- two mutants of the square form change a count at q = 3 and q = 9: a flipped sign in the output
  index 1 changes the idempotent count, and a dropped monomial of output index 0 changes the
  square-zero count and the idempotent count, so the enumeration reads the form and the extension
  field branch runs;
- the index ranges of one case sum to the whole count, and an out-of-range or reversed range, a
  field outside the supported set and a q that overflows int32 raise;
- the retained results file passes check_results (a fixed multiset of 25 run identities (n, q, platform,
  source) over 17 (n, q) pairs, with source, platform and seconds on each row) and each of ten mutated copies is
  rejected; compare_with_retained rejects a changed retained count;
- --out refuses a path that exists.

The default run counts the cases that fit in about 10 s on one core, through A_3 over F_9
(43,046,721 elements), checks results.json, and compares each fresh count with the retained rows
of the same (n, q). results.json retains the larger cases with platform and seconds: it is a record
of computations on those cases and a finite check, and the Lean statement of A5-662 stays owed.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from collections import Counter
from collections.abc import Callable
from functools import partial
from pathlib import Path
from typing import Any

DEFAULT_CASES = "2:3,2:5,2:7,2:9,2:11,2:13,2:25,3:3,3:5,3:7,3:9"
NONRESIDUE = {9: (3, 2), 25: (5, 2)}  # q -> (p, r) with t^2 = r irreducible over F_p
RESULTS = Path(__file__).with_name("results.json")
TRIVIAL = 2  # the idempotents 0 and 1 are in every raw idempotent count
EXPECTED_RUNS = Counter(
    [
        (2, 3, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (2, 5, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (2, 7, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (2, 9, "host processor, numpy, one process", "f9.py"),
        (2, 11, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (2, 13, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (2, 25, "host processor, numpy, one process", "f9.py"),
        (3, 3, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (3, 3, "Kaggle processor, numpy, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 5, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (3, 5, "Kaggle processor, numpy, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 7, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (3, 7, "Kaggle processor, numpy, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 9, "host processor, numpy, one process", "f9.py"),
        (3, 11, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (3, 11, "Kaggle processor, numpy, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 13, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (3, 13, "Kaggle processor, numpy, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 17, "host processor, numpy, six concurrent processes, one index range each", "cd_count.py with cd_part.py"),
        (3, 17, "Kaggle Tesla T4, torch, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 19, "Kaggle Tesla T4, torch, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (3, 23, "Kaggle Tesla T4, torch, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (4, 3, "host processor, numpy, one process", "cd_count.py before the index-range edit"),
        (4, 3, "Kaggle processor, numpy, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
        (4, 3, "Kaggle Tesla T4, torch, private script kernel", "cd_count_kernel.py (cd_count.pushed.py)"),
    ]
)  # the run identities (n, q, platform, source) that results.json retains
EXPECTED_PAIRS = {(n, q) for n, q, _, _ in EXPECTED_RUNS}
EXPECTED_ROWS = sum(EXPECTED_RUNS.values())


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


def supported(q: int) -> bool:
    """Whether q is an odd prime, 9 or 25: the fields whose arithmetic count() carries."""
    return q in NONRESIDUE or (q >= 3 and q % 2 == 1 and all(q % d for d in range(3, int(q**0.5) + 1, 2)))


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
    require(n >= 1 and supported(q), f"q = {q} is neither an odd prime nor 9 or 25, or n = {n} < 1")
    require(total < 1 << 62, f"q^(2^n) = q^{dim} does not fit in int64")
    require(0 <= lo <= hi <= total, f"index range {lo}:{hi} is not inside 0:{total}")
    require(chunk > 0, "chunk must be positive")
    form = square_form(dim) if terms is None else terms
    p, r = NONRESIDUE.get(q, (q, 0))
    ext = q != p
    if ext:
        require(all((t * t - r) % p for t in range(p)), "t^2 = r is reducible")
    bound = max(sum(abs(c) for _, _, c in tk) for tk in form) * (1 + r) * (p - 1) ** 2
    require(bound < 1 << 31, f"q = {q} overflows int32 at level {n}: bound {bound}")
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


ROW_KEYS = (
    "n",
    "q",
    "elements",
    "square_zero",
    "idempotent_nontrivial",
    "predicted_square_zero",
    "predicted_idempotent_nontrivial",
    "platform",
    "source",
    "seconds",
)


def check_results(doc: dict[str, Any]) -> int:
    """Checks a results document: the fixed inventory of runs, the fields of every row, and
    each row's counts against the closed forms recomputed from its n and q."""
    rows = doc["rows"]
    require(len(rows) == EXPECTED_ROWS, f"{len(rows)} rows against the {EXPECTED_ROWS} retained runs")
    runs = Counter((row["n"], row["q"], row["platform"], row["source"]) for row in rows)
    require(runs == EXPECTED_RUNS, f"run inventory differs: {sorted((runs - EXPECTED_RUNS) + (EXPECTED_RUNS - runs))}")
    for row in rows:
        require(all(key in row for key in ROW_KEYS), f"{row}: a field is missing")
        n, q = row["n"], row["q"]
        require(n >= 2 and supported(q) and q % 2 == 1, f"{row}: outside the stated domain")
        want = predicted(n, q)
        require(row["elements"] == q ** (1 << n), f"{row}: element count")
        require((row["predicted_square_zero"], row["predicted_idempotent_nontrivial"]) == want, f"{row}: prediction")
        got = (row["square_zero"], row["idempotent_nontrivial"])
        require(got == want, f"{row}: counted {got} against {want}")
        require(bool(row["platform"]) and isinstance(row["platform"], str), f"{row}: platform")
        require(bool(row["source"]) and isinstance(row["source"], str), f"{row}: source")
        seconds = row["seconds"]
        require(isinstance(seconds, (int, float)) and 0 <= seconds < 1e5, f"{row}: seconds")
        if "ranges" in row:
            parts = row["seconds_per_range"]
            require(len(parts) == row["ranges"] and seconds == max(parts), f"{row}: range seconds")
    return len(rows)


def compare_with_retained(fresh: list[dict[str, Any]], doc: dict[str, Any]) -> None:
    """Requires every retained row of a freshly counted (n, q) to carry the fresh counts."""
    for new in fresh:
        same = [r for r in doc["rows"] if (r["n"], r["q"]) == (new["n"], new["q"])]
        require(len(same) > 0, f"no retained row for A_{new['n']} over F_{new['q']}")
        for old in same:
            have = (old["square_zero"], old["idempotent_nontrivial"])
            require(have == (new["square_zero"], new["idempotent_nontrivial"]), f"retained {old} differs from {new}")


def load_results() -> dict[str, Any]:
    doc: dict[str, Any] = json.loads(RESULTS.read_text(encoding="utf-8"))
    return doc


def raises(thunk: Callable[[], object]) -> bool:
    try:
        thunk()
    except (RuntimeError, KeyError, TypeError):
        return True
    return False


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
        require((z, i - TRIVIAL) == predicted(n, q), f"A_{n} over F_{q}: {(z, i - TRIVIAL)}")
    z1, i1 = count(1, 3)
    require((z1, i1 - TRIVIAL) == (1, 0), f"the n = 1 control read {(z1, i1 - TRIVIAL)}")
    require((1, 0) != predicted(1, 3), "the n = 1 control must differ from the closed form")
    z5, i5 = count(1, 5)
    require((z5, i5 - TRIVIAL) == (1, 2) == predicted(1, 5), f"A_1 over F_5 read {(z5, i5 - TRIVIAL)}")

    for q in (3, 9):
        flipped = square_form(4)
        i, j, c = flipped[1][0]
        flipped[1][0] = (i, j, -c)
        z, e = count(2, q, terms=flipped)
        require((z, e - TRIVIAL) != predicted(2, q), f"a flipped sign kept the counts at q = {q}")
        dropped = square_form(4)
        dropped[0] = [t for t in dropped[0] if t[:2] != (3, 3)]
        z, e = count(2, q, terms=dropped)
        require(z != predicted(2, q)[0], f"a dropped monomial kept the square-zero count at q = {q}")

    whole = count(3, 5)
    parts = [count(3, 5, lo=390625 * s // 3, hi=390625 * (s + 1) // 3) for s in range(3)]
    require(tuple(map(sum, zip(*parts, strict=True))) == whole, "index ranges do not sum to the whole count")
    for bad in ((81, 82), (-1, 5), (50, 10)):
        require(raises(partial(count, 2, 3, bad[0], bad[1])), f"range {bad} was accepted")
    for n, q in ((2, 2), (2, 4), (2, 15), (2, 1), (0, 3)):
        require(raises(partial(count, n, q)), f"A_{n} over F_{q} was accepted")
    require(raises(lambda: count(2, 65537, 65536, 65537)), "an int32 overflow was accepted")

    doc = load_results()
    require(check_results(doc) == EXPECTED_ROWS, "the retained results file")
    first = doc["rows"][0]

    def mutated(change: Callable[[dict[str, Any]], None]) -> dict[str, Any]:
        copy: dict[str, Any] = json.loads(json.dumps(doc))
        change(copy)
        return copy

    mutants: dict[str, Callable[[dict[str, Any]], None]] = {
        "truncated": lambda d: d["rows"].pop(),
        "extra row": lambda d: d["rows"].append(dict(d["rows"][0])),
        "n = 1 row": lambda d: d["rows"][0].update(n=1, q=3, elements=9, square_zero=1, idempotent_nontrivial=2),
        "even q": lambda d: d["rows"][0].update(q=4),
        "no source": lambda d: d["rows"][0].pop("source"),
        "no platform": lambda d: d["rows"][0].update(platform=""),
        "absurd seconds": lambda d: d["rows"][0].update(seconds=1e30),
        "range seconds": lambda d: d["rows"][-1].update(ranges=6, seconds_per_range=[1.0], seconds=1.0),
        "replaced run": lambda d: d["rows"].__setitem__(-1 if d["rows"][-1]["n"] == 4 else 0, dict(d["rows"][1])),
        "wrong count": lambda d: d["rows"][0].update(square_zero=first["square_zero"] + 1),
    }
    for name, change in mutants.items():
        require(raises(partial(check_results, mutated(change))), f"check_results accepted: {name}")
    fresh = [
        {
            "n": first["n"],
            "q": first["q"],
            "square_zero": first["square_zero"] + 1,
            "idempotent_nontrivial": first["idempotent_nontrivial"],
        }
    ]
    require(raises(lambda: compare_with_retained(fresh, doc)), "compare_with_retained accepted a changed count")
    require(raises(lambda: main(["--cases", "2:3", "--out", str(RESULTS)])), "--out accepted an existing path")


def parse_case(text: str) -> tuple[int, int]:
    n, q = (int(t) for t in text.split(":"))
    require(n >= 1 and supported(q), f"bad case {text}: n >= 1 and q an odd prime, 9 or 25")
    return n, q


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Square-zero and idempotent counts of A_n over F_q.")
    ap.add_argument("--cases", default=DEFAULT_CASES, help="comma-separated n:q cases, q an odd prime, 9 or 25")
    ap.add_argument("--range", default="", help="lo:hi element indices of a single case, to split a large count")
    ap.add_argument("--chunk", type=int, default=1 << 20)
    ap.add_argument("--out", default="", help="write the rows as JSON to this new path")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        print("self-test pass")
        return 0
    cases = [parse_case(case) for case in args.cases.split(",")]
    require(not args.range or len(cases) == 1, "--range takes exactly one case")
    out = Path(args.out) if args.out else None
    require(out is None or not out.exists(), f"--out {args.out} exists; it names a new path")
    ok = True
    rows: list[dict[str, Any]] = []
    for n, q in cases:
        want = predicted(n, q)
        t0 = time.monotonic()
        if args.range:
            lo, hi = (int(t) for t in args.range.split(":"))
            z, i = count(n, q, lo, hi, args.chunk)
            row: dict[str, Any] = {"n": n, "q": q, "lo": lo, "hi": hi, "square_zero": z, "idempotent_raw": i}
        else:
            z, i = count(n, q, chunk=args.chunk)
            got = (z, i - TRIVIAL)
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
    if not args.range and args.cases == DEFAULT_CASES:
        doc = load_results()
        compare_with_retained(rows, doc)
        print(f"results.json: {check_results(doc)} rows pass; {len(rows)} fresh counts equal the retained rows")
    if out is not None and ok:
        out.write_text(json.dumps({"rows": rows}, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
