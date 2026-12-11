#!/usr/bin/env python3
# ruff: noqa
# fmt: off
"""Exhaustive counts of square-zero and idempotent elements of the
Cayley-Dickson algebra A_n over a prime field F_p, read from the
multiplication table of the doubling (a, b)(c, d) = (a c - d* b, d a + b c*).
"""
import argparse
import json
import random
import sys
import time

DEFAULT = "--cases 4:3,3:17,3:19,3:23 --backend torch --chunk 16777216 --budget-s 400 --out result.json"  # a kernel build fills this in; a non-empty value replaces argv


def cd_mul(x, y):
    n = len(x)
    if n == 1:
        return [x[0] * y[0]]
    h = n // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]

    def conj(v):
        return [v[0]] + [-t for t in v[1:]]

    left = [s - t for s, t in zip(cd_mul(a, c), cd_mul(conj(d), b))]
    right = [s + t for s, t in zip(cd_mul(d, a), cd_mul(b, conj(c)))]
    return left + right


def table(dim):
    out = {}
    for i in range(dim):
        for j in range(dim):
            ei = [0] * dim
            ej = [0] * dim
            ei[i] = 1
            ej[j] = 1
            nz = [(k, s) for k, s in enumerate(cd_mul(ei, ej)) if s]
            if len(nz) != 1 or abs(nz[0][1]) != 1:
                raise ValueError("basis product is not a signed basis vector")
            out[i, j] = nz[0]
    return out


def square_form(dim):
    """x * x as a quadratic map: per output index, the (i, j, coefficient)
    monomials collected from the table with i <= j."""
    coeff = {}
    for (i, j), (k, s) in table(dim).items():
        key = (k, min(i, j), max(i, j))
        coeff[key] = coeff.get(key, 0) + s
    terms = [[] for _ in range(dim)]
    for (k, i, j), c in sorted(coeff.items()):
        if c:
            terms[k].append((i, j, c))
    return terms


def square_by_form(x, terms):
    return [sum(c * x[i] * x[j] for i, j, c in tk) for tk in terms]


def predict(n, p):
    dim = 1 << n
    return p ** (dim - 2), p ** (dim - 2) + p ** (dim // 2 - 1)


def count(n, p, backend, chunk, deadline):
    dim = 1 << n
    total = p ** dim
    terms = square_form(dim)
    if backend == "torch":
        import torch

        dev = torch.device("cuda")

        def arange(a, b):
            return torch.arange(a, b, dtype=torch.int64, device=dev)

        def to32(v):
            return v.to(torch.int32)

        def fdiv(v):
            return torch.div(v, p, rounding_mode="floor")
    else:
        import numpy as np

        def arange(a, b):
            return np.arange(a, b, dtype=np.int64)

        def to32(v):
            return v.astype(np.int32)

        def fdiv(v):
            return v // p

    n_zero = 0
    n_idem = 0
    start = 0
    while start < total:
        if deadline is not None and time.monotonic() > deadline:
            return None
        end = min(start + chunk, total)
        idx = arange(start, end)
        xs = []
        for _ in range(dim):
            xs.append(to32(idx % p))
            idx = fdiv(idx)
        zmask = None
        imask = None
        for k in range(dim):
            acc = xs[0] * 0
            for i, j, c in terms[k]:
                acc = acc + c * (xs[i] * xs[j])
            r = acc % p
            z = r == 0
            e = r == xs[k]
            zmask = z if zmask is None else zmask & z
            imask = e if imask is None else imask & e
        n_zero += int(zmask.sum())
        n_idem += int(imask.sum())
        start = end
    return n_zero, n_idem - 2  # 0 and 1 are the trivial idempotents


def self_test():
    rng = random.Random(20261211)
    for dim in (2, 4, 8, 16):
        terms = square_form(dim)
        for _ in range(100):
            x = [rng.randrange(-9, 10) for _ in range(dim)]
            if square_by_form(x, terms) != cd_mul(x, x):
                raise AssertionError("square form differs from the doubling at dim %d" % dim)

    def alt_defects(dim):
        bad = 0
        for _ in range(50):
            x = [rng.randrange(-3, 4) for _ in range(dim)]
            y = [rng.randrange(-3, 4) for _ in range(dim)]
            if cd_mul(cd_mul(x, x), y) != cd_mul(x, cd_mul(x, y)):
                bad += 1
        return bad

    if alt_defects(8) != 0:
        raise AssertionError("the dim 8 table must be alternative")
    if alt_defects(16) == 0:
        raise AssertionError("the dim 16 table must fail alternativity")
    got = count(2, 3, "numpy", 1 << 20, None)
    if got != (9, 12) or got != predict(2, 3):
        raise AssertionError("A_2 over F_3: %r" % (got,))
    got1 = count(1, 3, "numpy", 1 << 20, None)
    if got1 != (1, 0) or got1 == predict(1, 3):
        raise AssertionError("n = 1 control must read (1, 0) and differ from the closed form: %r" % (got1,))


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", default="2:3")
    ap.add_argument("--backend", default="numpy", choices=("numpy", "torch"))
    ap.add_argument("--chunk", type=int, default=1 << 21)
    ap.add_argument("--budget-s", type=float, default=0.0)
    ap.add_argument("--out", default="")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        print("self-test pass")
        return 0
    backend = args.backend
    device = "cpu"
    if backend == "torch":
        try:
            import torch

            if torch.cuda.is_available():
                device = torch.cuda.get_device_name(0)
            else:
                backend = "numpy"
        except ImportError:
            backend = "numpy"
    t0 = time.monotonic()
    deadline = t0 + args.budget_s if args.budget_s > 0 else None
    rows = []
    rate = None
    ok = True
    for case in args.cases.split(","):
        n, p = (int(t) for t in case.split(":"))
        total = p ** (1 << n)
        pz, pi = predict(n, p)
        row = {"n": n, "p": p, "elements": total, "predicted_square_zero": pz,
               "predicted_idempotent_nontrivial": pi, "backend": backend, "device": device}
        if deadline is not None and rate is not None and time.monotonic() + total / rate > deadline:
            row["status"] = "skip: time budget"
        else:
            t1 = time.monotonic()
            got = count(n, p, backend, args.chunk, deadline)
            dt = time.monotonic() - t1
            if got is None:
                row["status"] = "skip: time budget reached inside the case"
            else:
                row["square_zero"] = got[0]
                row["idempotent_nontrivial"] = got[1]
                row["seconds"] = round(dt, 3)
                row["status"] = "match" if got == (pz, pi) else "MISMATCH"
                ok = ok and got == (pz, pi)
                rate = max(rate or 0.0, total / max(dt, 1e-6))
        rows.append(row)
        print(json.dumps(row, sort_keys=True), flush=True)
    text = json.dumps({"requested_backend": args.backend, "rows": rows}, indent=1, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w") as fh:
            fh.write(text)
    return 0 if ok else 1


if __name__ == "__main__":
    code = main(DEFAULT.split() if DEFAULT else sys.argv[1:])
    if code:
        raise SystemExit(code)
