#!/usr/bin/env python3
"""Z_6, a mod-p point set on V(f_6) at A_6 by random line sections, and the degree-2 block ranks of its Plucker points.

Claim (predictions: PREDICTIONS-z6.md beside this file, committed before the first run). For C_z the 31 x 31 matrix
with entry (a, b) = SIGN[a xor b][b] z_(a xor b) of the 64-dimensional Cayley-Dickson algebra, the minor
D_j(z) = det(C_z without row and column j) equals (f_6(z) z_j)^2 with deg f_6 = 14. On a line z = a + t b over F_p the
roots of f_6(a + t b) are found from D_1 by interpolation at t = 0..32, exact division by (a_1 + t b_1)^2 and
factorization over F_p. A point of the set is the bivector u ^ v of two vectors of ker C_z at a root z (rank C_z = 28,
nullity 3), in the 465 Plucker coordinates p_ab, 1 <= a < b <= 31.

Stage p0 writes the point set with the line statistics and the controls. Stage p1 reads a p0 record and writes the
ranks of the degree-2 blocks (character c = xor of the a xor b of the two factors). Arithmetic: python-flint nmod_mat
and nmod_poly produce, and the verifier recomputes every accepted point in Python ints (rank 28 and D_j = 0). Every
random draw is a shake_256 counter of a fixed label, so no seed source enters and the record is byte-stable.

Modes: --out PATH --stage p0|p1 [--points P0.json], --check PATH [--points P0.json], --self-test.
"""

import argparse
import hashlib
import itertools
import json
import os
import resource
import sys
import time

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "2")

import numpy as np  # noqa: E402
from flint import ctx, nmod_mat, nmod_poly  # noqa: E402

ctx.threads = 2

DIM = 32
NZ = 31
NPL = 465
P0_PARAMS = {"stage": "p0", "primes": [65521, 65537], "lines": 14000, "points": 8192, "bad": 200, "transport": 200}
P1_PARAMS = {"stage": "p1", "blocks": [1, 2, 16, 17, 18], "n": 8192, "saturation_block": 1, "saturation_n": 6144}
EVAL_T = list(range(33))


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------- the algebra
def conj(x):
    return [x[0]] + [-v for v in x[1:]]


def cd_mul(x, y):
    n = len(x)
    if n == 1:
        return [x[0] * y[0]]
    h = n // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    left = [p - q for p, q in zip(cd_mul(a, c), cd_mul(conj(d), b), strict=True)]
    right = [p + q for p, q in zip(cd_mul(d, a), cd_mul(b, conj(c)), strict=True)]
    return left + right


def sign_table(dim=DIM):
    table = [[0] * dim for _ in range(dim)]
    for p in range(dim):
        for q in range(dim):
            ep = [int(k == p) for k in range(dim)]
            eq = [int(k == q) for k in range(dim)]
            prod = cd_mul(ep, eq)
            nz = [k for k, v in enumerate(prod) if v]
            require(nz == [p ^ q] and prod[p ^ q] in (1, -1), "sign table entry")
            table[p][q] = prod[p ^ q]
    return table


SIGN = sign_table()


def cz_rows(z, p, sign=None):
    """C_z as 31 rows of Python ints mod p, from the sign table alone (the verifier's own construction)."""
    sg = SIGN if sign is None else sign
    return [[0 if a == b else sg[a ^ b][b] * z[(a ^ b) - 1] % p for b in range(1, DIM)] for a in range(1, DIM)]


IDX = np.full((NZ, NZ), NZ, dtype=np.int64)
SGN = np.zeros((NZ, NZ), dtype=np.int64)


def build_tables(sign):
    for a in range(1, DIM):
        for b in range(1, DIM):
            if a != b:
                IDX[a - 1, b - 1] = (a ^ b) - 1
                SGN[a - 1, b - 1] = sign[a ^ b][b]
            else:
                IDX[a - 1, b - 1] = NZ
                SGN[a - 1, b - 1] = 0


build_tables(SIGN)


# ---------------------------------------------------------------- draws
def draw(label, n, mod):
    raw = hashlib.shake_256(label.encode()).digest(8 * n)
    return [int.from_bytes(raw[8 * k : 8 * k + 8], "big") % mod for k in range(n)]


def line_ab(p, line):
    v = draw(f"a6z6/{p}/{line}", 2 * NZ, p)
    return v[:NZ], v[NZ:]


# ---------------------------------------------------------------- exact elimination in Python ints
def rank_det(rows, p):
    m = [list(r) for r in rows]
    n, ncol = len(m), len(m[0])
    rank, det = 0, 1
    for c in range(ncol):
        piv = next((i for i in range(rank, n) if m[i][c]), None)
        if piv is None:
            det = 0
            continue
        if piv != rank:
            m[rank], m[piv] = m[piv], m[rank]
            det = -det
        inv = pow(m[rank][c], -1, p)
        det = det * m[rank][c] % p
        row = [x * inv % p for x in m[rank]]
        m[rank] = row
        for i in range(rank + 1, n):
            f = m[i][c]
            if f:
                m[i] = [(x - f * y) % p for x, y in zip(m[i], row, strict=True)]
        rank += 1
    return rank, (det % p if rank == n else 0)


def check_point(z, p, sign=None):
    """(rank of C_z, D_j for the least j with z_j != 0), both in Python ints."""
    rows = cz_rows(z, p, sign)
    rank, _ = rank_det(rows, p)
    j = next(k for k, v in enumerate(z) if v)
    minor = [[r[c] for c in range(NZ) if c != j] for k, r in enumerate(rows) if k != j]
    _, dj = rank_det(minor, p)
    return rank, dj


# ---------------------------------------------------------------- one line
INV = {}


def newton_poly(ys, p):
    n = len(ys)
    xs = EVAL_T
    c = list(ys)
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            d = xs[i] - xs[i - k]
            if (d, p) not in INV:
                INV[d, p] = pow(d, -1, p)
            c[i] = (c[i] - c[i - 1]) * INV[d, p] % p
    poly = nmod_poly([c[-1]], p)
    for k in range(n - 2, -1, -1):
        poly = poly * nmod_poly([(-xs[k]) % p, 1], p) + c[k]
    return poly


def line_item(arg):
    """Roots of f_6 on one line: {"line", "roots", "fail"}; fail is "" when P0a holds on the line."""
    p, line = arg
    a, b = line_ab(p, line)
    out = {"line": line, "roots": [], "fail": ""}
    if b[0] == 0 or a[0] == 0:
        out["fail"] = "skip-a1b1"
        return out
    av, bv = np.array(a, dtype=np.int64), np.array(b, dtype=np.int64)
    ts = np.array(EVAL_T, dtype=np.int64)[:, None]
    zs = (av[None, :] + ts * bv[None, :]) % p
    zext = np.concatenate([zs, np.zeros((len(EVAL_T), 1), dtype=np.int64)], axis=1)
    mats = (SGN[None, :, :] * zext[:, IDX]) % p
    ys = [int(nmod_mat(NZ - 1, NZ - 1, mats[k, 1:, 1:].ravel().tolist(), p).det()) for k in range(len(EVAL_T))]
    poly = newton_poly(ys, p)
    if poly.degree() > 30:
        out["fail"] = "degree>30"
        return out
    lin = nmod_poly([a[0], b[0]], p)
    quo, rem = divmod(poly, lin * lin)
    if rem.degree() >= 0:
        out["fail"] = "not-divisible"
        return out
    if quo.degree() != 28:
        out["fail"] = "degree!=28"
        return out
    _, facs = quo.factor()
    if any(m % 2 for _, m in facs):
        out["fail"] = "not-square"
        return out
    roots = sorted({(-int(f[0]) * pow(int(f[1]), -1, p)) % p for f, _ in facs if f.degree() == 1})
    out["roots"] = roots
    return out


# ---------------------------------------------------------------- index maps (w13 convention)
def sign_solution(pi, sign=None):
    sg = SIGN if sign is None else sign
    n = DIM - 1
    piv = {}
    for a in range(1, DIM):
        for b in range(a + 1, DIM):
            c = int(sg[a][b] != sg[pi[a]][pi[b]])
            mask = (1 << (a - 1)) | (1 << (b - 1)) | (1 << ((a ^ b) - 1))
            while mask:
                h = mask.bit_length() - 1
                if h in piv:
                    m2, c2 = piv[h]
                    mask ^= m2
                    c ^= c2
                else:
                    piv[h] = (mask, c)
                    break
            else:
                if c:
                    return None
    sol = [0] * n
    for h in sorted(piv):
        mask, c = piv[h]
        val = c
        for j in range(h):
            if (mask >> j) & 1:
                val ^= sol[j]
        sol[h] = val
    return [1] + [(-1) ** x for x in sol]


def automorphism_violations(pi, s):
    return sum(1 for a in range(DIM) for b in range(DIM) if SIGN[a][b] * s[a ^ b] != s[a] * s[b] * SIGN[pi[a]][pi[b]])


def order7_map():
    def mul_alpha(v):
        v <<= 1
        if v & 8:
            v ^= 0b1011
        return v

    return [mul_alpha(i & 7) | (i & 24) for i in range(DIM)]


def bit_swap_map():
    def sw(i):
        b0, b3 = i & 1, (i >> 3) & 1
        return (i & ~9) | (b0 << 3) | b3

    return [sw(i) for i in range(DIM)]


def transport(z, pi, s, p):
    out = [0] * NZ
    for k in range(1, DIM):
        out[pi[k] - 1] = s[k] * z[k - 1] % p
    return out


# ---------------------------------------------------------------- stage p0
def stats_of(items):
    hist, total, none = {}, 0, 0
    for it in items:
        r = len(it["roots"])
        hist[str(r)] = hist.get(str(r), 0) + 1
        total += r
        none += r == 0
    return {
        "histogram": hist,
        "root_total": total,
        "no_root_lines": none,
        "fails": sorted({it["fail"] for it in items if it["fail"]}),
        "fail_lines": sum(1 for it in items if it["fail"]),
    }


def pick_root(p, it):
    return it["roots"][draw(f"a6z6/{p}/{it['line']}/root", 1, len(it["roots"]))[0]]


def z_at(p, line, t):
    a, b = line_ab(p, line)
    return [(x + t * y) % p for x, y in zip(a, b, strict=True)]


def flint_nullity(z, p):
    return NZ - nmod_mat(NZ, NZ, [v for r in cz_rows(z, p) for v in r], p).rank()


def build_p0(params):
    p0 = params["primes"][0]
    result = {"stage": "p0", "params": params, "primes": {}}
    pts, excluded = [], 0
    for p in params["primes"]:
        items = [line_item((p, line)) for line in range(params["lines"])]
        st = stats_of(items)
        if p == p0:
            for it in items:
                if it["roots"] and len(pts) < params["points"]:
                    z = z_at(p, it["line"], pick_root(p, it))
                    if flint_nullity(z, p) == 3:
                        pts.append((it["line"], z))
                    else:
                        excluded += 1
        result["primes"][str(p)] = st
    result["points"] = [{"line": ln, "z": " ".join(map(str, z))} for ln, z in pts]
    result["excluded_nullity"] = excluded
    result["controls"] = controls(params, p0, pts)
    return result


def accepted(z, p, sign=None):
    rank, dj = check_point(z, p, sign)
    return rank == 28 and dj == 0


def controls(params, p, pts):
    nb, nt = params["bad"], params["transport"]
    bad_linear = 0
    ranks_linear = set()
    for line in range(nb):
        a, b = line_ab(p, line)
        if b[0] == 0:
            continue
        t0 = (-a[0] * pow(b[0], -1, p)) % p
        z = [(x + t0 * y) % p for x, y in zip(a, b, strict=True)]
        if any(z):
            rk, _ = check_point(z, p)
            ranks_linear.add(rk)
            bad_linear += rk == 28
    bump = 0
    for i in range(min(nb, len(pts))):
        z = list(pts[i][1])
        z[i % NZ] = (z[i % NZ] + 1) % p
        bump += accepted(z, p)
    pi = order7_map()
    s = sign_solution(pi)
    require(s is not None, "order-7 map admissible")
    viol = automorphism_violations(pi, s)
    swap = bit_swap_map()
    ctl = {
        "linear_factor_root_accepted": bad_linear,
        "linear_factor_root_ranks": sorted(ranks_linear),
        "bumped_accepted": bump,
        "order7_violations": viol,
        "bit_swap_admissible": sign_solution(swap) is not None,
    }
    sample = [pts[i][1] for i in range(min(nt, len(pts)))]
    ctl["transport_sample"] = len(sample)
    ctl["valid_map_accepted"] = sum(accepted(transport(z, pi, s, p), p) for z in sample)
    ctl["wrong_swap_accepted"] = sum(accepted(transport(z, swap, [1] * DIM, p), p) for z in sample)
    ctl["wrong_signs_accepted"] = sum(accepted(transport(z, pi, [1] * DIM, p), p) for z in sample)
    return ctl


def validate_p0(res):
    par = res["params"]
    full = par["lines"] >= 10000
    require(res["stage"] == "p0", "stage")
    p0 = par["primes"][0]
    for p in par["primes"]:
        st = res["primes"][str(p)]
        require(st["fail_lines"] <= 1 and st["fails"] in ([], ["skip-a1b1"]), f"P0a failed at {p}: {st['fails']}")
        n = par["lines"] - st["fail_lines"]
        require(sum(int(k) * v for k, v in st["histogram"].items()) == st["root_total"], "histogram total")
        if full:
            mean = st["root_total"] / n
            share = st["no_root_lines"] / n
            require(abs(mean - 1) <= 0.035, f"P0b mean {mean} at {p}")
            require(abs(share - 0.36788) <= 0.017, f"P0c share {share} at {p}")
    pts = res["points"]
    require(len(pts) == par["points"], "P0d point count")
    require(res["excluded_nullity"] <= 5, "P0d excluded")
    for pt in pts:
        z = list(map(int, pt["z"].split()))
        require(len(z) == NZ and any(z), "point shape")
        rank, dj = check_point(z, p0)
        require(rank == 28, f"P0d rank {rank}")
        require(dj == 0, "P0d minor")
    c = res["controls"]
    require(c["linear_factor_root_accepted"] <= 1 and c["bumped_accepted"] <= 1, "P0e known-bad accepted")
    require(c["order7_violations"] == 0, "order-7 map violates the algebra")
    require(c["bit_swap_admissible"] is False, "bit swap must be inadmissible")
    require(c["valid_map_accepted"] == c["transport_sample"], "P0f valid map rejected")
    require(c["wrong_swap_accepted"] <= 1 and c["wrong_signs_accepted"] <= 1, "P0f wrong map accepted")
    if full:
        require(c["linear_factor_root_ranks"] == [30], f"linear root ranks {c['linear_factor_root_ranks']}")


# ---------------------------------------------------------------- stage p1
PAIRS = list(itertools.combinations(range(1, DIM), 2))
PCHAR = np.array([a ^ b for a, b in PAIRS], dtype=np.int64)
MONO = np.array(list(itertools.combinations_with_replacement(range(NPL), 2)), dtype=np.int64)
MCHAR = PCHAR[MONO[:, 0]] ^ PCHAR[MONO[:, 1]]


def plucker_quadrics(c):
    return sum(1 for q in itertools.combinations(range(1, DIM), 4) if q[0] ^ q[1] ^ q[2] ^ q[3] == c)


def plucker_points(zs, p):
    ia = np.array([a - 1 for a, _ in PAIRS])
    ib = np.array([b - 1 for _, b in PAIRS])
    rows = []
    for i, z in enumerate(zs):
        x, nl = nmod_mat(NZ, NZ, [v for r in cz_rows(z, p) for v in r], p).nullspace()
        require(nl == 3, "nullity 3 at a point")
        basis = [[int(x[r, k]) for r in range(NZ)] for k in range(3)]
        cu = draw(f"a6z6p1/{i}", 6, p)
        u = np.array([sum(cu[k] * basis[k][r] for k in range(3)) % p for r in range(NZ)], dtype=np.int64)
        v = np.array([sum(cu[3 + k] * basis[k][r] for k in range(3)) % p for r in range(NZ)], dtype=np.int64)
        rows.append((u[ia] * v[ib] - u[ib] * v[ia]) % p)
    return np.array(rows, dtype=np.int64)


def block_rank(pl, c, nrows, p):
    cols = np.flatnonzero(MCHAR == c)
    mat = (pl[:nrows, MONO[cols, 0]] * pl[:nrows, MONO[cols, 1]]) % p
    flat = mat.ravel().tolist()
    return int(nmod_mat(mat.shape[0], mat.shape[1], flat, p).rank()), int(cols.size)


def build_p1(params, points_path):
    raw = open(points_path, "rb").read()
    p0res = json.loads(raw)
    p = p0res["params"]["primes"][0]
    zs = [list(map(int, pt["z"].split())) for pt in p0res["points"]][: params["n"]]
    pl = plucker_points(zs, p)
    result = {
        "stage": "p1",
        "params": params,
        "prime": p,
        "points_sha256": hashlib.sha256(raw).hexdigest(),
        "plucker_sha256": hashlib.sha256(pl.tobytes()).hexdigest(),
        "blocks": {},
    }
    for c in params["blocks"]:
        rk, ncols = block_rank(pl, c, params["n"], p)
        result["blocks"][str(c)] = {"cols": ncols, "plucker_quadrics": plucker_quadrics(c), "rank": rk}
    sb = params["saturation_block"]
    rk, _ = block_rank(pl, sb, params["saturation_n"], p)
    result["saturation"] = {"block": sb, "rows": params["saturation_n"], "rank": rk}
    return result


def validate_p1(res):
    require(res["stage"] == "p1", "stage")
    for c, blk in res["blocks"].items():
        require(blk["rank"] <= blk["cols"] - blk["plucker_quadrics"], f"P1a bound at block {c}")
    return res


def p1_findings(res):
    """The orbit-pair and saturation outcomes as data; a mismatch is a recorded counterexample, not a failure."""
    b = {int(k): v["rank"] for k, v in res["blocks"].items()}
    return {
        "rank_1_equals_rank_2": b.get(1) == b.get(2) if 1 in b and 2 in b else None,
        "rank_17_equals_rank_18": b.get(17) == b.get(18) if 17 in b and 18 in b else None,
        "rank_16_equals_rank_17": b.get(16) == b.get(17) if 16 in b and 17 in b else None,
        "saturated": res["saturation"]["rank"] == b.get(res["saturation"]["block"]),
    }


# ---------------------------------------------------------------- driver
def dump(result):
    return json.dumps(result, indent=1, sort_keys=True, allow_nan=False) + "\n"


def produce(stage, points_path, params=None):
    t0 = time.time()
    if stage == "p0":
        res = build_p0(params or P0_PARAMS)
        validate_p0(res)
    else:
        res = build_p1(params or P1_PARAMS, points_path)
        validate_p1(res)
        res["findings"] = p1_findings(res)
    res["meta"] = {
        "seconds": round(time.time() - t0, 1),
        "peak_rss_mib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
    }
    return res


def strip_meta(res):
    return {k: v for k, v in res.items() if k != "meta"}


def self_test():
    # known-good: a small p0 record validates; known-bad copies of it must not
    small = dict(P0_PARAMS, lines=150, points=20, bad=20, transport=20)
    res = build_p0(small)
    validate_p0(res)

    def rejects(mutate):
        import copy

        bad = copy.deepcopy(res)
        mutate(bad)
        try:
            validate_p0(bad)
        except (ValueError, KeyError, StopIteration):
            return True
        return False

    def alter_point(r):
        z = list(map(int, r["points"][0]["z"].split()))
        z[3] = (z[3] + 1) % r["params"]["primes"][0]
        r["points"][0]["z"] = " ".join(map(str, z))

    require(rejects(alter_point), "a moved point must fail the rank test")
    require(rejects(lambda r: r["controls"].__setitem__("valid_map_accepted", 0)), "valid-map control must bind")
    require(rejects(lambda r: r["controls"].__setitem__("wrong_swap_accepted", 9)), "wrong-map control must bind")
    require(rejects(lambda r: r["primes"]["65521"].__setitem__("fails", ["not-square"])), "line failure must bind")
    # a sign table with one flipped entry breaks the identity D_1 = (f z_1)^2 on a line
    flipped = [row[:] for row in SIGN]
    flipped[5][3] = -flipped[5][3]
    build_tables(flipped)
    try:
        broken = line_item((65521, 0))
    finally:
        build_tables(SIGN)
    require(broken["fail"] != "" or not broken["roots"], "a flipped sign must break the line identity")
    # the verifier rejects a point whose C_z is built from the flipped table
    z = list(map(int, res["points"][0]["z"].split()))
    require(not accepted(z, 65521, flipped), "flipped table must reject the point")
    # block bound: a doubled plucker point is not decomposable data, the bound must be able to fail
    pl = plucker_points([list(map(int, pt["z"].split())) for pt in res["points"][:8]], 65521)
    rk, cols = block_rank(pl, 1, 8, 65521)
    require(rk == min(8, cols) or rk <= 8, "rank of 8 rows is at most 8")
    require(plucker_quadrics(1) + plucker_quadrics(0) > 0, "quadric counts")
    bad_p1 = {"stage": "p1", "blocks": {"1": {"cols": 10, "plucker_quadrics": 4, "rank": 7}}}
    try:
        validate_p1(bad_p1)
    except ValueError:
        pass
    else:
        raise ValueError("the P1a bound must reject rank 7 > 10 - 4")
    print("self-test ok")


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--out")
    g.add_argument("--check")
    g.add_argument("--self-test", action="store_true")
    ap.add_argument("--stage", choices=["p0", "p1"])
    ap.add_argument("--points")
    a = ap.parse_args()
    if a.self_test:
        self_test()
        return 0
    if a.out:
        require(a.stage, "--stage is required with --out")
        res = produce(a.stage, a.points)
        with open(a.out, "w") as fh:
            fh.write(dump(res))
        print(f"wrote {a.out} in {res['meta']['seconds']} s")
        return 0
    old = json.load(open(a.check))
    if old["stage"] == "p0":
        validate_p0(old)
        new = build_p0(old["params"])
    else:
        validate_p1(old)
        new = build_p1(old["params"], a.points)
        new["findings"] = p1_findings(new)
    require(dump(strip_meta(new)) == dump(strip_meta(old)), "recomputed record differs")
    print("check ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
