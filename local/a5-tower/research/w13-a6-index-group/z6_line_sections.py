#!/usr/bin/env python3
"""Z_6, a mod-p point set on V(f_6) at A_6 by random line sections, and the degree-2 block ranks of its Plucker points.

Claim (predictions: PREDICTIONS-z6.md beside this file, committed before the first run). For C_z the 31 x 31 matrix
with entry (a, b) = SIGN[a xor b][b] z_(a xor b) of the 64-dimensional Cayley-Dickson algebra, the minor
D_j(z) = det(C_z without row and column j) equals (f_6(z) z_j)^2 with deg f_6 = 14. On a line z = a + t b over F_p the
roots of f_6(a + t b) are found from D_j, j the least index with b_j != 0, by interpolation at t = 0..32, exact
division by (a_j + t b_j)^2 and factorization over F_p. A point of the set is the bivector u ^ v of two vectors of
ker C_z at a root z (rank C_z = 28, nullity 3), in the 465 Plucker coordinates p_ab, 1 <= a < b <= 31.

Stage p0 writes the point set with the line statistics and the controls. Stage p1 reads a p0 record and writes the
ranks of the degree-2 blocks (character c = xor of the a xor b of the two factors). Arithmetic: python-flint nmod_mat
and nmod_poly produce, and the verifier recomputes every accepted point in Python ints (rank 28 and D_j = 0). Every
random draw is a shake_256 counter of a fixed label, so no seed source enters; the record is byte-stable apart from its
"meta" entry (times and memory), which --check and the digest of the point set leave out.

Modes: --out PATH --stage p0|p1 [--points P0.json], --check PATH [--points P0.json], --self-test.
"""

import argparse
import copy
import hashlib
import itertools
import json
import os
import resource
import sys
import tempfile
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
    """Roots of f_6 on one line; fail is "" when P0a holds, and low_degree marks a direction b with f_6(b) = 0."""
    p, line = arg
    a, b = line_ab(p, line)
    return line_roots(a, b, p, line)


def line_roots(a, b, p, line):
    out = {"line": line, "roots": [], "fail": "", "low_degree": False}
    j = next((k for k, v in enumerate(b) if v), None)
    require(j is not None, "a line needs a nonzero direction")
    keep = [k for k in range(NZ) if k != j]
    av, bv = np.array(a, dtype=np.int64), np.array(b, dtype=np.int64)
    ts = np.array(EVAL_T, dtype=np.int64)[:, None]
    zs = (av[None, :] + ts * bv[None, :]) % p
    zext = np.concatenate([zs, np.zeros((len(EVAL_T), 1), dtype=np.int64)], axis=1)
    mats = (SGN[None, :, :] * zext[:, IDX]) % p
    ys = [
        int(nmod_mat(NZ - 1, NZ - 1, mats[k][np.ix_(keep, keep)].ravel().tolist(), p).det()) for k in range(len(EVAL_T))
    ]
    poly = newton_poly(ys, p)
    if poly.degree() > 30:
        out["fail"] = "degree>30"
        return out
    lin = nmod_poly([a[j], b[j]], p)
    quo, rem = divmod(poly, lin * lin)
    if rem.degree() >= 0:
        out["fail"] = "not-divisible"
        return out
    # The t^28 coefficient is f_6(b)^2, so the degree falls exactly when the minor D_j(b) = (f_6(b) b_j)^2 is 0.
    _, minor_b = check_point(b, p)
    out["low_degree"] = minor_b == 0
    if quo.degree() < 0 or quo.degree() > 28 or (quo.degree() < 28) != out["low_degree"]:
        out["fail"] = "degree"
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
    """Line statistics over the lines that pass P0a; a failed line enters fails and fail_lines alone."""
    good = [it for it in items if not it["fail"]]
    hist = {}
    for it in good:
        key = str(len(it["roots"]))
        hist[key] = hist.get(key, 0) + 1
    return {
        "histogram": hist,
        "root_total": sum(len(it["roots"]) for it in good),
        "no_root_lines": hist.get("0", 0),
        "low_degree_lines": sum(it["low_degree"] for it in good),
        "fails": sorted({it["fail"] for it in items if it["fail"]}),
        "fail_lines": len(items) - len(good),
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
    pts, excluded = [], []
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
                        excluded.append((it["line"], z))
        result["primes"][str(p)] = st
    result["points"] = [{"line": ln, "z": " ".join(map(str, z))} for ln, z in pts]
    result["excluded"] = [{"line": ln, "z": " ".join(map(str, z))} for ln, z in excluded]
    result["controls"] = controls(params, p0, pts)
    return result


def accepted(z, p, sign=None):
    rank, dj = check_point(z, p, sign)
    return rank == 28 and dj == 0


def controls(params, p, pts):
    nb, nt = params["bad"], params["transport"]
    linear, bumped = {}, {}
    line = taken = 0
    while taken < nb:
        a, b = line_ab(p, line)
        line += 1
        if b[0] == 0:
            continue
        t0 = (-a[0] * pow(b[0], -1, p)) % p
        z = [(x + t0 * y) % p for x, y in zip(a, b, strict=True)]
        rk = str(check_point(z, p)[0])
        linear[rk] = linear.get(rk, 0) + 1
        taken += 1
    for i in range(min(nb, len(pts))):
        z = list(pts[i][1])
        z[i % NZ] = (z[i % NZ] + 1) % p
        rk = str(check_point(z, p)[0])
        bumped[rk] = bumped.get(rk, 0) + 1
    pi = order7_map()
    s = sign_solution(pi)
    require(s is not None, "order-7 map admissible")
    viol = automorphism_violations(pi, s)
    swap = bit_swap_map()
    ctl = {
        "linear_factor_ranks": linear,
        "bumped_ranks": bumped,
        "order7_violations": viol,
        "bit_swap_admissible": sign_solution(swap) is not None,
    }
    sample = [pts[i][1] for i in range(min(nt, len(pts)))]
    ctl["transport_sample"] = len(sample)
    ctl["valid_map_accepted"] = sum(accepted(transport(z, pi, s, p), p) for z in sample)
    ctl["wrong_swap_accepted"] = sum(accepted(transport(z, swap, [1] * DIM, p), p) for z in sample)
    ctl["wrong_signs_accepted"] = sum(accepted(transport(z, pi, [1] * DIM, p), p) for z in sample)
    return ctl


def check_bands(st, n, p):
    mean, share = st["root_total"] / n, st["no_root_lines"] / n
    require(abs(mean - 1) <= 0.035, f"P0b mean {mean} at {p}")
    require(abs(share - 0.36788) <= 0.017, f"P0c share {share} at {p}")


def validate_p0(res):
    """Consistency of a p0 record and the rank and minor of each point; --check recomputes the line statistics."""
    par = res["params"]
    require(res["stage"] == "p0", "stage")
    p0 = par["primes"][0]
    require(sorted(res["primes"]) == sorted(map(str, par["primes"])), "primes")
    for p in par["primes"]:
        st = res["primes"][str(p)]
        require(st["fail_lines"] == 0 and st["fails"] == [], f"P0a failed at {p}: {st['fails']}")
        require(sum(st["histogram"].values()) == par["lines"], "histogram lines")
        require(sum(int(k) * v for k, v in st["histogram"].items()) == st["root_total"], "histogram total")
        require(st["no_root_lines"] == st["histogram"].get("0", 0), "histogram zero count")
        if par["lines"] >= 10000:
            check_bands(st, par["lines"], p)
    pts, excluded = res["points"], res["excluded"]
    require(len(pts) == par["points"], "P0d point count")
    require(len(excluded) <= 5, "P0d excluded count")
    lines = [pt["line"] for pt in pts + excluded]
    require(len(set(lines)) == len(lines) and all(0 <= ln < par["lines"] for ln in lines), "P0d one root per line")
    for good, group in ((True, pts), (False, excluded)):
        for pt in group:
            z = list(map(int, pt["z"].split()))
            require(len(z) == NZ and any(z), "point shape")
            rank, dj = check_point(z, p0)
            require((rank == 28) == good, f"P0d rank {rank}")
            require(dj == 0, "P0d minor")
    c = res["controls"]
    for key in ("linear_factor_ranks", "bumped_ranks"):
        require(sum(c[key].values()) == min(par["bad"], len(pts)), f"P0e sample {key}")
    wrong = sum(v for k, v in c["linear_factor_ranks"].items() if k != "30")
    wrong += sum(v for k, v in c["bumped_ranks"].items() if int(k) <= 28)
    require(wrong <= 1, "P0e known-bad accepted")
    require(c["order7_violations"] == 0, "order-7 map violates the algebra")
    require(c["bit_swap_admissible"] is False, "bit swap must be inadmissible")
    require(c["transport_sample"] == par["transport"], "P0f sample")
    require(c["valid_map_accepted"] == c["transport_sample"], "P0f valid map rejected")
    require(c["wrong_swap_accepted"] <= 1 and c["wrong_signs_accepted"] <= 1, "P0f wrong map accepted")


# ---------------------------------------------------------------- stage p1
PAIRS = list(itertools.combinations(range(1, DIM), 2))
PCHAR = np.array([a ^ b for a, b in PAIRS], dtype=np.int64)
MONO = np.array(list(itertools.combinations_with_replacement(range(NPL), 2)), dtype=np.int64)
MCHAR = PCHAR[MONO[:, 0]] ^ PCHAR[MONO[:, 1]]


def plucker_quadrics(c):
    return sum(1 for q in itertools.combinations(range(1, DIM), 4) if q[0] ^ q[1] ^ q[2] ^ q[3] == c)


def quadric_values(row, c, p):
    """The Plucker quadrics p_ab p_cd - p_ac p_bd + p_ad p_bc of character c at one bivector."""
    at = {pair: int(v) for pair, v in zip(PAIRS, row, strict=True)}
    for a, b, d, e in itertools.combinations(range(1, DIM), 4):
        if a ^ b ^ d ^ e == c:
            yield (at[a, b] * at[d, e] - at[a, d] * at[b, e] + at[a, e] * at[b, d]) % p


def transport_bivectors(pl, pi, s, p):
    """Bivectors under the signed index map: p'_(pi a, pi b) = s_a s_b p_ab."""
    at = {pair: k for k, pair in enumerate(PAIRS)}
    out = np.zeros_like(pl)
    for k, (a, b) in enumerate(PAIRS):
        x, y, sg = pi[a], pi[b], s[a] * s[b]
        if x > y:
            x, y, sg = y, x, -sg
        out[:, at[x, y]] = sg * pl[:, k] % p
    return out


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
        row = (u[ia] * v[ib] - u[ib] * v[ia]) % p
        require(row.any(), "u ^ v is 0 at a point")
        rows.append(row)
    return np.array(rows, dtype=np.int64)


def block_rank(pl, c, nrows, p):
    cols = np.flatnonzero(MCHAR == c)
    mat = (pl[:nrows, MONO[cols, 0]] * pl[:nrows, MONO[cols, 1]]) % p
    flat = mat.ravel().tolist()
    return int(nmod_mat(mat.shape[0], mat.shape[1], flat, p).rank()), int(cols.size)


def build_p1(params, points_path, seconds=None):
    with open(points_path, "rb") as fh:
        p0res = json.loads(fh.read())
    validate_p0(p0res)
    seconds = {} if seconds is None else seconds
    p, n = p0res["params"]["primes"][0], params["n"]
    require(len(p0res["points"]) >= n, "too few points")
    pl = plucker_points([list(map(int, pt["z"].split())) for pt in p0res["points"][:n]], p)

    def ranked(name, rows, c):
        t0 = time.time()
        rk, ncols = block_rank(rows, c, len(rows), p)
        seconds[name] = round(time.time() - t0, 1)
        return rk, ncols

    result = {
        "stage": "p1",
        "params": params,
        "prime": p,
        "points_sha256": hashlib.sha256(dump(strip_meta(p0res)).encode()).hexdigest(),
        "plucker_sha256": hashlib.sha256(pl.astype("<i8").tobytes()).hexdigest(),
        "blocks": {},
    }
    for c in params["blocks"]:
        rk, ncols = ranked(f"block {c}", pl, c)
        result["blocks"][str(c)] = {"cols": ncols, "plucker_quadrics": plucker_quadrics(c), "rank": rk}
    sb, half = params["saturation_block"], n // 2
    result["saturation"] = {
        "block": sb,
        "rows": params["saturation_n"],
        "rank": ranked("saturation", pl[: params["saturation_n"]], sb)[0],
    }
    pi, one = order7_map(), [1] * DIM
    s = sign_solution(pi)
    require(s is not None, "order-7 map admissible")
    images = {
        "valid_map": transport_bivectors(pl[half:], pi, s, p),
        "wrong_swap": transport_bivectors(pl[half:], bit_swap_map(), one, p),
        "wrong_signs": transport_bivectors(pl[half:], pi, one, p),
    }
    ctl = {name: ranked(name, np.concatenate([pl[:half], img]), sb)[0] for name, img in images.items()}
    ctl["sums"] = ranked("sums", (pl + np.roll(pl, 1, axis=0)) % p, sb)[0]
    result["controls"] = ctl
    result["findings"] = p1_findings(result)
    return result


def validate_p1(res):
    """Consistency of a p1 record with itself; --check recomputes every rank and digest from the point set."""
    require(res["stage"] == "p1", "stage")
    par = res["params"]
    require(res["prime"] == P0_PARAMS["primes"][0], "P1 prime")
    require(sorted(res["blocks"]) == sorted(map(str, par["blocks"])), "P1 block list")
    for c, blk in res["blocks"].items():
        require(blk["cols"] == int((MCHAR == int(c)).sum()), f"columns of block {c}")
        require(blk["plucker_quadrics"] == plucker_quadrics(int(c)), f"quadrics of block {c}")
        require(0 < blk["rank"] <= par["n"], f"rank range at block {c}")
        require(blk["rank"] <= blk["cols"] - blk["plucker_quadrics"], f"P1a bound at block {c}")
    sat, own = res["saturation"], res["blocks"][str(par["saturation_block"])]
    require((sat["block"], sat["rows"]) == (par["saturation_block"], par["saturation_n"]), "saturation block")
    require(0 < sat["rank"] <= own["rank"], "saturation rank")
    if par["n"] >= P1_PARAMS["n"]:
        ctl = res["controls"]
        bound = own["cols"] - own["plucker_quadrics"]
        require(ctl["sums"] > bound, "P1f sums keep the bound")
        # Permuted bivectors stay decomposable, so no map can raise a rank that already meets the bound of P1a.
        if own["rank"] < bound:
            require(min(ctl["wrong_swap"], ctl["wrong_signs"]) > own["rank"], "P1f wrong map keeps the rank")
    require(res["findings"] == p1_findings(res), "findings differ from the ranks")


def p1_findings(res):
    """The orbit-pair, saturation and valid-map outcomes as data; a mismatch is a counterexample, not a failure."""
    b = {int(k): v["rank"] for k, v in res["blocks"].items()}
    sb = res["blocks"][str(res["saturation"]["block"])]
    own = sb["rank"]
    return {
        "rank_1_below_bound": own < sb["cols"] - sb["plucker_quadrics"],
        "rank_1_equals_rank_2": b[1] == b[2],
        "rank_17_equals_rank_18": b[17] == b[18],
        "rank_16_equals_rank_17": b[16] == b[17],
        "saturated": res["saturation"]["rank"] == own,
        "valid_map_keeps_rank": res["controls"]["valid_map"] == own,
    }


# ---------------------------------------------------------------- driver
def dump(result):
    return json.dumps(result, indent=1, sort_keys=True, allow_nan=False) + "\n"


def produce(stage, points_path, params=None):
    t0 = time.time()
    seconds = {}
    if stage == "p0":
        res = build_p0(params or P0_PARAMS)
        validate_p0(res)
    else:
        res = build_p1(params or P1_PARAMS, points_path, seconds)
        validate_p1(res)
    res["meta"] = {
        "seconds": round(time.time() - t0, 1),
        "rank_seconds": seconds,
        "peak_rss_mib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
    }
    return res


def strip_meta(res):
    return {k: v for k, v in res.items() if k != "meta"}


def rejects(validate, record, reason, mutate):
    """The validator refuses the mutated copy, for the stated reason."""
    bad = copy.deepcopy(record)
    mutate(bad)
    try:
        validate(bad)
    except ValueError as error:
        require(reason in str(error), f"rejected for {error}, expected {reason}")
        return
    raise ValueError(f"accepted a record that must fail: {reason}")


def self_test():
    p = 65521
    res = build_p0(dict(P0_PARAMS, lines=150, points=20, bad=20, transport=20))
    validate_p0(res)

    def alter_point(r):
        z = list(map(int, r["points"][0]["z"].split()))
        z[3] = (z[3] + 1) % p
        r["points"][0]["z"] = " ".join(map(str, z))

    def two_accepted(r):
        r["controls"]["linear_factor_ranks"] = {"30": 19, "28": 1}
        r["controls"]["bumped_ranks"] = {"30": 19, "28": 1}

    st = f"{p}"
    for reason, mutate in (
        ("P0d rank", alter_point),
        ("P0a failed", lambda r: r["primes"][st].update(fails=["not-square"], fail_lines=1)),
        ("histogram lines", lambda r: r["primes"][st]["histogram"].update({"0": 1})),
        ("histogram zero", lambda r: r["primes"][st].update(no_root_lines=1)),
        ("one root per line", lambda r: r["points"][1].update(line=r["points"][0]["line"])),
        ("P0d rank", lambda r: r["excluded"].append({"line": 149, "z": r["points"][0]["z"]})),
        ("P0e known-bad", two_accepted),
        ("P0f sample", lambda r: r["controls"].update(transport_sample=0, valid_map_accepted=0)),
        ("P0f valid map", lambda r: r["controls"].update(valid_map_accepted=0)),
        ("P0f wrong map", lambda r: r["controls"].update(wrong_swap_accepted=9)),
    ):
        rejects(validate_p0, res, reason, mutate)
    for reason, stats in (("P0b", (1100, 368)), ("P0c", (1000, 400))):
        bands = {"root_total": stats[0], "no_root_lines": stats[1]}
        rejects(lambda r: check_bands(r, 1000, p), bands, reason, lambda r: None)
    # A direction on V(f_6) lowers the degree, and a line through z_1 = 0 at t = 0 stays usable.
    zs = [list(map(int, pt["z"].split())) for pt in res["points"]]
    a, _ = line_ab(p, 0)
    low = line_roots(a, zs[0], p, 0)
    require(low["low_degree"] and not low["fail"], "a direction on V(f_6) must pass with a lower degree")
    require(not line_roots([0, *a[1:]], line_ab(p, 1)[1], p, 0)["fail"], "a_1 = 0 must pass")
    # One flipped sign breaks the identity on a line and the rank at a point.
    flipped = [row[:] for row in SIGN]
    flipped[5][3] = -flipped[5][3]
    build_tables(flipped)
    try:
        broken = line_item((p, 0))
    finally:
        build_tables(SIGN)
    require(broken["fail"] in ("not-divisible", "degree", "not-square"), "a flipped sign must break the line identity")
    require(not accepted(zs[0], p, flipped), "flipped table must reject the point")
    # The Plucker quadrics vanish on a point and not on the sum of two points.
    pl = plucker_points(zs[:2], p)
    require(not any(quadric_values(pl[0], 1, p)), "a point must satisfy the Plucker quadrics")
    require(any(quadric_values((pl[0] + pl[1]) % p, 1, p)), "a sum of two points must break a Plucker quadric")
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "p0.json")
        one = None
        for seconds in (1.0, 2.0):
            with open(path, "w") as fh:
                fh.write(dump({**res, "meta": {"seconds": seconds}}))
            new = build_p1(dict(P1_PARAMS, n=20, saturation_n=15), path)
            require(one is None or dump(one) == dump(new), "the p1 record must not read the p0 timing")
            one = new
    validate_p1(one)
    big = copy.deepcopy(one)
    big["params"] = dict(P1_PARAMS)
    big["saturation"]["rows"] = P1_PARAMS["saturation_n"]
    big["controls"].update(sums=3000, wrong_swap=2000, wrong_signs=2000)
    validate_p1(big)
    for reason, record, mutate in (
        ("P1 prime", one, lambda r: r.update(prime=7)),
        ("block list", one, lambda r: r.update(blocks={})),
        ("quadrics of block 1", one, lambda r: r["blocks"]["1"].update(plucker_quadrics=0)),
        ("P1a bound", big, lambda r: r["blocks"]["1"].update(rank=2396)),
        ("findings", one, lambda r: r["findings"].update(saturated=not r["findings"]["saturated"])),
        ("P1f sums", big, lambda r: r["controls"].update(sums=2395)),
        ("P1f wrong map", big, lambda r: r["controls"].update(wrong_signs=r["blocks"]["1"]["rank"])),
    ):
        rejects(validate_p1, record, reason, mutate)
    # A rank at the bound voids the wrong-map control instead of refusing the record.
    for name in ("wrong_swap", "wrong_signs"):
        big["controls"][name] = 2395
    big["blocks"]["1"]["rank"] = 2395
    big["findings"] = p1_findings(big)
    validate_p1(big)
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
    with open(a.check) as fh:
        old = json.load(fh)
    require(
        old["params"] == {"p0": P0_PARAMS, "p1": P1_PARAMS}[old["stage"]],
        "the record's parameters are not the registered ones",
    )
    if old["stage"] == "p0":
        validate_p0(old)
        new = build_p0(old["params"])
    else:
        validate_p1(old)
        new = build_p1(old["params"], a.points)
    require(dump(strip_meta(new)) == dump(strip_meta(old)), "recomputed record differs")
    print("check ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
