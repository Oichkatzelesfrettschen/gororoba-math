"""Render the Iso -> N- lift certificate over Q(i) from gororoba-quantum: the shared data and one module a column.

The input is the certificate directory docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate
of the checkout GOROROBA_QUANTUM names, with the retained script map-im-qi.sing and map induced-im.json of
../iso-induced-slice-map. The generator requires the sha256 of each certificate data file it reads (PINS: the 17
files column-N.txt, unit.txt, check_column.py, map-im-qi.sing, induced-im.json); check_column.py also imports
gororoba_quantum/parallel.py, which PINS does not cover and which the render path calls no function of.
The generator imports that directory's check_column.py, which rebuilds the Schur forms W and N_H from the frames C, F
and FH, the germ generators and the axis unit u0. Before it renders, the generator runs frame_problems and unit_problems
of that module: the frames are invertible, the axis unit u0 equals the recomputed one, and the germ generators JG and
the ideal of the four polynomials of map-im-qi.sing include each other (the CW and CJ combinations). For a column it
requires the exported lift column to equal the column of the retained inverse transpose, the AJ and AP indices of the
column file to lie in range, and a nonzero target. It clears denominators, checks over Q(i) in Python the identity that
the rendered theorem states, and requires the same identity with the first nonzero entry of Lm negated to fail.

It renders two sources of rocq/quantum: IsoLiftData.v (the data of W and N_H, u0, the germ generators, the 1139
generators and what every column shares) and IsoLiftColumn1.v (column 1: its target, its cofactors and its
statements). ci/quantum-sources/iso_lift_columns.py renders columns 2 to 17 into rocq/iso-lift-columns through
load_certificate and render_column of this module.

    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_qi_column.py --check | --write
    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_qi_column.py --count [--column N]
    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_qi_column.py --column N --out PATH

--check renders the two sources and compares them with the tracked files (status 1 on a difference or a missing
file, a changed input digest or a failed identity); --write writes them and takes no other option, since
quantum_checkout.py refuses every other option in a write. --out PATH creates the scratch file PATH, a new .v file
outside this checkout that holds the module of column N; an existing PATH, a hard link to a tracked file included, is
refused. --count prints, per column (all 17 without --column), the cofactors, their terms and the trie products of
qcheck, and checks no identity: for each of the 1139 generators, the real and imaginary terms of its cofactor times
the real and imaginary terms of the generator as gmul and gpf4 build it, uncollected. Needs python-flint and sympy
(check_column.py).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import Any

from quantum_checkout import MATH, ROCQ, ROOT

RUNS = ROOT / "docs" / "evidence" / "a5-exceptional-fibers" / "working" / "runs"
CERT = RUNS / "iso-lift-column-certificate"
COLUMNS = 17
DATA_SOURCE = "IsoLiftData.v"
PINS = {
    "column-1.txt": "5b78ab597e09a082a26a6bd29c4f99eaaf9e1dd4c363514dfef71a3f89490e52",
    "column-2.txt": "6792452a349f615a42a5148d710cdfa962fd96e17e60b187c3820a55222e72aa",
    "column-3.txt": "5c9cb43f31044855d04774c0c445389c0fc512d9b5f53fda0c465d060828bd8d",
    "column-4.txt": "820e1b02e14520562ef835c861d78fcfccf9c58facd42ca5767acbe7abf97402",
    "column-5.txt": "3f53658a85dd8c1cfd5dbce8310adc5538d82f28a8805893fe9d85b83581a06a",
    "column-6.txt": "b7c50516234491a3b3cc1e5e690175256a175a86f512e98cde675774018cda08",
    "column-7.txt": "71a7497d79e1076d2864e30dcdf7514d713b5501183e05e4a9832d13685a3fc5",
    "column-8.txt": "4e9050e3b8d384ac16c153f3f17befc1bc834f32b05a82b11e78a40523822715",
    "column-9.txt": "d6206806ab864ca4ef42c44fff649f69cad4dd80d200826eafb2f726a4d53e9a",
    "column-10.txt": "6327d212256cb57e793f316b07b82157928d7f68c2ee86b8a984274902e95937",
    "column-11.txt": "d81d1746d7bc5070b1f6a696fcd93c4f76baf68dcd240a9cbaa3aef75183ce5a",
    "column-12.txt": "b116a5830d2f2e2722918f48dd6b8ba75a99ab06e0b7c2155ae1da2cdfaf3121",
    "column-13.txt": "ccc5f68d56eba58f05dc90f44d9c2028ace3bd0196ff3d471b7227e890a01688",
    "column-14.txt": "08257ffc030ec7afc5eca169503ee0d20e4acf84f5102b8e215ac3e53834d3f4",
    "column-15.txt": "c88bcf6b2d602bc905ca92c5a09a954bd2946117012a32ea60602cc2b469c016",
    "column-16.txt": "82eb0d0245e85c77821493046ac3ca0a3aa2761aa03d7815b5272a1204dfd5c8",
    "column-17.txt": "58c38876e4023cc50933ad9691b071fdfce24ed2272baadd3e35ef7e4770fb89",
    "unit.txt": "01c6f726160defe6953e55402e344e3cf6bd3adc24bc221cb07a7d652db1ca2e",
    "check_column.py": "3d343b251cd0adb492093dd23d42ff484f4ea1389db7658eb9e96a3d632c7bb2",
    "../iso-induced-slice-map/map-im-qi.sing": "a6a586164e71e000fe8a3d17418b1f48960147c9e1c533550a7d59e0c4df395f",
    "../iso-induced-slice-map/induced-im.json": "1d77a20dc51974670b7b7989344acc5cbfdee1f4d1c5b2177fc9996fa8a38218",
}
NV = 10
UP = [(a, b) for a in range(9) for b in range(a + 1, 9)]


def fail(message: str) -> SystemExit:
    print(f"iso_qi_column: {message}", file=sys.stderr)
    return SystemExit(1)


def refuse(message: str) -> SystemExit:
    print(f"iso_qi_column: {message}", file=sys.stderr)
    return SystemExit(2)


def load_check_column(columns: list[int]) -> tuple[Any, dict[str, str]]:
    """check_column.py of the certificate directory, after every input read matches its sha256 in PINS, with the
    digest of each file read."""
    names = [f"column-{c}.txt" for c in columns] + [n for n in PINS if not n.startswith("column-")]
    digests = {}
    for name in names:
        path = CERT / name
        if not path.is_file():
            raise fail(f"{name} does not exist under {CERT.name}")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != PINS[name]:
            raise fail(f"{name} has sha256 {digest}, pinned {PINS[name]}")
        digests[name] = digest
    sys.dont_write_bytecode = True  # the import below leaves no bytecode cache in the gororoba-quantum checkout
    sys.path.insert(0, str(CERT))
    import check_column  # noqa: PLC0415

    return check_column, digests


def items(g: Any) -> dict[tuple[int, ...], list[Fraction]]:
    d: dict[tuple[int, ...], list[Fraction]] = {}
    for e, c in g.re.to_dict().items():
        d.setdefault(tuple(int(x) for x in e), [Fraction(0), Fraction(0)])[0] = Fraction(int(c.p), int(c.q))
    for e, c in g.im.to_dict().items():
        d.setdefault(tuple(int(x) for x in e), [Fraction(0), Fraction(0)])[1] = Fraction(int(c.p), int(c.q))
    return d


def den(g: Any) -> int:
    out = 1
    for re, im in items(g).values():
        out = lcm(out, re.denominator, im.denominator)
    return out


def pack(e: tuple[int, ...]) -> int:
    if not all(0 <= x < 256 for x in e):
        raise fail("an exponent outside 0..255")
    return sum(x << (8 * k) for k, x in enumerate(e))


def terms(g: Any, scale: Fraction | int) -> list[tuple[int, int, int]]:
    out = []
    for e, (re, im) in sorted(items(g).items()):
        a, b = re * scale, im * scale
        if a.denominator != 1 or b.denominator != 1:
            raise fail("a scaled coefficient is not integral")
        if a or b:
            out.append((pack(e), int(a), int(b)))
    return out


def lit(ts: list[tuple[int, int, int]], indent: str = "    ") -> str:
    body = ";\n".join(f"{indent}({w}%N, {a}, {b})" for w, a, b in ts)
    return "[\n" + body + "]" if ts else "[]"


def entries(mat: list[list[Any]], scale: Fraction | int) -> str:
    out = []
    for a, b in UP:
        out.append(f"  ((({a + 1}, {b + 1})%nat), {lit(terms(mat[a][b], scale), '      ')})")
    return "[\n" + ";\n".join(out) + "]"


def check_indices(cc: Any, col: dict[str, dict[tuple[int, ...], Any]], unit: dict[str, Any]) -> None:
    """Require the AJ and AP indices of a column file in range, since an index 0 would address the last generator and
    an unpinned column file is not otherwise checked."""
    nj = unit["NJ"][()]
    problems: list[str] = []
    cc.require_keys(problems, "AJ", col["AJ"], lambda k: 1 <= k[0] <= nj)
    cc.require_keys(problems, "AP", col["AP"], lambda k: 1 <= k[0] <= 9 and 1 <= k[1] <= 126)
    if problems:
        raise fail("; ".join(problems))


def cofactor_polys(col: dict[str, dict[tuple[int, ...], Any]]) -> list[tuple[int, Any]]:
    """The cofactors of a column as (generator index, polynomial), in the order of iso_gens: the four J_g at 0 to 3,
    v u0 - 1 at 4, and s_r PF_a at 5 + 126 (r - 1) + (a - 1)."""
    out = [(idx - 1, c) for (idx,), c in sorted(col["AJ"].items())]
    if () in col["AV"]:
        out.append((4, col["AV"][()]))
    out += [(5 + 126 * (r - 1) + (a - 1), c) for (r, a), c in sorted(col["AP"].items())]
    return out


def part_size(g: Any) -> int:
    """The length of the real part list plus that of the imaginary part list that qpoly reads from g."""
    return sum(int(re != 0) + int(im != 0) for re, im in items(g).values())


def generator_sizes(cc: Any, forms: dict[str, Any], unit: dict[str, Any]) -> list[int]:
    """For each of the 1139 generators of iso_gens, the length of its real part list plus that of its imaginary part
    list, uncollected as gmul and gpf4 build them: the entries of W weigh e_ab, a product weighs the product of its
    factors and a sum the sum of its summands, so gpf4 of a quadruple (a, b, c, d) weighs e_ab e_cd + e_ac e_bd +
    e_ad e_bc and s_r PF_q the same."""
    weight = {(a + 1, b + 1): part_size(forms["W"][a][b]) for a, b in UP}
    pf = [
        weight[a, b] * weight[c, d] + weight[a, c] * weight[b, d] + weight[a, d] * weight[b, c]
        for a, b, c, d in cc.QUADRUPLES
    ]
    sizes = [part_size(unit["JG"][(k,)]) for k in range(1, 5)]
    sizes.append(part_size(unit["U0"][()]) + 1)
    for _r in range(9):
        sizes += pf
    if len(sizes) != 1139:
        raise fail(f"{len(sizes)} generators, not 1139")
    return sizes


@dataclass(frozen=True)
class Certificate:
    """What every column shares, after the unit checks of check_column.py: its module cc, the digests of the files
    read, the loaded data, forms and unit records, the selected weight list and the denominators dW and dN."""

    cc: Any
    digests: dict[str, str]
    data: Any
    forms: dict[str, Any]
    unit: dict[str, Any]
    selected: list[int]
    dW: int
    dN: int


def load_certificate(columns: list[int]) -> Certificate:
    """The shared certificate data for the listed columns; fails when a digest differs, when frame_problems or
    unit_problems reports a problem, or when a datum other than a cofactor involves v."""
    cc, digests = load_check_column(columns)
    data, forms, unit = cc.load_all()
    problems = [*cc.frame_problems(data, forms), *cc.unit_problems(data, forms, unit)]
    if problems:
        raise fail("the certificate unit data is refused: " + "; ".join(problems))
    if len(data["headers"]) != COLUMNS:
        raise fail(f"{len(data['headers'])} header quadruples, not {COLUMNS}")
    W, NH = forms["W"], forms["NH"]
    JG = [unit["JG"][(idx,)] for idx in range(1, 5)]
    for g in [W[a][b] for a, b in UP] + [NH[a][b] for a, b in UP] + JG + [unit["U0"][()]]:
        if any(e[NV - 1] for e in items(g)):
            raise fail("a datum other than a cofactor involves v")
    dW = lcm(*[den(W[a][b]) for a, b in UP])
    dN = lcm(*[den(NH[a][b]) for a, b in UP])
    selected = [int(k) for k in json.loads(cc.RECORD.read_text(encoding="utf-8"))["selected_weight"]]
    return Certificate(cc, digests, data, forms, unit, selected, dW, dN)


def count(columns: list[int]) -> int:
    """Print the cofactors, cofactor terms and trie products of each column, and the total of several columns."""
    cc, _digests = load_check_column(columns)
    data, forms, unit = cc.load_all()
    if len(data["headers"]) != COLUMNS:
        raise fail(f"{len(data['headers'])} header quadruples, not {COLUMNS}")
    sizes = generator_sizes(cc, forms, unit)
    best: tuple[int, int] = (0, 0)
    total = 0
    for column in columns:
        col = cc.read_records((CERT / f"column-{column}.txt").read_text(encoding="utf-8"), "column")
        check_indices(cc, col, unit)
        cofs = cofactor_polys(col)
        nterms = sum(sum(1 for re, im in items(c).values() if re or im) for _j, c in cofs)
        products = sum(part_size(c) * sizes[j] for j, c in cofs)
        print(
            f"iso_qi_column: column {column}: {len(cofs)} cofactors, {nterms} cofactor terms, {products} trie products"
        )
        total += products
        best = max(best, (products, column))
    if len(columns) > 1:
        print(f"iso_qi_column: {len(columns)} columns: {total} trie products; largest column {best[1]} with {best[0]}")
    return 0


def render_data(cert: Certificate) -> str:
    """The source IsoLiftData.v: the imports, the quadruples, the data of dW W and dN N_H, u0, the germ generators,
    iso_gens and the definitions and lemmas that no column changes."""
    cc, forms, unit, selected, dW, dN = cert.cc, cert.forms, cert.unit, cert.selected, cert.dW, cert.dN
    digests = cert.digests
    W, NH = forms["W"], forms["NH"]
    JG = [unit["JG"][(idx,)] for idx in range(1, 5)]
    U0 = unit["U0"][()]
    quads = "; ".join(f"({a}, {b}, {c}, {d})" for a, b, c, d in cc.QUADRUPLES)
    return f"""(** * Shared data of the Iso -> N- lift over Q(i): the Schur forms, the axis unit and the generators.

    Generated by ci/quantum-sources/iso_qi_column.py from the gororoba-quantum certificate
    iso-lift-column-certificate. It pins the certificate data files by sha256 and refuses the render when
    frame_problems or unit_problems of check_column.py reports a problem (check_column.py also imports
    gororoba_quantum/parallel.py, which is not pinned and which the generator calls no function of):
    - unit.txt {digests["unit.txt"]};
    - check_column.py {digests["check_column.py"]};
    - map-im-qi.sing {digests["../iso-induced-slice-map/map-im-qi.sing"]};
    - induced-im.json {digests["../iso-induced-slice-map/induced-im.json"]}.

    Coordinates: s1..s9 are the indeterminates 0..8 of [iso_n] = 10 and v is indeterminate 9.

    Data that the generator binds and this file does not recompute (check_column.py of the certificate builds
    them from the retained frames C, F and FH):
    - [iso_W_data]: the entries (a < b) of dW W, with W = det(B) D + X^T adj(B) X the Schur form of the
      weight frame F and dW = {dW}, so [iso_PF q] = gpf4 (iso_entry iso_W_data) q = dW^2 PF_q;
    - [iso_NH_data]: the entries (a < b) of dN N_H, with N_H = Pf(B_H) D_H + X_H^T A_H X_H in the header
      frame FH and dN = {dN}, so gpf4 (iso_entry iso_NH_data) q_j = dN^2 H_j for the header quadruple q_j of
      column j;
    - [iso_U0]: the axis unit u0 = Pf(B)|axis Pf(B_H)|axis;
    - [iso_JG]: the generating set (s8, s7, s4, s5^2 + 4 s3 s6 + 4 s1 s9) of the germ ideal J0 exported by
      unit.txt; the generator requires its ideal to equal the ideal of the four polynomials of map-im-qi.sing
      (the CW and CJ combinations of unit_problems);
    - [iso_selected]: the selected_weight list of induced-im.json.
    None of [iso_W_data], [iso_NH_data], [iso_U0] and [iso_JG] involves v (the generator requires it), so the
    substitution v = 1/u0 of a column module fixes the H_j, the PF_a and J0.

    [iso_gens]: the four J_g, then v u0 - 1, then s_r PF'_a for r = 1..9 and a = 1..126 at index
    5 + 126 (r - 1) + (a - 1); they generate J0 + (v u0 - 1) + m I_W with m = (s1, .., s9).
    [iso_local_gens]: [iso_gens] without v u0 - 1, the four J_g and the 1134 products s_r PF'_a.
    [iso_rho5]: the point s = 0, v = 1 over F_5, where u0 = -64 = 1; each column module states its instance there.

    IsoLiftColumn1.v of this directory and the modules of columns 2 to 17 under rocq/iso-lift-columns import
    this file. *)

From Stdlib Require Import ZArith List NArith Lia Ring_theory Zmod.
Require Import HilbertCellCertificate QiCofactorCertificate QiLocalization.
Import ListNotations.
Open Scope Z_scope.

Definition iso_n : nat := 10.

Definition iso_quadruples : list (nat * nat * nat * nat) := [{quads}]%nat.

Definition iso_selected : list nat := [{"; ".join(str(k) for k in selected)}]%nat.

Definition iso_W_data : list ((nat * nat) * list (N * Z * Z)) := {entries(W, dW)}.

Definition iso_NH_data : list ((nat * nat) * list (N * Z * Z)) := {entries(NH, dN)}.

Definition iso_U0 : gpoly := qpoly iso_n {lit(terms(U0, 1))}.

Definition iso_JG : list gpoly := [{"; ".join("qpoly iso_n " + lit(terms(g, 1)) for g in JG)}].

Definition iso_entry (d : list ((nat * nat) * list (N * Z * Z))) (a b : nat) : gpoly :=
  match find (fun e => andb (Nat.eqb (fst (fst e)) a) (Nat.eqb (snd (fst e)) b)) d with
  | Some e => qpoly iso_n (snd e)
  | None => gnil
  end.

Definition iso_PF (q : nat * nat * nat * nat) : gpoly := gpf4 (iso_entry iso_W_data) q.

Definition iso_gens : list gpoly :=
  iso_JG ++ [gsub (gmul (gvar iso_n 9) iso_U0) (gone iso_n)] ++
  flat_map (fun r => map (fun q => gmul (gvar iso_n r) (iso_PF q)) iso_quadruples) (seq 0 9).

Definition iso_dW : Z := {dW}.
Definition iso_dN : Z := {dN}.

Definition iso_selected_PF (k : nat) : gpoly :=
  iso_PF (nth (pred (nth (pred k) iso_selected 0%nat)) iso_quadruples (0, 0, 0, 0)%nat).

Lemma iso_u0_origin : (const_coef (fst iso_U0), const_coef (snd iso_U0)) <> (0, 0).
Proof. vm_compute. discriminate. Qed.

Lemma iso_gens_length : length iso_gens = 1139%nat.
Proof. vm_compute. reflexivity. Qed.

Definition iso_local_gens : list gpoly :=
  iso_JG ++ flat_map (fun r => map (fun q => gmul (gvar iso_n r) (iso_PF q)) iso_quadruples) (seq 0 9).

Definition iso_rho5 (k : nat) : Zmod 5 := if Nat.eqb k 9 then Zmod.one else Zmod.zero.
"""


def render_column(cert: Certificate, column: int) -> tuple[str, str]:
    """The rendered module of one column and a one-line summary, after the exact Python check of its identity and
    mutant."""
    cc, digests, data, forms, unit = cert.cc, cert.digests, cert.data, cert.forms, cert.unit
    if f"column-{column}.txt" not in digests:
        raise fail(f"column-{column}.txt was not read with the certificate")
    col = cc.read_records((CERT / f"column-{column}.txt").read_text(encoding="utf-8"), "column")
    check_indices(cc, col, unit)
    lm_ref = [cc.from_sympy(x) for x in cc.lift_column(column - 1)]

    def scaled(g, scale):
        return g * cc.constant(Fraction(scale))

    W, NH, dW, dN = forms["W"], forms["NH"], cert.dW, cert.dN
    if set(col["LM"]) != {(k,) for k in range(1, len(lm_ref) + 1)}:
        raise fail("the LM records do not cover the column once each")
    lm = {}
    for k, ref in enumerate(lm_ref, start=1):
        if not (col["LM"][(k,)] - ref).is_zero():
            raise fail("the exported lift column differs from the retained map")
        if any(e != (0,) * NV for e in items(ref)):
            raise fail("a non-constant lift entry")
        c = items(ref).get((0,) * NV)
        if c and (c[0] or c[1]):
            lm[k] = c
    if not lm:
        raise fail("the lift column has no nonzero entry to negate")
    k0 = min(lm)
    den_lm = lcm(*[v.denominator for c in lm.values() for v in c])
    num = {k: (int(c[0] * den_lm), int(c[1] * den_lm)) for k, c in lm.items()}
    K = dN**2 * dW**2 * den_lm
    M = 1
    for (_l,), c in col["AJ"].items():
        M = lcm(M, den(scaled(c, K)))
    if () in col["AV"]:
        M = lcm(M, den(scaled(col["AV"][()], K)))
    for (_r, _a), c in col["AP"].items():
        for re, im in items(c).values():
            M = lcm(M, (re * Fraction(K, dW**2)).denominator, (im * Fraction(K, dW**2)).denominator)

    # exact check of the identity the Rocq file states, and of the mutant
    selected = cert.selected
    Wp = [[scaled(W[a][b], dW) for b in range(9)] for a in range(9)]
    NHp = [[scaled(NH[a][b], dN) for b in range(9)] for a in range(9)]
    head = data["headers"][column - 1]

    def gconst(re, im):
        return cc.constant(Fraction(re)) + cc.IMAG * cc.constant(Fraction(im))

    def target(sign):
        t = scaled(cc.pf4(NHp, head), den_lm * dW**2)
        for k, (a, b) in num.items():
            s = sign if k == k0 else 1
            t = t - gconst(dN**2 * a * s, dN**2 * b * s) * cc.pf4(Wp, cc.QUADRUPLES[selected[k - 1] - 1])
        return scaled(t, M)

    JG = [unit["JG"][(idx,)] for idx in range(1, 5)]
    U0 = unit["U0"][()]
    VU = cc.G(cc.GENS["v"]) * U0 - cc.ONE
    rhs = cc.ZERO
    for (idx,), c in col["AJ"].items():
        rhs = rhs + scaled(c, M * K) * JG[idx - 1]
    if () in col["AV"]:
        rhs = rhs + scaled(col["AV"][()], M * K) * VU
    for (r, a), c in col["AP"].items():
        rhs = rhs + scaled(c, Fraction(M * K, dW**2)) * cc.G(cc.GENS[f"s{r}"]) * cc.pf4(Wp, cc.QUADRUPLES[a - 1])
    if target(1).is_zero():
        raise fail("the target polynomial is zero")
    ok = (target(1) - rhs).is_zero()
    mut = (target(-1) - rhs).is_zero()
    if not ok or mut:
        raise SystemExit(f"python check: identity {ok}, mutant accepted {mut}")

    # sparse cofactors in Rocq generator order
    sp = [(j, terms(c, M * K if j < 5 else Fraction(M * K, dW**2))) for j, c in cofactor_polys(col)]

    lm_lit = "; ".join(f"({k}%nat, ({a}, {b}))" for k, (a, b) in sorted(num.items()))
    lm_mut = "; ".join(
        f"({k}%nat, ({-a if k == k0 else a}, {-b if k == k0 else b}))" for k, (a, b) in sorted(num.items())
    )
    cofs = ";\n".join(f"  ({j}%nat, {lit(ts, '      ')})" for j, ts in sp)
    C = column
    text = f"""(** * Column {C} of the Iso -> N- lift over Q(i), as an exact ideal membership in Z[i][s1..s9, v].

    Generated by ci/quantum-sources/iso_qi_column.py (ci/quantum-sources/iso_lift_columns.py writes columns
    2 to 17 with it) from the gororoba-quantum certificate iso-lift-column-certificate:
    - column-{C}.txt {digests[f"column-{C}.txt"]}.
    IsoLiftData.v of rocq/quantum holds the shared data, the digests of their inputs and their reading: s1..s9
    and v, [iso_W_data] (dW = {dW}), [iso_NH_data] (dN = {dN}), [iso_U0], [iso_JG], [iso_selected], [iso_gens]
    and [iso_local_gens].

    [iso_header_{C}]: the header quadruple q_{C} of map-im-qi.sing, so gpf4 (iso_entry iso_NH_data) q_{C} =
    dN^2 H_{C}.
    [iso_lm_{C}]: the nonzero entries of the column; the generator checks all 17 entries against the retained map.
    [iso_target_{C} lm]: M (den dW^2 gpf4 iso_NH q_{C} - sum_k dN^2 num_k gpf4 iso_W sel_k), with M = {M},
    den = {den_lm}, dW = {dW}, dN = {dN}, and Lm[k, {C}] = num_k / den the column of the retained inverse
    transpose ([iso_lm_{C}]). It equals M den dW^2 dN^2 (H_{C} - sum_k Lm[k, {C}] PF_(sel k)).

    [iso_lift_column_{C}]: that target lies in the ideal of [iso_gens] in Z[i][s, v]. Since u0(0) is nonzero
    ([iso_u0_origin]), the substitution v = 1/u0 maps Z[i][s, v] into the local ring Q(i)[s]_(s) and sends
    v u0 - 1 to 0, so H_{C} - sum_k Lm[k, {C}] PF_(sel k) lies in J0 + m I_W there. Rocq proves the membership in
    Z[i][s, v] and, below, the evaluation identity; the ring Q(i)[s]_(s), the division by M den dW^2 dN^2 and
    the membership in J0 + m I_W there are prose and are not Rocq statements.

    [iso_lift_column_{C}_local]: the substitution as a theorem of QiLocalization.v. In every commutative ring
    with a square root of -1 and values for s1..s9 and v such that v u0 = 1, the value of the target is a
    linear combination of the values of [iso_local_gens].
    The local ring Q(i)[s]_(s) with v = 1 / u0 is such a ring; this file constructs no ring, and the factor
    M den dW^2 dN^2 of the target is a unit there because the ring contains Q.
    [iso_lift_column_{C}_mod5]: the instance F_5 with i = 2 at the point [iso_rho5]. It shows that the
    condition v u0 = 1 holds in a ring with 1 <> 0; it is no substitute for the local ring.
    [iso_lift_column_{C}_mutant_rejected]: the target with Lm[{k0}, {C}] negated
    is refused. *)

From Stdlib Require Import ZArith List NArith Lia Ring_theory Zmod.
Require Import HilbertCellCertificate QiCofactorCertificate QiLocalization IsoLiftData.
Import ListNotations.
Open Scope Z_scope.

Definition iso_M_{C} : Z := {M}.
Definition iso_den_{C} : Z := {den_lm}.
Definition iso_header_{C} : nat * nat * nat * nat := ({", ".join(str(x) for x in head)})%nat.
Definition iso_lm_{C} : list (nat * (Z * Z)) := [{lm_lit}].
Definition iso_lm_{C}_mutant : list (nat * (Z * Z)) := [{lm_mut}].

Definition iso_target_{C} (lm : list (nat * (Z * Z))) : gpoly :=
  gscale_z iso_M_{C}
    (fold_left
       (fun t e => gsub t (gscale (iso_dN ^ 2 * fst (snd e), iso_dN ^ 2 * snd (snd e)) (iso_selected_PF (fst e))))
       lm (gscale_z (iso_den_{C} * iso_dW ^ 2) (gpf4 (iso_entry iso_NH_data) iso_header_{C}))).

Definition iso_cofs_{C} : list (nat * list (N * Z * Z)) := [
{cofs}].

Lemma iso_scalars_{C} : iso_M_{C} <> 0 /\\ iso_den_{C} <> 0 /\\ iso_dW <> 0 /\\ iso_dN <> 0.
Proof. vm_compute. repeat split; discriminate. Qed.

Theorem iso_lift_column_{C} : in_ideal_qi iso_gens (iso_target_{C} iso_lm_{C}).
Proof.
  apply (qcheck_in_ideal _ (qdense iso_n (length iso_gens) iso_cofs_{C})).
  vm_compute. reflexivity.
Qed.

Lemma iso_lift_column_{C}_mutant_rejected :
  qcheck (iso_target_{C} iso_lm_{C}_mutant) (qdense iso_n (length iso_gens) iso_cofs_{C}) iso_gens = false.
Proof. vm_compute. reflexivity. Qed.

Theorem iso_lift_column_{C}_local
    (R : Type) (rO rI : R) (radd rmul rsub : R -> R -> R) (ropp : R -> R)
    (Rth : ring_theory rO rI radd rmul rsub ropp (@eq R))
    (iR : R) (iR_square : rmul iR iR = ropp rI) (rho : nat -> R) :
  rmul (rho 9%nat) (geval R rO rI radd rmul ropp iR rho iso_U0) = rI ->
  exists cs : list R,
    length cs = length iso_local_gens /\\
    geval R rO rI radd rmul ropp iR rho (iso_target_{C} iso_lm_{C}) =
    dot R rO radd rmul cs (map (geval R rO rI radd rmul ropp iR rho) iso_local_gens).
Proof.
  intros U.
  apply (localize R rO rI radd rmul rsub ropp Rth iR iR_square rho iso_n 9 iso_U0); [unfold iso_n; lia | exact U |].
  exact iso_lift_column_{C}.
Qed.

Corollary iso_lift_column_{C}_mod5 :
  (Zmod.one : Zmod 5) <> Zmod.zero /\\
  exists cs : list (Zmod 5),
    length cs = length iso_local_gens /\\
    geval (Zmod 5) Zmod.zero Zmod.one Zmod.add Zmod.mul Zmod.opp (Zmod.of_Z 5 2) iso_rho5
      (iso_target_{C} iso_lm_{C}) =
    dot (Zmod 5) Zmod.zero Zmod.add Zmod.mul cs
      (map (geval (Zmod 5) Zmod.zero Zmod.one Zmod.add Zmod.mul Zmod.opp (Zmod.of_Z 5 2) iso_rho5) iso_local_gens).
Proof.
  split.
  - intros H. apply (f_equal Zmod.to_Z) in H. vm_compute in H. discriminate H.
  - apply (iso_lift_column_{C}_local (Zmod 5) Zmod.zero Zmod.one Zmod.add Zmod.mul Zmod.sub Zmod.opp
             (Zmod.ring_theory 5) (Zmod.of_Z 5 2)); vm_compute; reflexivity.
Qed.

Print Assumptions iso_lift_column_{C}.
Print Assumptions iso_lift_column_{C}_local.
Print Assumptions iso_lift_column_{C}_mod5.
"""
    summary = f"{len(sp)} cofactors, {sum(len(ts) for _j, ts in sp)} cofactor terms, M = {M}"
    return text, summary


def confine_out(raw: str) -> Path:
    """The scratch file PATH of --out: a .v file in an existing directory outside this checkout, no symbolic link."""
    path = Path(raw)
    parent = path.parent.resolve()
    if path.suffix != ".v" or not parent.is_dir() or path.is_symlink() or (path.exists() and not path.is_file()):
        raise refuse(f"--out {raw} is no .v file in an existing directory")
    out = parent / path.name
    if out.is_relative_to(MATH.resolve()):
        raise refuse(f"--out {raw} lies inside this checkout")
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help=f"write {DATA_SOURCE} and IsoLiftColumn1.v (no option)")
    mode.add_argument("--check", action="store_true", help="compare the two renderings with the tracked sources")
    mode.add_argument("--count", action="store_true", help="print the trie products of the column, or of all 17")
    mode.add_argument("--out", metavar="PATH", help="write the module of the column to the scratch file PATH")
    parser.add_argument("--column", type=int, help="the column, 1 to 17 (--out: default 1; --count: default all 17)")
    arguments = parser.parse_args()
    if arguments.column is not None and not 1 <= arguments.column <= COLUMNS:
        parser.error(f"--column {arguments.column} is outside 1..{COLUMNS}")
    if (arguments.write or arguments.check) and arguments.column is not None:
        parser.error("--write and --check render the data and column 1 and take no --column")
    column = 1 if arguments.column is None else arguments.column
    if arguments.count:
        return count(list(range(1, COLUMNS + 1)) if arguments.column is None else [column])
    cert = load_certificate([column])
    text, summary = render_column(cert, column)
    if arguments.out is not None:
        out = confine_out(arguments.out)
        try:
            with out.open("x", encoding="utf-8") as handle:
                handle.write(text)
        except FileExistsError:
            raise refuse(f"--out {arguments.out} exists") from None
        print(f"iso_qi_column: wrote {out.name} outside the checkout; {summary}")
        return 0
    files = {DATA_SOURCE: render_data(cert), "IsoLiftColumn1.v": text}
    if arguments.write:
        for name, rendered in files.items():
            (ROCQ / name).write_text(rendered, encoding="utf-8")
        print(f"iso_qi_column: wrote {' and '.join(files)}; {summary}")
        return 0
    stale = [name for name, rendered in files.items() if not fresh(ROCQ / name, rendered)]
    if stale:
        print(f"iso_qi_column: {' and '.join(stale)} differ from the rendering", file=sys.stderr)
        return 1
    print(f"iso_qi_column: {' and '.join(files)} fresh; {summary}")
    return 0


def fresh(path: Path, rendered: str) -> bool:
    return path.is_file() and path.read_text(encoding="utf-8") == rendered


if __name__ == "__main__":
    sys.exit(main())
