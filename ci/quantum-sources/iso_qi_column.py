"""Render a column of the Iso -> N- lift certificate over Q(i), from gororoba-quantum; IsoLiftColumn1.v is column 1.

The input is the certificate directory docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate
of the checkout GOROROBA_QUANTUM names, with the retained script map-im-qi.sing and map induced-im.json of
../iso-induced-slice-map. The generator requires the sha256 of each of the five certificate data files it reads for
column 1 (PINS: column-1.txt, unit.txt, check_column.py, map-im-qi.sing, induced-im.json); check_column.py also imports
gororoba_quantum/parallel.py, which PINS does not cover and which the render path calls no function of. Another column
reads its column-N.txt unpinned, only with --allow-unpinned, and its rendered header names the digest that was read.
The generator imports that directory's check_column.py, which rebuilds the Schur forms W and N_H from the frames C, F
and FH, the germ generators and the axis unit u0. Before it renders, the generator runs frame_problems and unit_problems
of that module: the frames are invertible, the axis unit u0 equals the recomputed one, and the germ generators JG and
the ideal of the four polynomials of map-im-qi.sing include each other (the CW and CJ combinations). It requires the
exported lift column to equal the column of the retained inverse transpose, the AJ and AP indices of the column file to
lie in range, and a nonzero target. It clears denominators, checks over Q(i) in Python the identity that the
rendered theorem states, and requires the same identity with the first nonzero entry of Lm negated to fail; then it
renders the data, the generators, the target and the two vm_compute statements of QiCofactorCertificate.v.

    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_qi_column.py --check | --write
    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_qi_column.py [--column N] [--allow-unpinned] MODE
    with MODE one of --check, --count and --out PATH.

--check renders the column (default 1) and compares it with rocq/quantum/IsoLiftColumnN.v (status 1 on a difference or
a missing file, a changed input digest or a failed identity); --write writes column 1 there and takes no other option,
since quantum_checkout.py refuses every other option in a write. --out PATH creates the scratch file PATH, a new .v
file outside this checkout; an existing PATH, a hard link to a tracked file included, is refused. --count prints, per
column (all 17 without --column), the cofactors, their terms and the trie products of qcheck, and checks no
identity: for each of the 1139 generators, the real and imaginary terms of its cofactor times the real and imaginary
terms of the generator as gmul and gpf4 build it, uncollected. Needs python-flint and sympy (check_column.py).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import Any

from quantum_checkout import MATH, ROCQ, ROOT

RUNS = ROOT / "docs" / "evidence" / "a5-exceptional-fibers" / "working" / "runs"
CERT = RUNS / "iso-lift-column-certificate"
COLUMNS = 17
PINS = {
    "column-1.txt": "5b78ab597e09a082a26a6bd29c4f99eaaf9e1dd4c363514dfef71a3f89490e52",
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


def load_check_column(columns: list[int], allow_unpinned: bool) -> tuple[Any, dict[str, str]]:
    """check_column.py of the certificate directory, after every pinned input matches its sha256, with the digest of
    each file read. A column file that PINS does not pin is read only when allow_unpinned is set."""
    names = [f"column-{c}.txt" for c in columns] + [n for n in PINS if not n.startswith("column-")]
    digests = {}
    for name in names:
        path = CERT / name
        if not path.is_file():
            raise fail(f"{name} does not exist under {CERT.name}")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        pin = PINS.get(name)
        if pin is None and not allow_unpinned:
            raise refuse(f"{name} is not pinned; pass --allow-unpinned to read it")
        if pin is not None and digest != pin:
            raise fail(f"{name} has sha256 {digest}, pinned {pin}")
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


def count(columns: list[int], allow_unpinned: bool) -> int:
    """Print the cofactors, cofactor terms and trie products of each column, and the total of several columns."""
    cc, _digests = load_check_column(columns, allow_unpinned)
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


def data_definitions(
    cc: Any, forms: dict[str, Any], unit: dict[str, Any], selected: list[int], dW: int, dN: int
) -> str:
    """The Rocq text that every column shares: the imports, the quadruples, the data of dW W and dN N_H, u0, the germ
    generators and iso_gens, whose entries a column or a span identity reads."""
    W, NH = forms["W"], forms["NH"]
    JG = [unit["JG"][(idx,)] for idx in range(1, 5)]
    U0 = unit["U0"][()]
    quads = "; ".join(f"({a}, {b}, {c}, {d})" for a, b, c, d in cc.QUADRUPLES)
    return f"""From Stdlib Require Import ZArith List NArith Lia Ring_theory Zmod.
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
  flat_map (fun r => map (fun q => gmul (gvar iso_n r) (iso_PF q)) iso_quadruples) (seq 0 9)."""


def render(column: int, allow_unpinned: bool) -> tuple[str, str]:
    """The rendered source of one column and a one-line summary, after the exact Python check of its identity and
    mutant."""
    cc, digests = load_check_column([column], allow_unpinned)
    data, forms, unit = cc.load_all()
    problems = [*cc.frame_problems(data, forms), *cc.unit_problems(data, forms, unit)]
    if problems:
        raise fail("the certificate unit data is refused: " + "; ".join(problems))
    if len(data["headers"]) != COLUMNS:
        raise fail(f"{len(data['headers'])} header quadruples, not {COLUMNS}")
    col = cc.read_records((CERT / f"column-{column}.txt").read_text(encoding="utf-8"), "column")
    check_indices(cc, col, unit)
    lm_ref = [cc.from_sympy(x) for x in cc.lift_column(column - 1)]

    def scaled(g, scale):
        return g * cc.constant(Fraction(scale))

    W, NH = forms["W"], forms["NH"]
    dW = lcm(*[den(W[a][b]) for a, b in UP])
    dN = lcm(*[den(NH[a][b]) for a, b in UP])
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
    selected = [int(k) for k in json.loads(cc.RECORD.read_text(encoding="utf-8"))["selected_weight"]]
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
    for g in [W[a][b] for a, b in UP] + [NH[a][b] for a, b in UP] + JG + [U0]:
        if any(e[NV - 1] for e in items(g)):
            raise fail("a datum other than a cofactor involves v")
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
    unpinned = "" if f"column-{C}.txt" in PINS else " (not pinned by the generator)"
    text = f"""(** * Column {C} of the Iso -> N- lift over Q(i), as an exact ideal membership in Z[i][s1..s9, v].

    Generated by ci/quantum-sources/iso_qi_column.py from the gororoba-quantum certificate
    iso-lift-column-certificate. It pins the certificate data files by sha256 and refuses the render when
    frame_problems or unit_problems of check_column.py reports a problem (check_column.py also imports
    gororoba_quantum/parallel.py, which is not pinned and which the generator calls no function of):
    - column-{C}.txt {digests[f"column-{C}.txt"]}{unpinned};
    - unit.txt {digests["unit.txt"]};
    - check_column.py {digests["check_column.py"]};
    - map-im-qi.sing {digests["../iso-induced-slice-map/map-im-qi.sing"]};
    - induced-im.json {digests["../iso-induced-slice-map/induced-im.json"]}.

    Variables: s1..s9 are the variables 0..8 of [iso_n] = 10 and v is variable 9.

    Data that the generator binds and this file does not recompute (check_column.py of the certificate builds
    them from the retained frames C, F and FH):
    - [iso_W_data]: the entries (a < b) of dW W, with W = det(B) D + X^T adj(B) X the Schur form of the
      weight frame F and dW = {dW}, so [iso_PF q] = gpf4 (iso_entry iso_W_data) q = dW^2 PF_q;
    - [iso_NH_data]: the entries (a < b) of dN N_H, with N_H = Pf(B_H) D_H + X_H^T A_H X_H in the header
      frame FH and dN = {dN}, so gpf4 (iso_entry iso_NH_data) q_{C} = dN^2 H_{C};
    - [iso_U0]: the axis unit u0 = Pf(B)|axis Pf(B_H)|axis;
    - [iso_JG]: the generating set (s8, s7, s4, s5^2 + 4 s3 s6 + 4 s1 s9) of the germ ideal J0 exported by
      unit.txt; the generator requires its ideal to equal the ideal of the four polynomials of map-im-qi.sing
      (the CW and CJ combinations of unit_problems);
    - [iso_selected] and [iso_header_{C}]: the selected_weight list of induced-im.json and the header quadruple
      q_{C} of map-im-qi.sing;
    - [iso_lm_{C}]: the nonzero entries of the column; the generator checks all 17 entries against the retained map.
    None of [iso_W_data], [iso_NH_data], [iso_U0] and [iso_JG] involves v (the generator requires it), so the
    substitution v = 1/u0 below fixes H_{C}, the PF_a and J0.

    [iso_gens]: the four J_g, then v u0 - 1, then s_r PF'_a for r = 1..9 and a = 1..126 at index
    5 + 126 (r - 1) + (a - 1); they generate J0 + (v u0 - 1) + m I_W with m = (s1, .., s9).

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
    linear combination of the values of [iso_local_gens], the four J_g and the 1134 products s_r PF'_a. The
    local ring Q(i)[s]_(s) with v = 1 / u0 is such a ring; this file constructs no ring, and the factor
    M den dW^2 dN^2 of the target is a unit there because the ring contains Q.
    [iso_lift_column_{C}_mod5]: the instance F_5 with i = 2, s = 0 and v = 1, where u0 = -64 = 1. It shows that
    the hypothesis v u0 = 1 holds in a ring with 1 <> 0; it is no substitute for the local ring.
    [iso_lift_column_{C}_mutant_rejected]: the target with Lm[{k0}, {C}] negated
    is refused. *)

{data_definitions(cc, forms, unit, selected, dW, dN)}

Definition iso_M_{C} : Z := {M}.
Definition iso_den_{C} : Z := {den_lm}.
Definition iso_dW : Z := {dW}.
Definition iso_dN : Z := {dN}.
Definition iso_header_{C} : nat * nat * nat * nat := ({", ".join(str(x) for x in head)})%nat.
Definition iso_lm_{C} : list (nat * (Z * Z)) := [{lm_lit}].
Definition iso_lm_{C}_mutant : list (nat * (Z * Z)) := [{lm_mut}].

Definition iso_selected_PF (k : nat) : gpoly :=
  iso_PF (nth (pred (nth (pred k) iso_selected 0%nat)) iso_quadruples (0, 0, 0, 0)%nat).

Definition iso_target_{C} (lm : list (nat * (Z * Z))) : gpoly :=
  gscale_z iso_M_{C}
    (fold_left
       (fun t e => gsub t (gscale (iso_dN ^ 2 * fst (snd e), iso_dN ^ 2 * snd (snd e)) (iso_selected_PF (fst e))))
       lm (gscale_z (iso_den_{C} * iso_dW ^ 2) (gpf4 (iso_entry iso_NH_data) iso_header_{C}))).

Definition iso_cofs_{C} : list (nat * list (N * Z * Z)) := [
{cofs}].

Lemma iso_u0_origin : (const_coef (fst iso_U0), const_coef (snd iso_U0)) <> (0, 0).
Proof. vm_compute. discriminate. Qed.

Lemma iso_scalars_{C} : iso_M_{C} <> 0 /\\ iso_den_{C} <> 0 /\\ iso_dW <> 0 /\\ iso_dN <> 0.
Proof. vm_compute. repeat split; discriminate. Qed.

Lemma iso_gens_length : length iso_gens = 1139%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem iso_lift_column_{C} : in_ideal_qi iso_gens (iso_target_{C} iso_lm_{C}).
Proof.
  apply (qcheck_in_ideal _ (qdense iso_n (length iso_gens) iso_cofs_{C})).
  vm_compute. reflexivity.
Qed.

Lemma iso_lift_column_{C}_mutant_rejected :
  qcheck (iso_target_{C} iso_lm_{C}_mutant) (qdense iso_n (length iso_gens) iso_cofs_{C}) iso_gens = false.
Proof. vm_compute. reflexivity. Qed.

Definition iso_local_gens : list gpoly :=
  iso_JG ++ flat_map (fun r => map (fun q => gmul (gvar iso_n r) (iso_PF q)) iso_quadruples) (seq 0 9).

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

Definition iso_rho5 (k : nat) : Zmod 5 := if Nat.eqb k 9 then Zmod.one else Zmod.zero.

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
    mode.add_argument("--write", action="store_true", help="write rocq/quantum/IsoLiftColumn1.v (column 1, no option)")
    mode.add_argument(
        "--check", action="store_true", help="compare the rendering of the column with its tracked source"
    )
    mode.add_argument("--count", action="store_true", help="print the trie products of the column, or of all 17")
    mode.add_argument("--out", metavar="PATH", help="write the rendering of the column to the scratch file PATH")
    parser.add_argument("--column", type=int, help="the column, 1 to 17 (default 1; with --count, all 17)")
    parser.add_argument("--allow-unpinned", action="store_true", help="read a column file that PINS does not pin")
    arguments = parser.parse_args()
    if arguments.column is not None and not 1 <= arguments.column <= COLUMNS:
        parser.error(f"--column {arguments.column} is outside 1..{COLUMNS}")
    if arguments.write and (arguments.column not in (None, 1) or arguments.allow_unpinned):
        parser.error("--write renders column 1 only")
    column = 1 if arguments.column is None else arguments.column
    if arguments.count:
        return count(list(range(1, COLUMNS + 1)) if arguments.column is None else [column], arguments.allow_unpinned)
    text, summary = render(column, arguments.allow_unpinned)
    target = ROCQ / f"IsoLiftColumn{column}.v"
    if arguments.write:
        target.write_text(text, encoding="utf-8")
        print(f"iso_qi_column: wrote {target.name}; {summary}")
        return 0
    if arguments.out is not None:
        out = confine_out(arguments.out)
        try:
            with out.open("x", encoding="utf-8") as handle:
                handle.write(text)
        except FileExistsError:
            raise refuse(f"--out {arguments.out} exists") from None
        print(f"iso_qi_column: wrote {out.name} outside the checkout; {summary}")
        return 0
    if not target.is_file() or target.read_text(encoding="utf-8") != text:
        print(f"iso_qi_column: {target.name} differs from the rendering", file=sys.stderr)
        return 1
    print(f"iso_qi_column: {target.name} fresh; {summary}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
