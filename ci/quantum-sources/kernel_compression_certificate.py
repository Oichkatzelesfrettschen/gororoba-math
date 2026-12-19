"""Rocq certificate that compression to the rank-16 atlas kernels at w = e_1 + i e_2 forgets the e_16 output.

For each sign s of the N cone, z = (w, 0, s i w) is the fixture of
docs/evidence/a5-kernel-bundles/kernel_frames.py of gororoba-quantum, x the doubly pure element of level 5 with
x_k = Re z_k and x_(16+k) = Im z_k, and L the 32 x 32 integer matrix of y -> x y (column q is x e_q). The script reads
from that checkout the three principal pivots per sign of transition_atlas.py, the realified Schur frame F of each
chart, the kernel projector P = F (F^T F)^-1 F^T and the retained values of docs/evidence/cd-lift-frames/record.json,
and renders rocq/quantum/A5KernelCompression.v. That file computes L, the twisted left operators L^Q_(e_i) and every
trace in the Rocq kernel from TowerSign.sign of CdTowerBasisBridge.v; it takes from this script only x, the integer
table 4P, the scaled chart frames with their Gram inverse witnesses and a rank witness of L, and checks each by
vm_compute.

--check recomputes every table from the gororoba-quantum checkout, verifies in exact arithmetic that the Python ports
of the Rocq formulas agree with gororoba-quantum (TowerSign with cd_core.cd_sign on all 32 x 32 index pairs, the left
action with cd_core.left_mult_matrix_exact on every entry, the twisted operator with a5_twist_invariants.left_operator
on every entry at e_1 and e_2, and the full invariant with a5_twist_invariants.invariant), that the compressed and full
invariants equal the retained record, and that the tracked Rocq file is the rendering; --write renders the file.

Usage:
    GOROROBA_QUANTUM=PATH "$PYTHON" -B -W error ci/quantum-sources/kernel_compression_certificate.py --check
    GOROROBA_QUANTUM=PATH "$PYTHON" -B -W error ci/quantum-sources/kernel_compression_certificate.py --write
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from typing import Any

from quantum_checkout import ROCQ, ROOT

sys.path.insert(0, str(ROOT / "gororoba_quantum"))
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "docs/evidence/a5-kernel-bundles"))

import a5_twist_invariants as twist  # noqa: E402
import cd_core  # noqa: E402
import cd_lift_frames as lift  # noqa: E402
import kernel_frames as frames  # noqa: E402
import sympy as sp  # noqa: E402

ROCQ_FILE = ROCQ / "A5KernelCompression.v"
RECORD = ROOT / "docs/evidence/cd-lift-frames/record.json"
DIM = 32
RANK = 16
SIGNS = ((1, "plus"), (-1, "minus"))
# record name, scale c with c Q integral, Rocq name
TWISTS = (("identity", 1, "identity"), ("double", 1, "double"), ("rank-one", 1, "rank_one"), ("cross", 5, "cross"))
Matrix = list[list[int]]


def require(ok: bool, message: str) -> None:
    if not ok:
        print(f"kernel_compression_certificate: {message}", file=sys.stderr)
        raise SystemExit(1)


def neg_sign(k: int, p: int, q: int) -> bool:
    """TowerSign.neg_sign of CdTowerBasisBridge.v, branch for branch."""
    if k == 0:
        return False
    h = 1 << (k - 1)
    if p < h:
        return neg_sign(k - 1, p, q) if q < h else neg_sign(k - 1, q - h, p)
    if q < h:
        return (q != 0) ^ neg_sign(k - 1, p - h, q)
    return True if q == h else neg_sign(k - 1, q - h, p - h)


def sgn(p: int, q: int) -> int:
    return -1 if neg_sign(5, p, q) else 1


def left_mult(x: list[int]) -> Matrix:
    """The Rocq left_mult: entry (r, q) is x_(r xor q) sign(r xor q, q)."""
    return [[x[r ^ q] * sgn(r ^ q, q) for q in range(DIM)] for r in range(DIM)]


def twist_entry(name: str, r: int, s: int) -> int:
    """c Q at the pure units e_(r+1), e_(s+1), as the Rocq tw_ definitions."""
    diagonal = int(r == s)
    if name == "identity":
        return diagonal
    if name == "double":
        return 2 * diagonal
    if name == "rank-one":
        return diagonal + int(r == s == 15)
    return 5 * diagonal + int({r, s} == {1, 9})


def twisted(name: str, c: int, i: int) -> Matrix:
    """The Rocq twisted_left: c L^Q_(e_i), column j is c (e_i <>_Q e_j)."""
    out = [[0] * DIM for _ in range(DIM)]
    for row in range(DIM):
        for j in range(DIM):
            t = i ^ j
            s1, s2 = sgn(i, j), sgn(j, i)
            sym, anti = (s1 + s2) // 2, (s1 - s2) // 2
            if t == 0:
                out[row][j] = c * (sym + anti) if row == 0 else 0
            else:
                diagonal = c * sym if row == t else 0
                out[row][j] = diagonal + (0 if row == 0 else anti * twist_entry(name, row - 1, t - 1))
    return out


def mul(a: Matrix, b: Matrix) -> Matrix:
    columns = list(zip(*b, strict=True))
    return [[sum(u * v for u, v in zip(row, column, strict=True)) for column in columns] for row in a]


def transpose(a: Matrix) -> Matrix:
    return [list(column) for column in zip(*a, strict=True)]


def trace(a: Matrix) -> int:
    return sum(a[i][i] for i in range(len(a)))


def integral(matrix: sp.Matrix) -> tuple[int, Matrix]:
    """The least positive f with f M integral, and f M."""
    entries = [sp.Rational(value) for value in matrix]
    f = math.lcm(*(int(value.q) for value in entries))
    return f, [[int(sp.Rational(matrix[r, q]) * f) for q in range(matrix.cols)] for r in range(matrix.rows)]


def inverse_witness(matrix: Matrix) -> tuple[int, Matrix]:
    """The least positive e and the integer H with M H = e I."""
    return integral(sp.Matrix(matrix).inv())


def compressed(p4: Matrix, name: str, c: int, i: int) -> tuple[Matrix, Fraction, Fraction]:
    b = mul(mul(p4, twisted(name, c, i)), p4)
    d = mul(transpose(b), b)
    k = 16 * c
    s = Fraction(trace(d) + trace(mul(b, b)), k**2)
    v = Fraction(trace(mul(d, d)), 16 * k**4) - Fraction(trace(d) ** 2, 256 * k**4)
    return b, s, v


def full(name: str, c: int) -> Fraction:
    total = Fraction(0)
    for i in (1, 2):
        lc = twisted(name, c, i)
        gram = mul(transpose(lc), lc)
        second = Fraction(trace(gram), c**2)
        v = (Fraction(trace(mul(gram, gram)), c**4) - 2) / (DIM - 2) - ((second - 2) / (DIM - 2)) ** 2
        total += second + Fraction(trace(mul(lc, lc)), c**2) + v * v
    return total


def ports_agree() -> None:
    require(all(sgn(p, q) == cd_core.cd_sign(DIM, p, q) for p in range(DIM) for q in range(DIM)), "TowerSign port")
    for name, c, _ in TWISTS:
        q = lift.twist_matrix(name)
        for i in (1, 2):
            reference = twist.left_operator(DIM, i, q)
            ours = twisted(name, c, i)
            require(
                all(
                    Fraction(int(reference[r, j].p), int(reference[r, j].q)) * c == ours[r][j]
                    for r in range(DIM)
                    for j in range(DIM)
                ),
                f"twisted operator {name} at e_{i}",
            )
        require(str(full(name, c)) == twist.invariant(DIM, q)["J"], f"full invariant of {name}")


def sign_data(sign: int) -> dict[str, Any]:
    z = frames._nullity_sixteen_z(0, 1, sign)
    coordinates = frames._real_coordinates_from_z(z)
    require(all(value.denominator == 1 for value in coordinates), "integral point")
    x = [int(value) for value in coordinates]
    lx = left_mult(x)
    reference = cd_core.left_mult_matrix_exact(DIM, x)
    require(lx == [[int(value) for value in row] for row in reference], "left action port")
    pivots = lift.pivots_for(sign)
    require(len(pivots) == 3, "three charts")
    p4 = [[int(value * 4) for value in lift.projector((sign, pivots[0])).row(r)] for r in range(DIM)]
    bordered = frames._bordered_matrix(z)
    charts = []
    for pivot in pivots:
        frame = frames._real_kernel_frame(frames._principal_frame(bordered, pivot)[0])
        require(frame.shape == (DIM, RANK), "frame shape")
        f, fc = integral(frame)
        e, h = inverse_witness(mul(transpose(fc), fc))
        require(mul(lx, fc) == [[0] * RANK for _ in range(DIM)], "chart frame annihilated")
        projected = [[4 * value for value in row] for row in mul(mul(fc, h), transpose(fc))]
        require(projected == [[e * value for value in row] for row in p4], "chart projector")
        charts.append({"pivot": list(pivot), "scale": f, "frame": fc, "e": e, "h": h})
    columns = list(sp.Matrix(lx).rref()[1])
    rows = list(sp.Matrix(lx).T.rref()[1])
    require(len(columns) == len(rows) == RANK, "rank of L")
    d, g = inverse_witness([[lx[r][q] for q in columns] for r in rows])
    return {"x": x, "p4": p4, "charts": charts, "rows": rows, "cols": columns, "d": d, "g": g}


def values_agree(data: dict[int, dict[str, Any]]) -> dict[tuple[int, str], Fraction]:
    record = {entry["sign"]: entry for entry in json.loads(RECORD.read_text(encoding="utf-8"))["charts"]}
    values: dict[tuple[int, str], Fraction] = {}
    for sign, _ in SIGNS:
        p4 = data[sign]["p4"]
        for name, c, _ in TWISTS:
            terms = [compressed(p4, name, c, i) for i in (1, 2)]
            rows = record[sign]["twists"][name]
            values[sign, name] = sum((s + v * v for _, s, v in terms), Fraction(0))
            values[sign, name + ":S1"] = terms[0][1]
            require(str(values[sign, name]) == rows["compressed_J"], f"compressed J of {name}")
            require([[str(s), str(v)] for _, s, v in terms] == rows["SV"], f"compressed S and V of {name}")
            values[0, name] = full(name, c)
            require(str(values[0, name]) == rows["full"]["J"], f"full J of {name}")
        for i in (1, 2):
            require(compressed(p4, "identity", 1, i)[0] == compressed(p4, "rank-one", 1, i)[0], "blind compression")
        require(compressed(p4, "identity", 1, 1)[0] != compressed(p4, "cross", 5, 1)[0], "visible perturbation")
    return values


def z_list(values: list[int]) -> str:
    return "[" + "; ".join(str(v) if v >= 0 else f"({v})" for v in values) + "]"


def z_table(rows: Matrix) -> str:
    return "[" + ";\n     ".join(z_list(row) for row in rows) + "]"


def q_lit(value: Fraction) -> str:
    numerator = str(value.numerator) if value.numerator >= 0 else f"({value.numerator})"
    return f"({numerator} # {value.denominator})"


def vm(statement: str, name: str) -> str:
    return f"Theorem {name} : {statement}.\nProof. vm_compute. reflexivity. Qed.\n\n"


PREAMBLE = """(** Compression to the rank-16 atlas kernels of the N cone at w = e_1 + i e_2 forgets the e_16 output.

    Generated by ci/quantum-sources/kernel_compression_certificate.py from the gororoba-quantum checkout
    (docs/evidence/a5-kernel-bundles and docs/evidence/cd-lift-frames); edit the generator, not this file.

    For each sign s, x is the doubly pure element of level 5 of the fixture z = (w, 0, s i w), and left_mult x is
    the matrix of y -> x y, column q being x e_q, with every sign from TowerSign.sign of CdTowerBasisBridge.v. The
    twisted operator c L^Q_(e_i) has column j equal to c ((e_i e_j + e_j e_i) / 2 + Q (e_i e_j - e_j e_i) / 2), with
    Q acting on the 31 pure units; the four twists are I, 2 I, I + E_(16,16) and I + (E_(2,10) + E_(10,2)) / 5, each
    with an integer c making c Q integral. The tables are data: 4P, three chart frames F per sign scaled to integers
    with integer H and e satisfying (F^T F) H = e I, and a 16 x 16 minor of left_mult x with an integer inverse
    witness. vm_compute checks on the table 4P that P is symmetric and idempotent with trace 16, that left_mult x
    annihilates P and every frame, that P e_16 = 0, that each chart projector F (F^T F)^-1 F^T equals P, and that
    left_mult x has rank at least 16. An idempotent has rank equal to its trace, so the range of P is a 16-dimensional
    subspace of the kernel of left_mult x, whose dimension is at most 16: P is the orthogonal projector onto that
    kernel, an argument stated here and in no theorem, and the three charts of each sign give the same compression.
    With B = P L^Q_(e_j) P, D = B^T B, S = tr D + tr (B B),
    V = tr (D D) / 16 - (tr D / 16)^2 and J the sum over j = 1, 2 of S + V^2, the compressed operators of I and
    I + E_(16,16) coincide and both have J = 9/2048, while the full invariant, with V normalized as
    (tr (D D) - 2) / 30 - ((tr D - 2) / 30)^2, changes from 0 to 10841/5000. 2 I and the cross twist are the
    sensitivity controls. The generator takes the chart pivots from transition_atlas.py, outside the kernel.
    On the compute workstation (Rocq 9.3, 2026-12-19, load average about 20) the file compiled in 3 to 17 s over two
    runs, and rocq check re-checked it with its imports in 142 s on its lazy machine and in 16 to 42 s with
    -bytecode-compiler yes. *)

From Stdlib Require Import ZArith QArith List PeanoNat.
Require CdTowerBasisBridge.
Import ListNotations.
Local Open Scope Z_scope.

Definition mat := list (list Z).
Definition sgn (p q : nat) : Z := CdTowerBasisBridge.TowerSign.sign 5 p q.
Definition idx (n : nat) := seq 0 n.
Definition col (m : mat) (j : nat) : list Z := map (fun row => nth j row 0) m.
Definition transpose (m : mat) (cols : nat) : mat := map (col m) (idx cols).
Fixpoint dot (u v : list Z) : Z :=
  match u, v with
  | a :: u', b :: v' => a * b + dot u' v'
  | _, _ => 0
  end.
Definition mul (a b : mat) (cols : nat) : mat :=
  let bt := transpose b cols in map (fun row => map (dot row) bt) a.
Definition trace (m : mat) : Z := fold_left Z.add (map (fun i => nth i (nth i m []) 0) (idx (length m))) 0.
Definition scale (c : Z) (m : mat) : mat := map (map (Z.mul c)) m.
Definition zeros (rows cols : nat) : mat := repeat (repeat 0 cols) rows.
Definition eye (n : nat) : mat := map (fun i => map (fun j => if Nat.eqb i j then 1 else 0) (idx n)) (idx n).
Definition minor (m : mat) (rows cols : list nat) : mat :=
  map (fun r => map (fun q => nth q (nth r m []) 0) cols) rows.

Definition left_mult (x : list Z) : mat :=
  map (fun r => map (fun q => nth (Nat.lxor r q) x 0 * sgn (Nat.lxor r q) q) (idx 32)) (idx 32).

(** c Q at the pure units e_(r+1) and e_(s+1). *)
Definition tw_identity (r s : nat) : Z := if Nat.eqb r s then 1 else 0.
Definition tw_double (r s : nat) : Z := 2 * tw_identity r s.
Definition tw_rank_one (r s : nat) : Z := tw_identity r s + (if andb (Nat.eqb r 15) (Nat.eqb s 15) then 1 else 0).
Definition tw_cross (r s : nat) : Z :=
  5 * tw_identity r s + (if orb (andb (Nat.eqb r 1) (Nat.eqb s 9)) (andb (Nat.eqb r 9) (Nat.eqb s 1)) then 1 else 0).

Definition twisted_left (q : nat -> nat -> Z) (c : Z) (i : nat) : mat :=
  map (fun row => map (fun j =>
    let t := Nat.lxor i j in
    let sym := (sgn i j + sgn j i) / 2 in
    let anti := (sgn i j - sgn j i) / 2 in
    if Nat.eqb t 0 then (if Nat.eqb row 0 then c * (sym + anti) else 0)
    else (if Nat.eqb row t then c * sym else 0) +
         (if Nat.eqb row 0 then 0 else anti * q (row - 1)%nat (t - 1)%nat)) (idx 32)) (idx 32).

(** 16 c B for B = P L^Q_(e_i) P, from p4 = 4 P. *)
Definition compressed (p4 : mat) (q : nat -> nat -> Z) (c : Z) (i : nat) : mat :=
  mul (mul p4 (twisted_left q c i) 32) p4 32.

Local Open Scope Q_scope.
Definition SV (p4 : mat) (q : nat -> nat -> Z) (c : Z) (i : nat) : Q * Q :=
  let b := compressed p4 q c i in
  let d := mul (transpose b 32) b 32 in
  let k := (16 * c)%Z in
  (inject_Z (trace d + trace (mul b b 32)) / inject_Z (k * k),
   inject_Z (trace (mul d d 32)) / inject_Z (16 * k ^ 4) - inject_Z (trace d ^ 2) / inject_Z (256 * k ^ 4)).
Definition compressed_J (p4 : mat) (q : nat -> nat -> Z) (c : Z) : Q :=
  let (s1, v1) := SV p4 q c 1 in let (s2, v2) := SV p4 q c 2 in s1 + v1 * v1 + (s2 + v2 * v2).

Definition unit_full (q : nat -> nat -> Z) (c : Z) (i : nat) : Q :=
  let l := twisted_left q c i in
  let gram := mul (transpose l 32) l 32 in
  let second := inject_Z (trace gram) / inject_Z (c * c) in
  let v := (inject_Z (trace (mul gram gram 32)) / inject_Z (c ^ 4) - 2) / 30 - ((second - 2) / 30) ^ 2 in
  second + inject_Z (trace (mul l l 32)) / inject_Z (c * c) + v * v.
Definition full_J (q : nat -> nat -> Z) (c : Z) : Q := unit_full q c 1 + unit_full q c 2.
Local Close Scope Q_scope.

"""


def render(data: dict[int, dict[str, Any]], values: dict[tuple[int, str], Fraction]) -> str:
    blocks = [PREAMBLE, "(** The full invariants of the four twists. *)\n"]
    for name, c, rocq in TWISTS:
        blocks.append(vm(f"(full_J tw_{rocq} {c} == {q_lit(values[0, name])})%Q", f"full_{rocq}"))
    for sign, s in SIGNS:
        item = data[sign]
        blocks.append(f"(** Sign {s}: the point, the kernel projector and its rank witness. *)\n")
        blocks.append(f"Definition {s}_x : list Z := {z_list(item['x'])}.\n")
        blocks.append(f"Definition {s}_L : mat := left_mult {s}_x.\n")
        blocks.append(f"Definition {s}_p4 : mat :=\n    {z_table(item['p4'])}.\n")
        blocks.append(f"Definition {s}_rows : list nat := {z_list(item['rows'])}%nat.\n")
        blocks.append(f"Definition {s}_cols : list nat := {z_list(item['cols'])}%nat.\n")
        blocks.append(f"Definition {s}_minor_inverse : mat :=\n    {z_table(item['g'])}.\n\n")
        blocks.append(vm(f"transpose {s}_p4 32 = {s}_p4", f"{s}_projector_symmetric"))
        blocks.append(vm(f"mul {s}_p4 {s}_p4 32 = scale 4 {s}_p4", f"{s}_projector_idempotent"))
        blocks.append(vm(f"trace {s}_p4 = 64", f"{s}_projector_trace"))
        blocks.append(vm(f"mul {s}_L {s}_p4 32 = zeros 32 32", f"{s}_projector_annihilated"))
        blocks.append(vm(f"col {s}_p4 16 = repeat 0 32", f"{s}_projector_kills_e16"))
        blocks.append(
            vm(
                f"mul (minor {s}_L {s}_rows {s}_cols) {s}_minor_inverse 16 = scale {item['d']} (eye 16)",
                f"{s}_rank_at_least_sixteen",
            )
        )
        for number, chart in enumerate(item["charts"], start=1):
            pivot = ", ".join(str(v) for v in chart["pivot"])
            blocks.append(f"(** Sign {s}, chart {number}: pivots {pivot}, frame scaled by {chart['scale']}. *)\n")
            blocks.append(f"Definition {s}_frame{number} : mat :=\n    {z_table(chart['frame'])}.\n")
            blocks.append(f"Definition {s}_gram_inverse{number} : mat :=\n    {z_table(chart['h'])}.\n\n")
            frame, inverse, e = f"{s}_frame{number}", f"{s}_gram_inverse{number}", chart["e"]
            blocks.append(vm(f"mul {s}_L {frame} 16 = zeros 32 16", f"{s}_chart{number}_annihilated"))
            blocks.append(
                vm(
                    f"mul (mul (transpose {frame} 16) {frame} 16) {inverse} 16 = scale {e} (eye 16)",
                    f"{s}_chart{number}_gram_inverse",
                )
            )
            blocks.append(
                vm(
                    f"scale 4 (mul (mul {frame} {inverse} 16) (transpose {frame} 16) 32) = scale {e} {s}_p4",
                    f"{s}_chart{number}_projector",
                )
            )
        blocks.append(f"(** Sign {s}: compression forgets the e_16 output. *)\n")
        for i in (1, 2):
            blocks.append(
                vm(f"compressed {s}_p4 tw_identity 1 {i} = compressed {s}_p4 tw_rank_one 1 {i}", f"{s}_blind_e{i}")
            )
        for name, c, rocq in TWISTS:
            blocks.append(
                vm(f"(compressed_J {s}_p4 tw_{rocq} {c} == {q_lit(values[sign, name])})%Q", f"{s}_compressed_{rocq}")
            )
        blocks.append(
            vm(f"(fst (SV {s}_p4 tw_cross 5 1) == {q_lit(values[sign, 'cross:S1'])})%Q", f"{s}_cross_visible")
        )
    return "".join(blocks).rstrip() + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument("--write", action="store_true", help="render rocq/quantum/A5KernelCompression.v")
    actions.add_argument("--check", action="store_true", help="require the tracked file to be the rendering")
    arguments = parser.parse_args()
    ports_agree()
    data = {sign: sign_data(sign) for sign, _ in SIGNS}
    values = values_agree(data)
    source = render(data, values)
    if arguments.write:
        ROCQ_FILE.write_text(source, encoding="utf-8")
    elif not ROCQ_FILE.is_file() or ROCQ_FILE.read_text(encoding="utf-8") != source:
        print("kernel_compression_certificate: the Rocq file differs from the rendering", file=sys.stderr)
        raise SystemExit(1)
    print(f"A5KernelCompression.v {'written' if arguments.write else 'fresh'}: 2 signs, 3 charts each, 4 twists")


if __name__ == "__main__":
    main()
