"""Render the Lean modules of the level-five Gram quartic bound, trace (M_a ^ 2) <= 88 |a| ^ 4.

Usage:
    python3 -B ci/gram_quartic_lean.py --check | --write | --self-test

The modules are lean/GororobaMath/CayleyDickson/GramQuarticEntries{0,1,2,3}.lean, which evaluate each entry
gramEntry5 x i#5 j#5 of M_a = (L_a)^T L_a at level five as a quadratic form in the coordinates x, and
lean/GororobaMath/CayleyDickson/GramQuarticLevelFive.lean, which states the sum-of-squares certificate of
rocq/quantum/A5QuarticMaximum.v and proves 88 |x| ^ 4 - trace (M_a ^ 2) = 8 * certificate. Before it renders,
the script checks that identity by exact integer polynomial arithmetic and stops with status 1 if it fails.
--check compares the rendering with the tracked modules (status 1 on a difference); --write replaces them;
--self-test requires the identity check to refuse two perturbed certificates (status 1 if it accepts one).
Exit status 2 marks a usage error or a missing file.
"""

import argparse
import sys
from collections import defaultdict
from pathlib import Path

LEVEL = 5
DIM = 1 << LEVEL
PARTS = 4
ROOT = Path(__file__).resolve().parent.parent
MODULE_DIR = ROOT / "lean" / "GororobaMath" / "CayleyDickson"

Poly = dict[tuple[int, ...], int]


def sign(k: int, p: int, q: int) -> int:
    """The sign of e_p * e_q at level k: the recursion of Tower.negSign."""
    if k == 0:
        return 1
    half = 1 << (k - 1)
    if p < half:
        return sign(k - 1, p, q) if q < half else sign(k - 1, q - half, p)
    if q < half:
        return (1 if q == 0 else -1) * sign(k - 1, p - half, q)
    return -1 if q == half else sign(k - 1, q - half, p - half)


def padd(*ps: Poly) -> Poly:
    out: dict[tuple[int, ...], int] = defaultdict(int)
    for p in ps:
        for m, c in p.items():
            out[m] += c
    return {m: c for m, c in out.items() if c}


def pscale(p: Poly, k: int) -> Poly:
    return {m: c * k for m, c in p.items()} if k else {}


def pmul(p: Poly, q: Poly) -> Poly:
    out: dict[tuple[int, ...], int] = defaultdict(int)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            out[tuple(sorted(m1 + m2))] += c1 * c2
    return {m: c for m, c in out.items() if c}


class Expr:
    """An expression rendered to Lean beside its expanded polynomial."""

    def __init__(self, lean: str, poly: Poly) -> None:
        self.lean = lean
        self.poly = poly


def var(i: int) -> Expr:
    return Expr(f"x {i}#5", {(i,): 1})


def add(*es: Expr) -> Expr:
    return Expr("(" + " + ".join(e.lean for e in es) + ")", padd(*[e.poly for e in es]))


def sub(a: Expr, b: Expr) -> Expr:
    return Expr(f"({a.lean} - {b.lean})", padd(a.poly, pscale(b.poly, -1)))


def mul(a: Expr, b: Expr) -> Expr:
    return Expr(f"({a.lean} * {b.lean})", pmul(a.poly, b.poly))


def sq(a: Expr) -> Expr:
    return Expr(f"{a.lean} ^ 2", pmul(a.poly, a.poly))


def scale(c: int, a: Expr) -> Expr:
    return Expr(f"({c} * {a.lean})", pscale(a.poly, c))


def imag(offset: int) -> list[Expr]:
    return [var(offset + 1 + i) for i in range(7)]


def vadd(a: list[Expr], b: list[Expr]) -> list[Expr]:
    return [add(p, q) for p, q in zip(a, b, strict=True)]


def vsub(a: list[Expr], b: list[Expr]) -> list[Expr]:
    return [sub(p, q) for p, q in zip(a, b, strict=True)]


def vscale(s: Expr, a: list[Expr]) -> list[Expr]:
    return [mul(s, p) for p in a]


def norm2(a: list[Expr]) -> Expr:
    return add(*[sq(p) for p in a])


def dot(a: list[Expr], b: list[Expr]) -> Expr:
    return add(*[mul(p, q) for p, q in zip(a, b, strict=True)])


def wedge(a: list[Expr], b: list[Expr], i: int, j: int) -> Expr:
    return sub(mul(a[i], b[j]), mul(a[j], b[i]))


def quad_edges(a, b, c, d, idx: tuple[int, int, int, int], neg: bool) -> Expr:
    """The six squared Plücker sums of one quadruple of the Fano complement."""
    i, j, k, m = idx

    def term(p: int, q: int, r: int, s: int, flip: bool) -> Expr:
        u = wedge(a, b, p, q)
        v = wedge(c, d, r, s)
        return sq(add(u, v) if neg != flip else sub(u, v))

    return add(
        term(i, j, k, m, False),
        term(i, k, j, m, True),
        term(i, m, j, k, False),
        term(k, m, i, j, False),
        term(j, m, i, k, True),
        term(j, k, i, m, False),
    )


def exterior(a, b, c, d, neg: bool) -> list[Expr]:
    return [
        quad_edges(a, b, c, d, (0, 1, 3, 6), neg),
        quad_edges(a, b, c, d, (0, 1, 4, 5), not neg),
        quad_edges(a, b, c, d, (0, 2, 3, 5), not neg),
        quad_edges(a, b, c, d, (0, 2, 4, 6), not neg),
        quad_edges(a, b, c, d, (1, 2, 3, 4), neg),
        quad_edges(a, b, c, d, (1, 2, 5, 6), not neg),
        quad_edges(a, b, c, d, (3, 4, 5, 6), not neg),
    ]


def certificate() -> list[Expr]:
    """The summands of the certificate of rocq/quantum/A5QuarticMaximum.v in the coordinates x 0#5, ...,
    x 31#5, each a square, a sum of squares or a product of sums of squares."""
    u, v, w, y = imag(0), imag(8), imag(16), imag(24)
    a, b, c, d = vadd(u, y), vsub(v, w), vsub(u, y), vadd(v, w)
    p = add(norm2(a), norm2(b))
    q = add(norm2(c), norm2(d))
    xs = add(norm2(u), norm2(v), norm2(w), norm2(y))
    s = add(sq(var(8)), sq(var(24)))
    r = add(sq(var(0)), sq(var(16)))
    return [
        sq(sub(norm2(a), norm2(b))),
        scale(4, sq(dot(a, b))),
        sq(sub(norm2(c), norm2(d))),
        scale(4, sq(dot(c, d))),
        sq(add(dot(a, c), dot(b, d))),
        sq(sub(dot(a, d), dot(b, c))),
        scale(2, mul(p, q)),
        *exterior(a, c, b, d, True),
        *exterior(a, d, b, c, False),
        scale(2, add(sq(dot(a, c)), sq(dot(a, d)), sq(dot(b, c)), sq(dot(b, d)))),
        scale(2, mul(s, xs)),
        scale(7, mul(s, s)),
        scale(7, mul(r, add(scale(2, add(xs, s)), r))),
        scale(
            12,
            add(norm2(vadd(vscale(var(8), u), vscale(var(24), w))), norm2(vadd(vscale(var(24), y), vscale(var(8), v)))),
        ),
    ]


def entry(i: int, j: int) -> Poly:
    """gramEntry5 x i j = sum over r of sign(r ^ i, i) x_(r ^ i) sign(r ^ j, j) x_(r ^ j)."""
    return padd(*[{tuple(sorted((r ^ i, r ^ j))): sign(LEVEL, r ^ i, i) * sign(LEVEL, r ^ j, j)} for r in range(DIM)])


def render_poly(p: Poly) -> str:
    if not p:
        return "0"
    terms = []
    for m, c in sorted(p.items()):
        mono = " * ".join(f"x {k}#5" for k in m)
        terms.append(f"{mono}" if c == 1 else f"{c} * {mono}")
    return " + ".join(terms)


def verify(pieces: list[Expr]) -> None:
    total: Poly = {}
    for i in range(DIM):
        for j in range(DIM):
            e = entry(i, j)
            total = padd(total, pmul(e, e))
    norm = padd(*[{(k, k): 1} for k in range(DIM)])
    lhs = padd(pscale(pmul(norm, norm), 88), pscale(total, -1))
    if padd(lhs, pscale(padd(*[e.poly for e in pieces]), -8)):
        raise SystemExit("gram_quartic_lean: 88 |x| ^ 4 - trace (M ^ 2) differs from 8 * certificate")


HEADER = "/- SPDX-License-Identifier: Apache-2.0 -/\n"
GENERATED = "-- Generated by ci/gram_quartic_lean.py; edit the generator and run it with --write.\n"
EXPAND = (
    "simp only [gramEntry5, sum_bitVec_five, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, "
    "Nat.reduceAdd,\n    Fin.sum_univ_zero]"
)


def part_of(i: int) -> int:
    """Rows i go to parts in round-robin pairs so each part holds a similar count of entries."""
    return min(i, DIM - 1 - i) % PARTS


def render_entries(part: int) -> str:
    rows = [i for i in range(DIM) if part_of(i) == part]
    out = [HEADER, GENERATED, "module\n\npublic import GororobaMath.CayleyDickson.GramQuarticCoordinates\n\n"]
    out.append(f"""/-!
# Entries of the level-five Gram matrix, part {part}

Each theorem evaluates `gramEntry5 x i j`, the entry of `M_a = (L_a)ᵀ L_a` at level five in the
coordinates `x`, for one pair `i ≤ j` with `i` in rows {", ".join(str(i) for i in rows)}: the sum over
the 32 indices expands, `decide` evaluates each closed sign `Tower.sign 5 p q`, and `ring` collects the
quadratic form. The part holds {sum(DIM - i for i in rows)} entries.
-/

@[expose] public section

namespace CayleyDickson.Tower

""")
    for i in rows:
        for j in range(i, DIM):
            e = entry(i, j)
            neg = any(sign(LEVEL, r ^ i, i) < 0 or sign(LEVEL, r ^ j, j) < 0 for r in range(DIM))
            casts = "Int.cast_neg, Int.cast_one" if neg else "Int.cast_one"
            out.append(f"""theorem gramEntry5_{i}_{j} (x : BitVec 5 → ℝ) :
    gramEntry5 x {i}#5 {j}#5 = {render_poly(e)} := by
  {EXPAND}
  simp (config := {{ decide := true }}) only [sign, ↓reduceIte, {casts}, BitVec.reduceXOr]
  ring

""")
    out.append("end CayleyDickson.Tower\n")
    return "".join(out)


def render_main(pieces: list[Expr]) -> str:
    out = [HEADER, GENERATED, "module\n\n"]
    out += [f"public import GororobaMath.CayleyDickson.GramQuarticEntries{p}\n" for p in range(PARTS)]
    names = []
    for i in range(DIM):
        for j in range(DIM):
            names.append(f"gramEntry5_{i}_{j}" if i <= j else f"gramEntry5_{j}_{i}_swap")
    swaps = "".join(
        f"theorem gramEntry5_{j}_{i}_swap (x : BitVec 5 → ℝ) : gramEntry5 x {i}#5 {j}#5 = "
        f"{render_poly(entry(j, i))} := by\n  rw [gramEntry5_comm]; exact gramEntry5_{j}_{i} x\n\n"
        for i in range(DIM)
        for j in range(i)
    )
    rewrite = ", ".join(names)
    count = len(pieces)
    piece_defs = "".join(
        f"/-- Summand {n} of `quarticCertificate`. -/\ndef quarticPiece{n} (x : BitVec 5 → ℝ) : ℝ :=\n  {e.lean}\n\n"
        f"theorem quarticPiece{n}_nonneg (x : BitVec 5 → ℝ) : 0 ≤ quarticPiece{n} x := by\n"
        f"  unfold quarticPiece{n}\n  positivity\n\n"
        for n, e in enumerate(pieces)
    )
    cert_sum = " + ".join(f"quarticPiece{n} x" for n in range(count))
    nonneg_list = ", ".join(f"quarticPiece{n}_nonneg x" for n in range(count))
    unfold_list = " ".join(f"quarticPiece{n}" for n in range(count))
    out.append(f"""
/-!
# The level-five Gram quartic is at most 88

For `a` at level five (`d = 32`), `M_a = (L_a)ᵀ L_a` satisfies `trace (M_a ^ 2) ≤ 88 |a| ^ 4`, with
equality at `(e_1 - e_10 + e_18 + e_25) / 2`, where the certificate vanishes. The proof
is the sum-of-squares certificate of `rocq/quantum/A5QuarticMaximum.v`: the identity
`88 |x| ^ 4 - trace (M_a ^ 2) = 8 * quarticCertificate x` holds as polynomials in the coordinates of `a`,
and `quarticCertificate x` is a sum of squares and of products of sums of squares. The entries of `M_a`
come from `GramQuarticEntries0` to `GramQuarticEntries3`; `ring` proves the identity over their
quadratic forms.

## Main results

* `Tower.quartic_identity_five`: `88 |x| ^ 4 - ∑ i j, gramEntry5 x i j ^ 2 = 8 * quarticCertificate x`.
* `Tower.trace_gram_mul_gram_le_five`: `trace (M_a ^ 2) ≤ 88 * dot 5 a a ^ 2` for every `a` at level five.
* `Tower.exists_trace_gram_mul_gram_eq_five`: the unit `(e_1 - e_10 + e_18 + e_25) / 2` attains `88`, so
  `88` is the maximum of `trace (M_a ^ 2)` on the unit sphere at level five.
-/

@[expose] public section

namespace CayleyDickson.Tower

{swaps}{piece_defs}/-- The certificate of `rocq/quantum/A5QuarticMaximum.v`: with `u, v, w, y` the imaginary
parts of the four octonion blocks of `x`, `a = u + y`, `b = v - w`, `c = u - y`, `d = v + w`, it is a sum of squares and
of products of sums of squares. -/
def quarticCertificate (x : BitVec 5 → ℝ) : ℝ :=
  {cert_sum}

theorem quarticCertificate_nonneg (x : BitVec 5 → ℝ) : 0 ≤ quarticCertificate x := by
  unfold quarticCertificate
  linarith [{nonneg_list}]

set_option maxHeartbeats 800000 in
-- `ring` over the 1024 squared entries and the 26 summands uses 508657 heartbeats (Lean 4.35.0,
-- x86-64 Linux); the default limit of 200000 stops it
theorem quartic_identity_five (x : BitVec 5 → ℝ) :
    88 * (∑ k, x k * x k) ^ 2 - ∑ i, ∑ j, gramEntry5 x i j ^ 2 = 8 * quarticCertificate x := by
  simp only [sum_bitVec_five, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Fin.sum_univ_zero]
  simp only [{rewrite}]
  unfold quarticCertificate {unfold_list}
  ring

/-- `trace (M_a ^ 2) ≤ 88 |a| ^ 4` at level five. -/
theorem trace_gram_mul_gram_le_five (a : Tower ℝ 5) :
    (gram a * gram a).trace ≤ 88 * dot 5 a a ^ 2 := by
  have h := quartic_identity_five fun r => (basis ℝ 5).repr a r
  have hc := quarticCertificate_nonneg fun r => (basis ℝ 5).repr a r
  rw [trace_gram_mul_gram_five, dot_eq_sum_repr]
  linarith

/-- The coordinates of the witness `(e_1 - e_10 + e_18 + e_25) / 2`. -/
noncomputable def quarticWitness (r : BitVec 5) : ℝ :=
  if r = 1#5 then 1 / 2 else if r = 10#5 then -(1 / 2) else if r = 18#5 then 1 / 2
  else if r = 25#5 then 1 / 2 else 0

theorem quarticCertificate_witness : quarticCertificate quarticWitness = 0 := by
  simp (config := {{ decide := true }}) only [quarticCertificate, quarticPiece0, quarticWitness, ↓reduceIte,
    one_div, add_zero, ne_eq, zero_pow, sub_self, zero_add, quarticPiece1, mul_zero, zero_mul, quarticPiece2,
    neg_add_cancel, quarticPiece3, quarticPiece4, quarticPiece5, quarticPiece6, quarticPiece7, quarticPiece8,
    quarticPiece9, quarticPiece10, quarticPiece11, quarticPiece12, quarticPiece13, quarticPiece14, quarticPiece15,
    quarticPiece16, quarticPiece17, quarticPiece18, quarticPiece19, quarticPiece20, quarticPiece21, quarticPiece22,
    inv_pow, even_two, Even.neg_pow, quarticPiece23, quarticPiece24, quarticPiece25, mul_neg, neg_zero, pow_eq_zero_iff]
  norm_num

theorem sum_quarticWitness : ∑ k, quarticWitness k * quarticWitness k = 1 := by
  simp (config := {{ decide := true }}) only [quarticWitness, sum_bitVec_five, Fin.sum_univ_succ, Fin.val_succ,
    Fin.sum_univ_zero]
  norm_num

/-- The bound `88` is attained at level five, by the unit `(e_1 - e_10 + e_18 + e_25) / 2`. -/
theorem exists_trace_gram_mul_gram_eq_five :
    ∃ a : Tower ℝ 5, dot 5 a a = 1 ∧ (gram a * gram a).trace = 88 := by
  refine ⟨(basis ℝ 5).equivFun.symm quarticWitness, ?_, ?_⟩
  · rw [dot_eq_sum_repr]
    simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using sum_quarticWitness
  · have h := quartic_identity_five quarticWitness
    rw [quarticCertificate_witness, sum_quarticWitness] at h
    rw [trace_gram_mul_gram_five]
    simp only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    linarith

end CayleyDickson.Tower
""")
    return "".join(out)


WIDTH = 100
ATOM = chr(0xA0)


def wrap_lean(text: str) -> str:
    """Breaks each line over WIDTH at spaces, keeping each atom `x n#5` whole: inside a comment the
    continuation keeps the line's indent, in code it adds four columns."""
    out = []
    in_comment = False
    for line in text.split("\n"):
        if line.lstrip().startswith("/-"):
            in_comment = True
        comment = in_comment
        if line.rstrip().endswith("-/"):
            in_comment = False
        if len(line) <= WIDTH:
            out.append(line)
            continue
        indent = len(line) - len(line.lstrip())
        cont = " " * (indent if comment else indent + 4)
        words = line.strip().replace("x ", "x" + ATOM).split(" ")
        current = " " * indent + words[0]
        for word in words[1:]:
            if len(current) + 1 + len(word) > WIDTH:
                out.append(current.replace(ATOM, " "))
                current = cont + word
            else:
                current += " " + word
        out.append(current.replace(ATOM, " "))
    return "\n".join(out)


def rendering() -> dict[Path, str]:
    cert = certificate()
    verify(cert)
    files = {MODULE_DIR / f"GramQuarticEntries{p}.lean": wrap_lean(render_entries(p)) for p in range(PARTS)}
    files[MODULE_DIR / "GramQuarticLevelFive.lean"] = wrap_lean(render_main(cert))
    return files


def self_test() -> int:
    """The identity check refuses a certificate with one summand doubled and one with a summand
    dropped; the unperturbed certificate passes first, as the control."""
    pieces = certificate()
    verify(pieces)
    doubled = [Expr(pieces[0].lean, pscale(pieces[0].poly, 2)), *pieces[1:]]
    for bad in (doubled, pieces[1:]):
        try:
            verify(bad)
        except SystemExit:
            continue
        print("gram_quartic_lean: the identity check accepted a perturbed certificate", file=sys.stderr)
        return 1
    print("gram_quartic_lean: self-test passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="compare the rendering with the tracked modules")
    mode.add_argument("--write", action="store_true", help="replace the tracked modules with the rendering")
    mode.add_argument("--self-test", action="store_true", help="check that a perturbed certificate is refused")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    files = rendering()
    if args.write:
        for path, text in files.items():
            path.write_text(text, encoding="utf-8")
        return 0
    status = 0
    for path, text in files.items():
        if not path.is_file():
            print(f"gram_quartic_lean: {path.relative_to(ROOT)} is missing", file=sys.stderr)
            return 2
        if path.read_text(encoding="utf-8") != text:
            print(f"gram_quartic_lean: {path.relative_to(ROOT)} differs from the rendering", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
