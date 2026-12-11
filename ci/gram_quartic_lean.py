"""Render the Lean modules of the level-five Gram quartic bound, trace (M_a ^ 2) <= 88 |a| ^ 4.

Usage:
    python3 -B ci/gram_quartic_lean.py --check | --write | --self-test

The modules are lean/GororobaMath/CayleyDickson/GramQuarticEntries{0,1,2,3}.lean, which evaluate each entry
gramEntry5 x i#5 j#5 of M_a = (L_a)^T L_a at level five as a quadratic form in the coordinates x, and
lean/GororobaMath/CayleyDickson/GramQuarticLevelFive.lean, which states the sum-of-squares certificate of
rocq/quantum/A5QuarticMaximum.v and proves 88 |x| ^ 4 - trace (M_a ^ 2) = 8 * certificate. Before it renders,
the script checks that identity by exact integer polynomial arithmetic and stops with status 1 if it fails.
--check compares the bytes of the rendering with the tracked modules (status 1 on a difference); --write
replaces them after confining every destination to lean/GororobaMath/CayleyDickson of this checkout;
--self-test requires the identity check, the byte comparison, the line wrapper and the write confinement to
refuse their known-bad inputs (status 1 if one accepts). Exit status 2 marks a usage error, a missing file or a
refused destination.
"""

import argparse
import contextlib
import os
import re
import stat
import sys
import tempfile
from collections import defaultdict
from functools import cache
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


def certificate(exterior_neg: bool = True) -> list[Expr]:
    """The summands of the certificate of rocq/quantum/A5QuarticMaximum.v in the coordinates x 0#5, ...,
    x 31#5, each a square, a sum of squares or a product of sums of squares. exterior_neg=False flips the
    signs of the first exterior sum in both the Lean text and the polynomial, a control for the self-test."""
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
        *exterior(a, c, b, d, exterior_neg),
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


@cache
def quartic_gap() -> tuple[tuple[tuple[int, ...], int], ...]:
    """88 |x| ^ 4 - trace (M ^ 2) as a sorted tuple of monomials and coefficients."""
    total: Poly = {}
    for i in range(DIM):
        for j in range(DIM):
            e = entry(i, j)
            total = padd(total, pmul(e, e))
    norm = padd(*[{(k, k): 1} for k in range(DIM)])
    return tuple(sorted(padd(pscale(pmul(norm, norm), 88), pscale(total, -1)).items()))


def identity_holds(pieces: list[Expr]) -> bool:
    """Whether 88 |x| ^ 4 - trace (M ^ 2) equals 8 times the sum of the pieces, exactly."""
    return not padd(dict(quartic_gap()), pscale(padd(*[e.poly for e in pieces]), -8))


HEADER = "/- SPDX-License-Identifier: Apache-2.0 -/\n"
GENERATED = "-- Generated by ci/gram_quartic_lean.py; edit the generator and run it with --write.\n"
EXPAND = (
    "simp only [gramEntry5, sum_bitVec_five, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, "
    "Nat.reduceAdd, Fin.sum_univ_zero]"
)


def part_of(i: int) -> int:
    """Rows i go to parts in round-robin pairs so each part holds a similar count of entries."""
    return min(i, DIM - 1 - i) % PARTS


def sign_terms(part: int) -> tuple[int, int]:
    """The closed sign terms Tower.sign 5 p q that the entries of one part expand to, counted as written in
    the expanded sums and as distinct argument pairs."""
    rows = [i for i in range(DIM) if part_of(i) == part]
    pairs = [((r ^ i, i), (r ^ j, j)) for i in rows for j in range(i, DIM) for r in range(DIM)]
    return 2 * len(pairs), len({p for pair in pairs for p in pair})


def render_entries(part: int) -> str:
    rows = [i for i in range(DIM) if part_of(i) == part]
    written, distinct = sign_terms(part)
    out = [HEADER, GENERATED, "module\n\npublic import GororobaMath.CayleyDickson.GramQuarticCoordinates\n\n"]
    out.append(f"""/-!
# Entries of the level-five Gram matrix, part {part}

Each theorem evaluates `gramEntry5 x i j`, the entry of `M_a = (L_a)ᵀ L_a` at level five in the coordinates \
`x`, for one pair `i ≤ j` with `i` in rows {", ".join(str(i) for i in rows)}: the sum over the 32 indices \
expands, `simp` with `decide := true` evaluates each closed sign `Tower.sign 5 p q`, and `ring` collects the \
quadratic form.

The part holds {sum(DIM - i for i in rows)} entries, whose expanded sums hold {written:,} closed sign terms \
over {distinct:,} distinct argument pairs. Measured on one x86-64 Linux host under Lean 4.35.0, each part \
builds in 25 to 26 s at a peak below 1 GB, and the kernel replay of part 0 takes 13 s.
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
# The level-five Gram quartic is at most 88 |a| ^ 4

For `a` at level five (`d = 32`), `M_a = (L_a)ᵀ L_a` satisfies `trace (M_a ^ 2) ≤ 88 |a| ^ 4`. The certificate \
vanishes at the unit `(e_1 - e_10 + e_18 + e_25) / 2`, where equality holds, so `88` is the maximum on the \
unit sphere. The proof is the sum-of-squares certificate of `rocq/quantum/A5QuarticMaximum.v`: the identity \
`88 |x| ^ 4 - trace (M_a ^ 2) = 8 * quarticCertificate x` holds as polynomials in the coordinates of `a`, and \
`quarticCertificate x` is a sum of squares and of products of sums of squares. The entries of `M_a` come from \
`GramQuarticEntries0` to `GramQuarticEntries3`; `ring` proves the identity over their quadratic forms.

Measured on one x86-64 Linux host under Lean 4.35.0, the module builds in 102 to 106 s at a peak of 6.9 GB, \
and its kernel replay takes 24 s at a peak of 2.2 GB.

## Main results

* `Tower.quartic_identity_five`: `88 |x| ^ 4 - ∑ i j, gramEntry5 x i j ^ 2 = 8 * quarticCertificate x` \
as polynomials in the coordinates `x`.
* `Tower.trace_gram_mul_gram_le_five`: `trace (M_a ^ 2) ≤ 88 * dot 5 a a ^ 2` for every `a` of the tower at \
level five.
* `Tower.exists_trace_gram_mul_gram_eq_five`: some unit attains `88`, so `88` is the maximum of `trace (M_a ^ \
2)` on the unit sphere at level five; the proof takes the unit `(e_1 - e_10 + e_18 + e_25) / 2`, whose \
coordinates `quarticWitness` lists.
-/

@[expose] public section

namespace CayleyDickson.Tower

{swaps}{piece_defs}/-- The certificate of `rocq/quantum/A5QuarticMaximum.v`: with `u, v, w, y` the imaginary \
parts of the four octonion blocks of `x`, `a = u + y`, `b = v - w`, `c = u - y`, `d = v + w`, it is a sum of \
squares and of products of sums of squares. -/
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

/-- `trace (M_a ^ 2) ≤ 88 |a| ^ 4` at level five. The Rocq partner is `RecursiveGram.recursive_bound` of \
`rocq/quantum/A5QuarticOperator.v`, on the recursive real tower at level five; `PathionGram.trace_square_le` of \
`rocq/quantum/A5QuarticMaximum.v` states the bound on coordinates. -/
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
  simp (config := {{ decide := true }}) only [quarticCertificate, quarticPiece0, quarticWitness, ↓reduceIte, \
one_div, add_zero, ne_eq, zero_pow, sub_self, zero_add, quarticPiece1, mul_zero, zero_mul, quarticPiece2, \
neg_add_cancel, quarticPiece3, quarticPiece4, quarticPiece5, quarticPiece6, quarticPiece7, quarticPiece8, \
quarticPiece9, quarticPiece10, quarticPiece11, quarticPiece12, quarticPiece13, quarticPiece14, quarticPiece15, \
quarticPiece16, quarticPiece17, quarticPiece18, quarticPiece19, quarticPiece20, quarticPiece21, \
quarticPiece22, inv_pow, even_two, Even.neg_pow, quarticPiece23, quarticPiece24, quarticPiece25, mul_neg, \
neg_zero, pow_eq_zero_iff]
  norm_num

theorem sum_quarticWitness : ∑ k, quarticWitness k * quarticWitness k = 1 := by
  simp (config := {{ decide := true }}) only [quarticWitness, sum_bitVec_five, Fin.sum_univ_succ, \
Fin.val_succ, Fin.sum_univ_zero]
  norm_num

/-- Some unit at level five attains the bound `88`; the proof takes `(e_1 - e_10 + e_18 + e_25) / 2`, \
whose coordinates `quarticWitness` lists. The Rocq partner is `RecursiveGram.recursive_unit_maximum` of \
`rocq/quantum/A5QuarticOperator.v`; `PathionGram.unit_witness_attains` of `rocq/quantum/A5QuarticMaximum.v` \
states the witness on coordinates. -/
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


ATOM_SPACE = re.compile(r"\bx (?=[0-9]+#5\b)")


def wrap_lean(text: str) -> str:
    """Breaks each line over WIDTH at spaces, keeping each atom `x n#5` whole: inside a comment the
    continuation keeps the line's indent, in code it adds four columns. The templates open a block comment
    at the start of a line and close it at the end of a line, never nest one, and keep every line comment
    within WIDTH; an over-width line that holds a line comment or opens a block comment past its start stops
    the script."""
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
        body = line.lstrip().removeprefix("/--")
        opens = line.count("/-") - (1 if line.lstrip().startswith("/-") else 0)
        if "--" in body or opens > 0:
            raise SystemExit(f"gram_quartic_lean: cannot wrap the line {line[:60]!r}...")
        indent = len(line) - len(line.lstrip())
        bullet = 2 if comment and line.lstrip().startswith("* ") else 0
        cont = " " * (indent + bullet if comment else indent + 4)
        words = ATOM_SPACE.sub("x" + ATOM, line.strip()).split(" ")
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
    if not identity_holds(cert):
        raise SystemExit("gram_quartic_lean: 88 |x| ^ 4 - trace (M ^ 2) differs from 8 * certificate")
    files = {MODULE_DIR / f"GramQuarticEntries{p}.lean": wrap_lean(render_entries(p)) for p in range(PARTS)}
    files[MODULE_DIR / "GramQuarticLevelFive.lean"] = wrap_lean(render_main(cert))
    return files


class Refused(Exception):
    """A destination the confinement rules refuse."""


def open_directory(root: Path, directory: Path) -> int:
    """A descriptor of the directory, reached from the checkout root one component at a time without following
    a symbolic link, so later operations through it stay inside the checked tree."""
    try:
        relative = directory.relative_to(root)
    except ValueError:
        raise Refused(f"{directory} lies outside the checkout") from None
    fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in relative.parts:
            try:
                child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            except OSError:
                raise Refused(f"{part} under {root.name} is no plain directory") from None
            os.close(fd)
            fd = child
    except BaseException:
        os.close(fd)
        raise
    return fd


def regular_mode(fd: int, name: str) -> int | None:
    """The permission bits of a regular single-link file in the directory, or None when it is absent."""
    try:
        st = os.stat(name, dir_fd=fd, follow_symlinks=False)
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(st.st_mode) or st.st_nlink > 1:
        raise Refused(f"{name} is no regular file with one link")
    return stat.S_IMODE(st.st_mode)


def write_all(files: dict[Path, str], directory: Path = MODULE_DIR, root: Path = ROOT, quiet: bool = False) -> int:
    """Stages every module in the directory, then moves each into place, all through one descriptor of the
    directory. A failure while staging leaves every destination as it was; a failure among the replacements
    leaves the earlier ones replaced, which --check then reports."""
    try:
        if any(path.parent != directory for path in files):
            raise Refused("a destination lies outside the module directory")
        fd = open_directory(root, directory)
        staged: list[tuple[str, str]] = []
        try:
            modes = {path.name: regular_mode(fd, path.name) for path in files}
            for path, text in files.items():
                name = f".gram_quartic_{os.getpid()}_{path.name}.tmp"
                mode = modes[path.name]
                out = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644, dir_fd=fd)
                staged.append((name, path.name))
                with os.fdopen(out, "wb") as handle:
                    handle.write(text.encode("utf-8"))
                    if mode is not None:
                        os.fchmod(handle.fileno(), mode)
            for name, target in staged:
                os.replace(name, target, src_dir_fd=fd, dst_dir_fd=fd)
            staged = []
        finally:
            for name, _ in staged:
                with contextlib.suppress(FileNotFoundError):
                    os.unlink(name, dir_fd=fd)
            os.close(fd)
    except Refused as error:
        if not quiet:
            print(f"gram_quartic_lean: {error}", file=sys.stderr)
        return 2
    return 0


def check_all(files: dict[Path, str], directory: Path = MODULE_DIR, root: Path = ROOT, quiet: bool = False) -> int:
    """0 when every module equals its rendering byte for byte, 1 on a difference, 2 on a missing or refused
    file; each file is read through one descriptor of the directory, never through a link."""
    status = 0
    try:
        fd = open_directory(root, directory)
        try:
            for path, text in files.items():
                if path.parent != directory or regular_mode(fd, path.name) is None:
                    raise Refused(f"{path.name} is missing")
                handle = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=fd)
                with os.fdopen(handle, "rb") as source:
                    if not matches(source.read(), text):
                        if not quiet:
                            print(f"gram_quartic_lean: {path.name} differs from the rendering", file=sys.stderr)
                        status = 1
        finally:
            os.close(fd)
    except Refused as error:
        if not quiet:
            print(f"gram_quartic_lean: {error}", file=sys.stderr)
        return 2
    return status


def matches(data: bytes, text: str) -> bool:
    return data == text.encode("utf-8")


def expect_exit(call) -> bool:
    """Whether the call stops the script with a nonzero status."""
    try:
        call()
    except SystemExit as stop:
        return stop.code not in (None, 0)
    return False


def self_test() -> int:
    """Each check accepts its control and refuses its known-bad inputs: the identity check (a summand doubled,
    a summand dropped, the first exterior sum with its signs flipped in text and polynomial alike), the module
    check on disk (one digit changed, CRLF line ends, a missing file, a linked directory, a hard-linked file), the
    line wrapper (an over-width line comment, a nested block comment) and the confined write (a linked
    destination, a hard-linked destination, a linked directory, a directory outside the checkout)."""
    failures = []
    pieces = certificate()
    if not identity_holds(pieces):
        failures.append("the identity check refused the certificate")
    doubled = [Expr(pieces[0].lean, pscale(pieces[0].poly, 2)), *pieces[1:]]
    for label, bad in (("doubled", doubled), ("dropped", pieces[1:]), ("sign-flipped", certificate(False))):
        if identity_holds(bad):
            failures.append(f"the identity check accepted the {label} certificate")
    atoms = " + ".join(f"x {k}#5 * x {k + 1}#5" for k in range(10, 30))
    wrapped = wrap_lean(f"    {atoms}")
    if any(len(line) > WIDTH or line.rstrip().endswith(" x") for line in wrapped.split("\n")):
        failures.append("the line wrapper split an atom or left a line over WIDTH")
    for label, text in (
        ("an over-width line comment", "-- " + "word " * 30),
        ("a nested block comment", "/-! open\n" + "word " * 20 + "/- nested " + "word " * 5 + "\n-/"),
    ):
        if not expect_exit(lambda text=text: wrap_lean(text)):
            failures.append(f"the line wrapper accepted {label}")
    text = wrap_lean(render_main(pieces))
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch) / "root"
        plain = root / "lean"
        plain.mkdir(parents=True)
        outside = Path(scratch) / "outside"
        outside.mkdir()
        (outside / "M.lean").write_bytes(b"sentinel")
        module = {plain / "M.lean": text}
        if write_all(module, plain, root) != 0 or check_all(module, plain, root) != 0:
            failures.append("the confined write or the module check refused a plain directory")
        if stat.S_IMODE((plain / "M.lean").stat().st_mode) & 0o044 != 0o044 & ~current_umask():
            failures.append("the confined write changed the permission bits of a new module")
        for label, data, expected in (
            ("one digit changed", text.replace("88", "89", 1).encode("utf-8"), 1),
            ("CRLF line ends", text.replace("\n", "\r\n").encode("utf-8"), 1),
        ):
            (plain / "M.lean").write_bytes(data)
            if check_all(module, plain, root, quiet=True) != expected:
                failures.append(f"the module check accepted {label}")
        (plain / "M.lean").unlink()
        if check_all(module, plain, root, quiet=True) != 2:
            failures.append("the module check accepted a missing file")
        linked_dir = root / "linked"
        linked_dir.symlink_to(outside)
        if check_all({linked_dir / "M.lean": "sentinel"}, linked_dir, root, quiet=True) != 2:
            failures.append("the module check followed a linked directory")
        (plain / "H.lean").write_bytes(b"h")
        os.link(plain / "H.lean", outside / "H.lean")
        if check_all({plain / "H.lean": "h"}, plain, root, quiet=True) != 2:
            failures.append("the module check accepted a hard-linked file")
        (plain / "B.lean").symlink_to(outside / "M.lean")
        for label, target, directory in (
            ("a linked destination", {plain / "B.lean": "b\n"}, plain),
            ("a hard-linked destination", {plain / "H.lean": "b\n"}, plain),
            ("a linked directory", {linked_dir / "M.lean": "b\n"}, linked_dir),
            ("a directory outside the checkout", {outside / "M.lean": "b\n"}, outside),
        ):
            if write_all(target, directory, root, quiet=True) == 0:
                failures.append(f"the confined write accepted {label}")
        if (outside / "M.lean").read_bytes() != b"sentinel" or (outside / "H.lean").read_bytes() != b"h":
            failures.append("a refused write changed its target")
    for failure in failures:
        print(f"gram_quartic_lean: {failure}", file=sys.stderr)
    if failures:
        return 1
    print("gram_quartic_lean: self-test passed")
    return 0


def current_umask() -> int:
    mask = os.umask(0)
    os.umask(mask)
    return mask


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
    return write_all(files) if args.write else check_all(files)


if __name__ == "__main__":
    sys.exit(main())
