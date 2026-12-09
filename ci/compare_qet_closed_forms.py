"""Cases for ci/compare_qet_closed_forms.sh: the Lean two-qubit QET closed forms against the Python reference.

Usage:

    "$PYTHON" -I -B ci/compare_qet_closed_forms.py cases QUANTUM LEAN_FILE LEAN_MUTANT_FILE

`cases` loads scripts/qet_two_qubit_reference.py from the gororoba-quantum checkout QUANTUM and
evaluates `protocol` and `hamiltonians` there at fixed rational couplings (h, k): the reference's
COUPLINGS with h = 1 and the points of EXTRA_POINTS, three of them Pythagorean and four with a
negative h or k. It compares `injected h k` with `protocol(h, k)["injected"]`, `bobDrop h k` with
its `"extracted"`, `noisyDrop h k q` with `protocol(h, k, flip=q)["extracted"]` at each q of
FLIPS, every entry of `hamiltonian h k` with the total Hamiltonian of `hamiltonians(h, k)` and
every entry of `bobHamiltonian h k` with Bob's local Hamiltonian, its second matrix, which fixes
the order of the basis vectors |01> and |10>.

Each Lean value is enclosed in [lo, hi] by rational bounds on its square roots (the integer square
root of the radicand scaled by 10^(2 DIGITS), and its successor, over 10^DIGITS) through a lemma of
the prelude that restates the Lean definition. The script decides with exact rationals, for the
reference value v (the exact value of the float), which of two statements the enclosure proves:
`|x - v| < TOLERANCE` when v - TOLERANCE < lo and hi < v + TOLERANCE, or its negation when
hi + TOLERANCE <= v or v + TOLERANCE <= lo, and writes that statement with a proof by norm_num on
the same bounds. A value in neither case lies within 10^-DIGITS of the tolerance boundary and is
reported without a statement. Where a value is rational the file also states it exactly
(`injected` and every matrix entry at the Pythagorean points, every off-diagonal entry, and
`noisyDrop h k (1/2) = 0`), and the reference must lie within TOLERANCE of it.

The mutant file holds the prelude and one statement: the negation of the comparison of
`bobDrop` at the first point with the reference value shifted by MUTATION, which is larger than
TOLERANCE. It must compile, so the comparison provably rejects the shifted value.

Exit status: 0 both files written and every value agrees; 1 both files written and a reference
value lies outside the tolerance (its negated statement is in the Lean file), lies at the boundary,
or differs from an exact value, or the shifted value is not rejected; 2 the reference cannot be
loaded or raises (its own internal checks raise RuntimeError), returns a non-real or non-finite
value, or this script fails.
"""

import importlib.util
import math
import sys
from collections.abc import Callable
from decimal import Context, Decimal
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import Any

REFERENCE = "scripts/qet_two_qubit_reference.py"
EXTRA_POINTS = (
    (Fraction(3), Fraction(4)),
    (Fraction(12), Fraction(5)),
    (Fraction(2), Fraction(1, 3)),
    (Fraction(1, 2), Fraction(3, 2)),
    (Fraction(-1), Fraction(1, 2)),
    (Fraction(2), Fraction(-3, 4)),
    (Fraction(-3), Fraction(-4)),
    (Fraction(-1, 2), Fraction(-2)),
)
FLIPS = (Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))
TOLERANCE = "1 / 10 ^ 9"
TOLERANCE_VALUE = Fraction(1, 10**9)
MUTATION = Decimal("0.000001")
DIGITS = 20
EXACT = Context(prec=200)
NUMS4 = "(by norm_num) (by norm_num) (by norm_num) (by norm_num)"
SIDE = "(by norm_num [hamA, hamB, bobA, bobB])"

# Entry (i, j) of each matrix is a h + b k + c X, with (a, b, c) from the table (default zero) and
# X = coupR h k for hamiltonian, X = (h^2 + 2 k^2) / coupR h k for bobHamiltonian.
HAM = {
    (0, 0): (-2, 0, 2),
    (1, 1): (0, 0, 2),
    (2, 2): (0, 0, 2),
    (3, 3): (2, 0, 2),
    (0, 3): (0, 2, 0),
    (3, 0): (0, 2, 0),
    (1, 2): (0, 2, 0),
    (2, 1): (0, 2, 0),
}
BOB = {
    (0, 0): (-1, 0, 1),
    (1, 1): (1, 0, 1),
    (2, 2): (-1, 0, 1),
    (3, 3): (1, 0, 1),
    (0, 3): (0, 2, 0),
    (3, 0): (0, 2, 0),
    (1, 2): (0, 2, 0),
    (2, 1): (0, 2, 0),
}


PRELUDE = r"""import GororobaMath.QuantumEnergy.TwoQubitTeleportation

open QuantumEnergy

namespace QetCompare

theorem sqrt_between {a lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo ^ 2 ≤ a) (h2 : a ≤ hi ^ 2) (h3 : 0 ≤ hi) :
    lo ≤ Real.sqrt a ∧ Real.sqrt a ≤ hi :=
  ⟨(Real.sqrt_sq h0).symm.le.trans (Real.sqrt_le_sqrt h1),
    (Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq h3).le⟩

theorem coupR_between {h k lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo ^ 2 ≤ h ^ 2 + k ^ 2)
    (h2 : h ^ 2 + k ^ 2 ≤ hi ^ 2) (h3 : 0 ≤ hi) : lo ≤ coupR h k ∧ coupR h k ≤ hi :=
  sqrt_between h0 h1 h2 h3

theorem div_between {c r lo hi : ℝ} (hc : 0 ≤ c) (hlo : 0 < lo) (h1 : lo ≤ r) (h2 : r ≤ hi) :
    c / hi ≤ c / r ∧ c / r ≤ c / lo :=
  ⟨div_le_div_of_nonneg_left hc (hlo.trans_le h1) h2, div_le_div_of_nonneg_left hc hlo h1⟩

/-- A value enclosed in `[lo, hi]` lies within `ε` of `v` when the enclosure does. -/
theorem close_of_between {x lo hi v ε : ℝ} (hx : lo ≤ x ∧ x ≤ hi) (h3 : v - ε < lo)
    (h4 : hi < v + ε) : |x - v| < ε :=
  abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- A value enclosed in `[lo, hi]` lies at least `ε` from `v` when the enclosure does. -/
theorem far_of_between {x lo hi v ε : ℝ} (hx : lo ≤ x ∧ x ≤ hi) (h : hi + ε ≤ v ∨ v + ε ≤ lo) :
    ¬|x - v| < ε := by
  intro hc
  obtain ⟨c1, c2⟩ := abs_sub_lt_iff.1 hc
  rcases h with h | h <;> linarith [hx.1, hx.2]

theorem coupR_of_sq {h k c : ℝ} (hc : 0 ≤ c) (e : h ^ 2 + k ^ 2 = c ^ 2) : coupR h k = c := by
  unfold coupR
  rw [e, Real.sqrt_sq hc]

theorem injected_between {h k rlo rhi : ℝ} (r0 : 0 < rlo) (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2)
    (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) :
    h ^ 2 / rhi ≤ injected h k ∧ injected h k ≤ h ^ 2 / rlo := by
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  exact div_between (sq_nonneg h) r0 l u

theorem bobDrop_between {h k rlo rhi slo shi : ℝ} (r0 : 0 < rlo) (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2)
    (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (s0 : 0 ≤ slo)
    (s1 : slo ^ 2 ≤ h ^ 2 + 4 * k ^ 2) (s2 : h ^ 2 + 4 * k ^ 2 ≤ shi ^ 2) (s3 : 0 ≤ shi) :
    slo - (h ^ 2 + 2 * k ^ 2) / rlo ≤ bobDrop h k ∧
      bobDrop h k ≤ shi - (h ^ 2 + 2 * k ^ 2) / rhi := by
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  obtain ⟨d1, d2⟩ := div_between (by positivity : (0 : ℝ) ≤ h ^ 2 + 2 * k ^ 2) r0 l u
  obtain ⟨t1, t2⟩ := sqrt_between s0 s1 s2 s3
  unfold bobDrop
  constructor <;> linarith

theorem noisyDrop_between {h k q rlo rhi slo shi : ℝ} (r0 : 0 < rlo)
    (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2) (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (s0 : 0 ≤ slo)
    (s1 : slo ^ 2 ≤ ((h ^ 2 + 2 * k ^ 2) ^ 2 + (1 - 2 * q) ^ 2 * (h * k) ^ 2) / (h ^ 2 + k ^ 2))
    (s2 : ((h ^ 2 + 2 * k ^ 2) ^ 2 + (1 - 2 * q) ^ 2 * (h * k) ^ 2) / (h ^ 2 + k ^ 2) ≤ shi ^ 2)
    (s3 : 0 ≤ shi) :
    slo - (h ^ 2 + 2 * k ^ 2) / rlo ≤ noisyDrop h k q ∧
      noisyDrop h k q ≤ shi - (h ^ 2 + 2 * k ^ 2) / rhi := by
  have e : ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * q) ^ 2 * (h * k / coupR h k) ^ 2 =
      ((h ^ 2 + 2 * k ^ 2) ^ 2 + (1 - 2 * q) ^ 2 * (h * k) ^ 2) / (h ^ 2 + k ^ 2) := by
    rw [div_pow, div_pow, coupR_sq]
    ring
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  obtain ⟨d1, d2⟩ := div_between (by positivity : (0 : ℝ) ≤ h ^ 2 + 2 * k ^ 2) r0 l u
  obtain ⟨t1, t2⟩ := sqrt_between s0 s1 s2 s3
  unfold noisyDrop
  rw [e]
  constructor <;> linarith

/-- The entry of `hamiltonian h k` at `(i, j)` as `hamA h k i j + hamB i j * coupR h k`. -/
noncomputable def hamA (h k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * h, 0, 0, 2 * k;
    0, 0, 2 * k, 0;
    0, 2 * k, 0, 0;
    2 * k, 0, 0, 2 * h]

/-- The coefficient of `coupR h k` in each entry of `hamiltonian h k`. -/
def hamB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 0, 0;
    0, 2, 0, 0;
    0, 0, 2, 0;
    0, 0, 0, 2]

theorem ham_affine (h k : ℝ) (i j : Fin 4) :
    hamiltonian h k i j = hamA h k i j + hamB i j * coupR h k := by
  rw [hamiltonian, hamConst_eq h k]
  fin_cases i <;> fin_cases j <;> simp [hamA, hamB]

theorem ham_between {h k rlo rhi : ℝ} (i j : Fin 4) (r0 : 0 ≤ rlo) (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2)
    (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (hb : 0 ≤ hamB i j) :
    hamA h k i j + hamB i j * rlo ≤ hamiltonian h k i j ∧
      hamiltonian h k i j ≤ hamA h k i j + hamB i j * rhi := by
  obtain ⟨l, u⟩ := coupR_between r0 r1 r2 r3
  rw [ham_affine h k i j]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left l hb], by linarith [mul_le_mul_of_nonneg_left u hb]⟩

/-- The entry of `bobHamiltonian h k` at `(i, j)` as
`bobA h k i j + bobB i j * ((h^2 + 2 k^2) / coupR h k)`. -/
noncomputable def bobA (h k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-h, 0, 0, 2 * k;
    0, h, 2 * k, 0;
    0, 2 * k, -h, 0;
    2 * k, 0, 0, h]

/-- The coefficient of `(h^2 + 2 k^2) / coupR h k` in each entry of `bobHamiltonian h k`. -/
def bobB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1]

theorem bob_affine (h k : ℝ) (i j : Fin 4) :
    bobHamiltonian h k i j = bobA h k i j + bobB i j * ((h ^ 2 + 2 * k ^ 2) / coupR h k) := by
  rw [bobHamiltonian]
  fin_cases i <;> fin_cases j <;> simp [bobA, bobB]

theorem bob_between {h k rlo rhi : ℝ} (i j : Fin 4) (r0 : 0 < rlo) (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2)
    (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (hb : 0 ≤ bobB i j) :
    bobA h k i j + bobB i j * ((h ^ 2 + 2 * k ^ 2) / rhi) ≤ bobHamiltonian h k i j ∧
      bobHamiltonian h k i j ≤ bobA h k i j + bobB i j * ((h ^ 2 + 2 * k ^ 2) / rlo) := by
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  obtain ⟨d1, d2⟩ := div_between (by positivity : (0 : ℝ) ≤ h ^ 2 + 2 * k ^ 2) r0 l u
  rw [bob_affine h k i j]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left d1 hb], by linarith [mul_le_mul_of_nonneg_left d2 hb]⟩

end QetCompare

open QetCompare
"""


class UnreadableReference(Exception):
    """The reference cannot be loaded, raised, or returned a value this comparison cannot read."""


def call(name: str, function: Callable[..., Any], *args: Any, **kwargs: Any) -> Any:
    """Run one call into the reference; every exception it raises is an unreadable reference."""
    try:
        return function(*args, **kwargs)
    except Exception as error:
        raise UnreadableReference(f"{name} raised {error!r}") from error


def load(quantum: Path) -> ModuleType:
    path = quantum / REFERENCE
    spec = importlib.util.spec_from_file_location("qet_two_qubit_reference", path)
    if spec is None or spec.loader is None:
        raise UnreadableReference(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    call(f"loading {path}", spec.loader.exec_module, module)
    return module


def lean_rat(value: Fraction) -> str:
    """A Lean real literal for an exact rational."""
    if value.denominator == 1:
        return f"({value.numerator} : ℝ)"
    return f"({value.numerator} / {value.denominator} : ℝ)"


def reference_value(name: str, value: Any) -> Decimal:
    """The exact decimal expansion of a float the reference returned."""
    if not isinstance(value, float) or not math.isfinite(value):
        raise UnreadableReference(f"{name}: the reference returned {value!r}, not a finite float")
    return Decimal(value)


def lean_decimal(value: Decimal) -> str:
    return f"({format(value, 'f')} : ℝ)"


def sqrt_bounds(radicand: Fraction) -> tuple[Fraction, Fraction]:
    """Rational lo, hi with 0 <= lo, lo^2 <= radicand <= hi^2 and hi - lo = 10^-DIGITS."""
    scaled = radicand.numerator * 10 ** (2 * DIGITS) // radicand.denominator
    root = math.isqrt(scaled)
    return Fraction(root, 10**DIGITS), Fraction(root + 1, 10**DIGITS)


def lean_bound(value: Fraction) -> str:
    return f"({value.numerator * 10**DIGITS // value.denominator} / 10 ^ {DIGITS} : ℝ)"


def exact_sqrt(value: Fraction) -> Fraction | None:
    num, den = math.isqrt(value.numerator), math.isqrt(value.denominator)
    if num * num == value.numerator and den * den == value.denominator:
        return Fraction(num, den)
    return None


class Writer:
    """Collects the Lean statements and the disagreements of one comparison."""

    def __init__(self) -> None:
        self.lines = [PRELUDE]
        self.mismatches: list[str] = []

    def compare(self, label: str, term: str, bounds: str, lo: Fraction, hi: Fraction, value: Decimal) -> str | None:
        """The statement the enclosure [lo, hi] of term proves about the reference value."""
        v, eps, lit = Fraction(value), TOLERANCE_VALUE, lean_decimal(value)
        if v - eps < lo and hi < v + eps:
            return f"example : |{term} - {lit}| < {TOLERANCE} :=\n  close_of_between {bounds}\n    {SIDE} {SIDE}"
        if hi + eps <= v:
            side = "Or.inl"
        elif v + eps <= lo:
            side = "Or.inr"
        else:
            self.mismatches.append(f"{label}: the reference value {value} lies at the tolerance boundary")
            return None
        self.mismatches.append(f"{label}: the reference value {value} lies outside the tolerance")
        return f"example : ¬|{term} - {lit}| < {TOLERANCE} :=\n  far_of_between {bounds}\n    ({side} {SIDE})"

    def add(self, label: str, term: str, bounds: str, lo: Fraction, hi: Fraction, value: Decimal) -> None:
        statement = self.compare(label, term, bounds, lo, hi, value)
        if statement is not None:
            self.lines.append(statement)

    def require_exact(self, label: str, value: Decimal, exact: Fraction) -> None:
        if abs(Fraction(value) - exact) >= TOLERANCE_VALUE:
            self.mismatches.append(f"{label}: the reference gives {value}, the exact value is {exact}")


def rows(module: ModuleType) -> list[tuple[Fraction, Fraction]]:
    couplings = getattr(module, "COUPLINGS", None)
    if not isinstance(couplings, tuple) or not couplings:
        raise UnreadableReference(f"COUPLINGS is {couplings!r}, not a nonempty tuple")
    return [(Fraction(1), Fraction(str(c))) for c in couplings] + list(EXTRA_POINTS)


def matrix_entry(name: str, matrix: Any, i: int, j: int) -> Decimal:
    try:
        entry = complex(matrix[i, j])
    except Exception as error:
        raise UnreadableReference(f"{name} entry ({i}, {j}) is unreadable: {error!r}") from error
    if entry.imag != 0:
        raise UnreadableReference(f"{name} entry ({i}, {j}) is not real: {entry}")
    return reference_value(f"{name} entry ({i}, {j})", entry.real)


def write_cases(quantum: Path, lean_file: Path, mutant_file: Path) -> list[str]:
    module = load(quantum)
    out = Writer()
    mutant: str | None = None
    for h, k in rows(module):
        hl, kl = lean_rat(h), lean_rat(k)
        args = f"(h := {hl}) (k := {kl})"
        rlo, rhi = sqrt_bounds(h * h + k * k)
        slo, shi = sqrt_bounds(h * h + 4 * k * k)
        radii = f"(rlo := {lean_bound(rlo)}) (rhi := {lean_bound(rhi)})"
        label = f"h = {h}, k = {k}"
        c = h * h + 2 * k * k
        row = call(f"protocol({label})", module.protocol, float(h), float(k))
        out.lines.append(f"\n-- {label}")
        injected = reference_value(f"injected at {label}", row.get("injected"))
        out.add(
            f"injected at {label}",
            f"injected {hl} {kl}",
            f"(injected_between {args} {radii} {NUMS4})",
            h * h / rhi,
            h * h / rlo,
            injected,
        )
        extracted = reference_value(f"extracted at {label}", row.get("extracted"))
        bob_bounds = (
            f"(bobDrop_between {args} {radii} (slo := {lean_bound(slo)}) (shi := {lean_bound(shi)})\n"
            f"    {NUMS4} {NUMS4})"
        )
        out.add(f"bobDrop at {label}", f"bobDrop {hl} {kl}", bob_bounds, slo - c / rlo, shi - c / rhi, extracted)
        if mutant is None:
            shifted = extracted.fma(1, MUTATION, context=EXACT)
            probe = Writer()
            mutant = probe.compare("mutant", f"bobDrop {hl} {kl}", bob_bounds, slo - c / rlo, shi - c / rhi, shifted)
            if mutant is None or not mutant.startswith("example : ¬"):
                out.mismatches.append(f"the comparison accepts the value of bobDrop at {label} shifted by {MUTATION}")
                mutant = None
        radius = exact_sqrt(h * h + k * k)
        if radius is not None:
            out.require_exact(f"injected at {label}", injected, h * h / radius)
            out.lines.append(
                f"example : injected {hl} {kl} = {lean_rat(h * h / radius)} := by\n"
                f"  unfold injected\n"
                f"  rw [coupR_of_sq (c := {lean_rat(radius)}) (by norm_num) (by norm_num)]\n"
                f"  norm_num"
            )
        for q in FLIPS:
            ql = lean_rat(q)
            flipped = call(f"protocol({label}, flip={q})", module.protocol, float(h), float(k), flip=float(q))
            value = reference_value(f"noisyDrop at {label}, q = {q}", flipped.get("extracted"))
            m = (c**2 + (1 - 2 * q) ** 2 * (h * k) ** 2) / (h * h + k * k)
            tlo, thi = sqrt_bounds(m)
            out.add(
                f"noisyDrop at {label}, q = {q}",
                f"noisyDrop {hl} {kl} {ql}",
                f"(noisyDrop_between {args} (q := {ql}) {radii} (slo := {lean_bound(tlo)}) (shi := {lean_bound(thi)})\n"
                f"    {NUMS4} {NUMS4})",
                tlo - c / rlo,
                thi - c / rhi,
                value,
            )
            if q == Fraction(1, 2):
                out.require_exact(f"noisyDrop at {label}, q = 1/2", value, Fraction(0))
                out.lines.append(f"example : noisyDrop {hl} {kl} {ql} = 0 :=\n  noisyDrop_half _ (by norm_num)")
        matrices = call(f"hamiltonians({label})", module.hamiltonians, float(h), float(k))
        tables = (
            ("hamiltonian", "ham", HAM, matrices[0], (rlo, rhi), radius, "hamA, hamB"),
            (
                "bobHamiltonian",
                "bob",
                BOB,
                matrices[1],
                (c / rhi, c / rlo),
                None if radius is None else c / radius,
                "bobA, bobB",
            ),
        )
        for name, prefix, table, matrix, (xlo, xhi), x_exact, unfold in tables:
            for i in range(4):
                for j in range(4):
                    entry = matrix_entry(f"{name} at {label}", matrix, i, j)
                    a, b, coef = table.get((i, j), (0, 0, 0))
                    base = a * h + b * k
                    out.add(
                        f"{name} ({i}, {j}) at {label}",
                        f"{name} {hl} {kl} {i} {j}",
                        f"({prefix}_between {args} {radii} {i} {j} {NUMS4} {SIDE})",
                        base + coef * xlo,
                        base + coef * xhi,
                        entry,
                    )
                    if coef == 0 or x_exact is not None:
                        exact = base + (coef * x_exact if coef != 0 and x_exact is not None else 0)
                        out.require_exact(f"{name} ({i}, {j}) at {label}", entry, exact)
                        rewrite = (
                            f", coupR_of_sq (h := {hl}) (k := {kl}) (c := {lean_rat(radius)})"
                            " (by norm_num) (by norm_num)"
                            if radius is not None
                            else ""
                        )
                        out.lines.append(
                            f"example : {name} {hl} {kl} {i} {j} = {lean_rat(exact)} := by\n"
                            f"  rw [{prefix}_affine {hl} {kl}{rewrite}]\n"
                            f"  norm_num [{unfold}]"
                        )
    lean_file.write_text("\n".join(out.lines) + "\n", encoding="utf-8")
    if mutant is not None:
        mutant_file.write_text(PRELUDE + "\n" + mutant + "\n", encoding="utf-8")
    return out.mismatches


def main() -> int:
    if len(sys.argv) == 5 and sys.argv[1] == "cases":
        try:
            mismatches = write_cases(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
        except UnreadableReference as error:
            print(f"compare_qet_closed_forms: {error}", file=sys.stderr)
            return 2
        except Exception as error:
            print(f"compare_qet_closed_forms: the case generator failed: {error!r}", file=sys.stderr)
            return 2
        for mismatch in mismatches:
            print(f"compare_qet_closed_forms: {mismatch}", file=sys.stderr)
        return 1 if mismatches else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
