"""Cases for ci/compare_qet_closed_forms.sh: the Lean two-qubit QET closed forms against the Python reference.

Usage:

    "$PYTHON" -I -B ci/compare_qet_closed_forms.py cases QUANTUM LEAN_FILE LEAN_MUTANT_FILE

`cases` loads scripts/qet_two_qubit_reference.py from the gororoba-quantum checkout
QUANTUM and evaluates `protocol` and `hamiltonians` there at fixed rational couplings
(h, k): the reference's COUPLINGS with h = 1 and four further points, two of them Pythagorean.
It writes a Lean file of kernel-checked statements about the definitions of
GororobaMath.QuantumEnergy.TwoQubitTeleportation at the same inputs, each stating that the
Lean value lies within TOLERANCE of the value the reference returns (written as the exact decimal
expansion of the float): `injected h k` against `protocol(h, k)["injected"]`,
`bobDrop h k` against its `"extracted"`, `noisyDrop h k q` against
`protocol(h, k, flip=q)["extracted"]` at each q of FLIPS, and every entry of
`hamiltonian h k` against the total Hamiltonian of `hamiltonians(h, k)`. Each statement is
proved from rational two-sided bounds on the square roots (the integer square root of
the radicand scaled by 10^(2 DIGITS), and its successor, over 10^DIGITS) and norm_num. Where a value
is rational the file also states it exactly: `injected` and every Hamiltonian entry at the
Pythagorean points, every off-diagonal entry at each point, and `noisyDrop h k (1/2) = 0`;
the reference value must then lie within TOLERANCE of the exact value, or `cases` exits 1.
The mutant file is the same file with the reference value of `bobDrop` at the first
point shifted by MUTATION, which is larger than TOLERANCE, so it must fail to compile.

Exit status: 0 files written, 1 the reference disagrees with an exact value, 2 the reference
cannot be loaded, raises (its own internal checks raise RuntimeError) or returns a non-real
Hamiltonian.
"""

import importlib.util
import math
import sys
from decimal import Context, Decimal
from fractions import Fraction
from pathlib import Path
from types import ModuleType

REFERENCE = "scripts/qet_two_qubit_reference.py"
EXTRA_POINTS = (
    (Fraction(3), Fraction(4)),
    (Fraction(12), Fraction(5)),
    (Fraction(2), Fraction(1, 3)),
    (Fraction(1, 2), Fraction(3, 2)),
)
FLIPS = (Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))
TOLERANCE = "1 / 10 ^ 9"
TOLERANCE_VALUE = Fraction(1, 10**9)
MUTATION = Decimal("0.000001")
DIGITS = 20
EXACT = Context(prec=200)


class UnreadableReference(Exception):
    """The reference cannot be loaded or returned a value this comparison cannot read."""


def load(quantum: Path) -> ModuleType:
    path = quantum / REFERENCE
    spec = importlib.util.spec_from_file_location("qet_two_qubit_reference", path)
    if spec is None or spec.loader is None:
        raise UnreadableReference(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def lean_rat(value: Fraction) -> str:
    """A Lean real literal for an exact rational."""
    if value.denominator == 1:
        return f"({value.numerator} : ℝ)"
    return f"({value.numerator} / {value.denominator} : ℝ)"


def lean_float(value: float) -> str:
    """The exact decimal expansion of the float the reference printed, as a Lean literal."""
    if not math.isfinite(value):
        raise UnreadableReference(f"non-finite reference value {value}")
    return f"({format(Decimal(value), 'f')} : ℝ)"


def sqrt_bounds(radicand: Fraction) -> tuple[str, str]:
    """Rational lo, hi with 0 <= lo, lo^2 <= radicand <= hi^2 and hi - lo = 10^-DIGITS."""
    scaled = radicand.numerator * 10 ** (2 * DIGITS) // radicand.denominator
    root = math.isqrt(scaled)
    return f"({root} / 10 ^ {DIGITS} : ℝ)", f"({root + 1} / 10 ^ {DIGITS} : ℝ)"


def exact_sqrt(value: Fraction) -> Fraction | None:
    num, den = math.isqrt(value.numerator), math.isqrt(value.denominator)
    if num * num == value.numerator and den * den == value.denominator:
        return Fraction(num, den)
    return None


# Entry (i, j) of hamiltonian h k is a h + b k + 2 [i = j] coupR h k, with (a, b) = HAM_A[i][j].
HAM_A = (
    ((-2, 0), (0, 0), (0, 0), (0, 2)),
    ((0, 0), (0, 0), (0, 2), (0, 0)),
    ((0, 0), (0, 2), (0, 0), (0, 0)),
    ((0, 2), (0, 0), (0, 0), (2, 0)),
)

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

theorem close_of_between {x lo hi v ε : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) (h3 : v - ε < lo)
    (h4 : hi < v + ε) : |x - v| < ε :=
  abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

theorem coupR_of_sq {h k c : ℝ} (hc : 0 ≤ c) (e : h ^ 2 + k ^ 2 = c ^ 2) : coupR h k = c := by
  unfold coupR
  rw [e, Real.sqrt_sq hc]

theorem injected_close {h k rlo rhi v ε : ℝ} (r0 : 0 < rlo) (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2)
    (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (b1 : v - ε < h ^ 2 / rhi)
    (b2 : h ^ 2 / rlo < v + ε) : |injected h k - v| < ε := by
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  obtain ⟨d1, d2⟩ := div_between (sq_nonneg h) r0 l u
  exact close_of_between d1 d2 b1 b2

theorem bobDrop_close {h k rlo rhi slo shi v ε : ℝ} (r0 : 0 < rlo) (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2)
    (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (s0 : 0 ≤ slo)
    (s1 : slo ^ 2 ≤ h ^ 2 + 4 * k ^ 2) (s2 : h ^ 2 + 4 * k ^ 2 ≤ shi ^ 2) (s3 : 0 ≤ shi)
    (b1 : v - ε < slo - (h ^ 2 + 2 * k ^ 2) / rlo)
    (b2 : shi - (h ^ 2 + 2 * k ^ 2) / rhi < v + ε) : |bobDrop h k - v| < ε := by
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  obtain ⟨d1, d2⟩ := div_between (by positivity : (0 : ℝ) ≤ h ^ 2 + 2 * k ^ 2) r0 l u
  obtain ⟨t1, t2⟩ := sqrt_between s0 s1 s2 s3
  unfold bobDrop
  exact close_of_between (by linarith) (by linarith) b1 b2

theorem noisyDrop_close {h k q rlo rhi slo shi v ε : ℝ} (hh : h ≠ 0) (r0 : 0 < rlo)
    (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2) (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (s0 : 0 ≤ slo)
    (s1 : slo ^ 2 ≤ ((h ^ 2 + 2 * k ^ 2) ^ 2 + (1 - 2 * q) ^ 2 * (h * k) ^ 2) / (h ^ 2 + k ^ 2))
    (s2 : ((h ^ 2 + 2 * k ^ 2) ^ 2 + (1 - 2 * q) ^ 2 * (h * k) ^ 2) / (h ^ 2 + k ^ 2) ≤ shi ^ 2)
    (s3 : 0 ≤ shi) (b1 : v - ε < slo - (h ^ 2 + 2 * k ^ 2) / rlo)
    (b2 : shi - (h ^ 2 + 2 * k ^ 2) / rhi < v + ε) : |noisyDrop h k q - v| < ε := by
  have hr := coupR_pos k hh
  have e : ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * q) ^ 2 * (h * k / coupR h k) ^ 2 =
      ((h ^ 2 + 2 * k ^ 2) ^ 2 + (1 - 2 * q) ^ 2 * (h * k) ^ 2) / (h ^ 2 + k ^ 2) := by
    rw [div_pow, div_pow, coupR_sq]
    ring
  obtain ⟨l, u⟩ := coupR_between r0.le r1 r2 r3
  obtain ⟨d1, d2⟩ := div_between (by positivity : (0 : ℝ) ≤ h ^ 2 + 2 * k ^ 2) r0 l u
  obtain ⟨t1, t2⟩ := sqrt_between s0 s1 s2 s3
  unfold noisyDrop
  rw [e]
  exact close_of_between (by linarith) (by linarith) b1 b2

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

theorem ham_affine {h : ℝ} (k : ℝ) (hh : h ≠ 0) (i j : Fin 4) :
    hamiltonian h k i j = hamA h k i j + hamB i j * coupR h k := by
  rw [hamiltonian, hamConst_eq k hh]
  fin_cases i <;> fin_cases j <;> simp [hamA, hamB]

theorem affine_close {a b r rlo rhi v ε : ℝ} (hb : 0 ≤ b) (h1 : rlo ≤ r) (h2 : r ≤ rhi)
    (b1 : v - ε < a + b * rlo) (b2 : a + b * rhi < v + ε) : |a + b * r - v| < ε :=
  close_of_between (by linarith [mul_le_mul_of_nonneg_left h1 hb])
    (by linarith [mul_le_mul_of_nonneg_left h2 hb]) b1 b2

theorem ham_close {h k rlo rhi v ε : ℝ} (i j : Fin 4) (hh : h ≠ 0) (r0 : 0 ≤ rlo)
    (r1 : rlo ^ 2 ≤ h ^ 2 + k ^ 2) (r2 : h ^ 2 + k ^ 2 ≤ rhi ^ 2) (r3 : 0 ≤ rhi) (hb : 0 ≤ hamB i j)
    (b1 : v - ε < hamA h k i j + hamB i j * rlo) (b2 : hamA h k i j + hamB i j * rhi < v + ε) :
    |hamiltonian h k i j - v| < ε := by
  obtain ⟨l, u⟩ := coupR_between r0 r1 r2 r3
  rw [ham_affine k hh]
  exact affine_close hb l u b1 b2

end QetCompare

open QetCompare
"""


def rows(module: ModuleType) -> list[tuple[Fraction, Fraction]]:
    return [(Fraction(1), Fraction(str(c))) for c in module.COUPLINGS] + list(EXTRA_POINTS)


def require_exact(name: str, value: float, exact: Fraction) -> None:
    if abs(Fraction(value) - exact) >= TOLERANCE_VALUE:
        raise ValueError(f"{name}: the reference gives {value}, the exact value is {exact}")


def write_cases(quantum: Path, lean_file: Path, mutant_file: Path) -> None:
    module = load(quantum)
    lines = [PRELUDE]
    mutated: tuple[int, str, str] | None = None
    for h, k in rows(module):
        hl, kl = lean_rat(h), lean_rat(k)
        args = f"(h := {hl}) (k := {kl})"
        rlo, rhi = sqrt_bounds(h * h + k * k)
        slo, shi = sqrt_bounds(h * h + 4 * k * k)
        radii = f"(rlo := {rlo}) (rhi := {rhi})"
        fh, fk = float(h), float(k)
        row = module.protocol(fh, fk)
        nums = "(by norm_num) (by norm_num) (by norm_num) (by norm_num)"
        label = f"h = {h}, k = {k}"
        lines.append(f"\n-- {label}")
        lines.append(
            f"example : |injected {hl} {kl} - {lean_float(row['injected'])}| < {TOLERANCE} :=\n"
            f"  injected_close {args} {radii} {nums} (by norm_num) (by norm_num)"
        )
        bob = lean_float(row["extracted"])
        if mutated is None:
            shifted = f"({format(Decimal(row['extracted']).fma(1, MUTATION, context=EXACT), 'f')} : ℝ)"
            mutated = (len(lines), bob, shifted)
        lines.append(
            f"example : |bobDrop {hl} {kl} - {bob}| < {TOLERANCE} :=\n"
            f"  bobDrop_close {args} {radii} (slo := {slo}) (shi := {shi}) {nums} {nums} (by norm_num) (by norm_num)"
        )
        radius = exact_sqrt(h * h + k * k)
        if radius is not None:
            require_exact(f"injected at {label}", row["injected"], h * h / radius)
            lines.append(
                f"example : injected {hl} {kl} = {lean_rat(h * h / radius)} := by\n"
                f"  unfold injected\n"
                f"  rw [coupR_of_sq (c := {lean_rat(radius)}) (by norm_num) (by norm_num)]\n"
                f"  norm_num"
            )
        for q in FLIPS:
            ql = lean_rat(q)
            value = module.protocol(fh, fk, flip=float(q))["extracted"]
            m = ((h * h + 2 * k * k) ** 2 + (1 - 2 * q) ** 2 * (h * k) ** 2) / (h * h + k * k)
            tlo, thi = sqrt_bounds(m)
            lines.append(
                f"example : |noisyDrop {hl} {kl} {ql} - {lean_float(value)}| < {TOLERANCE} :=\n"
                f"  noisyDrop_close {args} (q := {ql}) {radii} (slo := {tlo}) (shi := {thi}) (by norm_num)\n"
                f"    {nums} {nums} (by norm_num) (by norm_num)"
            )
            if q == Fraction(1, 2):
                require_exact(f"noisyDrop at {label}, q = 1/2", value, Fraction(0))
                lines.append(f"example : noisyDrop {hl} {kl} {ql} = 0 :=\n  noisyDrop_half _ _")
        total = module.hamiltonians(fh, fk)[0]
        for i in range(4):
            for j in range(4):
                entry = complex(total[i, j])
                if entry.imag != 0:
                    raise UnreadableReference(f"hamiltonian entry ({i}, {j}) at {label} is not real: {entry}")
                lines.append(
                    f"example : |hamiltonian {hl} {kl} {i} {j} - {lean_float(entry.real)}| < {TOLERANCE} :=\n"
                    f"  ham_close {args} {radii} {i} {j} (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n"
                    f"    (by norm_num) (by norm_num [hamB]) (by norm_num [hamA, hamB]) (by norm_num [hamA, hamB])"
                )
                a, b = HAM_A[i][j]
                if i != j or radius is not None:
                    exact = a * h + b * k + (2 * radius if i == j and radius is not None else 0)
                    require_exact(f"hamiltonian ({i}, {j}) at {label}", entry.real, exact)
                    rewrite = (
                        f"coupR_of_sq (h := {hl}) (k := {kl}) (c := {lean_rat(radius)}) (by norm_num) (by norm_num)"
                        if radius is not None
                        else ""
                    )
                    lines.append(
                        f"example : hamiltonian {hl} {kl} {i} {j} = {lean_rat(exact)} := by\n"
                        f"  rw [ham_affine {kl} (h := {hl}) (by norm_num){', ' + rewrite if rewrite else ''}]\n"
                        f"  norm_num [hamA, hamB]"
                    )
    text = "\n".join(lines) + "\n"
    lean_file.write_text(text, encoding="utf-8")
    if mutated is None:
        raise UnreadableReference("the reference has no couplings")
    index, original, shifted = mutated
    lines[index] = lines[index].replace(original, shifted, 1)
    mutant_file.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    if len(sys.argv) == 5 and sys.argv[1] == "cases":
        try:
            write_cases(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
        except UnreadableReference as error:
            print(f"compare_qet_closed_forms: {error}", file=sys.stderr)
            return 2
        except ValueError as error:
            print(f"compare_qet_closed_forms: {error}", file=sys.stderr)
            return 1
        except (ImportError, OSError, RuntimeError) as error:
            print(f"compare_qet_closed_forms: the reference failed: {error!r}", file=sys.stderr)
            return 2
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
