# SPDX-License-Identifier: Apache-2.0
"""Compare the rational radial equation and replay the external bounds for CataldoPhysicalCount."""

import hashlib
import os
import runpy
import subprocess  # noqa: S404 - replay the Lean inequalities through Lake.
import tempfile
from pathlib import Path
from unittest.mock import patch

import sympy as sp
from flint import acb, arb, ctx

DIGEST = "3b7fddfd042e4763b49903f5ad5156124c6fdd503afa63e0749ee61c77beabee"


REAL = "-0.00111833070853"
IMAG = "0.000000000627441"
STEP = "0.00000000001"
SCALE = 10**18


def equation_check(equation) -> str:
    """Specialize the solver to exact rational coefficients before comparing in Lean."""
    x, z = sp.symbols("x z")
    with patch.dict(equation.__globals__, arb=sp.Rational):
        den, num = equation(sp.Rational(105, 32), z, x)

    def render(expr) -> str:
        terms = sp.Poly(expr, x, z, domain=sp.QQ).terms()
        return " + ".join(f"({int(c.p)} / {int(c.q)}) * x^{i} * z^{j}" for (i, j), c in terms)

    return f"""
noncomputable def numerator (x z : ℝ) : ℝ := {render(num)}
noncomputable def denominator (x : ℝ) : ℝ := {render(den * x**2).replace(" * z^0", "")}
example (x z : ℝ) (hx : 0 < x) :
    potential x + z * weight x = numerator x z / denominator x := by
  have hp : 0 < denominator x := by unfold denominator; positivity
  rw [eq_div_iff hp.ne']
  unfold potential weight denominator numerator
  dsimp only
  field_simp
  ring
example : potential 1 + weight 1 ≠ (numerator 1 1 + 1) / denominator 1 := by
  norm_num [potential, weight, numerator, denominator]
example : potential 1 + weight 1 ≠ numerator 1 1 / (denominator 1 + 1) := by
  norm_num [potential, weight, numerator, denominator]
example : weight 1 ≠ (numerator 1 1 - numerator 1 0) / denominator 1 + 1 := by
  norm_num [weight, numerator, denominator]
"""


def check_statement(model: str, r: int, d: int) -> None:
    # The two integer upper bounds cross the arithmetic boundary as hypotheses.
    statement = f"""
import GororobaMath.Analysis.CataldoPhysicalCount
open GororobaMath.Cataldo.PhysicalCount
{model}
example : q = ⟨{REAL}, {IMAG}⟩ := rfl
example : step = {STEP} := rfl
example (M : ℂ → ℂ) (hr : ‖M q‖ ≤ {r} / {SCALE})
    (hd : ‖M (q + step) - M q - 2 * (step : ℂ)‖ ≤ {d} / {SCALE}) : Samples M :=
  ⟨hr.trans (by norm_num), hd.trans (by norm_num [step])⟩
"""
    subprocess.run(  # noqa: S603 - fixed command with generated rational coefficients and bounds
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],  # noqa: S607 - Lake resolves the pinned toolchain
        cwd=Path(__file__).resolve().parents[1] / "lean",
        input=statement,
        text=True,
        check=True,
    )


def ceiling(value: arb) -> int:
    upper = int((value * SCALE).upper().ceil().unique_fmpz())
    if not value <= arb(upper) / SCALE:
        raise ArithmeticError("outward rounding")
    return upper


def main() -> None:
    root = Path(os.environ["GOROROBA_QUANTUM"]).resolve(strict=True)
    path = (root / "docs/evidence/cataldo-stability-continuation/impedance.py").resolve(strict=True)
    path.relative_to(root)
    code = path.read_bytes()
    if hashlib.sha256(code).hexdigest() != DIGEST:
        raise ValueError("unexpected impedance source")
    with tempfile.TemporaryDirectory() as directory:
        pinned = Path(directory) / "impedance.py"
        pinned.write_bytes(code)
        solver = runpy.run_path(str(pinned))
        impedance = solver["impedance"]
        model = equation_check(solver["equation"])
    for bits in (224, 320):
        ctx.prec = bits
        c = arb(105) / 32
        q = acb(REAL, IMAG)
        step = arb(STEP)
        f = impedance(c, q)
        g = impedance(c, q + step)
        residual = arb("7e-15")
        difference = abs(g - f - 2 * step)
        if not (abs(f) < residual and difference < step / 20):
            raise ArithmeticError("sample bounds")
        if not (abs(g) > residual and abs(f - g - 2 * step) > step / 20):
            raise ArithmeticError("shifted center or reversed secant control")
        side = arb(0, arb("1e-4"))
        z = q + acb(side, side)
        d = acb(8, -15) / 17
        energy = (z * d * d).real
        if not (energy > 0 and 27 * arb("0.4") * energy > 4 * (z * d).real ** 2):
            raise ArithmeticError("rotated energy")
        if not 270 * abs(z) ** 2 < arb("0.004"):
            raise ArithmeticError("quadratic envelope")
        check_statement(model, ceiling(abs(f)), ceiling(difference))
        print(bits, "residual", abs(f), "difference", difference)


if __name__ == "__main__":
    main()
