# SPDX-License-Identifier: Apache-2.0
"""Replay the external bounds for CataldoPhysicalCount with python-flint."""

import hashlib
import os
import runpy
import subprocess  # noqa: S404 - replay the Lean inequalities through Lake.
import tempfile
from pathlib import Path

from flint import acb, arb, ctx

DIGEST = "3b7fddfd042e4763b49903f5ad5156124c6fdd503afa63e0749ee61c77beabee"


REAL = "-0.00111833070853"
IMAG = "0.000000000627441"
STEP = "0.00000000001"
SCALE = 10**18


def check_statement(r: int, d: int) -> None:
    # The two integer upper bounds cross the arithmetic boundary as hypotheses.
    statement = f"""
import GororobaMath.Analysis.CataldoPhysicalCount
open GororobaMath.Cataldo.PhysicalCount
example : q = ⟨{REAL}, {IMAG}⟩ := rfl
example : step = {STEP} := rfl
example (M : ℂ → ℂ) (hr : ‖M q‖ ≤ {r} / {SCALE})
    (hd : ‖M (q + step) - M q - 2 * (step : ℂ)‖ ≤ {d} / {SCALE}) : Samples M :=
  ⟨hr.trans (by norm_num), hd.trans (by norm_num [step])⟩
"""
    subprocess.run(  # noqa: S603 - fixed command with integer bounds and literal coordinates
        ["lake", "env", "lean", "--stdin"],  # noqa: S607 - Lake resolves the pinned toolchain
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
        impedance = runpy.run_path(str(pinned))["impedance"]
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
        check_statement(ceiling(abs(f)), ceiling(difference))
        print(bits, "residual", abs(f), "difference", difference)


if __name__ == "__main__":
    main()
