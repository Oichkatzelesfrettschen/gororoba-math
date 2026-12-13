"""Replay the refined quantum bracket and compare both raw quadrant traces with Lean."""

import hashlib
import subprocess  # noqa: S404 - the replay runs the pinned Lean toolchain.
from itertools import groupby
from pathlib import Path
from unittest.mock import patch

import cataldo_continuation_windings as cw
import numpy as np

LEAN = Path(__file__).resolve().parents[1] / "lean"
DIGEST = "bb6fb6665f4acb710a46321ef74e6ae761aa982b4a57cca6f780e1756ff7272c"


def trace(values):
    if not np.isfinite(values).all() or values[0] != values[-1]:
        raise ValueError("nonfinite or open contour")
    if not values.real.all() or not values.imag.all():
        raise ValueError("sample on an axis")
    sectors = (("A" if z.real > 0 else "B") if z.imag > 0 else ("D" if z.real > 0 else "C") for z in values)
    return "".join(q for q, _ in groupby(sectors))


def check_words(grids):
    checks = [
        "import GororobaMath.Analysis.CataldoWinding",
        "open GororobaMath.Cataldo.Winding GororobaMath.Cataldo.Winding.Sector",
        "example : scan B [D] = none := by decide",
        "#print axioms phase_one",
        "#print axioms winding_one",
        "#print axioms aliasing",
    ]
    for grid in grids:
        word = trace(grid)
        rev = trace(grid[::-1])
        checks.extend(
            [
                f"example : [{', '.join(word)}] = B :: itinerary := by decide",
                f"example : [{', '.join(rev)}] = (B :: itinerary).reverse := by decide",
                f"example : scan {word[0]} [{', '.join(word[1:])}] = some 1 := by decide",
                f"example : scan {rev[0]} [{', '.join(rev[1:])}] = some (-1) := by decide",
            ]
        )
        print(len(grid) - 1, "edges", word, word.count("BC"), word.count("CB"))
        print("component minima", min(abs(grid.real)), min(abs(grid.imag)))
        print("maximum relative chord", max(abs(np.diff(grid) / grid[:-1])))
    # The sector alphabet restricts all interpolated characters to A through D.
    subprocess.run(  # noqa: S603 - fixed command, generated declarations on stdin.
        ["lake", "env", "lean", "--stdin"],  # noqa: S607 - Lake selects the repository toolchain.
        input="\n".join(checks) + "\n",
        text=True,
        cwd=LEAN,
        check=True,
    )


def main():
    original = cw.cws._Shooting.matching
    samples = []

    def capture(problem, points, boundary):
        if boundary != "robin" or points[0] != points[-1]:
            raise ValueError("wrong boundary condition or open perimeter")
        raw, normalized = original(problem, points, boundary)
        samples.append(raw.copy())
        return raw, normalized

    with patch.object(cw.cws._Shooting, "matching", capture):
        bracket = cw.recount(cw.source())
    if bracket["c"] != "105/32" or bracket["l_out"] != 2000:
        raise ValueError("wrong stiffness or radius")
    if bracket != cw.retained()["brackets"][0]:
        raise ValueError("recount differs from refined bracket")
    (raw,) = samples
    if raw.shape != (6461,) or hashlib.sha256(raw.astype("<c16").tobytes()).hexdigest() != DIGEST:
        raise ValueError("raw binary64 sample stream changed")
    check_words((raw[::2], raw))


if __name__ == "__main__":
    main()
