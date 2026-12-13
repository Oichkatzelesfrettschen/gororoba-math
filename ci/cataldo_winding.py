"""Replay the refined quantum bracket and compare both raw quadrant traces with Lean."""

import hashlib
import re
from itertools import groupby
from pathlib import Path
from unittest.mock import patch

import cataldo_continuation_windings as cw
import numpy as np

MODULE = Path(__file__).resolve().parents[1] / "lean/GororobaMath/Analysis/CataldoWinding.lean"
DIGEST = "bb6fb6665f4acb710a46321ef74e6ae761aa982b4a57cca6f780e1756ff7272c"


def trace(values):
    if not np.isfinite(values).all() or values[0] != values[-1]:
        raise ValueError("nonfinite or open contour")
    if not values.real.all() or not values.imag.all():
        raise ValueError("sample on an axis")
    sectors = (("A" if z.real > 0 else "B") if z.imag > 0 else ("D" if z.real > 0 else "C") for z in values)
    return "".join(q for q, _ in groupby(sectors))


def main():
    match = re.search(r"def itinerary : List Sector :=\s*\[([A-D,\s]+)\]", MODULE.read_text())
    if not match:
        raise ValueError("missing Lean itinerary")
    expected = "B" + re.sub(r"[,\s]", "", match[1])
    original = cw.cws._Shooting.matching
    samples = []

    def capture(problem, points, boundary):
        raw, normalized = original(problem, points, boundary)
        samples.append(raw.copy())
        return raw, normalized

    with patch.object(cw.cws._Shooting, "matching", capture):
        bracket = cw.recount(cw.source())
    if bracket != cw.retained()["brackets"][0]:
        raise ValueError("recount differs from refined bracket")
    (raw,) = samples
    if raw.shape != (6461,) or hashlib.sha256(raw.astype("<c16").tobytes()).hexdigest() != DIGEST:
        raise ValueError("raw binary64 sample stream changed")
    for grid in (raw[::2], raw):
        word = trace(grid)
        if word != expected or trace(grid[::-1]) == expected:
            raise ValueError("quadrant trace or orientation mismatch")
        print(len(grid) - 1, "edges", word, word.count("BC"), word.count("CB"))


if __name__ == "__main__":
    main()
