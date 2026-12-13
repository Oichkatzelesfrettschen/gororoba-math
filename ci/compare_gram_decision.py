"""Compare GramDecision with gororoba-quantum using its pinned Python.

Set GOROROBA_QUANTUM to the trusted checkout. Run from the math root with
the repository Lean toolchain on PATH. The comparison compiles one module
in isolation and consumes all five jobs in the quantum replay record.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np


def main() -> None:
    root = Path(os.environ["GOROROBA_QUANTUM"]).resolve(strict=True)
    sys.path.insert(0, str(root / "gororoba_quantum"))
    from gram_contrast import sectors

    cases = [sectors(np.array([i])) for i in range(16)]
    jobs = json.loads((root / "docs/evidence/gram-pattern-contrast/result.json").read_bytes())["jobs"]
    if len(jobs) != 5 or len({j["job"] for j in jobs}) != 5:
        raise ValueError("expected five distinct jobs")
    for job in jobs:
        if len(job["patterns"]) != 16:
            raise ValueError("incomplete pattern set")
        for pattern in job["patterns"].values():
            record = pattern["sectors"]
            counts = record["counts"]
            if len(counts) != 8 or any(type(n) is not int or n < 0 for n in counts):
                raise ValueError("invalid sector counts")
            if sum(counts) != job["shots"] * len(job["sites"]) or sum(counts) <= 0:
                raise ValueError("exposure mismatch")
            cases.append(record)
    lines = "".join(" ".join(map(str, case["counts"])) + "\n" for case in cases)
    expected = [case["scores"] for case in cases]
    lean = shutil.which("lean")
    if lean is None:
        raise RuntimeError("lean missing from PATH")
    cwd = Path(__file__).resolve().parents[1] / "lean"
    with tempfile.TemporaryDirectory() as scratch:
        module = "GororobaMath/KernelMap/GramDecision"
        output = Path(scratch) / (module + ".olean")
        output.parent.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=scratch)
        subprocess.run(  # noqa: S603 -- fixed module and private output
            [lean, "-DautoImplicit=false", "-DwarningAsError=true", "-o", str(output), module + ".lean"],
            cwd=cwd,
            env=env,
            check=True,
        )
        result = subprocess.run(  # noqa: S603 -- fixed driver reads decimal populations on stdin
            [lean, "-DwarningAsError=true", "--run", "audit/GramDecision.lean"],
            cwd=cwd,
            env=env,
            input=lines,
            text=True,
            stdout=subprocess.PIPE,
            check=True,
        )
    rows = [list(map(int, line.split())) for line in result.stdout.splitlines()]
    if rows != expected:
        raise ValueError("Lean and Python differ")
    mutant = [row.copy() for row in expected]
    for row in mutant:
        row[2] = row[4]
    if rows == mutant:
        raise ValueError("selector parity accepted as agreement")
    print(f"{len(rows)} rows agree on six scores, threshold mutant rejected")


if __name__ == "__main__":
    main()
