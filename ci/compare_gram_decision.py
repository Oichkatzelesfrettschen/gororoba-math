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
    from gram_contrast import consensus, sectors

    cases = [sectors(np.array([i])) for i in range(16)]
    for word, case in enumerate(cases):
        selector3, selector2, reference, data = map(int, f"{word:04b}")
        index = 4 * (data ^ selector2) + 2 * (data ^ selector3) + (data ^ reference)
        if case["counts"] != [int(i == index) for i in range(8)]:
            raise ValueError("word-to-sector mismatch")
    recorded = (root / "docs/evidence/gram-pattern-contrast/result.json").read_bytes()
    replay = subprocess.run(  # noqa: S603 -- trusted checkout and fixed script
        [sys.executable, "-B", "-Werror", "scripts/gram_contrast_replay.py"],
        cwd=root,
        stdout=subprocess.PIPE,
        check=True,
    )
    if replay.stdout != recorded:
        raise ValueError("stale Gram replay")
    jobs = json.loads(recorded)["jobs"]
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
    scores = [case["scores"] for case in cases]
    if any(len(row) != 6 or any(type(x) is not int for x in row) for row in scores):
        raise ValueError("invalid scores")
    matrix = np.array(scores, dtype=np.int64)
    labels = consensus(matrix[:, 2], matrix[:, 3]).tolist()
    expected = [row + [label] for row, label in zip(scores, labels, strict=True)]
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
    columns = list(zip(*rows, strict=True))
    if len(set(columns)) != len(columns):
        raise ValueError("indistinguishable output columns")
    # The mutated reference counts every selector agreement with a 1:1 threshold.
    mutant = []
    for case, row in zip(cases, expected, strict=True):
        a, b, c, d, e, f, g, h = case["counts"]
        score = a + b + g + h - (c + d + e + f)
        mutant.append([*row[:2], score, *row[3:]])
    if rows == mutant:
        raise ValueError("accepted the 1:1 reference")
    print(f"{len(rows)} rows agree on six scores and consensus, 1:1 reference rejected")


if __name__ == "__main__":
    main()
