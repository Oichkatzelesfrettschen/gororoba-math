"""Compare the level-five slice matrices with the retained FLINT construction."""

from __future__ import annotations

import os
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
QUANTUM = Path("scripts/a5_null_slice_boost_algebra.py")
SOURCES = ("CdImaginarySumConference", "CdTowerBasisSign", "A5NullSlice")


def rocq_list(entries: list[str]) -> str:
    return "[" + ";".join(entries) + "]"


def comparison(name: str, operator: str, matrix: list[list[int]], verdict: bool = True) -> str:
    table = rocq_list([rocq_list([str(x) for x in row]) for row in matrix])
    expected = str(verdict).lower()
    return (
        f"Example {name} : (if list_eq_dec (list_eq_dec Z.eq_dec) (entries ({operator})) {table} "
        f"then true else false) = {expected}.\n"
        "Proof. vm_compute. reflexivity. Qed.\n"
    )


def main() -> None:
    opam = shutil.which("opam")
    if opam is None:
        raise SystemExit("opam is required for the rocq-9.3 switch")
    quantum = Path(os.environ["GOROROBA_QUANTUM"]).resolve(strict=True)
    reference = runpy.run_path(str(quantum / QUANTUM))
    axes = reference["SPACE"]
    clock = reference["TIME"]
    dimension = reference["DIMENSION"]
    if (dimension, clock, axes) != (32, 26, (1, 3, 4, 5, 6, 7)):
        raise ValueError("the comparison requires the full level-five slice at time axis 26")
    left = reference["left_tables"](dimension)
    defects = reference["defects"](left, clock, axes)
    query = [
        "From Stdlib Require Import ZArith List.",
        "Require Import A5NullSlice.",
        "Import ListNotations. Open Scope Z_scope.",
        f"Definition indices := seq 0 {dimension}.",
        "Definition entries (op : coordinates -> coordinates) :=",
        "  map (fun i => map (fun j => op (deltaAt j) i) indices) indices.",
    ]
    for a in axes:
        point = f"(deltaAt {a}%nat)"
        query.append(comparison(f"left_{a}", f"slice leftUnit {point} 0", reference["entries"](left[a])))
        query.append(comparison(f"defect_{a}", f"defect {point}", reference["entries"](defects[a])))
    query.append(comparison("clock", "slice leftUnit (fun _ => 0) 1", reference["entries"](left[clock])))
    mutant = reference["entries"](defects[axes[0]])
    row, col = next((i, j) for i, values in enumerate(mutant) for j, value in enumerate(values) if value)
    mutant[row][col] *= -1
    query.append(comparison("reject_changed_edge", f"defect (deltaAt {axes[0]}%nat)", mutant, False))
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        for unit in SOURCES:
            shutil.copyfile(ROOT / "rocq" / "quantum" / f"{unit}.v", work / f"{unit}.v")
        (work / "Compare.v").write_text("\n".join(query) + "\n", encoding="utf-8")
        for unit in (*SOURCES, "Compare"):
            subprocess.run(  # noqa: S603 -- the proof module names and compiler arguments are fixed.
                [
                    opam,
                    "exec",
                    "--switch=rocq-9.3",
                    "--",
                    "rocq",
                    "compile",
                    "-q",
                    "-w",
                    "+default",
                    "-Q",
                    ".",
                    "",
                    f"{unit}.v",
                ],
                cwd=work,
                check=True,
            )
    print(f"Matched {2 * len(axes) + 1} complete {dimension} by {dimension} matrices and rejected a changed edge sign.")


if __name__ == "__main__":
    main()
