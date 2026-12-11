"""Compare the complete Rust basis and Cartan table with the Rocq values."""

import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

THEORIES = Path(__file__).resolve().parents[1] / "rocq/open/theories"
COORD = {-1: "(-1)", -0.5: "(- (1#2))", 0: "0", 0.5: "(1#2)", 1: "1"}


def table(source: str, name: str, values: dict[float, str]) -> list[list[str]]:
    match = re.search(rf"const {name}: [^=]+=(.*?);", source, re.S)
    if not match:
        raise ValueError(f"missing {name}")
    raw = re.sub(r"//[^\n]*", "", match[1])
    rows = json.loads(re.sub(r",\s*]", "]", raw))
    if len(rows) != 8 or any(len(row) != 8 for row in rows):
        raise ValueError(f"{name} shape")
    if any(type(x) not in (float, int) or x not in values for row in rows for x in row):
        raise ValueError(f"{name} value")
    return [[values[x] for x in row] for row in rows]


def matrix(rows: list[list[str]]) -> str:
    return "[" + "; ".join("[" + "; ".join(row) + "]" for row in rows) + "]"


def main() -> None:
    compiler = shutil.which("rocq")
    if compiler is None:
        raise FileNotFoundError("rocq")
    root = Path(os.environ["GOROROBA_OPEN"]).resolve(strict=True)
    path = (root / "crates/gororoba_algebra/src/e8_basis.rs").resolve(strict=True)
    path.relative_to(root)
    source = path.read_text(encoding="utf-8")
    roots = table(source, "SIMPLE_ROOTS", COORD)
    cartan = table(source, "CARTAN", {-1: "(-1)", 0: "0", 2: "2"})
    probe = f"""From Stdlib Require Import QArith List.
From OpenGororoba Require Import SharedCartanBasis.
Import ListNotations.
Open Scope Q_scope.
Definition reference : list (list Q) := {matrix(roots)}.
Definition entries : list (list Q) := {matrix(cartan)}.
Example coordinates : shared_e8 = reference. Proof. reflexivity. Qed.
Example restricted : shared_e6 = skipn 2 reference. Proof. reflexivity. Qed.
Definition matches (m : list (list Q)) :=
  forallb (gram_matches shared_e8 (fun i j => nth j (nth i m []) 0)) E8CartanDerivation.pairs.
Example diagram : matches entries = true. Proof. vm_compute. reflexivity. Qed.
"""
    roots[7][7] = "(1#2)" if roots[7][7] != "(1#2)" else "(- (1#2))"
    cartan[0][0] = "0"
    probe += f"""Definition reflected : list (list Q) := {matrix(roots)}.
Fail Definition bad_root : shared_e8 = reflected := eq_refl.
Example bad_table : matches {matrix(cartan)} = false. Proof. vm_compute. reflexivity. Qed.
"""
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        (work / "Probe.v").write_text(probe, encoding="ascii")
        for name in ("E6CartanDerivation.v", "E8CartanDerivation.v", "SharedCartanBasis.v", "Probe.v"):
            if name != "Probe.v":
                shutil.copyfile(THEORIES / name, work / name)
            subprocess.run(  # noqa: S603 -- fixed compiler and module allowlist in the Rocq switch.
                [compiler, "compile", "-R", ".", "OpenGororoba", name], cwd=work, check=True
            )
    print("Shared Cartan basis: 64 coordinates and 64 entries agree, both mutants rejected")


if __name__ == "__main__":
    main()
