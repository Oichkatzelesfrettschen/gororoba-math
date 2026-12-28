"""Cases and comparison for ci/compare_determinant.sh: Lean and Rocq determinants and adjugates over Z.

Usage:

    "$PYTHON" -I -B ci/compare_determinant.py cases LEAN_FILE QUANTUM_DIR
    "$PYTHON" -I -B ci/compare_determinant.py compare LEAN_OUTPUT ROCQ_OUTPUT

`cases` writes a Lean program that prints Matrix.det and every entry of Matrix.adjugate of Mathlib for
the integer matrices and sizes of CASES, one integer per line; into QUANTUM_DIR (a copy of
rocq/quantum) a Rocq file CompareDeterminant.v that evaluates det and adj of DeterminantTheory in
rocq/quantum/Determinant.v, instantiated at the integers, on the same cases with vm_compute, one Eval
per case printing the pair (positive part, negative part) of the value; and two mutated references,
DeterminantSignMutant.v (the sign of the expansion in det replaced by one) and DeterminantAdjMutant.v
(the removed row and column of adj exchanged), each with its evaluation file.

`compare` reads the integers the Lean program printed and the pairs Rocq printed and exits 0 when both
hold one value per case and agree, 1 on the first difference, and 2 when an output is unreadable or
incomplete."""

import re
import sys
from pathlib import Path

# name: (Lean body of a function ℕ → ℕ → ℤ, Rocq body of a function nat -> nat -> Z)
MATRICES = {
    "general": (
        "(((a * a * b + 3 * a + 2 * b * b * b + 1) % 17 : ℕ) : ℤ) - 8",
        "Z.sub (Z.of_nat (Nat.modulo (a * a * b + 3 * a + 2 * b * b * b + 1) 17)) 8%Z",
    ),
    "triangular": (
        "if b < a then 0 else ((a + 2 * b + 2 : ℕ) : ℤ)",
        "if Nat.ltb b a then 0%Z else Z.of_nat (a + 2 * b + 2)",
    ),
    "alternating": (
        "if a < b then ((a * b + 3 * b + 1 : ℕ) : ℤ) else if b < a then -((b * a + 3 * a + 1 : ℕ) : ℤ) else 0",
        "if Nat.ltb a b then Z.of_nat (a * b + 3 * b + 1) "
        "else if Nat.ltb b a then Z.opp (Z.of_nat (b * a + 3 * a + 1)) else 0%Z",
    ),
}
SIZES = range(7)
# (matrix, size, None) for the determinant, (matrix, size, (i, j)) for an adjugate entry.
CASES: list[tuple[str, int, tuple[int, int] | None]] = [(name, n, None) for name in MATRICES for n in SIZES] + [
    (name, n, (i, j)) for name in MATRICES for n in SIZES if n for i in range(n) for j in range(n)
]
PAIR = re.compile(r"=\s*\(\s*(\d+)(?:%N)?\s*,\s*(\d+)(?:%N)?\s*\)")
MUTANTS = {
    "SignMutant": (
        "D.mul (D.mul (P.sgn k) (M r (nth k cols O)))",
        "D.mul (D.mul D.one (M r (nth k cols O)))",
    ),
    "AdjMutant": (
        "(det M (P.rem_at j (seq 0 n)) (P.rem_at i (seq 0 n)))",
        "(det M (P.rem_at i (seq 0 n)) (P.rem_at j (seq 0 n)))",
    ),
}


def rocq_file(module: str) -> str:
    lines = [
        "From Stdlib Require Import List ZArith Ring InitialRing PeanoNat.",
        f"Require Import CdTowerRing {module}.",
        "Import ListNotations.",
        "",
        "Module ZR <: CommutativeRing.",
        "  Definition t := Z.",
        "  Definition zero := 0%Z.",
        "  Definition one := 1%Z.",
        "  Definition add := Z.add.",
        "  Definition mul := Z.mul.",
        "  Definition sub := Z.sub.",
        "  Definition opp := Z.opp.",
        "  Lemma ring_th : ring_theory zero one add mul sub opp (@eq t). Proof. exact Zth. Qed.",
        "End ZR.",
        "",
        "Module DZ := DeterminantTheory ZR.",
        "",
    ]
    for name, (_, rocq) in MATRICES.items():
        lines.append(f"Definition {name} (a b : nat) : Z := {rocq}.")
    lines.append("")
    for name, n, entry in CASES:
        value = (
            f"DZ.det {name} (seq 0 {n}) (seq 0 {n})" if entry is None else f"DZ.adj {n} {name} {entry[0]} {entry[1]}"
        )
        lines.append(f"Eval vm_compute in (let x := {value} in (Z.to_N (Z.max 0 x), Z.to_N (Z.max 0 (Z.opp x)))).")
    return "\n".join(lines) + "\n"


def write_cases(lean_file: Path, quantum_dir: Path) -> None:
    lean = ["import Mathlib.LinearAlgebra.Matrix.Adjugate", "", "open Matrix", ""]
    for name, (body, _) in MATRICES.items():
        lean.append(f"def {name}Fn (a b : ℕ) : ℤ := {body}")
        lean.append(f"def {name} (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => {name}Fn i.val j.val")
    lean += ["", "def main : IO Unit := do"]
    for name, n, entry in CASES:
        if entry is None:
            lean.append(f"  IO.println ({name} {n}).det")
        else:
            lean.append(f"  IO.println (({name} {n}).adjugate {entry[0]} {entry[1]})")
    lean_file.write_text("\n".join(lean) + "\n", encoding="utf-8")
    source = (quantum_dir / "Determinant.v").read_text(encoding="utf-8")
    (quantum_dir / "CompareDeterminant.v").write_text(rocq_file("Determinant"), encoding="utf-8")
    for mutant, (term, replacement) in MUTANTS.items():
        if source.count(term) != 1:
            raise ValueError(f"Determinant.v does not hold the term {mutant} edits")
        (quantum_dir / f"Determinant{mutant}.v").write_text(source.replace(term, replacement), encoding="utf-8")
        (quantum_dir / f"CompareDeterminant{mutant}.v").write_text(rocq_file(f"Determinant{mutant}"), encoding="utf-8")


def compare(lean_path: Path, rocq_path: Path) -> int:
    try:
        lean = [int(line) for line in lean_path.read_text(encoding="utf-8").split()]
        rocq = [int(m.group(1)) - int(m.group(2)) for m in PAIR.finditer(rocq_path.read_text(encoding="utf-8"))]
    except (OSError, ValueError) as error:
        print(f"compare_determinant: {error}", file=sys.stderr)
        return 2
    if len(lean) != len(CASES) or len(rocq) != len(CASES):
        print(
            f"compare_determinant: expected {len(CASES)} values, Lean printed {len(lean)}, Rocq {len(rocq)}",
            file=sys.stderr,
        )
        return 2
    for case, a, b in zip(CASES, lean, rocq, strict=True):
        if a != b:
            print(f"compare_determinant: {case}: Lean {a}, Rocq {b}", file=sys.stderr)
            return 1
    nonzero = sum(1 for a in lean if a != 0)
    print(f"compare_determinant: {len(CASES)} values ({nonzero} nonzero) agree in Lean and Rocq")
    return 0


def main() -> int:
    args = sys.argv[1:]
    if len(args) == 3 and args[0] == "cases":
        try:
            write_cases(Path(args[1]), Path(args[2]))
        except (OSError, ValueError) as error:
            print(f"compare_determinant: {error}", file=sys.stderr)
            return 2
        return 0
    if len(args) == 3 and args[0] == "compare":
        return compare(Path(args[1]), Path(args[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
