"""Cases and comparison of ci/compare_wheel_elimination.sh.

`cases CASES LEAN_OUT` writes the systems, one per line as the size n, the n * n entries by rows and the n right
sides, and the Lean program that evaluates `WheelElimination.solve` on them over the wheel and over the common meadow
of the rationals. `reference QUANTUM CASES OUT` evaluates `solve` and `meadow_solve` of
gororoba_quantum/wheel_algebra.py in the gororoba-quantum checkout QUANTUM on the same systems. `mutant-inverse` does
so with the reciprocal of zero set to bottom, `mutant-meadow` with 0^-1 = 0 in the meadow, and `mutant-loop` with
every elimination pass starting one row late. `compare OUT LEAN_TXT` requires equal lines and exits 3 on a
difference, a status that no failure of the interpreter shares.
"""

from __future__ import annotations

import itertools
import sys
from collections.abc import Iterator
from fractions import Fraction
from pathlib import Path
from types import ModuleType

VALUES = (-1, 0, 1)
STRIDE = 29
System = tuple[list[list[Fraction]], list[Fraction]]
DIFFERENCE = 3
ROWS = "for i in range(c + 1, n):"


def fixed_systems() -> Iterator[System]:
    """Systems with other rational entries: sizes 1 to 4, and each place of the first zero pivot at size 4."""
    half, third = Fraction(1, 2), Fraction(-2, 3)
    yield [[third]], [half]
    yield [[Fraction(0)]], [half]
    yield [[Fraction(0)]], [Fraction(0)]
    for n in range(2, 5):
        hilbert = [[Fraction(1, i + j + 1) for j in range(n)] for i in range(n)]
        yield hilbert, [Fraction(i + 1, i + 2) for i in range(n)]
    for zero in range(4):
        # L U with unit lower L, so the pivots are the diagonal of U.
        lower = [
            [Fraction(1) if i == j else Fraction(i + 1, j + 2) if j < i else Fraction(0) for j in range(4)]
            for i in range(4)
        ]
        upper = [
            [
                Fraction(0 if i == zero else i + 2) if i == j else Fraction(j - 5, i + 3) if i < j else Fraction(0)
                for j in range(4)
            ]
            for i in range(4)
        ]
        matrix = [[sum((lower[i][k] * upper[k][j] for k in range(4)), Fraction(0)) for j in range(4)] for i in range(4)]
        yield matrix, [half, third, Fraction(3), Fraction(0)]
        yield matrix, [sum(row, Fraction(0)) for row in matrix]


def systems() -> Iterator[System]:
    for n, stride in ((2, 1), (3, STRIDE)):
        for entries in itertools.islice(itertools.product(VALUES, repeat=n * n), 0, None, stride):
            matrix = [[Fraction(v) for v in entries[n * i : n * i + n]] for i in range(n)]
            for rhs in itertools.product(VALUES, repeat=n):
                yield matrix, [Fraction(v) for v in rhs]
    yield from fixed_systems()


def lean_program() -> str:
    return """import GororobaMath.LinearAlgebra.WheelElimination
open WheelElimination

def parse (s : String) : ℚ :=
  match s.splitOn "/" with
  | [p, q] => (p.toInt! : ℚ) / (q.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def meadowName : CommonMeadow ℚ → String
  | some q => toString q
  | none => "error"

/-- Infinity is the one element outside the field whose reciprocal is in it. -/
def wheelName (w : Wheel ℚ) : String :=
  match w.toMeadow, (w⁻¹).toMeadow with
  | some q, _ => toString q
  | none, some _ => "infinity"
  | none, none => "bottom"

def main (args : List String) : IO Unit := do
  for line in ← IO.FS.lines args.head! do
    let words := (line.splitOn " ").toArray
    let n := words[0]!.toNat!
    let entries := (words.extract 1 words.size).map parse
    let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entries[n * i.val + j.val]!
    let b : Fin n → ℚ := fun i => entries[n * n + i.val]!
    let wheel := (List.finRange n).map fun i => wheelName (solve (A.map Wheel.of) (fun i => Wheel.of (b i)) i)
    let meadow := (List.finRange n).map fun i =>
      meadowName (solve (A.map CommonMeadow.of) (fun i => CommonMeadow.of (b i)) i)
    IO.println (" ".intercalate (wheel ++ meadow))
"""


def write_cases(path: Path) -> None:
    with path.open("w") as out:
        for matrix, rhs in systems():
            values = [value for row in matrix for value in row] + rhs
            out.write(" ".join([str(len(rhs)), *map(str, values)]) + "\n")


def late_rows(source: Path) -> ModuleType:
    """The module at source with every elimination pass starting at row c + 2."""
    text = source.read_text()
    for name in ("solve", "meadow_solve"):
        body = text.split(f"\ndef {name}(", 1)[1].split("\ndef ", 1)[0]
        if body.count(ROWS) != 1:
            raise SystemExit(f"compare_wheel_elimination: {name} holds {body.count(ROWS)} elimination row loops, not 1")
    module = ModuleType("wheel_algebra_late_rows")
    sys.modules[module.__name__] = module
    exec(compile(text.replace(ROWS, ROWS.replace("1", "2")), str(source), "exec"), module.__dict__)  # noqa: S102 - the reference checkout's own source
    return module


def reference(quantum: Path, cases: Path, out: Path, mutation: str) -> None:
    sys.path.insert(0, str(quantum / "gororoba_quantum"))
    import wheel_algebra as wheel

    if mutation == "mutant-loop":
        wheel = late_rows(quantum / "gororoba_quantum" / "wheel_algebra.py")
    if mutation == "mutant-inverse":
        inverse = wheel.Wheel.inv
        wheel.Wheel.inv = lambda w: wheel.BOTTOM if w == wheel.ZERO else inverse(w)
    zero_inverse = Fraction(0) if mutation == "mutant-meadow" else None
    lines = []
    for case in cases.read_text().splitlines():
        size, *words = case.split()
        n, values = int(size), [Fraction(word) for word in words]
        matrix, rhs = [values[n * i : n * i + n] for i in range(n)], values[n * n :]
        names = [str(w.value()) if w.finite else w.kind() for w in wheel.solve(matrix, rhs)]
        names += ["error" if x is None else str(x) for x in wheel.meadow_solve(matrix, rhs, zero_inverse)]
        lines.append(" ".join(names))
    out.write_text("\n".join(lines) + "\n")


def compare(reference_out: Path, lean_out: Path) -> int:
    expected, found = reference_out.read_text().splitlines(), lean_out.read_text().splitlines()
    differing = sum(a != b for a, b in zip(expected, found, strict=False))
    if not expected or len(expected) != len(found) or differing:
        message = f"{differing} systems differ, {len(expected)} expected and {len(found)} found"
        print(f"compare_wheel_elimination: {message}", file=sys.stderr)
        return DIFFERENCE
    kinds = [word for line in found for word in line.split()]
    counts = ", ".join(f"{kinds.count(kind)} {kind}" for kind in ("infinity", "bottom", "error"))
    print(f"compare_wheel_elimination: {len(found)} systems agree over the wheel and the common meadow ({counts})")
    return 0


def main(argv: list[str]) -> int:
    if len(argv) == 4 and argv[1] == "cases":
        write_cases(Path(argv[2]))
        Path(argv[3]).write_text(lean_program())
        return 0
    if len(argv) == 5 and argv[1] in {"reference", "mutant-inverse", "mutant-meadow", "mutant-loop"}:
        reference(Path(argv[2]), Path(argv[3]), Path(argv[4]), argv[1])
        return 0
    if len(argv) == 4 and argv[1] == "compare":
        return compare(Path(argv[2]), Path(argv[3]))
    raise SystemExit(
        "usage: compare_wheel_elimination.py cases CASES LEAN | reference QUANTUM CASES OUT | compare OUT LEAN_TXT"
    )


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
