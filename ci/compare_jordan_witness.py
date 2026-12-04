"""Cases and comparison for ci/compare_jordan_witness.sh: the Jordan witness of Lean and the record of gororoba-quantum.

Usage:

    "$PYTHON" -I -B ci/compare_jordan_witness.py cases LEAN_FILE
    "$PYTHON" -I -B ci/compare_jordan_witness.py reference QUANTUM_CHECKOUT OUT_FILE [unit | coordinate]
    "$PYTHON" -I -B ci/compare_jordan_witness.py compare LEAN_OUTPUT REFERENCE_OUTPUT

`cases` writes a Lean program that prints, for the matrices X = `witnessX`, Y = `witnessY`, the square
S = `symMul X X`, both sides of the identity (the left side `symMul (symMul S Y) X`, the right side
`symMul S (symMul Y X)`) and their difference of
lean/GororobaMath/CayleyDickson/SedenionJordanWitness.lean, one line "NAME ROW COLUMN c_0 ... c_15" per entry (the 16
integer coordinates of the sedenion in index order: first half, then second half, recursively).

`reference` prints the same lines from the functions of
docs/evidence/cd-derivations-jordan/cd_derivations_jordan.py in the gororoba-quantum checkout: `hermitian` builds
X and Y, and `jordan` forms S and the two sides, exactly as `identity_holds` of that file does with its constants
(diagonal (1, 2, 3) and the units of the triple for X, diagonal (0, 0, 0) and the units (1, 2, 3) for Y). The units
of the triple come from `first_failure` of `jordan_identity_H3` at D = 16 of result.json, the only value of the
Jordan census that result.json stores for a witness; the record's functions compute the other quantities. Before it
prints, the reference requires that the record's own scan of `family(16)` with `identity_holds` stops at that triple,
that result.json counts a positive number of failures at D = 16, and that `identity_holds` on the triple agrees with
the two sides it printed. The file imports `flint` at its top and uses it in no function that `reference` calls, so a
stub module stands in. The mutation `unit` adds one to the last unit of the triple (one unit of the witness
changed); `coordinate` adds one to one coordinate of one entry of the difference.

`compare` exits 0 when both files hold the 54 entries in the same order with the same coordinates and the
difference is nonzero, 1 on the first differing entry or a zero difference, and 2 when a file is unreadable or
malformed."""

import importlib.util
import json
import sys
import types
from pathlib import Path

DIM = 16
RECORD = Path("docs/evidence/cd-derivations-jordan/cd_derivations_jordan.py")
RESULT = Path("docs/evidence/cd-derivations-jordan/result.json")
NAMES = ("X", "Y", "S", "LHS", "RHS", "DEFECT")
KEYS = [(name, row, col) for name in NAMES for row in range(3) for col in range(3)]
MUTATED_ENTRY = ("DEFECT", 0, 1)
MUTATED_COORDINATE = 2

Rows = dict[tuple[str, int, int], list[int]]

LEAN_PROGRAM = """import GororobaMath.CayleyDickson.SedenionJordanWitness

open CayleyDickson CayleyDickson.SedenionJordan

/-- The coordinates of an integer element of the tower: first half, then second half, recursively. -/
def coords : (k : Nat) -> Tower Int k -> List Int
  | 0, x => [x]
  | k + 1, x => coords k (CayleyDickson.re x) ++ coords k (CayleyDickson.im x)

def printMatrix (name : String) (M : Matrix (Fin 3) (Fin 3) (Tower Int 4)) : IO Unit := do
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      IO.println s!"{name} {i.val} {j.val} {" ".intercalate ((coords 4 (M i j)).map toString)}"

def main : IO Unit := do
  printMatrix "X" witnessX
  printMatrix "Y" witnessY
  printMatrix "S" (symMul witnessX witnessX)
  printMatrix "LHS" (symMul (symMul (symMul witnessX witnessX) witnessY) witnessX)
  printMatrix "RHS" (symMul (symMul witnessX witnessX) (symMul witnessY witnessX))
  printMatrix "DEFECT"
    (symMul (symMul (symMul witnessX witnessX) witnessY) witnessX -
      symMul (symMul witnessX witnessX) (symMul witnessY witnessX))
"""


def load_record(checkout: Path) -> types.ModuleType:
    sys.modules["flint"] = types.ModuleType("flint")
    sys.path.insert(0, str(checkout / "gororoba_quantum"))
    spec = importlib.util.spec_from_file_location("cd_derivations_jordan", checkout / RECORD)
    if spec is None or spec.loader is None:
        raise OSError(f"cannot load {checkout / RECORD}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def reference_rows(checkout: Path, mutation: str) -> tuple[Rows, tuple[int, int, int]]:
    """Returns the entries the record's functions give and the triple of the witness.

    Raises ValueError when the record disagrees with itself.
    """
    record = load_record(checkout)
    stored = json.loads((checkout / RESULT).read_text(encoding="utf-8"))["jordan_identity_H3"][str(DIM)]
    triple = tuple(stored["first_failure"])
    first = next((t for t in record.family(DIM) if not record.identity_holds((DIM, t, 1))), None)
    if first != triple or stored["failures"] <= 0:
        raise ValueError(
            f"result.json gives first failure {triple} with {stored['failures']} failures at D = {DIM}; "
            f"the record's own scan stops at {first}"
        )
    used = (triple[0], triple[1], triple[2] + 1) if mutation == "unit" else triple
    x = record.hermitian(DIM, (1, 2, 3), used)
    y = record.hermitian(DIM, (0, 0, 0), (1, 2, 3))
    square = record.jordan(DIM, x, x, 1)
    lhs = record.jordan(DIM, record.jordan(DIM, square, y, 1), x, 1)
    rhs = record.jordan(DIM, square, record.jordan(DIM, y, x, 1), 1)
    if mutation != "unit" and record.identity_holds((DIM, triple, 1)) != (lhs == rhs):
        raise ValueError("identity_holds of the record disagrees with the two sides of the identity it is built from")
    defect = [[[a - b for a, b in zip(lhs[i][j], rhs[i][j], strict=True)] for j in range(3)] for i in range(3)]
    matrices = {"X": x, "Y": y, "S": square, "LHS": lhs, "RHS": rhs, "DEFECT": defect}
    rows = {(name, i, j): list(matrices[name][i][j]) for name, i, j in KEYS}
    if mutation == "coordinate":
        rows[MUTATED_ENTRY][MUTATED_COORDINATE] += 1
    return rows, triple


def write_reference(checkout: Path, out_file: Path, mutation: str) -> None:
    rows, triple = reference_rows(checkout, mutation)
    lines = [f"{name} {i} {j} {' '.join(str(v) for v in rows[name, i, j])}" for name, i, j in KEYS]
    out_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"compare_jordan_witness: the record's own scan stops at the triple {triple} of result.json at D = {DIM}")


def read_rows(path: Path) -> Rows:
    rows: Rows = {}
    keys = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        fields = line.split()
        key = (fields[0], int(fields[1]), int(fields[2]))
        keys.append(key)
        rows[key] = [int(v) for v in fields[3:]]
    if keys != KEYS or any(len(coordinates) != DIM for coordinates in rows.values()):
        raise ValueError(f"{path} does not hold the {len(KEYS)} entries of {DIM} coordinates in order")
    return rows


def compare(lean_path: Path, reference_path: Path) -> int:
    try:
        lean = read_rows(lean_path)
        reference = read_rows(reference_path)
    except (OSError, ValueError, IndexError) as error:
        print(f"compare_jordan_witness: {error}", file=sys.stderr)
        return 2
    differing = [key for key in KEYS if lean[key] != reference[key]]
    if differing:
        name, i, j = differing[0]
        index = next(c for c, (a, b) in enumerate(zip(lean[name, i, j], reference[name, i, j], strict=True)) if a != b)
        print(
            f"compare_jordan_witness: {len(differing)} of {len(KEYS)} entries differ; first {name}({i}, {j}) "
            f"coordinate {index}: Lean {lean[name, i, j][index]}, record {reference[name, i, j][index]}",
            file=sys.stderr,
        )
        return 1
    nonzero = sum(1 for key in KEYS if key[0] == "DEFECT" for v in lean[key] if v != 0)
    if nonzero == 0:
        print("compare_jordan_witness: the two sides of the identity agree, so the pair is no witness", file=sys.stderr)
        return 1
    print(
        f"compare_jordan_witness: {len(KEYS)} entries ({len(KEYS) * DIM} coordinates) agree in Lean and the record; "
        f"the difference of the two sides has {nonzero} nonzero coordinates"
    )
    return 0


def main() -> int:
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "cases":
        Path(args[1]).write_text(LEAN_PROGRAM, encoding="utf-8")
        return 0
    if len(args) in (3, 4) and args[0] == "reference" and (args[3:] or ["none"])[0] in ("none", "unit", "coordinate"):
        try:
            write_reference(Path(args[1]), Path(args[2]), args[3] if len(args) == 4 else "none")
        except (OSError, KeyError, AttributeError, ImportError) as error:
            print(f"compare_jordan_witness: {error!r}", file=sys.stderr)
            return 2
        except ValueError as error:
            print(f"compare_jordan_witness: {error}", file=sys.stderr)
            return 1
        return 0
    if len(args) == 3 and args[0] == "compare":
        return compare(Path(args[1]), Path(args[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
