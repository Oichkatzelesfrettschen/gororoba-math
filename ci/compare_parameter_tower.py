"""Cases and comparison for ci/compare_parameter_tower.sh: ParamTower products against ZT.mul.

Usage:

    "$PYTHON" -I -B ci/compare_parameter_tower.py cases LEAN_FILE ROCQ_FILE ROCQ_MUTANT_FILE
    "$PYTHON" -I -B ci/compare_parameter_tower.py compare LEAN_OUTPUT ROCQ_OUTPUT

`cases` writes a Lean program that prints the coordinates of x * y in CayleyDickson.ParamTower over the
integers (GororobaMath.CayleyDickson.ParameterTower), a Rocq file that prints those of ZT.mul of
rocq/quantum/SplitDoublingTower.v on the same parameter vectors and factors, and a mutated Rocq
reference that reads the parameter vector in reverse order. The cases are seeded: at each level 1 to 5
six parameter vectors with entries from -3 to 3, zero included, and three pairs of integer vectors
with entries from -9 to 9 each. An element lists its coordinates first half first, the order of both
trees. `compare` exits 0 when both outputs hold the expected number of integers and agree, 1 on a
difference, and 2 when an output is unreadable.
"""

import random
import re
import sys
from pathlib import Path

LEVELS = (1, 2, 3, 4, 5)
VECTORS = 6
PAIRS = 3
SEED = 57
EXPECTED = VECTORS * PAIRS * sum(2**n for n in LEVELS)
INTS = re.compile(r"-?[0-9]+")

Case = tuple[int, list[int], list[int], list[int]]


def cases() -> list[Case]:
    rng = random.Random(SEED)  # noqa: S311 - reproducible test vectors, not secrets
    rows: list[Case] = []
    for n in LEVELS:
        for _ in range(VECTORS):
            gammas = [rng.randint(-3, 3) for _ in range(n)]
            for _ in range(PAIRS):
                x = [rng.randint(-9, 9) for _ in range(2**n)]
                y = [rng.randint(-9, 9) for _ in range(2**n)]
                rows.append((n, gammas, x, y))
    if not any(0 in gammas for _, gammas, _, _ in rows):
        raise SystemExit("the seeded parameter vectors hold no zero")
    return rows


def rocq_element(values: list[int]) -> str:
    if len(values) == 1:
        return f"({values[0]})"
    half = len(values) // 2
    return f"({rocq_element(values[:half])}, {rocq_element(values[half:])})"


def write_cases(lean_file: Path, rocq_file: Path, mutant_file: Path) -> None:
    rows = cases()
    lean = [
        "import GororobaMath.CayleyDickson.ParameterTower",
        "",
        "open CayleyDickson",
        "",
        "instance : StarRing Int := starRingOfComm",
        "instance : TrivialStar Int := ⟨fun _ => rfl⟩",
        "",
        "def build (g : Nat → Int) : (k : Nat) → List Int → ParamTower g k",
        "  | 0, l => (l.headD 0 : Int)",
        "  | k + 1, l => ParamTower.mk (build g k (l.take (2 ^ k))) (build g k (l.drop (2 ^ k)))",
        "",
        "def flat (g : Nat → Int) : (k : Nat) → ParamTower g k → List Int",
        "  | 0, x => [(show Int from x)]",
        "  | k + 1, ⟨a, b⟩ => flat g k a ++ flat g k b",
        "",
        "def product (k : Nat) (gs x y : List Int) : List Int :=",
        "  let g : Nat → Int := fun i => gs.getD i 0",
        "  flat g k (build g k x * build g k y)",
        "",
        "def main : IO Unit := do",
    ]
    lean += [f"  IO.println (product {n} {g} {x} {y})" for n, g, x, y in rows]
    lean_file.write_text("\n".join(lean) + "\n", encoding="utf-8")
    head = [
        "From Stdlib Require Import ZArith List.",
        "Require Import SplitDoublingTower.",
        "Import ListNotations.",
        "Open Scope Z_scope.",
        "",
    ]
    for path, reverse in ((rocq_file, False), (mutant_file, True)):
        lines = list(head)
        for n, g, x, y in rows:
            entries = "; ".join(f"({v})" for v in (g[::-1] if reverse else g))
            lines.append(
                f"Eval vm_compute in flat {n} (ZT.mul {n} (fun i => nth i [{entries}] 0) "
                f"{rocq_element(x)} {rocq_element(y)})."
            )
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def read_lean(path: Path) -> list[int]:
    return [int(token) for token in INTS.findall(path.read_text(encoding="utf-8"))]


def read_rocq(path: Path) -> list[int]:
    values: list[int] = []
    for block in re.findall(r"=\s(.*?)\n\s+:\s", path.read_text(encoding="utf-8"), re.DOTALL):
        values.extend(int(token) for token in INTS.findall(block))
    return values


def compare(lean_file: Path, rocq_file: Path) -> int:
    try:
        lean = read_lean(lean_file)
        rocq = read_rocq(rocq_file)
    except (OSError, ValueError) as error:
        print(f"compare_parameter_tower: {error}", file=sys.stderr)
        return 2
    if len(lean) != EXPECTED or len(rocq) != EXPECTED:
        print(
            f"compare_parameter_tower: expected {EXPECTED} values, Lean printed {len(lean)}, Rocq {len(rocq)}",
            file=sys.stderr,
        )
        return 2
    for index, (a, b) in enumerate(zip(lean, rocq, strict=True)):
        if a != b:
            print(f"compare_parameter_tower: value {index} differs: Lean {a}, Rocq {b}", file=sys.stderr)
            return 1
    print(f"compare_parameter_tower: {EXPECTED} coordinates agree in Lean and Rocq at levels 1 to {LEVELS[-1]}")
    return 0


def main() -> int:
    if len(sys.argv) == 5 and sys.argv[1] == "cases":
        write_cases(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
        return 0
    if len(sys.argv) == 4 and sys.argv[1] == "compare":
        return compare(Path(sys.argv[2]), Path(sys.argv[3]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
