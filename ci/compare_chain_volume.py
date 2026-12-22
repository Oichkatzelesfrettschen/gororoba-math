"""Cases and comparison for ci/compare_chain_volume.sh: `Tower.chainAct` against `chain_volume_element`.

Usage:

    "$PYTHON" -I ci/compare_chain_volume.py cases LEAN_FILE
    "$PYTHON" -I ci/compare_chain_volume.py reference QUANTUM_CHECKOUT OUT_FILE [mutate]
    "$PYTHON" -I ci/compare_chain_volume.py compare LEAN_OUTPUT REFERENCE_OUTPUT

`cases` writes a Lean program that prints one line per basis index x of the 128-dimensional tower: x, the
sign of `chainAct x` as 1 or -1, and its index.

`reference` runs `chain_volume_element` of gororoba-quantum's `scripts/gpt_ada_crosswalk_checks.py`, whose
own checks then hold, records the units it passes to `integer_left`, multiplies those matrices in the same
order and prints the sign and row of the single nonzero entry of each column. `mutate` negates column 5 of
the first factor.

`compare` exits 0 when both files agree, 1 on the first differing line, and 2 when a file is unreadable or
does not hold 128 lines.
"""

import importlib.util
import sys
from pathlib import Path

DIM = 128
CHECKS = Path("scripts/gpt_ada_crosswalk_checks.py")

LEAN = """import GororobaMath.CayleyDickson.ChainVolumeElement

open CayleyDickson Tower

def main : IO Unit := do
  for x in List.range 128 do
    let s := chainAct (BitVec.ofNat 7 x)
    IO.println s!"{x} {if s.1 then "-1" else "1"} {s.2.toNat}"
"""


def write_reference(checkout: Path, out_file: Path, mutate: bool) -> None:
    spec = importlib.util.spec_from_file_location("gpt_ada_crosswalk_checks", checkout / CHECKS)
    if spec is None or spec.loader is None:
        raise OSError(f"cannot load {checkout / CHECKS}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    factors = []
    original = module.integer_left

    def recorded(dim: int, unit: int):
        matrix = original(dim, unit)
        factors.append(matrix.copy())
        return matrix

    module.integer_left = recorded
    module.chain_volume_element()
    if not factors or any(factor.shape != (DIM, DIM) for factor in factors):
        raise ValueError("chain_volume_element composed no 128-dimensional factor")
    if mutate:
        factors[0][:, 5] *= -1
    omega = factors[0]
    for factor in factors[1:]:
        omega = omega @ factor
    lines = []
    for x in range(DIM):
        rows = [r for r in range(DIM) if omega[r, x] != 0]
        if len(rows) != 1:
            raise ValueError(f"column {x} holds {len(rows)} nonzero entries")
        lines.append(f"{x} {int(omega[rows[0], x])} {rows[0]}")
    out_file.write_text("\n".join(lines) + "\n", encoding="utf-8")


def compare(lean_file: Path, reference_file: Path) -> int:
    lean = lean_file.read_text(encoding="utf-8").splitlines()
    reference = reference_file.read_text(encoding="utf-8").splitlines()
    if len(lean) != DIM or len(reference) != DIM:
        print(f"compare_chain_volume: expected {DIM} lines, read {len(lean)} and {len(reference)}", file=sys.stderr)
        return 2
    for index, (a, b) in enumerate(zip(lean, reference, strict=True)):
        if a != b:
            print(f"compare_chain_volume: index {index}: Lean {a}, reference {b}", file=sys.stderr)
            return 1
    print(f"compare_chain_volume: {DIM} indices agree")
    return 0


def main() -> int:
    arguments = sys.argv[1:]
    try:
        if len(arguments) == 2 and arguments[0] == "cases":
            Path(arguments[1]).write_text(LEAN, encoding="utf-8")
            return 0
        if arguments[:1] == ["reference"] and (len(arguments) == 3 or arguments[3:] == ["mutate"]):
            write_reference(Path(arguments[1]), Path(arguments[2]), len(arguments) == 4)
            return 0
        if len(arguments) == 3 and arguments[0] == "compare":
            return compare(Path(arguments[1]), Path(arguments[2]))
    except (OSError, ValueError, AttributeError, ImportError, AssertionError) as error:
        print(f"compare_chain_volume: {error}", file=sys.stderr)
        return 2
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
