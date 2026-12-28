"""Cases and comparison for ci/compare_twist_phase.sh: TwistPhaseReadout.lean vs gororoba-quantum.

Usage:

    "$PYTHON" -I -B ci/compare_twist_phase.py cases LEAN_FILE
    "$PYTHON" -I -B ci/compare_twist_phase.py reference QUANTUM_CHECKOUT OUT_FILE [sign | entry]
    "$PYTHON" -I -B ci/compare_twist_phase.py compare LEAN_OUTPUT REFERENCE_OUTPUT

`cases` writes a Lean program evaluating `probeVec`, `probZero`, `probPlus`, `probMinus`, `twMul`,
`idPureTwist`, `negIdPureTwist`, `q1Twist`, `q3Twist`, and `qindTwist` of
`lean/GororobaMath/CayleyDickson/TwistPhaseReadout.lean` over `ℚ`.
`reference` evaluates the same quantities via `scripts/a5_twist_phase_reference.py` and
`scripts/a5_twist_moments.py` in `QUANTUM_CHECKOUT`. Mutation `sign` negates `sigma` on column 10
of `qind`; mutation `entry` adds 1 to coordinate 10 of `w` on column 10 of `id`.
`compare` exits 0 on exact agreement, 1 on any mismatch, and 2 on unreadable or malformed input."""

from __future__ import annotations

import importlib.util
import sys
import types
from fractions import Fraction
from pathlib import Path

GRAM_UNITS = (1, 2, 10, 15, 31)
REFLECTED_UNIT = 10

LEAN_PROGRAM = """import GororobaMath.CayleyDickson.TwistPhaseReadout

open CayleyDickson CayleyDickson.Tower

def fmtRat (q : ℚ) : String :=
  if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

def probePair (k : Nat) : Nat × Nat × Int :=
  let a := (List.range 31).map (· + 1) |>.find? (fun i => let b := i ^^^ k; b != 0 && b != i)
    |>.getD 1
  let b := a ^^^ k
  let s := sign 5 (BitVec.ofNat 5 a) (BitVec.ofNat 5 b)
  (a, b, s)

def runTwist (name : String) (Q : Tower ℚ 5 →ₗ[ℚ] Tower ℚ 5) : IO Unit := do
  for k in (List.range 31).map (· + 1) do
    let (a, b, s) := probePair k
    let abv := BitVec.ofNat 5 a
    let bbv := BitVec.ofNat 5 b
    let w := probeVec Q abv bbv
    let p0 := probZero w
    let mut vals : List String := []
    for l in (List.range 31).map (· + 1) do
      let lbv := BitVec.ofNat 5 l
      let reading := -(probPlus w lbv - probMinus w lbv) / (2 * (s : ℚ) * p0)
      vals := vals ++ [fmtRat reading]
    IO.println s!"COL {name} {k} {a} {b} {s} {" ".intercalate vals}"
  let mut grams : List String := []
  for u in [1, 2, 10, 15, 31] do
    let ubv := BitVec.ofNat 5 u
    let mut tot : ℚ := 0
    for m in List.range 32 do
      let mbv := BitVec.ofNat 5 m
      let p := twMul Q (e ℚ 5 ubv) (e ℚ 5 mbv)
      tot := tot + dot 5 p p
    grams := grams ++ [fmtRat (tot / 4)]
  IO.println s!"GRAM {name} {" ".intercalate grams}"
  let w10 := probeVec Q 1#5 11#5
  let n10 := dot 5 w10 w10
  let mut ints : List String := []
  for i in List.range 32 do
    let c := dot 5 w10 (e ℚ 5 (BitVec.ofNat 5 i))
    ints := ints ++ [fmtRat (c * c / n10)]
  IO.println s!"INT {name} {" ".intercalate ints}"
  let contrast := probPlus w10 10#5 - probMinus w10 10#5
  IO.println s!"CONTRAST {name} {fmtRat contrast}"

def main : IO Unit := do
  runTwist "id" (idPureTwist ℚ)
  runTwist "neg_id" (negIdPureTwist ℚ)
  runTwist "q1" (q1Twist ℚ)
  runTwist "q3" (q3Twist ℚ)
  runTwist "qind" (qindTwist ℚ)
"""


def fmt_frac(value: Fraction) -> str:
    return f"{value.numerator}" if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def load_reference_module(checkout: Path) -> tuple[types.ModuleType, types.ModuleType]:
    # a5_twist_moments imports sympy and flint at module top level for its rank/Sturm
    # paths, neither of which is touched by twist_matrix/twisted_product/unit.
    if importlib.util.find_spec("flint") is None:
        flint_stub = types.ModuleType("flint")
        for attr in ("fmpq", "fmpq_poly", "fmpz_mat"):
            setattr(flint_stub, attr, object)
        sys.modules["flint"] = flint_stub
    if importlib.util.find_spec("sympy") is None:
        sys.modules["sympy"] = types.ModuleType("sympy")
    sys.path.insert(0, str(checkout / "scripts"))
    sys.path.insert(0, str(checkout / "gororoba_quantum"))
    spec_pr = importlib.util.spec_from_file_location(
        "a5_twist_phase_reference", checkout / "scripts" / "a5_twist_phase_reference.py"
    )
    if spec_pr is None or spec_pr.loader is None:
        raise OSError(f"cannot load {checkout / 'scripts' / 'a5_twist_phase_reference.py'}")
    pr = importlib.util.module_from_spec(spec_pr)
    sys.modules[spec_pr.name] = pr
    spec_pr.loader.exec_module(pr)
    tm = sys.modules["a5_twist_moments"]
    return pr, tm


def write_reference(checkout: Path, out_file: Path, mutation: str) -> None:
    pr, tm = load_reference_module(checkout)
    twists = [
        ("id", tm.twist_matrix("scalar:1")),
        ("neg_id", tm.twist_matrix("scalar:-1")),
        ("q1", tm.twist_matrix("q1")),
        ("q3", tm.twist_matrix("q3")),
        ("qind", tm.twist_matrix("qind")),
    ]
    lines: list[str] = []
    for name, q_mat in twists:
        for k in range(1, 32):
            a, b, sigma = pr.probe_pair(k)
            w, _ = pr.column_product(q_mat, k)
            used_sigma = -sigma if (mutation == "sign" and name == "qind" and k == REFLECTED_UNIT) else sigma
            used_w = [
                c + 1 if (mutation == "entry" and name == "id" and k == REFLECTED_UNIT and idx == REFLECTED_UNIT) else c
                for idx, c in enumerate(w)
            ]
            col = pr.read_column(used_w, used_sigma)
            lines.append(f"COL {name} {k} {a} {b} {sigma} {' '.join(fmt_frac(v) for v in col)}")
        grams = [pr.gram_value((q_mat, u)) for u in GRAM_UNITS]
        lines.append(f"GRAM {name} {' '.join(fmt_frac(v) for v in grams)}")
        w10, _ = pr.column_product(q_mat, REFLECTED_UNIT)
        used_w10 = [
            c + 1 if (mutation == "entry" and name == "id" and idx == REFLECTED_UNIT) else c
            for idx, c in enumerate(w10)
        ]
        ints = pr.intensities(used_w10)
        lines.append(f"INT {name} {' '.join(fmt_frac(v) for v in ints)}")
        _, plus, minus = pr.probabilities(used_w10, REFLECTED_UNIT)
        lines.append(f"CONTRAST {name} {fmt_frac(plus - minus)}")
    out_file.write_text("\n".join(lines) + "\n", encoding="utf-8")


def compare(lean_path: Path, ref_path: Path) -> int:
    try:
        lean_lines = [line.strip() for line in lean_path.read_text(encoding="utf-8").splitlines() if line.strip()]
        ref_lines = [line.strip() for line in ref_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    except OSError as error:
        print(f"compare_twist_phase: {error}", file=sys.stderr)
        return 2
    expected_lines = 5 * (31 + 3)
    if len(lean_lines) != expected_lines or len(ref_lines) != expected_lines:
        print(
            f"compare_twist_phase: expected {expected_lines} lines, got Lean {len(lean_lines)}, ref {len(ref_lines)}",
            file=sys.stderr,
        )
        return 2
    diffs = [(i + 1, a, b) for i, (a, b) in enumerate(zip(lean_lines, ref_lines, strict=True)) if a != b]
    if diffs:
        line_no, a, b = diffs[0]
        print(
            f"compare_twist_phase: {len(diffs)} of {expected_lines} rows differ; first line {line_no}: "
            f"Lean `{a[:60]}`, ref `{b[:60]}`",
            file=sys.stderr,
        )
        return 1
    print(
        f"compare_twist_phase: all {expected_lines} rows (4805 column entries across I/-I/q1/q3/qind, "
        f"25 unit Gram traces, 160 intensities, 5 contrasts) agree between Lean and gororoba-quantum"
    )
    return 0


def main() -> int:
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "cases":
        try:
            Path(args[1]).write_text(LEAN_PROGRAM, encoding="utf-8")
        except OSError as error:
            print(f"compare_twist_phase: {error}", file=sys.stderr)
            return 2
        return 0
    if len(args) in (3, 4) and args[0] == "reference" and (args[3:] or ["none"])[0] in ("none", "sign", "entry"):
        try:
            write_reference(Path(args[1]), Path(args[2]), args[3] if len(args) == 4 else "none")
        except (OSError, KeyError, AttributeError, ImportError) as error:
            print(f"compare_twist_phase: {error!r}", file=sys.stderr)
            return 2
        return 0
    if len(args) == 3 and args[0] == "compare":
        return compare(Path(args[1]), Path(args[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
