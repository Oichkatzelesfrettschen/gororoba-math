"""Emit Lean input for a seventh Gram orbit, a timing sample or the final assembly."""

import argparse
import sys
from fractions import Fraction
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gram_seventh import SCALE  # noqa: E402
from gram_transfer import core, orbit, require, trace  # noqa: E402

NS = "CayleyDickson.Tower.Projection.Seventh"
ORBIT_COUNT = 43


def states(index: int) -> list[tuple[int, int]]:
    keys = sorted({orbit(core(p)) for p in permutations(range(7)) if len(core(p)) == 14})
    require(len(keys) == ORBIT_COUNT and 0 <= index < len(keys), "full orbit index")
    records: dict[tuple[int, ...], Fraction] = {}
    value, count = trace(keys[index], records)
    entries = []
    for forms, fraction in records.items():
        require(len(set(forms)) == len(forms) and all(0 < x < 256 for x in forms), "absolute forms")
        numerator = SCALE * fraction
        require(numerator.denominator == 1, "state denominator")
        entries.append((sum(1 << x for x in forms), numerator.numerator))
    entries.sort()
    require(all(abs(v) <= SCALE for _, v in entries), "digit numerator bound")
    require(len({s for s, _ in entries}) == count, "distinct state keys")
    require(entries[0] == (0, SCALE) and entries[-1][1] == SCALE * value, "terminal and root")
    return entries


def render(index: int, sample: int | None, baseline: bool, fused: bool = False) -> str:
    require(not (baseline and fused), "choose one control")
    require(sample is not None or not (baseline or fused), "controls are for samples only")
    checker = "Packed.test" if baseline else "Packed.fused" if fused else "Digit.check"
    entries = states(index)
    lines = [
        "import GororobaMath.CayleyDickson.GramDigitFold",
        "import GororobaMath.CayleyDickson.GramSixthData",
        "import GororobaMath.CayleyDickson.GramSeventhFold",
        "open CayleyDickson.Tower.Projection",
        f"namespace {NS}.Fold{index}",
    ]
    checks: list[tuple[str, str, str, int, bool]] = []

    def tree(rows: list[tuple[int, int]], depth: int) -> str:
        if not rows:
            return ".empty"
        mid = len(rows) // 2
        s, v = rows[mid]
        left = tree(rows[:mid], depth + 1)
        right = tree(rows[mid + 1 :], depth + 1)
        expr = f"(.node {left} {s} ({v}) {s.bit_count()} {right})"
        if depth > 6:
            return expr
        name = f"part{len(checks)}"
        lines.append(f"def {name} : Mask.Tree := {expr}")
        fork = depth < 6 and left != ".empty" and right != ".empty"
        checks.append((name, left, right, 1 if fork else len(rows), fork))
        return name

    top = tree(entries, 0)
    require(sum(size for _, _, _, size, _ in checks) == len(entries), "subtree coverage")
    lines += [
        f"def table := {top}",
        f"def check := {checker} (walk (representatives {index})) mask column table commonScale",
    ]
    if sample is not None:
        require(2 <= sample <= len(entries), "sample size")
        keys = [entries[i * (len(entries) - 1) // (sample - 1)][0] for i in range(sample)]
        lines += [
            f"example : root (representatives {index}) = {keys[-1]} := by decide +kernel",
            f"example : table.find {keys[-1]} = some (amounts {index}, {keys[-1].bit_count()}) := by decide +kernel",
            f"example : List.all {keys} check = true := by decide +kernel",
        ]
    else:
        for name, left, right, size, fork in checks:
            lines += [
                f"/-- Rows checked: {size} × 256. -/",
                f"theorem ok{name} : {name}.all check = true := by",
            ]
            if fork:
                lines.append(f"  exact Sixth.fork (by decide +kernel) ok{left} ok{right}")
            else:
                lines.append("  decide +kernel")
        lines += [
            f"theorem accepted : accepts (representatives {index}) (amounts {index}) table = true := by",
            "  rw [← numbered_accepts, fastAccepts, Bool.and_eq_true]",
            "  refine ⟨by decide +kernel, ?_⟩",
            f"  exact Digit.all_sound _ _ _ _ _ table ok{top}",
            "#print axioms accepted",
        ]
    return "\n".join([*lines, f"end {NS}.Fold{index}", ""])


def assembly() -> str:
    ids = range(ORBIT_COUNT)
    tables = ", ".join(f"Fold{i}.table" for i in ids)
    lines = [
        "import Mathlib.Tactic.FinCases",
        *(f"import GramFold{i}" for i in ids),
        "open CayleyDickson.Tower.Projection",
        f"namespace {NS}",
        f"def tables : Fin {ORBIT_COUNT} → Mask.Tree := ![{tables}]",
        "theorem tables_checked : Verified tables := by",
        "  intro i",
        "  fin_cases i",
        *(f"  · exact Fold{i}.accepted" for i in ids),
        "theorem seventh_value : moment = 5019681961 / 9035415 := moment_of_tables tables tables_checked",
        "open GramLimit MeasureTheory SphereMoment Filter",
        "open CayleyDickson.Tower",
        "theorem seventh_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}",
        "    (u : ∀ n : ℕ, Ω → Surface (Ambient n))",
        "    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n))) :",
        "    ∀ᵐ x ∂P, ∀ᶠ n in atTop,",
        "      1 / 10 ^ 154 ≤ (Finset.card {i | 43933 / 10000 <",
        "        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n :=",
        "  tail_of_tables tables tables_checked u law",
        "#print axioms seventh_value",
        "#print axioms seventh_tail",
        f"end {NS}",
    ]
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--orbit", type=int, choices=range(ORBIT_COUNT))
    mode.add_argument("--assemble", action="store_true")
    parser.add_argument("--sample", type=int)
    controls = parser.add_mutually_exclusive_group()
    controls.add_argument("--fused", action="store_true", help="sample the signed and population pair fold")
    controls.add_argument("--baseline", action="store_true", help="sample the separate sums with the same masks")
    args = parser.parse_args()
    if (args.baseline or args.fused) and args.sample is None:
        parser.error("--baseline and --fused require --sample")
    if args.assemble and args.sample is not None:
        parser.error("--sample requires --orbit")
    sys.stdout.write(assembly() if args.assemble else render(args.orbit, args.sample, args.baseline, args.fused))


if __name__ == "__main__":
    main()
