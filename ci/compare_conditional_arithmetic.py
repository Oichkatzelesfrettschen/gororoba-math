"""Compare exact Python witnesses with Lean and reject mutated references.

Run on demand with GOROROBA_QUANTUM pointing at the quantum checkout whose
conditional_arithmetic.py is under review. The Lean module must already be built.
This check reads another repository and belongs to no admission workflow.
"""

from __future__ import annotations

import copy
import importlib
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace


def _natural(value: int) -> str:
    if type(value) is not int or value < 0:
        raise ValueError("reference count must be a nonnegative integer")
    return str(value)


def _rational(value: object) -> str:
    number = Fraction(str(value))
    return f"({number.numerator} / {number.denominator} : Rat)"


def comparison_source(reference: SimpleNamespace) -> tuple[str, list[str]]:
    """Render exact representative values and sums of the actual supplied vectors.

    The ten fixed rational equalities use kernel reduction. Their three norm
    equalities share the small witness whose 15.4 ms profile the Lean module
    records; the whole comparison command records its wall time separately.
    """
    add, mul = reference.saturated_tables()
    reference.check_semiring_tables(add, mul)
    header = """import GororobaMath.Algebra.ConditionalArithmetic
open ConditionalArithmetic

def representative : SaturatedCount → Nat
  | .zero => 0
  | .one => 1
  | .many => 2
"""
    statements: list[str] = []
    for n in range(17):
        statements.append(
            f"example : representative (SaturatedCount.fromNat {n}) = {_natural(reference.saturate(n))} := by decide"
        )
    for a in range(3):
        for b in range(3):
            for operation, table in (("+", add), ("*", mul)):
                statements.append(
                    f"example : representative (SaturatedCount.fromNat {a} {operation} "
                    f"SaturatedCount.fromNat {b}) = {_natural(table[a][b])} := by decide"
                )
    for a in range(9):
        for b in range(9):
            statements.append(
                f"example : combine ({a} : Nat) {b} = {_natural(reference.combine_counts(a, b))} := by decide"
            )
    gram = reference.exact_witnesses()["gram"]
    first, second = gram["u"], gram["v"]
    if len(first) != 4 or len(second) != 4 or len(gram["squared_norms"]) != 2:
        raise ValueError("the rational witness requires two vectors of four coordinates")
    u, v = tuple(map(_rational, first)), tuple(map(_rational, second))
    sums = tuple(f"({a} + {b})" for a, b in zip(u, v, strict=True))
    sum_norm = f"(normSq4 {' '.join(sums)})"
    for vector, expected in (
        (u, gram["squared_norms"][0]),
        (v, gram["squared_norms"][1]),
        (sums, gram["squared_norm_of_sum"]),
    ):
        statements.append(f"example : normSq4 {' '.join(vector)} = {_rational(expected)} := by decide +kernel")
    overlap = "(" + " + ".join(f"{a} * {b}" for a, b in zip(u, v, strict=True)) + ")"
    statements.append(f"example : {overlap} = {_rational(gram['overlap'])} := by decide +kernel")
    statements.append(f"example : 2 * {overlap} = {_rational(gram['cross_term'])} := by decide +kernel")
    probabilities = gram["normalized_probabilities"]
    if len(probabilities) != 4:
        raise ValueError("the normalized witness requires four probabilities")
    for coordinate, probability in zip(sums, probabilities, strict=True):
        statements.append(
            f"example : {coordinate} * {coordinate} / {sum_norm} = {_rational(probability)} := by decide +kernel"
        )
    reported_total = "(" + " + ".join(map(_rational, probabilities)) + ")"
    statements.append(
        f"example : {reported_total} = {_rational(gram['probability_sum'])} ∧ "
        f"{_rational(gram['probability_sum'])} = 1 := by decide +kernel"
    )
    return header + "\n".join(statements) + "\n", statements


def reference_mutants(reference: SimpleNamespace) -> list[tuple[str, SimpleNamespace, str]]:
    """Corrupt outputs before the same renderer used for the accepted reference."""

    def replacement(**changes: object) -> SimpleNamespace:
        return SimpleNamespace(**(vars(reference) | changes))

    def orthogonal_gram() -> dict[str, object]:
        record = copy.deepcopy(reference.exact_witnesses())
        record["gram"]["v"] = ["0", "1", "0", "0"]
        return record

    def different_addition() -> tuple[object, object]:
        _, multiplication = reference.saturated_tables()
        return tuple(tuple(max(a, b) for b in range(3)) for a in range(3)), multiplication

    return [
        (
            "NoncanonicalCount",
            replacement(saturate=lambda n: 5 if n == 5 else reference.saturate(n)),
            "example : representative (SaturatedCount.fromNat 5) =",
        ),
        (
            "ChangedInteraction",
            replacement(combine_counts=lambda a, b: reference.combine_counts(a, b) + int((a, b) == (1, 1))),
            "example : combine (1 : Nat) 1 =",
        ),
        (
            "OrthogonalGram",
            replacement(exact_witnesses=orthogonal_gram),
            "example : normSq4 ((",
        ),
        (
            "ChangedSaturationAddition",
            replacement(saturated_tables=different_addition),
            "example : representative (SaturatedCount.fromNat 1 + SaturatedCount.fromNat 1)",
        ),
    ]


def main() -> int:
    configured = os.environ.get("GOROROBA_QUANTUM")
    if not configured:
        raise SystemExit("GOROROBA_QUANTUM must name the quantum checkout")
    quantum = Path(configured).resolve()
    if not (quantum / "gororoba_quantum" / "conditional_arithmetic.py").is_file():
        raise SystemExit("GOROROBA_QUANTUM has no conditional_arithmetic.py")
    sys.path.insert(0, str(quantum / "gororoba_quantum"))
    module = importlib.import_module("conditional_arithmetic")
    reference = SimpleNamespace(
        **{
            name: getattr(module, name)
            for name in ("saturate", "saturated_tables", "check_semiring_tables", "combine_counts", "exact_witnesses")
        }
    )
    lean_root = Path(__file__).resolve().parents[1] / "lean"
    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("lake must resolve to the pinned Lean toolchain")
    # The executable is resolved above; all arguments are fixed, without a shell.
    subprocess.run(  # noqa: S603
        [lake, "build", "--no-build", "GororobaMath.Algebra.ConditionalArithmetic"],
        cwd=lean_root,
        check=True,
        timeout=120,
    )
    with tempfile.TemporaryDirectory(prefix="conditional-arithmetic-") as temporary:
        command = [lake, "env", "lean", "-DwarningAsError=true"]
        source, statements = comparison_source(reference)
        count = len(statements)
        cases = [("Reference", source, True)]
        refutations: list[str] = []
        for name, mutant, selector in reference_mutants(reference):
            mutated_source, mutated_statements = comparison_source(mutant)
            if len(mutated_statements) != count:
                raise SystemExit("a mutant changed the comparison coverage")
            selected = [statement for statement in mutated_statements if statement.startswith(selector)]
            if len(selected) != 1:
                raise SystemExit(f"the {name} refutation must select exactly one comparison")
            proposition = selected[0].removeprefix("example : ").rsplit(" := by ", 1)[0]
            refutations.append(f"example : ¬ ({proposition}) := by decide +kernel")
            cases.append((name, mutated_source, False))
        # False rational goals can produce opaque reduction diagnostics. Proving
        # each selected negation in the kernel establishes semantic rejection
        # independently of diagnostic wording or an incidental compiler error.
        header = source.split("example : ", 1)[0]
        cases.append(("Refutations", header + "\n".join(refutations) + "\n", True))
        for name, contents, should_pass in cases:
            path = Path(temporary) / f"{name}.lean"
            path.write_text(contents, encoding="utf-8")
            # The executable is resolved above and each source is generated in private scratch.
            result = subprocess.run(  # noqa: S603
                [*command, str(path)], cwd=lean_root, text=True, capture_output=True, timeout=120
            )
            if should_pass and result.returncode:
                raise SystemExit(result.stdout + result.stderr)
            if not should_pass:
                if result.returncode == 0:
                    raise SystemExit(f"the {name} reference mutant was accepted")
    print(
        f"conditional arithmetic: {count} exact Python-to-Lean comparisons; "
        f"{len(refutations)} reference mutants refuted"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
