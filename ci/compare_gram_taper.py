"""Check exact taper values on both sides of the singular threshold and at equality.

Run with GOROROBA_QUANTUM set to the reference checkout. The digest binds
the only Python function evaluated from that checkout. Each prover receives
eight point masses, a second scale and a case with an incorrect numerator.
"""

import ast
import hashlib
import os
import shutil
import subprocess
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "docs/evidence/cd-gram-tail/gram_tail_bounds.py"
SHA = "0aefc49ab16ca0dc82295ef079993233adabcf79331eb3b36b5b9d7f9b840f06"


def reference() -> dict[tuple[int, int, int], Fraction]:
    if not (checkout := os.environ.get("GOROROBA_QUANTUM")):
        raise SystemExit("set GOROROBA_QUANTUM to the reference checkout")
    root = Path(checkout).resolve(strict=True)
    path = (root / SOURCE).resolve(strict=True)
    if not path.is_relative_to(root):
        raise SystemExit("reference escaped the checkout")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise SystemExit("unexpected Gram tail reference digest")
    (func,) = (f for f in ast.parse(raw).body if isinstance(f, ast.FunctionDef) and f.name == "coefficient")
    env = {
        "__builtins__": {},
        "int": int,
        "list": list,
        "range": range,
        "sum": sum,
        "F": Fraction,
        "comb": comb,
        "factorial": factorial,
    }
    # Only the named function from the digest-checked source enters this namespace.
    exec(compile(ast.Module(body=[func], type_ignores=[]), SOURCE, "exec"), env)  # noqa: S102
    return {(1, 8, s): env["coefficient"](1, [Fraction(s ** (2 * i)) for i in range(8)]) for s in range(8)}


def check(work: Path, cases: dict[tuple[int, int, int], Fraction], mutant: bool, lake: str, rocq_bin: str) -> None:
    lean = "import GororobaMath.CayleyDickson.GramApproximation\nopen GramLimit\n"
    rocq = """From Stdlib Require Import Reals Lra Lia Arith.Factorial.
Require Import GramTaper.
Import PairedTerms.
Open Scope R_scope.
"""
    for (t, k, s), a in cases.items():
        num = a.numerator + int(mutant)
        lean += f"""example : tapered {k} {t} (2+{s}) + tapered {k} {t} (2-{s}) = ({num}:ℝ)/{a.denominator} := by
  rw [tapered_eq _ _ _ (by norm_num), tapered_eq _ _ _ (by norm_num)]
  norm_num [Finset.sum_range_succ, Nat.factorial]
"""
        rocq += f"""Goal sum_f_R0 (coeff (fun i => ({s}*{s})^i) {t}) {k - 1} = {num}/{a.denominator}.
Proof.
  assert (ht : 0 < {t}) by lra.
  rewrite <- (point_mass {t} {s} ht).
  unfold integrated, weight.
  cbn [sum_f_R0].
  repeat rewrite integral_term by exact ht.
  cbn [Nat.mul Nat.add].
  repeat rewrite fact_simpl.
  repeat rewrite mult_INR.
  cbn [fact]. simpl INR.
  field.
Qed.
"""
    name = "Changed" if mutant else "Reference"
    (work / f"{name}.lean").write_text(lean)
    (work / f"{name}.v").write_text(rocq)
    for cmd, where, marker in (
        ([lake, "env", "lean", "-DwarningAsError=true", str(work / f"{name}.lean")], ROOT / "lean", "⊢ False"),
        ([rocq_bin, "compile", f"{name}.v"], work, "not a valid field equation"),
    ):
        result = subprocess.run(  # noqa: S603 -- fixed proof tools and generated filenames
            cmd, cwd=where, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300
        )
        if (mutant and (result.returncode <= 0 or marker not in result.stdout)) or (not mutant and result.returncode):
            raise SystemExit(f"{cmd[0]} unexpected result for {name}\n{result.stdout}")


def main() -> None:
    cases = reference()
    lake, rocq = shutil.which("lake"), shutil.which("rocq")
    if not lake or not rocq:
        raise SystemExit("lake and rocq are required")
    subprocess.run(  # noqa: S603 -- fixed Lake build target
        [lake, "build", "--wfail", "GororobaMath.CayleyDickson.GramApproximation"], cwd=ROOT / "lean", check=True
    )
    with TemporaryDirectory() as folder:
        work = Path(folder)
        (work / "GramTaper.v").write_bytes((ROOT / "rocq/quantum/GramTaper.v").read_bytes())
        subprocess.run([rocq, "compile", "GramTaper.v"], cwd=work, check=True)  # noqa: S603 -- fixed input
        # With two terms, t=2 and s=3 the direct integral gives 4 - 8*(125-1)/72.
        cases[2, 2, 3] = 4 - Fraction(8 * (125 - 1), 72)
        check(work, cases, False, lake, rocq)
        check(work, {(1, 8, 2): cases[1, 8, 2]}, True, lake, rocq)
    print(
        f"Gram taper matches {SOURCE} sha256 {SHA} at 0 through 7. "
        "The two-term scale-two check passes. Both provers reject the mutation."
    )


if __name__ == "__main__":
    main()
