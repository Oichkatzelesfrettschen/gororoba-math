"""Comparison of the three-plane digit split for ci/compare_three_plane.sh.

`compare SOURCE LEAN_OUTPUT P...` loads `three_plane_digits` from SOURCE, gororoba-quantum's
`gororoba_quantum/modular_echelon_gpu.py`, by extracting the function from its syntax tree, so
neither CUDA nor `modular_echelon` is imported. The modulus guard
`check_three_plane_modulus` is replaced by a no-op, so the moduli below the odd primes the
guard admits (p = 2) are compared too. It evaluates the function on every residue of each
modulus P and requires the digits (h, l, s) to equal the lines Lean printed for
`ThreePlane.split (ThreePlane.balance p v)`, one line "p v h l s" per residue. It then requires
the same comparison to reject a mutated reference, the split threshold 127 changed to 126.

Exit status: 0 agreement and the mutant rejected, 1 a difference or an accepted mutant, 2 a usage
error.
"""

import ast
import sys
from pathlib import Path

FUNCTION = "three_plane_digits"


class _Threshold(ast.NodeTransformer):
    """Changes the constant 127 of the comparison q + r > 127 to 126."""

    def visit_Compare(self, node: ast.Compare) -> ast.Compare:
        node.comparators = [
            ast.Constant(126) if isinstance(c, ast.Constant) and c.value == 127 else c for c in node.comparators
        ]
        return node


def load(source: Path, mutate: bool):
    """The function three_plane_digits of SOURCE, optionally with the mutated threshold."""
    import numpy as np

    tree = ast.parse(source.read_text(encoding="utf-8"))
    found = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == FUNCTION]
    if len(found) != 1:
        raise SystemExit(f"compare_three_plane: {source} defines {FUNCTION} {len(found)} times")
    function = found[0]
    if mutate:
        before = ast.dump(function)
        function = _Threshold().visit(function)
        if ast.dump(function) == before:
            raise SystemExit("compare_three_plane: the mutation found no threshold 127")
    module = ast.Module(body=[function], type_ignores=[])
    ast.fix_missing_locations(module)
    namespace = {
        "np": np,
        "check_three_plane_modulus": lambda p: None,
        "__builtins__": __builtins__,
    }
    exec(compile(module, str(source), "exec"), namespace)  # noqa: S102 - one extracted function
    return namespace[FUNCTION]


def python_lines(function, moduli: list[int]) -> list[str]:
    import numpy as np

    lines = []
    for p in moduli:
        residues = np.arange(p, dtype=np.int64)
        h, lo, s = function(residues, p)
        for v in range(p):
            lines.append(f"{p} {v} {int(h[v])} {int(lo[v])} {int(s[v])}")
    return lines


def main() -> int:
    if len(sys.argv) < 5 or sys.argv[1] != "compare":
        print("usage: compare_three_plane.py compare SOURCE LEAN_OUTPUT P...", file=sys.stderr)
        return 2
    source = Path(sys.argv[2])
    lean = Path(sys.argv[3]).read_text(encoding="utf-8").splitlines()
    moduli = [int(a) for a in sys.argv[4:]]
    reference = python_lines(load(source, mutate=False), moduli)
    if len(lean) != len(reference):
        print(
            f"compare_three_plane: Lean printed {len(lean)} lines, Python {len(reference)}",
            file=sys.stderr,
        )
        return 1
    differences = [(a, b) for a, b in zip(lean, reference, strict=True) if a != b]
    if differences:
        lean_line, python_line = differences[0]
        print(
            f"compare_three_plane: {len(differences)} residues differ; first Lean "
            f"'{lean_line}', Python '{python_line}'",
            file=sys.stderr,
        )
        return 1
    mutant = python_lines(load(source, mutate=True), moduli)
    caught = sum(1 for a, b in zip(lean, mutant, strict=True) if a != b)
    if caught == 0:
        print("compare_three_plane: the mutated reference agrees with Lean", file=sys.stderr)
        return 1
    print(
        f"compare_three_plane: {len(lean)} residues of p in {moduli} agree; "
        f"the threshold-126 mutant differs on {caught}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
