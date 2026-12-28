# Brief: when elimination over the wheel of a field stays finite, and which error it returns

Read first: (the reviewed worktree)/AGENTS.md, then (the reviewed worktree)/docs/statements-and-proofs.md. Work read-only: change no file, start no job, build nothing, spawn no subagent. Git and text reads only.

Material: the worktree (the reviewed worktree) (branch linear-algebra/wheel-elimination), `git diff origin/main...HEAD`: lean/GororobaMath/LinearAlgebra/WheelElimination.lean, lean/GororobaMath/LinearAlgebra/WheelZeroPivot.lean, lean/GororobaMath.lean, ci/compare_wheel_elimination.sh, ci/compare_wheel_elimination.py.

Both modules build under `lake build --wfail`, their axioms are propext, Classical.choice and Quot.sound, and leanchecker replays them. So a proof is not in question; whether each STATEMENT says what its text says is.

The loop the definition mirrors (gororoba-quantum gororoba_quantum/wheel_algebra.py, `solve`):

```python
def solve(matrix: Sequence[Sequence[Fraction | int]], rhs: Sequence[Fraction | int]) -> list[Wheel]:
    """Gaussian elimination in natural pivot order over wheel elements, then back substitution."""
    n = len(rhs)
    m = [[Wheel(v) for v in row] for row in matrix]
    v = [Wheel(value) for value in rhs]
    for c in range(n):
        pivot = m[c][c].inv()
        for i in range(c + 1, n):
            factor = m[i][c] * pivot
            for j in range(c, n):
                m[i][j] = m[i][j] - factor * m[c][j]
            v[i] = v[i] - factor * v[c]
    x = [ZERO] * n
    for i in reversed(range(n)):
        total = v[i]
        for j in range(i + 1, n):
            total = total - m[i][j] * x[j]
        x[i] = total * m[i][i].inv()
    return x```

## Claims under review (each is a claim; justify or falsify it)

1. `solve` in WheelElimination.lean is that loop: the same pivot order, column range, right-side update, and order of subtraction in back substitution. Falsifier: an index, a range or an operand order that differs.
2. `Wheel` is the wheel of fractions of the field: pairs modulo nonzero scaling, reciprocal by swapping. Falsifier: a pair the relation identifies or separates wrongly, or an operation that disagrees with Carlstroem's definition.
3. `isFinite_solve_iff`, `solve_eq`, `solve_eq_iff` and `not_isFinite_solve` say: every component is finite exactly when every leading principal minor is nonzero, the output is then the unique solution, and otherwise no component is finite. Falsifier: a hypothesis the prose omits, a size (n = 0, n = 1) or a characteristic at which statement and prose part.
4. WheelZeroPivot.lean splits the second case: first zero pivot before the last index gives bottom everywhere; at the last index a consistent system gives bottom everywhere and an inconsistent one gives infinity in the last component; some component is infinity exactly in that last case. Falsifier: a small system over Q or F_2 computed by hand that contradicts a stated theorem.
5. `FirstZeroMinor A k` (0-based index k, minor of order k + 1) means what its docstring says, and `firstZeroMinor_iff_pivot` holds for every right side. Falsifier: an off-by-one between index and order.
6. The docstrings and the crosswalk claim no more than the theorems. Falsifier: a sentence wider than its declaration.
7. The comparison script rejects a wrong reference. Falsifier: a mutation of the loop that its inputs cannot see.

Name defects with file:line, rank them by consequence, tie every claim to a file:line or a worked example, and print the report as your answer in under 120 lines.
