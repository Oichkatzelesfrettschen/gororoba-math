"""The structure constants of built() of scripts/cd_doubling_formulas.py, in the format of lean/audit/DoublingSequenceTable.lean.

Usage: GOROROBA_QUANTUM=PATH "$PYTHON" ci/compare_doubling_sequences.py [--mutate] SEQ...
Each SEQ is a word in the digits 0 to 3, indices into DOUBLINGS of that script. --mutate negates the
first nonzero constant of the first sequence, the known-bad input of the comparison.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.environ["GOROROBA_QUANTUM"], "scripts"))
sys.path.insert(0, os.path.join(os.environ["GOROROBA_QUANTUM"], "gororoba_quantum"))
import cd_doubling_formulas as cdf  # noqa: E402

args = sys.argv[1:]
mutate = bool(args) and args[0] == "--mutate"
if mutate:
    args = args[1:]
names = list(cdf.DOUBLINGS)
for index, word in enumerate(args):
    t, _ = cdf.built(tuple(names[int(c)] for c in word))
    if mutate and index == 0:
        i, j, k = next((i, j, k) for i in range(len(t)) for j in range(len(t)) for k in range(len(t)) if t[i, j, k])
        t = t.copy()
        t[i, j, k] = -t[i, j, k]
    print(f"seq {word}")
    for p in range(len(t)):
        for q in range(len(t)):
            print(" ".join([str(p), str(q)] + [str(int(v)) for v in t[p, q]]))
