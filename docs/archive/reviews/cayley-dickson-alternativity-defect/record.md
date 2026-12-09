# Review record: Gram-matrix form of the alternativity defect (pull request 197)

Branch `cayley-dickson-alternativity-defect`. Head under local review: ec672f671. The commit that adds this record
also adds the domain d >= 8 to the statement of ledger row
`gororoba-quantum:docs/evidence/cd-random-defect-spectral/README.md:17#alternativity defect moment`.

## Reviewers (tier T3, standing pair on one brief with gororoba-quantum pull request 1204)

- `codex` on gpt-daybreak-blue-latest at high effort, read-only. Finding: the three theorems match their
  docstrings, and the `partial` status of the ledger row is correct.
- `agy` on gemini-4-neon-high, read-only. Finding: the theorems are proved by line-by-line audit; the sign convention
  `Tower.negSign` matches the four branches of `cd_core.cd_sign`; two hygiene items and the merge order below.
- The Advisor last, over both repositories.

## Findings and resolutions

| Finding | Class | Resolution |
|---|---|---|
| `mulLeft_mul_self_sub_mulLeft`, `toMatrix_mulLeft_mul_self_sub_mulLeft` and `trace_transpose_mul_toMatrix_mulLeft` hold at every level over a commutative ring with trivial star | read from source (both) | no change |
| The ledger statement is false at d = 1 without a domain: (d-2)(d-4)(d-8)/(d^2(d+2)) = -7 there | read from source (both, through the quantum record) | fixed in the commit that adds this record |
| `QUANTUM_DEFECT` pins d48a5ab3e, a commit of an open gororoba-quantum pull request | read from source (agy) | boundary: a merge-commit landing of pull request 1204 keeps the commit reachable; this pull request merges after it |
| Commit 7f952568a omits the proof-evidence sentence and writes `dot a a - L_(star a) L_a` without `• 1` | read from source (agy) | boundary: history stays as pushed; the pull-request body carries the build and axiom evidence |
| The pull-request body named a host | read from source (agy) | fixed: the body names the architecture |

## Validation on ec672f671

- `lake build --wfail` of the module: exit 0 (aarch64 Linux, the toolchain of `lean-toolchain`); axioms propext,
  Classical.choice and Quot.sound; `lake env leanchecker` replay exit 0; hosted `quick` workflow green.
- `ci/claims/expected_sources.py` against the gororoba-quantum and gororoba-open checkouts: reported in the
  pull-request body of the head that adds this record.
