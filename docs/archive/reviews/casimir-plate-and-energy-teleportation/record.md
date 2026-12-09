# Review record: Casimir plate stress and two-qubit energy-teleportation closed forms

Pull request 195. Local round: `codex` on gpt-daybreak-blue-latest at medium effort (reviewer) and `agy` on
gemini-4-neon-medium (red team), both reading commit 25de4d576fe9165f11ab7e41e7bcb6e382d5fa80 on one brief; the
Advisor last. Fixes land in the five commits 7706eadd2, 293736cb2, 9b0cf653d, 271dcf27b, 3f4e3976f and the docstring
commit 0c809bdc6. Raw reviewer output stays in the session's ignored files.

## Reconciliation

| # | Finding | Raised by | Verdict | Evidence or fix | Advisor |
|---|---|---|---|---|---|
| 1 | The mutant step counts every Lean failure as rejection; a reference `ValueError` exits 1; `${GOROROBA_QUANTUM:?}` exits with a shell-dependent status | codex, agy | survives | 7706eadd2: the generator decides each statement in exact rationals and writes it or its negation; the shifted value is rejected by a compiled proof that it lies outside the tolerance; every compile failure exits 2 | confirmed; exit 1 is reachable only when the generated file compiles |
| 2a | `amplitudeRatio_eq_garattiniLambda`, `garattiniLambda_eq_areaCount`, `noisyDrop_half` hold at singular inputs through `x / 0 = 0` | codex, agy | survives | 293736cb2, 9b0cf653d: hypotheses `ω ≠ 0`, `lP ≠ 0`, `h ≠ 0` added | confirmed |
| 2b | `kappa_mul_density` omits `c ≠ 0` | codex | refuted | the proof never unfolds `einsteinKappa`; the identity holds for every value of κ (`CasimirPlate.lean`, `kappa_mul_density`) | confirmed |
| 2c | `noisyDrop_symm` holds at `h = k = 0` through `0 / 0` | codex, agy | refuted | the proof rewrites `(1 - 2 (1 - q))^2` only; no division value enters | confirmed |
| 2d | `densityMatch_iff` omits `0 < G` | agy | refuted | with `0 < c` no denominator vanishes; for `G ≤ 0` both sides are false, which the equivalence states correctly; the docstring now names κ | confirmed from the hypotheses |
| 3 | Ledger row "ideal plate stress" is `proved` although `E(a)` is an input | codex, agy | survives | 271dcf27b: status `partial`, note separates the proved consequences from the open derivation | confirmed |
| 4 | Positive couplings only; the total Hamiltonian cannot fix the order of the two middle basis vectors | codex | survives | 7706eadd2: thirteen couplings with both signs; `QuantumEnergy.bobHamiltonian` compared entrywise; 859 statements | confirmed |
| 5 | Docstrings of `garattiniLambda_mul_lPsq` assert a species-bound reading the theorem does not contain | codex | survives | 293736cb2: conditional wording | confirmed |
| 6 | `hamiltonian_posSemidef` requires `0 < h` | codex, agy | survives | 9b0cf653d: proved for every real `h`, `k` | confirmed |

Conjectures the reviewers proposed: the two-sided envelope of `E_B / E_A` and its monotonicity (open); the sharper
bound `(4 k² + 2 h²) E_B < k² E_A` (proved, 3f4e3976f, `bobDrop_mul_lt_injected`); the density match as
`(r₀ / a)^4 = Λ` (proved, 3f4e3976f, `densityMatch_iff_garattiniLambda`); scale invariance of `garattiniLambda`
(open, immediate from the definition).

Weakest link, both reviewers: no theorem derives `injected`, `bobDrop` or `noisyDrop` from the measurement and
Bob's rotation acting on `hamiltonian`. The ledger row stays `partial` for that reason.

## Validation at 0c809bdc6

Compute workstation: `lake build --wfail GororobaMath` 0; axiom report of the eleven new or changed declarations
lists `propext`, `Classical.choice`, `Quot.sound`; per-module replay PASS for both modules;
`sh ci/compare_qet_closed_forms.sh` 0; hand-shifted reference 1; broken reference import 2; unset
`GOROROBA_QUANTUM` 2 under dash and bash; `shellcheck -S error` 0; ruff 0.14.11 0; claims-ledger and
expected-sources checks 0 at 3f4e3976f. `sh ci/check.sh` 0 at 0c809bdc6 (127 tracked modules built, audited and replayed; the fixture rejected).

## Brief

# Brief: gororoba-math pull request 195, Lean modules for the Casimir plate stress and the two-qubit energy-teleportation closed forms, with their comparison script

Read first: the workspace AGENTS.md, then the sections "Comments, commits and pull-request detail" and "Reviews and merges detail" of the workspace reference, then the gororoba-math worktree/AGENTS.md. Work read-only: change no file except your report; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents and launch no other agent CLI. This host takes no jobs: run only reading commands (ls, cat, rg, git log, git diff, git show, command -v); run no lake, lean, python or build command. State any computation you would want as a command for the compute workstation instead of running it.

Material: the worktree the gororoba-math worktree at commit 25de4d576fe9165f11ab7e41e7bcb6e382d5fa80 (branch relativity-casimir-plate-and-energy-teleportation). Read the change with `git diff origin/main...HEAD` there. Files: lean/GororobaMath/Relativity/CasimirPlate.lean, lean/GororobaMath/QuantumEnergy/TwoQubitTeleportation.lean, lean/GororobaMath.lean, ci/compare_qet_closed_forms.sh, ci/compare_qet_closed_forms.py, ci/claims/ledger.tsv, ci/claims/expected-sources.tsv, AGENTS.md. Context: lean/GororobaMath/Relativity/CataldoWormholeMass.lean (defines garattiniLambda), and the mirrored reference the workspace/gororoba-quantum/scripts/qet_two_qubit_reference.py.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. Every theorem statement in the two modules says what its docstring and the module docstring say, with hypotheses that can hold together and no statement made true by Lean's totalized division or square root (x/0 = 0, sqrt of a negative = 0). Status: hypothesis (one reader). Support: the two .lean files. Falsifier: a theorem whose hypotheses omit a nonzero or positivity condition the mathematical claim needs, or whose statement is vacuous or weaker than its description.
2. The definitions injected, bobDrop, noisyDrop and hamiltonian equal the closed forms and the 4x4 matrix of scripts/qet_two_qubit_reference.py (basis order, signs, the constant offset). Status: computed (ci/compare_qet_closed_forms.sh reported exit 0 on the compute workstation, 334 statements, tolerance 1e-9). Support: the script pair. Falsifier: a basis-order, sign or offset mismatch the comparison cannot see; a comparison statement that would hold for a wrong definition.
3. The comparison rejects a wrong reference: the generated Lean file fails to compile when a reference value shifts by more than the tolerance, and the script maps that to exit 1; tool or import failures map to exit 2. Status: computed (reported). Support: ci/compare_qet_closed_forms.sh and .py. Falsifier: a path on which a failed compile for another reason (missing build, timeout, syntax error in the generated file) is counted as the required rejection of the mutant, or on which a real difference exits 0 or 2.
4. garattiniLambda_eq_areaCount and garattiniLambda_mul_lPsq follow from the definition of garattiniLambda and carry no physical content beyond it; the docstrings claim no more. Status: proved (build, axiom audit and per-module replay reported clean). Falsifier: a docstring or ledger row that presents either as a derivation of the species bound or of a physical mechanism.
5. The three rows added to ci/claims/ledger.tsv describe their sources and statuses correctly (two proved, one partial) under ci/claims/README.md. Falsifier: a row whose cited source line does not state the claim, or a status the scope does not support.
6. The change follows the repository guide: no sorry, native_decide, declared axiom, implemented_by, extern, unsafe, debug.skipKernelTC or file-wide option; module layout as the neighbors; comments carry constraints and no session narration; the shell script is POSIX sh with set -eu; no local absolute path or host name in a tracked file. Falsifier: a file:line that breaks one of these.

## Questions to answer

- Defects in code, statements, comparison logic and records, with file:line.
- Which statement in scope is the weakest link between the Lean definitions and the physics they are named for, and what statement would strengthen it at lowest cost?
- Conjecture where nothing is posited: a structural statement about E_B/E_A or about the amplitude ratio that the proved identities suggest and no theorem states, each with its falsifier and cheapest test.

Report ranked by consequence, every finding tied to a file:line, a command with its output, or a theorem name, each marked proved, computed, measured or hypothesis. Print the report as your answer, under 150 lines.

