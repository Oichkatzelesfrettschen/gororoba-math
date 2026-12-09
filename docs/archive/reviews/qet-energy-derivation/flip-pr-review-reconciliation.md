# Review record: flipped-report, post-protocol and feedback-sign theorems

Head under local review: 587e41c8f. Brief: `flip-pr-review-brief.md` beside this file. Readers, each
read-only, with the tree unchanged after its run: `codex` on gpt-daybreak-blue-latest at high effort
(reviewer) and `agy` on gemini-4-neon-high (red-teamer), the standing pair at high for a proof
change. Raw reports stay in the session's ignored files. The Advisor column gives the last
reviewer's verdict on each justification.

| # | Finding | Readers | Disposition | Evidence | Advisor |
|---|---|---|---|---|---|
| 1 | The docstring's "Bob's optimum is `E_B(q)`" reads wider than the theorems, which range over the feedback rotations | codex, agy | survives: fixed | Convention paragraph names "the feedback rotations"; the Scope paragraph keeps the unstated general optimum | |
| 2 | The probe's main check is one-sided, so a missed feasible rotation would pass | codex, agy | survives: fixed | `abs(gap) > 1e-8` fails the run; run 3 reproduces run 2 exactly (`result.md`, Runs) | |
| 3 | The records say 13 couplings and 21 points; the reference has 5 couplings, so 13 points and 130 cases | codex, agy | survives: fixed | `COUPLINGS = (0.1, 0.25, 0.5, 1.0, 2.0)` at reference line 43; `result.md` corrected; `prediction.md` kept as committed, its error named in `result.md` | |
| 4 | `det M_2` coefficient 32 belongs to the normalized report state; for `sigma_r` of trace 1/2 it is 8, i.e. `2 h^2 k^2 q (1 - q) / r^2`; the `N` form is 0/0 on `k = 0, h >= 0`; the step `phi_- = -phi_+` is missing | codex, agy | survives: fixed in `result.md` | both readers derive 8 independently; agy's control check `det M_2 = -3/16` at `(1, 1), q = 1/4` with the sign-flipped coupling matches `2 h^2 k^2 q (1 - q) / r^2`; the sign conclusion survives | |
| 5 | "Passivity after the protocol" mislabels a ground-energy floor | agy, codex | survives: fixed | docstrings of `postProtocol_energy` and `postProtocol_energy_nonneg` reworded; `qet_passivity_controls.py` separates the passivity floor `L >= 0` from the conservation floor `L >= -E_A` | |
| 6 | `postProtocol_energy` and the `noisyDrop` identities read `0 = 0` on `k = 0, h > 0` | codex, agy | survives: documented | the docstring names the axis and `axisVec`; an axis counterpart goes to the follow-up row | |
| 7 | The `oppositeDrop_lt` docstring states the inequality of `oppositeDrop_lt_bobDrop` | agy | survives: fixed | docstring now says the drop is negative | |
| 8 | "No source claim states `E_B(q)`, the post-protocol energy or the opposite feedback" is false | codex, agy | survives: rationale corrected, ledger unchanged (boundary) | gororoba-quantum states them in `docs/notes/topics/qpu_vacuum_cd_review_reconciliation.md` line 57, `docs/notes/topics/pais-claims-falsification.md` ("Floors"), `scripts/qet_two_qubit_reference.py` and `scripts/qet_passivity_controls.py`; none is in `ci/claims/expected-sources.tsv`, so placing them is a source-coverage change of the ledger, recorded as residual risk and in the follow-up row | |
| 9 | The probe bytes of the successful run were not committed before it | codex | survives: documented | `result.md` (Runs) separates the committed probe, its one-line repair and the two-sided rerun | |
| 10 | Estimator: the drop needs `L` before as well as after; an unchanged `<Z_A>` misses `Z_A`-commuting nonlocal errors | agy, codex | survives: fixed in `result.md` | the reference arm is measured; `Z_A Z_B` crosstalk named | |
| 11 | Markdown uses Unicode operators where ASCII spellings exist; lines over 100 columns | agy, codex | survives in `result.md` (fixed); boundary for `prediction.md` | `result.md` rewritten in ASCII operators; `prediction.md` keeps its committed bytes as the prediction record | |
| 12 | Commit `d3ff7d73a` carries no build sentence in its body | agy | boundary | the commit is pushed and history is not rewritten; the pull-request body carries the evidence | |
| 13 | `pin_reference.py` is absent from gororoba-quantum | codex | refuted | it lives in gororoba-math `docs/archive/reviews/qet-energy-derivation/pin_reference.py`, which `prediction.md` names | |
| 14 | Conjectures: a Davenport 4 x 4 quaternion form for a Lean proof over `SU(2)`; a Choi-matrix dual certificate for every channel; a noisy post-protocol identity `E_A - E_B(q)`; bounds `1/4 < q* <= 3/(6 + 4 sqrt 2)` on the fixed-angle zero crossing | agy, codex | open: follow-up row | each carries its falsifier and cheapest check in the readers' reports, copied to the row | |
