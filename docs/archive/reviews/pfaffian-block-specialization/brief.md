# Brief: gororoba-math PR 169, the six-block Schur-Pfaffian identity over every commutative ring

Read first: AGENTS.md, then the sections "Comments, commits and pull-request detail" and "Reviews and merges detail" of gororoba-infrastructure/workspace/reference.md, then AGENTS.md (the gororoba-math guide: "Statements and proofs", "Proof hygiene"). Work read-only: change no file except your report (named at the end); never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. You may run git and read files. Run no lake, lean, rocq or Python build on this host (owner ruling: this host takes no builds); where a claim needs a build, say what you would run and mark the claim "not rerun". The orchestrator has run the builds on a compute host and quotes their output below.

Role: reviewer. Audit each claim against the source and the quoted output; report what holds and what does not.

Material: the worktree worktrees/gororoba-math/lean/pfaffian-block-specialization on branch lean/pfaffian-block-specialization, head 3e9ba925958f595b868c45c63e55bf38a77d5daf. Read the change with `git -C worktrees/gororoba-math/lean/pfaffian-block-specialization diff origin/main...HEAD` and the files:
- lean/GororobaMath/LinearAlgebra/PfaffianBlockSpecialization.lean (new module; the whole change of proof)
- lean/GororobaMath/LinearAlgebra/PfaffianBlock.lean (unchanged; holds Matrix.schur_cleared, Matrix.schur_pfaffian_six, Matrix.det_eq_pfaffian_sq_fin_six)
- lean/GororobaMath/LinearAlgebra/Pfaffian.lean and PfaffianForm.lean (pfaffianAux, map_pfaffianAux, pfaffianAux_reindex)
- lean/GororobaMath/LinearAlgebra/PfaffianSixteenSchur.lean (the earlier evaluation template, pfaffian_A16_poly and pfaffian_sixteen)
- ci/claims/ledger.tsv row A5-593 and ci/claims/README.md (placement rules)
- the PR body: `gh pr view 169 --repo Oichkatzelesfrettschen/gororoba-math`
- context: formal target 2 of gororoba-quantum docs/notes/topics/a5-exceptional-fiber-status.md ("Formal proof targets"), read at gororoba-quantum.

Build output from the compute host, Lean 4.35.0, Mathlib v4.35.0, at head 3e9ba925958f595b868c45c63e55bf38a77d5daf (measured; quoted, not rerun here):
- `lake build --wfail GororobaMath.LinearAlgebra.PfaffianBlockSpecialization`: built, 3.1 s, no warning.
- `#print axioms` of Matrix.schur_pfaffian_six_universal and Matrix.schur_pfaffian_six_universal_fin4: [propext, Classical.choice, Quot.sound].
- `sh ci/check.sh`: "check: kernel replay accepted 111 tracked module(s) and rejected the fixture", "check: passed", exit 0.
- Calibration file outside the checkout, same steps as the module's control: with the sign kept, Pf_4 = -1 elaborates; with the sign reversed, Pf_4 = 1 elaborates; claiming Pf_4 = 1 for the kept sign and Pf_4 = -1 for the reversed sign each fail with "decide proved that the proposition ... is false".

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. Matrix.schur_pfaffian_six_universal states formal target 2 at its generality: for alternating B (6 x 6) and D, any X, over any commutative ring, Pf_4(det B • D + Xᵀ adj(B) X; a, b, c, d) = Pf(B)^3 Pf_10(T) with T = fromBlocks B X (-Xᵀ) D on the indices inl 0..5 then inr a, b, c, d. Status: proved (build, axioms, replay above). Support: the theorem statement. Falsifier: a hypothesis that cannot hold together with the others, a statement that differs from target 2 (block sign, exponent, index order), or a hidden instance argument that restricts R or κ.
2. The generic step is sound: gen is alternating, fromBlocks of its blocks equals gen, and Pf(gen.toBlocks₁₁) ≠ 0 because it evaluates to 1 at three standard 2 x 2 blocks. Status: proved. Support: gen_skew, gen_diag, fromBlocks_gen, pfaffian_gen_ne_zero. Falsifier: an evaluation point at which the Pfaffian is not 1, or a step whose meaning differs from its name.
3. The specialization carries the identity to R: φ (gen a b) = T a b uses skewness and the zero diagonal of T, and the map laws for det, adjugate, smul, mul and transpose apply. Status: proved. Falsifier: a case of hφ that needs a hypothesis the theorem lacks.
4. The wrapper keeps the list order of a, b, c, d and admits repeated indices; the zero diagonal of D is needed because, with 2 a zero divisor, skewness does not force D i i = 0 and a repeated index reads the diagonal. Status: proved for the order and repeats; the necessity claim is an argument, not a theorem. Falsifier: a proof that the identity holds with skew D whose diagonal is nonzero (which would make hDd removable), or a counterexample with a repeated index.
5. The examples instance the theorem with a singular B over ℤ, over ZMod 2, and over ZMod 4 with Pf B = 2 (nonzero, not a unit), the case the domain cancellation cannot reach; the control rejects the identity with the Schur correction subtracted, and its tail block D is nonzero because Pf_4(-M) = Pf_4(M) for a 4 x 4 M. Status: proved (examples elaborate) and computed (calibration above). Falsifier: an example whose hypotheses make it vacuous, or a control that fails for a reason other than the sign.
6. Claims row A5-593 now reads placement both, clause "Both axes: general Lean theorem and Rocq certificate", status partial, with det_eq_pfaffian_sq_fin_six and schur_pfaffian_six_universal as proofs and the Rocq instance owed; the README counts (both partial 2 -> 3, rocq owed 436 -> 435) and its list of both rows match the ledger. Status: computed (check.sh runs ci/check_claims_ledger.py). Falsifier: a README rule the row breaks, or a count that differs from `awk` over the ledger.
7. PfaffianBlock.lean keeps its bytes (sha256 556d29fb3da15975940be1631647f09a479d7732a81e7abdc367b11542d1199d, cited by gororoba-quantum's iso-lift-column-certificate README). Falsifier: `git diff origin/main...HEAD -- lean/GororobaMath/LinearAlgebra/PfaffianBlock.lean` is nonempty.
8. The module, the commit message and the PR body follow the repository and workspace rules (comment voice, proof hygiene: simp only except as the last tactic of a goal, no file-wide option, decide sized and costed; commit subject component: mechanism, body at 72 columns, no AI attribution). Falsifier: a line that breaks one, with its rule.

## Questions to answer

- Is the statement the one a downstream caller (the Iso -> N- induced-map proof) needs? Name any form it would need instead (another block size, a list argument, Pf in place of det on D).
- Conjecture where nothing is posited: the same generic route for Pf_{2m}(det B • D + Xᵀ adj(B) X) = Pf(B)^{2m-1} Pf(T) at other sizes, or for the Pfaffian-adjugate form N_H = Pf(B) D + Xᵀ A X with B A = Pf(B) I; give each its falsifier and cheapest test.
- Defects: code, claims and records, with file:line.

Report ranked by consequence, every claim tied to a file:line, a command with its output, or a theorem name, each marked proved, computed, measured or hypothesis.
Write the report as your answer (it is saved to a file), under 200 lines.

The red-team brief is the same text with the role line: "red-teamer. Try to break each claim: look for a statement that says less than target 2, a proof step that holds for the wrong reason, a vacuous example, a control that passes for the wrong reason, and a record that overstates the result."
