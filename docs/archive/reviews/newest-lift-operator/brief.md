# Brief: gororoba-math PR 370, the newest-unit lift operator identity in Lean

Read first: the workspace AGENTS.md, then gororoba-math/AGENTS.md ("Proof hygiene", "Statements and proofs"). Work read-only: change no file except your report; never commit, push, stash or start a cloud resource; spawn no subagents. You may run git and read files. Lean is not installed on this host, so judge by reading the source. Keep the review under 20 minutes.

Material: the current worktree, branch cayleydickson/newest-lift-operator. Read it through `git diff origin/main...HEAD`: one new file lean/GororobaMath/CayleyDickson/NewestLiftOperator.lean and one import line in lean/GororobaMath.lean. The product is `Tower.mk_mul_mk` of lean/GororobaMath/CayleyDickson/Tower.lean, `(a, b) (c, d) = (a c - star d b, d a + b star c)`; `dot` and `re` are defined in AnnihilatorSymmetry.lean; the polarization it reuses is `Tower.mul_add_mul_of_re_eq_zero` of PureDoublingTransport.lean. The source derivation is gororoba-quantum docs/evidence/cd-lift-frames/README.md ("Input identities"); a copy sits beside this checkout for reading.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `newest_lift_operator` states the README operator identity L_(Jx) + J L_x = 2((Jx)1ᵀ + x iᵀ − 1(Jx)ᵀ − i xᵀ) applied to y, with i = J·1 = mk 0 1 and x = mk a b, a and b pure. Status: compiled with warnings as errors (exit 0); axioms propext, Classical.choice, Quot.sound. Falsifier: a sign, transpose or argument-order difference between the Lean right side and the README operator, or a hypothesis that is weaker or stronger than "x perpendicular to 1 and i".
2. Stating the identity on `mk c e` loses no generality, because every element of `Tower R (k + 1)` is `mk c e` by definition. Falsifier: an element of that type that is not of this form up to definitional equality.
3. The docstring's claims hold: no associativity or alternativity enters the proof, and `AnnihilatorBound` states `newest_mul_mk` only over an ordered field. Falsifier: a lemma the proof uses that assumes associativity or alternativity, or an existing commutative-ring statement of `newest_mul_mk` or `dot_star_right_of_re_eq_zero` elsewhere in lean/GororobaMath.
4. Naming, placement and docstring follow gororoba-math/AGENTS.md and the global comment rules (no session or product framing, a constraint per comment). Falsifier: a rule the file breaks, quoted with the line.

## Report

For each claim: CONFIRMED, REFUTED or UNPROVEN, with file:line evidence. Then any other defect, with severity. Write plain text to stdout.
