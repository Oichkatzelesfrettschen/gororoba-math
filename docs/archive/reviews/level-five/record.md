# Level-five annihilators

The T3 review covers 55957c1a3. The acting review checks octonion
product order, the two nonzero middle vectors, rank arithmetic and
the shift between tower levels and induction indices. Neon medium
and free Go Muse confirm the sign, scale and level conventions.
Free Go Savant times out after 840 seconds without a verdict.

Free Vibe GLM asks where projection and parity enter the proof.
The split supplies a nonzero common vector. In GramSecondProjection,
equal_kernels invokes projection_rank and even_finrank_ker_mulLeft_inf.
The scope note names this dependency. Vibe also distinguishes the
equality statement of common_four from its dimension consequence.
The revised docstring names both kernels. A separate Lean check
rewrites their intersection by common_four and inf_idem, then obtains
dimension four from Maximal.split. AnnihilatorSymmetry.mul_eq_zero_rev
quantifies over every tower level, including four.

Lean 4.35.0 builds LevelFive with warnings as errors. Kernel replay
passes. The five public theorems use only propext, Classical.choice
and Quot.sound. Changing the sign in axis_flip breaks the final
equality. The arithmetic check with s = 3 satisfies the projection
inequality and violates evenness. An explicit level-five restatement
checks both sign choices in the conclusion of classified_three.

The classification addresses maximal nullity. The topology in BDI
15.7 and the remaining nullities in 14.6 require separate proofs.
