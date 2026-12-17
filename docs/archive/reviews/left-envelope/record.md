# Left envelope review

Two readers inspect b7c82bd5c on one brief (`brief.md` beside this
record): codex on gpt-6.2-sol at high effort as reviewer and agy on
Gemini 4 Neon High as adversarial reviewer. The change is T3, from 379
changed lines and its paths under `lean/` and `ci/claims/`. Both
readers confirm claims 1 to 4 against the source:

- `adjoin_mulLeft_e_rat_eq_top` states the envelope half of A5-762.
- `toMatrix_mulLeft_e` puts the sign of `e a * e x` at row `a ^^^ x`,
  column `x`. The census scripts of gororoba-quantum use the same
  orientation.
- The docstring's construction matches the lemmas.

Neither reader finds a defect in a proof. Commit 8c6c45a87 answers the
findings, each with a disposition below. Findings that share a source
count once.

| Finding | Readers | Disposition |
|---|---|---|
| `Field K` is narrower than the proof, which inverts 2 once | both | Fixed in 8c6c45a87: the matrix section and the tower section take `CommRing K` and `IsUnit (2 : K)` |
| The controls are narrower than their proofs | agy | Fixed in 8c6c45a87: `leftEnvelope_two_ne_top` covers every nontrivial commutative ring, and `leftEnvelope_charTwo_ne_top` covers every nontrivial ring of characteristic two |
| The commutant theorem proves only the forward direction | agy | Fixed in 8c6c45a87: `commute_leftTable_iff` replaces `mem_range_scalar_of_commute_leftTable` |
| "exactly when `negSign`" fails in characteristic two | both | Fixed in 8c6c45a87: the docstring states both cases of `e_mul_e` |
| `ci/compare_signs.sh` compares `Tower.sign` at levels 3 to 6, not `negSign` itself | agy | Fixed in 8c6c45a87: the docstring names `Tower.sign` and the levels |
| "Both hypotheses are needed" claims more than the two controls show | agy; codex reads the wording as accurate for the universal theorem | Fixed in 8c6c45a87: the docstring says neither hypothesis can be dropped from the general theorem |
| The witness docstring calls the associator nonzero with no hypothesis on the coefficients | codex | Fixed in 8c6c45a87: it states the phase, and nonzero wherever `2 ≠ 0` |
| "the same statement" in the main results refers to the commutant bullet | codex | Fixed in 8c6c45a87: "the envelope statement" |
| The tower docstring omits the identity-star hypothesis | codex | Fixed in 8c6c45a87 |
| The claims note calls the low-level dimensions open without saying what is missing | codex | Fixed in 8c6c45a87: "open: Lean statements of the commutant dimensions" |
| The PR body lacks the tier, says "five headline theorems" (the module has no row in `ci/headline-results.tsv`), leaves `ci/compare_signs.sh` unmarked and understates the overlap with the commutant branch | both | Fixed in the PR body |
| `k = 0` gives the full algebra over every ring, and the controls leave `k = 1` over `ℚ` unproved | agy | Boundary: both are true and outside the statement, which concerns `k ≥ 3`; `k = 1` belongs to the low-level commutant work of A5-633 |
| The PR body should give the exact audit and ruff invocations | codex | Fixed in the PR body: it names the seven audited declarations and the `uvx` route of the pinned ruff |
| Closure route for A5-633: identify the commutant at `k = 1, 2` with right multiplications and read off dimensions 2 and 4 | both | Boundary: a follow-up proof; the claims row keeps `partial` and names it open |
| `exists_other_index` repeats `other_axis` of `AssociatorWitness.lean` on main | both | Fixed in bd37442d3: `other_axis` turns public and `LeftEnvelope.lean` uses it. `one_index_ne_zero` stays private, since its general form `ofNat_ne_ofNat` lives in `MulAlgebraTop.lean`, outside this module's imports |
| Shared witness lemmas with the unmerged commutant branch | both | Boundary: whichever branch lands second moves the witness into `AssociatorWitness.lean`. The matrix corollary and the controls stay here, and the right-nucleus iff stays in `ScalarCommutant.lean` |

The readers propose four conjectures, three from both and one in two
forms. Each stays open as a hypothesis with its falsifier:

- For `k ≥ 3` the envelope is full over a commutative ring exactly when
  2 is a unit. Necessity would follow by reduction modulo a maximal ideal
  that contains 2. A full envelope over `ℤ` refutes it.
- Three phase factors already give the projection onto `e 0`, so a
  word length independent of `k` (about 11) generates each matrix unit.
  A nonzero coordinate that survives all three factors at some `k`
  refutes it.
- The right tables generate the same algebra through conjugation. A
  column of `star ∘ L a ∘ star` that differs from `± R a` refutes it.
- At `k = 3` the imaginary octonion tables anticommute. Codex predicts
  that the words of length at most 3 in all seven span the 64 dimensions,
  and those of length at most 2 do not (rank 29). Agy predicts that six
  tables already generate, as `Cl(0, 6) ≅ M₈(ℝ)` suggests. An exact rank
  over `F₃` other than the predicted one refutes either.

Agy's further claim, that `8 • E i j` lies in the envelope over `ℤ`,
rests on its word-length conjecture and carries no check; the record
drops it.

Validation of 8c6c45a87 on the compute workstation, Lean 4.35.0:

- `lake build --wfail GororobaMath.CayleyDickson.LeftEnvelope` exits 0
  with no warnings.
- `#print axioms` reads propext, Classical.choice and Quot.sound for each
  of `leftEnvelope_eq_top`, `commute_leftTable_iff`,
  `adjoin_mulLeft_e_eq_top`, `adjoin_mulLeft_e_rat_eq_top`,
  `leftEnvelope_two_ne_top`, `leftEnvelope_charTwo_ne_top` and
  `toMatrix_mulLeft_e`.
- The module replay passes.
- `sh ci/check.sh --quick` exits 0.

The Advisor compares every row of the table above with the two reader
reports, the edits of 8c6c45a87 and bd37442d3, and the build, axiom,
replay, full-gate and sign outputs; it does not open the files on disk.
Each disposition is consistent with those, and it finds no
statement-level defect. It asked for the corrections now in the table:
the attribution of the hypotheses finding, the two forms of the octonion
conjecture, the dropped `ℤ` claim, the rows for `k = 1`, the audit
invocations and the A5-633 route, and the reuse of `other_axis`.

The full gate on 6ef53e45f exits 0. The axiom audit puts 0 of 18707
declarations outside the allow list, and the kernel replay accepts
the 433 tracked modules. `ci/compare_signs.sh` exits 0 at levels 3 to
6 against gororoba-quantum 91c9d9f51.
