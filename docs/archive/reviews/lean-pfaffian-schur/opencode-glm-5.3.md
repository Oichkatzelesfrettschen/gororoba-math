The workspace guide sits outside my readable directories; I skip it per the brief. The repository guide is read. This is Lean proof review work, so I load the Lean skill first.

Shell access is denied in this session, so I judge entirely from the working tree files (which sit at the head of PR 178, the top of the stack). Let me map the directory and read the material.

Now the three modules under review, plus the root import file.

The three modules and the root import file are read. Now the foundation: `Pfaffian.lean` (the `pfaffianAux`/`pfaffian` definitions and their API), plus the block/context modules the new files import.

The foundation is clear: `pfaffianAux` takes an arbitrary form (no skewness in the definition), odd length is structurally zero, `pfaffian A = pfaffianAux A (List.finRange n)`. Now the imported context modules: `PfaffianBlockSpecialization.lean` (the cleared universal law PR 175 uses), `PfaffianForm.lean` and `PfaffianBlock.lean` (append/reindex lemmas PR 177/178 use).

The cleared law `schur_pfaffian_six_universal` and the form-module API are now pinned. Next: `PfaffianBlock.lean` (the `fromBlocks` context, `det_eq_pfaffian_sq_fin_six`, `pfaffianAux_append_of_zero`) and the neighbor `PfaffianSchur.lean`, to judge library fit and hunt for the "S alternating" glue lemmas the U2 composition needs.

The pre-existing Schur stack is mapped: `schur_cleared` (cleared, no inverse), `schur_pfaffian_six` (domain-only, superseded by the universal evaluation version), and `det_eq_pfaffian_sq_fin_six` — the Fin-6-only determinant identity PR 175 leans on. Now I check the trusted base, hunt for the "S alternating" glue, and test Mathlib reachability for duplication checks.

No trusted-base constructs in the new files (the `decide +kernel` hits all sit in the pre-existing `PfaffianSchurBlock.lean`/`PfaffianSixteenSchur.lean`, whose docstrings state their measured costs per the repo rule). The inverse grep confirms: no lemma anywhere in the library gives skewness or zero diagonal of `B⁻¹` or of the Schur complement — the composition glue is missing. Two more checks: `PfaffianMinorSum.lean` itself for constructs, and Mathlib reachability.

No build tree in this worktree, so the Mathlib duplication check rests on the reported green build (a `Matrix.pfaffian*` name clash with Mathlib would fail compilation) — I will mark it accordingly. Now: internal duplication check (any existing congruence/minor-summation statement in the repo) and the neighbors' module conventions.

`PfaffianSchur.lean` is the bordered-16×16 adjugate subject — the three new modules fit the family (same directory, `Matrix` namespace with a sub-namespace for the universal machinery, mirroring `PfaffianBlockSpecialization`'s `SchurUniversal`). No pre-existing congruence or minor-summation statement anywhere in the library, so no internal duplication. Now the registries: headline results and the claims ledger.

All material is read: the three modules, their imports, the full `pfaffianAux` foundation (`Pfaffian.lean`), the form and block context (`PfaffianForm.lean`, `PfaffianBlock.lean`, `PfaffianBlockSpecialization.lean`), the neighbor Schur modules, and the registries. Shell and lake are unavailable, so every build, axiom and Mathlib-name claim is marked `not rerun`; statement and proof-structure findings are verified against source.

# Red-team report: PRs 175, 177, 178 (Lean Pfaffian lemmas for part U)

Scope note: no `lake`, no Lean, no Mathlib sources on this host; the worktree holds no `.lake` tree. Text-level scans and source reading are my evidence; the PRs' green `lake build --wfail` and `#print axioms` reports are `not rerun`.

## Claim-by-claim verdict

| # | Claim | Verdict |
|---|---|---|
| 1 | PR 175 `pfaffian_six_block_of_isUnit` gives U1 | proved (statement side); one boundary noted (F3) |
| 2 | PR 177 minor summation + congruence over every ring | proved as stated; one fragile defeq noted (F6) |
| 3 | PR 178 ideal machinery + reduction as docstringd | proved; two scope notes (F2, F4) |
| 4 | Composition gives U1 and U2 as written | falsified in part: one composition step (S alternating) is open work (F1) |
| 5 | Clean trusted base | proved at text level; build/axioms not rerun |
| 6 | Library fit, no duplication | proved in-repo; Mathlib side not rerun (F7) |

## Findings, ranked by consequence

**F1 (high; PR 178 + 177; claim 4 falsified in part).** U2's composition has an open step: `pfaffianAux_mul_blockDiag_mul_sub_mem` demands `hSs : ∀ i j, S i j = -S j i` and `hSd : ∀ i, S i i = 0` (PfaffianSchurReduction.lean:232), and for `S = D + Xᵀ * B⁻¹ * X` nothing in the three PRs or the pre-existing library supplies them — a repo-wide grep for `⁻¹|nonsing|adjugate` returns no inverse-alternating lemma. Skewness of S follows from the factorization itself (`G = E⁻ᵀ T E⁻¹` with T alternating), and the diagonal of S is a quadratic value `u ⬝ᵥ (T *ᵥ u) = 0`; the direct route needs `B⁻¹` alternating, i.e. odd-size alternating determinants vanish over every ring — also unproven in the library. Both routes are short but owed. Mark: gap proved by exhaustive grep; the mathematical truth is a hypothesis confirmed over general rings by the standard pairing argument, not by a checked proof here. Also owed: a named corollary stating U2 for `T = fromBlocks B X (-Xᵀ) D` (the rewrite `P'ᵀ T P' = (E * P')ᵀ G (E * P')` itself closes, proved by reading fromBlocks_eq_transpose_mul_fromBlocks_mul.lean:100-105 against pfaffianAux_mul_blockDiag_mul_sub_mem.lean:229-241).

**F2 (medium; PR 178; claim 3).** The constants 6 and 10 sit below the proof's generality. Every step — `hj1`/`hj2` (271-282), `key1`'s left-card `< n → right-card ≥ 5` split (330-350), `key2`'s `pfaffian` unfolding (320) — is n-generic; the natural statement is `B : Matrix (Fin n) (Fin n) R`, `l.length = n + 4`, for any `n`. The repository's own rule "State a theorem at the generality its proof has" (AGENTS.md, "Statements and proofs") reads this as a defect; the docstrings name the constants honestly, so nothing is misrepresented. Falsifier for the generalization: none found; cheapest test: instantiate `n = 2` over `ℤ` and brute-force both sides with the `ci/compare_pfaffian.sh` harness pattern.

**F3 (medium; PR 175 + 178; claims 1, 4).** The unit pivot is stated two ways: `IsUnit (pfaffian B)` (PfaffianUnitSchur.lean:42) against `IsUnit B.det` (PfaffianSchurReduction.lean:102). They are equivalent for alternating B (`det = Pf²` by det_eq_pfaffian_sq_fin_six, PfaffianBlock.lean:200, plus `x²` unit → `x` unit), but the conversion exists nowhere as a lemma, so each composition re-derives it. The Fin-6 boundary of PR 175 is inherited: the repo holds `det = Pf²` only for sizes 2, 4, 6 (PfaffianBlock.lean:106-213), and the cleared law is Fin-6-bound too (PfaffianBlockSpecialization.lean:119-124). Mark: proved by reading; the general even-n U1 is nevertheless reachable from PR 177 + 178 (conjecture C3).

**F4 (low-medium; PR 178; claim 3).** `pfaffianFourIdeal S` spans `pfaffianAux S [a,b,c,d]` over all ordered quadruples including repeats (PfaffianSchurReduction.lean:122-123). The paper's `I_S` is the ideal of 4-Pfaffians on increasing quadruples. The ideals are equal — permutations give a sign times the sorted generator, repeats give 0 — but the equality lemma is not stated; a strict reading of the paper at instance time owes a two-line bridge. No vacuity: the membership lemmas cover arbitrary lists (any order, repeats), not sorted ones only (128-151, 156-169), so the brief's falsifier does not hit.

**F5 (low; PR 177/178 interface).** `pfaffianAux_mul_mul_eq_sum` (PfaffianMinorSum.lean:260-272) is proved for lists, then PR 178's headline bypasses it: it re-derives `List.ofFn (fun c => l.get (Fin.cast hl.symm c)) = l` inline (PfaffianSchurReduction.lean:252-253) and calls the `ofFn` version (262). Mild API redundancy; either the headline should consume `eq_sum`, or `eq_sum` is the user-facing list form and the duplication is intentional. Mark: proved by reading.

**F6 (low; PR 177; claim 2).** In the `alternatingMap_apply_eq_sum_det` bridge the determinant goals close by `congr 1` (PfaffianMinorSum.lean:163-164), which leans on defeq between `Set.powersetCard.ofFinEmbEquiv.symm s` and `(s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s)` — two different increasing-enumeration constructions. A Mathlib refactor of either breaks the proof silently at elaboration time (caught by the build, but as an opaque failure). An explicit equation naming the two enumerations equal would be sturdier, matching the repo's pinned-`simp` hygiene. All `exteriorPower.*` names are unverifiable here: not rerun.

**F7 (info; claims 5, 6).** Text-level scan of the three files: no `sorry`, `native_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `set_option`, and no `decide` (the `decide +kernel` hits live in pre-existing PfaffianSchurBlock.lean:525 and PfaffianSixteenSchur.lean, whose docstrings state their measured costs, per the repo rule). The two `example`s (PfaffianUnitSchur.lean:66-73, PfaffianMinorSum.lean:299-307) instantiate the theorems over `ℤ` and `ZMod 2`; they mask nothing — examples are discarded after type-checking. `pfaffian_six_block_of_isUnit` and `fromBlocks_eq_transpose_mul_fromBlocks_mul` have no downstream consumer in the library; that is the expected status of terminal ingredients, not dead code. Build, axioms, kernel replay: not rerun. Mathlib duplication: the repo declares `Matrix.pfaffian` over Mathlib v4.35.0 and the stack reportedly builds green, which rules out a clashing Mathlib Pfaffian namespace; no internal duplication exists (no prior congruence, minor-summation or subset-expansion statement anywhere in `lean/GororobaMath`); the Mathlib-side absence is otherwise not rerun.

**F8 (info; claims 1, 2).** Hypotheses are load-bearing, not decorative, and I checked the load: dropping `hAd` from the summation/congruence is false in characteristic 2 — over `ZMod 2`, `A = 1` (skew, nonzero diagonal), `P = [[1,1],[0,0]]`, `n = 2`: `Pf(PᵀAP) [0,1] = 1` while every subset term is `0`; the same example kills the congruence. `hu` in PR 175 is needed (junk inverse `B⁻¹ = 0` makes the claim false when `det B` is a nonunit). `hB : IsUnit B.det` in the factorization is needed (E becomes the identity and the claim would read `T = diag(B, D)`, false for `X ≠ 0`); correctly, it needs no diagonal hypothesis on B. `hSm` in the headline is needed (without it a 4-left/6-right subset contributes `Pf B(4-list) * Pf S(6-list)`, not in `m * I_S`). Each theorem's index list matches the paper's order conventions: rows increasing (`orderEmbOfFin`), columns in list order, `det_transpose` introduces no sign (PfaffianMinorSum.lean:163). No falsifier hit on any order convention.

## The class form: Lean theorems that complete part U

With `T := fromBlocks B X (-Xᵀ) D`, `S := D + Xᵀ * B⁻¹ * X`, `I_S := pfaffianFourIdeal S`:

``lean
-- U2 class form: the 10-Pfaffian of the congruence of T lies in I_S.
theorem pfaffianAux_congr_T_mem_fourIdeal {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    (m : Ideal R) (B : Matrix (Fin 6) (Fin 6) R) (X : Matrix (Fin 6) κ R)
    (D : Matrix κ κ R) (hBs : ∀ i j, B i j = -B j i) (hBd : ∀ i, B i i = 0)
    (hTs : ∀ i j, T i j = -T j i) (hTd : ∀ i, T i i = 0)   -- T alternating, as the paper assumes
    (hSm : ∀ i j, S i j ∈ m) (hu : IsUnit (pfaffian B))
    (P : Matrix (Fin 6 ⊕ κ) ι R) (l : List ι) (hl : l.length = 10) :
    pfaffianAux (Pᵀ * T * P) l ∈ I_S :=
  -- route: S alternating (glue, F1); T = Eᵀ (fromBlocks B 0 0 S) E (factorization);
  -- pfaffianAux_mul_blockDiag_mul_sub_mem at E * P gives difference ∈ m * I_S;
  -- the main term is a sum of generators of I_S, and m * I_S ≤ I_S.

-- U3: the class in I_S / (m * I_S) depends on P only through its reduction modulo m
-- (over a local ring (R, m): only through its value P(0) at the closed point).
theorem pfaffianAux_quot_congr_T_eq_of_modEq {… same hypotheses …}
    (P P' : Matrix (Fin 6 ⊕ κ) ι R)
    (hPP' : ∀ i j, P i j - P' i j ∈ m) (l : List ι) (hl : l.length = 10) :
    Ideal.Quotient.mk (m * I_S) (pfaffianAux (Pᵀ * T * P) l) =
    Ideal.Quotient.mk (m * I_S) (pfaffianAux (P'ᵀ * T * P') l) :=
  -- both classes equal the class of the main term; its determinants agree modulo m
  -- by RingHom.map_det (Ideal.Quotient.mk ↑m) applied entrywise; the difference
  -- lies in m, and each term carries a generator of I_S, giving m * I_S.
``

Glue owed at instance time, in order: (1) `S` alternating from `T` alternating via the factorization (or `B⁻¹` alternating from B alternating); (2) `det B` unit ↔ `Pf B` unit as a named lemma; (3) the sort of a 4-element `Finset` as a member of `pfaffianFourIdeal`'s generator set (one-line destruct); (4) the `Fin 15 ≃ Fin 6 ⊕ Fin 9` block identification (Mathlib, trivial). None is hard; none exists yet — this is the honest distance between the stack and part U.

## Conjectures these lemmas suggest and none states

- **C1 (general-n Schur reduction).** `pfaffianAux_mul_blockDiag_mul_sub_mem` at `B : Matrix (Fin n) (Fin n) R`, `l.length = n + 4`, any `n`. Falsifier: none found in the proof structure; cheapest test: n = 2 brute force over `ℤ` (see F2).
- **C2 (m-power ratchet).** With entries of `S` in `m`, `pfaffianAux S l ∈ m ^ (l.length / 2 - 2) * pfaffianFourIdeal S` for even `l.length ≥ 6`; the landed lemma is the `m¹` case, so `pf8 ∈ m² * I_S` is the sharper claim the paper does not need. Falsifier: an alternating integer matrix whose full Pfaffian escapes the 4-Pfaffian ideal would kill the base case; cheapest test: ideal-membership of `Pf M` in the 4-Pfaffian ideal of a random 8×8 generic alternating `M` in Singular/Sage over `ℚ[x_ij]`.
- **C3 (general even-n U1 as a Cauchy-Binet collapse).** For even `n`, `pfaffianAux T ((List.finRange n).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d]) = pfaffian B * pfaffianAux S [a,b,c,d]` follows from `pfaffianAux_mul_mul_eq_sum` at `P := E`: subsets missing a left index have vanishing minors (the `n` basis columns die on `< n` left rows), leaving the single full-left term. This unifies PR 175's cleared-law route with PR 177's summation route. Falsifier: a sign disagreement between the two routes on one integer instance; cheapest test: evaluate both at `stdBlocks (1:ℤ) 1 1` with random `X`, `D` — both sides are `decide`-computable with the existing harness.
- **C4 (odd alternating determinants vanish over every ring).** `det A = 0` for alternating `A : Matrix (Fin (2k+1)) _ R` — the foundation C3's diagonal glue and F1's direct route need; provable by the cycle-reversal pairing on the permutation expansion. Falsifier: a 5×5 alternating matrix over `ℤ/4` with nonzero determinant; cheapest test: `decide` over `ZMod 4` on seeded samples.

## On strongest natural statements

`pfaffian_six_block_of_isUnit`: strongest available at Fin 6 given the library's det-Pfaffian coverage; its `(a, b, c, d)` is arbitrary order and repeats, strictly stronger than U1's increasing `q`. `pfaffianAux_mul_mul_eq_sum` and `pfaffian_transpose_mul_mul`: strongest natural over every commutative ring; the alternating hypothesis is irreducible (character-2 counterexample above), and the `of_isLeftRegular` intermediate correctly weakens it to skew. `pfaffianAux_fromBlocks_zero_append`, `pfaffianAux_fromBlocks_sort_lex`, `pfaffianAux_mem_pfaffianFourIdeal`, `pfaffianAux_mem_mul_pfaffianFourIdeal`: hypothesis-free beyond what is stated, stronger than their docstrings even promise — the ideal memberships hold for arbitrary, not alternating, `S`. `fromBlocks_eq_transpose_mul_fromBlocks_mul`: minimal hypotheses (skew B, det unit; no diagonal condition on B, none on D) — the sharpest statement in the stack. `pfaffianAux_mul_blockDiag_mul_sub_mem`: the one theorem below its proof's generality (F2).

## Steelman

The stack is honest mathematics with a working route. PR 177's two-stage proof — exterior-power expansion over a 2-regular ring, then a generic alternating matrix over `MvPolynomial _ ℤ` evaluated into any ring, with the alternating hypothesis specialized at both off-diagonal and diagonal — is the correct and complete way to cross the characteristic-2 barrier, and the `ZMod 2` example pins the crossing down. PR 175 gives U1 through the cleared universal law, a route entirely independent of PR 177's Cauchy-Binet; two independent proofs agreeing on the sign of the same identity is real cross-validation, not redundancy. PR 178's headline states its row map explicitly, confines the lexicographic order to the proof, and its ideal machinery is stronger than advertised (no skewness needed). Docstrings match statements to the letter, module placement and namespaces follow the neighbors, the trusted base is clean at text level, and the landed statements carry no decorative hypothesis — every one I attacked has a counterexample the moment it is dropped. What remains is named, bounded work: the S-alternating glue, the general-n statement, and the class form — none of it hidden, all of it a few lemmas deep, with the paper's part U reachable the moment they land.
