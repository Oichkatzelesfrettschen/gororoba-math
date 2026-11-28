# Review of gororoba-math PR 156 (`lean/reduced-coefficients-char-two-counts`, head `3b5d7a96d`)

Ranked by consequence. Evidence labels: `proved` (kernel-checked Lean or exact algebra), `computed` (exhaustive enumeration), `measured` (tool/grep output), `hypothesis` (open conjecture).

## 1. Findings and defects (ranked by consequence)

1. **Medium — `CharTwoSquareZero.lean` assumes `[Field F]` where `[CommRing F] [IsReduced F]` suffices (Claim 2 falsifier)** (`proved`).
   - `lean/GororobaMath/CayleyDickson/CharTwoSquareZero.lean:43` declares `variable {F : Type u} [Field F] [StarRing F] [TrivialStar F]`.
   - Neither `mul_self_eq_zero_iff_coordSum_eq_zero` (`:66`) nor `card_mul_self_eq_zero_of_charTwo` (`:83`) requires a field: `dot_eq_sum_repr` (`TraceForm.lean:336`) and `basis` (`TowerModule.lean:51`) require only `[CommRing F] [StarRing F]`, `sum_pow_char` requires `[CommSemiring F] [CharP F 2]`, and the kernel of `coordSum k` is equivalent to `({i : BitVec k // i ≠ 0#k} → F)` via `f 0#k = -∑_{i≠0} f i`, bypassing `Module.finBasis`.
   - Verified on `the lab host` (`lake env lean the review scratch directory check_weakened3.lean`, exit 0, axioms `[propext, Classical.choice, Quot.sound]`): `card_mul_self_eq_zero_of_charTwo_ring` proves `Nat.card {x : Tower F k // x * x = 0} = Nat.card F ^ (2 ^ k - 1)` under `[CommRing F] [StarRing F] [TrivialStar F] [IsReduced F] [CharP F 2]`, covering reduced char-2 rings such as `F_2 × F_2` directly.
2. **Low — `CharTwoSquareZero.lean` helper lemmas lack docstrings** (`measured`).
   - `coordSum_apply`, `coordSum_one`, and `coordSum_surjective` (`CharTwoSquareZero.lean:50-62`) carry no docstrings, unlike every helper in `SquareZero.lean:53-83` and `AssociatorPhaseNonzero.lean:126`.
3. **Note — Pre-existing ledger row stale outside PR 156** (`measured`).
   - `ci/claims/ledger.tsv:1375` (`cd_associator_defect_census.md:19#N(D) formula`) still reads `owed`, although `AssociatorPhaseNonzero.card_associator_e_e_e_ne_zero` already proves `(D - 2)(D - 4)(D + 6)/2`. Not introduced by PR 156.

## 2. Verdict on Claims 1–6

- **Claim 1 (`SquareZero.lean`, reduced rings)**: **Confirmed** (`proved`).
  - `SquareZero.lean:109-144` omits `[NoZeroDivisors F]` and takes `[IsReduced F]` on both `mul_self_eq_zero_of_mul_self_mul_mul_self_eq_zero` and `iterate_mul_self_eq_zero_iff`. Every step uses only `mul_self_eq_smul_sub`, `dot_smul_sub_smul_one_self`, `re_mul_self`, and `IsReduced.eq_zero` on `N(x)^4 = 0` and `(2 re x)^4 = (-2) * (8 re(x)^4) = 0`. Standalone recheck in `the review scratch directory check_weakened.lean` (`pr156_fourth_power`) confirms `[CommRing F] [StarRing F] [TrivialStar F] [IsReduced F]` alone suffices (`[propext, Classical.choice, Quot.sound]`).
- **Claim 2 (`CharTwoSquareZero.lean`, characteristic 2 count)**: **Partially falsified on generality; infinite-field docstring confirmed** (`proved`).
  - The count `q^(2^k - 1)` for `F_q` (`q` even) is exact; the docstring reading (`:81-82`, both sides `0` over an infinite field once `k ≥ 1`, and `1` at `k = 0`) is accurate because `Nat.card F = 0` gives `0^0 = 1` at `k = 0` and `0^(2^k - 1) = 0` for `k ≥ 1`.
  - Falsifier triggered: `[Field F]` can drop to `[CommRing F] [IsReduced F]` (Finding 1).
- **Claim 3 (`AssociatorPhaseNonzero.lean`, independent triples)**: **Confirmed** (`proved`, `computed`).
  - The 7 conjuncts in `AssociatorPhaseNonzero.lean:146-147` are exactly the `2^3 - 1 = 7` nonzero `F_2`-linear combinations of `(p, q, x)`.
  - Independent enumeration on `the lab host` (`python3 the review scratch directory check_counts.py`): `D = 8`: `indep = 168`, `indep_false = 0`, `phase_true = 168`, `dep_true = 0`; `D = 16`: `indep = 2520`, `indep_false = 672`, `phase_true = 1848`, `dep_true = 0`; `D = 32`: `indep = 26040`, `indep_false = 10080`, `phase_true = 15960`, `dep_true = 0`. Every value matches `(D-1)(D-2)(D-4)` and `(D-2)(D-4)(D-8)/2`.
- **Claim 4 (Split tower convention & PROOF-77 signature invariance)**: **Confirmed** (`proved`, `computed`).
  - `signature_reduced_char_two_counts.py:135-148` matches `rocq/quantum/SplitDoublingTower.v:89-97` term-for-term (`g[k-1]` at doubling `k-1 → k`, `ac + g_k d* b`, `da + b c*`, `conj(a, b) = (a*, -b)`).
  - Independent enumeration of `A_2` over `F_9` across all 64 signatures on `the lab host` (`check_counts.py`): 0 mismatches; every signature yields `nil2 = 81`, `nil4_not_nil2 = 0`, `idempotents = 90`.
  - **Smallest structural reason** (`proved`): the norm `N_n` is the `n`-fold Pfister form `⊗_{i=0}^{n-1} ⟨1, -g_i⟩`. On `Im(A_n)` (odd dimension `m = 2^n - 1`), each `-g_i` appears in `2^(n-1)` diagonal entries; for `n ≥ 2`, `2^(n-1)` is even, so `det(N_n|_{Im}) = ∏ (-g_i)^(2^(n-1))` is a square in `F_q^×`. Over odd `F_q`, nondegenerate quadratic forms are classified up to isometry by `(dim, det mod squares)`, so `N_n|_{Im}` is isometric to `∑_{j=1}^{2^n - 1} x_j^2` (equivalently `N_n ≃ 2^(n-1) ℍ` is hyperbolic for `n ≥ 2` and Witt cancellation fixes `N_n|_{Im}`) for every signature `g ∈ (F_q^×)^n`. At `n = 1`, `det(N_1|_{Im}) = -g_0` varies by square class, yielding `1 + η(g_0)` idempotents.
- **Claim 5 (Controls)**: **Confirmed** (`computed`, `proved`).
  - `Ring.is_reduced` (`:61-62`) tests `a^2 ≠ 0` for `a ≠ 0`, which is equivalent to `IsReduced` in any commutative ring (minimal `k ≥ 2` with `a^k = 0` gives `(a^⌈k/2⌉)^2 = 0`).
  - Over `Z/4`, `(1 + e_1)^2 = (0, 2) ≠ 0` and `(0, 2)^2 = 0`; over `Z/8`, `2^2 = 4 ≠ 0` and `4^2 = 0`.
  - On `the lab host` (`check_counts.py`), the `ad` (`g = (2,2,2)`) and `bc` (`g = (2,2)`, `(2,2,2)`) mutations produce 104, 48, and 117 non-scalar `x x*` among the first 200 elements respectively, so `norm_check` fails for the right reason (violation of `x x*` scalarity).
- **Claim 6 (Proof hygiene)**: **Confirmed** (`measured`).
  - Zero non-terminal bare `simp` across all three Lean files; zero `set_option`; zero lines over 100 columns (`awk 'length > 100'` empty on all three `.lean` files; `awk 'length > 120'` empty on the `.py` script); zero unused section variables. Minor docstring omission noted in Finding 2.

## 3. Claims-ledger assessment (`ci/claims/ledger.tsv`)

- **A5-661** (`ledger.tsv:1216`): The note update is **correct** (narrowing `NoZeroDivisors` to `IsReduced` for the fourth-power/iterated-square clauses while keeping `NoZeroDivisors` on `mul_self_eq_self_iff` and keeping status `partial` for the seven enumerated counts).
- **A5-649** (`ledger.tsv:1202`): Keep unchanged (`proved`); it states only the nonzero-associator count.
- **A5-662** (`ledger.tsv:1217`): Keep `owed` with proof `-`; A5-662 is strictly odd `p`, whereas `CharTwoSquareZero` is characteristic 2.

## 4. PROOF-75 route (A5-662 over every odd `F_q` in Lean)

Mathlib v4.35.0 holds **no** diagonal-quadric point-count theorem (`not found` by grep under `Mathlib/LinearAlgebra/QuadraticForm/` and `Mathlib/NumberTheory/`). Verified Mathlib v4.35.0 declarations (under `the Mathlib v4.35.0 package`):
- `quadraticChar` (`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:119`), `quadraticChar_zero` (`:129`), `quadraticChar_one_iff_isSquare` (`:133`), `quadraticChar_sq_one'` (`:139`), `quadraticChar_isQuadratic` (`:198`), `quadraticChar_ne_one` (`:206`), `quadraticChar_card_sqrts` (`:213`), `quadraticChar_neg_one` (`:257`).
- `MulChar.IsQuadratic.inv` (`Mathlib/NumberTheory/MulChar/Basic.lean:521`), `MulChar.sum_eq_zero_of_ne_one` (`:609`).
- `jacobiSum` (`Mathlib/NumberTheory/JacobiSum/Basic.lean:48`), `jacobiSum_nontrivial_inv` (`:140`).
- Existing `gororoba-math` coordinate bridge: `Tower.re_eq_repr_zero` (`PureDoublingTransport.lean:114`), `Tower.dot_eq_sum_repr` (`TraceForm.lean:336`), `Tower.borderEquiv` (`BorderedLeftMul.lean:47`), `Tower.mul_self_eq_zero_iff` / `mul_self_eq_self_iff` (`SquareZero.lean:86,149`).

**Incremental lemma split (one per session)**:
1. `card_sum_two_sq`: over `[Field F] [Fintype F]` with `ringChar F ≠ 2`, `#{(x, y) : F × F | x^2 + y^2 = c}` equals `q + χ(-1)(q - 1)` for `c = 0` and `q - χ(-1)` for `c ≠ 0` (via `quadraticChar_card_sqrts`, `MulChar.sum_eq_zero_of_ne_one`, `MulChar.IsQuadratic.inv`, `jacobiSum_nontrivial_inv`).
2. `card_sum_odd_sq`: by induction on `r` convolving with (1) (base `r = 0` from `quadraticChar_card_sqrts`), `#{v : Fin (2*r+1) → F | ∑ i, v i ^ 2 = c}` equals `q^(2*r)` for `c = 0` and `q^(2*r) + q^r * χ((-1)^r * c)` for `c ≠ 0`.
3. `equiv_re_dot_zero`: using `(basis F k).equivFun`, `re_eq_repr_zero`, `dot_eq_sum_repr`, and `borderEquiv k`, build `{x : Tower F k // re k x = r ∧ dot k x x = 0} ≃ {v : Fin (2^k - 1) → F // ∑ i, v i ^ 2 = -r ^ 2}`.
4. `card_mul_self_eq_zero_of_odd`: combine `mul_self_eq_zero_iff`, (3) at `r = 0`, and (2) at `2*r + 1 = 2^k - 1` (`k ≥ 1`) to get `q^(2^k - 2)`.
5. `card_nontrivial_idempotent_of_odd`: combine `mul_self_eq_self_iff`, (3) at `r = (2 : F)⁻¹`, and (2) at `c = -(2 : F)⁻¹ ^ 2` (`k ≥ 2`, so `r = 2^(k-1) - 1` is odd and `(-1)^r * c = ((2 : F)⁻¹)^2` is a nonzero square, giving `χ = 1`) to get `q^(2^k - 2) + q^(2^(k-1) - 1)`.

## 5. New conjectures

1. **Imperfect char-2 split-tower threshold** (`hypothesis`): over a finite (perfect) field `F_{2^e}`, every nonzero signature `g ∈ (F_q^×)^n` keeps `q^(2^n - 1)` square-zero elements because `N_n(x) = (∑_S (∏_{i∈S} √g_i) x_S)^2` via Frobenius surjectivity; over an imperfect char-2 field such as `F_2(t)` with `g_0 = t`, `x_0^2 + t x_1^2 = 0` has only `(0, 0)`. Falsifier: a nonzero `g ∈ (F_4^×)^2` with count `≠ 64`, or a nonzero solution in `F_2(t)^2`. Cheapest test: enumerate all 9 signatures of `A_2` over `F_4` (`9 × 256` elements, `< 0.1 s`).
2. **Sedenion signature sensitivity beyond `N_n`** (`hypothesis`): over odd `F_q`, `A_2(F_q, g) ≃ M_2(F_q)` and `A_3(F_q, g)` is the unique split octonion algebra, so every algebra invariant at `n ≤ 3` is signature-invariant; at `n = 4`, the norm form `N_4 ≃ 8 ℍ` remains signature-invariant, leaving open whether `A_4(F_q, g)` itself depends on `g` (e.g. left-multiplication rank distribution on `N_4(x) = 0`). Falsifier: two signatures of `A_4` over `F_3` with different `rank(L_x)` histograms on `N_4(x) = 0`. Cheapest test: compare `rank(L_x)` over 1,000 isotropic elements of `A_4(F_3)` for `g = (-1,-1,-1,-1)` vs `(1,1,1,1)` (`< 5 s`).
