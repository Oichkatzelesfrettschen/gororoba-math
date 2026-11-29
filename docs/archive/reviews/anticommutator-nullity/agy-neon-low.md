# Review: gororoba-math PR 164 (`AnticommutatorNullity.lean`, head `862c2860b`)

Read-only review of [AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean) and [GororobaMath.lean](lean/GororobaMath.lean) against `origin/main` (2 files, +134 lines). No builds or scripts were executed on this host.

## Findings ranked by consequence

1. **Module docstring overclaims the Clifford-relation equivalence over general rings** — [AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L24-L27) (`proved` by counterexample from the Lean statements).
   - Line 25-26 states: *"The anticommutation relation of a Clifford algebra therefore holds for `L_i` and `L_j` exactly when `e i + e j` is not a zero divisor."*
   - Two gaps in that "therefore":
     - When `2` is a zero divisor (e.g. `R = ZMod 2`), `anticommEntry i j c d = bsign _ + bsign _ = 0` everywhere, so `L_i L_j + L_j L_i = 0` holds regardless of whether `e i + e j` is a zero divisor, and `sum_sq_anticommEntry_eq_finrank` (`line 125`) explicitly requires `[Nontrivial R]` and `IsLeftRegular (2 : R)`.
     - Even with `IsLeftRegular (2 : R)` (e.g. `R = ZMod 3`), the squared Frobenius norm `8 * alignedPairCount k i j` can vanish in `R` (when `3 ∣ alignedPairCount k i j`) while `L_i L_j + L_j L_i ≠ 0`. Deducing `L_i L_j + L_j L_i = 0` from the sum of squares requires `CharZero R` (or arguing directly from `anticommEntry_eq` that `2 ≠ 0` makes each aligned entry nonzero, and scoping the nullity link to `IsLeftRegular (2 : R)` and "left zero divisor").
   - Minor wording slip at line 27: *"the norm is `4 * 2 ^ k`"* should say *"the squared Frobenius norm is `4 * 2 ^ k`"*.

2. **`e_mul_e_mul_e_signed` is narrower than its proof needs** — [AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L46-L56) (`proved` by inspection; `AGENTS.md:364`).
   - The file-level `variable` at line 46 fixes `[CommRing R] [StarRing R] [TrivialStar R]`, and line 48 only omits `[TrivialStar R]`. The proof of `e_mul_e_mul_e_signed` uses only `e_mul_e` and `mul_neg`, so it holds over `[NonAssocRing R] [StarRing R]` (matching [AssociatorPhase.lean](lean/GororobaMath/CayleyDickson/AssociatorPhase.lean#L106)).

3. **Private `repr_signed` duplicates an inline helper in `TwoTermGramMoment.lean`** — [AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L63-L69) vs. [TwoTermGramMoment.lean](lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean#L70-L74) (`proved` by inspection).
   - Both prove `(basis R k).repr (if b then -e R k p else e R k p) r = if r = p then bsign b else 0`. Since `AnticommutatorNullity` already imports `TwoTermGramMoment`, promoting `repr_signed` to `TwoTermGramMoment` would remove the 7-line duplication (low priority).

## Claim-by-claim verdict

1. **`e_mul_e_mul_e_signed`** ([AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L50-L56)): **Confirmed (`proved`)**.
   - Sign `xor (negSign k q c) (negSign k p (q ^^^ c))` agrees with `e_mul_e` and with `AssociatorPhase.e_mul_e_mul_e` ([AssociatorPhase.lean](lean/GororobaMath/CayleyDickson/AssociatorPhase.lean#L111-L119)), where `assocPhase` cancels `negSign p q ^^ negSign (p ^^^ q) x` to leave the same sign. It is not a duplicate of `e_mul_e_mul_e`, which compares the two bracketings rather than expanding to `±e (p ^^^ (q ^^^ c))`.

2. **`anticommEntry` and `anticommEntry_eq`** ([AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L59-L83)): **Confirmed (`proved`)**.
   - `anticommEntry i j c d` evaluates `(basis R k).repr (e i * (e j * e c) + e j * (e i * e c)) d`, which is entry `(d, c)` (row `d`, column `c`) of `L_i L_j + L_j L_i`. Both terms land at row `partner i j c`, and `anticommEntry_eq` gives the exact single-entry column formula.

3. **`xor_signs_eq_iff`** ([AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L91-L100)): **Confirmed (`proved`)**.
   - `i ≠ j` is **not** needed (and is rightly omitted).
   - `hi : i ≠ 0#k` and `hj : j ≠ 0#k` cannot be dropped individually: `negSign_xor_right` introduces `decide (i ≠ 0#k) ^^ decide (j ≠ 0#k)`, so the iff flips when exactly one of `i, j` is `0#k` (it also holds at `i = j = 0#k`, where both `decide` terms are `false`).

4. **`sum_sq_anticommEntry` and `sum_sq_anticommEntry_eq_finrank`** ([AnticommutatorNullity.lean](lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean#L114-L129)): **Statements confirmed (`proved`); docstring overclaims (Finding 1)**.
   - Both theorems are sound as stated; the docstring's prose reading omits the `IsLeftRegular (2 : R)` / characteristic-zero conditions needed to infer `L_i L_j + L_j L_i = 0` from the vanishing of the sum of squares.

5. **Placement, style, and proof hygiene** (`AGENTS.md`): **Confirmed (`proved` by inspection, except Findings 2–3)**.
   - Placed in `lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean` under `CayleyDickson.Tower` and imported in [GororobaMath.lean](lean/GororobaMath.lean#L112).
   - Every non-terminal `simp` uses `simp only [...]` (line 98); terminal `simp` calls (lines 56, 67, 69, 83) close their goals. No file-wide `set_option` or `decide +kernel`.

## Novelty relative to the repository

**New (`proved` by ripgrep across `lean/GororobaMath/`).**
- [AnticommutingAssociator.lean](lean/GororobaMath/CayleyDickson/AnticommutingAssociator.lean#L62-L67) relates `-(L_p L_q + L_q L_p)` to the symmetrized associator `[e_p, e_q, ·] + [e_q, e_p, ·]`, without computing its Frobenius norm or linking it to `alignedPairCount`.
- [AnticommutingPairGram.lean](lean/GororobaMath/Clifford/AnticommutingPairGram.lean#L53-L64) assumes `A * B = -(B * A)` to compute the Gram matrix of `A + ι B`.
- [TwoTermGramMoment.lean](lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean#L168-L196) proves `∑ c, ∑ d, twoTermGram i j s c d ^ 2 = 4 * 2 ^ k + 8 * alignedPairCount k i j`.
- No existing module states `∑ c, ∑ d, anticommEntry i j c d ^ 2 = 8 * alignedPairCount k i j` or its `finrank` form.

## Compute-host verification command (if docstring/generality edits are made)

```sh
lake build --wfail GororobaMath.CayleyDickson.AnticommutatorNullity && sh ci/check.sh
```
Expected: zero warnings, axiom audit and kernel replay pass (`measured` at `862c2860b` per brief).
