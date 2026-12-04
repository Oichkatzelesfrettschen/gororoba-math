I will review pull request 174 read-only against the eight claims, starting from the workspace and repository guides and the Rocq review rules.

The guides name the Rocq verdict rule and the generated-source gate. Next I read the checker, the generator, and the column-1 statement against those rules.

The kernel statement is the cleared global membership for column 1. It is the identity the certificate computes in `Z[i][s, v]`. It is not yet the local spanning statement the certificate records. The checker’s soundness script matches that global reading. The compile, `Print Assumptions`, and `rocq check` were not rerun.

## Findings, by consequence

1. **Binding gap (serious).** `render` rebuilds `W` and `N_H` and checks the column identity against `unit.txt`’s `U0` (`ci/quantum-sources/iso_qi_column.py:292`). `check_column.column_problems` multiplies the same cofactor by the recomputed axis unit (`check_column.py:436`). Equality of that unit with the exported polynomial, invertibility of the frames, and both germ inclusions are `unit_problems` and `frame_problems` (`check_column.py:343-409`). `render` does not call them. The header calls `iso_JG` “the retained germ J0 in another order” (`IsoLiftColumn1.v:20`). The script’s `ideal J=` is a different generating set (`map-im-qi.sing:226`); `unit.txt:8-27` is a change-of-basis with `w = 1`. One sample holds by hand: `CJ 1 3 = -i` sends `s4` to `-i*s4`, the first script generator (`unit.txt:18`). The rest of that matrix was not checked.

2. **The name is ahead of the `Prop` (serious for the certificate, honest in the header).** `iso_lift_column_1` is `in_ideal_qi iso_gens (iso_target_1 iso_lm_1)` (`IsoLiftColumn1.v:13626`). The header says the substitution `v = 1/u0` is not a Rocq theorem (`IsoLiftColumn1.v:34-37`). Ledger row A5-731 is still `owed` with proof `-` (`ci/claims/ledger.tsv:1290`) while this file is a one-column fragment of that row. `AGENTS.md:91-101` still lists ten generated sources and omits `iso_qi_column.py`.

3. **Unpinned import (low).** Importing `check_column` executes `gororoba_quantum/parallel.py` (`check_column.py:46-48`). `PINS` has five files (`iso_qi_column.py:42-48`). `ordered_map` is used by `check_column.main`, not by `load_all` or `render`. A change in `parallel.py` that only patches imports would not show up as a pin failure.

4. **`--out` (low).** `--write` can emit only pinned column 1: any other flag is refused at import (`ci/quantum-sources/quantum_checkout.py:56-65`, `iso_qi_column.py:427-428`). `--out` resolves the parent and rejects a path inside this checkout (`iso_qi_column.py:401-410`). A hard link whose path lies outside the checkout is not rejected. The write-containment block of `ci/check_quantum_sources.sh` does not call this generator.

No defect found in the sign algebra of `qcheck`, in the column-1 literals that were compared with the certificate files, or in the mutant’s inputs.

## Claims

1. **Soundness: holds on the script; compile not rerun.** `qcheck` is `Nat.eqb` on the lengths and `tall 0` on two tries (`QiCofactorCertificate.v:96-103`). `tall 0` plus `Z.mod_0_r` is exact vanishing (`:105-106`). Real try: `f_r - (c_r g_r) + (c_i g_i)`. Imaginary try: `f_i - (c_r g_i) - (c_i g_r)`. That is `gzero (gsub f (gcombo cofs gens))` (`:108-122`), and `qcheck_in_ideal` is that existence (`:68-69`, `:121-122`). The trie modulus in this proof is `0`. `qcheck_in_ideal` does not use `vm_compute`. The boolean certificates do (`:151`, `:157`). Hand review found no weaker `Prop` than the name.

2. **Statement: the cleared one-term membership; kernel run not rerun.** Rendered scalars are `M = 32`, `den = 524288`, `dW = 1`, `dN = 1` (`IsoLiftColumn1.v:3216-3219`), all nonzero as literals. `iso_lm_1` is only `(6, (0, 1))` (`:3221`), matching `column-1.txt:6` (`(1/524288*i)`; the other sixteen `LM` lines are `0`). `iso_selected` matches `induced-im.json:422-439`. Entry 6 is `33`, so the selected quadruple is index 32. In `combinations(1..9, 4)`, that quadruple is `(1, 3, 6, 9)`. The rendered list starts `(1, 2, 3, 4)` and ends `(6, 7, 8, 9)` (`IsoLiftColumn1.v:47`). `iso_header_1` is `(1, 2, 4, 6)` (`:3220`), the first `HP[hq]` line (`map-im-qi.sing:263`). Generators: four `iso_JG`, then `v*u0 - 1`, then `flat_map` of `seq 0 9` over the quadruples (`:3212-3214`), which is `4 + 1 + 9*126 = 1139`. `u0`’s constant term is `(-64, 0)` (`:3188`), matching `unit.txt:6`. No generator other than `v*u0 - 1` evaluates to a unit at the origin: the four germs are nonconstant (`:3196-3202`), and each Pfaffian product carries an `s_r`. The ideal is proper: send every `s_j` to `0`. Then `u0` becomes `-64`, the generator becomes `-(64v + 1)`, and `Z[i][v]/(64v + 1)` is not the zero ring. That quotient argument is a hand proof, not a Rocq theorem.

3. **Design: holds.** The `Prop` is global. `iso_u0_origin` proves the constant term is not `(0, 0)` (`:13617-13618`), not the value `-64`. The ideal is not the unit ideal, by the quotient above. An `AV` cofactor is present at generator index 4 (`:9170`), so `v*u0 - 1` is used.

4. **Mutant: construction holds; rejection not rerun.** `k0 = min` of the nonzero `Lm` keys (`iso_qi_column.py:257-258`). Column 1’s only nonzero key is `6`, and the mutant list is `(6, (0, -1))` (`IsoLiftColumn1.v:3222`). The two `qcheck` calls differ only in that sign (`:13626-13634`). A `false` result is the rejection of that sign, once the unnegated check is `true`. Both `vm_compute` steps were not rerun.

5. **Binding: partial.** The five `PINS` cover `column-1.txt`, `unit.txt`, `check_column.py`, `map-im-qi.sing`, and `induced-im.json`. `W`, `N_H`, the header, `selected_weight`, and the comparison of `Lm` with `sympy`’s inverse of `G` are on the render path (`iso_qi_column.py:232-250`). Rocq does not check those pins. The germ and axis-unit identifications are the gap in finding 1. `parallel.py` is the unpinned read in finding 3. `--write` cannot place an unpinned column in the checkout. `--out` has the hard-link residual in finding 4. Pin equality of the five hashes was not recomputed. The literals above were compared by reading.

6. **Trusted base: mechanism holds; reports not rerun.** Both files end with `Print Assumptions` (`QiCofactorCertificate.v:159-160`, `IsoLiftColumn1.v:13636`). The script has no `Admitted`, `Axiom`, or `native_compute`. `qcheck_in_ideal` is `ring` and `lia` over the trie lemmas. `iso_lift_column_1` reduces the boolean by `vm_compute` (`:13629`). `vm_compute` is invisible to `Print Assumptions` and is re-checked by `rocq check` with `-bytecode-compiler no` (`write-rocq-proofs` trust table). The push `rocq` job sets `ROCQ_CHECK_VM=1` (`AGENTS.md:619-623`), so that job’s checker uses the bytecode machine the compiler used. The nightly pure reduction is the run that drops it. What `vm_compute` adds is that bytecode compiler and VM, not an axiom. The four new `allowed.tsv` rows (`:827-828`, `:851-852`) are `deprecated-transitive-library-file-since-Stdlib-9.0` and `disj-pattern-notation`, the Require-line pair in `causes.tsv:5-6`, the same pair as `K2CofactorCertificate.v`. They do not encode a proof hole. Whether the build printed only those four was not rerun.

7. **Scaling: ratios check; the span total is the column rate; runs not rerun.** `688406/385404 = 1.786`, which rounds to `1.79`. `44.7` against the midpoint `24.45` s is `1.83`. Per product, column 16 is about `1.04` times the fast column-1 rate, so a superlinear trie is not supported on this span. `4783355/385404 * [24.1, 24.8]` s is `299` to `308` s. The stated `303` to `310` s sits just above that band and does not use the `1.3` to `1.5` factor measured on five large identities. The `5.6` to `22.9` factor on identities of at most `206` products is a fixed cost becoming visible on a small job. The figure “literal elaboration at 53 percent of column 1” is not in the sources read here. The `542` to `555` s total for seventeen columns cannot be recomputed from the two product counts given. The block of eight at load `50` (`50.3` s on `379590` products, about twice the column rate) is confounded by that load.

8. **Scope: holds.** The diff adds `QiCofactorCertificate.v`, `IsoLiftColumn1.v`, the generator, two project lines (`rocq/quantum/_RocqProject:70`, `:81`), four warning rows, and one calibration pair. Columns 2 to 17, the span certificate, the localization, and the frame and germ identifications are not Rocq theorems.

## The bridge

The certificate needs: in `R = S^{-1} Q(i)[s1..s9]`, with `S` the polynomials whose value at the origin is nonzero,

`H_1 - Lm[6, 1] PF_(1,3,6,9) ∈ J0 R + (s1..s9) (PF_1, .., PF_126) R`.

The kernel has the cleared preimage. The missing theorem is:

Let `ψ : Q(i)[s, v] → R` fix the `s_j` and send `v` to `u0^{-1}`. This map exists once `u0(0) = -64`, hence `u0 ∈ S`, and once `H_1`, `PF_a`, and `J_g` have no `v` (the generator checks that in Python; Rocq does not). Then `ψ(v u0 - 1) = 0`. Cofactors may contain `v` (`IsoLiftColumn1.v:9170` and the following terms); `ψ` evaluates them at `v = u0^{-1}`, with denominator a power of `u0`, which lies in `S`. From `T ∈ (J_g, v u0 - 1, s_r PF_a)` with `T = 32 * 524288 * (H_1 - (i/524288) PF_(1,3,6,9))`, apply `ψ` and cancel the scalar in `Q(i)×`. The remaining hypothesis is `J_g R = J0 R`, which is the `CW`/`CJ` matrix, not a Rocq proof.

## Weakest link

The kernel sees literal polynomials and a `vm_compute` boolean. The proof that those literals are this Singular column is `render`, which does recompute `W` and `N_H` and does check `Lm` against the pinned map, and which does not run the germ or axis-unit checks. Those two checks are exactly the steps that identify `iso_JG` and `iso_U0` with `J0` and `Pf(B)|axis Pf(B_H)|axis`.

## Columns 2 to 17

Use one generated file with shared `iso_gens` and seventeen lemmas. The trusted base stays the bytecode VM plus, on the nightly run, kernel conversion. Sixteen extra files repeat the frame literals (about a quarter of this 13,636-line file) and make a parallel `make` multiply the `1.87` GB peak. One file, seventeen sequential `vm_compute` proofs, peaks near the largest column if each proof is discarded after `Qed`. Review stays on the generator and `QiCofactorCertificate.v`; the cofactor literals stay unreadable either way. A compile-time read of an external file needs a plugin, which `Print Assumptions` ignores and `rocq check` does not load, so it widens the base and leaves the checker blind. Keep the data as Gallina literals.

## Conjectures

- The other sixteen columns satisfy the same `qcheck` identity in this ideal. Falsifier: `--column k` renders a target whose `qcheck` is `false`. Cheapest test: compile column 16, the largest product count already stated.
- `J_g` and the script’s `ideal J=` generate the same ideal over `Q(i)` through `unit.txt`’s `CW`/`CJ`, and the exported `U0` equals `axis_unit`. Falsifier: `unit_problems` returns a residual. Cheapest test: that function on the pinned files. Not run here.
- A large span identity keeps the `1.3` to `1.5` per-product premium over column 1, so `303` to `310` s is low. Falsifier: one large identity, compiled alone, lands inside the column-1 rate. The load-`50` block does not decide it.
