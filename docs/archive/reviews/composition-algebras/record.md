# Review record: composition algebras over commutative rings

Pull request 416, branch `algebra/composition-algebras`, tier T3, stacked on
pull request 415. Two readers read 3516a5ec with one brief of seven claims
and the full list of differences from the source files: `agy` on
gemini-4-neon-low, and the free `opencode-go/subq-savant-1.4-free` reader,
which reads files and can run neither git nor Lean. Their findings agree.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. The table states what the declarations prove | two rows wrong | the same two rows | fixed, see 1 and 2 |
| 2. No definition is vacuous | holds | holds, with the instances named | holds |
| 3. The differences from the source change no statement | holds | holds | holds |
| 4. Headers and notices are complete | holds | holds | holds |
| 5. No clash and no global effect on existing modules | four global instances | the same four | boundary, see 3 |
| 6. Nothing widens the trusted base | holds | holds | holds |
| 7. Scope sentences | holds | holds | holds |

## Findings and dispositions

1. Both, the row of `CompositionAlgebra/Tower` omits that the ring is
   nontrivial, names no declaration and claims the whole tower: fixed in
   89fc85b0f. The
   row names `rank_eq_two_or_exists_bijective_cayToAlgebra`, states its one
   step and says that the descent repeats it.
2. Both, the row on zero divisors names `not_isDivision_realSedenion`, which
   is weaker: fixed in 89fc85b0f, it names `exists_mul_eq_zero_realSedenion`.
3. Both, three `IsTorsionFree` instances and `CompatibleSMul.tensorProduct`
   are global instances on Mathlib types, and the root module imports them:
   boundary. The port keeps the instances of its source. No module outside
   `CompositionAlgebra` imports the port, and only three audit files import
   the root, so no existing proof sees them. A consumer that imports the
   root does.

## Third reader, on the resolved head

The owner chose `opencode-go/deepseek-v4.1-flash` for 89fc85b0f. It read the
five table rows word by word against their declarations and the three
dispositions above, and reports one finding.

4. DeepSeek, `variable {K V : Type*}` in
   `Support/QuadraticFormRadical.lean` ties `V` to the universe of `K`:
   refuted. Lean elaborates `Type*` once per name of the group:
   `IsometryEquiv.prodRadicalLift_apply_radical` of that section carries
   three universe parameters, for `K`, `V` and `P`.

## Measured

A script compared the 73 files with their sources at the named commits: 60
are equal apart from the header, the import paths and blank lines, and the
other 13 differ in 70 lines of a listing that holds one changed declaration
line, the renamed lemma.

## Advisor and gate

The Advisor asked for the fixture change of pull request 415 on this branch
before its gate, and for the fixing commits in this record: both done. On
3e0f8107 `sh ci/check.sh` in full passed on the compute workstation: 597
modules built without a warning, no declaration outside the axiom list, and
597 modules replayed through the kernel. After it only documents and docstrings change.

## Hosted Codex round

It read c72f503d and reports one finding.

5. Codex, 44 warning signs in the ported docstrings against the emoji rule
   of `AGENTS.md`: fixed. Each is written as a word in 27 files, and the
   notice of modification of each file says so. A script that strips the
   comments finds the code of the 27 files unchanged, and the prose equal
   up to the signs and the line breaks. The hosted spelling check then
   named 19 British spellings in docstrings of 10 ported files; they are
   American now, and the notices say so.
