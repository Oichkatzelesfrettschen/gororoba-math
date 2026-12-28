# Adversarial review of plane keys and pathion sections

Read AGENTS.md, docs/statements-and-proofs.md and docs/layout.md. Work only in the assigned detached public worktree. Edit no tracked file, add no file to the worktree, never commit, push, stash, submit to a provider, start a cloud resource or spawn a subagent. Read no credentials, keys, tokens, login files, private documents, private checkouts or files outside the worktree except installed tools and standard libraries. Use no network. Keep each test under three minutes and use system temporary space outside the repository. Use exact inputs only.

Read git diff 35b0b512...HEAD, the five changed files, rocq/open/verified/C582_IndexPlaneIncidence.v, C946_ZDParticipationGraph.v in that directory and the cited tower declarations. Run PYTHON=python3 then "$PYTHON" -I -B -W error docs/check_cayley_dickson_sections.py and repeat with -O. From lean run lean -DwarningAsError=true GororobaMath/CayleyDickson/PlaneKeyParticipation.lean and the same command for FourCoordinateSection.lean. The modules import only Std.

Try to falsify the stated interpretation of common keys, multiplicities, pairing of signed axes and isolated indices. Check the four-coordinate sign conventions, the factorization over fields, the eight Gram blocks and the degree argument. Distinguish kernel statements from computed facts and proposed names. Check the nonzero restriction, the unit sections, the fixed-support embedding and any overclaim about limiting measures. Test whether the checker could accept a wrong product sign or incidence. Identify structural implications with their cheapest falsifier. Give each finding a file and line or exact command and result, severity, evidence class and correction. Report checks run and checks omitted.

## Review of the corrected statements

Read `ca58aaae`. Compare `git diff 2a93399c..HEAD` and
`git diff origin/main...HEAD`. Verify each disposition and seek
additional failures in the complete change. End with a verdict.

Gemini 4 Neon high read 2a93399c. All seven findings are addressed in ca58aaae.

1. The two off-diagonal terms of gram_radius apply to blocks 0 and 3. Direct expansion gives four cross terms for blocks 1 and 2.
2. The plane overlap identity survives any assignment of rows to axes. The new basis index key sets have size six on active vertices. Unequal nonempty sets characterize adjacency. The checker counts 16 or 32 occurrences per edge.
3. The checker compares both full basis tables with the sign recursion and checks the identity and squares. Controls change an actual sign and the product convention, and test labeled incidence against swaps, shifts and a bit flip.
4. The theorem vesica requires four nonzero. The guide gives the characteristic two counterexample.
5. The guide distinguishes the labeled spectrum from the invariant bipartite spectrum.
6. The modules name the doubling convention, index order and external bridge to multiplication. The Lean statements concern closed predicates and scalar polynomials.
7. The guide restricts the summary to unit inputs, adds the one-sphere example and states the normalized trace limit and tail bound.
