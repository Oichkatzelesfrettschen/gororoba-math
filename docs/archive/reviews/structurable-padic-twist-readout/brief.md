# Brief: structurable tensors, parameterized p-adic splitting and twist phase readout (gororoba-math pull request 422)

Read first: the workspace/AGENTS.md, then the worktree/AGENTS.md. Work read-only: edit no tracked file and add no file to the worktree; never commit, push or stash; spawn no subagents. Read no credential, key, token or login file (~/.ssh, ~/.config, ~/.aws, ~/.netrc, any auth.json or .env) and nothing of the private documents repositories. Do not run lake, lean or rocq on this host: a separate build decides whether the proofs compile. Your own numerical checks use one Python process, under 2 GB and under 2 minutes, with scratch files under TMPDIR.

Material: the git worktree the worktree at commit e77052f09cd0ff1cdbd52eb38ff691a01646022f. Read git diff origin/main...HEAD: three modules under lean/GororobaMath/CayleyDickson/ (StructurableTensor, ParameterPadicSplitting, TwistPhaseReadout), four files under ci/ (compare_structurable, compare_twist_phase), docs/literature-crosswalk.md, docs/statements-and-proofs.md and one ledger row.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. Each headline theorem states what its docstring, docs/statements-and-proofs.md and the module header say. Falsifier: a hypothesis that is stronger, a quantifier that is narrower, or a definition that differs from the prose (star, sign, norm, index order, factor 2).
2. No theorem is vacuous or trivial: every hypothesis set has an instance, and no conclusion follows from a definition alone while the text presents it as a result. Falsifier: an unsatisfiable hypothesis, or a one-line reduction to a known identity that the text leaves out.
3. Allison's identity on the tensor product of two towers for i, j <= 3 and any parameters is the identity of the cited source, and the sedenion witness (0, 1, 0, 2, 12) breaks it. Falsifier: your own computation, or a differing definition of V_(x,y).
4. The level-2 local-global statement and the level k >= 3 indefiniteness statement follow from Hasse-Minkowski and Meyer as stated, including zero parameters. Falsifier: a parameter choice that breaks one, checked by hand or in Python.
5. The ci comparisons can fail: each mutant changes the value compared, and the Python and Lean sides do not share one source. Falsifier: a mutant that passes, or a comparison of a value with itself.
6. Row A5-755 as moved to the resolved ledger claims no more than the theorems prove. Falsifier: a phrase of the row that no theorem carries.

Report each finding with file and line, a severity, and the evidence behind it. Name also the weakest statement and what is missing. Close with the last line VERDICT: proceed or VERDICT: fix first.
