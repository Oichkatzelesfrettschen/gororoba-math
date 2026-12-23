# Brief: gororoba-math PR 410, sharp ends of the mixed Gram blocks in Lean (second pass)

Read first: AGENTS.md of this repository, docs/statements-and-proofs.md, then lean/GororobaMath/CayleyDickson/GramExtremes.lean and the file it builds on, GramGap.lean in the same
directory. Work read-only: change no file, never commit, push or stash, spawn no agents. Lean builds do not run here; the build, the axiom report and the leanchecker replay were run by the acting session.
Order of work: write your first draft of the report within 10 minutes of starting, then improve it. Read at most 12 files. Run at most 6 short commands. The run is stopped after 40 minutes, and a run without a report counts for nothing. End with the full report as your final message.


Material: branch cayley-dickson/gram-mixed-extremes at 0abe168c5, git diff origin/main...HEAD (saved as docs/local/briefs/pr410.diff).

## Mathematics
A mixed block of the signed XOR Gram map at ambient dimension D = 2m+2 is -I + 2a. The channels a and b double by copy and border; first is the block at D = 4, central the block a = 0, b = J - I, step the doubling.
Claim: for m >= 3 every eigenvalue of a lies in [-(m-3)/2, m-3], of b in [-(m-1)/2, m-1], so of the mixed block in [-(m-2), 2m-7] = [-(D/2-3), D-9], and both ends are attained at every level that the statements name.

## Findings so far
| Reader | Finding | Disposition | Evidence |
|---|---|---|---|
| Neon 1, Savant 3 | upperAttained names no block and no nonzero vector | survives, fixed in 0abe168c5 | it constructs a DeepBlocks block and a nonzero vector |
| Neon 2, Savant 4 | a bare simp before the last tactic | survives, fixed in 0abe168c5 | simp only |
| Neon 3 | zeroOfMul repeats a private lemma of GramGap.lean | boundary | that lemma is private, and GramGap.lean keeps its cited bytes |
| Neon 4, Savant 5 | docstrings of lowerAttained and pairVector | survives, fixed in 0abe168c5 | reworded |
| Savant 1, 2 | the sharp bound fails for Blocks with a central label of two representatives | survives as a scope statement, fixed in 0abe168c5 | the DeepBlocks docstring gives the counterexample (eigenvalue -2 at m = 5) and why m = 2 occurs at no power of two |
| Savant 6 | missing DecidableEq | refuted | the file compiles with warnings as errors |
| Savant conjectures | full spectrum, nullity | proved in prose in gororoba-quantum PR 1336 | not claimed here |
| Nemotron | all six claims hold | no finding | - |

## Claims under review (each a claim, not a fact)
1. channelExtremes and mixedExtremes state the intervals above for DeepBlocks and nothing wider or narrower. Falsifier: a hypothesis or a convention (Within on 2l, positive q) that makes a statement weaker than its docstring.
2. DeepBlocks contains every block of the tower D = 2^n, n >= 3. Falsifier: a label sequence of the tower that no constructor builds.
3. upperAttained, differenceLower and lowerAttained attain the ends on blocks that DeepBlocks builds. Falsifier: a zero vector, a wrong eigenvalue, a level left out without a word in the docstring.
4. No docstring claims a result about the native signed XOR operator.
5. The theorem names, the import line in GororobaMath.lean and the docstrings follow this repository's rules.

## Output
Findings ranked by consequence, each with file and line, a status (proved, computed, hypothesis) and the cheapest test. Then one conjecture the recursion supports that neither module states, with its falsifier. Under 120 lines.
