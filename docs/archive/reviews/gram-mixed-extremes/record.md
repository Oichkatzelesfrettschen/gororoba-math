# Review record: extreme eigenvalues of the mixed Gram blocks

Pull request 410, branch `cayley-dickson/gram-mixed-extremes`. Tier T3 (over 300 changed lines). First pass: agy on gemini-4-neon-low, Savant and Nemotron.
Second pass, chosen by the owner: Grok, Qwen and a free Savant run on `brief.md`. The Advisor read last, at 0688172a1, and found no fault.

## First pass

The table "Findings so far" of `brief.md` holds the first pass with its dispositions.

## Second pass

| Reader | Finding | Disposition | Evidence |
|---|---|---|---|
| Qwen 1, Savant b 6 | upperAttained assumes a nonempty index type without saying so | survives, fixed in f69d635fa | docstring |
| Qwen 2 | the tower coverage of DeepBlocks rests on an identification that is not formalized | boundary | the module docstring and the pull request state it |
| Qwen 3, Savant b 3 | no named theorem attains the upper end at D = 8 | survives, fixed in f69d635fa | the docstring points to lowerAttained 0 |
| Qwen 4, Savant b 7, Grok | zeroOfMul repeats a private lemma | boundary | GramGap.lean keeps its cited bytes |
| Qwen 5 | the label arithmetic of the docstrings is prose | boundary | labels enter no statement |
| Savant b 5 | m is a mass, not a dimension | survives for upperAttained, fixed in f69d635fa | "of mass n" |
| Savant b 9 | DeepBlocks.blocks and channelExtremes carry no docstring | boundary | the module docstring states both intervals and the convention |
| Grok 1 | no theorem shows that DeepBlocks holds every tower block | boundary | stated as residual risk |
| Grok 2 | the upperAttained docstring names a tower label as if proved | survives, fixed in 0688172a1 | the block is named by its construction and the label marked as a convention |
| Qwen conjecture | the upper end of the difference channel is not attained above a step with m >= 5 | follows from borderWithin, not stated | the reader's three cases |
| Savant b conjecture | the lower end is attained only at m = 2^j - 1 | open, not claimed | - |
| Grok conjecture | the copied complete block has eigenvalues -2, 0 and 2(n-1) | follows from the multiset recursion of gororoba-quantum PR 1336 | not claimed here |

Three edits after the first pass change docstrings only. The build, the axiom report and the leanchecker replay ran at 0abe168c5; the hosted build covers
the later heads.
