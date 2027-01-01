# Review of the records past a Cauchy horizon

## Brief

The claims: the five theorems of `lean/GororobaMath/Relativity/HorizonRecords.lean`; the fragment of `docs/literature-crosswalk.md` against
the definitions of the upstream comparator statement; the reading of Paper I of openai/math family 390 at a2bbc6fd79; the decay threshold of
the weighted norm; the coexistence with the generic results near Kerr. The falsifier of each is a hypothesis that nothing satisfies, a
definition misread, a page that says something else, or a sentence that credits this repository with an upstream result.

## Readings

Gemini Neon high read 536998404. Mistral 5 Flash and DeepSeek V4.1 Flash read 8993ba9ff with its fixes, and Iceman read 0151a2527.

| # | Finding | Disposition |
|---|---|---|
| 1 | a section is cited and unused, page references are incomplete, upstream claims stand in the indicative (Gemini) | Fixed in 8993ba9ff |
| 2 | the decay threshold needs a bound on the derivatives; an oscillating field breaks it (Gemini) | Fixed in 8993ba9ff |
| 3 | the fragment calls one clause of one upstream theorem "the conclusion", and the key of formalization.yaml is misquoted (Gemini) | Fixed in 8993ba9ff |
| 4 | the derivative lemma needs n derivatives alone; `exists_branches` is stated for real values; the import is wider than needed (Gemini) | Fixed in 8993ba9ff |
| 5 | quasianalytic classes serve as well as analytic ones (Gemini) | Fixed in 8993ba9ff: `subsingleton_of_determined` takes any class fixed by derivatives |
| 6 | the fragment named no crossing time (session) | Fixed in 8993ba9ff: the conclusion stands at `endTime` |
| 7 | the sentence on a class of records leaves out the equal derivatives and is false as written (DeepSeek) | Fixed in 25e415b89 |
| 8 | the reason given for several analytic extensions is not the operative one (Mistral, DeepSeek) | Fixed in 25e415b89 |
| 9 | the quasianalytic step follows from the definition, not from the Denjoy–Carleman theorem (Mistral, DeepSeek) | Fixed in 25e415b89 |
| 10 | "clauses of the theorem" is ambiguous; a docstring leaves out the hypotheses (DeepSeek) | Fixed in 25e415b89 |
| 11 | hypothesis: the flat example has one analytic record (DeepSeek) | Refuted by a deduction by hand in 0151a2527, which Iceman attacked and accepted: no member of the family has one |
| 12 | the flat deduction compresses the step from condition (7.4) to isolated zeros (Iceman) | Fixed in the commit that adds this record |
| 13 | "clauses of the conclusion" stays opaque (Iceman) | Fixed in the commit that adds this record: the assumed definitions are named |
| 14 | `exists_branches` is a generic name (Iceman) | Boundary: the namespace `Relativity.HorizonRecords` gives the object |
| 15 | the analyticity of the extensions of Chruściel and Isenberg is unverified (Mistral) | Fixed in the commit that adds the ruling: the page says that the abstract leaves it open |
| 16 | conjecture: in the flat family no record lies in a quasianalytic class either (Iceman) | Holds by the same deduction, now one sentence of the page |
| 17 | conjecture: for every s > 1 the vacuum data admit a continuum of extensions of Gevrey class s (Gemini) | Left open below |

Two seats gave no report. Andorra on Qwen 4 35B ended after 28 minutes and 106 tool calls with the provider error "Authentication cancelled",
and the Sonnet fallback met a spent quota.

## Checks

On Lean 4.38.0-rc2: the module builds under `--wfail`, passes the kernel replay and rests on the three standard axioms. The fragment compiles
after a copy of the upstream challenge file with the same axioms. 

## Advisor

Ruling on 4362f65f1: the module, the fragment and dispositions 1 to 14 stand. Its points on wording, on the cause of the missing report and on
the three conjectures are met in the commit that adds this section. The result of the root build stands in the pull request.

Hosted checks: not run, since GitHub starts no job. `ci/check.sh --quick`, `ci/main_gate.sh` and `ci/check_us_spelling.py` ran by hand.

## Left open

- Whether the strip construction of Paper I, Section 7.2, keeps controls of Gevrey class s for every s > 1, so that the branching survives in
  each such class. A loss of derivatives that leaves the class refutes it. In one variable exp(−t^(−1/(s−1))) gives the family.

- Whether any extension built from the data of Paper I, Theorem A, has an analytic tidal record at the crossing. The lemma allows at most one
  for each observer and axis. One label with an analytic record refutes the guess that none has.
- No upstream module of the family was built or replayed.
