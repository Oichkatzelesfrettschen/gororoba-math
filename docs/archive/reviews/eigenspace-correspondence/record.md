# Eigenspace correspondence of the Gram dilation: review record

The review covers GramDilation, GramCountBridge and GramFrequencyBlocks at
699e3069e against main 65c739b69, the pool row PROOF-274: one eigenspace
correspondence replaces dil, liftLin and finrank_gram_le_dil of the count
modules, and the private sum_elim_ofLp of GramDilation replaces its copy.
Readers: agy gemini-4-neon-low and opencode subq-savant-1.4-free on one
brief, each read-only, at tier T3 (review_tier.py); the owner's reviewer
ruling of 2026-12-19 for the session (agy Neon low, Savant, the Advisor,
no Codex) answers the offer of further readers, and the Advisor reads
last. The hosted Codex round is skipped: Codex usage is exhausted until
2026-12-21. The full gate runs on the ready pull-request head before the
merge, on a credit-paid cloud build machine under the owner's ruling of
2026-12-20; both readers were static, so the gate is the rerun of the
author's build, audit and replay.

## Findings and disposition

- agy: no findings; all six claims hold on the source.
- The claim that GramSphereCoupling and the root are the only importers
  holds for importers outside the three changed modules, which import
  one another (savant nit 1). Noted.
- The axiom audit and replay results of the author's run are in the pull
  request, not the repository (savant nit 2). Boundary: the full gate on
  the ready head records them in its lean-full-gate status.
- No removed name (liftLin, liftLin_mem, finrank_gram_le_dil,
  sum_elim_ofLp') appears in ci/claims/ledger.tsv or GramSphereCoupling;
  dil and dil_isSymmetric keep their names (both readers); a grep of
  docs/ and ci/ outside docs/archive finds none of the removed names.
