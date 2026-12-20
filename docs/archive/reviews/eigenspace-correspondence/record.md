# Eigenspace correspondence of the Gram dilation: review record

The review covers GramDilation, GramCountBridge and GramFrequencyBlocks at
699e3069e against main 65c739b69: one eigenspace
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

## Gate and merge

`sh ci/check.sh` on head 879c11bb6, run on a GCP e2-highmem-8 machine
from 02:14Z to 04:51Z on 2026-12-20, exits 0: kernel replay accepts 453
tracked modules and rejects the fixture, and the axiom audit reports
19459 declarations with none outside the allow list; peak memory
53252 MB. The lean-full-gate status is posted on 879c11bb6. The merge
e1677604a differs from the gated tree by the three files of pull
request 375 (SignBent.lean, its root import and its review record),
which imports neither changed module and shares no name with them.
