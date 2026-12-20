# Rocq measure form of zero mass at four: review record

The review covers rocq/analysis (GramAtom.v, its axiom ledger and
inventory), ci/check_rocq_analysis.sh, the ci/rocq_inventory.sh entry, one
AGENTS.md layout bullet and docs/plans/gram-rocq-measure.md at 236ed132d
against main 65c739b69: the Rocq half of the limiting Gram law route,
its first measure-level lemma and a plan of the rest. Readers: agy
gemini-4-neon-low and opencode subq-savant-1.4-free on one brief, each
read-only and without the library, at tier T3 (review_tier.py); the
owner's reviewer ruling of 2026-12-19 for the session (agy Neon low,
Savant, the Advisor, no Codex) answers the offer of further readers, and
the Advisor reads last. The hosted Codex round is skipped: Codex usage is
exhausted until 2026-12-21.

Rerun by the integrating session on the compute workstation, rocq 9.3.0
with rocq-mathcomp-analysis 1.20.0: `sh ci/check_rocq_analysis.sh`
exits 0 at 236ed132d and at fcc11a5a9 (one module compiles with no
warning under -w all,+default, passes rocq check, axioms equal the
96-line ledger). At fcc11a5a9 a build directory inside the checkout and
one with a missing parent each exit 2 with nothing created. Planted
defects at 6a1b35341, each in a scratch worktree: an added Axiom exits 1
at the admit scan; the import attribute removed exits 1 because the
default warnings are errors; the attribute without its two non-default
classes exits 1 at the warning scan.

Owner rulings through the question tool, 2026-12-20: the import attribute
stays the route for the library's warnings, and the AGENTS.md layout
bullet stays.

## Findings and disposition

- agy: no findings; all seven claims hold on the source.
- The build directory was created before its containment check
  (savant Q3). Fixed in 54d1e6e84: the check reads the parent first.
- A grep read error read as no match in the warning and admit scans
  (savant Q2). Fixed in 54d1e6e84: status 2 fails the run; the error path
  is checked by reading the source, since no run can make its own log
  unreadable.
- The plan both promised causes.tsv rows and left the choice to the owner
  (savant W1). Fixed in fcc11a5a9: the tree keeps
  the import attribute or gains causes.tsv rows when it joins the hosted
  set, as the owner decides. The attribute is scoped to the import
  command; the warning ratchet reads only compiled trees, and this tree
  is held uncompiled.
- "Quotes every expansion" overstates the script: four unquoted words
  split or glob on purpose (savant Q1). Noted; shellcheck passes.
- The ledger is compared as written against a sorted set, so a reorder
  fails the check with an unchanged axiom set (savant L1). Boundary: the
  failure is closed and loud.
- StrictTail.atom is Rocq (rocq/quantum/GramStrict.v), which the source
  cites correctly; the brief mislocated it (savant S1). The plan's Lean
  names resolve under the AllOrders namespace shorthand (savant P1).
  Noted.
- Three boolp axioms are new to this repository's ledgers;
  propositional_extensionality appears in no other ledger, and the other
  two restate Stdlib axioms of rocq/open (savant claim 7). Recorded in
  kernel-assumptions.txt, which the check compares.
