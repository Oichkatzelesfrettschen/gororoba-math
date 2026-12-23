# Brief: claims-ledger rows C-168, C-1342 and C-1796 at the registry merge that supersedes two (gororoba-math)

Read first: `AGENTS.md`, `ci/claims/README.md` and the docstring of `ci/claims/expected_sources.py`. Work
read-only: change no file except your report; never commit, push or stash; spawn no subagents. You may run git,
read files, and run `python3 -I ci/check_claims_ledger.py` (seconds). `ci/claims/expected_sources.py` needs
checkouts of gororoba-open and gororoba-quantum named by `GOROROBA_OPEN` and `GOROROBA_QUANTUM`; run it only if
both are readable.

Material: this worktree, branch `claims/supersession-pin`, reviewed commit 685213858
(`git diff origin/main...685213858`). Four files change under `ci/claims/`.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. gororoba-open commit 924cf1da98e3247e946abcc12c7ce48c55ff59d1 (the merge of its pull request 312) holds C-1342
   and C-168 with status Superseded and unchanged statements, and registers C-1796. Status: computed
   (`git show 924cf1da9:registry/claims.toml` in gororoba-open). Falsifier: another status or statement there.
2. `registry_pin` returns `SUPERSESSION_COMMIT` for exactly C-168, C-1342 and C-1796, and `Repositories.claims`
   reads that commit, so check 6 of the script (a Superseded claim never reads `proved`) reads the new status.
   Status: computed by reading `ci/claims/expected_sources.py`. Falsifier: a code path that still reads these
   claims at `OPEN_COMMIT`; a claim the new set captures by mistake.
3. The new known-bad copy "a superseded claim at the commit that still asserts it" is rejected for the pin and
   for no other reason. Status: measured: before `--write` rewrote the list the script exited 2 with
   "calibration accepted" that copy (the list still held the old commit, so the copy equaled the baseline), and
   after the rewrite it exits 0. Falsifier: the copy is rejected by a check other than the commit comparison, or
   it would be rejected even without the new pin.
4. Row `gororoba-open:C-1796` reads `partial`, placement `lean`, quantifier `every-level`, on
   `lean/GororobaMath/CayleyDickson/ScaledPairAnnihilator.lean:CayleyDickson.Tower.re_halves_eq_zero_of_mk_mul_eq_zero`.
   The theorem states, over an ordered commutative ring with trivial star and no zero divisors, that both halves
   of each factor of a vanishing product of nonzero elements of level k + 1 have real part 0. The registry
   statement adds a count: at 128D the rule excludes 253 of the 8,128 unordered index pairs. Status: reading.
   Falsifier: the theorem's hypotheses are narrower than the registry's ("at every dimension D = 2^n"; D = 1 has
   no pair structure); "real part of each half is 0" is not "coordinates at e_0 and e_(D/2) are 0" under the
   library's basis convention; a declaration of the library does state the count; `proved` is the status the
   rules of `ci/claims/README.md` ("Rules") give.
5. Rows C-1342 and C-168 read `no-proof-owed`, placement `none`, clause `Outside the clauses: the source does not
   assert the claim`, and their notes name the successors correctly. Falsifier: the README's rule for a
   superseded claim gives another clause; the note misstates what C-1795 or C-1796 says.
6. The README counts are right after the change: 509 registry rows in the ledger, 212 rows under the
   not-asserted clause, and no other count or commit in `ci/claims/README.md`, `AGENTS.md` or `docs/` went stale.
   Status: computed with awk over column 1 and column 5 of `ci/claims/ledger.tsv`. Falsifier: a recount.
7. The ledger stays sorted by source in byte order with unique sources, and the diff of `ledger.tsv` touches
   three rows only. Falsifier: `git diff --stat` or a sort check.

## Questions to answer

- Defects: code, claims and records, with file:line.
- Should C-1795 (the 128D count of 6,942 of 7,875 pairs, successor of C-168) have a row? Its series C-156 has
  none. Name the README rule that decides.
- Conjecture where nothing is posited: other registry claims whose status changed after `OPEN_COMMIT` and whose
  ledger rows therefore assert something the registry withdrew; give the cheapest command that lists them.

Report ranked by consequence, every finding tied to a file:line or a command with its output, each marked proved,
computed, measured or hypothesis. Print it as your answer, under 120 lines.
