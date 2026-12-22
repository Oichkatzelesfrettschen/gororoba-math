# Root guide: layout and landing behind pointers

`AGENTS.md` keeps the headings "Layout" and "Landing" with a list of the tasks that need the detail and the rules that
bind without it. `docs/layout.md` and `docs/landing.md` hold both old sections verbatim. The owner asked for the split
with a pointer to the file (2026-12-22 UTC), and asked for the later pass as a red team that argues both justification and
falsification, since the guide is what the proofs' handling rests on.

## Passes

| Pass | Reader | Commit | Outcome |
|---|---|---|---|
| 1 | `agy` on `gemini-4-neon-low` | f20b7840 | report, one finding |
| 1 | `opencode-go/subq-savant-1.4-free` at high | f20b7840 | report, five findings |
| 2 | `opencode/flint-v1.1-free` (DeepSeek refused first: free limit) | 5f4049c9 | report, ten findings |
| 2 | `grok-4.7` at high (first launch refused: login key expired) | 5f4049c9 | report, four findings |

Brief of pass 2: every old rule is classified as in the digest, reached by a trigger before it binds, or lost; each digest
bullet is attacked for being stronger, weaker or wider than its source; each finding needs a concrete failing session and
the strongest case for the text as it stands.

## Findings

| # | Finding | Reviewer | Verdict |
|---|---|---|---|
| 1 | The Landing trigger omits workflow and gate-script edits | opencode Savant | survives; fixed |
| 2 | `ci/flocq-manifest.json` is outside the Layout trigger | opencode Savant | survives; fixed, every file under `ci/` |
| 3 | The digest drops the subject directory of a new Lean module | opencode Savant | survives; fixed |
| 4 | The digest omits that no library module imports `cuda/` | agy | boundary; `lean/lakefile.toml` requires no such package, so `ci/check.sh --build` rejects the import |
| 5 | Line anchors in archived reports point at shifted lines | opencode Savant | boundary; archived records keep their bytes |
| 6 | Paths in the moved text are relative to the root | opencode Savant | survives; the head of each file states it |
| 7 | An edit of `rocq/analysis/` or its ledger meets no trigger, and no automated check catches an added axiom, an `Admitted` or a wrong ledger there | grok | survives; fixed in the trigger and the digest; the gap in the checks predates the split |
| 8 | An agent told only "known-bad input" can repair `ReplayFixture.lean`, and the pull-request checks stop before the calibration that would notice | grok, opencode Flint | survives; fixed, the bullet states what each fixture must stay |
| 9 | The citation bullet widens the rule and drops the definition of a fully gated commit | grok, opencode Flint | survives; fixed, the source sentence stands verbatim |
| 10 | Comments cite "Landing" for a list the heading no longer holds | grok | survives; fixed, a citation resolves to the file |
| 11 | The local run of `ci/check.sh` and `ci/check_rocq.sh` left the root guide | opencode Flint, grok | survives; fixed, the source sentence is back |
| 12 | The full-gate bullet omits dispatch and the pure-kernel re-check | opencode Flint, grok | survives; fixed |
| 13 | The triggers miss a `vm_compute` certificate, a toolchain or `_RocqProject` change, a retained bundle, a fork, a `trap` outside `ci/`, a rendered source and an added file | opencode Flint, grok in part | survives; fixed, each is named, and every edit under `rocq/quantum/` counts, since not every rendered source names its generator |
| 14 | "That file governs" can read as making a digest rule optional | opencode Flint; grok argues the opposite | survives; fixed, the rules bind "read or not" |
| 15 | The ledger paragraph of "Rocq sources" reads as the full list | grok | survives; fixed, it names the three other ledgers |
| 16 | The generator bullet covers the README and ledger of the K2 and Iso-lift trees | grok | survives; fixed, "the modules of" |
| 17 | The digest omits the inventories of the K2 and Iso-lift trees | opencode Flint | refuted; "Rocq sources" names `K2Split.order`, `IsoLiftColumns.order` and `ci/rocq_inventory.sh` |
| 18 | The Landing trigger lists too few gate scripts | opencode Flint | survives; fixed, any change to `ci/` |
| 19 | The digest omits that the root file imports every module | opencode Flint, grok | boundary; the bullet requires the import, and `ci/check.sh --build` fails on an omission |
| 20 | Digest and file can drift apart | grok | boundary; the rules that bind before any trigger need a place in the root guide, the gate definitions stand verbatim, and the file decides a difference |
| 21 | The moved table gives 24 h for the pure re-check while the K2 and Iso-lift trees get it weekly | grok, as a remark | boundary; the table's pure-kernel row names the `rocq` run, and the text moved unchanged |

## Advisor

The Advisor read 94010831 with these dispositions, confirmed rows 1 to 6 and 8 to 21, and raised two defects of the
repairs themselves.

| # | Finding | Reviewer | Verdict |
|---|---|---|---|
| 22 | "No scan reads `rocq/analysis/`" is too strong: the changed tier scans every changed source for a switched-off kernel check | Advisor | survives; fixed, the digest names what the scan reports and what passes it |
| 23 | The trigger "a source whose header names a generator" misses `CdSignPythonSemantics.v`, whose head names none | Advisor | survives; fixed, the trigger is the directory |
