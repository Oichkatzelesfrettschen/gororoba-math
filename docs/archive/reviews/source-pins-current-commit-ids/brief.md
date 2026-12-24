# Review brief: source pins at the current gororoba-open commit ids

Read first: the workspace guide at the workspace guide and this repository's AGENTS.md. You
are a hostile reader of `git diff origin/main HEAD` in this worktree (gororoba-math, two files under ci/claims/).
Change no file and write no file in any repository. Report a numbered list of findings with file, line and
evidence, then a last line VERDICT: accept or VERDICT: revise.

Claims, each with its falsifier:
1. The diff substitutes four 40-hex commit ids and changes nothing else: no sha256, path, row count or column.
   Falsifier: a changed field other than a commit id (check with a script over old and new
   ci/claims/expected-sources.tsv), or an old id left in either file.
   Old to new: 3c04c2eb0cb0580cd0eaab26992e092e7d6fa283 to fab09ab0a25fadf9ba3b28ec362ce97acaf3e263;
   4bdaf9c33c4ae9e3560c5211757b4f8af460956b to 7ada2b77e1403321038b152f6af1057791cf84fe;
   2db85464d2d1633db24b220f170917b09c174289 to 42af21c5f5c3297f90ab4f12fe72d1eac0419f84;
   924cf1da98e3247e946abcc12c7ce48c55ff59d1 to c3fe47a54b6dc0a2ccbdbf82a68e19e1eaf77560.
2. Each new id resolves in gororoba-open on GitHub (gh api repos/Oichkatzelesfrettschen/gororoba-open/commits/ID)
   and, for a sample of at least ten rows spread over the four pins, the file at that id has the pinned sha256
   (gh api .../contents/PATH?ref=ID with the raw media type, then sha256sum). Falsifier: an id that fails to
   resolve or a digest that differs.
3. ci/claims/expected-sources.tsv is what ci/claims/expected_sources.py generates or checks; run the
   repository's own check for the claims sources (find it in ci/ and the workflow files) and report its exit
   code. Falsifier: a nonzero exit.
4. No other tracked file holds one of the four old ids in a place a gate reads. Falsifier: git grep finds one
   outside docs/archive/.
