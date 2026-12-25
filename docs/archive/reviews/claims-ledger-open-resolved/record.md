# Review record: the claims ledger as an open and a resolved file

Change: `ci/claims/ledger.tsv` keeps the partial and owed rows, `ci/claims/ledger_resolved.tsv` takes the proved and
no-proof-owed rows, and the three scripts that read the ledger read both. Pull request 438. Tier T3 (`ci/`, over 300
changed lines). The first pass reads `151c7c63d`: agy, Neon high. The second reads `517e7a971` with the dispositions
of the first: opencode, `deepseek-v4.1-flash`, high. Both end with "fix first". Raw reports stay in ignored files.

Both readers confirm by their own comparison that the 1,637 rows are unchanged and filed by status, and that every
earlier rule holds across the two files. The first disabled each new rule alone: each of the four new known-bad copies
then passes, so each fails for the rule it names.

| Reader | Finding | Disposition |
|---|---|---|
| agy | `docs/statements-and-proofs.md` names one file | Fixed in `517e7a971` |
| agy | `--sort` loses a moved row when the second write fails | Fixed in `517e7a971`: both files are staged, then replaced. A blocked second write leaves both files unchanged (measured by the session and by the second reader) |
| agy | `--sort` moves a row whose status holds a typing error | Fixed in `517e7a971`: an unknown status is refused |
| agy | `cited_as_proved.py` accepts one file of the pair, and no test covers two | Fixed in `517e7a971`: exit 2, with a test |
| agy | `expected_sources.py` raises `IndexError` on an empty file | Fixed in `517e7a971`: a named error, exit 2 |
| opencode | A failure between the two replacements leaves a moved row in the staged file alone | Boundary: the staged copy and git both hold the row, and the gate then reports the missing source against `expected-sources.tsv` |
| opencode | `--sort` files a row whose source has no locator form | Boundary: the row is kept, and the check refuses it; `--sort` decides the file by status alone |
| opencode | The docstring says that `--sort` checks nothing | Fixed in `ccb6b381a`: it names what `--sort` refuses |
| opencode | The four new known-bad copies change the tables and not the joined rows | Boundary: that isolates the filing rule; the copies of the joined rows test the other rules |
| Advisor, `ccb6b381a` | `--sort` keeps both copies of a source that a merge left in the two files | Fixed: it refuses a repeated source, and the README says which copy to keep |
| Advisor | A failed second write leaves the first staged file behind | Fixed: both staged files are removed |

The Advisor held the other dispositions.

`expected_sources.py` matches 1,637 sources and `cited_as_proved.py` prints the same 82 lines before and after the
change, with gororoba-open at `bccbf8c96`.
