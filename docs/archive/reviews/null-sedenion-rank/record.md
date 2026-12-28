# Review record: the kernel generators of a generic null sedenion are independent

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/NullSedenionRank.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS), a search of the library
for the two new theorem names (each declared once) and `sh ci/check.sh --quick`. A build of the root module is not run:
the workstation lease was held by another job. Attempts at the upper bound of the generic row (from the bound 10 of
SedenionNullityBound.lean) and at the row of nullity 6 stop at their goals and are not part of the change.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The docstring says the rows of nullity 6, 8 and 10 lie beyond the bound of SedenionNullityBound, which proves an upper bound | Iceman contributor, on 8220b82b | survives | it names what each module holds |

The reader checked the four generators and the coefficients of both halves by hand and found rank 4 at a generic null sedenion over GF(101).
