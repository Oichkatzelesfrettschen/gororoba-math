# Review record: the nullity of a null sedenion is the dimension of an octonion associator space

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/NullSedenionAssociator.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module (PASS), a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. The closed form of `x (x* y)` was first checked as an exact polynomial
identity in SymPy and at 50 random points over F_13, and `dim assocSpace = 4` on 200 samples of the
generic row over F_13. The full gate is not run.

An attempt at the generic-row bound reduces it, by this module and rank-nullity, to the goal
`4 ≤ finrank (range (associatorMap K 3 a b))`, which stays open. For `re a = 0` the module gives
only `nullity ≤ 2 dim assocSpace`, and `omega` finds no proof of `nullity ≤ 4` from it.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
