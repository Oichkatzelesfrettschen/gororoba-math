#!/bin/sh
# Check both radial implementations against one expression per real function.
# Run after building the Lean library. Rocq checks the source in isolation.
set -eu
root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'trash-put "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

quaternion='exp (-4*x) * (1 + 4*x + 8*x^2) / 4'
octonion='(exp (-(2*(4*x))) * (3 + 2*(4*x) + (2*(4*x))^2/2 + (2*(4*x))^3/6 +
  (2*(4*x))^4/24 + (2*(4*x))^5/120 + (2*(4*x))^6/720) +
  exp (-(4*x)) * (2*(4*x) + (4*x)^3/3 + (4*x)^5/60)) / 8'
gain='1 + x^3/3 + 5*x^4/12 + 4*x^5/15 + 4*x^6/45'

cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.GramFrequency
cp GororobaMath/CayleyDickson/GramComparison.lean "$work/Radial.lean"
cp "$root/rocq/quantum/GramComparison.v" "$work/Radial.v"
cat >>"$work/Radial.lean" <<LEAN

namespace GramLimit
open Real
example (x : ℝ) : Reflection.lower x = $quaternion := by
  unfold Reflection.lower
  ring
example (x : ℝ) : Comparison.octonion x = $octonion := by
  unfold Comparison.octonion Frequency.e5
  ring
example (x : ℝ) : Comparison.gain x = $gain := by
  unfold Comparison.gain
  ring
end GramLimit
LEAN
cat >>"$work/Radial.v" <<ROCQ

Import RadialComparison.
Goal forall x : R, quaternion x = $quaternion.
Proof. intro x. unfold quaternion. field. Qed.
Goal forall x : R, octonion x = $octonion.
Proof. intro x. unfold octonion. field. Qed.
Goal forall x : R, gain x = $gain.
Proof. intro x. unfold gain. field. Qed.
ROCQ
lake env lean "$work/Radial.lean"
(cd "$work" && opam exec --switch rocq-9.3 -- rocq compile Radial.v)
# Only the reference uses x in its sixth-degree term. Both sources use y.
for ext in lean v; do
  sed 's@4\*x\^6/45@4*x^6/44@' "$work/Radial.$ext" >"$work/Mutant.$ext"
  grep -Fq '4*x^6/44' "$work/Mutant.$ext"
done
if lake env lean "$work/Mutant.lean" >"$work/lean.log" 2>&1; then
  echo 'Lean accepted the altered gain' >&2
  exit 1
fi
grep -q 'unsolved goals' "$work/lean.log" || { cat "$work/lean.log" >&2; exit 1; }
cd "$work"
if opam exec --switch rocq-9.3 -- rocq compile Mutant.v >rocq.log 2>&1; then
  echo 'Rocq accepted the altered gain' >&2
  exit 1
fi
grep -q 'not a valid field equation' rocq.log || { cat rocq.log >&2; exit 1; }
echo 'compare_radial: both provers verify three identities and reject the altered gain'
