#!/bin/sh
# Usage: sh ci/compare_moreno.sh
# Both kernels check the same eight symbolic images on every normalized pair.
# Lean sends C to c. Rocq sends D to d, hence (AB)D to c = (ab)d.
set -eu

root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

cd "$root/lean"
lake build --wfail GororobaMath.CayleyDickson.MorenoTopology
cd "$work"
for m in CdTowerReal CdAnnihilatorSymmetryReal GramTurn NearbyFrames NearbyRotation \
  NearbyAxis KernelTests FrameKernel MorenoTopology; do
  cp "$root/rocq/quantum/$m.v" .
  opam exec --switch=rocq-9.3 -- rocq compile -Q . "" -w all,+default "$m.v"
done

cat >Columns.lean <<'EOF'
import GororobaMath.CayleyDickson.MorenoTopology
namespace CayleyDickson.Tower.ComplexAxis.Moreno
private def prod (x y : O) := x * y
local notation "unitO" => (1 : O)
variable (p : Pairs)
-- The reference generators have fixed coordinates in the tower.
example : A = mk (mk (mk (0 : Tower ℝ 0) 1) 0) 0 := rfl
example : B = mk (mk 0 (mk (1 : Tower ℝ 0) 0)) 0 := rfl
example : C = mk (0 : H) 1 := rfl
example : p.val.2.1 = p.val.1.1 * p.val.1.2 * p.val.2.2 := by
  have h : C = A * B * D := by
    have sa : star (e ℝ 2 1#2) = -e ℝ 2 1#2 := by
      apply star_eq_neg_of_re_eq_zero
      rw [← dot_one_right, ← e_zero (R := ℝ) 2, dot_e_e]; simp
    simp [D, C, A, B, mk_mul_mk, sa, e_mul_e, negSign, BitVec.msb, neg_mk]
  have t := congrArg (linear (forward p)) h
  rw [linear_mul, linear_mul] at t
  have r := back_forward p
  rw [← r]
  exact t
EOF
cat >Columns.v <<'EOF'
From Stdlib Require Import Reals.
Require Import CdTowerReal MorenoTopology.
Definition prod := mul 3.
Definition unitO := one 3.
Definition C := prod (prod A B) D.
Open Scope R_scope.
Example axis_a : A = (((0,1),(0,0)),zero 2) := eq_refl.
Example axis_b : B = (((0,0),(1,0)),zero 2) := eq_refl.
Example fourth_axis : D = (zero 2,one 2) := eq_refl.
Section Images.
Variables a b c d : cd 3.
Let p : cd 5 := ((a,b),(c,d)).
Hypothesis h : pairs p.
Example conversion : c = prod (prod a b) d.
Proof. exact (proj2 (proj2 (proj2 (proj1 (pairs_iff a b c d) h)))). Qed.
Lemma readings : extend p A = a /\ extend p B = b /\ extend p C = c.
Proof.
  pose proof (recover p h) as e. unfold evaluate in e.
  exact (conj (f_equal (fun z : cd 5 => fst (fst z)) e)
    (conj (f_equal (fun z : cd 5 => snd (fst z)) e)
      (f_equal (fun z : cd 5 => fst (snd z)) e))).
Qed.
EOF

# Each row gives one input in the common generator convention and its image.
cat >>Columns.lean <<'EOF'
private def entryA (q : Pairs) := q.val.1.1
private def entryB (q : Pairs) := q.val.1.2
private def entryC (q : Pairs) := q.val.2.1
example :
EOF
cat >>Columns.v <<'EOF'
Lemma wrong_axis : extend p D <> c.
Proof.
  destruct readings as [_ [_ k]].
  destruct (extend_auto p h) as [_ [_ [_ [_ [inj _]]]]].
  intro e. rewrite <- k in e. apply inj in e.
  apply (f_equal (fun x : cd 3 => fst (fst (snd x)))) in e.
  unfold C,prod,A,B,D in e.
  cbn [fst snd zero one mul conjugate scale add] in e.
  ring_simplify in e. exact (R1_neq_R0 e).
Qed.
Let entryA (q : cd 5) := fst (fst q).
Let entryB (q : cd 5) := snd (fst q).
Let entryC (q : cd 5) := fst (snd q).
Example columns :
EOF
count=0
while IFS='|' read -r input image; do
  count=$((count + 1))
  echo "    linear (forward p) ($input) = ($image) ∧" >>Columns.lean
  printf '    extend p (%s) = (%s) /\\\n' "$input" "$image" >>Columns.v
done <<'ROWS'
unitO|unitO
A|entryA p
B|entryB p
(prod A B)|(prod (entryA p) (entryB p))
C|entryC p
(prod A C)|(prod (entryA p) (entryC p))
(prod B C)|(prod (entryB p) (entryC p))
(prod (prod A B) C)|(prod (prod (entryA p) (entryB p)) (entryC p))
ROWS
test "$count" -eq 8
cat >>Columns.lean <<'EOF'
    True := by
  have i : linear (forward p) A = entryA p := congrArg entryA (back_forward p)
  have j : linear (forward p) B = entryB p := congrArg entryB (back_forward p)
  have k : linear (forward p) C = entryC p := congrArg entryC (back_forward p)
  have u : linear (forward p) 1 = 1 := (forward p).property.2.1
  simp only [prod, linear_mul, i, j, k, u, and_self]
end CayleyDickson.Tower.ComplexAxis.Moreno
EOF
cat >>Columns.v <<'EOF'
    True.
Proof.
  destruct readings as [i [j k]].
  destruct (extend_auto p h) as [_ [_ [u [m _]]]].
  unfold prod,unitO. rewrite !m,i,j,k,u. repeat split.
Qed.
End Images.
EOF
(cd "$root/lean" && lake env lean -DwarningAsError=true "$work/Columns.lean")
opam exec --switch=rocq-9.3 -- rocq compile -Q . "" -w +default Columns.v

# Replacing the fifth input alone must break the corresponding image.
sed 's/extend p (C) =/extend p (D) =/' Columns.v >Wrong.v
if opam exec --switch=rocq-9.3 -- rocq compile -Q . "" Wrong.v >wrong.log 2>&1; then
  echo 'compare_moreno: accepted the unconverted generator' >&2
  exit 1
fi
grep -F '(in proof columns): Attempt to save an incomplete proof' wrong.log >/dev/null || {
  cat wrong.log >&2
  exit 1
}
echo 'compare_moreno: eight common images checked, unconverted generator rejected'
