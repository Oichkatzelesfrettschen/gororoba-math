#!/bin/sh
# Compare both Rees matrices in E8ConjugationMap.v with the two retained
# Pfaffian scripts. Singular multiplies the actual C and F over Q[i,s1,...,s9]
# with i free. Rocq compares all coefficients of C, F and F^t C F, so the
# equality also holds after quotienting by i² + 1. A sign change in F must
# change the resulting product for each cell.
#
# GOROROBA_QUANTUM names the source checkout. ROCQ_BUILD_TREE names the
# rocq directory of a build tree produced by make rocq.
set -eu

: "${GOROROBA_QUANTUM:?set GOROROBA_QUANTUM to the gororoba-quantum checkout}"
: "${ROCQ_BUILD_TREE:?set ROCQ_BUILD_TREE to BUILD_DIR/rocq from make rocq}"
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
tree=$(CDPATH='' cd -- "$ROCQ_BUILD_TREE/quantum" && pwd)
scripts="$GOROROBA_QUANTUM/docs/evidence/a5-exceptional-fibers/working/runs/e8-pfaffian-schur-identity"
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

for module in CdTwistedProduct CdTowerRing Pfaffian StiefelA5Certificate StiefelA5Pfaffian E8ConjugationMap E8ReesPfaffian; do
  if ! cmp -s "$tree/$module.v" "$root/rocq/quantum/$module.v" ||
    [ ! -f "$tree/$module.vo" ] || [ "$tree/$module.vo" -ot "$tree/$module.v" ]; then
    echo "compare_rees_matrices: stale source or object for $module; run make rocq" >&2
    exit 2
  fi
done

cat >"$work/CompareRees.v" <<'ROCQ'
From Stdlib Require Import List BinIntDef.
Require Import E8ConjugationMap StiefelA5Certificate.
Import ListNotations.

Definition square15 (reference : list (list SPoly)) :=
  andb (Nat.eqb (length reference) 15) (forallb (fun row => Nat.eqb (length row) 15) reference).
Definition matches (value : nat -> nat -> ZP) (reference : list (list SPoly)) :=
  andb (square15 reference)
    (allpairs (fun a b => peq (value a b) (toP (nth b (nth a reference []) [])))).
ROCQ

for cell in nm np; do
  case "$cell" in
    nm) pin=13414f6532da66018468ed4706d1b3264b815357f1989330173603de1d462c0b ;;
    np) pin=7308d381fc0256aa5b39522f2e6fcef381e2aaaa71e30daa1b3fc1fd18beb7b1 ;;
  esac
  source="$scripts/pfaffian-schur-$cell-qi.sing"
  digest=$(sha256sum -- "$source")
  [ "${digest%% *}" = "$pin" ] || {
    echo "compare_rees_matrices: $cell input differs from its pin" >&2
    exit 2
  }
  {
    echo 'LIB "matrix.lib"; ring r=0,(i,s1,s2,s3,s4,s5,s6,s7,s8,s9),dp;'
    sed -n '/^matrix C\[15\]\[15\];$/,/^matrix T=transpose(F)\*C\*F;$/p' "$source"
    cat <<'SINGULAR'
proc rocqPoly(poly p) {
  string result="["; string sep=""; string vars; string delim; intvec ex; int j,k;
  while(p!=0) {
    vars="["; delim=""; ex=leadexp(p);
    for(j=1;j<=10;j++){
      for(k=1;k<=ex[j];k++){vars=vars+delim+string(j); delim=";";}
    }
    result=result+sep+"(("+string(leadcoef(p))+")%Z,"+vars+"])";
    sep=";"; p=p-lead(p);
  }
  return(result+"]");
}
proc rocqMatrix(matrix A,string name) {
  string row; int j,k;
  print("Definition "+name+" : list (list SPoly) := [");
  for(j=1;j<=nrows(A);j++){
    row="[";
    for(k=1;k<=ncols(A);k++){ if(k>1){row=row+";";} row=row+rocqPoly(A[j,k]); }
    row=row+"]"; if(j<nrows(A)){row=row+";";} print(row);
  }
  print("].");
}
SINGULAR
    printf 'rocqMatrix(C,"c_%s"); rocqMatrix(F,"f_%s"); rocqMatrix(T,"t_%s");\n' "$cell" "$cell" "$cell"
    echo 'F[5,1]=-F[5,1]; T=transpose(F)*C*F;'
    printf 'rocqMatrix(T,"changed_%s"); quit;\n' "$cell"
  } >"$work/$cell.sing"
  Singular -q "$work/$cell.sing" >>"$work/CompareRees.v"
done

cat >>"$work/CompareRees.v" <<'ROCQ'
Example negative_cell :
  matches (fun a b => toP (Cm a b)) c_nm = true /\
  matches (fun a b => toP (Fm a b)) f_nm = true /\
  matches (TP Cm Fm) t_nm = true /\ square15 changed_nm = true /\ matches (TP Cm Fm) changed_nm = false.
Proof. vm_compute. repeat split. Qed.

Example positive_cell :
  matches (fun a b => toP (Cp a b)) c_np = true /\
  matches (fun a b => toP (Fp a b)) f_np = true /\
  matches (TP Cp Fp) t_np = true /\ square15 changed_np = true /\ matches (TP Cp Fp) changed_np = false.
Proof. vm_compute. repeat split. Qed.
ROCQ

if ! opam exec --switch=rocq-9.3 -- rocq compile -q -Q "$tree" '' "$work/CompareRees.v" >"$work/compile.log" 2>&1; then
  cat "$work/compile.log" >&2
  exit 1
fi
echo "compare_rees_matrices: 1350 polynomial entries agree across both cells; both changed-frame products rejected"
