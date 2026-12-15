#!/bin/sh
# Compile one generated module in a fresh campaign directory with out/ on LEAN_PATH.
# Each module owns its output files. Run consumers after their imports pass.
set -eu
test "$#" -eq 1 || exit 64
module=$1
prefix=CayleyDickson.Tower
case "$module" in
GramFold[0-9] | GramFold[1-3][0-9] | GramFold4[0-2])
    names="Projection.Seventh.${module#Gram}.accepted" ;;
GramFoldAll)
    names="Projection.Seventh.seventh_value Projection.Seventh.seventh_tail" ;;
GramSeventhLimits)
    names="Projection.Seventh.tables_checked uniform_coupling_exists uniform_seventh_value almost_sure_seventh_value uniform_spectral_tail" ;;
GramExactMoments) names="exact_moments" ;;
GramPencil) names="hankel_posDef shifted_hankel_posDef pencil_shift pencil_strict largest_root generalized_root" ;;
GramFraction) names="dual_bound holder_certificate holder_fraction holder_grid_ceiling" ;;
GramContact) names="fraction23 decimal23 fraction22 decimal22" ;;
GramEmpiricalFraction) names="empirical_fraction" ;;
*) exit 64 ;;
esac
: "${LEAN_PATH:?put the campaign out directory first}"
test "${LEAN_PATH%%:*}" = "$(pwd -P)/out"
source_file=out/$module.lean
object=out/$module.olean
test -s "$source_file"
test ! -e "$object"
test ! -e "log/$module.checked"
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
check_import() {
    receipt=log/$1.checked
    test -s "$receipt"
    sha256sum "out/$1.lean" "out/$1.olean" >"$stage/$1.sha"
    cmp "$stage/$1.sha" "$receipt"
}
stage=$(mktemp -d "$(pwd -P)/log/$module.XXXXXXXX")
case "$module" in
GramFoldAll | GramSeventhLimits | GramExactMoments | GramPencil | GramFraction | GramContact | GramEmpiricalFraction)
    i=0
    while [ "$i" -lt 43 ]; do
        check_import "GramFold$i"
        i=$((i + 1))
    done
    if [ "$module" != GramFoldAll ]; then
        check_import GramFoldAll
    fi ;;
esac
case "$module" in
GramExactMoments | GramPencil | GramFraction | GramContact | GramEmpiricalFraction)
    prefix=$prefix.Projection.AllOrders
    if [ "$module" != GramExactMoments ]; then
        check_import GramExactMoments
    fi ;;
esac
case "$module" in
GramContact | GramEmpiricalFraction) check_import GramFraction ;;
esac
if [ "$module" = GramEmpiricalFraction ]; then
    check_import GramContact
fi
lean -j1 -DwarningAsError=true -R out -o "$stage/$module.olean" "$source_file" >"log/$module.audit" 2>&1 || {
    cat "log/$module.audit" >&2
    exit 1
}
export LEAN_PATH="$stage:$LEAN_PATH"
{
    echo "import $module"
    echo 'import AxiomAudit'
    echo "#audit_axioms $module"
    for name in $names; do
        echo "#print axioms $prefix.$name"
        echo 'run_cmd do'
        echo "  let deps ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms \`\`$prefix.$name)"
        echo '  unless deps.all AxiomAudit.allowed.contains do'
        echo "    throwError \"unexpected axiom in $prefix.$name\""
    done
} >"$stage/Audit.lean"
lean -j1 -DwarningAsError=true "$stage/Audit.lean" >"log/$module.axioms" 2>&1 || {
    cat "log/$module.axioms" >&2
    exit 1
}
cat "log/$module.axioms"
lean --run "$here/replay_modules.lean" "$module" >"log/$module.replay" 2>&1 || {
    cat "log/$module.replay" >&2
    exit 1
}
grep -Fx "PASS $module" "log/$module.replay"
mv "$stage/$module.olean" "$object"
sha256sum "$source_file" "$object" >"$stage/receipt"
mv "$stage/receipt" "log/$module.checked"
