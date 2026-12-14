#!/bin/sh
# Compile one generated module in a fresh campaign directory with out/ on LEAN_PATH.
# Each module owns its output files. Run the two consumers after their imports pass.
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
lean -j1 -DwarningAsError=true -R out -o "$object" "$source_file" >"log/$module.audit" 2>&1 || {
    cat "log/$module.audit" >&2
    exit 1
}
for name in $names; do
    grep -Fx "'$prefix.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "log/$module.audit"
done
lean --run "$here/replay_modules.lean" "$module" >"log/$module.replay" 2>&1 || {
    cat "log/$module.replay" >&2
    exit 1
}
grep -Fx "PASS $module" "log/$module.replay"
sha256sum "$source_file" "$object" >"log/$module.checked"
