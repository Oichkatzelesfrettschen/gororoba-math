#!/bin/sh
# Usage: GOROROBA_OPEN=PATH sh ci/compare_structurable.sh
# Compares the structurable V operator, tensor V-coefficients, and Allison structurable defect of
# lean/GororobaMath/CayleyDickson/StructurableTensor.lean (vTensorCoeff, intTensorDefect, structurableV,
# structurableDefect) with crates/gororoba_structurable (structurable_v_operator in src/lib.rs,
# TensorAlgebra::v_coefficient and TensorAlgebra::structurable_defect in src/magic_square.rs) in the
# gororoba-open checkout at $GOROROBA_OPEN (ci/compare_structurable.py). Rust runs from a temporary crate
# depending on gororoba_structurable by path (--offline); Lean runs under lake env lean --run.
# Both evaluate:
#   - 20 seeded triples for each of the 10 magic-square pairs (i, j) with 0 <= i <= j <= 3 and (4, 0) (220 triples),
#   - full 16-coordinate structurable_v_operator outputs on four sedenion basis triples including (0, 1, 8) -> e_9,
#   - 20 seeded 5-tuples on (3, 3) (all defect 0),
#   - the first failing sedenion tuple [0, 1, 0, 2, 12] (defect 8 * e_15) and the W_4 tuple [0, 1, 2, 4, 8] (-4 * e_15).
# Before the verdict counts, the comparison must reject two mutated references: one negating a V-operator sign and
# one shifting the sedenion defect witness by +1. Runs on demand, outside ci/check.sh, because it needs cargo with
# the checkout's crate cache (--offline) and a built lean/.lake.
# Exit status: 0 agreement and both mutants rejected, 1 a difference or an accepted mutant, 2 not run (missing tool,
# missing GOROROBA_OPEN, build failure or stale Lean module). Writes only under a temporary directory it removes
# (and CARGO_TARGET_DIR when set).
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git lake cargo sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_structurable: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_OPEN:-}" ] || {
  echo "compare_structurable: skip: set GOROROBA_OPEN to a gororoba-open checkout" >&2
  exit 2
}
open=$GOROROBA_OPEN
for source in crates/gororoba_structurable/src/lib.rs crates/gororoba_structurable/src/magic_square.rs; do
  [ -f "$open/$source" ] || {
    echo "compare_structurable: skip: $open/$source does not exist" >&2
    exit 2
  }
done
open=$(CDPATH='' cd -- "$open" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir -p "$work/ref/src"
"$PYTHON" -I -B "$here/compare_structurable.py" cases "$work/Structurable.lean" "$work/ref/src/main.rs"
cat >"$work/ref/Cargo.toml" <<EOF
[package]
name = "structurable_reference"
version = "0.0.0"
edition = "2024"

[dependencies]
gororoba_structurable = { path = "$open/crates/gororoba_structurable" }

[workspace]
EOF
[ ! -f "$open/Cargo.lock" ] || cp "$open/Cargo.lock" "$work/ref/Cargo.lock"
CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$work/target}
export CARGO_TARGET_DIR

echo "compare_structurable: building the gororoba_structurable reference"
(cd "$work/ref" && cargo run -q --offline --release >"$work/rust.txt" 2>"$work/cargo.log") || {
  echo "compare_structurable: the Rust reference does not build or run:" >&2
  tail -n 20 "$work/cargo.log" >&2
  exit 2
}

cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.StructurableTensor >&2 || {
  echo "compare_structurable: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean --run "$work/Structurable.lean" >"$work/lean.txt" || {
  echo "compare_structurable: the Lean program failed" >&2
  exit 2
}

for mutation in v_sign defect; do
  "$PYTHON" -I -B "$here/compare_structurable.py" mutate "$work/rust.txt" "$work/mutant-$mutation.txt" "$mutation"
  if cmp -s "$work/rust.txt" "$work/mutant-$mutation.txt"; then
    echo "compare_structurable: the $mutation mutation did not change the reference output" >&2
    exit 1
  fi
  status=0
  "$PYTHON" -I -B "$here/compare_structurable.py" compare "$work/lean.txt" "$work/mutant-$mutation.txt" \
    >/dev/null 2>"$work/mutant.err" || status=$?
  if [ "$status" -ne 1 ] || ! grep -q '^compare_structurable: ' "$work/mutant.err"; then
    echo "compare_structurable: the comparison did not reject the $mutation mutation cleanly (status $status)" >&2
    cat "$work/mutant.err" >&2
    exit 1
  fi
  echo "compare_structurable: the $mutation mutation is rejected: $(sed -n '1s/^compare_structurable: //p' "$work/mutant.err")"
done
"$PYTHON" -I -B "$here/compare_structurable.py" compare "$work/lean.txt" "$work/rust.txt"
echo "compare_structurable: gororoba-open $(git -C "$open" rev-parse HEAD)"
echo "compare_structurable: magic_square.rs sha256 $(sha256sum "$open/crates/gororoba_structurable/src/magic_square.rs" | cut -d' ' -f1)"
echo "compare_structurable: lib.rs sha256 $(sha256sum "$open/crates/gororoba_structurable/src/lib.rs" | cut -d' ' -f1)"
