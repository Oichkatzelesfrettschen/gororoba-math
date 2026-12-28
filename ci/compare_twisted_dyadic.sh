#!/bin/sh
# Usage: GOROROBA_OPEN=PATH PYTHON=PATH sh ci/compare_twisted_dyadic.sh
# Compares the twisted-dyadic schedules in two implementations on the same inputs
# (ci/compare_twisted_dyadic.py): corrections, productsZ and recombineZ of
# rocq/open/verified/C1802_TwistedDyadicSchedules.v, and TwistedDyadicSchedule::from_masks,
# multiplier_count and mul of crates/cd_kernel/src/cayley_dickson/twisted_dyadic.rs in the
# gororoba-open checkout that GOROROBA_OPEN names, run through a temporary crate that depends on
# cd_kernel by path. The cases are the stored masks, a flipped bit, the row twist and four seeded
# triples at 16D and 32D, two seeded integer operand pairs each. Before the verdict counts, the
# comparison must reject two other Rocq evaluations: delta and eta exchanged, which moves the
# counts, and a flipped eps bit under the unchanged correction list, which moves the outputs alone.
# Runs on demand, outside ci/check.sh, because it needs the Rocq switch of ci/install_rocq.sh and
# cargo with the crate cache of the checkout (the build runs with --offline; CARGO_TARGET_DIR names
# a persistent build tree, otherwise a temporary one is built and removed). CARGO_BUILD_JOBS caps
# the build.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool, the switch or the
# checkout is missing, or a source does not build. The script writes only under a temporary
# directory it removes, and under CARGO_TARGET_DIR when that is set.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git opam cargo "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_twisted_dyadic: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_OPEN:-}" ] && [ -f "$GOROROBA_OPEN/crates/cd_kernel/src/cayley_dickson/twisted_dyadic.rs" ] || {
  echo "compare_twisted_dyadic: set GOROROBA_OPEN to a gororoba-open checkout" >&2
  exit 2
}
switch=rocq-9.3
opam switch list --short | grep -q -x -F "$switch" || {
  echo "compare_twisted_dyadic: opam switch $switch does not exist; run sh ci/install_rocq.sh" >&2
  exit 2
}

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
open=$(CDPATH='' cd -- "$GOROROBA_OPEN" && pwd)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir "$work/theories" "$work/verified" "$work/ref" "$work/ref/src"
sources="theories/Prelude theories/CayleyDicksonAlgebra theories/Sedenion theories/OctonionNorm
theories/Pathion verified/C1802_TwistedDyadicSchedules"
for source in $sources; do
  git -C "$root" show "HEAD:rocq/open/$source.v" >"$work/$source.v"
done
"$PYTHON" -I -B "$here/compare_twisted_dyadic.py" cases "$work/Compare.v" "$work/CompareExchanged.v" \
  "$work/CompareStale.v" \
  "$work/ref/src/main.rs" || exit 2

cat >"$work/ref/Cargo.toml" <<EOF
[package]
name = "twisted_reference"
version = "0.0.0"
edition = "2021"

[dependencies]
cd_kernel = { path = "$open/crates/cd_kernel" }

[workspace]
EOF
[ ! -f "$open/Cargo.lock" ] || cp "$open/Cargo.lock" "$work/ref/Cargo.lock"
CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$work/target}
export CARGO_TARGET_DIR
echo "compare_twisted_dyadic: building the cd_kernel reference"
(cd "$work/ref" && cargo run -q --offline --release >"$work/rust.txt" 2>"$work/cargo.log") || {
  echo "compare_twisted_dyadic: the Rust reference does not build or run:" >&2
  tail -n 20 "$work/cargo.log" >&2
  exit 2
}
(
  cd "$work"
  for source in $sources; do
    opam exec --switch="$switch" -- rocq compile -q -Q theories OpenGororoba \
      -Q verified OpenGororobaVerified "$source.v" >>compile.log 2>&1 || {
      echo "compare_twisted_dyadic: $source.v does not compile:" >&2
      tail -n 20 compile.log >&2
      exit 2
    }
  done
  for name in Compare CompareExchanged CompareStale; do
    opam exec --switch="$switch" -- rocq compile -q -Q theories OpenGororoba \
      -Q verified OpenGororobaVerified "$name.v" >"$name.txt" 2>&1 || {
      echo "compare_twisted_dyadic: the Rocq evaluation $name fails:" >&2
      tail -n 20 "$name.txt" >&2
      exit 2
    }
  done
)
for name in CompareExchanged CompareStale; do
  status=0
  "$PYTHON" -I -B "$here/compare_twisted_dyadic.py" compare "$work/rust.txt" "$work/$name.txt" \
    >/dev/null 2>&1 || status=$?
  [ "$status" -eq 1 ] || {
    echo "compare_twisted_dyadic: the comparison did not reject $name (status $status)" >&2
    exit 1
  }
  echo "compare_twisted_dyadic: the mutated Rocq evaluation $name is rejected"
done
"$PYTHON" -I -B "$here/compare_twisted_dyadic.py" compare "$work/rust.txt" "$work/Compare.txt" || exit $?
