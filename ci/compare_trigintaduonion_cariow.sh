#!/bin/sh
# Usage: GOROROBA_OPEN=PATH PYTHON=PATH sh ci/compare_trigintaduonion_cariow.sh
# Compares the 32D product through four Cariow sedenion schedules in two implementations on the
# same integer operands (ci/compare_trigintaduonion_cariow.py): r32_cariow_mul and
# mul_count trig_program of rocq/open/verified/C1636_TrigintaduonionDoubling.v, and
# Trigintaduonion::mul_optimized and TRIGINTADUONION_OPTIMIZED_MULTS of
# crates/cd_kernel/src/cayley_dickson/trigintaduonion.rs in the gororoba-open checkout that
# GOROROBA_OPEN names, run through a temporary crate that depends on cd_kernel by path. The Rocq
# product is over the reals, so the kernel proves its 32 coordinates equal to the printed Rust
# integers. Before the verdict counts, the same proof must fail on two mutated Rust products:
# b*conj(d) in place of conj(d)*b, and b*c in place of b*conj(c).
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
    echo "compare_trigintaduonion_cariow: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_OPEN:-}" ] && [ -f "$GOROROBA_OPEN/crates/cd_kernel/src/cayley_dickson/trigintaduonion.rs" ] || {
  echo "compare_trigintaduonion_cariow: set GOROROBA_OPEN to a gororoba-open checkout" >&2
  exit 2
}
switch=rocq-9.3
opam switch list --short | grep -q -x -F "$switch" || {
  echo "compare_trigintaduonion_cariow: opam switch $switch does not exist; run sh ci/install_rocq.sh" >&2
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
theories/Pathion verified/C1636_Cariow2013SedenionSchedule verified/C1636_ScheduleProductCount
verified/C1636_ScheduleProgramCount verified/C1636_TrigintaduonionDoubling"
for source in $sources; do
  git -C "$root" show "HEAD:rocq/open/$source.v" >"$work/$source.v"
done
"$PYTHON" -I -B "$here/compare_trigintaduonion_cariow.py" rust "$work/ref/src/main.rs" || exit 2

cat >"$work/ref/Cargo.toml" <<EOF
[package]
name = "trigintaduonion_reference"
version = "0.0.0"
edition = "2021"

[dependencies]
cd_kernel = { path = "$open/crates/cd_kernel" }

[workspace]
EOF
[ ! -f "$open/Cargo.lock" ] || cp "$open/Cargo.lock" "$work/ref/Cargo.lock"
CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$work/target}
export CARGO_TARGET_DIR
echo "compare_trigintaduonion_cariow: building the cd_kernel reference"
(cd "$work/ref" && cargo run -q --offline --release >"$work/rust.txt" 2>"$work/cargo.log") || {
  echo "compare_trigintaduonion_cariow: the Rust reference does not build or run:" >&2
  tail -n 20 "$work/cargo.log" >&2
  exit 2
}
compile() {
  (cd "$work" && opam exec --switch="$switch" -- rocq compile -q -Q theories OpenGororoba \
    -Q verified OpenGororobaVerified "$1.v" >"$work/compile.log" 2>&1)
}
for source in $sources; do
  compile "$source" || {
    echo "compare_trigintaduonion_cariow: $source.v does not compile:" >&2
    tail -n 20 "$work/compile.log" >&2
    exit 2
  }
done
for kind in order conjugate product; do
  "$PYTHON" -I -B "$here/compare_trigintaduonion_cariow.py" rocq "$work/rust.txt" "$kind" "$work/Compare_$kind.v" || exit 2
done
for kind in order conjugate; do
  if compile "Compare_$kind"; then
    echo "compare_trigintaduonion_cariow: the mutated Rust product $kind is accepted" >&2
    exit 1
  fi
  grep -q 'a coordinate differs' "$work/compile.log" || {
    echo "compare_trigintaduonion_cariow: the $kind file fails for another reason:" >&2
    tail -n 20 "$work/compile.log" >&2
    exit 2
  }
  echo "compare_trigintaduonion_cariow: the mutated Rust product $kind is rejected"
done
compile Compare_product || {
  echo "compare_trigintaduonion_cariow: the Rocq schedule and the Rust product differ:" >&2
  tail -n 20 "$work/compile.log" >&2
  exit 1
}
echo "compare_trigintaduonion_cariow: the count and $(grep -c '^product' "$work/rust.txt") products of 32 coordinates agree"
