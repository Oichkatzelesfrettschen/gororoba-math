#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH PYTHON=INTERPRETER sh ci/compare_three_plane_device.sh
# Compares ThreePlane.mmEntry of lean/GororobaMath/Algebra/ThreePlaneDigits.lean
# with DeviceArithmetic3.mm of gororoba_quantum/modular_echelon_gpu.py in the
# gororoba-quantum checkout at $GOROROBA_QUANTUM, run on a CUDA device: the
# split, the three INT8 products, the recombination, the mode updates and the
# chunk loop of the kernels against the Lean model, on every output entry of
# the cases of ci/compare_three_plane_device.py (modes 0, 1, 2 and 5; p = 3,
# 251, 32009 and 32507; inner dimensions 0, 1, 17 and 300, and 65536, 65537
# and 131073 on two primes). The Lean side runs each case twice, on the
# integer product of each chunk and on ThreePlane.combine of its three
# digit-plane accumulators, whose value must lie in [0, p). A kernel and a
# Lean recombination with the weight x * 128 mutated to x * 129 must differ,
# and a recombination without its last reduction must leave [0, p). Prints one
# summary line, then the gororoba-quantum commit and the sha256 of
# modular_echelon_gpu.py.
# Runs on demand, outside ci/check.sh, because it reads another repository and
# needs an NVIDIA device, CuPy and PyTorch under $PYTHON, and a built
# GororobaMath.Algebra.ThreePlaneDigits.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool,
# a Python package or the checkout is missing. Writes only under a temporary
# directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_three_plane_device: $tool is not on PATH" >&2
    exit 2
  }
done
"$PYTHON" -c 'import numpy, cupy, torch' 2>/dev/null || {
  echo "compare_three_plane_device: numpy, cupy or torch is not importable under $PYTHON" >&2
  exit 2
}
[ -n "${GOROROBA_QUANTUM:-}" ] || {
  echo "compare_three_plane_device: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
}
source_file=gororoba_quantum/modular_echelon_gpu.py
[ -f "$GOROROBA_QUANTUM/$source_file" ] || {
  echo "compare_three_plane_device: $GOROROBA_QUANTUM/$source_file does not exist" >&2
  exit 2
}
quantum=$(CDPATH='' cd -- "$GOROROBA_QUANTUM" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

"$PYTHON" -B "$here/compare_three_plane_device.py" cases "$work/cases.txt"
cat >"$work/ThreePlaneDeviceDump.lean" <<'EOF'
import GororobaMath.Algebra.ThreePlaneDigits

def entryX (pat p i t : Nat) : Nat :=
  if pat = 0 then p - 1
  else if pat = 1 then (if (i + t) % 2 = 0 then (p + 1) / 2 else (p - 1) / 2)
  else (7919 * t + 104729 * i + 1) % p

def entryY (pat p t j : Nat) : Nat :=
  if pat = 0 then p - 1
  else if pat = 1 then (if (t + j) % 2 = 0 then (p - 1) / 2 else (p + 1) / 2)
  else (6007 * t + 3 * j + 2) % p

def chunkSums (pat p k i j : Nat) : List Int := Id.run do
  let mut out : Array Int := #[]
  let mut k0 := 0
  while k0 < k do
    let k1 := min k (k0 + 65536)
    let mut s : Int := 0
    for t in [k0:k1] do
      s := s + (entryX pat p i t : Int) * (entryY pat p t j : Int)
    out := out.push s
    k0 := k1
  return out.toList

def digits (p x : Nat) : Int × Int × Int := ThreePlane.split (ThreePlane.balance p x)

def combineMutant (p hh ll ss : Int) : Int :=
  let h := ThreePlane.modp p hh; let l := ThreePlane.modp p ll; let s := ThreePlane.modp p ss
  let x := ThreePlane.modp p (s - h - l)
  ((h * (16384 : Int).tmod p).tmod p + x * 129 + l).tmod p

def combineUnreduced (p hh ll ss : Int) : Int :=
  let h := ThreePlane.modp p hh; let l := ThreePlane.modp p ll; let s := ThreePlane.modp p ss
  let x := ThreePlane.modp p (s - h - l)
  (h * (16384 : Int).tmod p).tmod p + x * 128 + l

-- mmEntry reduces each chunk again, so the range of the recombination needs its own check.
def inRange (p : Nat) (vs : List Int) : Nat := if vs.all (fun v => 0 ≤ v && v < p) then 1 else 0

-- Each chunk's HH, LL and SS accumulators over the digits of split3_k, recombined by comb.
def chunkPlanes (comb : Int → Int → Int → Int → Int) (pat p k i j : Nat) : List Int := Id.run do
  let mut out : Array Int := #[]
  let mut k0 := 0
  while k0 < k do
    let k1 := min k (k0 + 65536)
    let mut hh : Int := 0
    let mut ll : Int := 0
    let mut ss : Int := 0
    for t in [k0:k1] do
      let (hx, lx, sx) := digits p (entryX pat p i t)
      let (hy, ly, sy) := digits p (entryY pat p t j)
      hh := hh + hx * hy
      ll := ll + lx * ly
      ss := ss + sx * sy
    out := out.push (comb p hh ll ss)
    k0 := k1
  return out.toList

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines ⟨args.head!⟩) do
    match (line.splitOn " ").map String.toNat! with
    | [c, p, mode, m, k, n, pat] =>
      for i in [0:m] do
        for j in [0:n] do
          let d0 : Int := ((31 * i + 17 * j + 5) % p : Nat)
          let prod := ThreePlane.mmEntry p mode d0 (chunkSums pat p k i j)
          let residues := chunkPlanes ThreePlane.combine pat p k i j
          let planes := ThreePlane.mmEntry p mode d0 residues
          let unreduced := chunkPlanes combineUnreduced pat p k i j
          let mutant := ThreePlane.mmEntry p mode d0 (chunkPlanes combineMutant pat p k i j)
          IO.println s!"{c} {i} {j} {prod} {planes} {mutant} {inRange p residues} {inRange p unreduced}"
    | _ => throw (IO.userError s!"bad case line {line}")
EOF
cd "$root/lean"
lake env lean --run "$work/ThreePlaneDeviceDump.lean" "$work/cases.txt" >"$work/lean.txt"
"$PYTHON" -B "$here/compare_three_plane_device.py" compare "$quantum/$source_file" "$work/lean.txt" "$work/cases.txt"
echo "compare_three_plane_device: gororoba-quantum $(git -C "$quantum" rev-parse HEAD), modular_echelon_gpu.py sha256 $(sha256sum "$quantum/$source_file" | cut -d' ' -f1)"
