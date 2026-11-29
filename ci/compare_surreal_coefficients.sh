#!/bin/sh
# Usage: GOROROBA_OPEN=PATH sh ci/compare_surreal_coefficients.sh
# Compares the coefficient types of crates/surreal_algebra in the gororoba-open checkout that
# GOROROBA_OPEN names (SurrealDyadic of src/dyadic.rs and HahnSeries of src/hahn.rs) with their Lean
# models, Surreal.Dyadic of lean/GororobaMath/Surreal/Dyadic.lean and Surreal.Series of
# lean/GororobaMath/Surreal/TruncatedHahn.lean, on one input file this script draws from a fixed seed:
# 200 dyadic pairs (add, sub, mul, neg of the first) and 300 pairs of truncated Hahn series (add,
# sub, mul, neg of the first, each printed with its precision, terms, valuation and leading
# coefficient). Rust runs from a temporary crate that depends on surreal_algebra by path; Lean runs
# the compiled library through lake env lean --run. Three more Lean runs follow on a copy of the two
# Lean sources with every theorem removed: the copy itself must agree with Rust, and two copies with
# one changed operation (the Hahn product precision min to max, the dyadic product shift sum to
# product) must each differ from it. Runs on demand, outside ci/check.sh, because it needs cargo
# with the crate cache of the checkout (the build runs with --offline) and the built Lean library
# (lake build GororobaMath.Surreal.Dyadic GororobaMath.Surreal.TruncatedHahn in lean/).
# Exit status: 0 agreement and both mutants rejected, 1 a difference or an accepted mutant, 2 a tool,
# the checkout or the Lean build is missing, or a source does not build. CARGO_TARGET_DIR names a
# persistent build tree, otherwise a temporary one is built and removed. The script writes only
# under a temporary directory it removes, and under CARGO_TARGET_DIR when that is set.
set -eu

for tool in git lake cargo awk sed cmp; do
  command -v "$tool" >/dev/null || {
    echo "compare_surreal_coefficients: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_OPEN:-}" ] && [ -f "$GOROROBA_OPEN/crates/surreal_algebra/src/hahn.rs" ] || {
  echo "compare_surreal_coefficients: set GOROROBA_OPEN to a gororoba-open checkout of the branch" \
    "that holds crates/surreal_algebra/src/hahn.rs" >&2
  exit 2
}

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
open=$(CDPATH='' cd -- "$GOROROBA_OPEN" && pwd)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

dyadic_lean=$root/lean/GororobaMath/Surreal/Dyadic.lean
hahn_lean=$root/lean/GororobaMath/Surreal/TruncatedHahn.lean
[ -f "$dyadic_lean" ] && [ -f "$hahn_lean" ] || {
  echo "compare_surreal_coefficients: the Lean models are missing from $root" >&2
  exit 2
}

# Input lines: "D n1 s1 n2 s2" and "H prec|e=c,e=c prec|e=c" with rationals written p/q.
awk 'BEGIN {
  seed = 20261128
  for (i = 0; i < 200; i++) {
    printf "D %d %d %d %d\n", rnd(81) - 40, rnd(9), rnd(81) - 40, rnd(9)
  }
  for (i = 0; i < 300; i++) print "H " series() " " series()
}
function rnd(m) { seed = (seed * 16807) % 2147483647; return seed % m }
function series(   n, k, out, p) {
  n = rnd(4)
  out = ""
  for (k = 0; k < n; k++) {
    out = out (k ? "," : "") (rnd(9) - 4) "/2=" (rnd(7) - 3) "/1"
  }
  p = rnd(3) == 0 ? "inf" : rnd(11) "/2"
  return p "|" out
}' >"$work/input.txt"

mkdir -p "$work/ref/src"
cat >"$work/ref/Cargo.toml" <<EOF
[package]
name = "surreal_reference"
version = "0.0.0"
edition = "2021"

[dependencies]
surreal_algebra = { path = "$open/crates/surreal_algebra" }

[workspace]
EOF
cat >"$work/ref/src/main.rs" <<'EOF'
use std::io::BufRead;
use surreal_algebra::{HahnSeries, Q, SurrealDyadic};

fn rat(s: &str) -> Q {
    match s.split_once('/') {
        Some((p, q)) => Q::new(p.parse().unwrap(), q.parse().unwrap()),
        None => Q::from_integer(s.parse().unwrap()),
    }
}

fn show_rat(q: Q) -> String {
    format!("{}/{}", q.numer(), q.denom())
}

fn show_opt(q: Option<Q>) -> String {
    q.map_or("inf".to_string(), show_rat)
}

fn series(s: &str) -> HahnSeries {
    let (p, ts) = s.split_once('|').unwrap();
    let prec = if p == "inf" { None } else { Some(rat(p)) };
    let pairs: Vec<(Q, Q)> = ts
        .split(',')
        .filter(|t| !t.is_empty())
        .map(|t| {
            let (e, c) = t.split_once('=').unwrap();
            (rat(e), rat(c))
        })
        .collect();
    HahnSeries::from_terms(pairs, prec)
}

fn show_series(s: &HahnSeries) -> String {
    let terms: Vec<String> = s
        .terms()
        .map(|(e, c)| format!("{}={}", show_rat(e), show_rat(c)))
        .collect();
    format!(
        "{}|{}|{}|{}",
        show_opt(s.precision()),
        terms.join(","),
        show_opt(s.valuation()),
        show_rat(s.leading_coeff().unwrap_or(Q::from_integer(0)))
    )
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split_whitespace().collect();
        match w.as_slice() {
            ["D", n1, s1, n2, s2] => {
                let a = SurrealDyadic::new(n1.parse().unwrap(), s1.parse().unwrap());
                let b = SurrealDyadic::new(n2.parse().unwrap(), s2.parse().unwrap());
                for (op, r) in [("add", a + b), ("sub", a - b), ("mul", a * b), ("neg", -a)] {
                    println!("D {} {} {}", op, r.num, r.shift);
                }
            }
            ["H", x, y] => {
                let (a, b) = (series(x), series(y));
                println!("H add {}", show_series(&(&a + &b)));
                println!("H sub {}", show_series(&(&a - &b)));
                println!("H mul {}", show_series(&(&a * &b)));
                println!("H neg {}", show_series(&(-&a)));
            }
            _ => {}
        }
    }
}
EOF
[ ! -f "$open/Cargo.lock" ] || cp "$open/Cargo.lock" "$work/ref/Cargo.lock"
CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$work/target}
export CARGO_TARGET_DIR
echo "compare_surreal_coefficients: building the surreal_algebra reference"
(cd "$work/ref" && cargo run -q --offline --release <"$work/input.txt" >"$work/rust.txt" 2>"$work/cargo.log") || {
  echo "compare_surreal_coefficients: the Rust reference does not build or run:" >&2
  tail -n 20 "$work/cargo.log" >&2
  exit 2
}

cat >"$work/body.lean" <<'EOF'
open Surreal

def pRat (s : String) : ℚ :=
  match s.splitOn "/" with
  | [p, q] => (p.toInt! : ℚ) / (q.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def sRat (q : ℚ) : String := s!"{q.num}/{q.den}"

def sPrec (p : WithTop ℚ) : String := p.recTopCoe "inf" sRat

def pSeries (s : String) : Series :=
  match s.splitOn "|" with
  | [p, ts] =>
    let pairs := ((ts.splitOn ",").filter (fun t => t != "")).map fun t =>
      match t.splitOn "=" with
      | [e, c] => (pRat e, pRat c)
      | _ => (0, 0)
    Series.fromTerms pairs (if p == "inf" then ⊤ else ((pRat p : ℚ) : WithTop ℚ))
  | _ => Series.zero

def sSeries (s : Series) : String :=
  let ts := s.terms.map fun p => s!"{sRat p.1}={sRat p.2}"
  s!"{sPrec s.prec}|{",".intercalate ts}|{sPrec s.valuation}|{sRat s.leadingCoeff}"

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match (line.trimAscii.toString.splitOn " ") with
  | ["D", n1, s1, n2, s2] =>
    let a := Surreal.Dyadic.new n1.toInt! s1.toNat!
    let b := Surreal.Dyadic.new n2.toInt! s2.toNat!
    for (op, r) in [("add", Surreal.Dyadic.add a b), ("sub", Surreal.Dyadic.sub a b),
        ("mul", Surreal.Dyadic.mul a b), ("neg", Surreal.Dyadic.neg a)] do
      IO.println s!"D {op} {r.num} {r.shift}"
  | ["H", x, y] =>
    let a := pSeries x
    let b := pSeries y
    IO.println s!"H add {sSeries (a + b)}"
    IO.println s!"H sub {sSeries (a - b)}"
    IO.println s!"H mul {sSeries (a * b)}"
    IO.println s!"H neg {sSeries (-a)}"
  | _ => pure ()
  loop h

def main : IO Unit := do
  loop (← IO.getStdin)
EOF
{
  printf 'import GororobaMath.Surreal.Dyadic\nimport GororobaMath.Surreal.TruncatedHahn\n\n'
  cat "$work/body.lean"
} >"$work/RunLib.lean"

# A Lean source as a plain file: no module header, no theorem, no Mathlib binding.
strip_lean() {
  sed -e '/^module$/d' -e '/^@\[expose\] public section$/d' -e 's/^public import /import /' "$1" |
    awk 'BEGIN { RS = ""; ORS = "\n\n" }
      $0 ~ /(^|\n)(private )?theorem / { next }
      $0 ~ /(^|\n)def toHahn / { next }
      { print }'
}
{
  strip_lean "$dyadic_lean"
  strip_lean "$hahn_lean" | sed '/^import Mathlib$/d'
  cat "$work/body.lean"
} >"$work/RunCopy.lean"
sed 's/^  min (a\.prec + b\.orderBound) (b\.prec + a\.orderBound)$/  max (a.prec + b.orderBound) (b.prec + a.orderBound)/' \
  "$work/RunCopy.lean" >"$work/RunMutantHahn.lean"
sed 's/^def mul (a b : Dyadic) : Dyadic := new (a\.num \* b\.num) (a\.shift + b\.shift)$/def mul (a b : Dyadic) : Dyadic := new (a.num * b.num) (a.shift * b.shift)/' \
  "$work/RunCopy.lean" >"$work/RunMutantDyadic.lean"
for m in RunMutantHahn RunMutantDyadic; do
  if cmp -s "$work/RunCopy.lean" "$work/$m.lean"; then
    echo "compare_surreal_coefficients: the mutation of $m changed nothing" >&2
    exit 2
  fi
done

cd "$root/lean"
lake build --no-build -q GororobaMath.Surreal.Dyadic GororobaMath.Surreal.TruncatedHahn || {
  echo "compare_surreal_coefficients: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
run_lean() {
  lake env lean --run "$work/$1.lean" <"$work/input.txt" >"$work/$1.out" 2>"$work/$1.log" || {
    echo "compare_surreal_coefficients: $1 does not run:" >&2
    tail -n 20 "$work/$1.out" "$work/$1.log" >&2
    exit 2
  }
}
run_lean RunLib
run_lean RunCopy
run_lean RunMutantHahn
run_lean RunMutantDyadic

lines=$(wc -l <"$work/rust.txt")
[ "$lines" -eq 2000 ] || {
  echo "compare_surreal_coefficients: the Rust reference printed $lines lines, expected 2000" >&2
  exit 1
}
status=0
cmp -s "$work/rust.txt" "$work/RunLib.out" || {
  echo "compare_surreal_coefficients: the Lean library differs from Rust:" >&2
  diff "$work/rust.txt" "$work/RunLib.out" | head -n 10 >&2 || true
  status=1
}
cmp -s "$work/rust.txt" "$work/RunCopy.out" || {
  echo "compare_surreal_coefficients: the theorem-free Lean copy differs from Rust" >&2
  status=1
}
for m in RunMutantHahn RunMutantDyadic; do
  if cmp -s "$work/rust.txt" "$work/$m.out"; then
    echo "compare_surreal_coefficients: the comparison accepted the mutant $m" >&2
    status=1
  else
    echo "compare_surreal_coefficients: the mutant $m is rejected"
  fi
done
[ "$status" -eq 0 ] || exit 1
echo "compare_surreal_coefficients: 200 dyadic pairs and 300 Hahn series pairs agree, 2000 result lines, both mutants rejected"
