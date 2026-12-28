"""Cases and comparison for ci/compare_structurable.sh: StructurableTensor.lean vs gororoba-open.

Usage:

    "$PYTHON" -I -B ci/compare_structurable.py cases LEAN_FILE RUST_FILE
    "$PYTHON" -I -B ci/compare_structurable.py mutate RUST_OUTPUT OUT_FILE [v_sign | defect]
    "$PYTHON" -I -B ci/compare_structurable.py compare LEAN_OUTPUT RUST_OUTPUT

Generates deterministic test cases shared by Lean (`StructurableTensor.lean`) and Rust
(`crates/gororoba_structurable`), mutates the Rust output for calibration (`v_sign` negates the
output of `V(e_0, e_1) e_8`; `defect` adds 1 to the sedenion defect witness `[0, 1, 0, 2, 12]`),
and compares both outputs line by line."""

from __future__ import annotations

import sys
from pathlib import Path

PAIRS: list[tuple[int, int]] = [(i, j) for i in range(4) for j in range(i, 4)] + [(4, 0)]
V_OP_TRIPLES: list[tuple[int, int, int]] = [(0, 1, 8), (0, 1, 2), (0, 2, 12), (1, 2, 4)]
SEDENION_WITNESSES: list[tuple[int, int, int, int, int]] = [(0, 1, 0, 2, 12), (0, 1, 2, 4, 8)]


def seeded_cases() -> tuple[
    list[tuple[int, int, int, int, int, int, int, int]],
    list[tuple[int, int, int, int, int, int, int, int, int, int]],
]:
    seed = 20261224

    def rnd(mod: int) -> int:
        nonlocal seed
        seed = (seed * 16807) % 2147483647
        return seed % mod

    v_triples: list[tuple[int, int, int, int, int, int, int, int]] = []
    for i, j in PAIRS:
        di, dj = 1 << i, 1 << j
        for _ in range(20):
            v_triples.append((i, j, rnd(di), rnd(di), rnd(di), rnd(dj), rnd(dj), rnd(dj)))
    oct_tuples: list[tuple[int, int, int, int, int, int, int, int, int, int]] = []
    for _ in range(20):
        oct_tuples.append(tuple(rnd(8) for _ in range(10)))  # type: ignore[arg-type]
    return v_triples, oct_tuples


def render_lean() -> str:
    v_triples, oct_tuples = seeded_cases()
    lines = [
        "import GororobaMath.CayleyDickson.StructurableTensor",
        "",
        "open CayleyDickson",
        "",
        "def coords : (k : Nat) -> Tower Int k -> List Int",
        "  | 0, x => [x]",
        "  | k + 1, x => coords k (CayleyDickson.re x) ++ coords k (CayleyDickson.im x)",
        "",
        "def main : IO Unit := do",
    ]
    for i, j, x1, y1, z1, x2, y2, z2 in v_triples:
        lines.append(
            f'  IO.println s!"V_TENSOR {i} {j} {x1} {y1} {z1} {x2} {y2} {z2} '
            f"{{vTensorCoeff {i} {j} (BitVec.ofNat {i} {x1}) (BitVec.ofNat {i} {y1}) (BitVec.ofNat {i} {z1}) "
            f'(BitVec.ofNat {j} {x2}) (BitVec.ofNat {j} {y2}) (BitVec.ofNat {j} {z2})}}"'
        )
    for x, y, z in V_OP_TRIPLES:
        lines.append(
            f"  let vo_{x}_{y}_{z} := structurableV (Tower.e Int 4 (BitVec.ofNat 4 {x})) "
            f"(Tower.e Int 4 (BitVec.ofNat 4 {y})) (Tower.e Int 4 (BitVec.ofNat 4 {z}))"
        )
        lines.append(f'  IO.println s!"V_OP {x} {y} {z} {{" ".intercalate ((coords 4 vo_{x}_{y}_{z}).map toString)}}"')
    for idx, (x1, y1, z1, w1, u1, x2, y2, z2, w2, u2) in enumerate(oct_tuples):
        lines.append(
            f"  let d33_{idx} := intTensorDefect 3 3 "
            f"(BitVec.ofNat 3 {x1}) (BitVec.ofNat 3 {y1}) (BitVec.ofNat 3 {z1}) "
            f"(BitVec.ofNat 3 {w1}) (BitVec.ofNat 3 {u1}) "
            f"(BitVec.ofNat 3 {x2}) (BitVec.ofNat 3 {y2}) (BitVec.ofNat 3 {z2}) "
            f"(BitVec.ofNat 3 {w2}) (BitVec.ofNat 3 {u2})"
        )
        lines.append(f'  IO.println s!"DEFECT_33 {x1} {y1} {z1} {w1} {u1} {x2} {y2} {z2} {w2} {u2} {{d33_{idx}}}"')
    for x, y, z, w, u in SEDENION_WITNESSES:
        lines.append(
            f"  let ds_{x}_{y}_{z}_{w}_{u} := structurableDefect "
            f"(Tower.e Int 4 (BitVec.ofNat 4 {x})) (Tower.e Int 4 (BitVec.ofNat 4 {y})) "
            f"(Tower.e Int 4 (BitVec.ofNat 4 {z})) (Tower.e Int 4 (BitVec.ofNat 4 {w})) "
            f"(Tower.e Int 4 (BitVec.ofNat 4 {u}))"
        )
        lines.append(
            f'  IO.println s!"DEFECT_40 {x} {y} {z} {w} {u} '
            f'{{" ".intercalate ((coords 4 ds_{x}_{y}_{z}_{w}_{u}).map toString)}}"'
        )
    lines.append("  let mut firstFail : Option (Nat × Nat × Nat × Nat × Nat) := none")
    lines.append("  for x in List.range 16 do")
    lines.append("    if firstFail.isNone then")
    lines.append("      for y in List.range 16 do")
    lines.append("        if firstFail.isNone then")
    lines.append("          let g := x ^^^ y")
    lines.append("          for z in List.range 16 do")
    lines.append("            if firstFail.isNone then")
    lines.append("              let a := vCoeff 4 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y) (BitVec.ofNat 4 z)")
    lines.append("              for w in List.range 16 do")
    lines.append("                if firstFail.isNone then")
    lines.append("                  let b := vCoeff 4 (BitVec.ofNat 4 y) (BitVec.ofNat 4 x) (BitVec.ofNat 4 w)")
    lines.append("                  let h := z ^^^ w")
    lines.append("                  for u in List.range 16 do")
    lines.append("                    if firstFail.isNone then")
    lines.append(
        "                      let lhs := vCoeff 4 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y) "
        "(BitVec.ofNat 4 (h ^^^ u)) * "
        "vCoeff 4 (BitVec.ofNat 4 z) (BitVec.ofNat 4 w) (BitVec.ofNat 4 u) - "
        "vCoeff 4 (BitVec.ofNat 4 z) (BitVec.ofNat 4 w) (BitVec.ofNat 4 (g ^^^ u)) * "
        "vCoeff 4 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y) (BitVec.ofNat 4 u)"
    )
    lines.append(
        "                      let rhs := a * vCoeff 4 (BitVec.ofNat 4 (g ^^^ z)) "
        "(BitVec.ofNat 4 w) (BitVec.ofNat 4 u) - "
        "b * vCoeff 4 (BitVec.ofNat 4 z) (BitVec.ofNat 4 (g ^^^ w)) (BitVec.ofNat 4 u)"
    )
    lines.append("                      if lhs != rhs then")
    lines.append("                        firstFail := some (x, y, z, w, u)")
    lines.append("  match firstFail with")
    lines.append('  | some (x, y, z, w, u) => IO.println s!"FIRST_FAIL 4 0 {x} {y} {z} {w} {u}"')
    lines.append('  | none => IO.println "FIRST_FAIL 4 0 none"')
    return "\n".join(lines) + "\n"


def render_rust() -> str:
    v_triples, oct_tuples = seeded_cases()
    v_array = ",\n        ".join(
        f"({i}, {j}, {x1}, {y1}, {z1}, {x2}, {y2}, {z2})" for i, j, x1, y1, z1, x2, y2, z2 in v_triples
    )
    op_array = ", ".join(f"({x}, {y}, {z})" for x, y, z in V_OP_TRIPLES)
    oct_array = ",\n        ".join(
        f"({x1}, {y1}, {z1}, {w1}, {u1}, {x2}, {y2}, {z2}, {w2}, {u2})"
        for x1, y1, z1, w1, u1, x2, y2, z2, w2, u2 in oct_tuples
    )
    wit_array = ", ".join(f"({x}, {y}, {z}, {w}, {u})" for x, y, z, w, u in SEDENION_WITNESSES)
    return f"""use gororoba_structurable::magic_square::TensorAlgebra;
use gororoba_structurable::{{StructurableElement, structurable_v_operator}};

fn basis16(idx: usize) -> StructurableElement {{
    let mut coords = vec![0.0; 16];
    coords[idx] = 1.0;
    StructurableElement::new(coords)
}}

fn defect_coeff(alg: &TensorAlgebra, x: usize, y: usize, z: usize, w: usize, u: usize) -> i64 {{
    let g = x ^ y;
    let h = z ^ w;
    let left = alg.v_coefficient(x, y, h ^ u) * alg.v_coefficient(z, w, u)
        - alg.v_coefficient(z, w, g ^ u) * alg.v_coefficient(x, y, u);
    let right = alg.v_coefficient(x, y, z) * alg.v_coefficient(g ^ z, w, u)
        - alg.v_coefficient(y, x, w) * alg.v_coefficient(z, g ^ w, u);
    left - right
}}

fn main() {{
    let v_cases: &[(u32, u32, usize, usize, usize, usize, usize, usize)] = &[
        {v_array}
    ];
    let mut cached: Option<((u32, u32), TensorAlgebra)> = None;
    for &(i, j, x1, y1, z1, x2, y2, z2) in v_cases {{
        if cached.as_ref().map(|(k, _)| *k) != Some((i, j)) {{
            cached = Some(((i, j), TensorAlgebra::new(i, j)));
        }}
        let alg = &cached.as_ref().unwrap().1;
        let dj = 1usize << j;
        let val = alg.v_coefficient(x1 * dj + x2, y1 * dj + y2, z1 * dj + z2);
        println!("V_TENSOR {{i}} {{j}} {{x1}} {{y1}} {{z1}} {{x2}} {{y2}} {{z2}} {{val}}");
    }}
    let op_cases: &[(usize, usize, usize)] = &[{op_array}];
    for &(x, y, z) in op_cases {{
        let out = structurable_v_operator(&basis16(x), &basis16(y), &basis16(z));
        assert!(out.coords().iter().all(|v| v.fract() == 0.0), "a basis value is no integer");
        let ints: Vec<String> = out.coords().iter().map(|v| format!("{{}}", v.round() as i64)).collect();
        println!("V_OP {{x}} {{y}} {{z}} {{}}", ints.join(" "));
    }}
    let alg33 = TensorAlgebra::new(3, 3);
    let oct_cases: &[(usize, usize, usize, usize, usize, usize, usize, usize, usize, usize)] = &[
        {oct_array}
    ];
    for &(x1, y1, z1, w1, u1, x2, y2, z2, w2, u2) in oct_cases {{
        let d = defect_coeff(
            &alg33,
            x1 * 8 + x2,
            y1 * 8 + y2,
            z1 * 8 + z2,
            w1 * 8 + w2,
            u1 * 8 + u2,
        );
        println!("DEFECT_33 {{x1}} {{y1}} {{z1}} {{w1}} {{u1}} {{x2}} {{y2}} {{z2}} {{w2}} {{u2}} {{d}}");
    }}
    let alg40 = TensorAlgebra::new(4, 0);
    let wit_cases: &[(usize, usize, usize, usize, usize)] = &[{wit_array}];
    for &(x, y, z, w, u) in wit_cases {{
        let d = defect_coeff(&alg40, x, y, z, w, u);
        let mut coords = vec![0i64; 16];
        coords[x ^ y ^ z ^ w ^ u] = d;
        let ints: Vec<String> = coords.iter().map(|v| v.to_string()).collect();
        println!("DEFECT_40 {{x}} {{y}} {{z}} {{w}} {{u}} {{}}", ints.join(" "));
    }}
    let first = alg40
        .structurable_defect()
        .expect("sedenion structurable_defect must find a failing tuple");
    println!(
        "FIRST_FAIL 4 0 {{}} {{}} {{}} {{}} {{}}",
        first[0], first[1], first[2], first[3], first[4]
    );
}}
"""


def mutate(rust_path: Path, out_path: Path, kind: str) -> None:
    lines = rust_path.read_text(encoding="utf-8").splitlines()
    changed = False
    out: list[str] = []
    for line in lines:
        if kind == "v_sign" and line.startswith("V_OP 0 1 8 "):
            parts = line.split()
            parts[4:] = [str(-int(v)) for v in parts[4:]]
            line = " ".join(parts)
            changed = True
        elif kind == "defect" and line.startswith("DEFECT_40 0 1 0 2 12 "):
            parts = line.split()
            parts[-1] = str(int(parts[-1]) + 1)
            line = " ".join(parts)
            changed = True
        out.append(line)
    if not changed:
        raise ValueError(f"mutation {kind} matched no line in {rust_path}")
    out_path.write_text("\n".join(out) + "\n", encoding="utf-8")


def compare(lean_path: Path, rust_path: Path) -> int:
    try:
        lean_lines = [line.strip() for line in lean_path.read_text(encoding="utf-8").splitlines() if line.strip()]
        rust_lines = [line.strip() for line in rust_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    except OSError as error:
        print(f"compare_structurable: {error}", file=sys.stderr)
        return 2
    expected = len(PAIRS) * 20 + len(V_OP_TRIPLES) + 20 + len(SEDENION_WITNESSES) + 1
    if len(lean_lines) != expected or len(rust_lines) != expected:
        print(
            f"compare_structurable: expected {expected} lines, got Lean {len(lean_lines)}, Rust {len(rust_lines)}",
            file=sys.stderr,
        )
        return 2
    diffs = [(i + 1, a, b) for i, (a, b) in enumerate(zip(lean_lines, rust_lines, strict=True)) if a != b]
    if diffs:
        line_no, a, b = diffs[0]
        print(
            f"compare_structurable: {len(diffs)} of {expected} lines differ; first line {line_no}: "
            f"Lean `{a}`, Rust `{b}`",
            file=sys.stderr,
        )
        return 1
    print(
        f"compare_structurable: all {expected} rows (220 V-coefficients across 11 pairs, 4 16D V-operator vectors, "
        f"20 (3,3) defects, 2 sedenion witnesses, first-failure tuple) agree between Lean and gororoba-open"
    )
    return 0


def main() -> int:
    args = sys.argv[1:]
    if len(args) == 3 and args[0] == "cases":
        try:
            Path(args[1]).write_text(render_lean(), encoding="utf-8")
            Path(args[2]).write_text(render_rust(), encoding="utf-8")
        except OSError as error:
            print(f"compare_structurable: {error}", file=sys.stderr)
            return 2
        return 0
    if len(args) == 4 and args[0] == "mutate" and args[3] in ("v_sign", "defect"):
        try:
            mutate(Path(args[1]), Path(args[2]), args[3])
        except (OSError, ValueError) as error:
            print(f"compare_structurable: {error}", file=sys.stderr)
            return 2
        return 0
    if len(args) == 3 and args[0] == "compare":
        return compare(Path(args[1]), Path(args[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
