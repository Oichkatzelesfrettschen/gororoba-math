"""Render rocq/quantum/IsoLiftColumn1.v, column 1 of the Iso -> N- lift certificate over Q(i), from gororoba-quantum.

The input is the certificate directory docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate
of the checkout GOROROBA_QUANTUM names, with the retained script map-im-qi.sing and map induced-im.json of
../iso-induced-slice-map; the generator requires the sha256 of each of the five files it reads (PINS). It imports
that directory's check_column.py, which rebuilds the Schur forms W and N_H from the frames C, F and FH, the germ
generators and the axis unit u0, and it requires the exported lift column to equal the column of the retained
inverse transpose. It clears denominators, checks over Q(i) in Python the identity that the rendered theorem states,
and requires the same identity with Lm[6, 1] negated to fail; then it renders the data, the generators, the target
and the two vm_compute statements of QiCofactorCertificate.v.

    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_qi_column.py --check | --write

--check renders the source and compares it with rocq/quantum/IsoLiftColumn1.v (status 1 on a difference, a changed
input digest or a failed identity); --write writes it there. Needs python-flint and sympy (check_column.py).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from math import lcm

from quantum_checkout import ROCQ, ROOT

RUNS = ROOT / "docs" / "evidence" / "a5-exceptional-fibers" / "working" / "runs"
CERT = RUNS / "iso-lift-column-certificate"
COLUMN = 1
PINS = {
    "column-1.txt": "5b78ab597e09a082a26a6bd29c4f99eaaf9e1dd4c363514dfef71a3f89490e52",
    "unit.txt": "01c6f726160defe6953e55402e344e3cf6bd3adc24bc221cb07a7d652db1ca2e",
    "check_column.py": "3d343b251cd0adb492093dd23d42ff484f4ea1389db7658eb9e96a3d632c7bb2",
    "../iso-induced-slice-map/map-im-qi.sing": "a6a586164e71e000fe8a3d17418b1f48960147c9e1c533550a7d59e0c4df395f",
    "../iso-induced-slice-map/induced-im.json": "1d77a20dc51974670b7b7989344acc5cbfdee1f4d1c5b2177fc9996fa8a38218",
}
TARGET = ROCQ / f"IsoLiftColumn{COLUMN}.v"
NV = 10


def fail(message: str) -> SystemExit:
    print(f"iso_qi_column: {message}", file=sys.stderr)
    return SystemExit(1)


def load_check_column():
    """check_column.py of the certificate directory, after every pinned input matches its sha256."""
    for name, pin in PINS.items():
        path = CERT / name
        if not path.is_file():
            raise fail(f"{name} does not exist under {CERT.name}")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != pin:
            raise fail(f"{name} has sha256 {digest}, pinned {pin}")
    sys.path.insert(0, str(CERT))
    import check_column  # noqa: PLC0415

    return check_column


def render() -> tuple[str, str]:
    """The rendered source and a one-line summary, after the exact Python check of its identity and mutant."""
    cc = load_check_column()
    data, forms, unit = cc.load_all()
    col = cc.read_records((CERT / f"column-{COLUMN}.txt").read_text(encoding="utf-8"), "column")
    lm_ref = [cc.from_sympy(x) for x in cc.lift_column(COLUMN - 1)]

    def items(g):
        d = {}
        for e, c in g.re.to_dict().items():
            d.setdefault(tuple(int(x) for x in e), [Fraction(0), Fraction(0)])[0] = Fraction(int(c.p), int(c.q))
        for e, c in g.im.to_dict().items():
            d.setdefault(tuple(int(x) for x in e), [Fraction(0), Fraction(0)])[1] = Fraction(int(c.p), int(c.q))
        return d

    def den(g):
        out = 1
        for re, im in items(g).values():
            out = lcm(out, re.denominator, im.denominator)
        return out

    def pack(e):
        if not all(0 <= x < 256 for x in e):
            raise fail("an exponent outside 0..255")
        return sum(x << (8 * k) for k, x in enumerate(e))

    def terms(g, scale):
        out = []
        for e, (re, im) in sorted(items(g).items()):
            a, b = re * scale, im * scale
            if a.denominator != 1 or b.denominator != 1:
                raise fail("a scaled coefficient is not integral")
            if a or b:
                out.append((pack(e), int(a), int(b)))
        return out

    def scaled(g, scale):
        return g * cc.constant(Fraction(scale))

    W, NH = forms["W"], forms["NH"]
    UP = [(a, b) for a in range(9) for b in range(a + 1, 9)]
    dW = lcm(*[den(W[a][b]) for a, b in UP])
    dN = lcm(*[den(NH[a][b]) for a, b in UP])
    if set(col["LM"]) != {(k,) for k in range(1, len(lm_ref) + 1)}:
        raise fail("the LM records do not cover the column once each")
    lm = {}
    for k, ref in enumerate(lm_ref, start=1):
        if not (col["LM"][(k,)] - ref).is_zero():
            raise fail("the exported lift column differs from the retained map")
        if any(e != (0,) * NV for e in items(ref)):
            raise fail("a non-constant lift entry")
        c = items(ref).get((0,) * NV)
        if c and (c[0] or c[1]):
            lm[k] = c
    den_lm = lcm(*[v.denominator for c in lm.values() for v in c])
    num = {k: (int(c[0] * den_lm), int(c[1] * den_lm)) for k, c in lm.items()}
    K = dN**2 * dW**2 * den_lm
    M = 1
    for (_l,), c in col["AJ"].items():
        M = lcm(M, den(scaled(c, K)))
    if () in col["AV"]:
        M = lcm(M, den(scaled(col["AV"][()], K)))
    for (_r, _a), c in col["AP"].items():
        for re, im in items(c).values():
            M = lcm(M, (re * Fraction(K, dW**2)).denominator, (im * Fraction(K, dW**2)).denominator)

    # exact check of the identity the Rocq file states, and of the mutant
    selected = [int(k) for k in json.loads(cc.RECORD.read_text(encoding="utf-8"))["selected_weight"]]
    Wp = [[scaled(W[a][b], dW) for b in range(9)] for a in range(9)]
    NHp = [[scaled(NH[a][b], dN) for b in range(9)] for a in range(9)]
    head = data["headers"][COLUMN - 1]

    def gconst(re, im):
        return cc.constant(Fraction(re)) + cc.IMAG * cc.constant(Fraction(im))

    def target(sign):
        t = scaled(cc.pf4(NHp, head), den_lm * dW**2)
        for k, (a, b) in num.items():
            s = sign if k == 6 else 1
            t = t - gconst(dN**2 * a * s, dN**2 * b * s) * cc.pf4(Wp, cc.QUADRUPLES[selected[k - 1] - 1])
        return scaled(t, M)

    JG = [unit["JG"][(idx,)] for idx in range(1, 5)]
    U0 = unit["U0"][()]
    for g in [W[a][b] for a, b in UP] + [NH[a][b] for a, b in UP] + JG + [U0]:
        if any(e[NV - 1] for e in items(g)):
            raise fail("a datum other than a cofactor involves v")
    VU = cc.G(cc.GENS["v"]) * U0 - cc.ONE
    rhs = cc.ZERO
    for (idx,), c in col["AJ"].items():
        rhs = rhs + scaled(c, M * K) * JG[idx - 1]
    if () in col["AV"]:
        rhs = rhs + scaled(col["AV"][()], M * K) * VU
    for (r, a), c in col["AP"].items():
        rhs = rhs + scaled(c, Fraction(M * K, dW**2)) * cc.G(cc.GENS[f"s{r}"]) * cc.pf4(Wp, cc.QUADRUPLES[a - 1])
    ok = (target(1) - rhs).is_zero()
    mut = (target(-1) - rhs).is_zero()
    if not ok or mut or 6 not in num:
        raise SystemExit(f"python check: identity {ok}, mutant accepted {mut}")

    # sparse cofactors in Rocq generator order
    sp = []
    for (idx,), c in sorted(col["AJ"].items()):
        sp.append((idx - 1, terms(c, M * K)))
    if () in col["AV"]:
        sp.append((4, terms(col["AV"][()], M * K)))
    for (r, a), c in sorted(col["AP"].items()):
        sp.append((5 + 126 * (r - 1) + (a - 1), terms(c, Fraction(M * K, dW**2))))

    def lit(ts, indent="    "):
        body = ";\n".join(f"{indent}({w}%N, {a}, {b})" for w, a, b in ts)
        return "[\n" + body + "]" if ts else "[]"

    def entries(mat, scale):
        out = []
        for a, b in UP:
            out.append(f"  ((({a + 1}, {b + 1})%nat), {lit(terms(mat[a][b], scale), '      ')})")
        return "[\n" + ";\n".join(out) + "]"

    quads = "; ".join(f"({a}, {b}, {c}, {d})" for a, b, c, d in cc.QUADRUPLES)
    lm_lit = "; ".join(f"({k}%nat, ({a}, {b}))" for k, (a, b) in sorted(num.items()))
    lm_mut = "; ".join(
        f"({k}%nat, ({-a if k == 6 else a}, {-b if k == 6 else b}))" for k, (a, b) in sorted(num.items())
    )
    cofs = ";\n".join(f"  ({j}%nat, {lit(ts, '      ')})" for j, ts in sp)
    C = COLUMN
    text = f"""(** * Column {C} of the Iso -> N- lift over Q(i), as an exact ideal membership in Z[i][s1..s9, v].

    Generated by ci/quantum-sources/iso_qi_column.py from the gororoba-quantum certificate
    iso-lift-column-certificate, whose inputs it pins by sha256:
    - column-{C}.txt {PINS[f"column-{C}.txt"]};
    - unit.txt {PINS["unit.txt"]};
    - check_column.py {PINS["check_column.py"]};
    - map-im-qi.sing {PINS["../iso-induced-slice-map/map-im-qi.sing"]};
    - induced-im.json {PINS["../iso-induced-slice-map/induced-im.json"]}.

    Variables: s1..s9 are the variables 0..8 of [iso_n] = 10 and v is variable 9.

    Data that the generator binds and this file does not recompute (check_column.py of the certificate builds
    them from the retained frames C, F and FH):
    - [iso_W_data]: the entries (a < b) of dW W, with W = det(B) D + X^T adj(B) X the Schur form of the
      weight frame F and dW = {dW}, so [iso_PF q] = gpf4 (iso_entry iso_W_data) q = dW^2 PF_q;
    - [iso_NH_data]: the entries (a < b) of dN N_H, with N_H = Pf(B_H) D_H + X_H^T A_H X_H in the header
      frame FH and dN = {dN}, so gpf4 (iso_entry iso_NH_data) q_{C} = dN^2 H_{C};
    - [iso_U0]: the axis unit u0 = Pf(B)|axis Pf(B_H)|axis;
    - [iso_JG]: s8, s7, s4 and s5^2 + 4 s3 s6 + 4 s1 s9, the retained germ J0 in another order;
    - [iso_selected] and [iso_header_{C}]: the selected_weight list of induced-im.json and the header quadruple
      q_{C} of map-im-qi.sing;
    - [iso_lm_{C}]: the nonzero entries of the column; the generator checks all 17 entries against the retained map.
    None of [iso_W_data], [iso_NH_data], [iso_U0] and [iso_JG] involves v (the generator requires it), so the
    substitution v = 1/u0 below fixes H_{C}, the PF_a and J0.

    [iso_gens]: the four J_g, then v u0 - 1, then s_r PF'_a for r = 1..9 and a = 1..126 at index
    5 + 126 (r - 1) + (a - 1); they generate J0 + (v u0 - 1) + m I_W with m = (s1, .., s9).

    [iso_target_{C} lm]: M (den dW^2 gpf4 iso_NH q_{C} - sum_k dN^2 num_k gpf4 iso_W sel_k), with M = {M},
    den = {den_lm}, dW = {dW}, dN = {dN}, and Lm[k, {C}] = num_k / den the column of the retained inverse
    transpose ([iso_lm_{C}]). It equals M den dW^2 dN^2 (H_{C} - sum_k Lm[k, {C}] PF_(sel k)).

    [iso_lift_column_{C}]: that target lies in the ideal of [iso_gens] in Z[i][s, v]. Since u0(0) is nonzero
    ([iso_u0_origin]), the substitution v = 1/u0 maps Z[i][s, v] into the local ring Q(i)[s]_(s) and sends
    v u0 - 1 to 0, so H_{C} - sum_k Lm[k, {C}] PF_(sel k) lies in J0 + m I_W there; the substitution is argued
    here and is not a Rocq theorem. [iso_lift_column_{C}_mutant_rejected]: the target with Lm[6, {C}] negated
    is refused. *)

From Stdlib Require Import ZArith List NArith.
Require Import HilbertCellCertificate QiCofactorCertificate.
Import ListNotations.
Open Scope Z_scope.

Definition iso_n : nat := 10.

Definition iso_quadruples : list (nat * nat * nat * nat) := [{quads}]%nat.

Definition iso_selected : list nat := [{"; ".join(str(k) for k in selected)}]%nat.

Definition iso_W_data : list ((nat * nat) * list (N * Z * Z)) := {entries(W, dW)}.

Definition iso_NH_data : list ((nat * nat) * list (N * Z * Z)) := {entries(NH, dN)}.

Definition iso_U0 : gpoly := qpoly iso_n {lit(terms(U0, 1))}.

Definition iso_JG : list gpoly := [{"; ".join("qpoly iso_n " + lit(terms(g, 1)) for g in JG)}].

Definition iso_entry (d : list ((nat * nat) * list (N * Z * Z))) (a b : nat) : gpoly :=
  match find (fun e => andb (Nat.eqb (fst (fst e)) a) (Nat.eqb (snd (fst e)) b)) d with
  | Some e => qpoly iso_n (snd e)
  | None => gnil
  end.

Definition iso_PF (q : nat * nat * nat * nat) : gpoly := gpf4 (iso_entry iso_W_data) q.

Definition iso_gens : list gpoly :=
  iso_JG ++ [gsub (gmul (gvar iso_n 9) iso_U0) (gone iso_n)] ++
  flat_map (fun r => map (fun q => gmul (gvar iso_n r) (iso_PF q)) iso_quadruples) (seq 0 9).

Definition iso_M_{C} : Z := {M}.
Definition iso_den_{C} : Z := {den_lm}.
Definition iso_dW : Z := {dW}.
Definition iso_dN : Z := {dN}.
Definition iso_header_{C} : nat * nat * nat * nat := ({", ".join(str(x) for x in head)})%nat.
Definition iso_lm_{C} : list (nat * (Z * Z)) := [{lm_lit}].
Definition iso_lm_{C}_mutant : list (nat * (Z * Z)) := [{lm_mut}].

Definition iso_selected_PF (k : nat) : gpoly :=
  iso_PF (nth (pred (nth (pred k) iso_selected 0%nat)) iso_quadruples (0, 0, 0, 0)%nat).

Definition iso_target_{C} (lm : list (nat * (Z * Z))) : gpoly :=
  gscale_z iso_M_{C}
    (fold_left
       (fun t e => gsub t (gscale (iso_dN ^ 2 * fst (snd e), iso_dN ^ 2 * snd (snd e)) (iso_selected_PF (fst e))))
       lm (gscale_z (iso_den_{C} * iso_dW ^ 2) (gpf4 (iso_entry iso_NH_data) iso_header_{C}))).

Definition iso_cofs_{C} : list (nat * list (N * Z * Z)) := [
{cofs}].

Lemma iso_u0_origin : (const_coef (fst iso_U0), const_coef (snd iso_U0)) <> (0, 0).
Proof. vm_compute. discriminate. Qed.

Lemma iso_scalars_{C} : iso_M_{C} <> 0 /\\ iso_den_{C} <> 0 /\\ iso_dW <> 0 /\\ iso_dN <> 0.
Proof. vm_compute. repeat split; discriminate. Qed.

Lemma iso_gens_length : length iso_gens = 1139%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem iso_lift_column_{C} : in_ideal_qi iso_gens (iso_target_{C} iso_lm_{C}).
Proof.
  apply (qcheck_in_ideal _ (qdense iso_n (length iso_gens) iso_cofs_{C})).
  vm_compute. reflexivity.
Qed.

Lemma iso_lift_column_{C}_mutant_rejected :
  qcheck (iso_target_{C} iso_lm_{C}_mutant) (qdense iso_n (length iso_gens) iso_cofs_{C}) iso_gens = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions iso_lift_column_{C}.
"""
    summary = f"{len(sp)} cofactors, {sum(len(ts) for _j, ts in sp)} cofactor terms, M = {M}"
    return text, summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help=f"write rocq/quantum/{TARGET.name}")
    mode.add_argument("--check", action="store_true", help="compare the rendering with the tracked source")
    arguments = parser.parse_args()
    text, summary = render()
    if arguments.write:
        TARGET.write_text(text, encoding="utf-8")
        print(f"iso_qi_column: wrote {TARGET.name}; {summary}")
        return 0
    if not TARGET.is_file() or TARGET.read_text(encoding="utf-8") != text:
        print(f"iso_qi_column: {TARGET.name} differs from the rendering", file=sys.stderr)
        return 1
    print(f"iso_qi_column: {TARGET.name} fresh; {summary}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
