"""Pin the derivation plan of this directory against gororoba-quantum's two-qubit energy-teleportation reference.

Usage: "$PYTHON" -I -B pin_reference.py REFERENCE

REFERENCE is the path of scripts/qet_two_qubit_reference.py. At the thirteen couplings of
ci/compare_qet_closed_forms.py (the reference's COUPLINGS with h = 1 and the eight EXTRA_POINTS) the script builds
Alice's projectors and Bob's rotation as plan.md defines them, applies them to the plan's unnormalized ground vector
g = (k, 0, 0, h - r) on the reference's own Hamiltonians, and requires, within 1e-12 (the eigenvector-span check
within 1e-9, since numpy's eigh returns a unit vector to rounding):

- g is a null vector of the total Hamiltonian, and spans the eigenvector the reference uses (h != 0 at every point);
- each outcome has weight (P g . P g) / (g . g) = 1/2, and Bob's local energy of each branch is 0;
- the summed post-measurement energy over g . g equals the reference's "injected" and h^2 / r;
- for angle scale s in 0.5, 1 and 1.5, with theta = s atan2(hk, h^2 + 2k^2) and branch mu rotated by -mu theta,
  the summed drop of the total energy and of Bob's local energy over g . g both equal
  A sin theta - C (1 - cos theta) and the reference's protocol(h, k, angle_scale=s)["extracted"];
- the lowest eigenvalue of H_B + bobDrop I is >= -1e-12 and the value at s = 1 equals bobDrop.

Exit 0 when every check holds, 1 when one fails (each failure printed), 2 when the reference cannot be loaded.
"""

import importlib.util
import math
import sys
from fractions import Fraction

import numpy as np

EXTRA_POINTS = (
    (Fraction(3), Fraction(4)),
    (Fraction(12), Fraction(5)),
    (Fraction(2), Fraction(1, 3)),
    (Fraction(1, 2), Fraction(3, 2)),
    (Fraction(-1), Fraction(1, 2)),
    (Fraction(2), Fraction(-3, 4)),
    (Fraction(-3), Fraction(-4)),
    (Fraction(-1, 2), Fraction(-2)),
)
SCALES = (0.5, 1.0, 1.5)
TOL = 1e-12


def alice_proj(mu: float) -> np.ndarray:
    return 0.5 * np.array([[1, 0, mu, 0], [0, 1, 0, mu], [mu, 0, 1, 0], [0, mu, 0, 1]], dtype=float)


def bob_rot(phi: float) -> np.ndarray:
    c, s = math.cos(phi / 2), math.sin(phi / 2)
    r = np.array([[c, -s], [s, c]])
    return np.kron(np.eye(2), r)


def energy(m: np.ndarray, v: np.ndarray) -> float:
    return float(v @ m @ v)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    spec = importlib.util.spec_from_file_location("qet_two_qubit_reference", sys.argv[1])
    if spec is None or spec.loader is None:
        print(f"cannot load {sys.argv[1]}", file=sys.stderr)
        return 2
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)
    points = [(1.0, float(c)) for c in ref.COUPLINGS] + [(float(h), float(k)) for h, k in EXTRA_POINTS]
    failures: list[str] = []
    checks = 0

    def require(label: str, ok: bool) -> None:
        nonlocal checks
        checks += 1
        if not ok:
            failures.append(label)

    for h, k in points:
        total, bob = (np.real(m) for m in ref.hamiltonians(h, k))
        r = math.hypot(h, k)
        g = np.array([k, 0.0, 0.0, h - r])
        gg = float(g @ g)
        label = f"h = {h}, k = {k}"
        require(f"{label}: g . g = 2 r (r - h)", abs(gg - 2 * r * (r - h)) < TOL)
        require(f"{label}: H g = 0", float(np.max(np.abs(total @ g))) < TOL)
        values, vectors = np.linalg.eigh(total)
        ground = vectors[:, 0]
        require(f"{label}: g spans the reference ground vector", abs(abs(float(ground @ g)) - math.sqrt(gg)) < 1e-9)
        projected = {mu: alice_proj(mu) @ g for mu in (-1.0, 1.0)}
        for mu, v in projected.items():
            require(f"{label}, mu = {mu}: weight 1/2", abs(float(v @ v) / gg - 0.5) < TOL)
            require(f"{label}, mu = {mu}: Bob's branch energy 0", abs(energy(bob, v)) < TOL)
        injected = sum(energy(total, v) for v in projected.values()) / gg
        row = ref.protocol(h, k)
        require(f"{label}: injected vs reference", abs(injected - row["injected"]) < TOL)
        require(f"{label}: injected vs h^2 / r", abs(injected - h * h / r) < TOL)
        a, c = h * k / r, (h * h + 2 * k * k) / r
        bob_drop = math.sqrt(h * h + 4 * k * k) - c
        lowest = float(np.linalg.eigvalsh(bob + bob_drop * np.eye(4))[0])
        require(f"{label}: H_B + bobDrop I positive semidefinite", lowest > -TOL)
        for scale in SCALES:
            theta = scale * math.atan2(h * k, h * h + 2 * k * k)
            closed = a * math.sin(theta) - c * (1 - math.cos(theta))
            rotated = {mu: bob_rot(-mu * theta) @ v for mu, v in projected.items()}
            drop_total = sum(energy(total, projected[mu]) - energy(total, rotated[mu]) for mu in projected) / gg
            drop_bob = sum(energy(bob, projected[mu]) - energy(bob, rotated[mu]) for mu in projected) / gg
            extracted = ref.protocol(h, k, angle_scale=scale)["extracted"]
            tag = f"{label}, s = {scale}"
            require(f"{tag}: total drop vs closed form", abs(drop_total - closed) < TOL)
            require(f"{tag}: local drop vs closed form", abs(drop_bob - closed) < TOL)
            require(f"{tag}: closed form vs reference", abs(closed - extracted) < TOL)
            if scale == 1.0:
                require(f"{tag}: attained value vs bobDrop", abs(closed - bob_drop) < TOL)
    for failure in failures:
        print(f"FAIL {failure}")
    print(f"{checks - len(failures)} of {checks} checks hold at {len(points)} couplings")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
