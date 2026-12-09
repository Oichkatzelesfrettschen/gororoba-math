"""Search Bob's unitaries under flipped reports in the two-qubit QET model.

Usage: python probe.py PATH_TO_qet_two_qubit_reference.py OUT.json

Exploratory-turned-tested record for prediction.md beside this file; float64, evidence class simulated.
"""

import hashlib
import importlib.util
import json
import math
import sys
from fractions import Fraction
from typing import Any

import numpy as np
from scipy.optimize import minimize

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
FLIPS = (0.0, 0.05, 0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9, 1.0)
GRID = (72, 36, 72)
REFLECTIONS = 7200
I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
HAD = (X + Z) / math.sqrt(2)


def rz(a: np.ndarray) -> np.ndarray:
    out = np.zeros(a.shape + (2, 2), dtype=complex)
    out[..., 0, 0] = np.exp(-0.5j * a)
    out[..., 1, 1] = np.exp(0.5j * a)
    return out


def ry(b: np.ndarray) -> np.ndarray:
    c, s = np.cos(b / 2), np.sin(b / 2)
    out = np.zeros(b.shape + (2, 2), dtype=complex)
    out[..., 0, 0] = c
    out[..., 0, 1] = -s
    out[..., 1, 0] = s
    out[..., 1, 1] = c
    return out


def euler(p: np.ndarray) -> np.ndarray:
    return rz(p[..., 0]) @ ry(p[..., 1]) @ rz(p[..., 2])


def post_energy(us: np.ndarray, sigma: np.ndarray, total: np.ndarray) -> np.ndarray:
    """Tr(U4 sigma U4^dagger H) for a stack of Bob unitaries U, U4 = I (x) U."""
    u4 = np.einsum("ij,...kl->...ikjl", I2, us).reshape(us.shape[:-2] + (4, 4))
    rotated = u4 @ sigma @ np.conj(np.swapaxes(u4, -1, -2))
    return np.einsum("...ij,ji->...", rotated, total).real


def best_unitary(sigma: np.ndarray, total: np.ndarray) -> tuple[float, float]:
    """Minimum post-energy over SU(2) and over the reflection family cos(a) X + sin(a) Z."""
    axes = [
        np.linspace(0, 2 * math.pi, GRID[0], endpoint=False),
        np.linspace(0, math.pi, GRID[1]),
        np.linspace(0, 2 * math.pi, GRID[2], endpoint=False),
    ]
    mesh = np.stack(np.meshgrid(*axes, indexing="ij"), axis=-1).reshape(-1, 3)
    values = post_energy(euler(mesh), sigma, total)
    starts = [mesh[i] for i in np.argsort(values)[:8]]
    # Euler parameters of I, X, Z and Hadamard up to a global phase.
    starts += [
        np.array(p)
        for p in ((0.0, 0.0, 0.0), (math.pi, math.pi, 0.0), (math.pi, 0.0, 0.0), (0.0, math.pi / 2, math.pi))
    ]
    best = float(values.min())
    for start in starts:
        res = minimize(
            lambda p: float(post_energy(euler(p[None]), sigma, total)[0]), start, method="BFGS", options={"gtol": 1e-12}
        )
        best = min(best, float(res.fun))
    alphas = np.linspace(0, 2 * math.pi, REFLECTIONS, endpoint=False)
    refl = np.cos(alphas)[:, None, None] * X + np.sin(alphas)[:, None, None] * Z
    seeds = np.stack([I2, X, Z, HAD])
    best = min(best, float(post_energy(seeds, sigma, total).min()))
    return best, float(post_energy(refl, sigma, total).min())


def best_yrotation(sigma: np.ndarray, total: np.ndarray) -> float:
    thetas = np.linspace(0, 4 * math.pi, 20000, endpoint=False)
    values = post_energy(ry(thetas), sigma, total)
    t0 = float(thetas[int(np.argmin(values))])
    res = minimize(
        lambda t: float(post_energy(ry(np.array(t[0])), sigma, total)),
        np.array([t0]),
        method="BFGS",
        options={"gtol": 1e-12},
    )
    return min(float(values.min()), float(res.fun))


def branches(ref: Any, h: float, k: float) -> list[tuple[int, np.ndarray]]:
    total, _ = ref.hamiltonians(h, k)
    _, vectors = np.linalg.eigh(total)
    ground = np.outer(vectors[:, 0], vectors[:, 0].conj())
    out = []
    for mu in (-1, 1):
        proj = np.kron((I2 + mu * X) / 2, I2)
        out.append((mu, proj @ ground @ proj))
    return out


def report_states(ref: Any, h: float, k: float, q: float) -> dict[int, np.ndarray]:
    states = {}
    for r in (-1, 1):
        states[r] = sum(((1 - q) if mu == r else q) * rho for mu, rho in branches(ref, h, k))
    return states


def wahba_s2_gap(ref: Any, sigma: np.ndarray, h: float, k: float) -> float:
    """2 s_2 when det M_2 < 0, from Pauli expectations of sigma (the reduction of prediction.md)."""

    def ev(op: np.ndarray) -> float:
        return float(np.trace(sigma @ op).real)

    b1 = np.array([ev(np.kron(I2, X)), ev(np.kron(I2, Z))])
    b2 = np.array([ev(np.kron(X, X)), ev(np.kron(X, Z))])
    m2 = np.outer(b1, np.array([0.0, -h])) + np.outer(b2, np.array([2 * k, 0.0]))
    s = np.linalg.svd(m2, compute_uv=False)
    return 2 * float(s[1]) if np.linalg.det(m2) < 0 else 0.0


def noisy_drop(h: float, k: float, q: float) -> float:
    r = math.hypot(h, k)
    c, a = (h * h + 2 * k * k) / r, h * k / r
    return math.sqrt(c * c + (1 - 2 * q) ** 2 * a * a) - c


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    spec = importlib.util.spec_from_file_location("qet_two_qubit_reference", sys.argv[1])
    if spec is None or spec.loader is None:
        return 2
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)
    with open(sys.argv[1], "rb") as fh:
        ref_sha = hashlib.sha256(fh.read()).hexdigest()
    with open(__file__, "rb") as fh:
        probe_sha = hashlib.sha256(fh.read()).hexdigest()
    points = [(1.0, float(c)) for c in ref.COUPLINGS] + [(float(h), float(k)) for h, k in EXTRA_POINTS]
    rows, failures = [], []
    for h, k in points:
        total, _ = ref.hamiltonians(h, k)
        for q in FLIPS:
            states = report_states(ref, h, k, q)
            before = sum(float(np.trace(s @ total).real) for s in states.values())
            glob = refl = 0.0
            for s in states.values():
                g, f = best_unitary(s, total)
                glob += g
                refl += f
            extracted = before - glob
            closed = noisy_drop(h, k, q)
            baseline = ref.protocol(h, k, flip=q)["extracted"]
            gap = extracted - closed
            rows.append(
                {
                    "h": h,
                    "k": k,
                    "q": q,
                    "global": extracted,
                    "closed": closed,
                    "protocol": baseline,
                    "gap": gap,
                    "reflection_best": before - refl,
                }
            )
            if abs(baseline - closed) > 1e-12:
                failures.append(f"baseline h={h} k={k} q={q}: {baseline - closed:.3e}")
            # The reference rotation is feasible, so a gap below -1e-8 means the search missed it.
            if abs(gap) > 1e-8:
                failures.append(f"main h={h} k={k} q={q}: gap {gap:.3e}")
            if before - refl > extracted + 1e-12:
                failures.append(f"sanity h={h} k={k} q={q}")
    control = []
    for h, k in ((1.0, 1.0), (1.0, 0.5), (3.0, 4.0)):
        states = report_states(ref, h, k, 0.25)
        total_bad, _ = ref.hamiltonians(h, -k)
        gap_seen = predicted = 0.0
        for s in states.values():
            g, _ = best_unitary(s, total_bad)
            gap_seen += best_yrotation(s, total_bad) - g
            predicted += wahba_s2_gap(ref, s, h, -k)
        control.append({"h": h, "k": k, "q": 0.25, "gap": gap_seen, "predicted_2s2": predicted})
        if gap_seen < 1e-4 or abs(gap_seen - predicted) > 1e-6:
            failures.append(f"control h={h} k={k}: seen {gap_seen:.3e} predicted {predicted:.3e}")
    record = {
        "reference_sha256": ref_sha,
        "probe_sha256": probe_sha,
        "grid": list(GRID),
        "reflections": REFLECTIONS,
        "flips": list(FLIPS),
        "max_gap": max(r["gap"] for r in rows),
        "rows": rows,
        "control": control,
        "failures": failures,
    }
    with open(sys.argv[2], "w", encoding="utf-8") as fh:
        json.dump(record, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(
        f"rows {len(rows)} max_gap {record['max_gap']:.3e} control {[round(c['gap'], 9) for c in control]}"
        f" failures {len(failures)}"
    )
    for f in failures:
        print(f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
