# Prediction for pin_reference.py, recorded before its first run

Inputs: `pin_reference.py` beside this file, and `scripts/qet_two_qubit_reference.py` of gororoba-quantum at its
`origin/main` of 2026-12-09, run on the compute workstation with the system Python 3 and numpy 2.3.5.

Control: the reference's own `protocol` and `hamiltonians`; `pin_reference.py` builds Alice's projectors and Bob's
rotation from `plan.md`, not from the reference, so a convention that differs between the two shows as a mismatch.

Prediction: exit 0, every check holding at all thirteen couplings and all three angle scales.

Counts against the plan: any failed check. A failed "closed form vs reference" or "total drop" check with the
local-drop check holding names a sign or basis convention; a failed weight or branch-energy check refutes items 4 or
7 of `plan.md`; a negative lowest eigenvalue refutes item 10.

## Result (2026-12-09T19:20Z, gororoba-quantum dea07df43)

Exit 0, "260 of 260 checks hold at 13 couplings": the prediction holds. Calibration on two mutants of the script:
Bob's branch rotated by `+mu theta` gives exit 1 with 182 of 260 checks holding, and Alice's projector placed on
the second qubit gives exit 1 with 156 of 260, so the pin rejects both a sign and a basis error.
