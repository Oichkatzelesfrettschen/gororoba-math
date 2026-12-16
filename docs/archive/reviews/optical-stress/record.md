# Optical stress review

The T3 mathematical head is e76ad64a693988d865beb5d6f9f3c60312ecc9a2.
The public brief has SHA256
3c677ff7d3282442bf39933b3494b36b429489779d11149db1e2e6cfd96d5297.
The acting review tests signs, the scale convention, physical calibration,
finite samples and limits. Neon Medium returns a substantive report.
The live catalog lists zero input and output prices and high effort for
Zen Muse Ember, DeepSeek and HY4. Each returns HTTP 429 free-limit.
The standing Neon High run times out after five minutes. Sonnet reports
a quota limit. Free Go Savant reaches the seven-minute bound without
a report. Zen Flint returns a free-limit refusal. Unverified price
routes remain unused. Each refusal contributes zero findings and zero
independent validation.

## Reconciliation

1. **Normalization.** The brief omits two power subtractions. Take
   b=r/N, f=exp(−z²), k=−b''/b, l=(1−b'²)/b² and Δ=k−l. For unit
   scale and one four-component field the area moment per Euclidean
   time is raw−V/t²−E/t+(C+D)log t, with
   V=∫b²f dz/(2π), E=∫bb''f dz/(6π),
   C=−∫b²Δ(Δf−f''+2f/b²) dz/(60π) and D=−n²∫f/b² dz/(12π).
   Its finite part depends on the renormalization conditions.
2. **Infrared shift.** At heat time 0.02, moving the wall from 6 to 8
   changes the result by 0.0011751682. Independent Galerkin sums of
   the lowest eight levels give 0.0011750959. Sixteen give 0.0011751680.
   The eight-level changes for walls 8 to 10 and 10 to 12 shrink to
   about 0.0002023 and 0.0000517 at radial rate 16.
3. **Heat-time drift.** The samples encode fixed-time internal spreads
   below 0.15%. In the half-box 6 the time change from 0.04 to 0.005
   moves the moment about 5%. At rates 36 and 44 the extended test at
   0.00125 uses angular caps 512, 640 and 768. The two successive linear
   zero-time extrapolations at the finest spatial settings give 1.03939
   and 1.03950. The estimates lack a rigorous remainder.
4. **Matching.** S and T denote residual scalar and transverse quartic
   momentum coefficients normalized by the two equations in calibration.
   Physical extraction also requires the cosmological, Einstein, Maxwell,
   nonlocal and conformal-measure terms. Independent product spectra
   determine a finite conversion between two mathematical prescriptions.
   They leave the measured gravitational amplitudes open.
5. **Spinor domain.** Dirichlet conditions on both squared partners
   regulate separate second-order operators. A first-order comparison
   with Q=∂z+M takes u(left)=v(right)=0 and imposes Qu(right)=0
   and Q* v(left)=0 on the square. The sixteen-level shift changes
   to −0.00033501. The physical infinite-end problem remains open.
6. **Limits.** The theorem joint fixes the box and heat time. It assumes
   a uniform separable envelope on the radial and angular indices.
   The recorded values supply a finite comparison only. The local
   generator truncates positive moments in billionths and adds one to
   the upper bound. The four sample proofs check those exact integers.
   Floating-point production and the truncation link receive replay
   checks outside the kernel.
7. **Multiplicity.** Each partner at p>0 has 2(2p+n) copies for n≥0.
   The action half cancels the first factor 2. Differentiating the
   proper-time exponential and varying M each contribute a minus sign.
   The resulting vertex is 2M²f±(Mf)'.
8. **Derivative scope.** In magnetic the variable x is the deformation
   parameter at a fixed spatial point. The proof establishes a local
   derivative. Differentiation under an integral requires domination.
   The import follows the existing relativity chain. The identities
   use real calculus and algebra independently of the earlier geometry.

The original workstation run builds with warnings fatal, checks all nine axiom
reports, replays the module in leanchecker and passes the quick gate.
The four integer checks use zero axioms. The other five use only
propext, Classical.choice and Quot.sound.

## Certificate placement

Hosted review identifies the repository rule for evaluated tables.
The final split retains the five analytic theorems in Lean and places
the four recorded sample checks in rocq/quantum/OpticalStressSamples.v.
The project lists the source. Rocq 9.3 compiles with all warnings
enabled and the default warnings fatal. Independent kernel checking
reports an empty axiom set. Replacing the first sample by zero makes
the proof fail on the comparison of true with false. The numerical
generator reproduces the Rocq source from the recorded values.
