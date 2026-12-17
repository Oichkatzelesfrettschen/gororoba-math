# Exterior coefficient and derivative review

The T3 review covers mathematical head
30569144b9b68ea98bc235e3c14539fda37d488f. The static public brief has
SHA256 aff13923bb4b5920b5948d81cb01b88cb2d6cb078a91fd58165d2c8917af9a05.
Carbon Low supplies the initial coefficient proof. The integrated
proof removes a malformed expansion and uses direct elimination.
The acting review checks signs, both source equations, the zero leading
source, the compact interval and the scope of the geometric claim.
Neon High reaches its five-minute limit without a verdict. The live
Go list omits free Muse Ember. Zen lists Muse Ember, DeepSeek and HY4
with high effort and zero input and output prices.

Muse, DeepSeek and HY4 return independent static reports. HY4 checks
the odd and even coefficients separately and finds no additional defect.

## Reconciliation

- Muse and DeepSeek identify an implicit leading condition. The
  derivation now sets K = -2 - 4A before replacing 48AC + 24C by
  -12CK. The coefficient solver already enforces both leading equations.
- Muse proposes 7/10 in place of 3/5. The cubic factor in the
  derivation has derivative (1-z)(15z-9). The quadratic factor
  used inside the Lean inequality has derivative 10z-7. The derivation
  distinguishes both stationary points.
- At K = 0, Muse notes the loss of sensitivity to C. DeepSeek requests
  the simultaneous zero input. The replay adds (0,0) beside (0,7) and
  checks symbolically that the entire solution loses C at K = 0.
- The proof checks the two coefficient equations at each sign,
  the nonzero common residual without the even correction, the radial
  derivative given the coordinate derivatives, and a lower bound of
  1/60 on the sample derivative factor. The elementary estimate in
  the derivation is stronger. Both bounds apply to that sample.
- SymPy checks the expansion in two variables related by x = y + O(y^3).
  The shared curvature formula and input profiles make these related
  checks. Formal control of the analytic remainder, physical source
  calibration and interior balance remain open.

## Validation

The warning-fatal Lake build, individual leanchecker replay and quick
gate pass on the compute workstation. The four axiom reports contain
only propext, Classical.choice and Quot.sound. The symbolic replay
reproduces result.json byte for byte with SymPy 1.14.0.
