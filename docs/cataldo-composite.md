# Static composite sources and radial transit

The Lean module `GororobaMath.Relativity.CataldoComposite` extends the static
spherical solution in `CataldoWormhole`. It uses orthonormal density, radial
pressure and one of two equal transverse pressures. Multiplication by the
Einstein coupling κ converts all three entries to inverse length squared.

## Source audit

Write P = a²/r⁴ in scaled units. A planar stress contributes
(−p/3, −p, p/3), a radial Maxwell stress contributes (e, −e, e), and
a negative vacuum term contributes (−b, b, b). The last two vanish
individually in the radial null contraction. Thus the radial null demand
fixes p before any transverse fit. At the throat `throat_split` gives
the unique p = P and e = b = P/4. This is linear algebra within the
three chosen stress types. It establishes neither field equations nor a state.

Away from the throat `exterior_split` requires equal extra magnitudes
q = Pr/(3r+a). The radial conservation operator on a diagonal stress is
pᵣ′ + (ρ+pᵣ)φ′ + 2(pᵣ−pₜ)/r. Its value for the planar sector is
4q/r. For the two additional terms the values are −q′−4q/r and q′.
Their sum cancels the planar residual exactly. Theorems `planar_divergence`,
`exchange_required` and `composite_bianchi` distinguish total balance
from separate conservation. A constant cosmological term and source-free
Maxwell field cannot maintain this split separately. A proposed interaction
must account for the momentum transfer and the apparatus.

In SI units the scalar area product is c⁴/(2G). Angular integration of
pressure magnitude supplies neither a net vector thrust nor energy.
`admissibility` assumes a common sampled stress, a supplied field density
lower bound −B and a linear mechanical model. The null contribution of
the apparatus is m+s, including radial pressure s. For positive planar
capacity p the gain must reach (P+3(m+s)/4)/p, while the numerator must
stay at or below 3B. A rest mass alone supplies insufficient information
about stresses. A state-specific quantum inequality still requires a
worldline, sampling function, field content, units and boundary conditions.
`mechanical_decay` bounds one linear mode with restoring stiffness above
the attractive gradient. Zero damping allows persistent motion. This
calculation leaves spacetime perturbations open.

## Transit audit

The affine path uses signed proper radial distance per coordinate second.
`body_transit` bounds the interval of nose and tail overlap for fixed
coordinate separation. `controlled_transit` uses the lapse floor 3/4.
A timelike tangent does not establish a realizable thrust profile or a
rigid body. The existing free fall from infinity has local β² = 7/16.
A 10 m/s local transit requires a different trajectory.

The supplied static radial curvature formula follows by differentiating
the lapse N = exp φ twice along proper distance and dividing by N.
With (dr/dl)² = 1−b/r, its second term is (b−rb′)φ′/(2r²).
Lean evaluates this expression at the throat. The derivation from a
connection and the physical geodesic deviation law remain external inputs.
At a = 50 m the linear differential acceleration magnitude c² × 2 m/(6a²)
is about 1.20 × 10¹³ m/s². Slowing the vehicle leaves this radial term.
An ultrastatic Ellis transit uses a different lapse and curvature.

## Next discriminating tests

1. Derive the curvature tensor in a regular proper-distance chart and
   bound finite-size corrections along a controlled world tube.
2. Supply an interacting matter action and derive the three exchange
   terms. Reject any mismatch before testing mode stability.
3. Instantiate a valid sampled inequality and include support stress.
   Reject a source when its bound excludes the necessary null budget.
4. Test perturbations of the coupled fields and metric. The linear
   support inequality alone qualifies only one mechanical mode.

## Units, transfer and frame conventions

The stress entries and sampled stress budgets use κ = 8πG/c⁴ times SI
values with a common normalized sampler. Divide by κ to obtain Pa or
J/m³. In particular the physical throat pressure magnitude is 1/(κa²).
The area identity uses SI values directly. The support variables refer
to volume stresses. A plate's mass per area requires a spatial profile
and support stresses before it enters this budget. The oscillator uses
stiffness and damping divided by the effective mass.

Theorem `sector_exchange` differentiates q. Its logarithmic slope is
−3/r − 3/(3r+a), strictly between −4/r and −3/r. Both extra divergences
are negative. Their sum fixes the compensating transfer required of
the planar sector. This constraint leaves the interaction law open.
Theorem `sampled_null` applies any linear functional on real histories.
Positivity, normalization, and a field-specific bound require independent
evidence. The equality e = b enters the density bound only.

A static observer measures v/N for coordinate speed v, so 10 m/s locally
at the throat corresponds to 7.5 m/s in the affine model. The radial
boost determinant in `radial_boost` preserves the supplied sectional
curvature. With relative acceleration −c²K times radial separation, the
positive throat value gives compression. The estimate leaves transverse
tides and acceleration gradients along a driven path unbounded.
