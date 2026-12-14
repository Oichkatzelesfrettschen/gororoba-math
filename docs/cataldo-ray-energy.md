# Energy on the rotated Cataldo ray

[RayEnergy](../lean/GororobaMath/Analysis/CataldoRayEnergy.lean) treats
stiffness 105/32. Its conditional spectrum theorem uses the same disk
and physical equation as the [physical count](cataldo-physical-count.md).
The coefficient calculation follows the rotated logarithmic equation
in gororoba-quantum at `22275ca13a75529642fb9de70cd0e4970e83f36f`,
`docs/evidence/cataldo-stability-continuation/impedance.md`.
The two-point subtraction below avoids evaluating the finite part of a
static integral.

## Pointwise bounds

Take $d=(8-15i)/17$, $t=\exp l$, $x=dt$ and $z=s^2$.
Primes denote derivatives in $l$. The scaled equation is
$v''=Qv$, with $Q=Q_0+zF$, $Q_0=1/4+x^2V$ and $F=x^2/3+4x/9$.
`physical_axis` checks the rational expression against the real potential
for every positive real input.

On the ray, clearing the static denominator proves $\Re Q_0>1/2$.
For $|z-q|\le10^{-4}$ the two real coefficients satisfy
$\Re(zd^2)\ge0.0003$ and $\Re(zd)\ge-0.0007$. The resulting quadratic
lower bound has its minimum at $t=14/9$, giving $\Re Q>2/5$.
Reversing the sign at $q$ violates positivity of the quadratic coefficient.
The flux $\Re(v'\bar v)$ increases. A zero endpoint flux and a nonzero
value on the corresponding side of the match give the strict interior
and exterior signs. In particular the exterior value cannot vanish
there. Differentiable data at the match then give a holomorphic quotient.

## Static profile

Set $H=t^{-3/4}(1+t/8)^{-3/2}$ and $k=H'/H$.
The comparison $\Re Q_0\ge k'+k^2$ follows by clearing denominators
and multiplying by $(1+t)^4$ to collect nonnegative coefficients.
For the static profile $v$, the derivative of
$\Re(v'\bar v)-k|v|^2$ is
$|v'-kv|^2+(\Re Q_0-k'-k^2)|v|^2$.
Its primitive tends to zero at infinity by hypothesis. Thus
$|v|^2/H^2$ decreases from one. Lean works directly with $H^2$.

For $y=\exp(l/2)$ the bound implies
$$
 |Fv|^2\le\frac{64y}{9(1+y^2/8)}
 \le\frac{144y}{(3+y)^2}
 =\frac{d}{dl}\frac{96y}{3+y}.
$$
The primitive lies between zero and 96. This coarse estimate suffices
because the disk has a stronger coercivity margin than 1/10.

## Cancellation at two points

For a dynamic solution $u_z$, let $w_z=u_z-v$ and $P_z=\Re(w_z'\bar w_z)$.
Then $w_z''=Qw_z+zFv$. Completing the square gives
$$
 |zFv w_z|\le P_z'+(5/2)|z|^2 |Fv|^2.
$$
Here the flux uses conjugation. The bilinear bracket
$W_z=u_z'v-u_z v'$ instead has derivative $zFvu_z$.
In $W_z-(z/q)W_q$ the static terms cancel in the derivative.
The two divergent terms at the throat also cancel. Indeed the shifted
slope correction changes by $-8z/9$ and both expansions use the same
inverse square root. Matching the value and slope gives regular
coefficient $2M(z)/3$. The remaining throat limit equals
$M(z)-a-(z/q)(M(q)-a)$ for static finite coefficient $a$.

The combined real flux is $P_z+|z/q|P_q$. The proof projects the
bracket onto the conjugate of its throat limit and uses monotonicity
between the two ends. It requires vanishing difference flux at both
ends. The resulting estimate is
$$
 |M(z)-a-(z/q)(M(q)-a)|\le240(|z|^2+|z||q|)\le0.004.
$$
This affine approximation uses a secant. Its slope need not equal
the derivative of the physical impedance at zero.

## Physical identification

At an impedance zero the two rotated Cauchy vectors are proportional.
A common linear map preserves that relation at a positive real radius.
Grönwall's inequality propagates the proportionality on every subsequent
compact interval, transferring decay from the outgoing wave to the
even solution. The transfer assumes the common map and the two physical
solutions. The proof does not construct the contour deformation.

The theorem still needs the radial families, their differentiability,
the static and dynamic endpoint limits, the two exact sample bounds,
and physical transfer data. The normalization scales in `Expansion`
are shared inputs. Their intended values are $x^{3/4}$ and $x^{-1/2}$.
The theorem derives the comparison, signs and affine error from these
hypotheses. It leaves their simultaneous realization open.
