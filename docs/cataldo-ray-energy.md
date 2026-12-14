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

The even and regular columns have finite shifted slope coefficients
zero and 3/2. Their linear combination with multiplier $2M/3$ has
finite coefficient $M$. The match equation makes its value and slope
proportional to the exterior column at the match. Grönwall's inequality
propagates that relation along the rotated tail. Thus `Basis.join`
derives both decay limits from those of the exterior column.

At a zero, the even column itself has the exterior Cauchy direction.
The contour $x(t)=d\exp(l)\exp(ht)$ runs from the match to a positive
radius. In the scaled variable its equation has coefficient $h^2Q$.
`Transfer.nonzero` requires $h\ne0$ and `Transfer.pos` requires $x>0$.
The factor $h$ enters the initial derivative and its inverse enters
the final derivative. At the real endpoint,
$u=\sqrt{x}\,v$ and $u'=(v_t/h+v/2)/\sqrt{x}$, where $u'$ denotes
the real radial derivative. `Arc.transport` propagates proportionality
through that equation. A final application of the same compact-interval
estimate on the physical ray transfers decay to the even solution.

The spectrum theorem requires `Basis` at every point of the open disk
$|z-q|<10^{-4}$. This supplies the family used for the analytic error
estimate. It also needs the endpoint limits and the two exact sample
bounds. At each impedance zero in $|z-q|\le10^{-14}$ the theorem
requires `Transfer`, including both contour solutions and their
endpoint identifications. `Transfer.connection` uses that input to
derive a physical mode. Constructing the decaying solution on both
rays and proving those identifications remain open.

The shared scales in `Expansion` have intended values $x^{3/4}$
and $x^{-1/2}$. Their simultaneous realization remains open. The bounds
are sufficient for the contraction argument. They carry no optimality
claim.
