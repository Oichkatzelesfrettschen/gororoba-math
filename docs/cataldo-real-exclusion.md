# Real temporal rates at stiffness 105/32

[The multiplier proof](../lean/GororobaMath/Analysis/CataldoRealExclusion.lean)
uses the [normalized equation and endpoint limits](cataldo-physical-count.md).
The variable $z=s^2$ distinguishes real temporal rates from real spectral
parameters. The theorem `exclude_real` says that one upper mode precludes
every mode at $t\ge0$ on the real spectral axis. Thus `no_real_rate`
excludes all real $s$, including zero. Negative real $z$ gives purely
imaginary $s$ and lies outside the claim.

## The real diagonal

Let $u$ solve $u''=(V+tA)u$ with the two normalized ends. The mixed
primitive divides by the spectral difference, which vanishes on the real
diagonal. Replace only that diagonal by
$$
 J=a|u|^2+b\Re(u'\bar u),\qquad
 a=-4/9-3x/4,\qquad b=16x/9+x^2.
$$
Two identities determine the coefficients. The cross term needs
$2a+b'=b/(2x)$ to complete the square. The throat needs
$a-b/(4x)=-8/9-x$ to match the other three singular terms.
Differentiating gives
$$
 J'=A|u|^2+b|u'+u/(4x)|^2+
 [b(V+tA-1/(16x^2))-3/4-A]|u|^2.
$$
At $t=0$, clearing positive denominators gives a polynomial with positive
coefficients. Increasing $t$ adds $btA\ge0$. Lean checks the strict
margin for every $x>0$. The sign also implies $V+tA>0$.
Hence $\Re(u'\bar u)$ increases to zero, which gives $J\le0$.
This step uses only decay of the two components. It requires no decay
rate for their product times $x^2$.

Write $P=x^{1/4}u$ and $Q=P'$. The throat expression is
$$
 J+8/(9\sqrt x)=-8(|P|^2-1)/(9\sqrt x)
 +\sqrt x\Re(((16/9+x)Q-P)\bar P).
$$
Both terms tend to zero by the amplitude and slope limits.
For an upper mode $v$, the combination
$H=\Re(F_{vv}-F_{uv}-F_{vu})+J$ therefore starts at zero.
Its derivative is $A|u-v|^2$ plus both nonnegative excess terms above.
At infinity the mixed terms vanish and $J\le0$.
Monotonicity forces $H=0$ throughout. The strict margin forces $u=0$,
contradicting the unit leading coefficient.

## Inputs for the pair count

`Match.spectrum` combines the real exclusion with the contraction and
conjugation results. The intended matching data use $J(U)=xU'-U/2$ at the
rotated match and exterior logarithmic derivative $-f$. They give
$N=J(E)+fE$, $D=J(R)+fR$ and $M=-3N/(2D)$.
The positive regular flux and $\Re f\ge0$ imply
$\Re(D\bar R)>0$. Thus differentiable column data give a holomorphic
quotient on the continuation disk. At a zero, $N+BD=0$ forces $B=0$.
The decaying combination $E+B R$ then supplies both decay limits for
the normalized even column.

The energy estimate uses $p=\|Fv_0\|_2$, $d=\|v_z-v_0\|_2$ and the
bilinear pairing $L$ in the subtracted Wronskian. From $p^2\le27$,
$d^2/10\le |z|pd$ and $|L|\le pd$, Lean obtains
$|zL|\le270|z|^2$, including the case $d=0$.
The [point replay](../ci/cataldo_physical_count.py) checks the radial
equation and external sample bounds. The numerical evidence and
the hypotheses on the exact functions remain separate.

The remaining construction must supply differentiable rotated data,
both flux signs, the integral estimates and finite-part identity, and
the normalized physical columns with the same matching coefficient.
The exterior theorem `outgoing_data` in
[CataldoRay](../lean/GororobaMath/Analysis/CataldoRay.lean)
holds eventually near zero in its own parameter. It supplies neither an
explicit neighborhood covering this disk nor the match to the throat.
These are the outstanding hypotheses for an unconditional kernel result.

The fields for shifted derivatives are independent inputs. The structure
does not enforce their radial interpretation. At a zero the decay
hypotheses already carry the tail behavior needed for existence.
Joint realizability of the inputs remains open. The order one conclusion
concerns the scalar quotient at the localized zero. Global uniqueness
concerns physical modes. Extending it to every upper zero of an arbitrary
quotient requires the separate global connection in `Outgoing`.
