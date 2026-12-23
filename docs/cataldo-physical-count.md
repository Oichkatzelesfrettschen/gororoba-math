# One upper even mode at stiffness 105/32

[The Lean module](../lean/GororobaMath/Analysis/CataldoPhysicalCount.lean)
separates two results. `mode_unique` rules out two distinct upper eigenvalues
directly from the homogeneous equation and the individual endpoint limits.
`physical_count` supplies existence conditional on the outgoing impedance
model and two point bounds. The unique object is the squared frequency
$z=s^2$, with $\Im z>0$. The theorem counts neither eigenvectors nor real
eigenvalues.

## 1. Fix the observable

In gororoba-quantum at `22275ca13a75529642fb9de70cd0e4970e83f36f`,
the directory `docs/evidence/cataldo-stability-continuation/` holds the
source calculations. The finite Robin trajectory in `refined-bracket.json`
centers its local box near $-0.0011181733272290718+6.27212211046887\,10^{-10}i$.
The outgoing calculation in `impedance.md` gives the closer center

$$q=-0.00111833070853+6.27441\,10^{-10}i.$$

Their real parts differ by about $1.574\,10^{-7}$. The earlier
[CataldoWinding](../lean/GororobaMath/Analysis/CataldoWinding.lean)
counts turns of the sampled traces and gives a condition for a continuous
loop. [CataldoShooting](../lean/GororobaMath/Analysis/CataldoShooting.lean)
treats finite-interval continuity. The physical argument below uses the
outgoing line at infinity. It needs neither sample interpolation nor a
winding-to-zero theorem.

## 2. Normalize one solution

Set $x=r-1>0$. The polynomial numerator in `impedance.py` divided by
$576x^2(1+x)^2(3x+4)^2$ gives `potential` at $C=105/32$.
Dividing the spectral coefficient $x^2/3+4x/9$ by $x^2$ gives
$A=(3x+4)/(9x)>0$. The equation in `Mode` is

$$u''=(V+zA)u.$$

The leading potential $5/(16x^2)$ gives $p(p-1)=5/16$ and powers
$-1/4,5/4$. Their difference gives the basis Wronskian $3/2$.
With singular coefficient one, the regular coefficient is $2M/3$ in
the convention of `finite-part-comparison.md`. Its vanishing selects the
even branch. The next power of the singular solution has divisor
$(3/4)(-1/4)-5/16=-1/2$, giving

$$a_z=-2(C/16+43/96+4z/9).$$

Write $P=x^{1/4}u$ and $Q=x^{1/4}(u'+u/(4x))=P'$.
The endpoint data in `Ends` require $P\to1$, $(P-1)/\sqrt{x}\to0$ and
$(Q-a_z)/\sqrt{x}\to0$ at the throat. A regular admixture adds a
multiple of $x^{3/2}$ to $P$ and leaves a constant in the last limit.
`amplitude_rate` controls the value error. The `even_slope` limit excludes
the regular admixture. At infinity both $u$ and $u'$ tend to zero. These limits specify the
model. Lean does not construct its Frobenius or decaying solutions.

## 3. Compare two modes before integrating

The finite-part argument in `finite-part-form-index.md` uses the
Lagrange identity and one negative square. The proof here works directly
with a primitive in the areal coordinate. For upper parameters $z,w$ set

$$F_{zw}=\frac{u_z\overline{u_w'}-u_z'\overline{u_w}}{\bar w-z}.$$

The denominator has strictly negative imaginary part. Differentiating
cancels both first-derivative products and the real potential.
Thus `green` gives $F_{zw}'=A u_z\overline{u_w}$.
The numerator equals $(P_z\bar Q_w-Q_z\bar P_w)/\sqrt{x}$.
Since $\bar a_w-a_z=-8(\bar w-z)/9$, `Ends.throat` gives
$F_{zw}+8/(9\sqrt{x})\to0$. Decay gives $F_{zw}\to0$ at infinity.

Take $H=\Re(F_{zz}-F_{zw}-F_{wz}+F_{ww})$. The common singular term
cancels. Both endpoint limits are zero. By `balance_deriv`,
$H'=A|u_z-u_w|^2\ge0$. Monotonicity traps $H$ between zero and zero.
Its derivative vanishes everywhere, so the solutions coincide.
Subtract their equations at a point where the normalized solution is
nonzero to get $z=w$. This argument tests every solution satisfying
`Mode` and `Ends`, including any solution missed by a numerical search.

## 4. Turn two impedance bounds into existence

The rotated estimate in `impedance.md` at fixed real stiffness subtracts
an affine function $a+bz$. The energy factor 10 and the norm bound
$\sqrt{27}|z|$ give $|M-bz-a|\le270|z|^2$. The disk of radius $10^{-4}$
about $q$ crosses the negative real axis. The analytic function needed
here continues the upper sheet across that axis. Pointwise principal
branch reassignment there would change the problem.

1. `fromEnergy` bounds the remainder by 0.004 on that disk.
   Cauchy's estimate at radius $5\,10^{-5}$ bounds its second derivative
   by $2(0.004)/(5\,10^{-5})^2=3200000$ throughout the step disk
   of radius $h=10^{-11}$. The affine part drops out.
2. Derivative variation there is at most 0.001. The two external bounds
   are $|M(q)|\le7\,10^{-15}$ and $|M(q+h)-M(q)-2h|\le h/20$.
   Subtract the linear function with slope $M'(x)$ before applying the
   mean value bound. This gives $|M'(x)-2|\le0.1$.
3. The map $T(z)=z-M(z)/2$ has Lipschitz constant at most $1/2$
   and moves the center by at most $3.5\,10^{-15}$. It maps the closed
   disk of radius $10^{-14}$ into itself. Its fixed point is a zero.
   The derivative bound excludes a multiple zero of $M$.
4. `physical_count` needs the zero-to-solution connection only on the small disk.
   `physical_conj` conjugates both derivatives and every endpoint limit.
   `conjugate_pair` then classifies all nonreal squared frequencies as
   the upper mode and its conjugate. Real modes require separate evidence.
   For claims about zeros of the function itself, `Outgoing` requires each upper zero to supply a normalized solution.
   This is an external connection hypothesis. `count` places the
   simple zero strictly inside the retained box. `box_count` excludes
   any second zero there. Uniqueness in the upper half-plane also
   excludes zeros on its four edges, all of which lie above the real axis.
5. `frequency` chooses the unique first-quadrant square root.
   The real bound on $z$ implies $\Im s>0.01$. The small disk bounds
   $2\Re s\Im s$ by $6.27441\,10^{-10}+10^{-14}$.
   Thus `left_of_edge` puts this root left of $\Re s=0.0007$.
   A separate count on $[0.0007,2]+i[-3,3]$ also needs the real axis
   and a link from the physical pair to the counted determinant.

## 5. Replay the numerical boundary

Set `GOROROBA_QUANTUM` to the source checkout and use SymPy and python-flint 0.9.0.
From the math repository run

```sh
(cd lean && lake build --wfail GororobaMath.Analysis.CataldoPhysicalCount)
(cd lean && lake env lean --run ../ci/replay_modules.lean GororobaMath.Analysis.CataldoPhysicalCount)
PYTHON=${PYTHON:-python3}
"$PYTHON" -I ci/cataldo_physical_count.py
```

The [replay](../ci/cataldo_physical_count.py) checks the solver digest
before loading a copy. It evaluates `impedance.equation` symbolically with
exact rational coefficients in place of balls. Lean proves the resulting
quotient equals $V(x)+zA(x)$ for every positive real radius and real $z$.
Both coefficients determine the complex-linear extension in $z$.
Three inequalities at $x=z=1$ reject separate mutations of the numerator,
denominator and spectral weight. At 224 and 320 bits the residual magnitude is
about $6.43224\,10^{-15}$ and the unscaled difference about
$4.08205\,10^{-13}$. These runs share a solver. Shifting the center by
one step fails the residual test. Reversing the secant fails the slope test.
The square enclosing the continuation disk passes both rotated energy
inequalities for $d=(8-15i)/17$ and the quadratic envelope check.

The script rounds each upper bound upward in units of $10^{-18}$.
Lean checks the coordinates, step and implication from those bounds to
`Samples`. The interval evaluation, static energy estimate, analytic
continuation and identification of outgoing zeros with solutions remain
external. Kernel replay checks the implications under these hypotheses.

A separate 256-bit check changes only the ray in a scratch copy of the
pinned solver from `acb(8, -15) / 17` to `acb(3, -4) / 5`. The two balls
overlap at each of $q$ and $q+h$. This tests ray dependence while sharing
the recurrence. In the source evidence directory the exact calls
`impedance_bounds.static((8, 15, 17, 8))` and
`impedance_bounds.static((3, 4, 5, 4))` check the static inequalities.
The logarithmic coefficient has real part at least $1/2$ before the
spectral term. Minimizing the quadratic
$t^2\Re(zd^2)/3+4t\Re(zd)/9$ costs at most
$4\Re(zd)^2/(27\Re(zd^2))$. The disk test keeps that loss below 0.4
on the solver ray. This positive margin applies through the entire tail.
