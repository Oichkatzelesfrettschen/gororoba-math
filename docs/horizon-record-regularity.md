# Regularity of the records past a Cauchy horizon

Two statements about the construction in Section 7 of Paper I of OpenAI math family 390
([PDF](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf)).
Both are proofs by hand. They use Sections 7.1 to 7.4 of that paper and the application in Section 8 as stated
there, and this repository has replayed none of them. No Lean or Rocq source states either result.

Notation follows Section 7 of the paper. M is the maximal development, P the reference extension of Hypothesis
7.1, H the smooth piece of the Cauchy horizon, N_c the extension with label c in the cube C = [0, 1]^ℕ, and
F_c the tidal reading of an observer along a parallel axis, with proper time 0 at the crossing. A common
observer is one that crosses H in an attached patch. Write p for the crossing point, the velocity and the axis
together, 3 + 3 + 2 = 8 parameters, and F_c(p, t) for the reading. For t ≤ 0 the reading does not depend on c;
call it F(p, t).

## No analytic record

**Proposition A.** Under Hypothesis 7.1 the family of Theorem 7.2 can be chosen so that, in addition, for
every label, every common observer and every parallel axis, the reading is not real analytic at the crossing.

Theorem A of the paper applies Theorem 7.2 to its development without further conditions (Section 8, p. 56),
so the choice is available for the collapse data.

*Step 1: an analytic reading is fixed by the past.* Let Q be one of the countably many compact boxes of
parameters p, with a time δ > 0 for which every reading stays in its chart for |t| ≤ δ and Lemma 7.4 applies
for 0 < t < δ. Each Q lies over one patch. For rational A > 0 and rational R in (0, δ) let K = K(Q, A, R) be
the set of p in Q for which F(p, ·) on (−R, 0] extends to a holomorphic function T_p on the disc |z| < R with
|T_p| ≤ A. Neither K nor T_p depends on the control or the label. By Montel's theorem and the identity theorem
K is compact, and every derivative T_p^(j)(t) is continuous in p on K. If F_c(p, ·) is analytic at 0, then p
lies in some K(Q, A, R) with F_c(p, t) = T_p(t) for |t| < R.

*Step 2: the germ is Hölder in p.* Set t₀ = R/4. The Taylor coefficients of T_p at 0 are smooth in p, but the
bounds on their p-derivatives can grow without control in the order, so they give no modulus of continuity for
T_p(t₀). The past gives one. For p and q in K the function T_p − T_q is at most 2A on the disc, and on I =
[−R/2, −R/4] it equals F(p, ·) − F(q, ·), which is at most L|p − q| because the metric of M is smooth up to H.
Let ω be the least harmonic measure of I, seen from the points |z| ≤ R/2 off I in the disc |z| < R slit along
I. It lies in (0, 1), and the two-constants theorem on the slit disc gives

    |T_p(z) − T_q(z)| ≤ (2A)^(1−ω) (L|p − q|)^ω    for |z| ≤ R/2.

By scaling ω does not depend on R. Cauchy's estimate on the circle of radius R/4 about t₀ gives for every j

    |T_p^(j)(t₀) − T_q^(j)(t₀)| ≤ j! (4/R)^j (2A)^(1−ω) (L|p − q|)^ω.

The exponent is the same for every order j.

*Step 3: an open condition.* For each (Q, A, R) require that for some finite r

    min over (p, c) in K × C of max over j < r of |F_c^(j)(p, t₀) − T_p^(j)(t₀)| > 0.

For empty K the condition is void. For fixed r it is open in the space of coefficients of Section 7.3, by
joint continuity and compactness. A family that meets every one of these countably many conditions has no
analytic reading, by Step 1.

*Step 4: the condition is dense.* Truncate the coefficients on the patch of Q after k terms, so that F_c
depends on c_1, ..., c_k alone there, and c below stands for these k numbers. Take r > k + 8/ω. By Lemma 7.4
at the fixed time t₀ and compactness, finitely many controls Z_1, ..., Z_m give the derivatives of order below
r a differential of rank r at every p in Q and every label. Add b_1 Z_1 + ... + b_m Z_m to the constant term
A_i. Let G(b, p, c) in ℝ^r be the resulting list of derivatives at t₀, and Y(p) the list for T_p. G is
continuously differentiable, and its differential in b has rank r for |b| ≤ β, so for every p, c, y

    vol{b : |b| ≤ β, |G(b, p, c) − y| ≤ η} ≤ C η^r

with C uniform. Cover K by at most C ε^(−8) sets of diameter ε, each with a chosen point in K, and the k label
coordinates by at most C ε^(−ωk) sets of diameter ε^ω. If G(b, p, c) = Y(p) for some p in K and some c, then
at the chosen points of the two sets that hold p and c the distance |G − Y| is at most C ε^ω, by Step 2. So
the set of such b has volume at most

    C ε^(ωr − 8 − ωk),

which tends to 0 with ε. Arbitrarily small b outside it exist. The label coordinates after the k-th have zero
coefficients on this patch, so the condition of Step 3 holds on all of K × C. The conditions of Step 3 are
open and dense in the same Baire space as condition (7.4), and the curvature witness is an open condition
there, so one family meets all of them. ∎

*Why the count of the paper does not apply as it stands.* Condition (7.4) compares two readings that are both
smooth in every parameter, and the implicit function theorem counts dimensions. T_p is defined on the closed
set K alone and need not be Lipschitz there. Step 2 replaces smoothness by one Hölder exponent, and the count
pays for it with the larger r.

*Scope.* Analytic at the crossing means analytic on both sides of it, as `AnalyticAt` does in
[HorizonRecords](../lean/GororobaMath/Relativity/HorizonRecords.lean). The conditions of Step 3 also exclude a
reading that is analytic from the later side alone, on [0, ε), at every p in some K(Q, A, R): its Taylor
coefficients at 0 are those of T_p. Since K(Q, A, R) lies in K(Q, A, R') for R' < R, one may take R < ε, and
then it equals T_p near t₀. One case stays open outside the flat example: the past reading has no holomorphic
extension about the crossing, and the later reading equals its Taylor series on [0, ε). Step 2 has no past
interval to start from there, and coefficients alone give no Hölder bound. A smooth F can have the Taylor
series (z/R)^n at parameters p_n = 2^(−2^n) and zero at their limit, and then the values at t₀ differ by
4^(−n), which for large n exceeds C p_n^ω for every C and every ω > 0.

The family is chosen. An extension outside it can have an analytic reading, as Minkowski space does in Example
7.3.

## Branching in Gevrey classes

A function is of class G^s, s ≥ 1, if on compact sets its derivatives of order n are at most C^(n+1) n!^s. G^1
is the analytic class. For s > 1 there are nonzero functions of class G^s with compact support.

**Proposition B.** Let s > 1. Suppose that in Hypothesis 7.1 every point of H has a chart in which the metric
of P and the hypersurface H are of class G^s. Then Theorem 7.2 holds with extensions N_c whose metrics are of
class G^s in charts about every attached point of H, and Proposition A holds for the same family.

Example 7.3 satisfies the hypothesis, since the metric and the cone are analytic. So the past of a point in
Minkowski space has, for each s > 1, a Hilbert cube of pairwise non-homothetic vacuum extensions of class G^s.
For s = 1 the identity theorem allows at most one analytic reading per observer and axis.

The proof follows the steps of Sections 7.2 and 7.3 that solve an equation.

*The norm.* Fix a Sobolev level k ≥ 4 in three variables, where H^k is an algebra, and a radius σ > 0. Put

    ‖u‖_σ = Σ over α of σ^|α| |α|!^(−s) ‖∂^α u‖_k.

Three facts carry the proof. First, the norm is submultiplicative up to a constant, since the binomial of
multi-indices α and β is at most C(|α|, |β|), which is at least 1, and s ≥ 1. Second, let A be real analytic
near the closure of the range of u. Then ‖(D^j A)(u)‖_k ≤ C₀ ρ^(−j) j!, uniformly for u bounded in H^k with
range in a fixed compact set. In ∂^α A(u) the terms with j factors ∂^(α_1) u, ..., ∂^(α_j) u, all α_i nonzero,
carry (1/j!) α!/(α_1! ⋯ α_j!). The 1/j! cancels the j! of the derivative. With |α| = b and |α_i| = n_i ≥ 1 the
multinomial of the α_i is at most b!/(n_1! ⋯ n_j!), so the weights leave at most this number to the power 1 −
s, and b!/(n_1! ⋯ n_j!) ≥ j!. So

    ‖A(u)‖_σ ≤ C₀ Σ over j of (C ‖u‖_σ / ρ)^j / j!^(s−1),

which is finite for every finite ‖u‖_σ because s > 1. For s = 1 the sum converges for small ‖u‖_σ alone.
Third, the same bound for DA gives ‖A(u) − A(v)‖_σ ≤ C ‖u − v‖_σ on each bounded convex set of the norm that
stays away from the singularities of A. Pairs (H, K) are measured at level 40 for H and 39 for K.

*Order of the choices, on each patch.* Cutoffs are taken of class G^s' with 1 < s' < s, so that they have
finite norm ‖·‖_σ for every σ at any width. First the lateral cutoff that makes the reference periodic and
keeps H positive definite, and σ from the uniform class of this periodic reference on the slices near the
horizon point. Then a bound ε on the controls in the norm ‖·‖_σ, below the level-40 bound of the paper, and
the strip width d. Then the cutoffs in x_1, of a width set by d, that extend the corrected data to a torus.
Then the time on which the evolution estimate closes. Last the initial slice, close enough to the horizon
point for that time and for the past cones to stay in the unaltered patch, and the boxes and collars of
Section 7.2.3. Each choice depends on earlier ones alone, since the bounds on the reference are uniform over
the slices. The bound in ‖·‖_σ is part of the definition of an admissible control here. The bound of the paper
in H^40 × H^39 alone would leave d and the time without a uniform choice.

*Slices.* In a chart of class G^s about the horizon point take a function of class G^s with timelike gradient.
Its level sets are spacelike slices of class G^s, as close to the point as needed, and they meet H
transversely in surfaces of class G^s. The depth x_1 is a coordinate of class G^s that vanishes on that
surface. So the pair (H, K) of the reference is of class G^s on each slice, with bounds uniform over the
slices near the point.

*Strip correction, equation (7.1).* The operator R averages integrals along directions e with e_1 > 1/2, so it
commutes with translations. Its sources vanish for negative depth together with all derivatives, and it reads
no depth beyond that of the point, so ∂^α R f = R ∂^α f. The bound of the paper from level j − 2 to level j,
whose proof extends the source past x_1 = d by an operator of fixed order, applies to each ∂^α f with one
constant. The linear part of the source, L(w), costs two derivatives of the base level. The difference N(w_0 +
z) − N(w_0) takes one derivative fewer than R returns, and that derivative belongs to the base level, not to
α. The inequality ‖u‖_(j−1) ≤ Cd‖u‖_j holds for each ∂^α u. With the facts on the norm, (7.1) is a contraction
in ‖·‖_σ for d small, uniformly over the admissible controls, and z is of class G^s. The smooth weight over
the directions e needs no Gevrey bound.

*Evolution.* The harmonic reduction is a symmetric hyperbolic system A⁰(Y) ∂_t Y = A^j(Y) ∂_j Y + B(Y) for Y =
(g, ∂_t g, ∂_i g), with t the harmonic time and coefficients analytic in Y. Let y_n be the sum over |α| = n of
the energy norms of ∂^α Y at level k, with A⁰(Y) as weight, a_b the sum over |β| = b of the level-k norms of
∂^β of the coefficients (A⁰)^(−1) A^j and (A⁰)^(−1) B, and

    E_N = Σ over n ≤ N of τ^n y_n / n!^s,

with a radius τ(t) that decreases. Summed over |α| = m, the terms of ∂^α with b derivatives on a coefficient,
1 ≤ b ≤ m, are at most a constant times C(m, b) a_b y_(m−b+1), since the binomial of multi-indices α and β is
at most C(m, b) and each pair β, α − β occurs once. With the weight τ^m / m!^s this equals

    τ^(−1) · [τ^b a_b / b!^s] · [τ^(m−b+1) y_(m−b+1) / (m−b+1)!^s] · (m−b+1) · (b! (m−b+1)! / m!)^(s−1),

and b! (m−b+1)! ≤ m! for 1 ≤ b ≤ m, so the last factor is at most 1. Since m − b + 1 ≤ N, no order above N
enters. The sum of τ^b a_b / b!^s over b ≤ N involves no order of Y above N and is at most C(E_N) by the
second fact, so these terms add at most C(E_N) Σ n τ^(n−1) y_n / n!^s. The terms with b = 0 integrate by parts
and, like those of B(Y), add C(E_N); the commutators of the k base derivatives stay in L², since for k ≥ 4 one
factor of each product has two derivatives to spare and is bounded. Solving the system for ∂_t Y before ∂^α is
applied, and multiplying by A⁰ afterward, leaves no commutator with A⁰. So

    dE_N/dt ≤ (dτ/dt + C(E_N)) Σ n τ^(n−1) y_n / n!^s + C(E_N).

The smooth solution of the paper exists on a common time and keeps A⁰ uniformly positive there, so the
estimate applies to it. Take −dτ/dt as the value of C at twice the initial bound. Then E_N stays below twice
that bound, and τ above half its start, on a time that does not depend on N, and N → ∞ gives the class G^s in
space. The system then bounds the time derivatives in the same class, by induction on their number. The
harmonic coordinates of P solve a linear wave equation with given coefficients of class G^s, written in a
chart whose time axis is timelike at the horizon point. After a cutoff of class G^s' that joins the metric to
its value at that point on a torus the same estimate applies with τ at most the radius of those coefficients,
and the inverse function theorem in G^s makes the harmonic charts compatible with those of P.

*Rank.* Lemmas 7.4 and 7.5 need only controls supported in the interior of the allowed region at positive
depth. Among these the ones of class G^s', 1 < s' < s, are dense in every finite norm, by mollification at a
radius below the distance to the boundary. The differential of finitely many derivatives of the reading is
continuous in a finite norm, and the image of a dense subspace under a linear map onto a finite-dimensional
space is the whole space. So the rank holds with these directions at every admissible control. The oscillatory
waves of the lemma need no Gevrey estimate.

*Choice of the family.* On each patch replace the smooth coefficients by absolutely summable ones in the
Banach space of controls with finite ‖·‖_σ, with sum of norms below ε. This is open in a Banach space, and the
countable product over the patches is completely metrizable. Controls of class G^s' have finite norm for every
σ. Truncation approximates in the norm, and the perturbations of (7.4) and of Step 4, and the curvature
witness, use finitely many directions of class G^s'. Every open condition of Section 7.3 uses finitely many
derivatives. So the Baire argument and Proposition A carry over. Lemmas 7.6 and 7.7 and the maximal
enlargements use no regularity beyond smoothness. ∎

*Scope.* The hypothesis on P is not known for the collapse data: the paper claims a smooth passage and states
no Gevrey bound for it. Proposition B therefore settles the local construction of Section 7.2, and the Gevrey
class of the collapse development near the horizon stays open.

*Prior work.* The evolution step is of a known kind. The abstract of [Spagnolo and Taglialatela
2010](https://doi.org/10.1080/03605300903440490) credits the propagation of analyticity for smoothly
symmetrizable nonlinear systems to Lax 1953 and to Alinhac and Métivier 1984. That abstract alone was read, so
the estimate for G^s is written out above and not cited.
