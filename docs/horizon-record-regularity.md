# Regularity of the records past a Cauchy horizon

Two statements about the construction in Section 7 of [Paper I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf)
of OpenAI math family 390. Both are proofs by hand. They use Hypothesis 7.1, Section 7.2.1, Lemma 7.4 and Section 7.3 of that paper as
stated there, and this repository has replayed none of them. No Lean or Rocq source states either result.

Notation follows Section 7 of the paper. M is the maximal development, P the reference extension of Hypothesis 7.1, H the smooth piece of the
Cauchy horizon, N_c the extension with label c in the cube C = [0, 1]^ℕ, and F_c the tidal reading of an observer along a parallel axis, with
proper time 0 at the crossing. A common observer is one that crosses H in an attached patch. Write p for the crossing point, the
velocity and the axis together, 3 + 3 + 2 = 8 parameters, and F_c(p, t) for the reading. For t ≤ 0 the reading does not depend on c; call it F(p, t).

## No analytic record

**Proposition A.** Under Hypothesis 7.1 the family of Theorem 7.2 can be chosen so that, in addition, for every label, every common observer and every
parallel axis, the reading is not real analytic at the crossing.

Theorem A of the paper applies Theorem 7.2 to its development without further conditions (Section 8, p. 56), so the choice is available
for the collapse data.

*Step 1: an analytic reading is fixed by the past.* Let Q be one of the countably many compact boxes of parameters p, with a time δ > 0 for which every
reading stays in its chart for |t| ≤ δ and Lemma 7.4 applies for 0 < t < δ. For rational A > 0 and 0 < R < δ let K = K(Q, A, R) be the set of p in Q for
which F(p, ·) on (−R, 0] extends to a holomorphic function T_p on the disc |z| < R with |T_p| ≤ A. Neither K nor T_p depends on the control or the
label. By Montel's theorem and the identity theorem K is compact, and every derivative T_p^(j)(t) is continuous in p on K. If F_c(p, ·) is
analytic at 0, then p lies in some K(Q, A, R) with F_c(p, t) = T_p(t) for |t| < R.

*Step 2: the germ is Hölder in p.* Set t₀ = R/4. The Taylor coefficients of T_p at 0 are smooth in p, but the bounds on their p-derivatives can grow
without control in the order, so they give no modulus of continuity for T_p(t₀). The past gives one. For p and q in K the function T_p − T_q is at most
2A on the disc, and on I = [−R/2, −R/4] it equals F(p, ·) − F(q, ·), which is at most L|p − q| because the metric of M is smooth up to H. The two-constants
theorem gives a number ω in (0, 1), the least harmonic measure of I over the points |z| ≤ R/2 off I, with

    |T_p(z) − T_q(z)| ≤ (2A)^(1−ω) (L|p − q|)^ω    for |z| ≤ R/2.

By scaling ω does not depend on R. Cauchy's estimate on the circle of radius R/4 about t₀ gives for every j

    |T_p^(j)(t₀) − T_q^(j)(t₀)| ≤ j! (4/R)^j (2A)^(1−ω) (L|p − q|)^ω.

The exponent is the same for every order j.

*Step 3: an open condition.* For each (Q, A, R) require that for some finite r

    min over (p, c) in K × C of max over j < r of |F_c^(j)(p, t₀) − T_p^(j)(t₀)| > 0.

For fixed r this is open in the space of coefficients of Section 7.3, by joint continuity and compactness. A family that meets every one of these
countably many conditions has no analytic reading, by Step 1.

*Step 4: the condition is dense.* Truncate the coefficients on the patch of Q after k terms, so that F_c depends on k label coordinates there. Take
r > k + 8/ω. By Lemma 7.4 at the fixed time t₀ and compactness, finitely many controls Z_1, ..., Z_m give the derivatives of order below r a
differential of rank r at every p in Q and every label. Add b_1 Z_1 + ... + b_m Z_m to the constant term A_i. Let G(b, p, c) in ℝ^r be the resulting list
of derivatives at t₀, and Y(p) the list for T_p. G is continuously differentiable, and its differential in b has rank r for |b| ≤ β, so for every p, c, y

    vol{b : |b| ≤ β, |G(b, p, c) − y| ≤ η} ≤ C η^r

with C uniform. Cover K by at most C ε^(−8) sets of diameter ε, each with a chosen point in K, and the k label coordinates by at most C ε^(−ωk) sets of diameter
ε^ω. If G(b, p, c) = Y(p) for some p in K and some c, then at the chosen points of the two sets that hold p and c the distance |G − Y| is at most C ε^ω, by Step 2. So
the set of such b has volume at most

    C ε^(ωr − 8 − ωk),

which tends to 0 with ε. Arbitrarily small b outside it exist. The label coordinates after the k-th have zero coefficients on this patch, so the condition of Step 3
holds on all of K × C. The conditions of Step 3 are open and dense in the same Baire space as condition (7.4), and the curvature witness is an open
condition there, so one family meets all of them. ∎

*Why the count of the paper does not apply as it stands.* Condition (7.4) compares two readings that are both smooth in every parameter, and the implicit function theorem
counts dimensions. T_p is defined on the closed set K alone and need not be Lipschitz there. Step 2 replaces smoothness by one Hölder exponent, and the
count pays for it with the larger r.

*Scope.* Analytic at the crossing means analytic on both sides of it, as `AnalyticAt` does in
[HorizonRecords](../lean/GororobaMath/Relativity/HorizonRecords.lean). If the reading in M is itself not analytic up to the crossing, K is empty and the
statement is immediate. A reading that is analytic from the later side alone, [0, ε), has the Taylor coefficients of the past but need not
continue the past reading, so Step 2 does not reach it, and that case stays open outside the flat example. The family is chosen. An
extension outside it can have an analytic reading, as Minkowski space does in Example 7.3.

## Branching in Gevrey classes

A function is of class G^s, s ≥ 1, if on compact sets its derivatives of order n are at most C^(n+1) n!^s. G^1 is the analytic class. For s > 1 there
are nonzero functions of class G^s with compact support.

**Proposition B.** Let s > 1. Suppose that in Hypothesis 7.1 every point of H has a chart in which the metric of P and the hypersurface H are of class G^s. Then
Theorem 7.2 holds with extensions N_c whose metrics are of class G^s in charts about every attached point of H, and Proposition A holds for the same family.

Example 7.3 satisfies the hypothesis, since the metric and the cone are analytic. So the past of a point in Minkowski space has, for each s > 1, a Hilbert cube of inequivalent
vacuum extensions of class G^s. For s = 1 the identity theorem allows at most one analytic reading per observer and axis.

The proof follows the steps of Section 7.2 and 7.3 that solve an equation.

*Strip correction, equation (7.1).* The operator R averages integrals along directions e with e_1 > 1/2, so it commutes with translations. Its
sources vanish for negative depth together with all derivatives, so ∂^α R f = R ∂^α f for every α, and the bound of the paper from level j − 2 to level j
applies to each ∂^α f with one constant. Measure u by the sum over α of σ^|α| |α|!^(−s) times the level-40 norm of ∂^α u. For s ≥ 1 the binomial
coefficients make this norm submultiplicative up to a constant, and N is analytic in its arguments where H is nondegenerate. The difference N(w_0 + z) − N(w_0) takes one
derivative fewer than R returns, and that derivative is part of the base level, not of α. The inequality ‖u‖_(j−1) ≤ Cd‖u‖_j holds for each ∂^α u. So (7.1) is a contraction in
the new norm for small d, and z is of class G^s. The two derivatives of the control w in the source are taken once, and a smaller σ absorbs them. The smooth weight over the
directions e needs no Gevrey bound.

*Evolution.* The harmonic reduction is a symmetric hyperbolic system for Y = (g, ∂_s g, ∂_i g) with coefficients analytic in Y. Let y_n be the sum of the
norms of ∂^α Y over |α| = n, a_n the same for a coefficient matrix A(Y), and E = Σ τ^n y_n / n!^s with a radius τ that decreases in time. The commutator of ∂^α, |α| = m, with
A(Y)∂_j contains for 1 ≤ b ≤ m the term C(m, b) a_b y_(m−b+1). With the weight τ^m / m!^s it equals

    τ^(−1) · [τ^b a_b / b!^s] · [τ^(m−b+1) y_(m−b+1) / (m−b+1)!^s] · (m−b+1) · (b! (m−b+1)! / m!)^(s−1),

and b! (m−b+1)! ≤ m! for 1 ≤ b ≤ m, so the last factor is at most 1 for s ≥ 1. The sum over b and m is at most C(E) Σ n τ^(n−1) y_n / n!^s, which the decrease of τ
absorbs when −dτ/dt ≥ C(E). The estimate closes on a short time that depends on E at the start. The reference is of class G^s uniformly on the slices close to the horizon point, so
the strip width is fixed first and the slice is then taken close enough, in the order of the paper. The equation then bounds the time derivatives in the same class. The
harmonic coordinates of P solve a linear wave equation with coefficients of class G^s, and the same estimate applies. Cutoffs that extend the data to a torus are taken of class G^s.

*Rank.* Lemma 7.4 states that the differential of finitely many derivatives of the reading maps the smooth controls onto ℝ^(m+1) at every smooth control. The differential is continuous
in a finite norm. Controls of class G^s', 1 < s' < s, with compact support are dense in the smooth ones in that norm, by mollification, and the image of a dense subspace
under a linear map onto a finite-dimensional space is the whole space. So the rank holds for these controls at every control of class G^s. The oscillatory waves of the lemma need no Gevrey estimate. Lemma 7.5 passes in the same way.

*Choice of the family.* Replace the space of smooth coefficients by absolutely summable ones in the Banach space of controls on the patch with finite norm at a fixed radius σ. Controls of class G^s' lie in
it for every σ. The admissible set is open in a Banach space, truncation approximates in its norm, and the perturbations of (7.4) and of Step 4 use finitely many directions, now of class G^s'. Every
open condition of Section 7.3 uses finitely many derivatives. So the Baire argument and Proposition A carry over. Lemmas 7.6 and 7.7 and the maximal enlargements use no regularity beyond smoothness. ∎

*Scope.* The hypothesis on P is not known for the collapse data: the paper claims a smooth passage and states no Gevrey bound for it. Proposition B therefore
settles the local construction of Section 7.2, and the Gevrey class of the collapse development near the horizon stays open.
