# Regularity of the records past a Cauchy horizon

Four statements about Paper I of OpenAI math family 390
([PDF](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf)).
Propositions A to C concern the construction in its Section 7, and Proposition D a model of the smooth passage
of its collapse data. Proposition D is proved in Lean, in
[SourceOrbitGain](../lean/GororobaMath/Relativity/SourceOrbitGain.lean). Propositions A to C are proofs by
hand. They use Sections 7.1 to 7.4 of that paper, its application in Section 8, and the count beside the model
uses Sections 2.3, 4.1, 5.1 and Aj2.1, as stated there, and this repository has replayed none of them. No Lean
or Rocq source states Propositions A to C, whose objects are the vacuum extensions of that paper.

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
[HorizonRecords](../lean/GororobaMath/Relativity/HorizonRecords.lean). Proposition C excludes more for
families that are smooth and no better. The proof above is the one that carries over to the Gevrey classes of
Proposition B.

The family is chosen. An extension outside it can have an analytic reading, as Minkowski space does in Example
7.3.

## No analytic record at any later time

**Proposition C.** Let B_0, B_1, B_2, ... be positive numbers. Under Hypothesis 7.1 the family of Theorem 7.2
can be chosen so that, in addition, each common observer and axis has a δ > 0 with

    sup over n of |F_c^(n)(p, t)| / (A^n B_n) = ∞    for every label c, every A > 0 and every t in (0, δ).

With B_n = n! no reading is real analytic at any time in (0, δ). So no reading equals an analytic function on
an interval [0, ε), whatever the past reading does. With B_n = n!^n no reading is of a Gevrey class near such
a time. Proposition A follows for these families, since a reading that is analytic at 0 is analytic at small
positive times.

*Step 1: open conditions.* Let Q be a compact box of parameters p, δ_Q its time in Lemma 7.4, J a compact
interval in (0, δ_Q) and A a positive integer. Require that for some finite r

    min over (p, c, t) in Q × C × J of max over 1 ≤ n < r of |F_c^(n)(p, t)| / (A^n B_n) > 1.

The order n = 0 is left out, since its term does not depend on A. For fixed r the condition is open, by joint
continuity and compactness. Countably many triples (Q, J, A) suffice, and an observer with parameters in Q has
δ = δ_Q. They give the proposition: for A_0 > 0 and m ≥ 1 take an integer A > m A_0. Some n ≥ 1 then has
|F_c^(n)| / (A_0^n B_n) > (A / A_0)^n > m.

*Step 2: one rapid wave for all observers and labels.* Truncate the coefficients on the patch of Q after k
terms. The controls w_c then form a compact set of smooth data. Given an order N_0 ≥ 40, take N ≥ N_0 and add
to the constant term one control of size O(1/κ) in every norm of order N, where κ → ∞ is a frequency:

    Z_κ = κ^(−N−2) Σ over i ≤ I of Re(exp(iκ λ_i φ_i) a_i)

in the block H of the paper's input variables (H, K), with the matching block K of size κ^(−N−1) for the phase
λ_i φ_i. The numbers λ_i ≥ 1 are chosen in Step 3. For one point (p*, c*, t*) the proof of Lemma 7.4 gives a
phase φ and an amplitude a, supported near the foot of a ray to the observation event, whose principal
contribution to the reading is not zero. The leading constraint operator L of (7.1) has constant coefficients
in (H, K): its symbol contracts H twice and K once with dφ. So the leading constraint term of the wave, which
vanishes at c*, vanishes at every label. The rest N of (7.1) contains H, ∂H and K alone and is smaller by a
power of κ.

The correction is therefore O(1/κ) relative to the wave at every label and cannot cancel it. It is again a
wave. The operator R averages line integrals over an open set of directions with a smooth weight, cut off past
the strip. Its kernels are homogeneous of degrees −1 and −2 near zero and smooth elsewhere, so R is a
classical pseudodifferential operator, of order −2 on the scalar source and −1 on the vector source. It keeps
the phase, and off the support of the source its output is smaller than every power of 1/κ. Solving the linear
part of (7.1) again and again gives the correction as a sum of waves with the phases λ_i φ_i, the supports of
the a_i and sizes falling by 1/κ, up to a source that is smaller than the wave by any chosen power of 1/κ.

The passage from (H, K) to the metric and its velocity, and the transport to the event, depend continuously on
(p, c, t). So the principal contribution of the fixed pair (φ, a) is continuous in (p, c, t). The phase φ has
two continuations in time, one for each root of the eikonal equation. Their rays leave a foot in opposite
directions and separate at a rate bounded below, and the event lies a positive time above the slice. So first
take the support of a so small that the second continuation misses the event with a margin. Then take a
neighborhood of (p*, c*, t*) on which the margin stays and the principal contribution is bounded below.
Finitely many such neighborhoods cover Q × C × J. Let I be their number, (φ_i, a_i) their pairs and m > 0 the
least of their bounds, halved for the two terms of each real part; a factor λ_i ≥ 1 does not lower it. A
second continuation may meet events that other pairs serve, and Step 4 allows for that.

*Step 3: the reading.* Over the short time of Lemma 7.4 the phases stay regular. So, uniformly in (p, c, t)
and for each fixed n,

    F^(n) with Z_κ − F^(n) without = κ^(n−N) [ Σ over the nodes z of M_z z^n + O(1/κ) ].

The nodes are z = ± iλ_i ν, one conjugate pair for each continuation that reaches the event, with ν the rate
at which the observer meets its phase: at most 4I of them. The M_z are bounded, and hold the phase factors.
The rates ν lie between two positive bounds, so the choice λ_i = Λ^i with Λ large keeps the nodes of different
i a fixed distance apart.

The formula holds for the linearized solution by the expansion in Lemma 7.4, with the waves of the correction
among its lower amplitudes, carried to as many terms as the order n and the losses below need. For the rest
use the norms

    |u|_m = Σ over |α| ≤ m of κ^(−|α|) ‖∂^α u‖ in L², on each slice.

They bound products and point values with a loss of κ^(3/2), and a derivative costs κ. The energy estimate of
Section 7.2.1 holds in them, since the commutators of κ^(−1)∂ with the coefficients of the solution without
Z_κ are bounded, and that with the wave itself is O(κ^(1/2−N)). For the correction (7.1) use the two steps of
the paper: the contraction at level 4, where the width d of the strip is fixed, at a loss of κ², and then one
order at a time by the gain of R. The coefficients range over a compact set of smooth functions, so the
constants do not depend on c. The linearized solution has size κ^(−N−2). The remainder solves the same
equations with sources quadratic in the difference, and the derivatives and the losses cost κ^C with C fixed.
So the remainder has size κ^(C−2N−2), which is κ^(C−N) relative to the wave, also after n derivatives. Take N
≥ C + 2. The change of the observer's path and frame enters the reading at relative order κ^(−2).

*Step 4: a large derivative.* At (p, c, t) let i be an index that serves it and z_0 = iλ_i ν its node, with
|M_(z_0)| ≥ m. The other continuation of φ_i misses the event, so the only other node of this i is −z_0. Let
q(z) = Σ q_j z^j be the product of z − z' over the nodes z' ≠ z_0 that occur. Its degree is below 4I, its
coefficients are bounded, and |q(z_0)| is bounded below. Then

    Σ over j of q_j κ^(−j) [F^(N+1+j) with Z_κ − F^(N+1+j) without] = κ [ q(z_0) z_0^(N+1) M_(z_0) + O(1/κ) ].

The left side is at most a constant times the largest of its at most 4I derivatives plus a constant, since the
derivatives without Z_κ are bounded. So one of the derivatives of orders N + 1 to N + 4I is at least a
constant times κ. For large κ it exceeds A^n B_n at every (p, c, t) in Q × C × J, and r = N + 4I + 1 meets the
condition. Since N_0 is arbitrary and Z_κ → 0 in order N ≥ N_0, the condition is dense. It joins the countable
list of open dense conditions of Section 7.3. ∎

*Why no count is needed.* Proposition A compares a reading with a function fixed by the past, and Step 4 there
counts parameters. Here the comparison is with a bounded set of derivatives, which is compact among smooth
functions. A rapid small wave leaves a compact set for all observers and labels at once.

*Scope.* The derivatives of a reading at the crossing itself are fixed by the past, so nothing is said at t =
0. The wave Z_κ is small in each finite order and large in each norm ‖·‖_σ of Proposition B, so the families
of that proposition are not covered: for them Proposition A excludes two-sided analyticity, and a reading
analytic on the later side alone is not excluded.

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

*Scope.* The hypothesis on P is not known for the collapse data. The next section names the step of the paper
that gives smoothness without a Gevrey bound.

*Prior work.* The evolution step is of a known kind. The abstract of [Spagnolo and Taglialatela
2010](https://doi.org/10.1080/03605300903440490) credits the propagation of analyticity for smoothly
symmetrizable nonlinear systems to Lax 1953 and to Alinhac and Métivier 1984. That abstract alone was read, so
the estimate for G^s is written out above and not cited.

## The smooth passage of the collapse data

Theorem A of the paper states a smooth passage through H away from one generator. The proof (Section 2.3, in
full Aj2.1, pp. 698 to 700) gains one derivative at a time near the source orbit. To pass from level i to
level i + 1 it may choose "a new block length, a new frequency cutoff and a new starting point for the
estimates farther in the past", and it adds that the bounds "need only hold one order at a time". That step
gives no Gevrey bound, and its size can be read off.

*The gain of the source orbit.* In block ℓ of the schedule the center return is x ↦ x + d_e − x² to leading
order, with d_e = b²/ℓ and 1 ≤ b ≤ 2 (Proposition 5.1). The selected orbit follows the upper root √d_e, where
the return has derivative 1 − 2b/√ℓ. By Lemma 4.1 the frequency grows by the inverse factor, ν_ℓ = −log(1 −
2b/√ℓ) ≥ 2b/√ℓ in the logarithm per cycle. A wave norm of order j then changes by −P + (j − 1/2) ν_ℓ per
cycle, with P the length of a cycle (the exponent of Section 2.3). The limiting station has ν = 0 and
contracts at every order. Block ℓ contracts at order j only if (j − 1/2) ν_ℓ < P, that is for ℓ above a
constant times j². The index ℓ grows toward the past, so every later block, of smaller index, amplifies, and
block ℓ holds at least exp(h_ℓ^(−0.04)) cycles with h_ℓ = 2^(−b_Y ℓ). So the constant of order j collects a
factor of at least the size exp exp exp(c j²).

**Proposition D (a model).** Let P, b, β > 0, and let block ℓ hold a finite number N_ℓ ≥ exp(2^(βℓ)) of cycles
for each integer ℓ ≥ ℓ_0 > 4b². Each cycle of block ℓ has the gain ν_ℓ = −log(1 − 2b/√ℓ). Number the cycles k
= 1, 2, ... backward in time through the blocks ℓ_0, ℓ_0 + 1, ..., and let λ_k be the product of exp(ν_ℓ) over
the first k cycles. Let g be smooth on the line, and bounded with all its derivatives, and

    u(x) = Σ over k ≥ 1 of e^(−Pk) g(λ_k x).

Then u is smooth. If |g^(j)(0)| ≥ 1 for infinitely many j, then u is of no Gevrey class near 0.

The theorems are `contDiff_signal`, `not_gevrey_signal` and `exists_smooth_not_gevrey`; the last gives blocks
of this kind and takes the cosine for g. The module numbers the cycles from 0. *Proof.* The k-th term of the
series for u^(j) is at most e^(−Pk) λ_k^j sup |g^(j)|. Since ν_ℓ → 0, all cycles but finitely many have jν_ℓ ≤
P/2, so the series converges uniformly and u is smooth. At 0 the terms have one sign, and u^(j)(0) = g^(j)(0)
Σ e^(−Pk) λ_k^j. Let ℓ be the integer part of (bj/P)², for j so large that ℓ ≥ ℓ_0. Each cycle in the blocks
up to ℓ has jν ≥ 2bj/√ℓ ≥ 2P, so the term at the end of block ℓ is at least exp(P N_ℓ). Hence

    log |u^(j)(0)| ≥ P exp(2^(β((bj/P)² − 1)))

for infinitely many j, while |C|^(j+1) j!^s has logarithm O(j log j) for every C ≠ 0 and s. ∎

With g(x) = cos x + sin x every derivative at 0 has absolute value 1. The model keeps the two rates of the
source orbit, the decay P of a wave and the contraction of the transverse direction, and sums one contribution
per cycle. It is smooth for the reason the paper gives: the gain tends to zero in the infinite past.

*Scope.* Proposition D is a statement about the model. For the collapse metric the count above shows that the
method of Aj2.1 cannot give a Gevrey bound: at order j its contracting tail starts at a block ℓ of size j²,
and the cycles between it and the last slice amplify. The model exhibits that mechanism. Neither shows that
the metric leaves every Gevrey class, which needs a contribution that no later one cancels. So Proposition B
is not known to apply to the collapse data, and the paper's estimates do not supply its hypothesis. The
schedule fixes the gain and the lengths of the blocks before the data are chosen, so a choice of Gevrey data
on the initial surface does not change them.
