# A quartic Artin factor on a family of tower sections

The statements for every level have Lean proofs in
[DoubledNullity](../lean/GororobaMath/CayleyDickson/DoubledNullity.lean):
the power of the quartic along the family (`cofactorAt_double_four`) and
the two nullity recurrences (`finrank_pureKernel_double`,
`finrank_pureKernel_double_of_orthogonal`). The Galois argument, the
nullities at level five, the monodromy and the level-six formula for a
nonzero z₁₆ are written arguments with finite replays and no
machine-checked proof.
The page concerns the reduced roots on specified lines. It gives no factorization of the
ambient hypersurface and no automorphy claim. Level n means A_n of
dimension 2^n. A doubly pure element (p,q) of A_n is the complex vector
z = p + iq on the 2^(n−1) − 1 pure coordinates of A_(n−1), so level
five has 15 coordinates and concerns zero divisors of A₅.

## Section and predictions

Use [A5-357](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/main/docs/evidence/a5-exceptional-fibers/ledger_resolved.tsv)
with z₁ through z₇ equal to u = (1,t,2,0,0,0,0), z₈ = t+m,
and z₉ through z₁₅ equal to v = (t+1,1,t,0,0,0,0).
Write U = t²+5, V = 2t²+2t+2, W = 4t+1 for the two squares and
the dot product. Then

    Q = U + V + (t+m)²
    G = Q² − 4(UV − W²).

The initial calculation supplied the following results before this
replay. At m = 2, Q = 4t²+6t+11 and
G = 8t⁴+40t³+140t²+124t+85. The quartic has types 4 and 1+3
at 29 and 13. The next level gives Q³G² up to sign on the low
slice and loses G when z₁₆ changes to one.

The prospective checks were persistence and quadratic separation for
m = 2 + 13·29·37 k, k any integer, loss off the slice, and skew
nullities 3,5,9 at quartic roots. The last prediction needs a
qualification. At t = 3 modulo 13 the measured nullities are 5,11,23.
Here Q also vanishes, so z² = 0 and z lies in its own annihilator. The
pattern 3·2^(j+1) − 1 predicts 47 at the next size, which the replay
confirms. The section on kernel dimensions proves it for every j. At t = 35 and 39 modulo 41, Q takes values 37
and 15 and both rows give 3,5,9. All three tests use m = 2.

## Arithmetic over the two base fields

The following squarefree factor degrees hold throughout the progression
because reduction at the three primes removes k. The leading
coefficients 4 of Q and 8 of G are units there, so no degree drops.

| Prime | Q | G |
|---|---|---|
| 13 | 1+1 | 1+3 |
| 29 | 1+1 | 4 |
| 37 | 2 | 2+2 |

Modulo 13 the monic quartic is (t+10)(t³+8t²+9t+10), with no
linear factor in the cubic. Modulo 29 it is t⁴+5t³+3t²+t+7.
The remainder of t^841−t is 24+13t+4t²+24t³, coprime to it,
which excludes factors of degrees one and two.

Work over either the rationals or Q(i). The three primes split in
Q(i), so their residue fields are unchanged. For each polynomial
separately its distinct roots modulo the prime lift uniquely over
unramified extensions by Hensel's lemma. Frobenius permutes the
lifts with cycle lengths given by the factor degrees. At 13 use
only the quartic since the two polynomials share a reduced root.
The quartic group contains a 4-cycle and a 3-cycle. Its order is
divisible by 12 and the only index-two subgroup of S₄ is A₄,
which lacks a 4-cycle. Thus the group is S₄.

The quadratic is irreducible by 37. Its field differs from the
unique quadratic subfield of the quartic splitting field because
at 29 it splits while the quartic Frobenius is odd. The joint group
is therefore S₂ × S₄. This is an arithmetic statement about these
lines, separate from [the histogram](https://github.com/Oichkatzelesfrettschen/gororoba-math/blob/8b5784388d812a88b74356933d14c6f7aa2c16b6/local/a5-tower/research/w13-a6-index-group/PREDICTIONS-frobenius.md).

On the quartic roots the permutation representation splits into
constants and the three-dimensional sum-zero space. The latter has
trace equal to the fixed-point count minus one, hence −1 at 29 and
zero at 13. It is irreducible in characteristic zero since subtracting
a transposition from any vector with unequal entries gives a multiple
of a coordinate difference, whose orbit spans the space. Its local
factor at an unramified place of cycle lengths d_j is
(1−T)/∏_j(1−T^d_j). The quadratic contributes a separate sign
character after removing its constants. The two orbits each supply
one constant summand. No count of the ambient strata is used.

## Persistence and kernel dimension

By the [restriction identity](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/main/docs/evidence/stiefel-pfaffian-higher/README.md#shape-modulo-q),
f_(n+1) = ±Q f_n(u+iv) f_n(u−iv) at z = (u,v) with the newest
coordinate zero (step 3 there). With all other added coordinates zero
too, v = 0 and Q is the Q of u, which gives the polynomial identity
f_(n+1) = ±Q f_n².
Starting at f₅ = ±QG, induction gives

    f_(5+j) = ± Q^(2^(j+1)−1) G^(2^j).

The Lean theorem `cofactorAt_double_four` states this for every pure sedenion z
with Q ≠ 0 over every field with the identity as its star, so also over the
rational functions in t. It needs no restriction identity: left multiplication by (z,0) has the square of
the determinant of that by z, and the determinant is (Q f(z))². For
a general v the restriction identity is `splitCofactor_coeff_zero` of
[SplitCoordinates](../lean/GororobaMath/CayleyDickson/SplitCoordinates.lean),
proved over fields of characteristic zero that contain i.
Reduction preserves the same two root orbits at every level.
Multiplicities do not create extra points.

Over characteristic zero fix a quartic root. It is simple since G is
irreducible, and Q is nonzero there by irreducibility and degree. Let C_z be the pure projection of left
multiplication on pure inputs. Its nullity at level five is three.
Indeed z is in its kernel, and deleting index 1 gives a Pfaffian
±QG since z₁ = 1. At a simple root the even minor has corank two,
since corank at least four would kill every Pfaffian derivative by
expansion in entries. So this 14 by 14 minor has rank 12, and the skew
matrix C_z has rank 12 or 14. Suppose it is 14, so that the kernel is
the line of z. Take v with v₁ = 0 whose image C_z v vanishes off index
1. Then 0 = zᵀC_z v = (C_z v)₁, so v lies in the kernel and v = 0 since
z₁ = 1. The minor would be invertible, a contradiction. The rank is 12
and the nullity is three. The same argument works at the two roots
modulo 41, which are simple.

If the skew nullity is h, full left multiplication has nullity h−1.
On the span of 1 and z it is invertible since z² = −Q and Q ≠ 0. On the
pure orthogonal complement of z it acts by C_z and stays there by skew
symmetry. Since z·z = Q ≠ 0, z lies in ker C_z and off its own
complement, so that complement meets ker C_z in dimension h−1. Right multiplication has the same nullity by conjugation.
Doubling with zero high half gives the direct sum of C_z and full
right multiplication on the new pure space. Thus h becomes 2h−1,
giving 1+2^(j+1) at level 5+j. Lean proves h − 1 to be the full nullity
(`finrank_pureKernel_eq_nullity_add_one`) and the closed form
2^j (h−1) + 1, whenever some vector of ker C_z is not orthogonal to z. This
identifies the quartic orbit on a prescribed nullity stratum along the family.

At a point with Q = 0 suppose that z is orthogonal to the kernel of
C_z. Full left multiplication sends a+v to az + C_z v − z·v. The image
of the skew matrix C_z is the orthogonal complement of its kernel, so
C_z v₀ = −z has a solution, and z·v₀ = −(C_z v₀)·v₀ = 0. The full nullity
is therefore h+1, and h becomes 2h+1 in place of 2h−1. The new kernel is
the sum of the kernel of C_z, of dimension h, and the kernel of full
right multiplication in the new coordinates, of dimension h+1. The
doubled z is zero in the new coordinates, so the orthogonality persists. At t = 3 modulo 13 the
kernel at level five has dimension 5 and is orthogonal to z, by a finite
check in the replay. Lean proves the
persistence (`dot_double_eq_zero`) and the closed form 2^j (h+1) − 1 under
the hypothesis of orthogonality. The nullity at level 5+j is then 3·2^(j+1) − 1.
The replay finds 47 and 95 at the next two sizes.

For z₁₆ = 1 with the other added entries zero the level-six
remainder modulo G has coefficients in ascending order
(24,0,13,7) modulo 29 and (15,2,30,12) modulo 37. The first
already rules out divisibility throughout the progression, since
the leading coefficient 8 is a unit there. This control also works
for any integral z₁₆ congruent to one modulo 29.

The [A₆ cofactor formula](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/main/docs/evidence/a5-zero-divisor-cohomology/plane.md#the-a_6-cofactor-beside-the-embedded-a_5-space)
gives the reason. With z₁₆ = s and the other added entries zero,

    f₆ = ±(Q+s²)³ (G+2s²Q+s⁴)²,

so at s = 1 the remainder modulo G is that of (Q+1)³(2Q+1)². An
irreducible quartic divides no product of quadratics, so G is lost at
every nonzero rational s: there G+2s²Q+s⁴ reduces to s²(2Q+s²). The
multiplicities three and two persist, on a shifted quadratic and quartic.
The replay checks the formula at s = 1 and m = 2 as an identity in t.

## Exact replay

Run the Python block with SymPy 1.14.0 and assertions enabled. It passes
under Python 3.12.16 and 3.14.10. In the code n is the basis size
2^(level−1) and the deleted minor has size n−2. Its Pfaffian is z₁
times a polynomial of degree n/2−2, and z₁ = 1, so rational elimination
at n/2−1 points fixes it. Values at 15 and 16 are held out.

```python
from functools import cache
from sympy import Poly, symbols, interpolate
t=symbols("t")
@cache
def sign(a,b,n):
    if n==1:return 1
    h=n//2
    if a<h:return sign(a,b,h) if b<h else sign(b-h,a,h)
    return (-1 if b else 1)*sign(a-h,b,h) if b<h else (1 if b>h else -1)*sign(b-h,a-h,h)

def matrix(n,x,m,w=0):
    z=[0,1,x,2,0,0,0,0,x+m,x+1,1,x,0,0,0,0]+[w]+[0]*n
    return [[0 if i==j else sign(i^j,j,n)*z[i^j] for j in range(1,n)] for i in range(1,n)]

def pf(A):
    # Integer input, rational Schur complements.
    from fractions import Fraction
    v=Fraction(1)
    while A:
        j=next((i for i,x in enumerate(A[0]) if x),None)
        if j is None:return 0
        if j!=1:
            A[1],A[j]=A[j],A[1]
            for row in A:row[1],row[j]=row[j],row[1]
            v=-v
        d=Fraction(A[0][1])
        v*=d
        A=[[A[i][k]+(A[1][i]*A[0][k]-A[0][i]*A[1][k])/d
            for k in range(2,len(A))] for i in range(2,len(A))]
    assert v.denominator==1
    return int(v)

def section(n,w):
    def value(x):return pf([row[1:] for row in matrix(n,x,2,w)[1:]])
    f=Poly(interpolate([(j,value(j)) for j in range(n//2-1)],t),t)
    assert all(f.eval(j)==value(j) for j in (15,16))
    return f

def factors(f,p):
    h=Poly(f.as_expr(),t,modulus=p).monic()
    return sorted((g.degree(),e) for g,e in h.factor_list()[1])

from sympy.polys.matrices import DomainMatrix
from sympy import GF

def check():
    for m in (13951,2):
        U=t*t+5
        V=2*t*t+2*t+2
        W=4*t+1
        Q=Poly(U+V+(t+m)**2,t)
        G=Q**2-4*Poly(U*V-W**2,t)
        for p,a,b in [(13,[1,1],[1,3]),(29,[1,1],[4]),(37,[2],[2,2])]:
            assert factors(Q,p)==[(j,1) for j in a]
            assert factors(G,p)==[(j,1) for j in b]
    assert G==Poly(8*t**4+40*t**3+140*t**2+124*t+85,t)
    g=Poly(G.as_expr(),t,modulus=29).monic()
    r=Poly(t**841-t,t,modulus=29)%g
    assert [int(r.nth(j))%29 for j in range(4)]==[24,13,4,24]
    assert r.gcd(g).degree()==0
    assert g==Poly(t**4+5*t**3+3*t**2+t+7,t,modulus=29)
    assert Poly(G.as_expr(),t,modulus=13).monic()==Poly((t+10)*(t**3+8*t**2+9*t+10),t,modulus=13)
    assert section(16,0)==Q*G
    assert section(32,0)==Q**3*G**2
    f=section(32,1)
    assert f==(Q+1)**3*(G+2*Q+1)**2
    for p,want in [(29,[24,0,13,7]),(37,[15,2,30,12])]:
        r=Poly(f.as_expr(),t,modulus=p)%Poly(G.as_expr(),t,modulus=p)
        assert [int(r.nth(j))%p for j in range(4)]==want
    for p,a,want in [(13,3,[5,11,23]),(41,35,[3,5,9]),(41,39,[3,5,9])]:
        assert G.eval(a)%p==0 and (Q.eval(a)%p==0)==(p==13)
        assert G.diff().eval(a)%p and (p==13 or Q.eval(a)%p=={35:37,39:15}[a])
        assert [n-1-DomainMatrix.from_list(matrix(n,a,2),GF(p)).rank()
                for n in (16,32,64)]==want
    # The shared root: z is orthogonal to the kernel, and the nullity is 3*2^(j+1)-1.
    kernel=DomainMatrix.from_list(matrix(16,3,2),GF(13)).nullspace().to_Matrix().tolist()
    z=[1,3,2,0,0,0,0,5,4,1,3,0,0,0,0]
    assert len(kernel)==5 and not any(sum(int(a)*b for a,b in zip(row,z))%13 for row in kernel)
    assert [n-1-DomainMatrix.from_list(matrix(n,3,2),GF(13)).rank() for n in (128,256)]==[47,95]
    print("section checks pass")

check()
```

## Varying the intercept over the complex numbers

A separate argument gives geometric monodromy S₂ × S₄ for the A₅
line sections. This uses the polynomials themselves, independently
of the finite histograms. The predicted test was that the two
discriminants in t have simple, disjoint zeros as functions of m.
The exact degrees are 2 and 12. The checks below pass.

First G is irreducible over C(m). Regard it initially as a polynomial
in m over C(t). Put D = UV − W². A root yields √D up to sign, and
then m+t is a square root of −(U+V)+2√D for one choice of sign.
D has four simple roots, so √D lies outside C(t). The norm of this last
radicand from C(t,√D) to C(t) is (U−V)²+4W², also with four simple
roots. The norm of a square is a square, so the radicand is none. Thus the field degree is four by two successive quadratic
extensions. Gauss's lemma in both directions applies since the
leading coefficients in m and t are nonzero constants.

Both leading coefficients in t are constants, so no root goes to
infinity at a finite m. Remove from the complex m-line the
discriminant and resultant zeros.
The latter form a finite set since Q and G are coprime at m = 2.
The quartic cover is connected by irreducibility, so its action on
the four sheets is transitive. Loops about finite punctures generate
the fundamental group. A simple discriminant zero gives a single
double root and a transposition. Indeed the degree of the gcd with the
derivative is the corank of the Sylvester matrix there, and a
determinant vanishes at least to the order of the corank. A simple zero
leaves a gcd of degree one. The two colliding roots then form a local
quadratic with simple discriminant zero, so its square root changes
sign around the loop. Disjoint discriminants keep the other factor
unramified there. At a zero of the resultant alone a root of Q meets a
root of G while each polynomial keeps distinct roots, so the loop gives
the identity on each set of sheets.

The quartic transpositions therefore act alone and generate S₄,
since their edge graph is connected by transitivity and swaps along
paths generate all swaps. The independent quadratic swap supplies
S₂. These same loops occur inside the space of all ordered affine
lines a+tb of full, separable, coprime degrees. Its monodromy cannot
exceed the product because A5-357 defines Q and G on the whole space. Thus that
larger family has the same geometric group in characteristic zero.

This does not fix a single number field across specializations or
imply a finite-prime distribution. At A₆ the nonzero remainder at
z₁₆ = 1 rules out generic divisibility by this G in the transverse
family, since division by G uses only the constant leading coefficient
8. It does not exclude other special fibers or determine the A₆ group.

```python
from sympy import symbols,discriminant,resultant,Poly
m,t=symbols('m t')
U,V,W=t*t+5,2*t*t+2*t+2,4*t+1
Q=U+V+(t+m)**2
G=Q**2-4*(U*V-W**2)
D=Poly(discriminant(G,t),m)
E=Poly(discriminant(Q,t),m)
print(D.degree(),D.gcd(D.diff()),D.gcd(E),E.gcd(E.diff()))
print(D.factor_list())
for A in [U*V-W**2,(U-V)**2+4*W**2]:
    f=Poly(A,t)
    assert f.degree()==4 and f.gcd(f.diff()).degree()==0
assert D.degree()==12 and E.degree()==2
assert all(g.degree()==0 for g in (D.gcd(D.diff()),D.gcd(E),E.gcd(E.diff())))
assert resultant(Q,G,t).subs(m,2)==3906240
print("all branch checks pass")
```
