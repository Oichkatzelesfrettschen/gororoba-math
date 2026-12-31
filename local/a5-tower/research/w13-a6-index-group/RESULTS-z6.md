# Level-six line sections over two prime fields

This run uses [the predictions](PREDICTIONS-z6.md) and
[the producer](z6_line_sections.py) on main at
`e8683196982163312135ec3450c3ab52ae65fe69`. Their SHA-256 digests are
`96263ce2e38a29fba64f1faab6a4d6a9a8062794dc77dcfcac4ff3c406c9944d`
and `261111b463ecc3567be828954fe9e071164726ddd892c4b2a68265c599ec2634`.
The predictions name blocks 1, 2, 16, 17 and 18. Block 16 is fixed,
and 18 is the orbit partner of 17.

## P0

Each row counts 14,000 lines. The last eight columns count lines by
their number of distinct roots in the field.

| p | Total roots | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 65521 | 13779 | 5184 | 5206 | 2534 | 852 | 181 | 35 | 6 | 2 |
| 65537 | 13937 | 5170 | 5119 | 2637 | 824 | 187 | 54 | 9 | 0 |

No identity failure or degree drop occurred. Both means fall within
1 ± 0.035 and both rootless fractions within 0.36788 ± 0.017.
These two statistics leave the monodromy group undetermined.

All 8192 points from the first field passed the integer rank-28 and
vanishing minor checks with no exclusions. The 200 linear-factor
controls and 200 bumped points all had rank 30. The signed map kept
200 of 200 points. Each wrong map kept zero. A second validation of
the saved record succeeded and a zeroed first point failed the shape
check. The digest of `dump(strip_meta(p0))` is
`31436b0d2cad5d1e109a10292f80d0fa34b765f26bcd03dd4d78ffdbcfc68f50`.
The producer reports 454.3 seconds and 60 MiB peak RSS on the host of
the run. A second host takes 208.8 seconds and 73 MiB.

## P1 did not pass

The command below reached the last wrong-map check in
`validate_p1` and raised `ValueError: P1f wrong map keeps the rank`.
It wrote no P1 record. That check applies only when block 1 has rank
strictly below the Plucker bound. The diagnostic replay prints the
raw values before invoking the same validator. These measurements
do not constitute a validated P1 record.

At 65521 every measured block has 3375 columns and 980 Plucker
quadrics, giving the upper bound 2395. The ranks at 8192 points are

| Block | 1 | 2 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|
| Rank | 2394 | 2394 | 2395 | 2394 | 2394 |

Both predicted orbit pairs agree. Block 1 already has rank 2394 at
6144 rows. The neighboring sums give 3375. Replacing the last 4096
rows by the valid images gives 2394. **Both** wrong maps also give
2394, below 2395. Thus P1f fails even though the sums break the
bound. Equality of sampled ranks alone does not identify a symmetry.
The Plucker array digest in the diagnostic run is
`df297f00c6d8ea059a99584304cb98206bc86defcd19b49987d265c2d9cb8273`.

The diagnostic run takes 218.3 seconds with 1968 MiB peak RSS.
The five block times in table order are 19.5, 19.6, 19.3, 17.8 and
18.5 seconds. The smaller sample takes 13.9 seconds. The valid map,
bit swap, wrong signs and sums take 16.8, 17.3, 21.9 and 23.5 seconds.
This is within P1e on the host of the run. On a second host the first
Python snippet under Replay takes 288.2 seconds with 2137 MiB peak RSS
and gives the same ranks and the same exception. No conclusion on higher degrees,
rare strata or ranks at larger sample sizes follows.

## Replay

Linux, Python 3.12.16, NumPy 2.3.5, python-flint 0.9.0; the second host
runs Python 3.14.10, NumPy 2.5.5 and python-flint 0.9.0. In this directory
choose a fresh scratch directory for the records.

```sh
sha256sum -c PREDICTIONS-z6.sha256
python3 -B z6_line_sections.py --self-test
python3 -B z6_line_sections.py --out /tmp/math-section-p0.json --stage p0
python3 -B z6_line_sections.py --out /tmp/math-section-p1.json --stage p1 --points /tmp/math-section-p0.json
```

The last command fails as described above. To inspect the ranks use

```python
import z6_line_sections as z
from time import time
import resource
clock={}
start=time()
r=z.build_p1(z.P1_PARAMS,"/tmp/math-section-p0.json",clock)
print(z.dump(r),flush=True)
print(clock,time()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
z.validate_p1(r)
```

## Exploratory check after P1f

If u and v belong to ker C_z for a nonzero z, skew multiplication
gives C_u z = C_v z = 0. The stacked matrix must have rank below 31.
For the first 200 planes of the transported half, the joint nullity
is one on all originals and all valid images. It is zero for all 200
images under each wrong map. Thus both wrong maps break the incidence
condition on this sample, even when a degree-two rank fails to detect
it. This later check leaves the registered failure in place.

```python
from z6_line_sections import *
from collections import Counter
p=65521
r=json.load(open('/tmp/math-section-p0.json'))
zs=[list(map(int,pt['z'].split())) for pt in r['points'][4096:4296]]
# Reconstruct using the actual global counters.
raw=[]
for i,z in enumerate(zs,4096):
    x,nl=nmod_mat(NZ,NZ,[v for row in cz_rows(z,p) for v in row],p).nullspace()
    assert nl==3
    cu=draw(f"a6z6p1/{i}",6,p)
    raw.append([[sum(cu[k+off]*int(x[j,k]) for k in range(3))%p for j in range(NZ)] for off in (0,3)])
pi=order7_map()
for perm,sg in [(list(range(32)),[1]*32),(pi,sign_solution(pi)),(bit_swap_map(),[1]*32),(pi,[1]*32)]:
    hist=Counter()
    for pair in raw:
        rows=[]
        for v in pair:
            w=[0]*31
            for j in range(1,32):w[perm[j]-1]=sg[j]*v[j-1]%p
            rows.extend(cz_rows(w,p))
        hist[31-nmod_mat(62,31,[x for row in rows for x in row],p).rank()]+=1
    require(hist=={(1 if sg!=[1]*32 or perm==list(range(32)) else 0):200},'joint nullity')
    print(hist)
```

## Direct incidence on the full transported half

The follow-up prediction was 4096 passes each for the identity and
the signed map, zero each for the wrong maps. All four counts agree.
For a nonzero decomposable bivector form P = uvᵀ − vuᵀ. Its image is
the plane spanned by u and v. Directly test C_(gz) P' = 0 where P'
comes from the transported bivector and gz is the transported source.
This tests the actual incidence without a block rank comparison.
It fixes the source to gz, so unlike the earlier joint kernel
calculation it does not rule out a different source on the extra rows.
The two tests agree on the first 200. The largest dot product is bounded
by 31·65520², inside int64.
The result leaves P1f failed.

```python
from z6_line_sections import *
p=65521
r=json.load(open('/tmp/math-section-p0.json'))
zs=[list(map(int,pt['z'].split())) for pt in r['points']]
pl=plucker_points(zs,p)[4096:]
pi=order7_map()
for perm,sg in [(list(range(32)),[1]*32),(pi,sign_solution(pi)),(bit_swap_map(),[1]*32),(pi,[1]*32)]:
    images=transport_bivectors(pl,perm,sg,p)
    accepted=0
    for z,row in zip(zs[4096:],images,strict=True):
        w=[0]*31
        for j in range(1,32):w[perm[j]-1]=sg[j]*z[j-1]%p
        P=np.zeros((31,31),dtype=np.int64)
        P[np.triu_indices(31,1)]=row
        accepted+=int(not ((np.array(cz_rows(w,p))@(P-P.T))%p).any())
    require(accepted==(4096 if sg!=[1]*32 or perm==list(range(32)) else 0),'direct incidence')
    print(accepted)
```

## The relation behind the equal ranks

On the 8192 points block 1 has one relation beyond the Plucker
quadrics. Write a point as P = uvᵀ − vuᵀ with u and v in ker C_z. On
every point the row 16 of P² vanishes off the diagonal. Its entry at 17,
the sum of p_(a,16) p_(a,17) over the other indices a, is the relation
that block 1 holds.

The row follows from one property of the kernel. If the bilinear dot
product of ker C_z is c u₁₆v₁₆ for some scalar c, then for j ≠ 16

    (P²)_(16,j) = (u·v)(u₁₆v_j + v₁₆u_j) − (u·u)v₁₆v_j − (v·v)u₁₆u_j = 0.

On 8191 of the points the property holds with c = (z·z)/z₁₆². On the
last one z₁₆ and coordinate 16 of the whole kernel are zero, so the row
of P itself is zero. [Where the row vanishes](#where-the-row-vanishes)
decides the property on the whole hypersurface.

The entry (16, 16 XOR c) of P² lies in block c. So on these points each
block c other than 0 and 16 holds a relation of this kind. The measured
blocks 1, 2, 17 and 18 all read one below their bound, and block 16
meets it. The equal ranks within the orbits of P1b follow from the row
as well and are no separate sign of a symmetry.

A signed permutation π that fixes 16 sends the entry (16,j) of P² to the
entry (16,π(j)) up to sign, so it carries a vanishing row 16 to a
vanishing row 16. Both wrong maps of P1f fix 16, though they move 17, so
neither could raise the rank of block 1 on these points. The control was
blind to them by construction. Block 16 pairs no index with 16 and
holds no such relation.

Two predictions preceded the replay below, made after the ranks above.
Row 16 vanishes on all 8192 points while row 17 does not, apart from its
entry at 16, which row 16 shares. An image under a map that moves 16
lifts the rank of block 1 to 2395 while a transposition of 1 and 2
leaves it at 2394. All hold: row 16 has a
nonzero entry on 0 points, row 17 on 8190, and the ranks are 2395 for
the transposition of 1 and 16, 2394 for that of 1 and 2, and 2394 for
the bit swap. A control for a later registration therefore needs a wrong
map that moves 16. P1f stays failed.

```python
from z6_line_sections import *
p=65521
r=json.load(open('/tmp/math-section-p0.json'))
seen=0
for pt in r['points']:
    z=[int(v) for v in pt['z'].split()]
    x,nl=nmod_mat(NZ,NZ,[v for row in cz_rows(z,p) for v in row],p).nullspace()
    B=np.array([[int(x[j,k]) for j in range(NZ)] for k in range(3)],dtype=np.int64)
    # The Gram matrix of the kernel, cleared of the denominator z16 squared.
    left=(B@B.T)%p*(z[15]**2%p)%p
    require(((left-sum(v*v for v in z)%p*(np.outer(B[:,15],B[:,15])%p))%p==0).all(),'dot product of the kernel')
    require(z[15]%p!=0 or not B[:,15].any(),'kernel at z16 = 0')
    seen+=z[15]%p!=0
require(seen==8191,'points with z16 nonzero')
pl=plucker_points([list(map(int,pt['z'].split())) for pt in r['points']],p)
rows=[0,0]
for row in pl:
    P=np.zeros((31,31),dtype=np.int64)
    P[np.triu_indices(31,1)]=row
    P=(P-P.T)%p
    for k,i in enumerate((15,16)):
        rows[k]+=int(np.delete((P[i]@P)%p,[15,16] if k else 15).any())
require(rows==[0,8190],'rows 16 and 17 of the square')
def swapped(i,j):
    m=list(range(32))
    m[i],m[j]=j,i
    return m
for m,want in ((swapped(1,16),2395),(swapped(1,2),2394),(bit_swap_map(),2394)):
    mixed=np.concatenate([pl[:4096],transport_bivectors(pl[4096:],m,[1]*32,p)])
    require(block_rank(mixed,1,8192,p)[0]==want,'rank of block 1')
print(rows,'ranks agree')
```

## Where the row vanishes

The row of index 16 in P², its diagonal entry included, vanishes at
every point with z₁₆ ≠ 0 and at every point of nullity three. It fails
at some points with z₁₆ = 0 and higher nullity.

**z₁₆ ≠ 0, any nullity.** The Lean theorem `sq_top_mul_dot` of
[PureKernelDot](../../../../lean/GororobaMath/CayleyDickson/PureKernelDot.lean)
gives z₁₆² (u·v) = (z·z) u₁₆v₁₆ for u and v in the kernel, at every level
and over every field with 2 ≠ 0, and `newest_row_sq_eq_zero` gives the
row. The mechanism is the cyclic trilinear form (xa)·b of pure elements.
Write z = (x, s + y) and take a kernel vector (a,b) with coordinate 16
zero. Its two halves give xa + by = r and bx = ya + sa once the scalar s is
split from y. Their dot products with b and a give s(a·a + b·b) = 0,
and those with y and x give s(z·v) = 0.

**z₁₆ = 0, nullity three.** This step is a written argument. Near such a
point the hypersurface has nullity exactly three, since the rank of C_z
cannot drop nearby, and f₆ = 0 forces nullity three or more. The
kernel is therefore a bundle of rank three there. The polynomial f₆ is
not divisible by z₁₆, since its restriction to z₁₆ = 0 is
±Q f₅(x + iy) f₅(x − iy), so the points with z₁₆ ≠ 0 are dense. The row
vanishes on them and by continuity at the point.

**z₁₆ = 0, nullity seven.** The point z = −e₁ + i e₁₉ − e₂₄ + i e₂₅ lies on the
hypersurface with rank 24. Its kernel holds u = −e₅ + e₁₅ + e₂₂ + e₂₈ and
v = −i e₂ − i e₈ − e₉ + e₁₆. Here u·v = 0, v·v = 0 and u·u = 4, so the row 16
of P² is −4 v₁₆ v, with the entries 4i, 4i and 4 at 2, 8 and 9. Its diagonal
entry is −4. The replay below checks this over the Gaussian integers.

An exploratory search of 6000 sparse points over 65537 found the
failure only at z₁₆ = 0, z·z = 0 and nullity 7, on 8 of 95 such points
whose kernel has a nonzero coordinate 16. It found none at nullity 3, 5, 11
or 15. That search decides nothing about nullity 5 or 9 at z₁₆ = 0.

```python
from sympy import I, Matrix
from z6_line_sections import SIGN
def vec(**c): return Matrix(31, 1, lambda i, _: c.get(f"e{i + 1}", 0))
def cz(z): return Matrix(31, 31, lambda a, b: 0 if a == b else SIGN[(a + 1) ^ (b + 1)][b + 1] * z[((a + 1) ^ (b + 1)) - 1])
z = vec(e1=-1, e19=I, e24=-1, e25=I)
u = vec(e5=-1, e15=1, e22=1, e28=1)
v = vec(e2=-I, e8=-I, e9=-1, e16=1)
C = cz(z)
assert C.T == -C and C.rank() == 24
assert not any(C * z) and not any(C * u) and not any(C * v)
P = u * v.T - v * u.T
row = {j + 1: x for j, x in enumerate((P * P)[15, :]) if x}
assert row == {2: 4 * I, 8: 4 * I, 9: 4, 16: -4}
# The same vectors leave the kernel when z16 is moved off zero.
assert any(cz(z + vec(e16=1)) * u)
print("row 16", row)
```
