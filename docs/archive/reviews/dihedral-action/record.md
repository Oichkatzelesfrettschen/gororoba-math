# The dihedral action and descent through one doubling

The T3 briefs cover f0c1ef71d and the extension 770643e81. They ask
whether the image contains all automorphisms, whether the six maps
remain distinct at level two and whether a single fixed unit suffices
to recover a lower automorphism.

The acting check uses the trace of twice left multiplication to recover
the real part. The equation `trace_mutLeft` in ScalarMutation gives
the coefficient 2^(k+1) at parameter one. Linear equivalences that
preserve the product preserve the unit by surjectivity. The two
factors commute and intersect inside the trivial center of the
six-element group.

Neon high checks the group law and kernel. Free Muse and DeepSeek
flag a possible reading of the subgroup as the full group. The scope
guide separates the image from the open surjectivity claim. The action
starts at level two. At that level the lower algebra is complex and the
target is quaternionic. The classification problem starts at level four.
The extension proves that preservation of the lower algebra together
with the fixed unit recovers a diagonal lift. The rotation disproves
the single-unit criterion. Muse confirms the remaining quantifier
over all automorphisms.

The strict Lean build, kernel replay and quick checks pass. A consumer
distinguishes a rotation from a reflection and verifies the kernel at
level four. Replacing the reflection by the same rotation makes the
inequality fail. Both injection and image characterization use only
propext, Classical.choice and Quot.sound.

HY4 also distinguishes the image from the full automorphism group.
DeepSeek asks for the role of multiplicativity in reconstructing the
second half. The proof applies the product law to (b,0)j and the
scope guide names that step. Neon high asks for the counterexample as
a member of the automorphism group. Theorem `unit_insufficient` packages
the rotation and its multiplication law from level two onward.
A control asserting lower preservation for that rotation fails.

SubQ checks the original action and raises the same scope and trace
questions. The source of the coefficient is `trace_mutLeft` at one.
The strict build and kernel replay verify its application and the
definitional reductions. The image characterization keeps existence
at all levels from four onward open.

Nemotron Super VL disputes the factor one half. Its first three
findings assume an already normalized map. In OrderThree, the actual
`orderThree_cube` gives T³ = 8I, `orderThree_mul_succ` gives
T(x)T(y) = 2T(xy) and `orderThree_reflect` gives 2FT = T²F.
For S = T/2 these yield S³ = I, S(x)S(y) = S(xy) and FS = S²F.
Removing the half breaks all three. The fourth finding agrees with
the scope clarification. For the fifth, multiplication of linear
equivalences composes right to left. The four constructor cases of
`action.map_mul'` and the kernel replay check that convention.

Neon high, Muse and DeepSeek return extension reports. Free HY4,
SubQ and Nemotron Super VL time out on the extension. Those attempts
supply no verdict.
