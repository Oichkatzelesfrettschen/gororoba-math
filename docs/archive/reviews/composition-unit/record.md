# Left identity and unital normalization

The acting review of 3019f22fe checks that T fixes the left identity,
that polarization works for an indefinite form, and that evaluation at
1 and i precludes any right identity in the plane example.

Neon medium flags the real-number import. The strict Lean 4.35 build
accepts Mathlib.Basic.Real.Basic. The proposed Mathlib.Data.Real.Basic
emits a deprecation warning that explicitly redirects to the current
path. The proof-only tactic imports become private. The review also
asks for a formal obstruction to a multiplicative equivalence and a
split-signature control. The correction transports a right identity
through any such equivalence and constructs the normalized product
and its twisting isometry for the split plane. The source check of
Elduque, arXiv:1810.09979v1, Theorem 2.11 and Corollary 2.12 confirms
the isotropic and real classifications for unital Hurwitz algebras.

The strict build and separate kernel replay pass. All four theorem
queries use only propext, Classical.choice and Quot.sound. The seven
general model isomorphisms remain open.

Zen Muse, DeepSeek, HY4, SubQ and Nemotron Super VL each report a
free usage limit. These responses provide no mathematical verdict.
