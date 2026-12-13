/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFifthData

@[expose] public section

namespace CayleyDickson.Tower.Projection.Fifth
open CayleyDickson.Tower.Projection.Quotient

def walk (w : List (Fin 6)) := edges false 1#6 (w.map ![1,2,4,8,16,32])

/-- The 168 equations and first 35200 raw rows take 186.60 s together in one kernel run. -/
theorem equations : ∀ i, valid blocks scale i := by decide +kernel

private theorem fork {f : ℕ → Bool} {l r : Mask.Tree} {s w : ℕ} {z : ℤ}
    (a : f s = true) (b : l.all f = true) (c : r.all f = true) :
    (Mask.Tree.node l s z w r).all f = true := by
  simp only [Mask.Tree.all, a, b, c, Bool.and_true]

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_0 : branch0_0.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_1 : branch0_1.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_2 : branch0_2.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_3 : branch0_3.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_4 : branch0_4.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_5 : branch0_5.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_6 : branch0_6.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece0_7 : branch0_7.all (aligned (walk word0) keep table0 blocks) = true := by
  decide +kernel

/-- Seven internal nodes of 64 rows complete the branches of the 186.60 s pilot design. -/
theorem align0 : table0.all (aligned (walk word0) keep table0 blocks) = true := by
  refine fork ?_ (fork ?_ (fork ?_ piece0_0 piece0_1) (fork ?_ piece0_2 piece0_3))
    (fork ?_ (fork ?_ piece0_4 piece0_5) (fork ?_ piece0_6 piece0_7))
  all_goals decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_0 : branch1_8.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_1 : branch1_9.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_2 : branch1_10.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_3 : branch1_11.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_4 : branch1_12.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_5 : branch1_13.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_6 : branch1_14.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece1_7 : branch1_15.all (aligned (walk word1) keep table1 blocks) = true := by
  decide +kernel

/-- Seven internal nodes of 64 rows complete the branches of the 186.60 s pilot design. -/
theorem align1 : table1.all (aligned (walk word1) keep table1 blocks) = true := by
  refine fork ?_ (fork ?_ (fork ?_ piece1_0 piece1_1) (fork ?_ piece1_2 piece1_3))
    (fork ?_ (fork ?_ piece1_4 piece1_5) (fork ?_ piece1_6 piece1_7))
  all_goals decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_0 : branch2_16.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_1 : branch2_17.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_2 : branch2_18.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_3 : branch2_19.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_4 : branch2_20.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_5 : branch2_21.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_6 : branch2_22.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece2_7 : branch2_23.all (aligned (walk word2) keep table2 blocks) = true := by
  decide +kernel

/-- Seven internal nodes of 64 rows complete the branches of the 186.60 s pilot design. -/
theorem align2 : table2.all (aligned (walk word2) keep table2 blocks) = true := by
  refine fork ?_ (fork ?_ (fork ?_ piece2_0 piece2_1) (fork ?_ piece2_2 piece2_3))
    (fork ?_ (fork ?_ piece2_4 piece2_5) (fork ?_ piece2_6 piece2_7))
  all_goals decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_0 : branch3_24.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_1 : branch3_25.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_2 : branch3_26.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_3 : branch3_27.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_4 : branch3_28.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_5 : branch3_29.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_6 : branch3_30.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- At most 69 states of 64 rows. The unsplit 550-state pilot takes 186.60 s. -/
private theorem piece3_7 : branch3_31.all (aligned (walk word3) keep table3 blocks) = true := by
  decide +kernel

/-- Seven internal nodes of 64 rows complete the branches of the 186.60 s pilot design. -/
theorem align3 : table3.all (aligned (walk word3) keep table3 blocks) = true := by
  refine fork ?_ (fork ?_ (fork ?_ piece3_0 piece3_1) (fork ?_ piece3_2 piece3_3))
    (fork ?_ (fork ?_ piece3_4 piece3_5) (fork ?_ piece3_6 piece3_7))
  all_goals decide +kernel

end CayleyDickson.Tower.Projection.Fifth
