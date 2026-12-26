/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

/-!
# Sedenion plane keys and the participation graph

Use (a,b)(c,d) = (ac - conj(d)b, da + b conj(c)) with outermost high bit.
The connection to multiplication in Tower uses the separate integer census.

A plane normal and a blade key both range from 9 to 15 in the recursive basis.
The low three bits label the seven axes. Incidence means even parity of the
four-bit intersection, the predicate of `C582_IndexPlaneIncidence.v`.
The graph predicate is the closed form in `C946_ZDParticipationGraph.v`.
The two Rocq enumerations supply the interpretation in terms of zero products.

Plane rows have weight four. Pairing each normal with an axis yields
a numerical identity independent of the pairing. Basis indices instead
have six keys on the active set. Their nonempty key sets distinguish
adjacent vertices by inequality, including a test for the isolated indices.
-/

@[expose] public section

namespace CayleyDickson.PlaneKey

/-- Axis zero indexes the nonzero binary vector 001. -/
abbrev Axis := Fin 7

/-- The plane normal and key have leading bit one. -/
def incident (row column : Axis) : Bool :=
  let bits := (row.val + 9) &&& (column.val + 9)
  (bits % 2 + bits / 2 % 2 + bits / 4 % 2 + bits / 8 % 2) % 2 == 0

/-- Number of common keys, including the row weight on the diagonal. -/
def common (row other : Axis) : Nat :=
  ((List.finRange 7).filter fun key => incident row key && incident other key).length

theorem symmetric : ∀ row column, incident row column = incident column row := by
  intro row column
  unfold incident
  rw [Nat.and_comm]

theorem common_eq : ∀ row other, common row other = if row = other then 4 else 2 := by
  decide

/-- The trace distinguishes the multiplicities of the two nonconstant eigenvalues. -/
theorem diagonal_count :
    ((List.finRange 7).filter fun row => incident row row).length = 4 := by
  decide

/-- A signed vertex of the seven-dimensional cross-polytope as a basis index. -/
def vertex (axis : Axis) (high : Bool) : Fin 16 :=
  ⟨axis.val + 1 + (if high then 8 else 0), by split <;> omega⟩

/-- The two isolated indices are the real unit and the newest doubling unit. -/
def adjacent (left right : Fin 16) : Bool :=
  left != right && left != 0 && left != 8 && right != 0 && right != 8 &&
    (left.val ^^^ right.val) != 8

theorem vertex_injective {row other : Axis} {side flip : Bool}
    (same : vertex row side = vertex other flip) : row = other ∧ side = flip := by
  revert same
  revert row other side flip
  decide

theorem vertex_range : ∀ index : Fin 16,
    (∃ axis side, vertex axis side = index) ↔ index ≠ 0 ∧ index ≠ 8 := by
  decide

theorem isolates : ∀ index, adjacent 0 index = false ∧ adjacent 8 index = false := by
  decide

theorem cross_adjacency : ∀ row other side flip,
    adjacent (vertex row side) (vertex other flip) = (row != other) := by
  decide

theorem plane_overlap_identity (row other : Axis) (side flip : Bool) :
    2 * (adjacent (vertex row side) (vertex other flip)).toNat + common row other = 4 := by
  rw [cross_adjacency, common_eq]
  revert row other
  decide

/-- Closed predicate for keys of products containing a given basis index.
The integer census checks the predicate against all ordered signed blade pairs. -/
def indexKeys (index : Fin 16) : List Axis :=
  (List.finRange 7).filter fun key =>
    index.val % 8 != 0 && index.val % 8 != key.val + 1

theorem index_key_count : ∀ index,
    (indexKeys index).length = if index = 0 ∨ index = 8 then 0 else 6 := by
  decide

/-- The key lists use increasing order, so list equality is set equality. -/
theorem participation_from_keys : ∀ left right,
    adjacent left right =
      (! (indexKeys left).isEmpty && ! (indexKeys right).isEmpty &&
        indexKeys left != indexKeys right) := by
  decide

end CayleyDickson.PlaneKey
