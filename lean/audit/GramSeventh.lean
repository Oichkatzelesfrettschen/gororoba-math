/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramSeventh

open CayleyDickson.Tower.Projection
open CayleyDickson.Tower.Projection.Seventh

private def selectOne : Row := fun i => decide (i = 1)

example : pairing 1 0 0 0 0 0 = [1,2,1,2,3,3,4,4,5,5,6,6,7,7] := by decide
example : value 1 0 0 0 0 0 = 0 := by
  apply same_parity 1 0 0 0 0 0 [] [2] [2,3,3,4,4,5,5,6,6,7,7] 1 <;> decide

example : terminal (dot selectOne) false 1#8 ((pairing 1 0 0 0 0 0).map axes) = true := by decide
example : terminal (dot selectOne) false 1#8 ((pairing 0 0 0 0 0 0).map axes) = false := by decide
example : terminal (dot selectOne) false 1#8 ((pairing 2 0 0 0 0 0).map axes) = false := by decide
