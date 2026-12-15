import Mathlib.Tactic.FinCases
import GramFold0
import GramFold1
import GramFold2
import GramFold3
import GramFold4
import GramFold5
import GramFold6
import GramFold7
import GramFold8
import GramFold9
import GramFold10
import GramFold11
import GramFold12
import GramFold13
import GramFold14
import GramFold15
import GramFold16
import GramFold17
import GramFold18
import GramFold19
import GramFold20
import GramFold21
import GramFold22
import GramFold23
import GramFold24
import GramFold25
import GramFold26
import GramFold27
import GramFold28
import GramFold29
import GramFold30
import GramFold31
import GramFold32
import GramFold33
import GramFold34
import GramFold35
import GramFold36
import GramFold37
import GramFold38
import GramFold39
import GramFold40
import GramFold41
import GramFold42
open CayleyDickson.Tower.Projection
namespace CayleyDickson.Tower.Projection.Seventh
def tables : Fin 43 → Mask.Tree := ![Fold0.table, Fold1.table, Fold2.table, Fold3.table, Fold4.table, Fold5.table, Fold6.table, Fold7.table, Fold8.table, Fold9.table, Fold10.table, Fold11.table, Fold12.table, Fold13.table, Fold14.table, Fold15.table, Fold16.table, Fold17.table, Fold18.table, Fold19.table, Fold20.table, Fold21.table, Fold22.table, Fold23.table, Fold24.table, Fold25.table, Fold26.table, Fold27.table, Fold28.table, Fold29.table, Fold30.table, Fold31.table, Fold32.table, Fold33.table, Fold34.table, Fold35.table, Fold36.table, Fold37.table, Fold38.table, Fold39.table, Fold40.table, Fold41.table, Fold42.table]
theorem tables_checked : Verified tables := by
  intro i
  fin_cases i
  · exact Fold0.accepted
  · exact Fold1.accepted
  · exact Fold2.accepted
  · exact Fold3.accepted
  · exact Fold4.accepted
  · exact Fold5.accepted
  · exact Fold6.accepted
  · exact Fold7.accepted
  · exact Fold8.accepted
  · exact Fold9.accepted
  · exact Fold10.accepted
  · exact Fold11.accepted
  · exact Fold12.accepted
  · exact Fold13.accepted
  · exact Fold14.accepted
  · exact Fold15.accepted
  · exact Fold16.accepted
  · exact Fold17.accepted
  · exact Fold18.accepted
  · exact Fold19.accepted
  · exact Fold20.accepted
  · exact Fold21.accepted
  · exact Fold22.accepted
  · exact Fold23.accepted
  · exact Fold24.accepted
  · exact Fold25.accepted
  · exact Fold26.accepted
  · exact Fold27.accepted
  · exact Fold28.accepted
  · exact Fold29.accepted
  · exact Fold30.accepted
  · exact Fold31.accepted
  · exact Fold32.accepted
  · exact Fold33.accepted
  · exact Fold34.accepted
  · exact Fold35.accepted
  · exact Fold36.accepted
  · exact Fold37.accepted
  · exact Fold38.accepted
  · exact Fold39.accepted
  · exact Fold40.accepted
  · exact Fold41.accepted
  · exact Fold42.accepted
theorem seventh_value : moment = 5019681961 / 9035415 := moment_of_tables tables tables_checked
open GramLimit MeasureTheory SphereMoment Filter
open CayleyDickson.Tower
theorem seventh_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (Finset.card {i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n :=
  tail_of_tables tables tables_checked u law
#print axioms seventh_value
#print axioms seventh_tail
end CayleyDickson.Tower.Projection.Seventh
