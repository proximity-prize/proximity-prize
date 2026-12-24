import ProximityPrize.SubmissionLower.Closed7101
import ProximityPrize.SubmissionLower.CellsF7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount7101
open Filtration.Third7101
open Power7101 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}

namespace Glen7101
open Rest7101.Glen
theorem limitF (hr : Fits r (pts g t)) 
    {v : Forms} (hv : Slab7101.Block 21 (pts g t) v) :
    v.totalDegree + 5*weightedTotalDegree Fin.val v ≤ 33 ∧ v.totalDegree ≤ 44 := by
  have ht := weight v
  have hz0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 23 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceF0 (by decide) (Nat.le_of_not_lt h₁))
  have hz3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceF3 (by decide) (Nat.le_of_not_lt h₁))
  have hz4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 14 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceF4 (by decide) (Nat.le_of_not_lt h₁))
  have hz5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 9 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceF5 (by decide) (Nat.le_of_not_lt h₁))
  have hz6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 0 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceF6 (by decide) (Nat.le_of_not_lt h₁))
  omega
end Glen7101
end Koala73.Slices.Orbit
end
