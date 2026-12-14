import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTypes68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/JetDegree.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {F : Type*} {d D : ℕ}
/-! ### Specialization-weighted degree -/

/-- Root-specialization weight: `X` has weight one and `Y_j` has weight `D - j`. -/
def differentialWeight (D : ℕ) : JetVariable d → ℕ
  | none => 1
  | some j => D - j

/-- The distinguished variable `X` has specialization weight one. -/
@[simp]
theorem differentialWeight_none (D : ℕ) : differentialWeight (d := d) D none = 1 :=
  rfl

/-- The jet variable `Y_j` has specialization weight `D - j`. -/
@[simp]
theorem differentialWeight_some (D : ℕ) (j : Fin (d + 1)) :
    differentialWeight D (some j) = D - j :=
  rfl

/-- If the derivative order is below the ambient degree, every jet variable has positive
root-specialization weight. -/
theorem differentialWeight_some_pos_of_order_lt_degree {D : ℕ} (h : d < D)
    (j : Fin (d + 1)) : 0 < differentialWeight D (some j) := by
  simp only [differentialWeight_some]
  have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
  omega

/-- At the boundary `D = d`, the top Hasse variable has weight zero. -/
theorem differentialWeight_top_eq_zero (d : ℕ) :
    differentialWeight d (some (Fin.last d)) = 0 := by
  simp [differentialWeight]


end
end PolynomialDifferential
