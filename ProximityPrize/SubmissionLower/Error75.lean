import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Shift68
set_option Elab.async false
namespace Polynomial
noncomputable section
variable {R : Type*} [CommRing R]
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/Polynomial/HasseTaylor/Shift.lean
def normalizedBackwardTaylorError (a : R) (p : (Polynomial R)) (d : ℕ) : (Polynomial R) :=
  (backwardTaylorResidual a p d).divX
theorem X_pow_dvd_normalizedBackwardTaylorError (a : R) (p : (Polynomial R)) (d : ℕ) :
    Polynomial.X ^ d ∣ normalizedBackwardTaylorError a p d := by
  rw [normalizedBackwardTaylorError, backwardTaylorResidual_eq]
  exact X_pow_dvd_normalizedBackwardHasseResidual d (taylor a p)
theorem X_mul_normalizedBackwardTaylorError (a : R) (p : (Polynomial R)) (d : ℕ) :
    Polynomial.X * normalizedBackwardTaylorError a p d = backwardTaylorResidual a p d := by
  rw [normalizedBackwardTaylorError, backwardTaylorResidual_eq]
  exact X_mul_normalizedBackwardHasseResidual d (taylor a p)
theorem backwardTaylorReconstruction (a : R) (p : (Polynomial R)) (d : ℕ) :
    taylor a p = C (p.eval a) + movingHasseSum a p d +
      Polynomial.X * normalizedBackwardTaylorError a p d := by
  calc
    taylor a p = C (p.eval a) + movingHasseSum a p d + backwardTaylorResidual a p d := by
      simp only [backwardTaylorResidual]
      ring
    _ = _ := by rw [X_mul_normalizedBackwardTaylorError]

/-- Reconstruction with a caller-supplied center value `y`. -/
theorem backwardTaylorReconstruction_of_eval_eq {a y : R} {p : (Polynomial R)} (d : ℕ)
    (h : p.eval a = y) :
    taylor a p = C y + movingHasseSum a p d + Polynomial.X * normalizedBackwardTaylorError a p d := by
  simpa only [h] using backwardTaylorReconstruction a p d
end
end Polynomial
