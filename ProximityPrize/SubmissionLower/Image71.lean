import ProximityPrize.SubmissionLower.Subspace71
import ProximityPrize.SubmissionLower.Scale70
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open Module Set MeasureTheory
namespace MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Sébastien Gouëzel
-/
-- Adapted from Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean with the lower benchmark import.
theorem addHaar_preimage_linearEquiv (f : E ≃ₗ[ℝ] E) (s : Set E) :
    volume (f ⁻¹' s) = ENNReal.ofReal |LinearMap.det (f.symm : E →ₗ[ℝ] E)| * volume s := by
  have A : LinearMap.det (f : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' f).ne_zero
  convert addHaar_preimage_linearMap A s
  simp only [LinearEquiv.det_coe_symm]
@[simp]
theorem addHaar_preimage_continuousLinearEquiv (f : E ≃L[ℝ] E) (s : Set E) :
    volume (f ⁻¹' s) = ENNReal.ofReal |LinearMap.det (f.symm : E →ₗ[ℝ] E)| * volume s :=
  addHaar_preimage_linearEquiv _ s

/-- The image of a set `s` under a linear map `f` has measure
equal to `volume s` times the absolute value of the determinant of `f`. -/
@[simp]
theorem addHaar_image_linearMap (f : E →ₗ[ℝ] E) (s : Set E) :
    volume (f '' s) = ENNReal.ofReal |LinearMap.det f| * volume s := by
  rcases ne_or_eq (LinearMap.det f) 0 with (hf | hf)
  · let g := (f.equivOfDetNeZero hf).toContinuousLinearEquiv
    change volume (g '' s) = _
    rw [ContinuousLinearEquiv.image_eq_preimage_symm g s, addHaar_preimage_continuousLinearEquiv]
    congr
  · simpa [hf] using (measure_mono (image_subset_range _ _)).trans_eq <|
      addHaar_submodule volume _ (LinearMap.range_lt_top_of_det_eq_zero hf).ne
end MeasureTheory.Measure
