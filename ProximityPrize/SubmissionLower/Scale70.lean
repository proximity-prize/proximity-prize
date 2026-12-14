import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open Module Set MeasureTheory
open scoped Pointwise
namespace MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Sébastien Gouëzel
-/
-- Adapted from Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean with the lower benchmark import.
theorem addHaar_preimage_linearMap {f : E →ₗ[ℝ] E} (hf : LinearMap.det f ≠ 0) (s : Set E) :
    volume (f ⁻¹' s) = ENNReal.ofReal |(LinearMap.det f)⁻¹| * volume s :=
  calc
    volume (f ⁻¹' s) = Measure.map f volume s :=
      ((f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.map_apply
          s).symm
    _ = ENNReal.ofReal |(LinearMap.det f)⁻¹| * volume s := by
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hf]; rfl
theorem map_addHaar_smul {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun x : E => r • x) volume = ENNReal.ofReal (abs (r ^ finrank ℝ E)⁻¹) • volume := by
  let f : E →ₗ[ℝ] E := r • (1 : E →ₗ[ℝ] E)
  change Measure.map f volume = _
  have hf : LinearMap.det f ≠ 0 := by
    simp only [f, mul_one, LinearMap.det_smul, Ne, map_one]
    exact pow_ne_zero _ hr
  simp only [f, Real.map_linearMap_volume_pi_eq_smul_volume_pi hf, mul_one, LinearMap.det_smul, map_one]
theorem addHaar_preimage_smul {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    volume ((r • ·) ⁻¹' s) = ENNReal.ofReal (abs (r ^ finrank ℝ E)⁻¹) * volume s :=
  calc
    volume ((r • ·) ⁻¹' s) = Measure.map (fun x : E => r • x) volume s :=
      ((Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv.map_apply s).symm
    _ = ENNReal.ofReal (abs (r ^ finrank ℝ E)⁻¹) * volume s := by
      rw [map_addHaar_smul (ι := ι) hr, smul_apply, smul_eq_mul]

/-- Rescaling a set by a factor `r` multiplies its measure by `abs (r ^ dim)`. -/
@[simp]
theorem addHaar_smul (r : ℝ) (s : Set E) :
    volume (r • s) = ENNReal.ofReal (abs (r ^ finrank ℝ E)) * volume s := by
  rcases ne_or_eq r 0 with (h | rfl)
  · rw [← preimage_smul_inv₀ h, addHaar_preimage_smul (inv_ne_zero h), inv_pow, inv_inv]
  rcases eq_empty_or_nonempty s with (rfl | hs)
  · simp only [measure_empty, mul_zero, smul_set_empty]
  rw [zero_smul_set hs, ← singleton_zero]
  by_cases h : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 h
    simp only [h, one_mul, ENNReal.ofReal_one, abs_one, Subsingleton.eq_univ_of_nonempty hs,
      pow_zero, Subsingleton.eq_univ_of_nonempty (singleton_nonempty (0 : E))]
  · have : Nontrivial E := nontrivial_of_finrank_pos (bot_lt_iff_ne_bot.2 h)
    simp only [h, zero_mul, ENNReal.ofReal_zero, abs_zero, Ne, not_false_iff,
      zero_pow, measure_singleton]

theorem addHaar_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (s : Set E) :
    volume (r • s) = ENNReal.ofReal (r ^ finrank ℝ E) * volume s := by
  rw [addHaar_smul, abs_pow, abs_of_nonneg hr]
end MeasureTheory.Measure
