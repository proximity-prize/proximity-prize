import ProximityPrize.SubmissionLower.Interior74
import ProximityPrize.SubmissionLower.NullAffine74
import ProximityPrize.SubmissionLower.Scale70
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
-- Adapted from Mathlib/Analysis/Convex/Measure.lean with the lower benchmark import.
open MeasureTheory MeasureTheory.Measure Set Metric Filter Bornology

open Module (finrank)

open scoped Topology NNReal ENNReal
open scoped Pointwise
local notation "E" => (Fin 4 → ℝ)
variable {s : Set E}
namespace Convex
private theorem shift74 (x : E) (s : Set E) : volume ((fun z => x + z) '' s) = volume s := by
  have he : (fun z => x + z) '' s = (fun z => -x + z) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · exact fun hz => ⟨-x + z, hz, by simp⟩
  rw [he]
  exact measure_preimage_add volume (-x) s


/-- Haar measure of the frontier of a convex set is zero. -/
theorem addHaar_frontier (hs : Convex ℝ s) : volume (frontier s) = 0 := by
  /- If `s` is included in a hyperplane, then `frontier s ⊆ closure s` is included in the same
    hyperplane, hence it has measure zero. -/
  rcases ne_or_eq (affineSpan ℝ s) ⊤ with hspan | hspan
  · refine measure_mono_null ?_ (addHaar_affineSubspace _ _ hspan)
    exact frontier_subset_closure.trans
      (closure_minimal (subset_affineSpan _ _) (affineSpan ℝ s).isClosed_of_finiteDimensional)
  rw [← hs.interior_nonempty_iff_affineSpan_eq_top] at hspan
  rcases hspan with ⟨x, hx⟩
  /- Without loss of generality, `s` is bounded. Indeed, `∂s ⊆ ⋃ n, ∂(s ∩ ball x (n + 1))`, hence it
    suffices to prove that `∀ n, volume (s ∩ ball x (n + 1)) = 0`; the latter set is bounded.
    -/
  suffices H : ∀ t : Set E, Convex ℝ t → x ∈ interior t → IsBounded t → volume (frontier t) = 0 by
    let B : ℕ → Set E := fun n => ball x (n + 1)
    have : volume (⋃ n : ℕ, frontier (s ∩ B n)) = 0 := by
      refine measure_iUnion_null fun n =>
        H _ (hs.inter (convex_ball _ _)) ?_ (isBounded_ball.subset inter_subset_right)
      rw [interior_inter, isOpen_ball.interior_eq]
      exact ⟨hx, mem_ball_self (add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one)⟩
    refine measure_mono_null (fun y hy => ?_) this; clear this
    obtain ⟨N, hN0⟩ := exists_nat_gt (@dist E pseudoMetricSpacePi.toDist y x)
    refine mem_iUnion.2 ⟨N, ?_⟩
    have hN : y ∈ B N := mem_ball.mpr (hN0.trans (lt_add_of_pos_right _ zero_lt_one))
    suffices y ∈ frontier (s ∩ B N) ∩ B N from this.1
    rw [frontier_inter_open_inter isOpen_ball]
    exact ⟨hy, hN⟩
  intro s hs hx hb
  /- Since `s` is bounded, we have `volume (interior s) ≠ ∞`, hence it suffices to prove
    `volume (closure s) ≤ volume (interior s)`. -/
  replace hb : volume (interior s) ≠ ∞ := (hb.subset interior_subset).measure_lt_top.ne
  suffices volume (closure s) ≤ volume (interior s) by
    rwa [frontier, measure_sdiff interior_subset_closure isOpen_interior.nullMeasurableSet hb,
      tsub_eq_zero_iff_le]
  /- Due to `Convex.closure_subset_image_homothety_interior_of_one_lt`, for any `r > 1` we have
    `closure s ⊆ homothety x r '' interior s`, hence `volume (closure s) ≤ r ^ d * volume (interior s)`,
    where `d = finrank ℝ E`. -/
  set d : ℕ := Module.finrank ℝ E
  have : ∀ r : ℝ≥0, 1 < r → volume (closure s) ≤ ↑(r ^ d) * volume (interior s) := fun r hr ↦ by
    refine (measure_mono <|
      hs.closure_subset_image_homothety_interior_of_one_lt hx r hr).trans_eq ?_
    have he : AffineMap.homothety x (r : ℝ) '' interior s =
        (fun z => x + z) '' ((r : ℝ) • ((fun z => -x + z) '' interior s)) := by
      rw [← Set.image_smul, Set.image_image, Set.image_image]
      congr 1
      funext y
      simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [he, shift74, addHaar_smul_of_nonneg r.coe_nonneg, shift74,
      ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  have : ∀ᶠ (r : ℝ≥0) in 𝓝[>] 1, volume (closure s) ≤ ↑(r ^ d) * volume (interior s) :=
    mem_of_superset self_mem_nhdsWithin this
  -- Taking the limit as `r → 1`, we get `volume (closure s) ≤ volume (interior s)`.
  refine ge_of_tendsto ?_ this
  refine (((ENNReal.continuous_mul_const hb).comp
    (ENNReal.continuous_coe.comp (continuous_pow d))).tendsto' _ _ ?_).mono_left nhdsWithin_le_nhds
  simp
end Convex
