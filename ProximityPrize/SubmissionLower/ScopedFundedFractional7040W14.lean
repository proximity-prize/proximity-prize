import ProximityPrize.SubmissionLower.FractionalDimensions7040W14
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages14 : List Stage := [
    ⟨⟨149, 202, 65, 65, 30, 60, 121⟩, 4, 2, false⟩,
    ⟨⟨137, 187, 58, 58, 27, 39, 119⟩, 8, 3, false⟩,
    ⟨⟨133, 181, 57, 57, 26, 29, 119⟩, 12, 4, false⟩,
    ⟨⟨123, 168, 53, 53, 25, 23, 119⟩, 14, 5, false⟩,
    ⟨⟨118, 161, 51, 51, 25, 19, 119⟩, 16, 6, false⟩,
    ⟨⟨105, 143, 45, 45, 20, 16, 118⟩, 15, 8, false⟩,
    ⟨⟨114, 156, 47, 47, 17, 14, 121⟩, 17, 8, true⟩,
    ⟨⟨103, 141, 42, 42, 15, 12, 116⟩, 15, 9, true⟩,
    ⟨⟨93, 127, 37, 37, 13, 11, 119⟩, 13, 10, true⟩,
    ⟨⟨86, 117, 35, 35, 14, 10, 120⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 121⟩, 11, 31, true⟩]

private theorem scopedStages14_ready : ∀ s ∈ scopedStages14, scopedReady win704014 s := by
  intro s hs
  simp only [scopedStages14, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w14_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage9, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage10, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w14_stage11, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages14_pay0 : scopedFeasible win704014 .plain 50000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay0

theorem scopedStages14_pay1 : scopedFeasible win704014 .small 22000000000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay1

theorem scopedStages14_pay2 : scopedFeasible win704014 .wide 28100000000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay2

theorem scopedStages14_pay3 : scopedFeasible win704014 .large 30900000000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay3

theorem scopedStages14_pay4 : scopedFeasible win704014 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay4

theorem scopedStages14_pay5 : scopedFeasible win704014 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay5

theorem scopedStages14_pay6 : scopedFeasible win704014 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨scopedStages14, scopedStages14_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages14
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages14_pay6

theorem w14_sizes : sizeOK win704014 ∧ win704014.ones 4 = win704014.ones 5 ∧
    common (xPlan win704014) ∧ win704014.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
