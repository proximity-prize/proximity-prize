import ProximityPrize.SubmissionLower.FractionalDimensions7040W11
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages11 : List Stage := [
    ⟨⟨135, 184, 60, 60, 29, 41, 125⟩, 8, 3, false⟩,
    ⟨⟨128, 175, 54, 54, 26, 31, 127⟩, 11, 4, false⟩,
    ⟨⟨125, 170, 53, 53, 25, 24, 124⟩, 14, 5, false⟩,
    ⟨⟨123, 168, 53, 53, 25, 20, 125⟩, 17, 6, false⟩,
    ⟨⟨111, 151, 47, 47, 22, 17, 125⟩, 16, 8, false⟩,
    ⟨⟨118, 161, 49, 49, 18, 15, 129⟩, 18, 8, true⟩,
    ⟨⟨109, 149, 45, 45, 16, 13, 125⟩, 16, 9, true⟩,
    ⟨⟨99, 135, 41, 41, 15, 12, 127⟩, 15, 10, true⟩,
    ⟨⟨92, 126, 38, 38, 15, 10, 120⟩, 15, 18, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 113⟩, 14, 24, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 124⟩, 12, 28, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 3, 115⟩, 13, 30, true⟩,
    ⟨⟨63, 86, 26, 26, 11, 3, 122⟩, 13, 33, true⟩]

private theorem scopedStages11_ready : ∀ s ∈ scopedStages11, scopedReady win704011 s := by
  intro s hs
  simp only [scopedStages11, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w11_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage9, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage10, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage11, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w11_stage12, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages11_pay0 : scopedFeasible win704011 .plain 50000000000 := by
  refine ⟨scopedStages11, scopedStages11_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages11
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages11_pay0

theorem scopedStages11_pay1 : scopedFeasible win704011 .small 31200000000000000 := by
  refine ⟨scopedStages11, scopedStages11_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages11
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages11_pay1

theorem scopedStages11_pay2 : scopedFeasible win704011 .six 41000000000000000 := by
  refine ⟨scopedStages11, scopedStages11_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages11
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages11_pay2

theorem scopedStages11_pay3 : scopedFeasible win704011 (.custom 7 2 3) 39800000000000000 := by
  refine ⟨scopedStages11, scopedStages11_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages11
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages11_pay3

theorem scopedStages11_pay4 : scopedFeasible win704011 (.custom 8 2 3) 44500000000000000 := by
  refine ⟨scopedStages11, scopedStages11_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages11
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages11_pay4

theorem scopedStages11_pay5 : scopedFeasible win704011 (.custom 9 2 3) 49600000000000000 := by
  refine ⟨scopedStages11, scopedStages11_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages11
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages11_pay5

theorem w11_sizes : sizeOK win704011 ∧ win704011.ones 4 = win704011.ones 5 ∧
    common (xPlan win704011) ∧ win704011.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
