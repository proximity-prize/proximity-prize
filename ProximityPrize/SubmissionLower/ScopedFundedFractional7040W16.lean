import ProximityPrize.SubmissionLower.FractionalDimensions7040W16
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages16 : List Stage := [
    ⟨⟨149, 203, 65, 65, 30, 59, 119⟩, 4, 2, false⟩,
    ⟨⟨134, 183, 58, 58, 27, 39, 119⟩, 8, 3, false⟩,
    ⟨⟨132, 179, 57, 57, 27, 29, 119⟩, 12, 4, false⟩,
    ⟨⟨123, 168, 52, 52, 26, 23, 119⟩, 14, 5, false⟩,
    ⟨⟨118, 161, 50, 50, 23, 19, 119⟩, 16, 6, false⟩,
    ⟨⟨109, 148, 46, 46, 20, 16, 118⟩, 16, 7, false⟩,
    ⟨⟨115, 157, 47, 47, 17, 14, 118⟩, 17, 8, true⟩,
    ⟨⟨98, 134, 40, 40, 14, 12, 116⟩, 14, 9, true⟩,
    ⟨⟨90, 123, 36, 36, 12, 11, 119⟩, 12, 10, true⟩,
    ⟨⟨84, 115, 34, 34, 14, 10, 119⟩, 14, 18, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 5, 113⟩, 11, 23, true⟩,
    ⟨⟨62, 85, 24, 24, 10, 4, 119⟩, 12, 30, true⟩]

private theorem scopedStages16_ready : ∀ s ∈ scopedStages16, scopedReady win704016 s := by
  intro s hs
  simp only [scopedStages16, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w16_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage9, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage10, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w16_stage11, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages16_pay0 : scopedFeasible win704016 .plain 50000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay0

theorem scopedStages16_pay1 : scopedFeasible win704016 .small 22000000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay1

theorem scopedStages16_pay2 : scopedFeasible win704016 .wide 28100000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay2

theorem scopedStages16_pay3 : scopedFeasible win704016 .large 30900000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay3

theorem scopedStages16_pay4 : scopedFeasible win704016 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay4

theorem scopedStages16_pay5 : scopedFeasible win704016 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay5

theorem scopedStages16_pay6 : scopedFeasible win704016 (.custom 6 2 3) 37090000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay6

theorem scopedStages16_pay7 : scopedFeasible win704016 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay7

theorem scopedStages16_pay8 : scopedFeasible win704016 (.custom 10 2 3) 42950000000000000 := by
  refine ⟨scopedStages16, scopedStages16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages16
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages16_pay8

theorem w16_sizes : sizeOK win704016 ∧ win704016.ones 4 = win704016.ones 5 ∧
    common (xPlan win704016) ∧ win704016.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
