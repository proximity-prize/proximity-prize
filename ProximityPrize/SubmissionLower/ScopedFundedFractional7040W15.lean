import ProximityPrize.SubmissionLower.FractionalDimensions7040W15
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages15 : List Stage := [
    ⟨⟨150, 204, 65, 65, 32, 59, 119⟩, 4, 2, false⟩,
    ⟨⟨136, 185, 58, 58, 26, 39, 119⟩, 8, 3, false⟩,
    ⟨⟨132, 180, 57, 57, 26, 29, 119⟩, 12, 4, false⟩,
    ⟨⟨128, 174, 55, 55, 26, 23, 119⟩, 15, 5, false⟩,
    ⟨⟨119, 162, 50, 50, 23, 19, 119⟩, 16, 6, false⟩,
    ⟨⟨109, 148, 46, 46, 20, 16, 118⟩, 16, 7, false⟩,
    ⟨⟨115, 157, 47, 47, 17, 14, 119⟩, 17, 8, true⟩,
    ⟨⟨103, 141, 42, 42, 14, 12, 116⟩, 14, 10, true⟩,
    ⟨⟨90, 123, 36, 36, 12, 11, 122⟩, 12, 10, true⟩,
    ⟨⟨85, 116, 35, 34, 14, 10, 119⟩, 14, 17, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 107⟩, 12, 22, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 114⟩, 11, 31, true⟩]

private theorem scopedStages15_ready : ∀ s ∈ scopedStages15, scopedReady win704015 s := by
  intro s hs
  simp only [scopedStages15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w15_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage9, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage10, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w15_stage11, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages15_pay0 : scopedFeasible win704015 .plain 50000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay0

theorem scopedStages15_pay1 : scopedFeasible win704015 .small 22000000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay1

theorem scopedStages15_pay2 : scopedFeasible win704015 .wide 28100000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay2

theorem scopedStages15_pay3 : scopedFeasible win704015 .large 30900000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay3

theorem scopedStages15_pay4 : scopedFeasible win704015 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay4

theorem scopedStages15_pay5 : scopedFeasible win704015 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay5

theorem scopedStages15_pay6 : scopedFeasible win704015 (.custom 6 2 3) 37090000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay6

theorem scopedStages15_pay7 : scopedFeasible win704015 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay7

theorem scopedStages15_pay8 : scopedFeasible win704015 (.custom 10 2 3) 42950000000000000 := by
  refine ⟨scopedStages15, scopedStages15_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages15
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages15_pay8

theorem w15_sizes : sizeOK win704015 ∧ win704015.ones 4 = win704015.ones 5 ∧
    common (xPlan win704015) ∧ win704015.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
