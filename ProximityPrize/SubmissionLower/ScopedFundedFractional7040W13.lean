import ProximityPrize.SubmissionLower.FractionalDimensions7040W13
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages13 : List Stage := [
    ⟨⟨148, 201, 65, 65, 30, 61, 123⟩, 4, 2, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 40, 122⟩, 8, 3, false⟩,
    ⟨⟨133, 181, 57, 56, 25, 30, 123⟩, 12, 4, false⟩,
    ⟨⟨114, 155, 49, 49, 24, 23, 119⟩, 12, 5, false⟩,
    ⟨⟨119, 162, 51, 51, 25, 19, 119⟩, 16, 6, false⟩,
    ⟨⟨109, 149, 47, 47, 21, 16, 118⟩, 16, 8, false⟩,
    ⟨⟨116, 158, 48, 48, 18, 14, 121⟩, 18, 8, true⟩,
    ⟨⟨105, 144, 43, 43, 15, 13, 123⟩, 15, 10, true⟩,
    ⟨⟨94, 128, 38, 38, 13, 11, 122⟩, 13, 10, true⟩,
    ⟨⟨90, 123, 36, 36, 15, 10, 120⟩, 15, 31, true⟩]

private theorem scopedStages13_ready : ∀ s ∈ scopedStages13, scopedReady win704013 s := by
  intro s hs
  simp only [scopedStages13, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w13_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w13_stage9, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages13_pay0 : scopedFeasible win704013 .plain 50000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay0

theorem scopedStages13_pay1 : scopedFeasible win704013 .small 22000000000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay1

theorem scopedStages13_pay2 : scopedFeasible win704013 .wide 28100000000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay2

theorem scopedStages13_pay3 : scopedFeasible win704013 .large 30900000000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay3

theorem scopedStages13_pay4 : scopedFeasible win704013 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay4

theorem scopedStages13_pay5 : scopedFeasible win704013 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay5

theorem scopedStages13_pay6 : scopedFeasible win704013 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨scopedStages13, scopedStages13_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages13
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages13_pay6

theorem w13_sizes : sizeOK win704013 ∧ win704013.ones 4 = win704013.ones 5 ∧
    common (xPlan win704013) ∧ win704013.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
