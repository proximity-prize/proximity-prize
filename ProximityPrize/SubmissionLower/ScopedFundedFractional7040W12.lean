import ProximityPrize.SubmissionLower.FractionalDimensions7040W12
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages12 : List Stage := [
    ⟨⟨149, 203, 65, 65, 29, 61, 123⟩, 4, 2, false⟩,
    ⟨⟨137, 187, 58, 58, 28, 40, 122⟩, 8, 3, false⟩,
    ⟨⟨133, 181, 57, 57, 25, 30, 123⟩, 12, 4, false⟩,
    ⟨⟨120, 163, 51, 51, 25, 24, 123⟩, 13, 5, false⟩,
    ⟨⟨125, 170, 53, 53, 24, 20, 123⟩, 17, 6, false⟩,
    ⟨⟨114, 155, 49, 49, 23, 16, 118⟩, 17, 8, false⟩,
    ⟨⟨119, 162, 50, 50, 19, 14, 121⟩, 19, 8, true⟩,
    ⟨⟨106, 145, 44, 44, 16, 13, 123⟩, 16, 9, true⟩,
    ⟨⟨98, 134, 39, 39, 14, 11, 119⟩, 14, 10, true⟩,
    ⟨⟨90, 123, 37, 37, 15, 10, 120⟩, 15, 32, true⟩]

private theorem scopedStages12_ready : ∀ s ∈ scopedStages12, scopedReady win704012 s := by
  intro s hs
  simp only [scopedStages12, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w12_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w12_stage9, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages12_pay0 : scopedFeasible win704012 .plain 50000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay0

theorem scopedStages12_pay1 : scopedFeasible win704012 .small 22000000000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay1

theorem scopedStages12_pay2 : scopedFeasible win704012 .wide 28100000000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay2

theorem scopedStages12_pay3 : scopedFeasible win704012 .large 30900000000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay3

theorem scopedStages12_pay4 : scopedFeasible win704012 (.custom 8 1 2) 33170000000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay4

theorem scopedStages12_pay5 : scopedFeasible win704012 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay5

theorem scopedStages12_pay6 : scopedFeasible win704012 (.custom 9 2 3) 41060000000000000 := by
  refine ⟨scopedStages12, scopedStages12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages12
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages12_pay6

theorem w12_sizes : sizeOK win704012 ∧ win704012.ones 4 = win704012.ones 5 ∧
    common (xPlan win704012) ∧ win704012.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
