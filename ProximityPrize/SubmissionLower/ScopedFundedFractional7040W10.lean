import ProximityPrize.SubmissionLower.FractionalDimensions7040W10
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages10 : List Stage := [
    ⟨⟨137, 186, 59, 59, 27, 44, 133⟩, 8, 3, false⟩,
    ⟨⟨129, 176, 55, 55, 25, 33, 133⟩, 11, 4, false⟩,
    ⟨⟨121, 165, 52, 52, 25, 28, 140⟩, 13, 5, false⟩,
    ⟨⟨115, 156, 49, 49, 24, 23, 138⟩, 14, 6, false⟩,
    ⟨⟨112, 153, 46, 46, 21, 21, 146⟩, 15, 7, false⟩,
    ⟨⟨122, 167, 50, 50, 20, 20, 160⟩, 20, 8, true⟩,
    ⟨⟨114, 156, 46, 46, 19, 18, 161⟩, 19, 9, true⟩,
    ⟨⟨104, 142, 43, 43, 17, 15, 148⟩, 17, 10, true⟩,
    ⟨⟨104, 142, 44, 44, 19, 13, 144⟩, 20, 29, true⟩]

private theorem scopedStages10_ready : ∀ s ∈ scopedStages10, scopedReady win704010 s := by
  intro s hs
  simp only [scopedStages10, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w10_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w10_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages10_pay0 : scopedFeasible win704010 .plain 50000000000 := by
  refine ⟨scopedStages10, scopedStages10_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages10
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages10_pay0

theorem scopedStages10_pay1 : scopedFeasible win704010 .small 28800000000000000 := by
  refine ⟨scopedStages10, scopedStages10_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages10
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages10_pay1

theorem scopedStages10_pay2 : scopedFeasible win704010 .six 39700000000000000 := by
  refine ⟨scopedStages10, scopedStages10_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages10
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages10_pay2

theorem scopedStages10_pay3 : scopedFeasible win704010 (.custom 8 2 3) 44500000000000000 := by
  refine ⟨scopedStages10, scopedStages10_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages10
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages10_pay3

theorem w10_sizes : sizeOK win704010 ∧ win704010.ones 4 = win704010.ones 5 ∧
    common (xPlan win704010) ∧ win704010.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
