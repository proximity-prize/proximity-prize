import ProximityPrize.SubmissionLower.FractionalDimensions7040W8
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages8 : List Stage := [
    ⟨⟨138, 188, 60, 60, 27, 44, 134⟩, 8, 3, false⟩,
    ⟨⟨131, 178, 56, 56, 26, 34, 139⟩, 11, 4, false⟩,
    ⟨⟨124, 169, 53, 53, 24, 28, 144⟩, 13, 5, false⟩,
    ⟨⟨121, 165, 51, 51, 24, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨121, 165, 52, 52, 24, 20, 145⟩, 18, 8, false⟩,
    ⟨⟨121, 165, 50, 50, 19, 15, 143⟩, 19, 9, true⟩,
    ⟨⟨112, 153, 46, 46, 18, 14, 149⟩, 18, 10, true⟩,
    ⟨⟨106, 145, 45, 45, 19, 12, 142⟩, 19, 23, true⟩,
    ⟨⟨83, 113, 34, 34, 16, 5, 143⟩, 17, 38, true⟩]

private theorem scopedStages8_ready : ∀ s ∈ scopedStages8, scopedReady win704008 s := by
  intro s hs
  simp only [scopedStages8, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w8_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w8_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages8_pay0 : scopedFeasible win704008 .plain 50000000000 := by
  refine ⟨scopedStages8, scopedStages8_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages8
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages8_pay0

theorem scopedStages8_pay1 : scopedFeasible win704008 .four 52500000000000000 := by
  refine ⟨scopedStages8, scopedStages8_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages8
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages8_pay1

theorem scopedStages8_pay2 : scopedFeasible win704008 (.custom 7 2 3) 67700000000000000 := by
  refine ⟨scopedStages8, scopedStages8_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages8
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages8_pay2

theorem w8_sizes : sizeOK win704008 ∧ win704008.ones 4 = win704008.ones 5 ∧
    common (xPlan win704008) ∧ win704008.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
