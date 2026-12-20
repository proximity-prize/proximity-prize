import ProximityPrize.SubmissionLower.FractionalDimensions7040W9
import ProximityPrize.SubmissionLower.ScopedMount7040

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def scopedStages9 : List Stage := [
    ⟨⟨137, 186, 59, 59, 27, 44, 134⟩, 8, 3, false⟩,
    ⟨⟨129, 176, 55, 55, 25, 33, 135⟩, 11, 4, false⟩,
    ⟨⟨121, 165, 52, 52, 25, 28, 144⟩, 13, 5, false⟩,
    ⟨⟨115, 156, 49, 49, 24, 23, 143⟩, 14, 6, false⟩,
    ⟨⟨112, 153, 46, 46, 21, 21, 153⟩, 15, 7, false⟩,
    ⟨⟨122, 167, 50, 50, 20, 20, 167⟩, 20, 8, true⟩,
    ⟨⟨114, 156, 46, 46, 19, 18, 170⟩, 19, 9, true⟩,
    ⟨⟨104, 142, 43, 43, 17, 15, 159⟩, 17, 10, true⟩,
    ⟨⟨104, 142, 44, 44, 19, 13, 153⟩, 20, 29, true⟩]

private theorem scopedStages9_ready : ∀ s ∈ scopedStages9, scopedReady win704009 s := by
  intro s hs
  simp only [scopedStages9, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w9_stage0, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage1, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage2, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage3, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage4, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage5, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage6, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage7, by decide +kernel⟩, ch_row (by decide +kernel)⟩
  · exact ⟨⟨w9_stage8, by decide +kernel⟩, ch_row (by decide +kernel)⟩

theorem scopedStages9_pay0 : scopedFeasible win704009 .plain 50000000000 := by
  refine ⟨scopedStages9, scopedStages9_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages9
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages9_pay0

theorem scopedStages9_pay1 : scopedFeasible win704009 .four 52500000000000000 := by
  refine ⟨scopedStages9, scopedStages9_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages9
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages9_pay1

theorem scopedStages9_pay2 : scopedFeasible win704009 (.custom 7 2 3) 67700000000000000 := by
  refine ⟨scopedStages9, scopedStages9_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold scopedStages9
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms scopedStages9_pay2

theorem w9_sizes : sizeOK win704009 ∧ win704009.ones 4 = win704009.ones 5 ∧
    common (xPlan win704009) ∧ win704009.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
