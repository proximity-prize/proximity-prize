import ProximityPrize.SubmissionLower.MiddleDimensions7045W113
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W113 : List Stage := [
    ⟨⟨146, 199, 63, 63, 29, 46, 183⟩, 9, 4, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 37, 183⟩, 14, 6, false⟩,
    ⟨⟨139, 189, 59, 59, 28, 26, 183⟩, 18, 7, false⟩,
    ⟨⟨139, 189, 60, 60, 28, 23, 183⟩, 21, 8, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 197⟩, 21, 9, false⟩,
    ⟨⟨138, 188, 59, 59, 25, 19, 195⟩, 25, 10, true⟩,
    ⟨⟨133, 182, 56, 56, 24, 19, 217⟩, 24, 21, true⟩,
    ⟨⟨117, 159, 50, 50, 23, 9, 209⟩, 28, 30, true⟩]

private theorem path7045W113_ready : ∀ s ∈ path7045W113, ready7045 win704613 s := by
  intro s hs
  simp only [path7045W113, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w113_7045_stage0, by decide +kernel⟩
  · exact ⟨w113_7045_stage1, by decide +kernel⟩
  · exact ⟨w113_7045_stage2, by decide +kernel⟩
  · exact ⟨w113_7045_stage3, by decide +kernel⟩
  · exact ⟨w113_7045_stage4, by decide +kernel⟩
  · exact ⟨w113_7045_stage5, by decide +kernel⟩
  · exact ⟨w113_7045_stage6, by decide +kernel⟩
  · exact ⟨w113_7045_stage7, by decide +kernel⟩

theorem w113_7045_plain : feasible7045 win704613 .plain 50000000000 := by
  refine ⟨path7045W113, path7045W113_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W113
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w113_7045_plain

theorem w113_7045_sizes : sizeOK7045 win704613 ∧ win704613.ones 4 = win704613.ones 5 ∧
    common (xPlan win704613) ∧ win704613.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
