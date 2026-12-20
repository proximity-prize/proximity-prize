import ProximityPrize.SubmissionLower.MiddleDimensions7045W105
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W105 : List Stage := [
    ⟨⟨148, 202, 63, 63, 28, 37, 189⟩, 14, 5, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 36, 218⟩, 17, 7, false⟩,
    ⟨⟨139, 189, 60, 60, 28, 23, 188⟩, 20, 8, false⟩,
    ⟨⟨139, 189, 60, 60, 27, 23, 209⟩, 22, 10, false⟩,
    ⟨⟨138, 188, 59, 59, 25, 19, 218⟩, 25, 21, true⟩,
    ⟨⟨135, 184, 57, 57, 27, 15, 235⟩, 30, 25, true⟩]

private theorem path7045W105_ready : ∀ s ∈ path7045W105, ready7045 win704605 s := by
  intro s hs
  simp only [path7045W105, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w105_7045_stage0, by decide +kernel⟩
  · exact ⟨w105_7045_stage1, by decide +kernel⟩
  · exact ⟨w105_7045_stage2, by decide +kernel⟩
  · exact ⟨w105_7045_stage3, by decide +kernel⟩
  · exact ⟨w105_7045_stage4, by decide +kernel⟩
  · exact ⟨w105_7045_stage5, by decide +kernel⟩

theorem w105_7045_plain : feasible7045 win704605 .plain 50000000000 := by
  refine ⟨path7045W105, path7045W105_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W105
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w105_7045_plain

theorem w105_7045_sizes : sizeOK7045 win704605 ∧ win704605.ones 4 = win704605.ones 5 ∧
    common (xPlan win704605) ∧ win704605.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
