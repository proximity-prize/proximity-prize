import ProximityPrize.SubmissionLower.MiddleDimensions7045W111
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W111 : List Stage := [
    ⟨⟨146, 199, 63, 63, 30, 37, 187⟩, 14, 6, false⟩,
    ⟨⟨143, 195, 62, 62, 28, 27, 186⟩, 19, 8, false⟩,
    ⟨⟨139, 189, 60, 60, 28, 23, 193⟩, 21, 9, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 216⟩, 21, 10, false⟩,
    ⟨⟨138, 188, 59, 59, 25, 19, 211⟩, 25, 21, true⟩,
    ⟨⟨119, 162, 50, 50, 24, 10, 233⟩, 26, 24, true⟩,
    ⟨⟨117, 159, 50, 50, 23, 8, 223⟩, 28, 27, true⟩]

private theorem path7045W111_ready : ∀ s ∈ path7045W111, ready7045 win704611 s := by
  intro s hs
  simp only [path7045W111, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w111_7045_stage0, by decide +kernel⟩
  · exact ⟨w111_7045_stage1, by decide +kernel⟩
  · exact ⟨w111_7045_stage2, by decide +kernel⟩
  · exact ⟨w111_7045_stage3, by decide +kernel⟩
  · exact ⟨w111_7045_stage4, by decide +kernel⟩
  · exact ⟨w111_7045_stage5, by decide +kernel⟩
  · exact ⟨w111_7045_stage6, by decide +kernel⟩

theorem w111_7045_plain : feasible7045 win704611 .plain 50000000000 := by
  refine ⟨path7045W111, path7045W111_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W111
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w111_7045_plain

theorem w111_7045_sizes : sizeOK7045 win704611 ∧ win704611.ones 4 = win704611.ones 5 ∧
    common (xPlan win704611) ∧ win704611.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
