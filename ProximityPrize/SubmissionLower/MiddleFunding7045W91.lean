import ProximityPrize.SubmissionLower.MiddleDimensions7045W91
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W91 : List Stage := [
    ⟨⟨160, 218, 69, 69, 32, 43, 219⟩, 16, 7, false⟩,
    ⟨⟨170, 231, 74, 74, 37, 27, 219⟩, 37, 31, true⟩,
    ⟨⟨148, 202, 64, 64, 32, 16, 237⟩, 32, 31, true⟩]

private theorem path7045W91_ready : ∀ s ∈ path7045W91, ready7045 win704591 s := by
  intro s hs
  simp only [path7045W91, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨w91_7045_stage0, by decide +kernel⟩
  · exact ⟨w91_7045_stage1, by decide +kernel⟩
  · exact ⟨w91_7045_stage2, by decide +kernel⟩

theorem w91_7045_plain : feasible7045 win704591 .plain 50000000000 := by
  refine ⟨path7045W91, path7045W91_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W91
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w91_7045_plain

theorem w91_7045_sizes : sizeOK7045 win704591 ∧ win704591.ones 4 = win704591.ones 5 ∧
    common (xPlan win704591) ∧ win704591.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
