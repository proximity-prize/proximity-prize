import ProximityPrize.SubmissionLower.MiddleDimensions7045W61
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W61 : List Stage := [
    ⟨⟨177, 241, 77, 77, 36, 34, 206⟩, 36, 8, true⟩,
    ⟨⟨170, 231, 74, 74, 37, 27, 231⟩, 37, 28, true⟩,
    ⟨⟨160, 218, 70, 70, 34, 17, 233⟩, 34, 29, true⟩]

private theorem path7045W61_ready : ∀ s ∈ path7045W61, ready7045 win704561 s := by
  intro s hs
  simp only [path7045W61, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨w61_7045_stage0, by decide +kernel⟩
  · exact ⟨w61_7045_stage1, by decide +kernel⟩
  · exact ⟨w61_7045_stage2, by decide +kernel⟩

theorem w61_7045_plain : feasible7045 win704561 .plain 50000000000 := by
  refine ⟨path7045W61, path7045W61_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W61
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w61_7045_plain

theorem w61_7045_sizes : sizeOK7045 win704561 ∧ win704561.ones 4 = win704561.ones 5 ∧
    common (xPlan win704561) ∧ win704561.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
