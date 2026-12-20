import ProximityPrize.SubmissionLower.MiddleDimensions7045W1
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W1 : List Stage := [
    ⟨⟨167, 227, 74, 74, 37, 19, 254⟩, 37, 25, true⟩]

private theorem path7045W1_ready : ∀ s ∈ path7045W1, ready7045 win704501 s := by
  intro s hs
  simp only [path7045W1, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨w1_7045_stage0, by decide +kernel⟩

theorem w1_7045_plain : feasible7045 win704501 .plain 50000000000 := by
  refine ⟨path7045W1, path7045W1_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W1
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel⟩

#print axioms w1_7045_plain

theorem w1_7045_sizes : sizeOK7045 win704501 ∧ win704501.ones 4 = win704501.ones 5 ∧
    common (xPlan win704501) ∧ win704501.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
