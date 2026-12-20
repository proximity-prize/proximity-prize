import ProximityPrize.SubmissionLower.MiddleDimensions7045W62
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W62 : List Stage := [
    ⟨⟨169, 230, 74, 74, 36, 27, 223⟩, 36, 27, true⟩,
    ⟨⟨160, 218, 70, 70, 34, 14, 191⟩, 34, 29, true⟩]

private theorem path7045W62_ready : ∀ s ∈ path7045W62, ready7045 win704562 s := by
  intro s hs
  simp only [path7045W62, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨w62_7045_stage0, by decide +kernel⟩
  · exact ⟨w62_7045_stage1, by decide +kernel⟩

theorem w62_7045_plain : feasible7045 win704562 .plain 50000000000 := by
  refine ⟨path7045W62, path7045W62_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W62
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w62_7045_plain

theorem w62_7045_sizes : sizeOK7045 win704562 ∧ win704562.ones 4 = win704562.ones 5 ∧
    common (xPlan win704562) ∧ win704562.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
