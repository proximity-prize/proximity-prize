import ProximityPrize.SubmissionLower.MiddleDimensions7045W104
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W104 : List Stage := [
    ⟨⟨146, 199, 63, 63, 30, 36, 210⟩, 16, 6, false⟩,
    ⟨⟨143, 195, 62, 62, 28, 27, 193⟩, 19, 8, false⟩,
    ⟨⟨139, 189, 60, 60, 27, 23, 215⟩, 22, 9, false⟩,
    ⟨⟨150, 204, 65, 65, 30, 22, 213⟩, 30, 26, true⟩,
    ⟨⟨135, 184, 58, 58, 26, 13, 214⟩, 31, 28, true⟩,
    ⟨⟨117, 159, 50, 50, 23, 6, 200⟩, 28, 30, true⟩]

private theorem path7045W104_ready : ∀ s ∈ path7045W104, ready7045 win704604 s := by
  intro s hs
  simp only [path7045W104, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w104_7045_stage0, by decide +kernel⟩
  · exact ⟨w104_7045_stage1, by decide +kernel⟩
  · exact ⟨w104_7045_stage2, by decide +kernel⟩
  · exact ⟨w104_7045_stage3, by decide +kernel⟩
  · exact ⟨w104_7045_stage4, by decide +kernel⟩
  · exact ⟨w104_7045_stage5, by decide +kernel⟩

theorem w104_7045_plain : feasible7045 win704604 .plain 50000000000 := by
  refine ⟨path7045W104, path7045W104_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W104
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w104_7045_plain

theorem w104_7045_sizes : sizeOK7045 win704604 ∧ win704604.ones 4 = win704604.ones 5 ∧
    common (xPlan win704604) ∧ win704604.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
