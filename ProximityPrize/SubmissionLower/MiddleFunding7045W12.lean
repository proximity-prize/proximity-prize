import ProximityPrize.SubmissionLower.MiddleDimensions7045W12
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W12 : List Stage := [
    ⟨⟨146, 199, 63, 63, 29, 46, 165⟩, 9, 4, false⟩,
    ⟨⟨140, 190, 60, 60, 28, 35, 176⟩, 13, 5, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 167⟩, 14, 6, false⟩,
    ⟨⟨128, 174, 55, 55, 26, 23, 165⟩, 15, 7, false⟩,
    ⟨⟨137, 187, 58, 58, 26, 26, 213⟩, 21, 8, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 188⟩, 21, 9, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 231⟩, 23, 10, true⟩,
    ⟨⟨134, 183, 55, 55, 22, 22, 247⟩, 22, 11, true⟩,
    ⟨⟨127, 173, 53, 53, 22, 17, 205⟩, 22, 19, true⟩,
    ⟨⟨112, 153, 47, 47, 19, 14, 238⟩, 19, 27, true⟩]

private theorem path7045W12_ready : ∀ s ∈ path7045W12, ready7045 win704512 s := by
  intro s hs
  simp only [path7045W12, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w12_7045_stage0, by decide +kernel⟩
  · exact ⟨w12_7045_stage1, by decide +kernel⟩
  · exact ⟨w12_7045_stage2, by decide +kernel⟩
  · exact ⟨w12_7045_stage3, by decide +kernel⟩
  · exact ⟨w12_7045_stage4, by decide +kernel⟩
  · exact ⟨w12_7045_stage5, by decide +kernel⟩
  · exact ⟨w12_7045_stage6, by decide +kernel⟩
  · exact ⟨w12_7045_stage7, by decide +kernel⟩
  · exact ⟨w12_7045_stage8, by decide +kernel⟩
  · exact ⟨w12_7045_stage9, by decide +kernel⟩

theorem w12_7045_plain : feasible7045 win704512 .plain 50000000000 := by
  refine ⟨path7045W12, path7045W12_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W12
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w12_7045_plain

theorem w12_7045_sizes : sizeOK7045 win704512 ∧ win704512.ones 4 = win704512.ones 5 ∧
    common (xPlan win704512) ∧ win704512.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
