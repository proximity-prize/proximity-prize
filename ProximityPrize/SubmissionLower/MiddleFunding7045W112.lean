import ProximityPrize.SubmissionLower.MiddleDimensions7045W112
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W112 : List Stage := [
    ⟨⟨146, 199, 63, 63, 29, 50, 203⟩, 9, 4, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 40, 203⟩, 14, 6, false⟩,
    ⟨⟨140, 190, 60, 60, 27, 29, 205⟩, 18, 7, false⟩,
    ⟨⟨139, 189, 60, 60, 28, 25, 203⟩, 21, 8, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 206⟩, 21, 10, false⟩,
    ⟨⟨134, 183, 57, 57, 24, 18, 208⟩, 24, 21, true⟩,
    ⟨⟨119, 162, 50, 50, 24, 10, 215⟩, 26, 22, true⟩,
    ⟨⟨117, 159, 50, 50, 23, 8, 206⟩, 28, 33, true⟩]

private theorem path7045W112_ready : ∀ s ∈ path7045W112, ready7045 win704612 s := by
  intro s hs
  simp only [path7045W112, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w112_7045_stage0, by decide +kernel⟩
  · exact ⟨w112_7045_stage1, by decide +kernel⟩
  · exact ⟨w112_7045_stage2, by decide +kernel⟩
  · exact ⟨w112_7045_stage3, by decide +kernel⟩
  · exact ⟨w112_7045_stage4, by decide +kernel⟩
  · exact ⟨w112_7045_stage5, by decide +kernel⟩
  · exact ⟨w112_7045_stage6, by decide +kernel⟩
  · exact ⟨w112_7045_stage7, by decide +kernel⟩

theorem w112_7045_plain : feasible7045 win704612 .plain 50000000000 := by
  refine ⟨path7045W112, path7045W112_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W112
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w112_7045_plain

theorem w112_7045_sizes : sizeOK7045 win704612 ∧ win704612.ones 4 = win704612.ones 5 ∧
    common (xPlan win704612) ∧ win704612.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
