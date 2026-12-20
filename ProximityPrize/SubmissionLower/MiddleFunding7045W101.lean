import ProximityPrize.SubmissionLower.MiddleDimensions7045W101
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W101 : List Stage := [
    ⟨⟨146, 199, 63, 63, 30, 37, 214⟩, 14, 6, false⟩,
    ⟨⟨159, 216, 69, 69, 32, 28, 185⟩, 24, 11, false⟩,
    ⟨⟨145, 197, 63, 63, 30, 18, 223⟩, 30, 26, true⟩,
    ⟨⟨138, 188, 59, 59, 28, 15, 227⟩, 28, 30, true⟩]

private theorem path7045W101_ready : ∀ s ∈ path7045W101, ready7045 win704601 s := by
  intro s hs
  simp only [path7045W101, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨w101_7045_stage0, by decide +kernel⟩
  · exact ⟨w101_7045_stage1, by decide +kernel⟩
  · exact ⟨w101_7045_stage2, by decide +kernel⟩
  · exact ⟨w101_7045_stage3, by decide +kernel⟩

theorem w101_7045_plain : feasible7045 win704601 .plain 50000000000 := by
  refine ⟨path7045W101, path7045W101_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W101
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w101_7045_plain

theorem w101_7045_sizes : sizeOK7045 win704601 ∧ win704601.ones 4 = win704601.ones 5 ∧
    common (xPlan win704601) ∧ win704601.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
