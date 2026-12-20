import ProximityPrize.SubmissionLower.MiddleDimensions7045W114
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W114 : List Stage := [
    ⟨⟨146, 199, 63, 63, 29, 46, 173⟩, 9, 4, false⟩,
    ⟨⟨140, 190, 60, 60, 28, 35, 179⟩, 13, 5, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 173⟩, 14, 6, false⟩,
    ⟨⟨139, 189, 59, 59, 28, 26, 178⟩, 18, 7, false⟩,
    ⟨⟨139, 189, 60, 60, 28, 23, 178⟩, 21, 8, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 193⟩, 21, 9, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 238⟩, 23, 11, true⟩,
    ⟨⟨127, 173, 53, 53, 22, 17, 212⟩, 22, 19, true⟩,
    ⟨⟨119, 162, 50, 50, 24, 10, 190⟩, 26, 20, true⟩,
    ⟨⟨117, 159, 50, 50, 23, 8, 183⟩, 28, 28, true⟩]

private theorem path7045W114_ready : ∀ s ∈ path7045W114, ready7045 win704614 s := by
  intro s hs
  simp only [path7045W114, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w114_7045_stage0, by decide +kernel⟩
  · exact ⟨w114_7045_stage1, by decide +kernel⟩
  · exact ⟨w114_7045_stage2, by decide +kernel⟩
  · exact ⟨w114_7045_stage3, by decide +kernel⟩
  · exact ⟨w114_7045_stage4, by decide +kernel⟩
  · exact ⟨w114_7045_stage5, by decide +kernel⟩
  · exact ⟨w114_7045_stage6, by decide +kernel⟩
  · exact ⟨w114_7045_stage7, by decide +kernel⟩
  · exact ⟨w114_7045_stage8, by decide +kernel⟩
  · exact ⟨w114_7045_stage9, by decide +kernel⟩

theorem w114_7045_plain : feasible7045 win704614 .plain 50000000000 := by
  refine ⟨path7045W114, path7045W114_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W114
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w114_7045_plain

theorem w114_7045_sizes : sizeOK7045 win704614 ∧ win704614.ones 4 = win704614.ones 5 ∧
    common (xPlan win704614) ∧ win704614.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
