import ProximityPrize.SubmissionLower.MiddleDimensions7045W103
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W103 : List Stage := [
    ⟨⟨146, 199, 63, 63, 30, 36, 212⟩, 16, 7, false⟩,
    ⟨⟨143, 195, 62, 62, 28, 27, 196⟩, 19, 8, false⟩,
    ⟨⟨139, 189, 60, 60, 28, 23, 206⟩, 21, 9, false⟩,
    ⟨⟨150, 204, 65, 65, 30, 22, 216⟩, 30, 26, true⟩,
    ⟨⟨135, 184, 58, 58, 26, 13, 219⟩, 31, 27, true⟩]

private theorem path7045W103_ready : ∀ s ∈ path7045W103, ready7045 win704603 s := by
  intro s hs
  simp only [path7045W103, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨w103_7045_stage0, by decide +kernel⟩
  · exact ⟨w103_7045_stage1, by decide +kernel⟩
  · exact ⟨w103_7045_stage2, by decide +kernel⟩
  · exact ⟨w103_7045_stage3, by decide +kernel⟩
  · exact ⟨w103_7045_stage4, by decide +kernel⟩

theorem w103_7045_plain : feasible7045 win704603 .plain 50000000000 := by
  refine ⟨path7045W103, path7045W103_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W103
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w103_7045_plain

theorem w103_7045_sizes : sizeOK7045 win704603 ∧ win704603.ones 4 = win704603.ones 5 ∧
    common (xPlan win704603) ∧ win704603.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039
