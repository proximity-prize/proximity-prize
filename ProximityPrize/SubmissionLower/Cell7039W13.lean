import ProximityPrize.SubmissionLower.Plan7039W13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule13_ok : feasible cell13 .plain 50000000000 := by
  refine ⟨path13, ?_, pay13⟩
  intro s hs
  simp only [path13, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof13stage0, by decide +kernel⟩
  · exact ⟨proof13stage1, by decide +kernel⟩
  · exact ⟨proof13stage2, by decide +kernel⟩
  · exact ⟨proof13stage3, by decide +kernel⟩
  · exact ⟨proof13stage4, by decide +kernel⟩
  · exact ⟨proof13stage5, by decide +kernel⟩
  · exact ⟨proof13stage6, by decide +kernel⟩
  · exact ⟨proof13stage7, by decide +kernel⟩
  · exact ⟨proof13stage8, by decide +kernel⟩
  · exact ⟨proof13stage9, by decide +kernel⟩
end Koala7039
