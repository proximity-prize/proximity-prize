import ProximityPrize.SubmissionLower.Plan7039W12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule12_ok : feasible cell12 .plain 50000000000 := by
  refine ⟨path12, ?_, pay12⟩
  intro s hs
  simp only [path12, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof12stage0, by decide +kernel⟩
  · exact ⟨proof12stage1, by decide +kernel⟩
  · exact ⟨proof12stage2, by decide +kernel⟩
  · exact ⟨proof12stage3, by decide +kernel⟩
  · exact ⟨proof12stage4, by decide +kernel⟩
  · exact ⟨proof12stage5, by decide +kernel⟩
  · exact ⟨proof12stage6, by decide +kernel⟩
  · exact ⟨proof12stage7, by decide +kernel⟩
  · exact ⟨proof12stage8, by decide +kernel⟩
  · exact ⟨proof12stage9, by decide +kernel⟩
end Koala7039
