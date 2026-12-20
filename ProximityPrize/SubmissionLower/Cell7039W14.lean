import ProximityPrize.SubmissionLower.Plan7039W14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule14_ok : feasible cell14 .plain 50000000000 := by
  refine ⟨path14, ?_, pay14⟩
  intro s hs
  simp only [path14, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof14stage0, by decide +kernel⟩
  · exact ⟨proof14stage1, by decide +kernel⟩
  · exact ⟨proof14stage2, by decide +kernel⟩
  · exact ⟨proof14stage3, by decide +kernel⟩
  · exact ⟨proof14stage4, by decide +kernel⟩
  · exact ⟨proof14stage5, by decide +kernel⟩
  · exact ⟨proof14stage6, by decide +kernel⟩
  · exact ⟨proof14stage7, by decide +kernel⟩
  · exact ⟨proof14stage8, by decide +kernel⟩
  · exact ⟨proof14stage9, by decide +kernel⟩
end Koala7039
