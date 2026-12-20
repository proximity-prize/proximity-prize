import ProximityPrize.SubmissionLower.Plan7039W9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule9_ok : feasible cell9 .plain 50000000000 := by
  refine ⟨path9, ?_, pay9⟩
  intro s hs
  simp only [path9, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof9stage0, by decide +kernel⟩
  · exact ⟨proof9stage1, by decide +kernel⟩
  · exact ⟨proof9stage2, by decide +kernel⟩
  · exact ⟨proof9stage3, by decide +kernel⟩
  · exact ⟨proof9stage4, by decide +kernel⟩
  · exact ⟨proof9stage5, by decide +kernel⟩
  · exact ⟨proof9stage6, by decide +kernel⟩
  · exact ⟨proof9stage7, by decide +kernel⟩
  · exact ⟨proof9stage8, by decide +kernel⟩
end Koala7039
