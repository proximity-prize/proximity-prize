import ProximityPrize.SubmissionLower.Plan7039W9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule9_ok : feasible cell9 .plain 50000000000 := by
  refine feasible_of_decoupled path9 ep0_9 tree9 ?_ pay9.1 pay9.2
  intro s hs
  simp only [path9, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof9stage0, by decide +kernel⟩
  · exact ⟨proof9stage1, by decide +kernel⟩
  · exact ⟨proof9stage2, by decide +kernel⟩
  · exact ⟨proof9stage3, by decide +kernel⟩
  · exact ⟨proof9stage4, by decide +kernel⟩
  · exact ⟨proof9stage5, by decide +kernel⟩
end Koala7039
