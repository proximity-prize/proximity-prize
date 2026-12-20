import ProximityPrize.SubmissionLower.Plan7039W5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule5_ok : feasible cell5 .plain 50000000000 := by
  refine feasible_of_decoupled path5 ep0_5 tree5 ?_ pay5.1 pay5.2
  intro s hs
  simp only [path5, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨proof5stage0, by decide +kernel⟩
  · exact ⟨proof5stage1, by decide +kernel⟩
  · exact ⟨proof5stage2, by decide +kernel⟩
  · exact ⟨proof5stage3, by decide +kernel⟩
end Koala7039
