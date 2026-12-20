import ProximityPrize.SubmissionLower.Plan7039W15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule15_ok : feasible cell15 .plain 50000000000 := by
  refine feasible_of_decoupled path15 ep0_15 tree15 ?_ pay15.1 pay15.2
  intro s hs
  simp only [path15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof15stage0, by decide +kernel⟩
  · exact ⟨proof15stage1, by decide +kernel⟩
  · exact ⟨proof15stage2, by decide +kernel⟩
  · exact ⟨proof15stage3, by decide +kernel⟩
  · exact ⟨proof15stage4, by decide +kernel⟩
  · exact ⟨proof15stage5, by decide +kernel⟩
  · exact ⟨proof15stage6, by decide +kernel⟩
  · exact ⟨proof15stage7, by decide +kernel⟩
  · exact ⟨proof15stage8, by decide +kernel⟩
  · exact ⟨proof15stage9, by decide +kernel⟩
  · exact ⟨proof15stage10, by decide +kernel⟩
end Koala7039
