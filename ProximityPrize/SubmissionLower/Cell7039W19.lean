import ProximityPrize.SubmissionLower.Plan7039W19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule19_ok : feasible cell19 .plain 50000000000 := by
  refine feasible_of_decoupled path19 ep0_19 tree19 ?_ pay19.1 pay19.2
  intro s hs
  simp only [path19, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof19stage0, by decide +kernel⟩
  · exact ⟨proof19stage1, by decide +kernel⟩
  · exact ⟨proof19stage2, by decide +kernel⟩
  · exact ⟨proof19stage3, by decide +kernel⟩
  · exact ⟨proof19stage4, by decide +kernel⟩
  · exact ⟨proof19stage5, by decide +kernel⟩
  · exact ⟨proof19stage6, by decide +kernel⟩
  · exact ⟨proof19stage7, by decide +kernel⟩
  · exact ⟨proof19stage8, by decide +kernel⟩
  · exact ⟨proof19stage9, by decide +kernel⟩
end Koala7039
