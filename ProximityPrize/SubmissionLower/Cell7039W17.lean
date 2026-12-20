import ProximityPrize.SubmissionLower.Plan7039W17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule17_ok : feasible cell17 .plain 50000000000 := by
  refine feasible_of_decoupled path17 ep0_17 tree17 ?_ pay17.1 pay17.2
  intro s hs
  simp only [path17, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof17stage0, by decide +kernel⟩
  · exact ⟨proof17stage1, by decide +kernel⟩
  · exact ⟨proof17stage2, by decide +kernel⟩
  · exact ⟨proof17stage3, by decide +kernel⟩
  · exact ⟨proof17stage4, by decide +kernel⟩
  · exact ⟨proof17stage5, by decide +kernel⟩
  · exact ⟨proof17stage6, by decide +kernel⟩
  · exact ⟨proof17stage7, by decide +kernel⟩
  · exact ⟨proof17stage8, by decide +kernel⟩
  · exact ⟨proof17stage9, by decide +kernel⟩
  · exact ⟨proof17stage10, by decide +kernel⟩
end Koala7039
