import ProximityPrize.SubmissionLower.Plan7039W18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule18_ok : feasible cell18 .plain 50000000000 := by
  refine feasible_of_decoupled path18 ep0_18 tree18 ?_ pay18.1 pay18.2
  intro s hs
  simp only [path18, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof18stage0, by decide +kernel⟩
  · exact ⟨proof18stage1, by decide +kernel⟩
  · exact ⟨proof18stage2, by decide +kernel⟩
  · exact ⟨proof18stage3, by decide +kernel⟩
  · exact ⟨proof18stage4, by decide +kernel⟩
  · exact ⟨proof18stage5, by decide +kernel⟩
  · exact ⟨proof18stage6, by decide +kernel⟩
  · exact ⟨proof18stage7, by decide +kernel⟩
  · exact ⟨proof18stage8, by decide +kernel⟩
  · exact ⟨proof18stage9, by decide +kernel⟩
  · exact ⟨proof18stage10, by decide +kernel⟩
end Koala7039
