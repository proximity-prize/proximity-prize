import ProximityPrize.SubmissionLower.Plan7039W16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule16_ok : feasible cell16 .plain 50000000000 := by
  refine feasible_of_decoupled path16 ep0_16 tree16 ?_ pay16.1 pay16.2
  intro s hs
  simp only [path16, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof16stage0, by decide +kernel⟩
  · exact ⟨proof16stage1, by decide +kernel⟩
  · exact ⟨proof16stage2, by decide +kernel⟩
  · exact ⟨proof16stage3, by decide +kernel⟩
  · exact ⟨proof16stage4, by decide +kernel⟩
  · exact ⟨proof16stage5, by decide +kernel⟩
  · exact ⟨proof16stage6, by decide +kernel⟩
  · exact ⟨proof16stage7, by decide +kernel⟩
  · exact ⟨proof16stage8, by decide +kernel⟩
  · exact ⟨proof16stage9, by decide +kernel⟩
end Koala7039
