import ProximityPrize.SubmissionLower.Plan7039W11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule11_ok : feasible cell11 .plain 50000000000 := by
  refine ⟨path11, ?_, pay11⟩
  intro s hs
  simp only [path11, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof11stage0, by decide +kernel⟩
  · exact ⟨proof11stage1, by decide +kernel⟩
  · exact ⟨proof11stage2, by decide +kernel⟩
  · exact ⟨proof11stage3, by decide +kernel⟩
  · exact ⟨proof11stage4, by decide +kernel⟩
  · exact ⟨proof11stage5, by decide +kernel⟩
  · exact ⟨proof11stage6, by decide +kernel⟩
  · exact ⟨proof11stage7, by decide +kernel⟩
  · exact ⟨proof11stage8, by decide +kernel⟩
end Koala7039
