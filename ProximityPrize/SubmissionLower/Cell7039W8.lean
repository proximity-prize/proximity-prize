import ProximityPrize.SubmissionLower.Plan7039W8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule8_ok : feasible cell8 .plain 50000000000 := by
  refine ⟨path8, ?_, pay8⟩
  intro s hs
  simp only [path8, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof8stage0, by decide +kernel⟩
  · exact ⟨proof8stage1, by decide +kernel⟩
  · exact ⟨proof8stage2, by decide +kernel⟩
  · exact ⟨proof8stage3, by decide +kernel⟩
  · exact ⟨proof8stage4, by decide +kernel⟩
  · exact ⟨proof8stage5, by decide +kernel⟩
  · exact ⟨proof8stage6, by decide +kernel⟩
  · exact ⟨proof8stage7, by decide +kernel⟩
end Koala7039
