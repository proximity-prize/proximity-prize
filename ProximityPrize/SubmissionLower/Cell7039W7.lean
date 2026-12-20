import ProximityPrize.SubmissionLower.Plan7039W7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule7_ok : feasible cell7 .plain 50000000000 := by
  refine ⟨path7, ?_, pay7⟩
  intro s hs
  simp only [path7, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof7stage0, by decide +kernel⟩
  · exact ⟨proof7stage1, by decide +kernel⟩
  · exact ⟨proof7stage2, by decide +kernel⟩
  · exact ⟨proof7stage3, by decide +kernel⟩
  · exact ⟨proof7stage4, by decide +kernel⟩
  · exact ⟨proof7stage5, by decide +kernel⟩
  · exact ⟨proof7stage6, by decide +kernel⟩
  · exact ⟨proof7stage7, by decide +kernel⟩
  · exact ⟨proof7stage8, by decide +kernel⟩
end Koala7039
