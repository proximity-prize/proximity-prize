import ProximityPrize.SubmissionLower.Plan7039W4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule4_ok : feasible cell4 .plain 50000000000 := by
  refine ⟨path4, ?_, pay4⟩
  intro s hs
  simp only [path4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨proof4stage0, by decide +kernel⟩
  · exact ⟨proof4stage1, by decide +kernel⟩
  · exact ⟨proof4stage2, by decide +kernel⟩
end Koala7039
