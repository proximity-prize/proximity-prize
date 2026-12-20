import ProximityPrize.SubmissionLower.Plan7039W6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule6_ok : feasible cell6 .plain 50000000000 := by
  refine ⟨path6, ?_, pay6⟩
  intro s hs
  simp only [path6, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof6stage0, by decide +kernel⟩
  · exact ⟨proof6stage1, by decide +kernel⟩
  · exact ⟨proof6stage2, by decide +kernel⟩
  · exact ⟨proof6stage3, by decide +kernel⟩
  · exact ⟨proof6stage4, by decide +kernel⟩
end Koala7039
