import ProximityPrize.SubmissionLower.Plan7039W10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule10_ok : feasible cell10 .plain 50000000000 := by
  refine ⟨path10, ?_, pay10⟩
  intro s hs
  simp only [path10, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof10stage0, by decide +kernel⟩
  · exact ⟨proof10stage1, by decide +kernel⟩
  · exact ⟨proof10stage2, by decide +kernel⟩
  · exact ⟨proof10stage3, by decide +kernel⟩
  · exact ⟨proof10stage4, by decide +kernel⟩
  · exact ⟨proof10stage5, by decide +kernel⟩
  · exact ⟨proof10stage6, by decide +kernel⟩
  · exact ⟨proof10stage7, by decide +kernel⟩
  · exact ⟨proof10stage8, by decide +kernel⟩
end Koala7039
