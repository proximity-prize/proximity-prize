import ProximityPrize.SubmissionLower.Plan7039W3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem schedule3_ok : feasible cell3 .plain 50000000000 := by
  refine feasible_of_classic path3 ?_ pay3.1 pay3.2.1 pay3.2.2
  intro s hs
  simp only [path3, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof3stage0, by decide +kernel⟩
end Koala7039
