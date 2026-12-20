import ProximityPrize.SubmissionLower.Sheet7039W3
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path3 : List Stage := [
  ⟨⟨151, 206, 66, 66, 32, 23, 183⟩, 32, 36, true⟩]

theorem cells3 : sizeOK cell3 ∧ cell3.ones 4 = cell3.ones 5 ∧ common (xPlan cell3) ∧
    cell3.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay3 : listOK cell3 .plain cell3.skI.A path3 ∧ checks (xPlan cell3) .plain ∧
    payTotal cell3 .plain path3 + 50000000000 ≤ middleCap7040 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold path3
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
