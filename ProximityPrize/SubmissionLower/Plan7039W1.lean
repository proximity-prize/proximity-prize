import ProximityPrize.SubmissionLower.Sheet7039W1
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path1 : List Stage := [
  ⟨⟨147, 200, 64, 64, 31, 16, 171⟩, 31, 34, true⟩]

theorem cells1 : sizeOK cell1 ∧ cell1.ones 4 = cell1.ones 5 ∧ common (xPlan cell1) ∧
    cell1.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay1 : listOK cell1 .plain cell1.skI.A path1 ∧ checks (xPlan cell1) .plain ∧
    payTotal cell1 .plain path1 + 50000000000 ≤ middleCap7040 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold path1
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
