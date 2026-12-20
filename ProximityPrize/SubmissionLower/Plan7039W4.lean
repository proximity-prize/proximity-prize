import ProximityPrize.SubmissionLower.Sheet7039W4
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path4 : List Stage := [
  ⟨⟨147, 200, 64, 64, 29, 37, 151⟩, 15, 6, false⟩,
  ⟨⟨137, 186, 59, 59, 27, 24, 174⟩, 21, 9, false⟩,
  ⟨⟨136, 185, 59, 59, 29, 19, 199⟩, 29, 39, true⟩]

theorem cells4 : sizeOK cell4 ∧ cell4.ones 4 = cell4.ones 5 ∧ common (xPlan cell4) ∧
    cell4.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay4 : listOK cell4 .plain cell4.skI.A path4 ∧ checks (xPlan cell4) .plain ∧
    payTotal cell4 .plain path4 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path4
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
