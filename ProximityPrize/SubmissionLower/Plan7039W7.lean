import ProximityPrize.SubmissionLower.Sheet7039W7
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path7 : List Stage := [
  ⟨⟨146, 199, 64, 64, 30, 64, 129⟩, 4, 2, false⟩,
  ⟨⟨142, 193, 62, 62, 28, 45, 137⟩, 9, 3, false⟩,
  ⟨⟨138, 188, 59, 59, 27, 37, 151⟩, 13, 4, false⟩,
  ⟨⟨127, 173, 55, 55, 26, 29, 149⟩, 14, 5, false⟩,
  ⟨⟨124, 169, 53, 53, 24, 24, 149⟩, 16, 6, false⟩,
  ⟨⟨124, 169, 53, 53, 25, 21, 153⟩, 19, 8, false⟩,
  ⟨⟨120, 164, 51, 51, 21, 17, 161⟩, 21, 9, true⟩,
  ⟨⟨114, 156, 48, 48, 20, 15, 159⟩, 20, 10, true⟩,
  ⟨⟨110, 150, 46, 46, 20, 14, 164⟩, 20, 33, true⟩]

theorem cells7 : sizeOK cell7 ∧ cell7.ones 4 = cell7.ones 5 ∧ common (xPlan cell7) ∧
    cell7.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay7 : listOK cell7 .plain cell7.skI.A path7 ∧ checks (xPlan cell7) .plain ∧
    payTotal cell7 .plain path7 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path7
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
