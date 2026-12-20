import ProximityPrize.SubmissionLower.Sheet7039W10
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path10 : List Stage := [
  ⟨⟨140, 190, 61, 61, 28, 43, 131⟩, 9, 3, false⟩,
  ⟨⟨131, 178, 56, 56, 26, 32, 131⟩, 12, 4, false⟩,
  ⟨⟨123, 167, 53, 53, 24, 25, 129⟩, 14, 5, false⟩,
  ⟨⟨122, 166, 52, 52, 24, 21, 131⟩, 17, 6, false⟩,
  ⟨⟨116, 158, 50, 50, 23, 18, 131⟩, 18, 7, false⟩,
  ⟨⟨121, 165, 51, 51, 19, 15, 127⟩, 19, 8, true⟩,
  ⟨⟨108, 147, 45, 45, 17, 13, 125⟩, 17, 9, true⟩,
  ⟨⟨99, 135, 41, 41, 15, 12, 129⟩, 15, 10, true⟩,
  ⟨⟨93, 127, 39, 39, 16, 11, 131⟩, 16, 33, true⟩]

theorem cells10 : sizeOK cell10 ∧ cell10.ones 4 = cell10.ones 5 ∧ common (xPlan cell10) ∧
    cell10.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay10 : listOK cell10 .plain cell10.skI.A path10 ∧ checks (xPlan cell10) .plain ∧
    payTotal cell10 .plain path10 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path10
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
