import ProximityPrize.SubmissionLower.Sheet7039W8
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path8 : List Stage := [
  ⟨⟨136, 185, 59, 59, 27, 43, 131⟩, 8, 3, false⟩,
  ⟨⟨129, 175, 56, 56, 25, 34, 139⟩, 11, 4, false⟩,
  ⟨⟨122, 166, 53, 53, 24, 27, 139⟩, 13, 5, false⟩,
  ⟨⟨119, 162, 51, 51, 24, 22, 137⟩, 15, 6, false⟩,
  ⟨⟨120, 163, 51, 51, 23, 20, 146⟩, 18, 8, false⟩,
  ⟨⟨117, 160, 49, 49, 19, 15, 143⟩, 19, 9, true⟩,
  ⟨⟨110, 150, 45, 45, 18, 14, 149⟩, 18, 10, true⟩,
  ⟨⟨106, 144, 44, 44, 19, 12, 142⟩, 19, 38, true⟩]

theorem cells8 : sizeOK cell8 ∧ cell8.ones 4 = cell8.ones 5 ∧ common (xPlan cell8) ∧
    cell8.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay8 : listOK cell8 .plain cell8.skI.A path8 ∧ checks (xPlan cell8) .plain ∧
    payTotal cell8 .plain path8 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path8
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
