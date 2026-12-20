import ProximityPrize.SubmissionLower.Sheet7039W9
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path9 : List Stage := [
  ⟨⟨135, 184, 58, 58, 27, 43, 131⟩, 8, 3, false⟩,
  ⟨⟨127, 173, 55, 55, 24, 33, 135⟩, 11, 4, false⟩,
  ⟨⟨121, 165, 51, 51, 23, 27, 139⟩, 13, 5, false⟩,
  ⟨⟨114, 155, 48, 48, 22, 23, 143⟩, 14, 6, false⟩,
  ⟨⟨110, 150, 46, 46, 20, 22, 160⟩, 15, 7, false⟩,
  ⟨⟨119, 162, 50, 50, 20, 19, 159⟩, 20, 8, true⟩,
  ⟨⟨110, 150, 46, 46, 19, 16, 152⟩, 19, 9, true⟩,
  ⟨⟨103, 140, 43, 43, 17, 14, 149⟩, 17, 10, true⟩,
  ⟨⟨103, 141, 43, 43, 20, 13, 153⟩, 20, 28, true⟩]

theorem cells9 : sizeOK cell9 ∧ cell9.ones 4 = cell9.ones 5 ∧ common (xPlan cell9) ∧
    cell9.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay9 : listOK cell9 .plain cell9.skI.A path9 ∧ checks (xPlan cell9) .plain ∧
    payTotal cell9 .plain path9 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path9
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
