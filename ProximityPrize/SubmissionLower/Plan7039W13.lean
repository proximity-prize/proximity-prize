import ProximityPrize.SubmissionLower.Sheet7039W13
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path13 : List Stage := [
  ⟨⟨145, 197, 64, 64, 29, 61, 123⟩, 4, 2, false⟩,
  ⟨⟨133, 181, 58, 58, 27, 39, 119⟩, 8, 3, false⟩,
  ⟨⟨130, 177, 56, 56, 25, 30, 123⟩, 12, 4, false⟩,
  ⟨⟨113, 154, 48, 48, 22, 23, 119⟩, 12, 5, false⟩,
  ⟨⟨118, 161, 50, 50, 23, 19, 119⟩, 16, 6, false⟩,
  ⟨⟨109, 148, 46, 46, 21, 16, 118⟩, 16, 7, false⟩,
  ⟨⟨116, 158, 48, 48, 18, 14, 119⟩, 18, 8, true⟩,
  ⟨⟨103, 141, 42, 42, 15, 12, 116⟩, 15, 9, true⟩,
  ⟨⟨94, 128, 38, 38, 13, 11, 119⟩, 13, 10, true⟩,
  ⟨⟨87, 119, 36, 36, 15, 10, 120⟩, 15, 31, true⟩]

theorem cells13 : sizeOK cell13 ∧ cell13.ones 4 = cell13.ones 5 ∧ common (xPlan cell13) ∧
    cell13.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay13 : listOK cell13 .plain cell13.skI.A path13 ∧ checks (xPlan cell13) .plain ∧
    payTotal cell13 .plain path13 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
