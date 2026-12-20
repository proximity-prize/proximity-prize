import ProximityPrize.SubmissionLower.Sheet7039W16
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path16 : List Stage := [
  ⟨⟨146, 199, 64, 64, 29, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨133, 181, 57, 57, 26, 39, 119⟩, 8, 3, false⟩,
  ⟨⟨130, 177, 56, 56, 26, 29, 119⟩, 12, 4, false⟩,
  ⟨⟨121, 164, 52, 52, 24, 23, 119⟩, 14, 5, false⟩,
  ⟨⟨116, 158, 50, 50, 22, 19, 119⟩, 16, 6, false⟩,
  ⟨⟨107, 146, 45, 45, 20, 16, 118⟩, 16, 7, false⟩,
  ⟨⟨109, 149, 45, 45, 16, 14, 119⟩, 16, 8, true⟩,
  ⟨⟨95, 130, 39, 39, 14, 12, 116⟩, 14, 9, true⟩,
  ⟨⟨87, 119, 35, 35, 12, 11, 119⟩, 12, 10, true⟩,
  ⟨⟨83, 113, 34, 34, 14, 10, 119⟩, 14, 30, true⟩]

theorem cells16 : sizeOK cell16 ∧ cell16.ones 4 = cell16.ones 5 ∧ common (xPlan cell16) ∧
    cell16.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay16 : listOK cell16 .plain cell16.skI.A path16 ∧ checks (xPlan cell16) .plain ∧
    payTotal cell16 .plain path16 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
