import ProximityPrize.SubmissionLower.Sheet7039W11
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path11 : List Stage := [
  ⟨⟨133, 181, 58, 58, 27, 41, 125⟩, 8, 3, false⟩,
  ⟨⟨126, 171, 54, 54, 25, 30, 123⟩, 11, 4, false⟩,
  ⟨⟨122, 166, 53, 53, 25, 24, 124⟩, 14, 5, false⟩,
  ⟨⟨123, 167, 52, 52, 24, 20, 125⟩, 17, 6, false⟩,
  ⟨⟨110, 150, 46, 46, 21, 17, 125⟩, 16, 7, false⟩,
  ⟨⟨118, 161, 49, 49, 18, 15, 127⟩, 18, 8, true⟩,
  ⟨⟨105, 143, 43, 43, 16, 13, 125⟩, 16, 9, true⟩,
  ⟨⟨97, 132, 40, 40, 15, 11, 119⟩, 15, 10, true⟩,
  ⟨⟨91, 124, 38, 37, 15, 10, 120⟩, 15, 32, true⟩]

theorem cells11 : sizeOK cell11 ∧ cell11.ones 4 = cell11.ones 5 ∧ common (xPlan cell11) ∧
    cell11.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay11 : listOK cell11 .plain cell11.skI.A path11 ∧ checks (xPlan cell11) .plain ∧
    payTotal cell11 .plain path11 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path11
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
