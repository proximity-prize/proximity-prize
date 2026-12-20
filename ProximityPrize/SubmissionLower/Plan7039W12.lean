import ProximityPrize.SubmissionLower.Sheet7039W12
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path12 : List Stage := [
  ⟨⟨145, 197, 64, 64, 30, 61, 123⟩, 4, 2, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 39, 119⟩, 8, 3, false⟩,
  ⟨⟨130, 177, 56, 56, 26, 30, 123⟩, 12, 4, false⟩,
  ⟨⟨118, 160, 51, 51, 24, 23, 119⟩, 13, 5, false⟩,
  ⟨⟨122, 166, 53, 53, 24, 19, 119⟩, 17, 6, false⟩,
  ⟨⟨113, 154, 48, 48, 22, 16, 118⟩, 17, 7, false⟩,
  ⟨⟨119, 162, 50, 50, 19, 14, 119⟩, 19, 8, true⟩,
  ⟨⟨104, 142, 43, 43, 16, 12, 116⟩, 16, 9, true⟩,
  ⟨⟨95, 130, 38, 38, 14, 11, 119⟩, 14, 10, true⟩,
  ⟨⟨88, 120, 37, 37, 15, 10, 120⟩, 15, 31, true⟩]

theorem cells12 : sizeOK cell12 ∧ cell12.ones 4 = cell12.ones 5 ∧ common (xPlan cell12) ∧
    cell12.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay12 : listOK cell12 .plain cell12.skI.A path12 ∧ checks (xPlan cell12) .plain ∧
    payTotal cell12 .plain path12 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
