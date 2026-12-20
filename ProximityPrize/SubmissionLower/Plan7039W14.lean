import ProximityPrize.SubmissionLower.Sheet7039W14
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path14 : List Stage := [
  ⟨⟨146, 199, 64, 64, 30, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨133, 181, 58, 58, 27, 39, 119⟩, 8, 3, false⟩,
  ⟨⟨131, 178, 56, 56, 26, 29, 119⟩, 12, 4, false⟩,
  ⟨⟨122, 166, 52, 52, 24, 23, 119⟩, 14, 5, false⟩,
  ⟨⟨117, 160, 50, 50, 23, 19, 119⟩, 16, 6, false⟩,
  ⟨⟨104, 142, 44, 44, 20, 16, 118⟩, 15, 7, false⟩,
  ⟨⟨114, 156, 47, 47, 17, 14, 119⟩, 17, 8, true⟩,
  ⟨⟨99, 135, 41, 41, 15, 12, 116⟩, 15, 9, true⟩,
  ⟨⟨90, 123, 37, 37, 13, 11, 119⟩, 13, 10, true⟩,
  ⟨⟨84, 115, 35, 35, 14, 10, 120⟩, 14, 31, true⟩]

theorem cells14 : sizeOK cell14 ∧ cell14.ones 4 = cell14.ones 5 ∧ common (xPlan cell14) ∧
    cell14.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay14 : listOK cell14 .plain cell14.skI.A path14 ∧ checks (xPlan cell14) .plain ∧
    payTotal cell14 .plain path14 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
