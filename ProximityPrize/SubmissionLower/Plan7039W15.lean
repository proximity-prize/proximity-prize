import ProximityPrize.SubmissionLower.Sheet7039W15
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path15 : List Stage := [
  ⟨⟨146, 199, 64, 64, 29, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨132, 180, 58, 58, 27, 39, 119⟩, 8, 3, false⟩,
  ⟨⟨130, 177, 56, 56, 26, 29, 119⟩, 12, 4, false⟩,
  ⟨⟨126, 172, 54, 54, 25, 23, 119⟩, 15, 5, false⟩,
  ⟨⟨116, 158, 50, 50, 23, 19, 119⟩, 16, 6, false⟩,
  ⟨⟨108, 147, 45, 45, 20, 16, 118⟩, 16, 7, false⟩,
  ⟨⟨110, 150, 46, 46, 17, 14, 119⟩, 17, 8, true⟩,
  ⟨⟨98, 134, 40, 40, 14, 12, 116⟩, 14, 9, true⟩,
  ⟨⟨90, 123, 36, 36, 12, 11, 119⟩, 12, 10, true⟩,
  ⟨⟨84, 115, 34, 34, 14, 10, 119⟩, 14, 30, true⟩]

theorem cells15 : sizeOK cell15 ∧ cell15.ones 4 = cell15.ones 5 ∧ common (xPlan cell15) ∧
    cell15.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay15 : listOK cell15 .plain cell15.skI.A path15 ∧ checks (xPlan cell15) .plain ∧
    payTotal cell15 .plain path15 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
