import ProximityPrize.SubmissionLower.Sheet7039W8
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path8 : List Stage := [
  ⟨⟨146, 199, 63, 63, 30, 45, 137⟩, 9, 3, false⟩,
  ⟨⟨141, 192, 61, 61, 28, 36, 147⟩, 13, 6, false⟩,
  ⟨⟨131, 179, 56, 56, 25, 22, 160⟩, 20, 9, false⟩,
  ⟨⟨122, 166, 52, 52, 22, 16, 169⟩, 22, 10, true⟩,
  ⟨⟨125, 170, 53, 53, 26, 16, 184⟩, 26, 34, true⟩]

theorem cells8 : sizeOK cell8 ∧ cell8.ones 4 = cell8.ones 5 ∧ common (xPlan cell8) ∧
    cell8.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay8 : listOK cell8 .plain cell8.skI.A path8 ∧ checks (xPlan cell8) .plain ∧
    payTotal cell8 .plain path8 + 50000000000 ≤ middleCap7040 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold path8
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
