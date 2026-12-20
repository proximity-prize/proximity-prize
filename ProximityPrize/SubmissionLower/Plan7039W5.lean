import ProximityPrize.SubmissionLower.Sheet7039W5
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path5 : List Stage := [
  ⟨⟨148, 201, 64, 64, 30, 47, 143⟩, 10, 3, false⟩,
  ⟨⟨143, 195, 62, 62, 29, 38, 155⟩, 14, 6, false⟩,
  ⟨⟨131, 178, 57, 57, 27, 24, 174⟩, 20, 8, false⟩,
  ⟨⟨132, 180, 56, 56, 25, 19, 179⟩, 25, 29, true⟩]

theorem cells5 : sizeOK cell5 ∧ cell5.ones 4 = cell5.ones 5 ∧ common (xPlan cell5) ∧
    cell5.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay5 : listOK cell5 .plain cell5.skI.A path5 ∧ checks (xPlan cell5) .plain ∧
    payTotal cell5 .plain path5 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path5
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
