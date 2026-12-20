import ProximityPrize.SubmissionLower.Sheet7039W6
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path6 : List Stage := [
  ⟨⟨143, 195, 62, 62, 29, 45, 137⟩, 9, 3, false⟩,
  ⟨⟨139, 189, 60, 60, 28, 36, 147⟩, 13, 6, false⟩,
  ⟨⟨129, 176, 55, 55, 25, 22, 160⟩, 20, 9, false⟩,
  ⟨⟨120, 164, 51, 51, 22, 16, 169⟩, 22, 10, true⟩,
  ⟨⟨123, 168, 52, 52, 26, 16, 186⟩, 26, 34, true⟩]

theorem cells6 : sizeOK cell6 ∧ cell6.ones 4 = cell6.ones 5 ∧ common (xPlan cell6) ∧
    cell6.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay6 : listOK cell6 .plain cell6.skI.A path6 ∧ checks (xPlan cell6) .plain ∧
    payTotal cell6 .plain path6 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path6
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel

end Koala7039
