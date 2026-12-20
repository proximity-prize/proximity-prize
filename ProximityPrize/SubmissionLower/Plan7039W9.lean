import ProximityPrize.SubmissionLower.Sheet7039W9
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path9 : List Stage := [
  ⟨⟨153, 208, 67, 67, 30, 84, 167⟩, 4, 2, false⟩,
  ⟨⟨147, 200, 63, 63, 29, 56, 169⟩, 9, 4, false⟩,
  ⟨⟨136, 185, 59, 59, 27, 33, 167⟩, 16, 8, false⟩,
  ⟨⟨126, 172, 52, 52, 21, 18, 167⟩, 21, 9, true⟩,
  ⟨⟨119, 162, 49, 49, 20, 16, 167⟩, 20, 10, true⟩,
  ⟨⟨114, 156, 47, 47, 19, 15, 169⟩, 19, 43, true⟩]

theorem cells9 : sizeOK cell9 ∧ cell9.ones 4 = cell9.ones 5 ∧ common (xPlan cell9) ∧
    cell9.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_9 : BoxLeaf := ⟨0, 275, 89, 41, 89, 81214⟩
def tree9 : BoxTree :=
  .splitD 130
    (.splitW 43 (.leaf ⟨0, 274, 87, 40, 87, 81214⟩) (.leaf ⟨1, 274, 45, 22, 45, 81214⟩))
    (.splitW 43
      (.leaf ⟨1, 144, 87, 40, 87, 81214⟩)
      (.splitD 195
        (.splitW 64 (.leaf ⟨1, 144, 45, 22, 45, 81214⟩) (.leaf ⟨2, 144, 24, 12, 24, 81214⟩))
        (.splitW 64
          (.leaf ⟨2, 79, 45, 22, 45, 81214⟩)
          (.splitD 227
            (.leaf ⟨2, 79, 24, 12, 24, 81214⟩)
            (.splitW 74 (.leaf ⟨3, 47, 24, 12, 24, 81214⟩) (.leaf ⟨3, 47, 14, 7, 14, 81214⟩))))))

theorem pay9 : listOK cell9 .plain cell9.skI.A path9 ∧
    decoupledChecks cell9 .plain path9 50000000000 ep0_9 tree9 := by
  refine ⟨?_, ?_⟩
  · unfold path9
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
