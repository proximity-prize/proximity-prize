import ProximityPrize.SubmissionLower.Sheet7039W6
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path6 : List Stage := [
  ⟨⟨150, 204, 65, 65, 30, 37, 149⟩, 15, 6, false⟩,
  ⟨⟨137, 187, 59, 59, 27, 24, 174⟩, 21, 9, false⟩,
  ⟨⟨137, 186, 59, 59, 29, 19, 199⟩, 29, 39, true⟩]

theorem cells6 : sizeOK cell6 ∧ cell6.ones 4 = cell6.ones 5 ∧ common (xPlan cell6) ∧
    cell6.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_6 : BoxLeaf := ⟨0, 264, 85, 40, 85, 48476⟩
def tree6 : BoxTree :=
  .splitD 132
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 263, 83, 39, 83, 48476⟩) (.leaf ⟨0, 197, 83, 39, 83, 48476⟩))
      (.splitD 66 (.leaf ⟨0, 263, 41, 20, 41, 48476⟩) (.leaf ⟨0, 197, 41, 20, 41, 48476⟩)))
    (.splitW 43
      (.splitD 198 (.leaf ⟨0, 131, 83, 39, 83, 48476⟩) (.leaf ⟨0, 264, 85, 40, 85, 48476⟩))
      (.splitD 198
        (.splitW 64 (.leaf ⟨1, 131, 41, 20, 41, 48476⟩) (.leaf ⟨1, 131, 20, 10, 20, 48476⟩))
        (.splitW 64
          (.leaf ⟨1, 65, 41, 20, 41, 48476⟩)
          (.splitD 231
            (.leaf ⟨2, 65, 20, 10, 20, 48476⟩)
            (.splitW 75 (.leaf ⟨2, 32, 20, 10, 20, 48476⟩) (.leaf ⟨3, 32, 9, 4, 9, 48476⟩))))))

theorem pay6 : listOK cell6 .plain cell6.skI.A path6 ∧
    decoupledChecks cell6 .plain path6 50000000000 ep0_6 tree6 := by
  refine ⟨?_, ?_⟩
  · unfold path6
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
