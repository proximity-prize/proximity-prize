import ProximityPrize.SubmissionLower.Sheet7039W7
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path7 : List Stage := [
  ⟨⟨155, 211, 68, 68, 31, 95, 191⟩, 4, 2, false⟩,
  ⟨⟨169, 230, 72, 72, 33, 95, 287⟩, 10, 6, false⟩,
  ⟨⟨149, 203, 63, 63, 28, 46, 310⟩, 22, 7, false⟩,
  ⟨⟨141, 192, 60, 60, 27, 40, 319⟩, 22, 10, false⟩,
  ⟨⟨135, 185, 56, 56, 23, 29, 312⟩, 23, 36, true⟩]

theorem cells7 : sizeOK cell7 ∧ cell7.ones 4 = cell7.ones 5 ∧ common (xPlan cell7) ∧
    cell7.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_7 : BoxLeaf := ⟨1, 290, 94, 44, 94, 19676⟩
def tree7 : BoxTree :=
  .splitD 139
    (.splitW 46
      (.splitD 70 (.leaf ⟨1, 289, 92, 43, 92, 19676⟩) (.leaf ⟨1, 219, 92, 43, 92, 19676⟩))
      (.splitD 70
        (.leaf ⟨2, 289, 47, 23, 47, 19676⟩)
        (.splitW 68 (.leaf ⟨2, 219, 47, 23, 47, 19676⟩) (.leaf ⟨3, 219, 25, 12, 25, 19676⟩))))
    (.splitW 46
      (.splitD 209
        (.leaf ⟨1, 150, 92, 43, 92, 19676⟩)
        (.splitW 24 (.leaf ⟨2, 80, 80, 43, 92, 19676⟩) (.leaf ⟨2, 80, 69, 34, 69, 19676⟩)))
      (.splitD 209
        (.splitW 68
          (.leaf ⟨2, 150, 47, 23, 47, 19676⟩)
          (.splitD 174
            (.leaf ⟨3, 150, 25, 12, 25, 19676⟩)
            (.splitW 79 (.leaf ⟨4, 115, 25, 12, 25, 19676⟩) (.leaf ⟨4, 115, 14, 7, 14, 19676⟩))))
        (.splitW 68
          (.splitD 244 (.leaf ⟨3, 80, 47, 23, 47, 19676⟩) (.leaf ⟨3, 45, 45, 23, 47, 19676⟩))
          (.splitD 244
            (.splitW 79
              (.leaf ⟨4, 80, 25, 12, 25, 19676⟩)
              (.splitD 227 (.leaf ⟨4, 80, 14, 7, 14, 19676⟩) (.leaf ⟨4, 62, 14, 7, 14, 19676⟩)))
            (.splitW 79
              (.leaf ⟨4, 45, 25, 12, 25, 19676⟩)
              (.splitD 261
                (.splitW 85 (.leaf ⟨4, 45, 14, 7, 14, 19676⟩) (.leaf ⟨5, 45, 8, 4, 8, 19676⟩))
                (.splitW 85 (.leaf ⟨4, 28, 14, 7, 14, 19676⟩) (.leaf ⟨5, 28, 8, 4, 8, 19676⟩))))))))

theorem pay7 : listOK cell7 .plain cell7.skI.A path7 ∧
    decoupledChecks cell7 .plain path7 50000000000 ep0_7 tree7 := by
  refine ⟨?_, ?_⟩
  · unfold path7
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
