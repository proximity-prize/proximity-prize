import ProximityPrize.SubmissionLower.Sheet7039W4
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path4 : List Stage := [
  ⟨⟨156, 213, 66, 66, 29, 53, 362⟩, 23, 9, false⟩,
  ⟨⟨152, 208, 63, 63, 26, 37, 358⟩, 26, 41, true⟩]

theorem cells4 : sizeOK cell4 ∧ cell4.ones 4 = cell4.ones 5 ∧ common (xPlan cell4) ∧
    cell4.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_4 : BoxLeaf := ⟨0, 283, 91, 42, 91, 36743⟩
def tree4 : BoxTree :=
  .splitD 142
    (.splitW 46
      (.splitD 71 (.leaf ⟨0, 282, 89, 41, 89, 36743⟩) (.leaf ⟨0, 211, 89, 41, 89, 36743⟩))
      (.splitD 71 (.leaf ⟨1, 282, 44, 22, 44, 36743⟩) (.leaf ⟨1, 211, 44, 22, 44, 36743⟩)))
    (.splitW 46
      (.splitD 213 (.leaf ⟨0, 140, 89, 41, 89, 36743⟩) (.leaf ⟨1, 69, 69, 41, 89, 36743⟩))
      (.splitD 213
        (.splitW 69
          (.leaf ⟨1, 140, 44, 22, 44, 36743⟩)
          (.splitD 178
            (.leaf ⟨1, 140, 21, 10, 21, 36743⟩)
            (.splitW 80 (.leaf ⟨1, 104, 21, 10, 21, 36743⟩) (.leaf ⟨2, 104, 10, 5, 10, 36743⟩))))
        (.splitW 69
          (.splitD 248
            (.leaf ⟨1, 69, 44, 22, 44, 36743⟩)
            (.splitW 58 (.leaf ⟨1, 34, 34, 22, 44, 36743⟩) (.leaf ⟨2, 34, 32, 16, 32, 36743⟩)))
          (.splitD 248
            (.splitW 80 (.leaf ⟨2, 69, 21, 10, 21, 36743⟩) (.leaf ⟨2, 69, 10, 5, 10, 36743⟩))
            (.splitW 80 (.leaf ⟨2, 34, 21, 10, 21, 36743⟩) (.leaf ⟨2, 34, 10, 5, 10, 36743⟩))))))

theorem pay4 : listOK cell4 .plain cell4.skI.A path4 ∧
    decoupledChecks cell4 .plain path4 50000000000 ep0_4 tree4 := by
  refine ⟨?_, ?_⟩
  · unfold path4
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
