import ProximityPrize.SubmissionLower.Sheet7039W5
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path5 : List Stage := [
  ⟨⟨167, 227, 72, 72, 33, 95, 267⟩, 10, 5, false⟩,
  ⟨⟨159, 217, 69, 69, 30, 60, 351⟩, 22, 6, false⟩,
  ⟨⟨154, 210, 65, 65, 29, 51, 358⟩, 23, 10, false⟩,
  ⟨⟨145, 198, 60, 60, 24, 32, 348⟩, 24, 40, true⟩]

theorem cells5 : sizeOK cell5 ∧ cell5.ones 4 = cell5.ones 5 ∧ common (xPlan cell5) ∧
    cell5.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_5 : BoxLeaf := ⟨0, 284, 92, 43, 92, 16465⟩
def tree5 : BoxTree :=
  .splitD 142
    (.splitW 47
      (.splitD 71
        (.splitW 24 (.leaf ⟨0, 283, 90, 42, 90, 16465⟩) (.leaf ⟨2, 283, 67, 33, 67, 16465⟩))
        (.leaf ⟨1, 212, 90, 42, 90, 16465⟩))
      (.splitD 71
        (.leaf ⟨2, 283, 44, 22, 44, 16465⟩)
        (.splitW 70 (.leaf ⟨2, 212, 44, 22, 44, 16465⟩) (.leaf ⟨3, 212, 21, 10, 21, 16465⟩))))
    (.splitW 47
      (.splitD 213 (.leaf ⟨2, 141, 90, 42, 90, 16465⟩) (.leaf ⟨2, 70, 70, 42, 90, 16465⟩))
      (.splitD 213
        (.splitW 70
          (.leaf ⟨3, 141, 44, 22, 44, 16465⟩)
          (.splitD 178
            (.leaf ⟨3, 141, 21, 10, 21, 16465⟩)
            (.splitW 81 (.leaf ⟨3, 105, 21, 10, 21, 16465⟩) (.leaf ⟨3, 105, 10, 5, 10, 16465⟩))))
        (.splitW 70
          (.splitD 249
            (.leaf ⟨3, 70, 44, 22, 44, 16465⟩)
            (.splitW 59 (.leaf ⟨3, 34, 34, 22, 44, 16465⟩) (.leaf ⟨3, 34, 32, 16, 32, 16465⟩)))
          (.splitD 249
            (.splitW 81
              (.leaf ⟨3, 70, 21, 10, 21, 16465⟩)
              (.splitD 231 (.leaf ⟨4, 70, 10, 5, 10, 16465⟩) (.leaf ⟨4, 52, 10, 5, 10, 16465⟩)))
            (.splitW 81
              (.leaf ⟨4, 34, 21, 10, 21, 16465⟩)
              (.splitD 267 (.leaf ⟨4, 34, 10, 5, 10, 16465⟩) (.leaf ⟨4, 16, 10, 5, 10, 16465⟩)))))))

theorem pay5 : listOK cell5 .plain cell5.skI.A path5 ∧
    decoupledChecks cell5 .plain path5 50000000000 ep0_5 tree5 := by
  refine ⟨?_, ?_⟩
  · unfold path5
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
