import ProximityPrize.SubmissionLower.Sheet7039W12
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path12 : List Stage := [
  ⟨⟨139, 189, 60, 60, 27, 49, 147⟩, 8, 3, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 36, 145⟩, 12, 6, false⟩,
  ⟨⟨123, 168, 52, 52, 23, 21, 144⟩, 18, 7, false⟩,
  ⟨⟨109, 149, 46, 46, 20, 18, 146⟩, 16, 8, false⟩,
  ⟨⟨116, 158, 48, 48, 19, 16, 147⟩, 19, 9, true⟩,
  ⟨⟨106, 145, 44, 44, 18, 14, 147⟩, 18, 10, true⟩,
  ⟨⟨102, 139, 42, 42, 17, 13, 147⟩, 17, 37, true⟩]

theorem cells12 : sizeOK cell12 ∧ cell12.ones 4 = cell12.ones 5 ∧ common (xPlan cell12) ∧
    cell12.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_12 : BoxLeaf := ⟨0, 294, 95, 44, 95, 122089⟩
def tree12 : BoxTree :=
  .splitD 147
    (.splitW 48 (.leaf ⟨0, 293, 93, 43, 93, 122089⟩) (.leaf ⟨0, 293, 46, 23, 46, 122089⟩))
    (.splitW 48
      (.leaf ⟨0, 146, 93, 43, 93, 122089⟩)
      (.splitD 221
        (.splitW 72
          (.leaf ⟨0, 146, 46, 23, 46, 122089⟩)
          (.splitD 184
            (.leaf ⟨1, 146, 22, 11, 22, 122089⟩)
            (.splitW 84 (.leaf ⟨1, 109, 22, 11, 22, 122089⟩) (.leaf ⟨2, 109, 10, 5, 10, 122089⟩))))
        (.splitW 72
          (.splitD 258 (.leaf ⟨1, 72, 46, 23, 46, 122089⟩) (.leaf ⟨1, 35, 35, 23, 46, 122089⟩))
          (.splitD 258
            (.splitW 84
              (.leaf ⟨2, 72, 22, 11, 22, 122089⟩)
              (.splitD 240
                (.leaf ⟨3, 72, 10, 5, 10, 122089⟩)
                (.splitW 90 (.leaf ⟨4, 53, 10, 5, 10, 122089⟩) (.leaf ⟨5, 53, 4, 2, 4, 122089⟩))))
            (.splitW 84
              (.splitD 276
                (.leaf ⟨2, 35, 22, 11, 22, 122089⟩)
                (.splitW 78 (.leaf ⟨3, 17, 17, 11, 22, 122089⟩) (.leaf ⟨4, 17, 16, 8, 16, 122089⟩)))
              (.splitD 276
                (.splitW 90 (.leaf ⟨4, 35, 10, 5, 10, 122089⟩) (.leaf ⟨6, 35, 4, 2, 4, 122089⟩))
                (.splitW 90
                  (.splitD 285 (.leaf ⟨5, 17, 10, 5, 10, 122089⟩) (.leaf ⟨6, 8, 8, 5, 10, 122089⟩))
                  (.splitD 285 (.leaf ⟨6, 17, 4, 2, 4, 122089⟩) (.leaf ⟨7, 8, 4, 2, 4, 122089⟩)))))))))

theorem pay12 : listOK cell12 .plain cell12.skI.A path12 ∧
    decoupledChecks cell12 .plain path12 50000000000 ep0_12 tree12 := by
  refine ⟨?_, ?_⟩
  · unfold path12
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
