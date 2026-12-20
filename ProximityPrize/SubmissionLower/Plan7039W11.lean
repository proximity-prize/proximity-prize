import ProximityPrize.SubmissionLower.Sheet7039W11
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path11 : List Stage := [
  ⟨⟨139, 189, 60, 60, 27, 51, 155⟩, 8, 3, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 38, 155⟩, 12, 6, false⟩,
  ⟨⟨123, 168, 52, 52, 23, 22, 152⟩, 18, 8, false⟩,
  ⟨⟨121, 165, 50, 50, 20, 17, 152⟩, 20, 9, true⟩,
  ⟨⟨111, 152, 46, 46, 19, 15, 153⟩, 19, 10, true⟩,
  ⟨⟨106, 145, 44, 44, 18, 14, 154⟩, 18, 39, true⟩]

theorem cells11 : sizeOK cell11 ∧ cell11.ones 4 = cell11.ones 5 ∧ common (xPlan cell11) ∧
    cell11.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_11 : BoxLeaf := ⟨0, 286, 92, 43, 92, 84664⟩
def tree11 : BoxTree :=
  .splitD 143
    (.splitW 47 (.leaf ⟨0, 285, 90, 42, 90, 84664⟩) (.leaf ⟨0, 285, 44, 22, 44, 84664⟩))
    (.splitW 47
      (.leaf ⟨0, 142, 90, 42, 90, 84664⟩)
      (.splitD 215
        (.splitW 70
          (.leaf ⟨1, 142, 44, 22, 44, 84664⟩)
          (.splitD 179 (.leaf ⟨1, 142, 21, 10, 21, 84664⟩) (.leaf ⟨2, 106, 21, 10, 21, 84664⟩)))
        (.splitW 70
          (.leaf ⟨1, 70, 44, 22, 44, 84664⟩)
          (.splitD 251
            (.splitW 81 (.leaf ⟨2, 70, 21, 10, 21, 84664⟩) (.leaf ⟨3, 70, 10, 5, 10, 84664⟩))
            (.splitW 81
              (.leaf ⟨2, 34, 21, 10, 21, 84664⟩)
              (.splitD 269
                (.leaf ⟨4, 34, 10, 5, 10, 84664⟩)
                (.splitW 87 (.leaf ⟨5, 16, 10, 5, 10, 84664⟩) (.leaf ⟨6, 16, 4, 2, 4, 84664⟩))))))))

theorem pay11 : listOK cell11 .plain cell11.skI.A path11 ∧
    decoupledChecks cell11 .plain path11 50000000000 ep0_11 tree11 := by
  refine ⟨?_, ?_⟩
  · unfold path11
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
