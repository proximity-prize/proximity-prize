import ProximityPrize.SubmissionLower.Sheet7039W19
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path19 : List Stage := [
  ⟨⟨149, 203, 66, 66, 31, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨143, 194, 63, 63, 29, 39, 119⟩, 9, 4, false⟩,
  ⟨⟨136, 185, 59, 59, 27, 24, 121⟩, 16, 6, false⟩,
  ⟨⟨119, 162, 50, 50, 22, 17, 121⟩, 18, 7, false⟩,
  ⟨⟨113, 154, 47, 47, 18, 14, 119⟩, 18, 8, true⟩,
  ⟨⟨101, 138, 42, 42, 15, 13, 121⟩, 15, 9, true⟩,
  ⟨⟨89, 121, 37, 37, 13, 11, 119⟩, 13, 10, true⟩,
  ⟨⟨83, 113, 34, 34, 12, 10, 119⟩, 12, 12, true⟩,
  ⟨⟨77, 105, 32, 32, 12, 9, 119⟩, 12, 15, true⟩,
  ⟨⟨68, 93, 28, 28, 11, 7, 118⟩, 11, 31, true⟩]

theorem cells19 : sizeOK cell19 ∧ cell19.ones 4 = cell19.ones 5 ∧ common (xPlan cell19) ∧
    cell19.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_19 : BoxLeaf := ⟨0, 293, 95, 44, 95, 63376⟩
def tree19 : BoxTree :=
  .splitD 133
    (.splitW 44
      (.splitD 67 (.leaf ⟨0, 292, 93, 43, 93, 63376⟩) (.leaf ⟨0, 225, 93, 43, 93, 63376⟩))
      (.splitD 67
        (.leaf ⟨0, 292, 50, 25, 50, 63376⟩)
        (.splitW 65 (.leaf ⟨1, 225, 50, 25, 50, 63376⟩) (.leaf ⟨1, 225, 29, 14, 29, 63376⟩))))
    (.splitW 44
      (.splitD 199 (.leaf ⟨0, 159, 93, 43, 93, 63376⟩) (.leaf ⟨0, 93, 93, 43, 93, 63376⟩))
      (.splitD 199
        (.splitW 65
          (.leaf ⟨1, 159, 50, 25, 50, 63376⟩)
          (.splitD 166 (.leaf ⟨1, 159, 29, 14, 29, 63376⟩) (.leaf ⟨1, 126, 29, 14, 29, 63376⟩)))
        (.splitW 65
          (.leaf ⟨1, 93, 50, 25, 50, 63376⟩)
          (.splitD 232
            (.splitW 76 (.leaf ⟨1, 93, 29, 14, 29, 63376⟩) (.leaf ⟨2, 93, 18, 9, 18, 63376⟩))
            (.splitW 76
              (.leaf ⟨2, 60, 29, 14, 29, 63376⟩)
              (.splitD 249 (.leaf ⟨2, 60, 18, 9, 18, 63376⟩) (.leaf ⟨2, 43, 18, 9, 18, 63376⟩)))))))

theorem pay19 : listOK cell19 .plain cell19.skI.A path19 ∧
    decoupledChecks cell19 .plain path19 50000000000 ep0_19 tree19 := by
  refine ⟨?_, ?_⟩
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
