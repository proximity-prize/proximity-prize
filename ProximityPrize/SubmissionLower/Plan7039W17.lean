import ProximityPrize.SubmissionLower.Sheet7039W17
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path17 : List Stage := [
  ⟨⟨149, 203, 66, 66, 31, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨137, 186, 59, 59, 27, 41, 124⟩, 8, 3, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 31, 125⟩, 12, 4, false⟩,
  ⟨⟨136, 185, 59, 59, 27, 25, 125⟩, 16, 5, false⟩,
  ⟨⟨123, 167, 53, 53, 23, 20, 125⟩, 17, 6, false⟩,
  ⟨⟨114, 155, 48, 48, 21, 17, 124⟩, 17, 7, false⟩,
  ⟨⟨118, 161, 49, 49, 19, 14, 119⟩, 19, 8, true⟩,
  ⟨⟨100, 137, 41, 41, 15, 13, 125⟩, 15, 9, true⟩,
  ⟨⟨92, 126, 38, 38, 15, 11, 119⟩, 15, 10, true⟩,
  ⟨⟨85, 116, 35, 35, 13, 10, 119⟩, 13, 15, true⟩,
  ⟨⟨70, 96, 29, 29, 11, 7, 119⟩, 11, 32, true⟩]

theorem cells17 : sizeOK cell17 ∧ cell17.ones 4 = cell17.ones 5 ∧ common (xPlan cell17) ∧
    cell17.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_17 : BoxLeaf := ⟨0, 290, 94, 44, 94, 46889⟩
def tree17 : BoxTree :=
  .splitD 132
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 289, 92, 43, 92, 46889⟩) (.leaf ⟨0, 223, 92, 43, 92, 46889⟩))
      (.splitD 66 (.leaf ⟨0, 289, 50, 25, 50, 46889⟩) (.leaf ⟨1, 223, 50, 25, 50, 46889⟩)))
    (.splitW 43
      (.leaf ⟨0, 157, 92, 43, 92, 46889⟩)
      (.splitD 198
        (.splitW 64 (.leaf ⟨1, 157, 50, 25, 50, 46889⟩) (.leaf ⟨1, 157, 29, 14, 29, 46889⟩))
        (.splitW 64
          (.leaf ⟨1, 91, 50, 25, 50, 46889⟩)
          (.splitD 231
            (.splitW 75 (.leaf ⟨2, 91, 29, 14, 29, 46889⟩) (.leaf ⟨2, 91, 18, 9, 18, 46889⟩))
            (.splitW 75 (.leaf ⟨2, 58, 29, 14, 29, 46889⟩) (.leaf ⟨3, 58, 18, 9, 18, 46889⟩))))))

theorem pay17 : listOK cell17 .plain cell17.skI.A path17 ∧
    decoupledChecks cell17 .plain path17 50000000000 ep0_17 tree17 := by
  refine ⟨?_, ?_⟩
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
