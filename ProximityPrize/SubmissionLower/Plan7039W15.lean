import ProximityPrize.SubmissionLower.Sheet7039W15
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path15 : List Stage := [
  ⟨⟨149, 203, 65, 65, 29, 64, 129⟩, 4, 2, false⟩,
  ⟨⟨137, 187, 59, 59, 27, 43, 129⟩, 8, 3, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 32, 128⟩, 12, 4, false⟩,
  ⟨⟨123, 168, 53, 53, 24, 25, 129⟩, 14, 5, false⟩,
  ⟨⟨128, 175, 55, 55, 24, 21, 129⟩, 18, 6, false⟩,
  ⟨⟨118, 161, 50, 50, 22, 18, 129⟩, 18, 7, false⟩,
  ⟨⟨125, 171, 52, 52, 20, 14, 119⟩, 20, 8, true⟩,
  ⟨⟨109, 149, 45, 45, 16, 14, 129⟩, 16, 9, true⟩,
  ⟨⟨95, 130, 39, 39, 14, 12, 129⟩, 14, 10, true⟩,
  ⟨⟨89, 122, 37, 37, 14, 10, 119⟩, 14, 15, true⟩,
  ⟨⟨75, 103, 31, 31, 13, 7, 119⟩, 13, 33, true⟩]

theorem cells15 : sizeOK cell15 ∧ cell15.ones 4 = cell15.ones 5 ∧ common (xPlan cell15) ∧
    cell15.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_15 : BoxLeaf := ⟨0, 284, 92, 43, 92, 68274⟩
def tree15 : BoxTree :=
  .splitD 142
    (.splitW 47
      (.leaf ⟨0, 283, 90, 42, 90, 68274⟩)
      (.splitD 71 (.leaf ⟨1, 283, 44, 22, 44, 68274⟩) (.leaf ⟨1, 212, 44, 22, 44, 68274⟩)))
    (.splitW 47
      (.leaf ⟨0, 141, 90, 42, 90, 68274⟩)
      (.splitD 213
        (.splitW 70
          (.leaf ⟨1, 141, 44, 22, 44, 68274⟩)
          (.splitD 178 (.leaf ⟨2, 141, 21, 10, 21, 68274⟩) (.leaf ⟨2, 105, 21, 10, 21, 68274⟩)))
        (.splitW 70
          (.leaf ⟨1, 70, 44, 22, 44, 68274⟩)
          (.splitD 249
            (.splitW 81 (.leaf ⟨3, 70, 21, 10, 21, 68274⟩) (.leaf ⟨4, 70, 10, 5, 10, 68274⟩))
            (.splitW 81
              (.leaf ⟨3, 34, 21, 10, 21, 68274⟩)
              (.splitD 267
                (.leaf ⟨6, 34, 10, 5, 10, 68274⟩)
                (.splitW 87 (.leaf ⟨7, 16, 10, 5, 10, 68274⟩) (.leaf ⟨8, 16, 4, 2, 4, 68274⟩))))))))

theorem pay15 : listOK cell15 .plain cell15.skI.A path15 ∧
    decoupledChecks cell15 .plain path15 50000000000 ep0_15 tree15 := by
  refine ⟨?_, ?_⟩
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
