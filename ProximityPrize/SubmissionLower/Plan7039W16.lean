import ProximityPrize.SubmissionLower.Sheet7039W16
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path16 : List Stage := [
  ⟨⟨149, 203, 66, 66, 31, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨137, 186, 59, 59, 27, 41, 124⟩, 8, 3, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 31, 125⟩, 12, 5, false⟩,
  ⟨⟨123, 168, 53, 53, 23, 20, 125⟩, 17, 6, false⟩,
  ⟨⟨114, 155, 48, 48, 21, 17, 125⟩, 17, 7, false⟩,
  ⟨⟨121, 165, 50, 50, 19, 14, 119⟩, 19, 8, true⟩,
  ⟨⟨104, 142, 43, 43, 15, 13, 125⟩, 15, 9, true⟩,
  ⟨⟨94, 128, 39, 39, 14, 11, 119⟩, 14, 10, true⟩,
  ⟨⟨87, 119, 36, 36, 14, 10, 119⟩, 14, 15, true⟩,
  ⟨⟨73, 99, 30, 30, 12, 7, 119⟩, 12, 32, true⟩]

theorem cells16 : sizeOK cell16 ∧ cell16.ones 4 = cell16.ones 5 ∧ common (xPlan cell16) ∧
    cell16.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_16 : BoxLeaf := ⟨0, 287, 93, 43, 93, 61172⟩
def tree16 : BoxTree :=
  .splitD 131
    (.splitW 43 (.leaf ⟨0, 286, 91, 42, 91, 61172⟩) (.leaf ⟨0, 286, 49, 24, 49, 61172⟩))
    (.splitW 43
      (.leaf ⟨0, 155, 91, 42, 91, 61172⟩)
      (.splitD 197
        (.splitW 64 (.leaf ⟨1, 155, 49, 24, 49, 61172⟩) (.leaf ⟨1, 155, 28, 14, 28, 61172⟩))
        (.splitW 64
          (.leaf ⟨1, 89, 49, 24, 49, 61172⟩)
          (.splitD 230
            (.leaf ⟨2, 89, 28, 14, 28, 61172⟩)
            (.splitW 75 (.leaf ⟨2, 56, 28, 14, 28, 61172⟩) (.leaf ⟨3, 56, 17, 8, 17, 61172⟩))))))

theorem pay16 : listOK cell16 .plain cell16.skI.A path16 ∧
    decoupledChecks cell16 .plain path16 50000000000 ep0_16 tree16 := by
  refine ⟨?_, ?_⟩
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

end Koala7039
