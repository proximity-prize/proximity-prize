import ProximityPrize.SubmissionLower.Sheet7039W18
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path18 : List Stage := [
  ⟨⟨149, 203, 66, 66, 31, 59, 119⟩, 4, 2, false⟩,
  ⟨⟨143, 195, 63, 63, 29, 39, 119⟩, 9, 3, false⟩,
  ⟨⟨98, 133, 43, 43, 20, 29, 119⟩, 6, 4, false⟩,
  ⟨⟨137, 186, 59, 59, 27, 24, 121⟩, 16, 6, false⟩,
  ⟨⟨115, 156, 50, 50, 23, 17, 119⟩, 17, 7, false⟩,
  ⟨⟨116, 158, 48, 48, 17, 14, 119⟩, 17, 8, true⟩,
  ⟨⟨104, 142, 43, 43, 15, 13, 121⟩, 15, 9, true⟩,
  ⟨⟨89, 122, 37, 37, 14, 11, 119⟩, 14, 10, true⟩,
  ⟨⟨85, 116, 35, 35, 12, 10, 118⟩, 12, 12, true⟩,
  ⟨⟨79, 108, 33, 33, 13, 9, 118⟩, 13, 15, true⟩,
  ⟨⟨70, 96, 29, 29, 12, 7, 118⟩, 12, 31, true⟩]

theorem cells18 : sizeOK cell18 ∧ cell18.ones 4 = cell18.ones 5 ∧ common (xPlan cell18) ∧
    cell18.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_18 : BoxLeaf := ⟨0, 290, 94, 44, 94, 174017⟩
def tree18 : BoxTree :=
  .splitD 145
    (.splitW 48
      (.splitD 73
        (.splitW 25 (.leaf ⟨0, 289, 92, 43, 92, 174017⟩) (.leaf ⟨0, 289, 68, 34, 68, 174017⟩))
        (.splitW 25 (.leaf ⟨0, 216, 92, 43, 92, 174017⟩) (.leaf ⟨0, 216, 68, 34, 68, 174017⟩)))
      (.splitD 73
        (.leaf ⟨0, 289, 45, 22, 45, 174017⟩)
        (.splitW 71 (.leaf ⟨1, 216, 45, 22, 45, 174017⟩) (.leaf ⟨1, 216, 22, 11, 22, 174017⟩))))
    (.splitW 48
      (.splitD 218
        (.splitW 25 (.leaf ⟨0, 144, 92, 43, 92, 174017⟩) (.leaf ⟨0, 144, 68, 34, 68, 174017⟩))
        (.splitW 25 (.leaf ⟨0, 290, 94, 44, 94, 174017⟩) (.leaf ⟨1, 71, 68, 34, 68, 174017⟩)))
      (.splitD 218
        (.splitW 71
          (.splitD 182 (.leaf ⟨1, 144, 45, 22, 45, 174017⟩) (.leaf ⟨1, 107, 45, 22, 45, 174017⟩))
          (.splitD 182
            (.splitW 83 (.leaf ⟨1, 144, 22, 11, 22, 174017⟩) (.leaf ⟨3, 144, 10, 5, 10, 174017⟩))
            (.splitW 83 (.leaf ⟨2, 107, 22, 11, 22, 174017⟩) (.leaf ⟨3, 107, 10, 5, 10, 174017⟩))))
        (.splitW 71
          (.splitD 254
            (.splitW 60 (.leaf ⟨1, 71, 45, 22, 45, 174017⟩) (.leaf ⟨1, 71, 33, 16, 33, 174017⟩))
            (.splitW 60 (.leaf ⟨1, 290, 94, 44, 94, 174017⟩) (.leaf ⟨3, 35, 33, 16, 33, 174017⟩)))
          (.splitD 254
            (.splitW 83
              (.splitD 236 (.leaf ⟨3, 71, 22, 11, 22, 174017⟩) (.leaf ⟨3, 53, 22, 11, 22, 174017⟩))
              (.splitD 236
                (.splitW 89 (.leaf ⟨4, 71, 10, 5, 10, 174017⟩) (.leaf ⟨4, 71, 4, 2, 4, 174017⟩))
                (.splitW 89 (.leaf ⟨4, 53, 10, 5, 10, 174017⟩) (.leaf ⟨5, 53, 4, 2, 4, 174017⟩))))
            (.splitW 83
              (.splitD 272
                (.splitW 77 (.leaf ⟨3, 35, 22, 11, 22, 174017⟩) (.leaf ⟨4, 35, 16, 8, 16, 174017⟩))
                (.splitW 77 (.leaf ⟨4, 17, 17, 11, 22, 174017⟩) (.leaf ⟨4, 17, 16, 8, 16, 174017⟩)))
              (.splitD 272
                (.splitW 89 (.leaf ⟨5, 35, 10, 5, 10, 174017⟩) (.leaf ⟨5, 35, 4, 2, 4, 174017⟩))
                (.splitW 89
                  (.leaf ⟨5, 17, 10, 5, 10, 174017⟩)
                  (.splitD 281 (.leaf ⟨6, 17, 4, 2, 4, 174017⟩) (.leaf ⟨7, 8, 4, 2, 4, 174017⟩)))))))))

theorem pay18 : listOK cell18 .plain cell18.skI.A path18 ∧
    decoupledChecks cell18 .plain path18 50000000000 ep0_18 tree18 := by
  refine ⟨?_, ?_⟩
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell18 .plain path18 50000000000 1 290 2 94 tree18 = true
    unfold tree18
    refine treeOK_splitD (by decide) (by decide) ?_ ?_
    ·
      decide +kernel
    ·
      refine treeOK_splitW (by decide) (by decide) ?_ ?_
      ·
        decide +kernel
      ·
        refine treeOK_splitD (by decide) (by decide) ?_ ?_
        ·
          decide +kernel
        ·
          decide +kernel

end Koala7039
