import ProximityPrize.SubmissionLower.Sheet7039W14
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path14 : List Stage := [
  ⟨⟨137, 186, 59, 59, 27, 43, 130⟩, 8, 3, false⟩,
  ⟨⟨132, 180, 57, 57, 26, 32, 131⟩, 12, 4, false⟩,
  ⟨⟨130, 177, 56, 56, 26, 26, 131⟩, 15, 5, false⟩,
  ⟨⟨127, 173, 55, 55, 24, 21, 131⟩, 18, 6, false⟩,
  ⟨⟨118, 161, 50, 50, 22, 18, 131⟩, 18, 7, false⟩,
  ⟨⟨128, 175, 53, 53, 21, 16, 131⟩, 21, 8, true⟩,
  ⟨⟨110, 150, 45, 45, 18, 14, 131⟩, 18, 9, true⟩,
  ⟨⟨105, 143, 43, 43, 15, 13, 131⟩, 15, 10, true⟩,
  ⟨⟨92, 125, 38, 38, 15, 11, 131⟩, 15, 33, true⟩]

theorem cells14 : sizeOK cell14 ∧ cell14.ones 4 = cell14.ones 5 ∧ common (xPlan cell14) ∧
    cell14.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_14 : BoxLeaf := ⟨0, 305, 99, 46, 99, 49641⟩
def tree14 : BoxTree :=
  .splitD 141
    (.splitW 46
      (.splitD 71 (.leaf ⟨0, 304, 97, 45, 97, 49641⟩) (.leaf ⟨0, 233, 97, 45, 97, 49641⟩))
      (.splitD 71 (.leaf ⟨0, 304, 52, 26, 52, 49641⟩) (.leaf ⟨0, 233, 52, 26, 52, 49641⟩)))
    (.splitW 46
      (.leaf ⟨0, 163, 97, 45, 97, 49641⟩)
      (.splitD 211
        (.splitW 69
          (.leaf ⟨0, 163, 52, 26, 52, 49641⟩)
          (.splitD 176
            (.leaf ⟨1, 163, 29, 14, 29, 49641⟩)
            (.splitW 80 (.leaf ⟨1, 128, 29, 14, 29, 49641⟩) (.leaf ⟨1, 128, 18, 9, 18, 49641⟩))))
        (.splitW 69
          (.splitD 246 (.leaf ⟨0, 93, 52, 26, 52, 49641⟩) (.leaf ⟨0, 58, 52, 26, 52, 49641⟩))
          (.splitD 246
            (.splitW 80
              (.leaf ⟨1, 93, 29, 14, 29, 49641⟩)
              (.splitD 229
                (.leaf ⟨2, 93, 18, 9, 18, 49641⟩)
                (.splitW 86 (.leaf ⟨2, 75, 18, 9, 18, 49641⟩) (.leaf ⟨3, 75, 12, 6, 12, 49641⟩))))
            (.splitW 80
              (.splitD 264 (.leaf ⟨2, 58, 29, 14, 29, 49641⟩) (.leaf ⟨2, 40, 29, 14, 29, 49641⟩))
              (.splitD 264
                (.splitW 86
                  (.leaf ⟨3, 58, 18, 9, 18, 49641⟩)
                  (.splitD 255
                    (.leaf ⟨4, 58, 12, 6, 12, 49641⟩)
                    (.splitD 260 (.leaf ⟨5, 49, 12, 6, 12, 49641⟩) (.leaf ⟨5, 44, 12, 6, 12, 49641⟩))))
                (.splitW 86
                  (.splitD 273
                    (.leaf ⟨4, 40, 18, 9, 18, 49641⟩)
                    (.splitW 83 (.leaf ⟨5, 31, 18, 9, 18, 49641⟩) (.leaf ⟨5, 31, 15, 7, 15, 49641⟩)))
                  (.splitD 273
                    (.splitD 269
                      (.splitW 89 (.leaf ⟨5, 40, 12, 6, 12, 49641⟩) (.leaf ⟨6, 40, 9, 4, 9, 49641⟩))
                      (.splitW 89 (.leaf ⟨6, 35, 12, 6, 12, 49641⟩) (.leaf ⟨6, 35, 9, 4, 9, 49641⟩)))
                    (.splitW 89 (.leaf ⟨6, 31, 12, 6, 12, 49641⟩) (.leaf ⟨6, 31, 9, 4, 9, 49641⟩))))))))))

theorem pay14 : listOK cell14 .plain cell14.skI.A path14 ∧
    decoupledChecks cell14 .plain path14 50000000000 ep0_14 tree14 := by
  refine ⟨?_, ?_⟩
  · unfold path14
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell14 .plain path14 50000000000 1 281 2 91 tree14 = true
    unfold tree14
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
