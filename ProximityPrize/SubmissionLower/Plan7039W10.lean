import ProximityPrize.SubmissionLower.Sheet7039W10
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path10 : List Stage := [
  ⟨⟨146, 199, 63, 63, 29, 53, 158⟩, 9, 3, false⟩,
  ⟨⟨135, 184, 58, 58, 27, 39, 159⟩, 12, 6, false⟩,
  ⟨⟨123, 168, 52, 52, 23, 22, 156⟩, 18, 8, false⟩,
  ⟨⟨121, 165, 50, 50, 20, 17, 157⟩, 20, 9, true⟩,
  ⟨⟨112, 153, 46, 46, 19, 15, 159⟩, 19, 40, true⟩]

theorem cells10 : sizeOK cell10 ∧ cell10.ones 4 = cell10.ones 5 ∧ common (xPlan cell10) ∧
    cell10.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_10 : BoxLeaf := ⟨0, 296, 96, 45, 96, 100651⟩
def tree10 : BoxTree :=
  .splitD 148
    (.splitW 49 (.leaf ⟨0, 295, 94, 44, 94, 100651⟩) (.leaf ⟨1, 295, 46, 23, 46, 100651⟩))
    (.splitW 49
      (.leaf ⟨0, 147, 94, 44, 94, 100651⟩)
      (.splitD 222
        (.splitW 73
          (.leaf ⟨1, 147, 46, 23, 46, 100651⟩)
          (.splitD 185
            (.leaf ⟨2, 147, 22, 11, 22, 100651⟩)
            (.splitW 85 (.leaf ⟨2, 110, 22, 11, 22, 100651⟩) (.leaf ⟨3, 110, 10, 5, 10, 100651⟩))))
        (.splitW 73
          (.splitD 259 (.leaf ⟨1, 73, 46, 23, 46, 100651⟩) (.leaf ⟨2, 36, 36, 23, 46, 100651⟩))
          (.splitD 259
            (.splitW 85
              (.leaf ⟨2, 73, 22, 11, 22, 100651⟩)
              (.splitD 241
                (.leaf ⟨4, 73, 10, 5, 10, 100651⟩)
                (.splitW 91 (.leaf ⟨4, 54, 10, 5, 10, 100651⟩) (.leaf ⟨4, 54, 4, 2, 4, 100651⟩))))
            (.splitW 85
              (.splitD 278
                (.leaf ⟨3, 36, 22, 11, 22, 100651⟩)
                (.splitW 79 (.leaf ⟨4, 17, 17, 11, 22, 100651⟩) (.leaf ⟨4, 17, 16, 8, 16, 100651⟩)))
              (.splitD 278
                (.splitW 91
                  (.leaf ⟨4, 36, 10, 5, 10, 100651⟩)
                  (.splitD 269
                    (.splitD 264 (.leaf ⟨4, 36, 4, 2, 4, 100651⟩) (.leaf ⟨4, 31, 4, 2, 4, 100651⟩))
                    (.splitD 274 (.leaf ⟨5, 26, 4, 2, 4, 100651⟩) (.leaf ⟨5, 21, 4, 2, 4, 100651⟩))))
                (.splitW 91
                  (.splitD 287
                    (.leaf ⟨4, 17, 10, 5, 10, 100651⟩)
                    (.splitW 88 (.leaf ⟨4, 8, 8, 5, 10, 100651⟩) (.leaf ⟨5, 8, 7, 3, 7, 100651⟩)))
                  (.splitD 287
                    (.splitD 283 (.leaf ⟨5, 17, 4, 2, 4, 100651⟩) (.leaf ⟨5, 12, 4, 2, 4, 100651⟩))
                    (.splitD 292 (.leaf ⟨5, 8, 4, 2, 4, 100651⟩) (.leaf ⟨5, 3, 3, 2, 4, 100651⟩))))))))))

theorem pay10 : listOK cell10 .plain cell10.skI.A path10 ∧
    decoupledChecks cell10 .plain path10 50000000000 ep0_10 tree10 := by
  refine ⟨?_, ?_⟩
  · unfold path10
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell10 .plain path10 50000000000 1 296 2 96 tree10 = true
    unfold tree10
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
