import ProximityPrize.SubmissionLower.Sheet7039W13
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def path13 : List Stage := [
  ⟨⟨137, 187, 59, 59, 27, 44, 133⟩, 8, 3, false⟩,
  ⟨⟨134, 182, 58, 58, 27, 33, 133⟩, 12, 4, false⟩,
  ⟨⟨125, 170, 54, 54, 25, 26, 133⟩, 14, 5, false⟩,
  ⟨⟨130, 177, 56, 56, 25, 22, 133⟩, 18, 7, false⟩,
  ⟨⟨128, 175, 53, 53, 21, 16, 132⟩, 21, 8, true⟩,
  ⟨⟨113, 154, 47, 47, 17, 14, 132⟩, 17, 9, true⟩,
  ⟨⟨104, 142, 43, 43, 17, 13, 133⟩, 17, 10, true⟩,
  ⟨⟨100, 137, 41, 41, 17, 12, 133⟩, 17, 34, true⟩]

theorem cells13 : sizeOK cell13 ∧ cell13.ones 4 = cell13.ones 5 ∧ common (xPlan cell13) ∧
    cell13.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

def ep0_13 : BoxLeaf := ⟨0, 299, 97, 45, 97, 75302⟩
def tree13 : BoxTree :=
  .splitD 150
    (.splitW 49
      (.splitD 75 (.leaf ⟨0, 298, 95, 44, 95, 75302⟩) (.leaf ⟨0, 223, 95, 44, 95, 75302⟩))
      (.splitD 75
        (.leaf ⟨0, 298, 47, 23, 47, 75302⟩)
        (.splitW 73 (.leaf ⟨0, 223, 47, 23, 47, 75302⟩) (.leaf ⟨0, 223, 23, 11, 23, 75302⟩))))
    (.splitW 49
      (.leaf ⟨0, 148, 95, 44, 95, 75302⟩)
      (.splitD 225
        (.splitW 73
          (.leaf ⟨0, 148, 47, 23, 47, 75302⟩)
          (.splitD 188
            (.leaf ⟨1, 148, 23, 11, 23, 75302⟩)
            (.splitW 85
              (.leaf ⟨2, 110, 23, 11, 23, 75302⟩)
              (.splitD 207
                (.leaf ⟨3, 110, 11, 5, 11, 75302⟩)
                (.splitW 91 (.leaf ⟨3, 91, 11, 5, 11, 75302⟩) (.leaf ⟨4, 91, 5, 2, 5, 75302⟩))))))
        (.splitW 73
          (.splitD 262
            (.leaf ⟨1, 73, 47, 23, 47, 75302⟩)
            (.splitW 61 (.leaf ⟨1, 36, 36, 23, 47, 75302⟩) (.leaf ⟨2, 36, 35, 17, 35, 75302⟩)))
          (.splitD 262
            (.splitW 85
              (.splitD 244 (.leaf ⟨2, 73, 23, 11, 23, 75302⟩) (.leaf ⟨3, 54, 23, 11, 23, 75302⟩))
              (.splitD 244
                (.splitW 91 (.leaf ⟨4, 73, 11, 5, 11, 75302⟩) (.leaf ⟨5, 73, 5, 2, 5, 75302⟩))
                (.splitW 91
                  (.leaf ⟨5, 54, 11, 5, 11, 75302⟩)
                  (.splitD 253
                    (.leaf ⟨5, 54, 5, 2, 5, 75302⟩)
                    (.splitW 94 (.leaf ⟨5, 45, 5, 2, 5, 75302⟩) (.leaf ⟨6, 45, 2, 1, 2, 75302⟩))))))
            (.splitW 85
              (.splitD 281
                (.splitW 79 (.leaf ⟨3, 36, 23, 11, 23, 75302⟩) (.leaf ⟨4, 36, 17, 8, 17, 75302⟩))
                (.splitW 79
                  (.leaf ⟨4, 17, 17, 11, 23, 75302⟩)
                  (.splitD 290 (.leaf ⟨5, 17, 17, 8, 17, 75302⟩) (.leaf ⟨5, 8, 8, 8, 16, 75302⟩))))
              (.splitD 281
                (.splitW 91
                  (.splitD 272
                    (.leaf ⟨5, 36, 11, 5, 11, 75302⟩)
                    (.splitW 88 (.leaf ⟨5, 26, 11, 5, 11, 75302⟩) (.leaf ⟨6, 26, 8, 4, 8, 75302⟩)))
                  (.splitD 272
                    (.splitW 94
                      (.leaf ⟨6, 36, 5, 2, 5, 75302⟩)
                      (.splitD 267 (.leaf ⟨7, 36, 2, 1, 2, 75302⟩) (.leaf ⟨7, 31, 2, 1, 2, 75302⟩)))
                    (.splitW 94
                      (.splitD 277 (.leaf ⟨6, 26, 5, 2, 5, 75302⟩) (.leaf ⟨7, 21, 5, 2, 5, 75302⟩))
                      (.splitD 277
                        (.splitD 275 (.leaf ⟨7, 26, 2, 1, 2, 75302⟩) (.leaf ⟨7, 23, 2, 1, 2, 75302⟩))
                        (.splitW 96 (.leaf ⟨7, 21, 2, 1, 2, 75302⟩) (.leaf ⟨8, 21, 1, 1, 2, 75302⟩))))))
                (.splitW 91
                  (.splitD 290
                    (.splitW 88 (.leaf ⟨5, 17, 11, 5, 11, 75302⟩) (.leaf ⟨7, 17, 8, 4, 8, 75302⟩))
                    (.splitW 88
                      (.leaf ⟨6, 8, 8, 5, 11, 75302⟩)
                      (.splitD 295 (.leaf ⟨7, 8, 8, 4, 8, 75302⟩) (.leaf ⟨8, 3, 3, 3, 6, 75302⟩))))
                  (.splitD 290
                    (.splitW 94
                      (.splitD 286
                        (.splitD 284
                          (.splitW 93 (.leaf ⟨7, 17, 5, 2, 5, 75302⟩) (.leaf ⟨7, 17, 3, 1, 3, 75302⟩))
                          (.leaf ⟨7, 14, 5, 2, 5, 75302⟩))
                        (.splitW 93 (.leaf ⟨7, 12, 5, 2, 5, 75302⟩) (.leaf ⟨8, 12, 3, 1, 3, 75302⟩)))
                      (.splitD 286
                        (.splitD 284
                          (.splitW 96 (.leaf ⟨7, 17, 2, 1, 2, 75302⟩) (.leaf ⟨8, 17, 1, 1, 2, 75302⟩))
                          (.leaf ⟨8, 14, 2, 1, 2, 75302⟩))
                        (.splitW 96 (.leaf ⟨8, 12, 2, 1, 2, 75302⟩) (.leaf ⟨8, 12, 1, 1, 2, 75302⟩))))
                    (.splitW 94
                      (.splitD 295
                        (.splitD 293
                          (.splitW 93 (.leaf ⟨7, 8, 5, 2, 5, 75302⟩) (.leaf ⟨8, 8, 3, 1, 3, 75302⟩))
                          (.splitW 93
                            (.splitW 92 (.leaf ⟨7, 5, 5, 2, 5, 75302⟩) (.leaf ⟨8, 5, 4, 2, 4, 75302⟩))
                            (.leaf ⟨8, 5, 3, 1, 3, 75302⟩)))
                        (.leaf ⟨8, 3, 3, 2, 5, 75302⟩))
                      (.splitD 295
                        (.splitD 293 (.leaf ⟨8, 8, 2, 1, 2, 75302⟩) (.leaf ⟨8, 5, 2, 1, 2, 75302⟩))
                        (.leaf ⟨8, 3, 2, 1, 2, 75302⟩)))))))))))

theorem pay13 : listOK cell13 .plain cell13.skI.A path13 ∧
    decoupledChecks cell13 .plain path13 50000000000 ep0_13 tree13 := by
  refine ⟨?_, ?_⟩
  · unfold path13
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell13 .plain path13 50000000000 1 299 2 97 tree13 = true
    unfold tree13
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
          refine treeOK_splitW (by decide) (by decide) ?_ ?_
          ·
            decide +kernel
          ·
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
