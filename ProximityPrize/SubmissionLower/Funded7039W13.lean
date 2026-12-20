import ProximityPrize.SubmissionLower.Cell7039W13
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready13 : ∀ s ∈ path13, ready cell13 s := by
  intro s hs
  simp only [path13, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof13stage0, by decide +kernel⟩
  · exact ⟨proof13stage1, by decide +kernel⟩
  · exact ⟨proof13stage2, by decide +kernel⟩
  · exact ⟨proof13stage3, by decide +kernel⟩
  · exact ⟨proof13stage4, by decide +kernel⟩
  · exact ⟨proof13stage5, by decide +kernel⟩
  · exact ⟨proof13stage6, by decide +kernel⟩
  · exact ⟨proof13stage7, by decide +kernel⟩

private def ep0_midSmall13 : BoxLeaf := ⟨0, 294, 87, 40, 87, 75297⟩
private def tree_midSmall13 : BoxTree :=
  .splitD 147
    (.splitW 44
      (.splitD 74 (.leaf ⟨0, 293, 85, 39, 85, 75297⟩) (.leaf ⟨0, 219, 85, 39, 85, 75297⟩))
      (.splitD 74
        (.leaf ⟨0, 293, 42, 21, 42, 75297⟩)
        (.splitW 66 (.leaf ⟨0, 219, 42, 21, 42, 75297⟩) (.leaf ⟨1, 219, 20, 10, 20, 75297⟩))))
    (.splitW 44
      (.splitD 221 (.leaf ⟨0, 146, 85, 39, 85, 75297⟩) (.leaf ⟨0, 72, 72, 39, 85, 75297⟩))
      (.splitD 221
        (.splitW 66
          (.leaf ⟨0, 146, 42, 21, 42, 75297⟩)
          (.splitD 184
            (.leaf ⟨1, 146, 20, 10, 20, 75297⟩)
            (.splitW 77 (.leaf ⟨2, 109, 20, 10, 20, 75297⟩) (.leaf ⟨3, 109, 9, 4, 9, 75297⟩))))
        (.splitW 66
          (.splitD 258
            (.leaf ⟨1, 72, 42, 21, 42, 75297⟩)
            (.splitW 55 (.leaf ⟨2, 35, 35, 21, 42, 75297⟩) (.leaf ⟨2, 35, 31, 15, 31, 75297⟩)))
          (.splitD 258
            (.splitW 77
              (.splitD 240 (.leaf ⟨3, 72, 20, 10, 20, 75297⟩) (.leaf ⟨3, 53, 20, 10, 20, 75297⟩))
              (.splitD 240
                (.leaf ⟨5, 72, 9, 4, 9, 75297⟩)
                (.splitW 82 (.leaf ⟨5, 53, 9, 4, 9, 75297⟩) (.leaf ⟨6, 53, 4, 2, 4, 75297⟩))))
            (.splitW 77
              (.splitD 276
                (.splitW 72 (.leaf ⟨4, 35, 20, 10, 20, 75297⟩) (.leaf ⟨5, 35, 14, 7, 14, 75297⟩))
                (.splitW 72 (.leaf ⟨4, 17, 17, 10, 20, 75297⟩) (.leaf ⟨5, 17, 14, 7, 14, 75297⟩)))
              (.splitD 276
                (.splitW 82 (.leaf ⟨5, 35, 9, 4, 9, 75297⟩) (.leaf ⟨7, 35, 4, 2, 4, 75297⟩))
                (.splitW 82
                  (.leaf ⟨6, 17, 9, 4, 9, 75297⟩)
                  (.splitD 285 (.leaf ⟨7, 17, 4, 2, 4, 75297⟩) (.leaf ⟨8, 8, 4, 2, 4, 75297⟩)))))))))

private lemma midSmall13 : feasible cell13 .small 31810000000000000 := by
  refine feasible_of_decoupled path13 ep0_midSmall13 tree_midSmall13 ready13 ?_ ?_
  · unfold path13
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell13 .small path13 31810000000000000 1 294 2 87 tree_midSmall13 = true
    unfold tree_midSmall13
    refine treeOK_splitD (by decide) (by decide) ?_ ?_
    ·
      decide +kernel
    ·
      decide +kernel

private def ep0_midLarge13 : BoxLeaf := ⟨0, 269, 87, 40, 87, 75297⟩
private def tree_midLarge13 : BoxTree :=
  .splitD 135
    (.splitW 44
      (.splitD 68 (.leaf ⟨0, 268, 85, 39, 85, 75297⟩) (.leaf ⟨0, 200, 85, 39, 85, 75297⟩))
      (.splitD 68
        (.leaf ⟨0, 268, 42, 21, 42, 75297⟩)
        (.splitW 66 (.leaf ⟨0, 200, 42, 21, 42, 75297⟩) (.leaf ⟨1, 200, 20, 10, 20, 75297⟩))))
    (.splitW 44
      (.splitD 202 (.leaf ⟨0, 133, 85, 39, 85, 75297⟩) (.leaf ⟨0, 66, 66, 39, 85, 75297⟩))
      (.splitD 202
        (.splitW 66
          (.leaf ⟨0, 133, 42, 21, 42, 75297⟩)
          (.splitD 169
            (.leaf ⟨2, 133, 20, 10, 20, 75297⟩)
            (.splitW 77 (.leaf ⟨2, 99, 20, 10, 20, 75297⟩) (.leaf ⟨4, 99, 9, 4, 9, 75297⟩))))
        (.splitW 66
          (.splitD 236
            (.leaf ⟨1, 66, 42, 21, 42, 75297⟩)
            (.splitW 55 (.leaf ⟨2, 32, 32, 21, 42, 75297⟩) (.leaf ⟨2, 32, 31, 15, 31, 75297⟩)))
          (.splitD 236
            (.splitW 77
              (.leaf ⟨3, 66, 20, 10, 20, 75297⟩)
              (.splitD 219 (.leaf ⟨5, 66, 9, 4, 9, 75297⟩) (.leaf ⟨5, 49, 9, 4, 9, 75297⟩)))
            (.splitW 77
              (.splitD 253 (.leaf ⟨4, 32, 20, 10, 20, 75297⟩) (.leaf ⟨4, 15, 15, 10, 20, 75297⟩))
              (.splitD 253
                (.splitW 82 (.leaf ⟨6, 32, 9, 4, 9, 75297⟩) (.leaf ⟨7, 32, 4, 2, 4, 75297⟩))
                (.splitW 82 (.leaf ⟨6, 15, 9, 4, 9, 75297⟩) (.leaf ⟨7, 15, 4, 2, 4, 75297⟩))))))))

private lemma midLarge13 : feasible cell13 .six 44360000000000000 := by
  refine feasible_of_decoupled path13 ep0_midLarge13 tree_midLarge13 ready13 ?_ ?_
  · unfold path13
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_midThree13 : BoxLeaf := ⟨0, 259, 82, 40, 82, 75297⟩
private def tree_midThree13 : BoxTree :=
  .splitD 130
    (.splitW 42
      (.splitD 65 (.leaf ⟨0, 258, 80, 39, 80, 75297⟩) (.leaf ⟨0, 193, 80, 39, 80, 75297⟩))
      (.splitD 65
        (.leaf ⟨0, 258, 39, 19, 39, 75297⟩)
        (.splitW 62 (.leaf ⟨0, 193, 39, 19, 39, 75297⟩) (.leaf ⟨1, 193, 19, 9, 19, 75297⟩))))
    (.splitW 42
      (.splitD 195 (.leaf ⟨0, 128, 80, 39, 80, 75297⟩) (.leaf ⟨0, 63, 63, 39, 80, 75297⟩))
      (.splitD 195
        (.splitW 62
          (.leaf ⟨1, 128, 39, 19, 39, 75297⟩)
          (.splitD 163
            (.leaf ⟨2, 128, 19, 9, 19, 75297⟩)
            (.splitW 72 (.leaf ⟨2, 95, 19, 9, 19, 75297⟩) (.leaf ⟨4, 95, 9, 4, 9, 75297⟩))))
        (.splitW 62
          (.splitD 227 (.leaf ⟨1, 63, 39, 19, 39, 75297⟩) (.leaf ⟨2, 31, 31, 19, 39, 75297⟩))
          (.splitD 227
            (.splitW 72 (.leaf ⟨3, 63, 19, 9, 19, 75297⟩) (.leaf ⟨5, 63, 9, 4, 9, 75297⟩))
            (.splitW 72
              (.leaf ⟨4, 31, 19, 9, 19, 75297⟩)
              (.splitD 243 (.leaf ⟨6, 31, 9, 4, 9, 75297⟩) (.leaf ⟨6, 15, 9, 4, 9, 75297⟩)))))))

private lemma midThree13 : feasible cell13 (.custom 8 2 3) 57190000000000000 := by
  refine feasible_of_decoupled path13 ep0_midThree13 tree_midThree13 ready13 ?_ ?_
  · unfold path13
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding13 : Funding cell13 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2600) h)
  midSmall := fun _ _ => midSmall13
  midLarge := fun _ _ => midLarge13
  midThree := fun _ _ => midThree13
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell13.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell13.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)
  midSeven := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell13.hi) h)
  midNine := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell13.hi) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell13.hi) h)

end Koala7039
