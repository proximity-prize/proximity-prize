import ProximityPrize.SubmissionLower.Cell7039W14
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready14 : ∀ s ∈ path14, ready cell14 s := by
  intro s hs
  simp only [path14, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof14stage0, by decide +kernel⟩
  · exact ⟨proof14stage1, by decide +kernel⟩
  · exact ⟨proof14stage2, by decide +kernel⟩
  · exact ⟨proof14stage3, by decide +kernel⟩
  · exact ⟨proof14stage4, by decide +kernel⟩
  · exact ⟨proof14stage5, by decide +kernel⟩
  · exact ⟨proof14stage6, by decide +kernel⟩
  · exact ⟨proof14stage7, by decide +kernel⟩
  · exact ⟨proof14stage8, by decide +kernel⟩

private def ep0_midSmall14 : BoxLeaf := ⟨0, 300, 89, 41, 89, 49636⟩
private def tree_midSmall14 : BoxTree :=
  .splitD 141
    (.splitW 45
      (.splitD 71 (.leaf ⟨0, 299, 87, 40, 87, 49636⟩) (.leaf ⟨0, 228, 87, 40, 87, 49636⟩))
      (.splitD 71
        (.leaf ⟨0, 299, 43, 21, 43, 49636⟩)
        (.splitW 67 (.leaf ⟨0, 228, 43, 21, 43, 49636⟩) (.leaf ⟨0, 228, 21, 10, 21, 49636⟩))))
    (.splitW 45
      (.splitD 211 (.leaf ⟨0, 158, 87, 40, 87, 49636⟩) (.leaf ⟨0, 88, 87, 40, 87, 49636⟩))
      (.splitD 211
        (.splitW 67
          (.leaf ⟨0, 158, 43, 21, 43, 49636⟩)
          (.splitD 176
            (.leaf ⟨1, 158, 21, 10, 21, 49636⟩)
            (.splitW 78
              (.leaf ⟨1, 123, 21, 10, 21, 49636⟩)
              (.splitD 194 (.leaf ⟨2, 123, 10, 5, 10, 49636⟩) (.leaf ⟨3, 105, 10, 5, 10, 49636⟩)))))
        (.splitW 67
          (.splitD 246
            (.leaf ⟨1, 88, 43, 21, 43, 49636⟩)
            (.splitW 56 (.leaf ⟨1, 53, 43, 21, 43, 49636⟩) (.leaf ⟨1, 53, 32, 16, 32, 49636⟩)))
          (.splitD 246
            (.splitW 78
              (.splitD 229 (.leaf ⟨2, 88, 21, 10, 21, 49636⟩) (.leaf ⟨2, 70, 21, 10, 21, 49636⟩))
              (.splitD 229
                (.splitW 84 (.leaf ⟨3, 88, 10, 5, 10, 49636⟩) (.leaf ⟨5, 88, 4, 2, 4, 49636⟩))
                (.splitW 84 (.leaf ⟨4, 70, 10, 5, 10, 49636⟩) (.leaf ⟨6, 70, 4, 2, 4, 49636⟩))))
            (.splitW 78
              (.splitD 264
                (.splitW 73 (.leaf ⟨3, 53, 21, 10, 21, 49636⟩) (.leaf ⟨4, 53, 15, 7, 15, 49636⟩))
                (.splitW 73 (.leaf ⟨3, 35, 21, 10, 21, 49636⟩) (.leaf ⟨5, 35, 15, 7, 15, 49636⟩)))
              (.splitD 264
                (.splitW 84
                  (.splitD 255 (.leaf ⟨5, 53, 10, 5, 10, 49636⟩) (.leaf ⟨6, 44, 10, 5, 10, 49636⟩))
                  (.splitD 255 (.leaf ⟨6, 53, 4, 2, 4, 49636⟩) (.leaf ⟨7, 44, 4, 2, 4, 49636⟩)))
                (.splitW 84
                  (.splitD 273
                    (.splitW 81 (.leaf ⟨6, 35, 10, 5, 10, 49636⟩) (.leaf ⟨6, 35, 7, 3, 7, 49636⟩))
                    (.splitW 81 (.leaf ⟨6, 26, 10, 5, 10, 49636⟩) (.leaf ⟨7, 26, 7, 3, 7, 49636⟩)))
                  (.splitD 273
                    (.splitD 269 (.leaf ⟨7, 35, 4, 2, 4, 49636⟩) (.leaf ⟨8, 30, 4, 2, 4, 49636⟩))
                    (.splitW 87 (.leaf ⟨8, 26, 4, 2, 4, 49636⟩) (.leaf ⟨8, 26, 1, 1, 2, 49636⟩))))))))))

private lemma midSmall14 : feasible cell14 .small 31810000000000000 := by
  refine feasible_of_decoupled path14 ep0_midSmall14 tree_midSmall14 ready14 ?_ ?_
  · unfold path14
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell14 .small path14 31810000000000000 1 281 2 89 tree_midSmall14 = true
    unfold tree_midSmall14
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
            decide +kernel

private def ep0_midLarge14 : BoxLeaf := ⟨0, 275, 89, 41, 89, 49636⟩
private def tree_midLarge14 : BoxTree :=
  .splitD 138
    (.splitW 45
      (.splitD 69 (.leaf ⟨0, 274, 87, 40, 87, 49636⟩) (.leaf ⟨0, 205, 87, 40, 87, 49636⟩))
      (.splitD 69
        (.leaf ⟨0, 274, 43, 21, 43, 49636⟩)
        (.splitW 67 (.leaf ⟨0, 205, 43, 21, 43, 49636⟩) (.leaf ⟨1, 205, 21, 10, 21, 49636⟩))))
    (.splitW 45
      (.splitD 207 (.leaf ⟨0, 136, 87, 40, 87, 49636⟩) (.leaf ⟨0, 67, 67, 40, 87, 49636⟩))
      (.splitD 207
        (.splitW 67
          (.splitD 173 (.leaf ⟨0, 136, 43, 21, 43, 49636⟩) (.leaf ⟨1, 101, 43, 21, 43, 49636⟩))
          (.splitD 173
            (.splitW 78 (.leaf ⟨1, 136, 21, 10, 21, 49636⟩) (.leaf ⟨2, 136, 10, 5, 10, 49636⟩))
            (.splitW 78
              (.leaf ⟨2, 101, 21, 10, 21, 49636⟩)
              (.splitD 190 (.leaf ⟨3, 101, 10, 5, 10, 49636⟩) (.leaf ⟨4, 84, 10, 5, 10, 49636⟩)))))
        (.splitW 67
          (.splitD 241
            (.splitW 56 (.leaf ⟨1, 67, 43, 21, 43, 49636⟩) (.leaf ⟨1, 67, 32, 16, 32, 49636⟩))
            (.splitW 56 (.leaf ⟨1, 33, 33, 21, 43, 49636⟩) (.leaf ⟨2, 33, 32, 16, 32, 49636⟩)))
          (.splitD 241
            (.splitW 78
              (.splitD 224 (.leaf ⟨2, 67, 21, 10, 21, 49636⟩) (.leaf ⟨3, 50, 21, 10, 21, 49636⟩))
              (.splitD 224
                (.splitW 84 (.leaf ⟨5, 67, 10, 5, 10, 49636⟩) (.leaf ⟨6, 67, 4, 2, 4, 49636⟩))
                (.splitW 84 (.leaf ⟨5, 50, 10, 5, 10, 49636⟩) (.leaf ⟨6, 50, 4, 2, 4, 49636⟩))))
            (.splitW 78
              (.splitD 258
                (.splitW 73 (.leaf ⟨4, 33, 21, 10, 21, 49636⟩) (.leaf ⟨5, 33, 15, 7, 15, 49636⟩))
                (.splitW 73 (.leaf ⟨5, 16, 16, 10, 21, 49636⟩) (.leaf ⟨6, 16, 15, 7, 15, 49636⟩)))
              (.splitD 258
                (.splitW 84
                  (.splitD 250 (.leaf ⟨6, 33, 10, 5, 10, 49636⟩) (.leaf ⟨6, 24, 10, 5, 10, 49636⟩))
                  (.splitD 250 (.leaf ⟨7, 33, 4, 2, 4, 49636⟩) (.leaf ⟨8, 24, 4, 2, 4, 49636⟩)))
                (.splitW 84
                  (.splitD 267
                    (.splitW 81 (.leaf ⟨6, 16, 10, 5, 10, 49636⟩) (.leaf ⟨7, 16, 7, 3, 7, 49636⟩))
                    (.splitW 81 (.leaf ⟨7, 7, 7, 5, 10, 49636⟩) (.leaf ⟨8, 7, 7, 3, 7, 49636⟩)))
                  (.splitD 267 (.leaf ⟨8, 16, 4, 2, 4, 49636⟩) (.leaf ⟨9, 7, 4, 2, 4, 49636⟩)))))))))

private lemma midLarge14 : feasible cell14 .six 44360000000000000 := by
  refine feasible_of_decoupled path14 ep0_midLarge14 tree_midLarge14 ready14 ?_ ?_
  · unfold path14
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell14 .six path14 44360000000000000 1 275 2 89 tree_midLarge14 = true
    unfold tree_midLarge14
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

private def ep0_midThree14 : BoxLeaf := ⟨0, 265, 84, 41, 84, 49636⟩
private def tree_midThree14 : BoxTree :=
  .splitD 133
    (.splitW 43
      (.splitD 67 (.leaf ⟨0, 264, 82, 40, 82, 49636⟩) (.leaf ⟨0, 197, 82, 40, 82, 49636⟩))
      (.splitD 67
        (.leaf ⟨0, 264, 40, 20, 40, 49636⟩)
        (.splitW 64 (.leaf ⟨0, 197, 40, 20, 40, 49636⟩) (.leaf ⟨1, 197, 19, 9, 19, 49636⟩))))
    (.splitW 43
      (.splitD 199 (.leaf ⟨0, 131, 82, 40, 82, 49636⟩) (.leaf ⟨0, 65, 65, 40, 82, 49636⟩))
      (.splitD 199
        (.splitW 64
          (.leaf ⟨0, 131, 40, 20, 40, 49636⟩)
          (.splitD 166
            (.leaf ⟨1, 131, 19, 9, 19, 49636⟩)
            (.splitW 74 (.leaf ⟨2, 98, 19, 9, 19, 49636⟩) (.leaf ⟨4, 98, 9, 4, 9, 49636⟩))))
        (.splitW 64
          (.splitD 232
            (.leaf ⟨1, 65, 40, 20, 40, 49636⟩)
            (.splitW 54 (.leaf ⟨1, 265, 84, 41, 84, 49636⟩) (.leaf ⟨3, 32, 29, 14, 29, 49636⟩)))
          (.splitD 232
            (.splitW 74
              (.leaf ⟨3, 65, 19, 9, 19, 49636⟩)
              (.splitD 216 (.leaf ⟨6, 65, 9, 4, 9, 49636⟩) (.leaf ⟨6, 48, 9, 4, 9, 49636⟩)))
            (.splitW 74
              (.leaf ⟨5, 32, 19, 9, 19, 49636⟩)
              (.splitD 249
                (.splitW 79 (.leaf ⟨6, 32, 9, 4, 9, 49636⟩) (.leaf ⟨8, 32, 4, 2, 4, 49636⟩))
                (.splitW 79 (.leaf ⟨7, 15, 9, 4, 9, 49636⟩) (.leaf ⟨8, 15, 4, 2, 4, 49636⟩))))))))

private lemma midThree14 : feasible cell14 (.custom 8 2 3) 57190000000000000 := by
  refine feasible_of_decoupled path14 ep0_midThree14 tree_midThree14 ready14 ?_ ?_
  · unfold path14
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_midSeven14 : BoxLeaf := ⟨0, 270, 84, 41, 84, 49636⟩
private def tree_midSeven14 : BoxTree :=
  .splitD 135
    (.splitW 43
      (.splitD 68
        (.splitW 22 (.leaf ⟨0, 269, 82, 40, 82, 49636⟩) (.leaf ⟨0, 269, 61, 30, 61, 49636⟩))
        (.leaf ⟨0, 201, 82, 40, 82, 49636⟩))
      (.splitD 68
        (.leaf ⟨0, 269, 40, 20, 40, 49636⟩)
        (.splitW 64 (.leaf ⟨0, 201, 40, 20, 40, 49636⟩) (.leaf ⟨1, 201, 19, 9, 19, 49636⟩))))
    (.splitW 43
      (.splitD 203 (.leaf ⟨0, 134, 82, 40, 82, 49636⟩) (.leaf ⟨0, 66, 66, 40, 82, 49636⟩))
      (.splitD 203
        (.splitW 64
          (.splitD 169 (.leaf ⟨0, 134, 40, 20, 40, 49636⟩) (.leaf ⟨1, 100, 40, 20, 40, 49636⟩))
          (.splitD 169
            (.leaf ⟨1, 134, 19, 9, 19, 49636⟩)
            (.splitW 74 (.leaf ⟨2, 100, 19, 9, 19, 49636⟩) (.leaf ⟨4, 100, 9, 4, 9, 49636⟩))))
        (.splitW 64
          (.splitD 237
            (.leaf ⟨1, 66, 40, 20, 40, 49636⟩)
            (.splitW 54 (.leaf ⟨1, 270, 84, 41, 84, 49636⟩) (.leaf ⟨3, 32, 29, 14, 29, 49636⟩)))
          (.splitD 237
            (.splitW 74
              (.leaf ⟨3, 66, 19, 9, 19, 49636⟩)
              (.splitD 220 (.leaf ⟨5, 66, 9, 4, 9, 49636⟩) (.leaf ⟨6, 49, 9, 4, 9, 49636⟩)))
            (.splitW 74
              (.splitD 254 (.leaf ⟨5, 32, 19, 9, 19, 49636⟩) (.leaf ⟨6, 15, 15, 9, 19, 49636⟩))
              (.splitD 254
                (.splitW 79 (.leaf ⟨6, 32, 9, 4, 9, 49636⟩) (.leaf ⟨8, 32, 4, 2, 4, 49636⟩))
                (.splitW 79 (.leaf ⟨7, 15, 9, 4, 9, 49636⟩) (.leaf ⟨8, 15, 4, 2, 4, 49636⟩))))))))

private lemma midSeven14 : feasible cell14 (.custom 7 2 3) 57190000000000000 := by
  refine feasible_of_decoupled path14 ep0_midSeven14 tree_midSeven14 ready14 ?_ ?_
  · unfold path14
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell14 (.custom 7 2 3) path14 57190000000000000 1 270 2 84 tree_midSeven14 = true
    unfold tree_midSeven14
    refine treeOK_splitD (by decide) (by decide) ?_ ?_
    ·
      decide +kernel
    ·
      decide +kernel

private def ep0_midNine14 : BoxLeaf := ⟨0, 260, 84, 41, 84, 49636⟩
private def tree_midNine14 : BoxTree :=
  .splitD 130
    (.splitW 43
      (.splitD 65
        (.splitW 22 (.leaf ⟨0, 259, 82, 40, 82, 49636⟩) (.leaf ⟨0, 259, 61, 30, 61, 49636⟩))
        (.splitW 22 (.leaf ⟨0, 194, 82, 40, 82, 49636⟩) (.leaf ⟨0, 194, 61, 30, 61, 49636⟩)))
      (.splitD 65
        (.leaf ⟨0, 259, 40, 20, 40, 49636⟩)
        (.splitW 64 (.leaf ⟨0, 194, 40, 20, 40, 49636⟩) (.leaf ⟨1, 194, 19, 9, 19, 49636⟩))))
    (.splitW 43
      (.splitD 195
        (.splitW 22 (.leaf ⟨0, 129, 82, 40, 82, 49636⟩) (.leaf ⟨0, 129, 61, 30, 61, 49636⟩))
        (.splitW 22 (.leaf ⟨0, 64, 64, 40, 82, 49636⟩) (.leaf ⟨0, 64, 61, 30, 61, 49636⟩)))
      (.splitD 195
        (.splitW 64
          (.splitD 163 (.leaf ⟨0, 129, 40, 20, 40, 49636⟩) (.leaf ⟨1, 96, 40, 20, 40, 49636⟩))
          (.splitD 163
            (.leaf ⟨1, 129, 19, 9, 19, 49636⟩)
            (.splitW 74 (.leaf ⟨2, 96, 19, 9, 19, 49636⟩) (.leaf ⟨4, 96, 9, 4, 9, 49636⟩))))
        (.splitW 64
          (.splitD 228
            (.leaf ⟨1, 64, 40, 20, 40, 49636⟩)
            (.splitW 54 (.leaf ⟨1, 260, 84, 41, 84, 49636⟩) (.leaf ⟨3, 31, 29, 14, 29, 49636⟩)))
          (.splitD 228
            (.splitW 74
              (.leaf ⟨3, 64, 19, 9, 19, 49636⟩)
              (.splitD 212 (.leaf ⟨6, 64, 9, 4, 9, 49636⟩) (.leaf ⟨6, 47, 9, 4, 9, 49636⟩)))
            (.splitW 74
              (.splitD 244 (.leaf ⟨5, 31, 19, 9, 19, 49636⟩) (.leaf ⟨6, 15, 15, 9, 19, 49636⟩))
              (.splitD 244
                (.splitW 79 (.leaf ⟨6, 31, 9, 4, 9, 49636⟩) (.leaf ⟨8, 31, 4, 2, 4, 49636⟩))
                (.splitW 79 (.leaf ⟨7, 15, 9, 4, 9, 49636⟩) (.leaf ⟨8, 15, 4, 2, 4, 49636⟩))))))))

private lemma midNine14 : feasible cell14 (.custom 9 2 3) 62680000000000000 := by
  refine feasible_of_decoupled path14 ep0_midNine14 tree_midNine14 ready14 ?_ ?_
  · unfold path14
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell14 (.custom 9 2 3) path14 62680000000000000 1 260 2 84 tree_midNine14 = true
    unfold tree_midNine14
    refine treeOK_splitD (by decide) (by decide) ?_ ?_
    ·
      decide +kernel
    ·
      decide +kernel

theorem funding14 : Funding cell14 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2600) h)
  midSmall := fun _ _ => midSmall14
  midLarge := fun _ _ => midLarge14
  midThree := fun _ _ => midThree14
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell14.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell14.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)
  midSeven := fun _ _ => midSeven14
  midNine := fun _ _ => midNine14
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell14.hi) h)

end Koala7039
