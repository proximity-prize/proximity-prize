import ProximityPrize.SubmissionLower.Cell7039W18
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready18 : ∀ s ∈ path18, ready cell18 s := by
  intro s hs
  simp only [path18, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof18stage0, by decide +kernel⟩
  · exact ⟨proof18stage1, by decide +kernel⟩
  · exact ⟨proof18stage2, by decide +kernel⟩
  · exact ⟨proof18stage3, by decide +kernel⟩
  · exact ⟨proof18stage4, by decide +kernel⟩
  · exact ⟨proof18stage5, by decide +kernel⟩
  · exact ⟨proof18stage6, by decide +kernel⟩
  · exact ⟨proof18stage7, by decide +kernel⟩
  · exact ⟨proof18stage8, by decide +kernel⟩
  · exact ⟨proof18stage9, by decide +kernel⟩
  · exact ⟨proof18stage10, by decide +kernel⟩

private def ep0_endSmall18 : BoxLeaf := ⟨0, 286, 86, 40, 86, 174013⟩
private def tree_endSmall18 : BoxTree :=
  .splitD 143
    (.splitW 44
      (.splitD 72
        (.splitW 23 (.leaf ⟨0, 285, 84, 39, 84, 174013⟩) (.leaf ⟨0, 285, 62, 31, 62, 174013⟩))
        (.splitW 23 (.leaf ⟨0, 213, 84, 39, 84, 174013⟩) (.leaf ⟨0, 213, 62, 31, 62, 174013⟩)))
      (.splitD 72
        (.leaf ⟨1, 285, 41, 20, 41, 174013⟩)
        (.splitW 65 (.leaf ⟨1, 213, 41, 20, 41, 174013⟩) (.leaf ⟨1, 213, 20, 10, 20, 174013⟩))))
    (.splitW 44
      (.splitD 215
        (.splitW 23 (.leaf ⟨0, 142, 84, 39, 84, 174013⟩) (.leaf ⟨1, 142, 62, 31, 62, 174013⟩))
        (.splitW 23 (.leaf ⟨1, 70, 70, 39, 84, 174013⟩) (.leaf ⟨1, 70, 62, 31, 62, 174013⟩)))
      (.splitD 215
        (.splitW 65
          (.splitD 179 (.leaf ⟨1, 142, 41, 20, 41, 174013⟩) (.leaf ⟨1, 106, 41, 20, 41, 174013⟩))
          (.splitD 179
            (.leaf ⟨1, 142, 20, 10, 20, 174013⟩)
            (.splitW 76 (.leaf ⟨3, 106, 20, 10, 20, 174013⟩) (.leaf ⟨3, 106, 9, 4, 9, 174013⟩))))
        (.splitW 65
          (.splitD 251
            (.leaf ⟨1, 70, 41, 20, 41, 174013⟩)
            (.splitW 55 (.leaf ⟨2, 34, 34, 20, 41, 174013⟩) (.leaf ⟨3, 34, 30, 15, 30, 174013⟩)))
          (.splitD 251
            (.splitW 76
              (.leaf ⟨3, 70, 20, 10, 20, 174013⟩)
              (.splitD 233 (.leaf ⟨4, 70, 9, 4, 9, 174013⟩) (.leaf ⟨4, 52, 9, 4, 9, 174013⟩)))
            (.splitW 76
              (.splitD 269 (.leaf ⟨3, 34, 20, 10, 20, 174013⟩) (.leaf ⟨4, 16, 16, 10, 20, 174013⟩))
              (.splitD 269
                (.leaf ⟨5, 34, 9, 4, 9, 174013⟩)
                (.splitW 81 (.leaf ⟨5, 16, 9, 4, 9, 174013⟩) (.leaf ⟨6, 16, 4, 2, 4, 174013⟩))))))))

private lemma endSmall18 : feasible cell18 .small 22570000000000000 := by
  refine feasible_of_decoupled path18 ep0_endSmall18 tree_endSmall18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell18 .small path18 22570000000000000 1 286 2 86 tree_endSmall18 = true
    unfold tree_endSmall18
    refine treeOK_splitD (by decide) (by decide) ?_ ?_
    ·
      decide +kernel
    ·
      decide +kernel

private def ep0_endFive18 : BoxLeaf := ⟨0, 270, 86, 40, 86, 174013⟩
private def tree_endFive18 : BoxTree :=
  .splitD 135
    (.splitW 44
      (.splitD 68
        (.splitW 23 (.leaf ⟨0, 269, 84, 39, 84, 174013⟩) (.leaf ⟨0, 269, 62, 31, 62, 174013⟩))
        (.splitW 23 (.leaf ⟨0, 201, 84, 39, 84, 174013⟩) (.leaf ⟨1, 201, 62, 31, 62, 174013⟩)))
      (.splitD 68
        (.leaf ⟨1, 269, 41, 20, 41, 174013⟩)
        (.splitW 65 (.leaf ⟨1, 201, 41, 20, 41, 174013⟩) (.leaf ⟨1, 201, 20, 10, 20, 174013⟩))))
    (.splitW 44
      (.splitD 203
        (.splitW 23 (.leaf ⟨1, 134, 84, 39, 84, 174013⟩) (.leaf ⟨1, 134, 62, 31, 62, 174013⟩))
        (.leaf ⟨1, 66, 66, 39, 84, 174013⟩))
      (.splitD 203
        (.splitW 65
          (.leaf ⟨1, 134, 41, 20, 41, 174013⟩)
          (.splitD 169
            (.leaf ⟨2, 134, 20, 10, 20, 174013⟩)
            (.splitW 76 (.leaf ⟨3, 100, 20, 10, 20, 174013⟩) (.leaf ⟨3, 100, 9, 4, 9, 174013⟩))))
        (.splitW 65
          (.splitD 237 (.leaf ⟨1, 66, 41, 20, 41, 174013⟩) (.leaf ⟨2, 270, 86, 40, 86, 174013⟩))
          (.splitD 237
            (.splitW 76 (.leaf ⟨3, 66, 20, 10, 20, 174013⟩) (.leaf ⟨4, 66, 9, 4, 9, 174013⟩))
            (.splitW 76
              (.leaf ⟨3, 32, 20, 10, 20, 174013⟩)
              (.splitD 254 (.leaf ⟨5, 32, 9, 4, 9, 174013⟩) (.leaf ⟨5, 15, 9, 4, 9, 174013⟩)))))))

private lemma endFive18 : feasible cell18 .wide 29760000000000000 := by
  refine feasible_of_decoupled path18 ep0_endFive18 tree_endFive18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSeven18 : BoxLeaf := ⟨0, 262, 86, 40, 86, 174013⟩
private def tree_endSeven18 : BoxTree :=
  .splitD 131
    (.splitW 44
      (.splitD 66
        (.splitW 23 (.leaf ⟨0, 261, 84, 39, 84, 174013⟩) (.leaf ⟨0, 261, 62, 31, 62, 174013⟩))
        (.leaf ⟨0, 195, 84, 39, 84, 174013⟩))
      (.splitD 66
        (.leaf ⟨1, 261, 41, 20, 41, 174013⟩)
        (.splitW 65 (.leaf ⟨1, 195, 41, 20, 41, 174013⟩) (.leaf ⟨1, 195, 20, 10, 20, 174013⟩))))
    (.splitW 44
      (.splitD 197 (.leaf ⟨1, 130, 84, 39, 84, 174013⟩) (.leaf ⟨1, 64, 64, 39, 84, 174013⟩))
      (.splitD 197
        (.splitW 65
          (.leaf ⟨1, 130, 41, 20, 41, 174013⟩)
          (.splitD 164
            (.leaf ⟨2, 130, 20, 10, 20, 174013⟩)
            (.splitW 76 (.leaf ⟨3, 97, 20, 10, 20, 174013⟩) (.leaf ⟨3, 97, 9, 4, 9, 174013⟩))))
        (.splitW 65
          (.splitD 230 (.leaf ⟨1, 64, 41, 20, 41, 174013⟩) (.leaf ⟨2, 262, 86, 40, 86, 174013⟩))
          (.splitD 230
            (.splitW 76 (.leaf ⟨3, 64, 20, 10, 20, 174013⟩) (.leaf ⟨4, 64, 9, 4, 9, 174013⟩))
            (.splitW 76 (.leaf ⟨4, 31, 20, 10, 20, 174013⟩) (.leaf ⟨5, 31, 9, 4, 9, 174013⟩))))))

private lemma endSeven18 : feasible cell18 .large 33360000000000000 := by
  refine feasible_of_decoupled path18 ep0_endSeven18 tree_endSeven18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateEight18 : BoxLeaf := ⟨0, 258, 86, 40, 86, 174013⟩
private def tree_lateEight18 : BoxTree :=
  .splitD 129
    (.splitW 44
      (.splitD 65
        (.splitW 23 (.leaf ⟨0, 257, 84, 39, 84, 174013⟩) (.leaf ⟨0, 257, 62, 31, 62, 174013⟩))
        (.leaf ⟨0, 192, 84, 39, 84, 174013⟩))
      (.splitD 65
        (.leaf ⟨1, 257, 41, 20, 41, 174013⟩)
        (.splitW 65 (.leaf ⟨1, 192, 41, 20, 41, 174013⟩) (.leaf ⟨1, 192, 20, 10, 20, 174013⟩))))
    (.splitW 44
      (.splitD 194 (.leaf ⟨1, 128, 84, 39, 84, 174013⟩) (.leaf ⟨1, 63, 63, 39, 84, 174013⟩))
      (.splitD 194
        (.splitW 65
          (.leaf ⟨1, 128, 41, 20, 41, 174013⟩)
          (.splitD 162
            (.leaf ⟨2, 128, 20, 10, 20, 174013⟩)
            (.splitW 76 (.leaf ⟨3, 95, 20, 10, 20, 174013⟩) (.leaf ⟨3, 95, 9, 4, 9, 174013⟩))))
        (.splitW 65
          (.splitD 226 (.leaf ⟨1, 63, 41, 20, 41, 174013⟩) (.leaf ⟨2, 258, 86, 40, 86, 174013⟩))
          (.splitD 226
            (.splitW 76 (.leaf ⟨3, 63, 20, 10, 20, 174013⟩) (.leaf ⟨4, 63, 9, 4, 9, 174013⟩))
            (.splitW 76 (.leaf ⟨4, 31, 20, 10, 20, 174013⟩) (.leaf ⟨5, 31, 9, 4, 9, 174013⟩))))))

private lemma lateEight18 : feasible cell18 (.custom 8 1 2) 35730000000000000 := by
  refine feasible_of_decoupled path18 ep0_lateEight18 tree_lateEight18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endShort18 : BoxLeaf := ⟨0, 262, 82, 40, 82, 174013⟩
private def tree_endShort18 : BoxTree :=
  .splitD 131
    (.splitW 42
      (.splitD 66
        (.splitW 22 (.leaf ⟨0, 261, 80, 39, 80, 174013⟩) (.leaf ⟨1, 261, 59, 29, 59, 174013⟩))
        (.leaf ⟨0, 195, 80, 39, 80, 174013⟩))
      (.splitD 66
        (.leaf ⟨1, 261, 39, 19, 39, 174013⟩)
        (.splitW 62 (.leaf ⟨1, 195, 39, 19, 39, 174013⟩) (.leaf ⟨1, 195, 19, 9, 19, 174013⟩))))
    (.splitW 42
      (.splitD 197 (.leaf ⟨1, 130, 80, 39, 80, 174013⟩) (.leaf ⟨1, 64, 64, 39, 80, 174013⟩))
      (.splitD 197
        (.splitW 62
          (.leaf ⟨1, 130, 39, 19, 39, 174013⟩)
          (.splitD 164 (.leaf ⟨3, 130, 19, 9, 19, 174013⟩) (.leaf ⟨3, 97, 19, 9, 19, 174013⟩)))
        (.splitW 62
          (.splitD 230 (.leaf ⟨2, 64, 39, 19, 39, 174013⟩) (.leaf ⟨3, 31, 31, 19, 39, 174013⟩))
          (.splitD 230
            (.splitW 72 (.leaf ⟨3, 64, 19, 9, 19, 174013⟩) (.leaf ⟨4, 64, 9, 4, 9, 174013⟩))
            (.splitW 72 (.leaf ⟨4, 31, 19, 9, 19, 174013⟩) (.leaf ⟨5, 31, 9, 4, 9, 174013⟩))))))

private lemma endShort18 : feasible cell18 (.custom 7 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path18 ep0_endShort18 tree_endShort18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSix18 : BoxLeaf := ⟨0, 266, 82, 40, 82, 174013⟩
private def tree_endSix18 : BoxTree :=
  .splitD 133
    (.splitW 42
      (.splitD 67
        (.splitW 22 (.leaf ⟨0, 265, 80, 39, 80, 174013⟩) (.leaf ⟨1, 265, 59, 29, 59, 174013⟩))
        (.splitW 22 (.leaf ⟨0, 198, 80, 39, 80, 174013⟩) (.leaf ⟨1, 198, 59, 29, 59, 174013⟩)))
      (.splitD 67
        (.leaf ⟨1, 265, 39, 19, 39, 174013⟩)
        (.splitW 62 (.leaf ⟨1, 198, 39, 19, 39, 174013⟩) (.leaf ⟨1, 198, 19, 9, 19, 174013⟩))))
    (.splitW 42
      (.splitD 200 (.leaf ⟨1, 132, 80, 39, 80, 174013⟩) (.leaf ⟨1, 65, 65, 39, 80, 174013⟩))
      (.splitD 200
        (.splitW 62
          (.leaf ⟨1, 132, 39, 19, 39, 174013⟩)
          (.splitD 167 (.leaf ⟨3, 132, 19, 9, 19, 174013⟩) (.leaf ⟨3, 98, 19, 9, 19, 174013⟩)))
        (.splitW 62
          (.splitD 233 (.leaf ⟨2, 65, 39, 19, 39, 174013⟩) (.leaf ⟨3, 32, 32, 19, 39, 174013⟩))
          (.splitD 233
            (.splitW 72 (.leaf ⟨3, 65, 19, 9, 19, 174013⟩) (.leaf ⟨4, 65, 9, 4, 9, 174013⟩))
            (.splitW 72 (.leaf ⟨4, 32, 19, 9, 19, 174013⟩) (.leaf ⟨5, 32, 9, 4, 9, 174013⟩))))))

private lemma endSix18 : feasible cell18 (.custom 6 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path18 ep0_endSix18 tree_endSix18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateNine18 : BoxLeaf := ⟨0, 254, 82, 40, 82, 174013⟩
private def tree_lateNine18 : BoxTree :=
  .splitD 127
    (.splitW 42
      (.splitD 64 (.leaf ⟨0, 253, 80, 39, 80, 174013⟩) (.leaf ⟨0, 189, 80, 39, 80, 174013⟩))
      (.splitD 64 (.leaf ⟨1, 253, 39, 19, 39, 174013⟩) (.leaf ⟨1, 189, 39, 19, 39, 174013⟩)))
    (.splitW 42
      (.splitD 191 (.leaf ⟨1, 126, 80, 39, 80, 174013⟩) (.leaf ⟨1, 62, 62, 39, 80, 174013⟩))
      (.splitD 191
        (.splitW 62
          (.leaf ⟨1, 126, 39, 19, 39, 174013⟩)
          (.splitD 159 (.leaf ⟨3, 126, 19, 9, 19, 174013⟩) (.leaf ⟨3, 94, 19, 9, 19, 174013⟩)))
        (.splitW 62
          (.leaf ⟨2, 62, 39, 19, 39, 174013⟩)
          (.splitD 223
            (.splitW 72 (.leaf ⟨3, 62, 19, 9, 19, 174013⟩) (.leaf ⟨4, 62, 9, 4, 9, 174013⟩))
            (.splitW 72 (.leaf ⟨4, 30, 19, 9, 19, 174013⟩) (.leaf ⟨5, 30, 9, 4, 9, 174013⟩))))))

private lemma lateNine18 : feasible cell18 (.custom 9 2 3) 42210000000000000 := by
  refine feasible_of_decoupled path18 ep0_lateNine18 tree_lateNine18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endLong18 : BoxLeaf := ⟨0, 250, 82, 40, 82, 174013⟩
private def tree_endLong18 : BoxTree :=
  .splitD 125
    (.splitW 42
      (.splitD 63 (.leaf ⟨0, 249, 80, 39, 80, 174013⟩) (.leaf ⟨0, 186, 80, 39, 80, 174013⟩))
      (.splitD 63 (.leaf ⟨1, 249, 39, 19, 39, 174013⟩) (.leaf ⟨1, 186, 39, 19, 39, 174013⟩)))
    (.splitW 42
      (.splitD 188 (.leaf ⟨1, 124, 80, 39, 80, 174013⟩) (.leaf ⟨1, 61, 61, 39, 80, 174013⟩))
      (.splitD 188
        (.splitW 62
          (.leaf ⟨1, 124, 39, 19, 39, 174013⟩)
          (.splitD 157 (.leaf ⟨3, 124, 19, 9, 19, 174013⟩) (.leaf ⟨3, 92, 19, 9, 19, 174013⟩)))
        (.splitW 62
          (.leaf ⟨2, 61, 39, 19, 39, 174013⟩)
          (.splitD 219
            (.splitW 72 (.leaf ⟨3, 61, 19, 9, 19, 174013⟩) (.leaf ⟨4, 61, 9, 4, 9, 174013⟩))
            (.splitW 72 (.leaf ⟨4, 30, 19, 9, 19, 174013⟩) (.leaf ⟨5, 30, 9, 4, 9, 174013⟩))))))

private lemma endLong18 : feasible cell18 (.custom 10 2 3) 46330000000000000 := by
  refine feasible_of_decoupled path18 ep0_endLong18 tree_endLong18 ready18 ?_ ?_
  · unfold path18
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding18 : Funding cell18 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall18
  endFive := fun _ _ => endFive18
  endSeven := fun _ _ => endSeven18
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight18
  endShort := fun _ _ => endShort18
  endSix := fun _ _ => endSix18
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine18
  endLong := fun _ _ => endLong18
  midSeven := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  midNine := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  midLong := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 3200) h)

end Koala7039
