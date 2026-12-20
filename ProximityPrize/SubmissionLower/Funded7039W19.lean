import ProximityPrize.SubmissionLower.Cell7039W19
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready19 : ∀ s ∈ path19, ready cell19 s := by
  intro s hs
  simp only [path19, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof19stage0, by decide +kernel⟩
  · exact ⟨proof19stage1, by decide +kernel⟩
  · exact ⟨proof19stage2, by decide +kernel⟩
  · exact ⟨proof19stage3, by decide +kernel⟩
  · exact ⟨proof19stage4, by decide +kernel⟩
  · exact ⟨proof19stage5, by decide +kernel⟩
  · exact ⟨proof19stage6, by decide +kernel⟩
  · exact ⟨proof19stage7, by decide +kernel⟩
  · exact ⟨proof19stage8, by decide +kernel⟩
  · exact ⟨proof19stage9, by decide +kernel⟩

private def ep0_endSmall19 : BoxLeaf := ⟨0, 289, 87, 40, 87, 63372⟩
private def tree_endSmall19 : BoxTree :=
  .splitD 133
    (.splitW 44
      (.splitD 67 (.leaf ⟨0, 288, 85, 39, 85, 63372⟩) (.leaf ⟨0, 221, 85, 39, 85, 63372⟩))
      (.splitD 67 (.leaf ⟨1, 288, 42, 21, 42, 63372⟩) (.leaf ⟨1, 221, 42, 21, 42, 63372⟩)))
    (.splitW 44
      (.splitD 199 (.leaf ⟨0, 155, 85, 39, 85, 63372⟩) (.leaf ⟨1, 89, 85, 39, 85, 63372⟩))
      (.splitD 199
        (.splitW 65
          (.leaf ⟨1, 155, 42, 21, 42, 63372⟩)
          (.splitD 166
            (.leaf ⟨1, 155, 21, 10, 21, 63372⟩)
            (.splitW 76 (.leaf ⟨2, 122, 21, 10, 21, 63372⟩) (.leaf ⟨2, 122, 10, 5, 10, 63372⟩))))
        (.splitW 65
          (.splitD 232 (.leaf ⟨1, 89, 42, 21, 42, 63372⟩) (.leaf ⟨1, 56, 42, 21, 42, 63372⟩))
          (.splitD 232
            (.splitW 76 (.leaf ⟨2, 89, 21, 10, 21, 63372⟩) (.leaf ⟨2, 89, 10, 5, 10, 63372⟩))
            (.splitW 76
              (.leaf ⟨2, 56, 21, 10, 21, 63372⟩)
              (.splitD 249 (.leaf ⟨3, 56, 10, 5, 10, 63372⟩) (.leaf ⟨4, 39, 10, 5, 10, 63372⟩)))))))

private lemma endSmall19 : feasible cell19 .small 22570000000000000 := by
  refine feasible_of_decoupled path19 ep0_endSmall19 tree_endSmall19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endFive19 : BoxLeaf := ⟨0, 273, 87, 40, 87, 63372⟩
private def tree_endFive19 : BoxTree :=
  .splitD 133
    (.splitW 44
      (.splitD 67 (.leaf ⟨0, 272, 85, 39, 85, 63372⟩) (.leaf ⟨0, 205, 85, 39, 85, 63372⟩))
      (.splitD 67 (.leaf ⟨1, 272, 42, 21, 42, 63372⟩) (.leaf ⟨1, 205, 42, 21, 42, 63372⟩)))
    (.splitW 44
      (.splitD 199 (.leaf ⟨0, 139, 85, 39, 85, 63372⟩) (.leaf ⟨1, 73, 73, 39, 85, 63372⟩))
      (.splitD 199
        (.splitW 65
          (.leaf ⟨1, 139, 42, 21, 42, 63372⟩)
          (.splitD 166 (.leaf ⟨1, 139, 21, 10, 21, 63372⟩) (.leaf ⟨2, 106, 21, 10, 21, 63372⟩)))
        (.splitW 65
          (.splitD 232 (.leaf ⟨1, 73, 42, 21, 42, 63372⟩) (.leaf ⟨1, 40, 40, 21, 42, 63372⟩))
          (.splitD 232
            (.splitW 76 (.leaf ⟨2, 73, 21, 10, 21, 63372⟩) (.leaf ⟨3, 73, 10, 5, 10, 63372⟩))
            (.splitW 76
              (.leaf ⟨2, 40, 21, 10, 21, 63372⟩)
              (.splitD 249 (.leaf ⟨4, 40, 10, 5, 10, 63372⟩) (.leaf ⟨4, 23, 10, 5, 10, 63372⟩)))))))

private lemma endFive19 : feasible cell19 .wide 29760000000000000 := by
  refine feasible_of_decoupled path19 ep0_endFive19 tree_endFive19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSeven19 : BoxLeaf := ⟨0, 265, 87, 40, 87, 63372⟩
private def tree_endSeven19 : BoxTree :=
  .splitD 133
    (.splitW 44
      (.splitD 67 (.leaf ⟨0, 264, 85, 39, 85, 63372⟩) (.leaf ⟨0, 197, 85, 39, 85, 63372⟩))
      (.splitD 67 (.leaf ⟨1, 264, 42, 21, 42, 63372⟩) (.leaf ⟨1, 197, 42, 21, 42, 63372⟩)))
    (.splitW 44
      (.splitD 199 (.leaf ⟨1, 131, 85, 39, 85, 63372⟩) (.leaf ⟨1, 65, 65, 39, 85, 63372⟩))
      (.splitD 199
        (.splitW 65
          (.leaf ⟨1, 131, 42, 21, 42, 63372⟩)
          (.splitD 166 (.leaf ⟨1, 131, 21, 10, 21, 63372⟩) (.leaf ⟨2, 98, 21, 10, 21, 63372⟩)))
        (.splitW 65
          (.splitD 232 (.leaf ⟨1, 65, 42, 21, 42, 63372⟩) (.leaf ⟨1, 265, 87, 40, 87, 63372⟩))
          (.splitD 232
            (.splitW 76 (.leaf ⟨2, 65, 21, 10, 21, 63372⟩) (.leaf ⟨3, 65, 10, 5, 10, 63372⟩))
            (.splitW 76 (.leaf ⟨3, 32, 21, 10, 21, 63372⟩) (.leaf ⟨4, 32, 10, 5, 10, 63372⟩))))))

private lemma endSeven19 : feasible cell19 .large 33360000000000000 := by
  refine feasible_of_decoupled path19 ep0_endSeven19 tree_endSeven19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateEight19 : BoxLeaf := ⟨0, 261, 87, 40, 87, 63372⟩
private def tree_lateEight19 : BoxTree :=
  .splitD 131
    (.splitW 44
      (.splitD 66 (.leaf ⟨0, 260, 85, 39, 85, 63372⟩) (.leaf ⟨0, 194, 85, 39, 85, 63372⟩))
      (.splitD 66 (.leaf ⟨1, 260, 42, 21, 42, 63372⟩) (.leaf ⟨1, 194, 42, 21, 42, 63372⟩)))
    (.splitW 44
      (.splitD 196 (.leaf ⟨1, 129, 85, 39, 85, 63372⟩) (.leaf ⟨1, 64, 64, 39, 85, 63372⟩))
      (.splitD 196
        (.splitW 65
          (.leaf ⟨1, 129, 42, 21, 42, 63372⟩)
          (.splitD 164 (.leaf ⟨2, 129, 21, 10, 21, 63372⟩) (.leaf ⟨2, 96, 21, 10, 21, 63372⟩)))
        (.splitW 65
          (.splitD 229 (.leaf ⟨1, 64, 42, 21, 42, 63372⟩) (.leaf ⟨2, 31, 31, 21, 42, 63372⟩))
          (.splitD 229
            (.splitW 76 (.leaf ⟨2, 64, 21, 10, 21, 63372⟩) (.leaf ⟨3, 64, 10, 5, 10, 63372⟩))
            (.splitW 76 (.leaf ⟨3, 31, 21, 10, 21, 63372⟩) (.leaf ⟨4, 31, 10, 5, 10, 63372⟩))))))

private lemma lateEight19 : feasible cell19 (.custom 8 1 2) 35730000000000000 := by
  refine feasible_of_decoupled path19 ep0_lateEight19 tree_lateEight19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endShort19 : BoxLeaf := ⟨0, 265, 83, 40, 83, 63372⟩
private def tree_endShort19 : BoxTree :=
  .splitD 133
    (.splitW 42
      (.splitD 67 (.leaf ⟨0, 264, 81, 39, 81, 63372⟩) (.leaf ⟨0, 197, 81, 39, 81, 63372⟩))
      (.splitD 67 (.leaf ⟨1, 264, 40, 20, 40, 63372⟩) (.leaf ⟨1, 197, 40, 20, 40, 63372⟩)))
    (.splitW 42
      (.splitD 199 (.leaf ⟨1, 131, 81, 39, 81, 63372⟩) (.leaf ⟨1, 65, 65, 39, 81, 63372⟩))
      (.splitD 199
        (.splitW 63
          (.leaf ⟨1, 131, 40, 20, 40, 63372⟩)
          (.splitD 166 (.leaf ⟨2, 131, 19, 9, 19, 63372⟩) (.leaf ⟨2, 98, 19, 9, 19, 63372⟩)))
        (.splitW 63
          (.leaf ⟨1, 65, 40, 20, 40, 63372⟩)
          (.splitD 232
            (.splitW 73 (.leaf ⟨2, 65, 19, 9, 19, 63372⟩) (.leaf ⟨3, 65, 9, 4, 9, 63372⟩))
            (.splitW 73 (.leaf ⟨3, 32, 19, 9, 19, 63372⟩) (.leaf ⟨4, 32, 9, 4, 9, 63372⟩))))))

private lemma endShort19 : feasible cell19 (.custom 7 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path19 ep0_endShort19 tree_endShort19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSix19 : BoxLeaf := ⟨0, 269, 83, 40, 83, 63372⟩
private def tree_endSix19 : BoxTree :=
  .splitD 133
    (.splitW 42
      (.splitD 67 (.leaf ⟨0, 268, 81, 39, 81, 63372⟩) (.leaf ⟨0, 201, 81, 39, 81, 63372⟩))
      (.splitD 67
        (.leaf ⟨1, 268, 40, 20, 40, 63372⟩)
        (.splitW 63 (.leaf ⟨1, 201, 40, 20, 40, 63372⟩) (.leaf ⟨1, 201, 19, 9, 19, 63372⟩))))
    (.splitW 42
      (.splitD 199 (.leaf ⟨1, 135, 81, 39, 81, 63372⟩) (.leaf ⟨1, 69, 69, 39, 81, 63372⟩))
      (.splitD 199
        (.splitW 63
          (.leaf ⟨1, 135, 40, 20, 40, 63372⟩)
          (.splitD 166 (.leaf ⟨2, 135, 19, 9, 19, 63372⟩) (.leaf ⟨2, 102, 19, 9, 19, 63372⟩)))
        (.splitW 63
          (.splitD 232 (.leaf ⟨1, 69, 40, 20, 40, 63372⟩) (.leaf ⟨2, 36, 36, 20, 40, 63372⟩))
          (.splitD 232
            (.splitW 73 (.leaf ⟨2, 69, 19, 9, 19, 63372⟩) (.leaf ⟨3, 69, 9, 4, 9, 63372⟩))
            (.splitW 73 (.leaf ⟨3, 36, 19, 9, 19, 63372⟩) (.leaf ⟨4, 36, 9, 4, 9, 63372⟩))))))

private lemma endSix19 : feasible cell19 (.custom 6 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path19 ep0_endSix19 tree_endSix19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateNine19 : BoxLeaf := ⟨0, 257, 83, 40, 83, 63372⟩
private def tree_lateNine19 : BoxTree :=
  .splitD 129
    (.splitW 42
      (.splitD 65 (.leaf ⟨0, 256, 81, 39, 81, 63372⟩) (.leaf ⟨0, 191, 81, 39, 81, 63372⟩))
      (.splitD 65 (.leaf ⟨1, 256, 40, 20, 40, 63372⟩) (.leaf ⟨1, 191, 40, 20, 40, 63372⟩)))
    (.splitW 42
      (.splitD 193 (.leaf ⟨1, 127, 81, 39, 81, 63372⟩) (.leaf ⟨1, 63, 63, 39, 81, 63372⟩))
      (.splitD 193
        (.splitW 63 (.leaf ⟨1, 127, 40, 20, 40, 63372⟩) (.leaf ⟨2, 127, 19, 9, 19, 63372⟩))
        (.splitW 63
          (.leaf ⟨1, 63, 40, 20, 40, 63372⟩)
          (.splitD 225
            (.splitW 73 (.leaf ⟨2, 63, 19, 9, 19, 63372⟩) (.leaf ⟨3, 63, 9, 4, 9, 63372⟩))
            (.splitW 73 (.leaf ⟨3, 31, 19, 9, 19, 63372⟩) (.leaf ⟨4, 31, 9, 4, 9, 63372⟩))))))

private lemma lateNine19 : feasible cell19 (.custom 9 2 3) 42210000000000000 := by
  refine feasible_of_decoupled path19 ep0_lateNine19 tree_lateNine19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endLong19 : BoxLeaf := ⟨0, 253, 83, 40, 83, 63372⟩
private def tree_endLong19 : BoxTree :=
  .splitD 127
    (.splitW 42
      (.splitD 64 (.leaf ⟨0, 252, 81, 39, 81, 63372⟩) (.leaf ⟨0, 188, 81, 39, 81, 63372⟩))
      (.splitD 64 (.leaf ⟨1, 252, 40, 20, 40, 63372⟩) (.leaf ⟨1, 188, 40, 20, 40, 63372⟩)))
    (.splitW 42
      (.splitD 190 (.leaf ⟨1, 125, 81, 39, 81, 63372⟩) (.leaf ⟨1, 62, 62, 39, 81, 63372⟩))
      (.splitD 190
        (.splitW 63
          (.leaf ⟨1, 125, 40, 20, 40, 63372⟩)
          (.splitD 159 (.leaf ⟨2, 125, 19, 9, 19, 63372⟩) (.leaf ⟨2, 93, 19, 9, 19, 63372⟩)))
        (.splitW 63
          (.leaf ⟨1, 62, 40, 20, 40, 63372⟩)
          (.splitD 222
            (.splitW 73 (.leaf ⟨3, 62, 19, 9, 19, 63372⟩) (.leaf ⟨3, 62, 9, 4, 9, 63372⟩))
            (.splitW 73 (.leaf ⟨3, 30, 19, 9, 19, 63372⟩) (.leaf ⟨4, 30, 9, 4, 9, 63372⟩))))))

private lemma endLong19 : feasible cell19 (.custom 10 2 3) 46330000000000000 := by
  refine feasible_of_decoupled path19 ep0_endLong19 tree_endLong19 ready19 ?_ ?_
  · unfold path19
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding19 : Funding cell19 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall19
  endFive := fun _ _ => endFive19
  endSeven := fun _ _ => endSeven19
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight19
  endShort := fun _ _ => endShort19
  endSix := fun _ _ => endSix19
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine19
  endLong := fun _ _ => endLong19
  midSeven := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  midNine := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  midLong := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 3200) h)

end Koala7039
