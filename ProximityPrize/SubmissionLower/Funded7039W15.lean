import ProximityPrize.SubmissionLower.Cell7039W15
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready15 : ∀ s ∈ path15, ready cell15 s := by
  intro s hs
  simp only [path15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof15stage0, by decide +kernel⟩
  · exact ⟨proof15stage1, by decide +kernel⟩
  · exact ⟨proof15stage2, by decide +kernel⟩
  · exact ⟨proof15stage3, by decide +kernel⟩
  · exact ⟨proof15stage4, by decide +kernel⟩
  · exact ⟨proof15stage5, by decide +kernel⟩
  · exact ⟨proof15stage6, by decide +kernel⟩
  · exact ⟨proof15stage7, by decide +kernel⟩
  · exact ⟨proof15stage8, by decide +kernel⟩
  · exact ⟨proof15stage9, by decide +kernel⟩
  · exact ⟨proof15stage10, by decide +kernel⟩

private def ep0_endSmall15 : BoxLeaf := ⟨0, 280, 84, 39, 84, 68270⟩
private def tree_endSmall15 : BoxTree :=
  .splitD 140
    (.splitW 43
      (.leaf ⟨0, 279, 82, 38, 82, 68270⟩)
      (.splitD 70 (.leaf ⟨1, 279, 40, 20, 40, 68270⟩) (.leaf ⟨1, 209, 40, 20, 40, 68270⟩)))
    (.splitW 43
      (.leaf ⟨1, 139, 82, 38, 82, 68270⟩)
      (.splitD 210
        (.splitW 64
          (.leaf ⟨1, 139, 40, 20, 40, 68270⟩)
          (.splitD 175 (.leaf ⟨2, 139, 19, 9, 19, 68270⟩) (.leaf ⟨2, 104, 19, 9, 19, 68270⟩)))
        (.splitW 64
          (.leaf ⟨1, 69, 40, 20, 40, 68270⟩)
          (.splitD 245
            (.splitW 74 (.leaf ⟨3, 69, 19, 9, 19, 68270⟩) (.leaf ⟨5, 69, 9, 4, 9, 68270⟩))
            (.splitW 74 (.leaf ⟨5, 34, 19, 9, 19, 68270⟩) (.leaf ⟨7, 34, 9, 4, 9, 68270⟩))))))

private lemma endSmall15 : feasible cell15 .small 22570000000000000 := by
  refine feasible_of_decoupled path15 ep0_endSmall15 tree_endSmall15 ready15 ?_ ?_
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endFive15 : BoxLeaf := ⟨0, 264, 84, 39, 84, 68270⟩
private def tree_endFive15 : BoxTree :=
  .splitD 132
    (.splitW 43
      (.leaf ⟨0, 263, 82, 38, 82, 68270⟩)
      (.splitD 66 (.leaf ⟨1, 263, 40, 20, 40, 68270⟩) (.leaf ⟨1, 197, 40, 20, 40, 68270⟩)))
    (.splitW 43
      (.leaf ⟨1, 131, 82, 38, 82, 68270⟩)
      (.splitD 198
        (.splitW 64 (.leaf ⟨1, 131, 40, 20, 40, 68270⟩) (.leaf ⟨2, 131, 19, 9, 19, 68270⟩))
        (.splitW 64
          (.leaf ⟨2, 65, 40, 20, 40, 68270⟩)
          (.splitD 231
            (.leaf ⟨3, 65, 19, 9, 19, 68270⟩)
            (.splitW 74 (.leaf ⟨5, 32, 19, 9, 19, 68270⟩) (.leaf ⟨7, 32, 9, 4, 9, 68270⟩))))))

private lemma endFive15 : feasible cell15 .wide 29760000000000000 := by
  refine feasible_of_decoupled path15 ep0_endFive15 tree_endFive15 ready15 ?_ ?_
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSeven15 : BoxLeaf := ⟨0, 256, 84, 39, 84, 68270⟩
private def tree_endSeven15 : BoxTree :=
  .splitD 128
    (.splitW 43
      (.leaf ⟨0, 255, 82, 38, 82, 68270⟩)
      (.splitD 64 (.leaf ⟨1, 255, 40, 20, 40, 68270⟩) (.leaf ⟨1, 191, 40, 20, 40, 68270⟩)))
    (.splitW 43
      (.leaf ⟨1, 127, 82, 38, 82, 68270⟩)
      (.splitD 192
        (.splitW 64 (.leaf ⟨1, 127, 40, 20, 40, 68270⟩) (.leaf ⟨2, 127, 19, 9, 19, 68270⟩))
        (.splitW 64
          (.leaf ⟨2, 63, 40, 20, 40, 68270⟩)
          (.splitD 224
            (.leaf ⟨3, 63, 19, 9, 19, 68270⟩)
            (.splitW 74 (.leaf ⟨5, 31, 19, 9, 19, 68270⟩) (.leaf ⟨7, 31, 9, 4, 9, 68270⟩))))))

private lemma endSeven15 : feasible cell15 .large 33360000000000000 := by
  refine feasible_of_decoupled path15 ep0_endSeven15 tree_endSeven15 ready15 ?_ ?_
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endEight15 : BoxLeaf := ⟨0, 252, 84, 39, 84, 68270⟩
private def tree_endEight15 : BoxTree :=
  .splitD 126
    (.splitW 43
      (.splitD 63 (.leaf ⟨0, 251, 82, 38, 82, 68270⟩) (.leaf ⟨0, 188, 82, 38, 82, 68270⟩))
      (.splitD 63 (.leaf ⟨1, 251, 40, 20, 40, 68270⟩) (.leaf ⟨1, 188, 40, 20, 40, 68270⟩)))
    (.splitW 43
      (.leaf ⟨1, 125, 82, 38, 82, 68270⟩)
      (.splitD 189
        (.splitW 64 (.leaf ⟨1, 125, 40, 20, 40, 68270⟩) (.leaf ⟨2, 125, 19, 9, 19, 68270⟩))
        (.splitW 64
          (.leaf ⟨2, 62, 40, 20, 40, 68270⟩)
          (.splitD 221
            (.leaf ⟨3, 62, 19, 9, 19, 68270⟩)
            (.splitW 74 (.leaf ⟨5, 30, 19, 9, 19, 68270⟩) (.leaf ⟨7, 30, 9, 4, 9, 68270⟩))))))

private lemma endEight15 : feasible cell15 (.custom 8 1 2) 36950000000000000 := by
  refine feasible_of_decoupled path15 ep0_endEight15 tree_endEight15 ready15 ?_ ?_
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endShort15 : BoxLeaf := ⟨0, 256, 80, 39, 80, 68270⟩
private def tree_endShort15 : BoxTree :=
  .splitD 128
    (.splitW 41 (.leaf ⟨0, 255, 78, 38, 78, 68270⟩) (.leaf ⟨1, 255, 38, 19, 38, 68270⟩))
    (.splitW 41
      (.leaf ⟨1, 127, 78, 38, 78, 68270⟩)
      (.splitD 192
        (.splitW 61 (.leaf ⟨1, 127, 38, 19, 38, 68270⟩) (.leaf ⟨2, 127, 18, 9, 18, 68270⟩))
        (.splitW 61
          (.leaf ⟨2, 63, 38, 19, 38, 68270⟩)
          (.splitD 224 (.leaf ⟨3, 63, 18, 9, 18, 68270⟩) (.leaf ⟨5, 31, 18, 9, 18, 68270⟩)))))

private lemma endShort15 : feasible cell15 (.custom 7 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path15 ep0_endShort15 tree_endShort15 ready15 ?_ ?_
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endNine15 : BoxLeaf := ⟨0, 248, 80, 39, 80, 68270⟩
private def tree_endNine15 : BoxTree :=
  .splitD 124
    (.splitW 41
      (.splitD 62 (.leaf ⟨0, 247, 78, 38, 78, 68270⟩) (.leaf ⟨1, 185, 78, 38, 78, 68270⟩))
      (.leaf ⟨1, 247, 38, 19, 38, 68270⟩))
    (.splitW 41
      (.leaf ⟨1, 123, 78, 38, 78, 68270⟩)
      (.splitD 186
        (.splitW 61 (.leaf ⟨1, 123, 38, 19, 38, 68270⟩) (.leaf ⟨2, 123, 18, 9, 18, 68270⟩))
        (.splitW 61
          (.leaf ⟨2, 61, 38, 19, 38, 68270⟩)
          (.splitD 217 (.leaf ⟨3, 61, 18, 9, 18, 68270⟩) (.leaf ⟨5, 30, 18, 9, 18, 68270⟩)))))

private lemma endNine15 : feasible cell15 (.custom 9 2 3) 45650000000000000 := by
  refine feasible_of_decoupled path15 ep0_endNine15 tree_endNine15 ready15 ?_ ?_
  · unfold path15
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding15 : Funding cell15 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall15
  endFive := fun _ _ => endFive15
  endSeven := fun _ _ => endSeven15
  endEight := fun _ _ => endEight15
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell15.hi) h)
  endShort := fun _ _ => endShort15
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell15.hi) h)
  endNine := fun _ _ => endNine15
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell15.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell15.hi) h)
  midSeven := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  midNine := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell15.hi) h)

end Koala7039
