import ProximityPrize.SubmissionLower.Cell7039W17
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready17 : ∀ s ∈ path17, ready cell17 s := by
  intro s hs
  simp only [path17, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof17stage0, by decide +kernel⟩
  · exact ⟨proof17stage1, by decide +kernel⟩
  · exact ⟨proof17stage2, by decide +kernel⟩
  · exact ⟨proof17stage3, by decide +kernel⟩
  · exact ⟨proof17stage4, by decide +kernel⟩
  · exact ⟨proof17stage5, by decide +kernel⟩
  · exact ⟨proof17stage6, by decide +kernel⟩
  · exact ⟨proof17stage7, by decide +kernel⟩
  · exact ⟨proof17stage8, by decide +kernel⟩
  · exact ⟨proof17stage9, by decide +kernel⟩
  · exact ⟨proof17stage10, by decide +kernel⟩

private def ep0_endSmall17 : BoxLeaf := ⟨0, 286, 86, 40, 86, 46885⟩
private def tree_endSmall17 : BoxTree :=
  .splitD 132
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 285, 84, 39, 84, 46885⟩) (.leaf ⟨0, 219, 84, 39, 84, 46885⟩))
      (.splitD 66 (.leaf ⟨1, 285, 42, 21, 42, 46885⟩) (.leaf ⟨1, 219, 42, 21, 42, 46885⟩)))
    (.splitW 43
      (.splitD 198 (.leaf ⟨0, 153, 84, 39, 84, 46885⟩) (.leaf ⟨1, 87, 84, 39, 84, 46885⟩))
      (.splitD 198
        (.splitW 64
          (.leaf ⟨1, 153, 42, 21, 42, 46885⟩)
          (.splitD 165 (.leaf ⟨1, 153, 21, 10, 21, 46885⟩) (.leaf ⟨2, 120, 21, 10, 21, 46885⟩)))
        (.splitW 64
          (.leaf ⟨1, 87, 42, 21, 42, 46885⟩)
          (.splitD 231
            (.splitW 75 (.leaf ⟨2, 87, 21, 10, 21, 46885⟩) (.leaf ⟨4, 87, 10, 5, 10, 46885⟩))
            (.splitW 75 (.leaf ⟨3, 54, 21, 10, 21, 46885⟩) (.leaf ⟨5, 54, 10, 5, 10, 46885⟩))))))

private lemma endSmall17 : feasible cell17 .small 22570000000000000 := by
  refine feasible_of_decoupled path17 ep0_endSmall17 tree_endSmall17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endFive17 : BoxLeaf := ⟨0, 270, 86, 40, 86, 46885⟩
private def tree_endFive17 : BoxTree :=
  .splitD 132
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 269, 84, 39, 84, 46885⟩) (.leaf ⟨0, 203, 84, 39, 84, 46885⟩))
      (.splitD 66 (.leaf ⟨1, 269, 42, 21, 42, 46885⟩) (.leaf ⟨1, 203, 42, 21, 42, 46885⟩)))
    (.splitW 43
      (.splitD 198 (.leaf ⟨1, 137, 84, 39, 84, 46885⟩) (.leaf ⟨1, 71, 71, 39, 84, 46885⟩))
      (.splitD 198
        (.splitW 64
          (.leaf ⟨1, 137, 42, 21, 42, 46885⟩)
          (.splitD 165 (.leaf ⟨2, 137, 21, 10, 21, 46885⟩) (.leaf ⟨2, 104, 21, 10, 21, 46885⟩)))
        (.splitW 64
          (.leaf ⟨1, 71, 42, 21, 42, 46885⟩)
          (.splitD 231
            (.splitW 75 (.leaf ⟨3, 71, 21, 10, 21, 46885⟩) (.leaf ⟨4, 71, 10, 5, 10, 46885⟩))
            (.splitW 75 (.leaf ⟨4, 38, 21, 10, 21, 46885⟩) (.leaf ⟨6, 38, 10, 5, 10, 46885⟩))))))

private lemma endFive17 : feasible cell17 .wide 29760000000000000 := by
  refine feasible_of_decoupled path17 ep0_endFive17 tree_endFive17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSeven17 : BoxLeaf := ⟨0, 262, 86, 40, 86, 46885⟩
private def tree_endSeven17 : BoxTree :=
  .splitD 131
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 261, 84, 39, 84, 46885⟩) (.leaf ⟨0, 195, 84, 39, 84, 46885⟩))
      (.splitD 66 (.leaf ⟨1, 261, 42, 21, 42, 46885⟩) (.leaf ⟨1, 195, 42, 21, 42, 46885⟩)))
    (.splitW 43
      (.splitD 197 (.leaf ⟨1, 130, 84, 39, 84, 46885⟩) (.leaf ⟨1, 64, 64, 39, 84, 46885⟩))
      (.splitD 197
        (.splitW 64
          (.leaf ⟨1, 130, 42, 21, 42, 46885⟩)
          (.splitD 164 (.leaf ⟨2, 130, 21, 10, 21, 46885⟩) (.leaf ⟨2, 97, 21, 10, 21, 46885⟩)))
        (.splitW 64
          (.leaf ⟨1, 64, 42, 21, 42, 46885⟩)
          (.splitD 230
            (.splitW 75 (.leaf ⟨3, 64, 21, 10, 21, 46885⟩) (.leaf ⟨4, 64, 10, 5, 10, 46885⟩))
            (.splitW 75 (.leaf ⟨4, 31, 21, 10, 21, 46885⟩) (.leaf ⟨6, 31, 10, 5, 10, 46885⟩))))))

private lemma endSeven17 : feasible cell17 .large 33360000000000000 := by
  refine feasible_of_decoupled path17 ep0_endSeven17 tree_endSeven17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateEight17 : BoxLeaf := ⟨0, 258, 86, 40, 86, 46885⟩
private def tree_lateEight17 : BoxTree :=
  .splitD 129
    (.splitW 43
      (.splitD 65 (.leaf ⟨0, 257, 84, 39, 84, 46885⟩) (.leaf ⟨0, 192, 84, 39, 84, 46885⟩))
      (.splitD 65 (.leaf ⟨1, 257, 42, 21, 42, 46885⟩) (.leaf ⟨1, 192, 42, 21, 42, 46885⟩)))
    (.splitW 43
      (.splitD 194 (.leaf ⟨1, 128, 84, 39, 84, 46885⟩) (.leaf ⟨1, 63, 63, 39, 84, 46885⟩))
      (.splitD 194
        (.splitW 64
          (.leaf ⟨1, 128, 42, 21, 42, 46885⟩)
          (.splitD 162 (.leaf ⟨2, 128, 21, 10, 21, 46885⟩) (.leaf ⟨2, 95, 21, 10, 21, 46885⟩)))
        (.splitW 64
          (.leaf ⟨1, 63, 42, 21, 42, 46885⟩)
          (.splitD 226
            (.splitW 75 (.leaf ⟨3, 63, 21, 10, 21, 46885⟩) (.leaf ⟨4, 63, 10, 5, 10, 46885⟩))
            (.splitW 75 (.leaf ⟨4, 31, 21, 10, 21, 46885⟩) (.leaf ⟨6, 31, 10, 5, 10, 46885⟩))))))

private lemma lateEight17 : feasible cell17 (.custom 8 1 2) 35730000000000000 := by
  refine feasible_of_decoupled path17 ep0_lateEight17 tree_lateEight17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endShort17 : BoxLeaf := ⟨0, 262, 82, 40, 82, 46885⟩
private def tree_endShort17 : BoxTree :=
  .splitD 131
    (.splitW 42
      (.splitD 66 (.leaf ⟨0, 261, 80, 39, 80, 46885⟩) (.leaf ⟨0, 195, 80, 39, 80, 46885⟩))
      (.splitD 66 (.leaf ⟨1, 261, 39, 19, 39, 46885⟩) (.leaf ⟨1, 195, 39, 19, 39, 46885⟩)))
    (.splitW 42
      (.splitD 197 (.leaf ⟨1, 130, 80, 39, 80, 46885⟩) (.leaf ⟨1, 64, 64, 39, 80, 46885⟩))
      (.splitD 197
        (.splitW 62
          (.leaf ⟨1, 130, 39, 19, 39, 46885⟩)
          (.splitD 164 (.leaf ⟨2, 130, 19, 9, 19, 46885⟩) (.leaf ⟨2, 97, 19, 9, 19, 46885⟩)))
        (.splitW 62
          (.leaf ⟨2, 64, 39, 19, 39, 46885⟩)
          (.splitD 230
            (.splitW 72 (.leaf ⟨4, 64, 19, 9, 19, 46885⟩) (.leaf ⟨5, 64, 9, 4, 9, 46885⟩))
            (.splitW 72 (.leaf ⟨4, 31, 19, 9, 19, 46885⟩) (.leaf ⟨6, 31, 9, 4, 9, 46885⟩))))))

private lemma endShort17 : feasible cell17 (.custom 7 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path17 ep0_endShort17 tree_endShort17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateNine17 : BoxLeaf := ⟨0, 254, 82, 40, 82, 46885⟩
private def tree_lateNine17 : BoxTree :=
  .splitD 127
    (.splitW 42
      (.splitD 64 (.leaf ⟨0, 253, 80, 39, 80, 46885⟩) (.leaf ⟨0, 189, 80, 39, 80, 46885⟩))
      (.splitD 64 (.leaf ⟨1, 253, 39, 19, 39, 46885⟩) (.leaf ⟨1, 189, 39, 19, 39, 46885⟩)))
    (.splitW 42
      (.splitD 191 (.leaf ⟨1, 126, 80, 39, 80, 46885⟩) (.leaf ⟨1, 62, 62, 39, 80, 46885⟩))
      (.splitD 191
        (.splitW 62 (.leaf ⟨1, 126, 39, 19, 39, 46885⟩) (.leaf ⟨2, 126, 19, 9, 19, 46885⟩))
        (.splitW 62
          (.leaf ⟨2, 62, 39, 19, 39, 46885⟩)
          (.splitD 223
            (.leaf ⟨4, 62, 19, 9, 19, 46885⟩)
            (.splitW 72 (.leaf ⟨4, 30, 19, 9, 19, 46885⟩) (.leaf ⟨6, 30, 9, 4, 9, 46885⟩))))))

private lemma lateNine17 : feasible cell17 (.custom 9 2 3) 42210000000000000 := by
  refine feasible_of_decoupled path17 ep0_lateNine17 tree_lateNine17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_midLong17 : BoxLeaf := ⟨0, 246, 82, 40, 82, 46885⟩
private def tree_midLong17 : BoxTree :=
  .splitD 123
    (.splitW 42
      (.splitD 62 (.leaf ⟨0, 245, 80, 39, 80, 46885⟩) (.leaf ⟨0, 183, 80, 39, 80, 46885⟩))
      (.splitD 62 (.leaf ⟨1, 245, 39, 19, 39, 46885⟩) (.leaf ⟨1, 183, 39, 19, 39, 46885⟩)))
    (.splitW 42
      (.splitD 185 (.leaf ⟨1, 122, 80, 39, 80, 46885⟩) (.leaf ⟨1, 60, 60, 39, 80, 46885⟩))
      (.splitD 185
        (.splitW 62 (.leaf ⟨1, 122, 39, 19, 39, 46885⟩) (.leaf ⟨2, 122, 19, 9, 19, 46885⟩))
        (.splitW 62
          (.leaf ⟨2, 60, 39, 19, 39, 46885⟩)
          (.splitD 216
            (.leaf ⟨4, 60, 19, 9, 19, 46885⟩)
            (.splitW 72 (.leaf ⟨4, 29, 19, 9, 19, 46885⟩) (.leaf ⟨6, 29, 9, 4, 9, 46885⟩))))))

private lemma midLong17 : feasible cell17 (.custom 11 2 3) 51560000000000000 := by
  refine feasible_of_decoupled path17 ep0_midLong17 tree_midLong17 ready17 ?_ ?_
  · unfold path17
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding17 : Funding cell17 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall17
  endFive := fun _ _ => endFive17
  endSeven := fun _ _ => endSeven17
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight17
  endShort := fun _ _ => endShort17
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell17.hi) h)
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine17
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell17.hi) h)
  midSeven := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2900) h)
  midNine := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2900) h)
  midLong := fun _ _ => midLong17

end Koala7039
