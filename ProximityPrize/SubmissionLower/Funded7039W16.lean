import ProximityPrize.SubmissionLower.Cell7039W16
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready16 : ∀ s ∈ path16, ready cell16 s := by
  intro s hs
  simp only [path16, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof16stage0, by decide +kernel⟩
  · exact ⟨proof16stage1, by decide +kernel⟩
  · exact ⟨proof16stage2, by decide +kernel⟩
  · exact ⟨proof16stage3, by decide +kernel⟩
  · exact ⟨proof16stage4, by decide +kernel⟩
  · exact ⟨proof16stage5, by decide +kernel⟩
  · exact ⟨proof16stage6, by decide +kernel⟩
  · exact ⟨proof16stage7, by decide +kernel⟩
  · exact ⟨proof16stage8, by decide +kernel⟩
  · exact ⟨proof16stage9, by decide +kernel⟩

private def ep0_endSmall16 : BoxLeaf := ⟨0, 283, 85, 39, 85, 61168⟩
private def tree_endSmall16 : BoxTree :=
  .splitD 131
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 282, 83, 38, 83, 61168⟩) (.leaf ⟨0, 216, 83, 38, 83, 61168⟩))
      (.splitD 66 (.leaf ⟨1, 282, 41, 20, 41, 61168⟩) (.leaf ⟨1, 216, 41, 20, 41, 61168⟩)))
    (.splitW 43
      (.leaf ⟨1, 151, 83, 38, 83, 61168⟩)
      (.splitD 197
        (.splitW 64 (.leaf ⟨1, 151, 41, 20, 41, 61168⟩) (.leaf ⟨2, 151, 20, 10, 20, 61168⟩))
        (.splitW 64
          (.leaf ⟨1, 85, 41, 20, 41, 61168⟩)
          (.splitD 230
            (.splitW 75 (.leaf ⟨2, 85, 20, 10, 20, 61168⟩) (.leaf ⟨3, 85, 9, 4, 9, 61168⟩))
            (.splitW 75 (.leaf ⟨3, 52, 20, 10, 20, 61168⟩) (.leaf ⟨4, 52, 9, 4, 9, 61168⟩))))))

private lemma endSmall16 : feasible cell16 .small 22570000000000000 := by
  refine feasible_of_decoupled path16 ep0_endSmall16 tree_endSmall16 ready16 ?_ ?_
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endFive16 : BoxLeaf := ⟨0, 267, 85, 39, 85, 61168⟩
private def tree_endFive16 : BoxTree :=
  .splitD 131
    (.splitW 43
      (.splitD 66 (.leaf ⟨0, 266, 83, 38, 83, 61168⟩) (.leaf ⟨0, 200, 83, 38, 83, 61168⟩))
      (.splitD 66 (.leaf ⟨1, 266, 41, 20, 41, 61168⟩) (.leaf ⟨1, 200, 41, 20, 41, 61168⟩)))
    (.splitW 43
      (.splitD 197 (.leaf ⟨1, 135, 83, 38, 83, 61168⟩) (.leaf ⟨1, 69, 69, 38, 83, 61168⟩))
      (.splitD 197
        (.splitW 64
          (.leaf ⟨1, 135, 41, 20, 41, 61168⟩)
          (.splitD 164 (.leaf ⟨2, 135, 20, 10, 20, 61168⟩) (.leaf ⟨2, 102, 20, 10, 20, 61168⟩)))
        (.splitW 64
          (.leaf ⟨1, 69, 41, 20, 41, 61168⟩)
          (.splitD 230
            (.splitW 75 (.leaf ⟨3, 69, 20, 10, 20, 61168⟩) (.leaf ⟨3, 69, 9, 4, 9, 61168⟩))
            (.splitW 75 (.leaf ⟨3, 36, 20, 10, 20, 61168⟩) (.leaf ⟨5, 36, 9, 4, 9, 61168⟩))))))

private lemma endFive16 : feasible cell16 .wide 29760000000000000 := by
  refine feasible_of_decoupled path16 ep0_endFive16 tree_endFive16 ready16 ?_ ?_
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endSeven16 : BoxLeaf := ⟨0, 259, 85, 39, 85, 61168⟩
private def tree_endSeven16 : BoxTree :=
  .splitD 130
    (.splitW 43
      (.splitD 65 (.leaf ⟨0, 258, 83, 38, 83, 61168⟩) (.leaf ⟨0, 193, 83, 38, 83, 61168⟩))
      (.splitD 65 (.leaf ⟨1, 258, 41, 20, 41, 61168⟩) (.leaf ⟨1, 193, 41, 20, 41, 61168⟩)))
    (.splitW 43
      (.splitD 195 (.leaf ⟨1, 128, 83, 38, 83, 61168⟩) (.leaf ⟨1, 63, 63, 38, 83, 61168⟩))
      (.splitD 195
        (.splitW 64
          (.leaf ⟨1, 128, 41, 20, 41, 61168⟩)
          (.splitD 163 (.leaf ⟨2, 128, 20, 10, 20, 61168⟩) (.leaf ⟨2, 95, 20, 10, 20, 61168⟩)))
        (.splitW 64
          (.leaf ⟨1, 63, 41, 20, 41, 61168⟩)
          (.splitD 227
            (.splitW 75 (.leaf ⟨3, 63, 20, 10, 20, 61168⟩) (.leaf ⟨4, 63, 9, 4, 9, 61168⟩))
            (.splitW 75 (.leaf ⟨3, 31, 20, 10, 20, 61168⟩) (.leaf ⟨6, 31, 9, 4, 9, 61168⟩))))))

private lemma endSeven16 : feasible cell16 .large 33360000000000000 := by
  refine feasible_of_decoupled path16 ep0_endSeven16 tree_endSeven16 ready16 ?_ ?_
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateEight16 : BoxLeaf := ⟨0, 255, 85, 39, 85, 61168⟩
private def tree_lateEight16 : BoxTree :=
  .splitD 128
    (.splitW 43
      (.splitD 64 (.leaf ⟨0, 254, 83, 38, 83, 61168⟩) (.leaf ⟨0, 190, 83, 38, 83, 61168⟩))
      (.splitD 64 (.leaf ⟨1, 254, 41, 20, 41, 61168⟩) (.leaf ⟨1, 190, 41, 20, 41, 61168⟩)))
    (.splitW 43
      (.splitD 192 (.leaf ⟨1, 126, 83, 38, 83, 61168⟩) (.leaf ⟨1, 62, 62, 38, 83, 61168⟩))
      (.splitD 192
        (.splitW 64
          (.leaf ⟨1, 126, 41, 20, 41, 61168⟩)
          (.splitD 160 (.leaf ⟨2, 126, 20, 10, 20, 61168⟩) (.leaf ⟨2, 94, 20, 10, 20, 61168⟩)))
        (.splitW 64
          (.leaf ⟨2, 62, 41, 20, 41, 61168⟩)
          (.splitD 224
            (.splitW 75 (.leaf ⟨3, 62, 20, 10, 20, 61168⟩) (.leaf ⟨4, 62, 9, 4, 9, 61168⟩))
            (.splitW 75 (.leaf ⟨3, 30, 20, 10, 20, 61168⟩) (.leaf ⟨6, 30, 9, 4, 9, 61168⟩))))))

private lemma lateEight16 : feasible cell16 (.custom 8 1 2) 35730000000000000 := by
  refine feasible_of_decoupled path16 ep0_lateEight16 tree_lateEight16 ready16 ?_ ?_
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_endShort16 : BoxLeaf := ⟨0, 259, 81, 39, 81, 61168⟩
private def tree_endShort16 : BoxTree :=
  .splitD 130
    (.splitW 41
      (.splitD 65 (.leaf ⟨0, 258, 79, 38, 79, 61168⟩) (.leaf ⟨0, 193, 79, 38, 79, 61168⟩))
      (.splitD 65 (.leaf ⟨1, 258, 39, 19, 39, 61168⟩) (.leaf ⟨1, 193, 39, 19, 39, 61168⟩)))
    (.splitW 41
      (.splitD 195 (.leaf ⟨1, 128, 79, 38, 79, 61168⟩) (.leaf ⟨1, 63, 63, 38, 79, 61168⟩))
      (.splitD 195
        (.splitW 61 (.leaf ⟨1, 128, 39, 19, 39, 61168⟩) (.leaf ⟨2, 128, 19, 9, 19, 61168⟩))
        (.splitW 61
          (.leaf ⟨2, 63, 39, 19, 39, 61168⟩)
          (.splitD 227
            (.leaf ⟨3, 63, 19, 9, 19, 61168⟩)
            (.splitW 71 (.leaf ⟨3, 31, 19, 9, 19, 61168⟩) (.leaf ⟨6, 31, 9, 4, 9, 61168⟩))))))

private lemma endShort16 : feasible cell16 (.custom 7 2 3) 41280000000000000 := by
  refine feasible_of_decoupled path16 ep0_endShort16 tree_endShort16 ready16 ?_ ?_
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lateNine16 : BoxLeaf := ⟨0, 251, 81, 39, 81, 61168⟩
private def tree_lateNine16 : BoxTree :=
  .splitD 126
    (.splitW 41
      (.splitD 63 (.leaf ⟨0, 250, 79, 38, 79, 61168⟩) (.leaf ⟨0, 187, 79, 38, 79, 61168⟩))
      (.splitD 63 (.leaf ⟨1, 250, 39, 19, 39, 61168⟩) (.leaf ⟨1, 187, 39, 19, 39, 61168⟩)))
    (.splitW 41
      (.leaf ⟨1, 124, 79, 38, 79, 61168⟩)
      (.splitD 189
        (.splitW 61 (.leaf ⟨1, 124, 39, 19, 39, 61168⟩) (.leaf ⟨2, 124, 19, 9, 19, 61168⟩))
        (.splitW 61
          (.leaf ⟨2, 61, 39, 19, 39, 61168⟩)
          (.splitD 220
            (.leaf ⟨3, 61, 19, 9, 19, 61168⟩)
            (.splitW 71 (.leaf ⟨3, 30, 19, 9, 19, 61168⟩) (.leaf ⟨6, 30, 9, 4, 9, 61168⟩))))))

private lemma lateNine16 : feasible cell16 (.custom 9 2 3) 42210000000000000 := by
  refine feasible_of_decoupled path16 ep0_lateNine16 tree_lateNine16 ready16 ?_ ?_
  · unfold path16
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding16 : Funding cell16 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall16
  endFive := fun _ _ => endFive16
  endSeven := fun _ _ => endSeven16
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight16
  endShort := fun _ _ => endShort16
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell16.hi) h)
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine16
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell16.hi) h)
  midSeven := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2900) h)
  midNine := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2900) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell16.hi) h)

end Koala7039
