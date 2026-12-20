import ProximityPrize.SubmissionLower.Cell7039W10
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready10 : ∀ s ∈ path10, ready cell10 s := by
  intro s hs
  simp only [path10, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof10stage0, by decide +kernel⟩
  · exact ⟨proof10stage1, by decide +kernel⟩
  · exact ⟨proof10stage2, by decide +kernel⟩
  · exact ⟨proof10stage3, by decide +kernel⟩
  · exact ⟨proof10stage4, by decide +kernel⟩

private def ep0_lowTwo10 : BoxLeaf := ⟨0, 272, 84, 39, 84, 100645⟩
private def tree_lowTwo10 : BoxTree :=
  .splitD 136
    (.splitW 43
      (.leaf ⟨0, 271, 82, 38, 82, 100645⟩)
      (.splitD 68 (.leaf ⟨1, 271, 40, 20, 40, 100645⟩) (.leaf ⟨1, 203, 40, 20, 40, 100645⟩)))
    (.splitW 43
      (.leaf ⟨0, 135, 82, 38, 82, 100645⟩)
      (.splitD 204
        (.splitW 64
          (.leaf ⟨1, 135, 40, 20, 40, 100645⟩)
          (.splitD 170
            (.leaf ⟨2, 135, 19, 9, 19, 100645⟩)
            (.splitW 74 (.leaf ⟨2, 101, 19, 9, 19, 100645⟩) (.leaf ⟨3, 101, 9, 4, 9, 100645⟩))))
        (.splitW 64
          (.splitD 238 (.leaf ⟨2, 67, 40, 20, 40, 100645⟩) (.leaf ⟨2, 33, 33, 20, 40, 100645⟩))
          (.splitD 238
            (.splitW 74
              (.leaf ⟨3, 67, 19, 9, 19, 100645⟩)
              (.splitD 221 (.leaf ⟨4, 67, 9, 4, 9, 100645⟩) (.leaf ⟨4, 50, 9, 4, 9, 100645⟩)))
            (.splitW 74
              (.leaf ⟨4, 33, 19, 9, 19, 100645⟩)
              (.splitD 255
                (.splitW 79 (.leaf ⟨4, 33, 9, 4, 9, 100645⟩) (.leaf ⟨4, 33, 4, 2, 4, 100645⟩))
                (.splitW 79 (.leaf ⟨4, 16, 9, 4, 9, 100645⟩) (.leaf ⟨5, 16, 4, 2, 4, 100645⟩))))))))

private lemma lowTwo10 : feasible cell10 .four 54660000000000000 := by
  refine feasible_of_decoupled path10 ep0_lowTwo10 tree_lowTwo10 ready10 ?_ ?_
  · unfold path10
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lowThree10 : BoxLeaf := ⟨0, 254, 78, 39, 78, 100645⟩
private def tree_lowThree10 : BoxTree :=
  .splitD 127
    (.splitW 40
      (.leaf ⟨0, 253, 76, 38, 76, 100645⟩)
      (.splitD 64 (.leaf ⟨1, 253, 37, 18, 37, 100645⟩) (.leaf ⟨1, 189, 37, 18, 37, 100645⟩)))
    (.splitW 40
      (.leaf ⟨1, 126, 76, 38, 76, 100645⟩)
      (.splitD 191
        (.splitW 59
          (.leaf ⟨1, 126, 37, 18, 37, 100645⟩)
          (.splitD 159 (.leaf ⟨2, 126, 18, 9, 18, 100645⟩) (.leaf ⟨2, 94, 18, 9, 18, 100645⟩)))
        (.splitW 59
          (.leaf ⟨2, 62, 37, 18, 37, 100645⟩)
          (.splitD 223
            (.splitW 69 (.leaf ⟨3, 62, 18, 9, 18, 100645⟩) (.leaf ⟨4, 62, 8, 4, 8, 100645⟩))
            (.splitW 69 (.leaf ⟨4, 30, 18, 9, 18, 100645⟩) (.leaf ⟨4, 30, 8, 4, 8, 100645⟩))))))

private lemma lowThree10 : feasible cell10 (.custom 7 2 3) 70060000000000000 := by
  refine feasible_of_decoupled path10 ep0_lowThree10 tree_lowThree10 ready10 ?_ ?_
  · unfold path10
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding10 : Funding cell10 where
  separated := by decide +kernel
  lowTwo := fun _ _ => lowTwo10
  lowThree := fun _ _ => lowThree10
  midSmall := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell10.hi) h)
  midLarge := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell10.hi) h)
  midThree := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell10.hi) h)
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell10.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell10.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell10.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell10.hi) h)
  midSeven := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell10.hi) h)
  midNine := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell10.hi) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell10.hi) h)

end Koala7039
