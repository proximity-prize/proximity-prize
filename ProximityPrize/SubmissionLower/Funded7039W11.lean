import ProximityPrize.SubmissionLower.Cell7039W11
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready11 : ∀ s ∈ path11, ready cell11 s := by
  intro s hs
  simp only [path11, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof11stage0, by decide +kernel⟩
  · exact ⟨proof11stage1, by decide +kernel⟩
  · exact ⟨proof11stage2, by decide +kernel⟩
  · exact ⟨proof11stage3, by decide +kernel⟩
  · exact ⟨proof11stage4, by decide +kernel⟩
  · exact ⟨proof11stage5, by decide +kernel⟩

private def ep0_lowTwo11 : BoxLeaf := ⟨0, 266, 82, 38, 82, 84659⟩
private def tree_lowTwo11 : BoxTree :=
  .splitD 133
    (.splitW 42
      (.splitD 67 (.leaf ⟨0, 265, 80, 37, 80, 84659⟩) (.leaf ⟨0, 198, 80, 37, 80, 84659⟩))
      (.splitD 67 (.leaf ⟨0, 265, 39, 19, 39, 84659⟩) (.leaf ⟨0, 198, 39, 19, 39, 84659⟩)))
    (.splitW 42
      (.splitD 200 (.leaf ⟨0, 132, 80, 37, 80, 84659⟩) (.leaf ⟨0, 65, 65, 37, 80, 84659⟩))
      (.splitD 200
        (.splitW 62
          (.leaf ⟨1, 132, 39, 19, 39, 84659⟩)
          (.splitD 167
            (.leaf ⟨2, 132, 19, 9, 19, 84659⟩)
            (.splitW 72 (.leaf ⟨2, 98, 19, 9, 19, 84659⟩) (.leaf ⟨2, 98, 9, 4, 9, 84659⟩))))
        (.splitW 62
          (.splitD 233 (.leaf ⟨1, 65, 39, 19, 39, 84659⟩) (.leaf ⟨2, 32, 32, 19, 39, 84659⟩))
          (.splitD 233
            (.splitW 72 (.leaf ⟨2, 65, 19, 9, 19, 84659⟩) (.leaf ⟨4, 65, 9, 4, 9, 84659⟩))
            (.splitW 72
              (.leaf ⟨3, 32, 19, 9, 19, 84659⟩)
              (.splitD 250 (.leaf ⟨5, 32, 9, 4, 9, 84659⟩) (.leaf ⟨5, 15, 9, 4, 9, 84659⟩)))))))

private lemma lowTwo11 : feasible cell11 .four 54660000000000000 := by
  refine feasible_of_decoupled path11 ep0_lowTwo11 tree_lowTwo11 ready11 ?_ ?_
  · unfold path11
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

private def ep0_lowThree11 : BoxLeaf := ⟨0, 251, 77, 38, 77, 84659⟩
private def tree_lowThree11 : BoxTree :=
  .splitD 126
    (.splitW 39
      (.splitD 63 (.leaf ⟨0, 250, 75, 37, 75, 84659⟩) (.leaf ⟨0, 187, 75, 37, 75, 84659⟩))
      (.splitD 63 (.leaf ⟨0, 250, 37, 18, 37, 84659⟩) (.leaf ⟨1, 187, 37, 18, 37, 84659⟩)))
    (.splitW 39
      (.splitD 189 (.leaf ⟨0, 124, 75, 37, 75, 84659⟩) (.leaf ⟨0, 61, 61, 37, 75, 84659⟩))
      (.splitD 189
        (.splitW 58
          (.leaf ⟨1, 124, 37, 18, 37, 84659⟩)
          (.splitD 158 (.leaf ⟨2, 124, 18, 9, 18, 84659⟩) (.leaf ⟨2, 92, 18, 9, 18, 84659⟩)))
        (.splitW 58
          (.leaf ⟨1, 61, 37, 18, 37, 84659⟩)
          (.splitD 220
            (.splitW 68 (.leaf ⟨2, 61, 18, 9, 18, 84659⟩) (.leaf ⟨4, 61, 8, 4, 8, 84659⟩))
            (.splitW 68 (.leaf ⟨3, 30, 18, 9, 18, 84659⟩) (.leaf ⟨5, 30, 8, 4, 8, 84659⟩))))))

private lemma lowThree11 : feasible cell11 (.custom 7 2 3) 70060000000000000 := by
  refine feasible_of_decoupled path11 ep0_lowThree11 tree_lowThree11 ready11 ?_ ?_
  · unfold path11
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding11 : Funding cell11 where
  separated := by decide +kernel
  lowTwo := fun _ _ => lowTwo11
  lowThree := fun _ _ => lowThree11
  midSmall := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell11.hi) h)
  midLarge := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell11.hi) h)
  midThree := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell11.hi) h)
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell11.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell11.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell11.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell11.hi) h)
  midSeven := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell11.hi) h)
  midNine := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell11.hi) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell11.hi) h)

end Koala7039
