import ProximityPrize.SubmissionLower.Cell7039W12
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready12 : ∀ s ∈ path12, ready cell12 s := by
  intro s hs
  simp only [path12, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof12stage0, by decide +kernel⟩
  · exact ⟨proof12stage1, by decide +kernel⟩
  · exact ⟨proof12stage2, by decide +kernel⟩
  · exact ⟨proof12stage3, by decide +kernel⟩
  · exact ⟨proof12stage4, by decide +kernel⟩
  · exact ⟨proof12stage5, by decide +kernel⟩
  · exact ⟨proof12stage6, by decide +kernel⟩

private def ep0_lowTwo12 : BoxLeaf := ⟨0, 274, 85, 39, 85, 122084⟩
private def tree_lowTwo12 : BoxTree :=
  .splitD 137
    (.splitW 43
      (.splitD 69 (.leaf ⟨0, 273, 83, 38, 83, 122084⟩) (.leaf ⟨0, 204, 83, 38, 83, 122084⟩))
      (.splitD 69
        (.leaf ⟨0, 273, 41, 20, 41, 122084⟩)
        (.splitW 64 (.leaf ⟨0, 204, 41, 20, 41, 122084⟩) (.leaf ⟨1, 204, 20, 10, 20, 122084⟩))))
    (.splitW 43
      (.splitD 206 (.leaf ⟨0, 136, 83, 38, 83, 122084⟩) (.leaf ⟨0, 67, 67, 38, 83, 122084⟩))
      (.splitD 206
        (.splitW 64
          (.leaf ⟨1, 136, 41, 20, 41, 122084⟩)
          (.splitD 172
            (.leaf ⟨1, 136, 20, 10, 20, 122084⟩)
            (.splitW 75 (.leaf ⟨2, 101, 20, 10, 20, 122084⟩) (.leaf ⟨3, 101, 9, 4, 9, 122084⟩))))
        (.splitW 64
          (.splitD 240
            (.leaf ⟨1, 67, 41, 20, 41, 122084⟩)
            (.splitW 54 (.leaf ⟨2, 33, 33, 20, 41, 122084⟩) (.leaf ⟨2, 33, 30, 15, 30, 122084⟩)))
          (.splitD 240
            (.splitW 75
              (.leaf ⟨2, 67, 20, 10, 20, 122084⟩)
              (.splitD 223
                (.leaf ⟨4, 67, 9, 4, 9, 122084⟩)
                (.splitW 80 (.leaf ⟨5, 50, 9, 4, 9, 122084⟩) (.leaf ⟨6, 50, 4, 2, 4, 122084⟩))))
            (.splitW 75
              (.splitD 257 (.leaf ⟨3, 33, 20, 10, 20, 122084⟩) (.leaf ⟨4, 16, 16, 10, 20, 122084⟩))
              (.splitD 257
                (.splitW 80 (.leaf ⟨5, 33, 9, 4, 9, 122084⟩) (.leaf ⟨6, 33, 4, 2, 4, 122084⟩))
                (.splitW 80
                  (.leaf ⟨6, 16, 9, 4, 9, 122084⟩)
                  (.splitD 266 (.leaf ⟨7, 16, 4, 2, 4, 122084⟩) (.leaf ⟨7, 7, 4, 2, 4, 122084⟩)))))))))

private lemma lowTwo12 : feasible cell12 .four 54660000000000000 := by
  refine feasible_of_decoupled path12 ep0_lowTwo12 tree_lowTwo12 ready12 ?_ ?_
  · unfold path12
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    apply decoupledChecks_mk (by decide +kernel) (by decide +kernel)
    change treeOK cell12 .four path12 54660000000000000 1 274 2 85 tree_lowTwo12 = true
    unfold tree_lowTwo12
    refine treeOK_splitD (by decide) (by decide) ?_ ?_
    ·
      decide +kernel
    ·
      decide +kernel

private def ep0_lowThree12 : BoxLeaf := ⟨0, 259, 80, 39, 80, 122084⟩
private def tree_lowThree12 : BoxTree :=
  .splitD 130
    (.splitW 41
      (.splitD 65 (.leaf ⟨0, 258, 78, 38, 78, 122084⟩) (.leaf ⟨0, 193, 78, 38, 78, 122084⟩))
      (.splitD 65
        (.leaf ⟨0, 258, 38, 19, 38, 122084⟩)
        (.splitW 61 (.leaf ⟨1, 193, 38, 19, 38, 122084⟩) (.leaf ⟨1, 193, 18, 9, 18, 122084⟩))))
    (.splitW 41
      (.splitD 195 (.leaf ⟨0, 128, 78, 38, 78, 122084⟩) (.leaf ⟨0, 63, 63, 38, 78, 122084⟩))
      (.splitD 195
        (.splitW 61
          (.leaf ⟨1, 128, 38, 19, 38, 122084⟩)
          (.splitD 163
            (.leaf ⟨2, 128, 18, 9, 18, 122084⟩)
            (.splitW 71 (.leaf ⟨2, 95, 18, 9, 18, 122084⟩) (.leaf ⟨3, 95, 8, 4, 8, 122084⟩))))
        (.splitW 61
          (.splitD 227 (.leaf ⟨1, 63, 38, 19, 38, 122084⟩) (.leaf ⟨2, 31, 31, 19, 38, 122084⟩))
          (.splitD 227
            (.splitW 71 (.leaf ⟨3, 63, 18, 9, 18, 122084⟩) (.leaf ⟨5, 63, 8, 4, 8, 122084⟩))
            (.splitW 71
              (.leaf ⟨4, 31, 18, 9, 18, 122084⟩)
              (.splitD 243 (.leaf ⟨6, 31, 8, 4, 8, 122084⟩) (.leaf ⟨6, 15, 8, 4, 8, 122084⟩)))))))

private lemma lowThree12 : feasible cell12 (.custom 7 2 3) 70060000000000000 := by
  refine feasible_of_decoupled path12 ep0_lowThree12 tree_lowThree12 ready12 ?_ ?_
  · unfold path12
    refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel
  ·
    decide +kernel

theorem funding12 : Funding cell12 where
  separated := by decide +kernel
  lowTwo := fun _ _ => lowTwo12
  lowThree := fun _ _ => lowThree12
  midSmall := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell12.hi) h)
  midLarge := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell12.hi) h)
  midThree := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell12.hi) h)
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell12.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell12.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)
  midSeven := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell12.hi) h)
  midNine := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell12.hi) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell12.hi) h)

end Koala7039
