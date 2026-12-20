import ProximityPrize.SubmissionLower.Cell7039W8
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready8 : ∀ s ∈ path8, ready cell8 s := by
  intro s hs
  simp only [path8, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof8stage0, by decide +kernel⟩
  · exact ⟨proof8stage1, by decide +kernel⟩
  · exact ⟨proof8stage2, by decide +kernel⟩
  · exact ⟨proof8stage3, by decide +kernel⟩
  · exact ⟨proof8stage4, by decide +kernel⟩
  · exact ⟨proof8stage5, by decide +kernel⟩
  · exact ⟨proof8stage6, by decide +kernel⟩
  · exact ⟨proof8stage7, by decide +kernel⟩

private lemma lowTwo8 : feasible cell8 .four 52500000000000000 := by
  refine ⟨path8, ready8, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path8
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lowThree8 : feasible cell8 (.custom 7 2 3) 67700000000000000 := by
  refine ⟨path8, ready8, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path8
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding8 : Funding cell8 where
  separated := by decide +kernel
  lowTwo := fun _ _ => lowTwo8
  lowThree := fun _ _ => lowThree8
  midSmall := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell8.hi) h)
  midLarge := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell8.hi) h)
  midThree := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell8.hi) h)
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell8.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell8.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell8.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell8.hi) h)

end Koala7039
