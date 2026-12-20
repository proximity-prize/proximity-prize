import ProximityPrize.SubmissionLower.Cell7039W9
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready9 : ∀ s ∈ path9, ready cell9 s := by
  intro s hs
  simp only [path9, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof9stage0, by decide +kernel⟩
  · exact ⟨proof9stage1, by decide +kernel⟩
  · exact ⟨proof9stage2, by decide +kernel⟩
  · exact ⟨proof9stage3, by decide +kernel⟩
  · exact ⟨proof9stage4, by decide +kernel⟩
  · exact ⟨proof9stage5, by decide +kernel⟩
  · exact ⟨proof9stage6, by decide +kernel⟩
  · exact ⟨proof9stage7, by decide +kernel⟩
  · exact ⟨proof9stage8, by decide +kernel⟩

private lemma lowTwo9 : feasible cell9 .four 52500000000000000 := by
  refine ⟨path9, ready9, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path9
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lowThree9 : feasible cell9 (.custom 7 2 3) 67700000000000000 := by
  refine ⟨path9, ready9, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path9
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding9 : Funding cell9 where
  separated := by decide +kernel
  lowTwo := fun _ _ => lowTwo9
  lowThree := fun _ _ => lowThree9
  midSmall := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell9.hi) h)
  midLarge := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell9.hi) h)
  midThree := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell9.hi) h)
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell9.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell9.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell9.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell9.hi) h)

end Koala7039
