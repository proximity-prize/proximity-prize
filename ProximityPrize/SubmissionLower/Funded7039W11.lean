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
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof11stage0, by decide +kernel⟩
  · exact ⟨proof11stage1, by decide +kernel⟩
  · exact ⟨proof11stage2, by decide +kernel⟩
  · exact ⟨proof11stage3, by decide +kernel⟩
  · exact ⟨proof11stage4, by decide +kernel⟩
  · exact ⟨proof11stage5, by decide +kernel⟩
  · exact ⟨proof11stage6, by decide +kernel⟩
  · exact ⟨proof11stage7, by decide +kernel⟩
  · exact ⟨proof11stage8, by decide +kernel⟩

private lemma midSmall11 : feasible cell11 .small 31200000000000000 := by
  refine ⟨path11, ready11, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path11
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma midLarge11 : feasible cell11 .six 41000000000000000 := by
  refine ⟨path11, ready11, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path11
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma midThree11 : feasible cell11 (.custom 8 2 3) 55500000000000000 := by
  refine ⟨path11, ready11, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path11
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding11 : Funding cell11 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell11.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell11.lo ≤ 2600) h)
  midSmall := fun _ _ => midSmall11
  midLarge := fun _ _ => midLarge11
  midThree := fun _ _ => midThree11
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

end Koala7039
