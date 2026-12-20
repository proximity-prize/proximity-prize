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
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof10stage0, by decide +kernel⟩
  · exact ⟨proof10stage1, by decide +kernel⟩
  · exact ⟨proof10stage2, by decide +kernel⟩
  · exact ⟨proof10stage3, by decide +kernel⟩
  · exact ⟨proof10stage4, by decide +kernel⟩
  · exact ⟨proof10stage5, by decide +kernel⟩
  · exact ⟨proof10stage6, by decide +kernel⟩
  · exact ⟨proof10stage7, by decide +kernel⟩
  · exact ⟨proof10stage8, by decide +kernel⟩

private lemma midSmall10 : feasible cell10 .small 31200000000000000 := by
  refine ⟨path10, ready10, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path10
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma midLarge10 : feasible cell10 .six 41000000000000000 := by
  refine ⟨path10, ready10, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path10
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma midThree10 : feasible cell10 (.custom 8 2 3) 55500000000000000 := by
  refine ⟨path10, ready10, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path10
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding10 : Funding cell10 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell10.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell10.lo ≤ 2600) h)
  midSmall := fun _ _ => midSmall10
  midLarge := fun _ _ => midLarge10
  midThree := fun _ _ => midThree10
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

end Koala7039
