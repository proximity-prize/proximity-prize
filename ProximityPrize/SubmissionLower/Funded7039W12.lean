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
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof12stage0, by decide +kernel⟩
  · exact ⟨proof12stage1, by decide +kernel⟩
  · exact ⟨proof12stage2, by decide +kernel⟩
  · exact ⟨proof12stage3, by decide +kernel⟩
  · exact ⟨proof12stage4, by decide +kernel⟩
  · exact ⟨proof12stage5, by decide +kernel⟩
  · exact ⟨proof12stage6, by decide +kernel⟩
  · exact ⟨proof12stage7, by decide +kernel⟩
  · exact ⟨proof12stage8, by decide +kernel⟩
  · exact ⟨proof12stage9, by decide +kernel⟩

private lemma endSmall12 : feasible cell12 .small 22000000000000000 := by
  refine ⟨path12, ready12, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endFive12 : feasible cell12 .wide 28100000000000000 := by
  refine ⟨path12, ready12, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSeven12 : feasible cell12 .large 30900000000000000 := by
  refine ⟨path12, ready12, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endEight12 : feasible cell12 (.custom 8 1 2) 33170000000000000 := by
  refine ⟨path12, ready12, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endShort12 : feasible cell12 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨path12, ready12, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endNine12 : feasible cell12 (.custom 9 2 3) 41060000000000000 := by
  refine ⟨path12, ready12, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding12 : Funding cell12 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell12.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell12.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell12.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell12.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell12.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall12
  endFive := fun _ _ => endFive12
  endSeven := fun _ _ => endSeven12
  endEight := fun _ _ => endEight12
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell12.hi) h)
  endShort := fun _ _ => endShort12
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)
  endNine := fun _ _ => endNine12
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell12.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)

end Koala7039
