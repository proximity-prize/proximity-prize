import ProximityPrize.SubmissionLower.Cell7039W15
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready15 : ∀ s ∈ path15, ready cell15 s := by
  intro s hs
  simp only [path15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof15stage0, by decide +kernel⟩
  · exact ⟨proof15stage1, by decide +kernel⟩
  · exact ⟨proof15stage2, by decide +kernel⟩
  · exact ⟨proof15stage3, by decide +kernel⟩
  · exact ⟨proof15stage4, by decide +kernel⟩
  · exact ⟨proof15stage5, by decide +kernel⟩
  · exact ⟨proof15stage6, by decide +kernel⟩
  · exact ⟨proof15stage7, by decide +kernel⟩
  · exact ⟨proof15stage8, by decide +kernel⟩
  · exact ⟨proof15stage9, by decide +kernel⟩

private lemma endSmall15 : feasible cell15 .small 22000000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endFive15 : feasible cell15 .wide 28100000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSeven15 : feasible cell15 .large 30900000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateEight15 : feasible cell15 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endShort15 : feasible cell15 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSix15 : feasible cell15 (.custom 6 2 3) 37090000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateNine15 : feasible cell15 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endLong15 : feasible cell15 (.custom 10 2 3) 42950000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding15 : Funding cell15 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall15
  endFive := fun _ _ => endFive15
  endSeven := fun _ _ => endSeven15
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight15
  endShort := fun _ _ => endShort15
  endSix := fun _ _ => endSix15
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine15
  endLong := fun _ _ => endLong15

end Koala7039
