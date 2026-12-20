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

private lemma endSmall16 : feasible cell16 .small 22000000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endFive16 : feasible cell16 .wide 28100000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSeven16 : feasible cell16 .large 30900000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateEight16 : feasible cell16 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endShort16 : feasible cell16 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSix16 : feasible cell16 (.custom 6 2 3) 37090000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateNine16 : feasible cell16 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endLong16 : feasible cell16 (.custom 10 2 3) 42950000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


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
  endSix := fun _ _ => endSix16
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine16
  endLong := fun _ _ => endLong16

end Koala7039
