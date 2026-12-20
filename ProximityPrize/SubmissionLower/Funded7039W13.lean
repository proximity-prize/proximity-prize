import ProximityPrize.SubmissionLower.Cell7039W13
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready13 : ∀ s ∈ path13, ready cell13 s := by
  intro s hs
  simp only [path13, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof13stage0, by decide +kernel⟩
  · exact ⟨proof13stage1, by decide +kernel⟩
  · exact ⟨proof13stage2, by decide +kernel⟩
  · exact ⟨proof13stage3, by decide +kernel⟩
  · exact ⟨proof13stage4, by decide +kernel⟩
  · exact ⟨proof13stage5, by decide +kernel⟩
  · exact ⟨proof13stage6, by decide +kernel⟩
  · exact ⟨proof13stage7, by decide +kernel⟩
  · exact ⟨proof13stage8, by decide +kernel⟩
  · exact ⟨proof13stage9, by decide +kernel⟩

private lemma endSmall13 : feasible cell13 .small 22000000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endFive13 : feasible cell13 .wide 28100000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSeven13 : feasible cell13 .large 30900000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateEight13 : feasible cell13 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endShort13 : feasible cell13 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateNine13 : feasible cell13 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding13 : Funding cell13 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall13
  endFive := fun _ _ => endFive13
  endSeven := fun _ _ => endSeven13
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight13
  endShort := fun _ _ => endShort13
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell13.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine13
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)

end Koala7039
