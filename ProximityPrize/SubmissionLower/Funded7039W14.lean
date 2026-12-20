import ProximityPrize.SubmissionLower.Cell7039W14
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
private lemma ready14 : ∀ s ∈ path14, ready cell14 s := by
  intro s hs
  simp only [path14, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof14stage0, by decide +kernel⟩
  · exact ⟨proof14stage1, by decide +kernel⟩
  · exact ⟨proof14stage2, by decide +kernel⟩
  · exact ⟨proof14stage3, by decide +kernel⟩
  · exact ⟨proof14stage4, by decide +kernel⟩
  · exact ⟨proof14stage5, by decide +kernel⟩
  · exact ⟨proof14stage6, by decide +kernel⟩
  · exact ⟨proof14stage7, by decide +kernel⟩
  · exact ⟨proof14stage8, by decide +kernel⟩
  · exact ⟨proof14stage9, by decide +kernel⟩

private lemma endSmall14 : feasible cell14 .small 22000000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endFive14 : feasible cell14 .wide 28100000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endSeven14 : feasible cell14 .large 30900000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateEight14 : feasible cell14 (.custom 8 1 2) 32400000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endShort14 : feasible cell14 (.custom 7 2 3) 37090000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateNine14 : feasible cell14 (.custom 9 2 3) 39820000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding14 : Funding cell14 where
  separated := by decide +kernel
  lowTwo := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2600) h)
  lowThree := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2600) h)
  midSmall := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2900) h)
  midLarge := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2900) h)
  midThree := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2900) h)
  endSmall := fun _ _ => endSmall14
  endFive := fun _ _ => endFive14
  endSeven := fun _ _ => endSeven14
  endEight := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 3000) h)
  lateEight := fun _ _ => lateEight14
  endShort := fun _ _ => endShort14
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)
  endNine := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 3000) h)
  lateNine := fun _ _ => lateNine14
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)

end Koala7039
