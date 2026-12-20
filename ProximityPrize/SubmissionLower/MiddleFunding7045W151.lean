import ProximityPrize.SubmissionLower.MiddleDimensions7045W151
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W151 : List Stage := [
    ⟨⟨146, 199, 63, 63, 29, 48, 146⟩, 8, 3, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 36, 147⟩, 11, 5, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 26, 161⟩, 18, 8, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 16, 152⟩, 21, 20, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 145⟩, 17, 35, true⟩]

private theorem path7045W151_ready : ∀ s ∈ path7045W151, ready7045 win704651 s := by
  intro s hs
  simp only [path7045W151, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨w151_7045_stage0, by decide +kernel⟩
  · exact ⟨w151_7045_stage1, by decide +kernel⟩
  · exact ⟨w151_7045_stage2, by decide +kernel⟩
  · exact ⟨w151_7045_stage3, by decide +kernel⟩
  · exact ⟨w151_7045_stage4, by decide +kernel⟩

theorem w151_7045_plain : feasible7045 win704651 .plain 50000000000 := by
  refine ⟨path7045W151, path7045W151_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W151
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w151_7045_plain

theorem w151_7045_sizes : sizeOK7045 win704651 ∧ win704651.ones 4 = win704651.ones 5 ∧
    common (xPlan win704651) ∧ win704651.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W151pair : List Stage := [
    ⟨⟨145, 198, 62, 62, 27, 44, 131⟩, 7, 3, false⟩,
    ⟨⟨132, 180, 57, 57, 27, 33, 135⟩, 10, 4, false⟩,
    ⟨⟨136, 185, 59, 59, 27, 30, 154⟩, 15, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 21, 153⟩, 21, 8, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 16, 152⟩, 21, 9, true⟩,
    ⟨⟨114, 156, 47, 47, 18, 15, 159⟩, 18, 17, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 140⟩, 15, 25, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 154⟩, 17, 35, true⟩]

private theorem path7045W151pair_ready : ∀ s ∈ path7045W151pair, ready7045 win704651 s := by
  intro s hs
  simp only [path7045W151pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w151_7045_stage5, by decide +kernel⟩
  · exact ⟨w151_7045_stage6, by decide +kernel⟩
  · exact ⟨w151_7045_stage7, by decide +kernel⟩
  · exact ⟨w151_7045_stage8, by decide +kernel⟩
  · exact ⟨w151_7045_stage3, by decide +kernel⟩
  · exact ⟨w151_7045_stage9, by decide +kernel⟩
  · exact ⟨w151_7045_stage10, by decide +kernel⟩
  · exact ⟨w151_7045_stage11, by decide +kernel⟩

theorem w151_7045_pair : feasible7045 win704651 (.custom 1 1 2) 38400000000000000 := by
  refine ⟨path7045W151pair, path7045W151pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W151pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w151_7045_pair

private def path7045W151triad : List Stage := [
    ⟨⟨135, 184, 58, 58, 27, 43, 130⟩, 6, 3, false⟩,
    ⟨⟨132, 180, 57, 57, 27, 33, 135⟩, 10, 4, false⟩,
    ⟨⟨129, 176, 55, 55, 26, 28, 144⟩, 13, 6, false⟩,
    ⟨⟨128, 175, 54, 54, 25, 22, 160⟩, 19, 8, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 16, 152⟩, 21, 9, true⟩,
    ⟨⟨114, 156, 47, 47, 18, 15, 159⟩, 18, 17, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 140⟩, 15, 25, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 154⟩, 17, 35, true⟩]

private theorem path7045W151triad_ready : ∀ s ∈ path7045W151triad, ready7045 win704651 s := by
  intro s hs
  simp only [path7045W151triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w151_7045_stage12, by decide +kernel⟩
  · exact ⟨w151_7045_stage6, by decide +kernel⟩
  · exact ⟨w151_7045_stage13, by decide +kernel⟩
  · exact ⟨w151_7045_stage14, by decide +kernel⟩
  · exact ⟨w151_7045_stage3, by decide +kernel⟩
  · exact ⟨w151_7045_stage9, by decide +kernel⟩
  · exact ⟨w151_7045_stage10, by decide +kernel⟩
  · exact ⟨w151_7045_stage11, by decide +kernel⟩

theorem w151_7045_triad : feasible7045 win704651 (.custom 5 2 3) 57200000000000000 := by
  refine ⟨path7045W151triad, path7045W151triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W151triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w151_7045_triad

end Koala7039
