import ProximityPrize.SubmissionLower.MiddleDimensions7045W152
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W152 : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 141⟩, 14, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 137⟩, 15, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 20, 146⟩, 21, 7, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 183⟩, 21, 8, true⟩,
    ⟨⟨121, 165, 50, 50, 18, 18, 170⟩, 18, 9, true⟩,
    ⟨⟨112, 153, 46, 46, 17, 14, 149⟩, 17, 10, true⟩,
    ⟨⟨104, 142, 43, 43, 16, 13, 153⟩, 16, 11, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 13, 167⟩, 15, 12, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 10, 142⟩, 16, 14, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 147⟩, 14, 16, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 132⟩, 15, 18, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 144⟩, 14, 21, true⟩,
    ⟨⟨82, 112, 34, 34, 16, 6, 148⟩, 17, 22, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 137⟩, 13, 23, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 143⟩, 12, 24, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 146⟩, 12, 26, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 156⟩, 13, 27, true⟩]

private theorem path7045W152_ready : ∀ s ∈ path7045W152, ready7045 win704652 s := by
  intro s hs
  simp only [path7045W152, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w152_7045_stage0, by decide +kernel⟩
  · exact ⟨w152_7045_stage1, by decide +kernel⟩
  · exact ⟨w152_7045_stage2, by decide +kernel⟩
  · exact ⟨w152_7045_stage3, by decide +kernel⟩
  · exact ⟨w152_7045_stage4, by decide +kernel⟩
  · exact ⟨w152_7045_stage5, by decide +kernel⟩
  · exact ⟨w152_7045_stage6, by decide +kernel⟩
  · exact ⟨w152_7045_stage7, by decide +kernel⟩
  · exact ⟨w152_7045_stage8, by decide +kernel⟩
  · exact ⟨w152_7045_stage9, by decide +kernel⟩
  · exact ⟨w152_7045_stage10, by decide +kernel⟩
  · exact ⟨w152_7045_stage11, by decide +kernel⟩
  · exact ⟨w152_7045_stage12, by decide +kernel⟩
  · exact ⟨w152_7045_stage13, by decide +kernel⟩
  · exact ⟨w152_7045_stage14, by decide +kernel⟩
  · exact ⟨w152_7045_stage15, by decide +kernel⟩
  · exact ⟨w152_7045_stage16, by decide +kernel⟩
  · exact ⟨w152_7045_stage17, by decide +kernel⟩
  · exact ⟨w152_7045_stage18, by decide +kernel⟩
  · exact ⟨w152_7045_stage19, by decide +kernel⟩

theorem w152_7045_plain : feasible7045 win704652 .plain 50000000000 := by
  refine ⟨path7045W152, path7045W152_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W152
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w152_7045_plain

theorem w152_7045_sizes : sizeOK7045 win704652 ∧ win704652.ones 4 = win704652.ones 5 ∧
    common (xPlan win704652) ∧ win704652.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W152pair : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 141⟩, 14, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 137⟩, 15, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 172⟩, 20, 7, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 183⟩, 21, 8, true⟩,
    ⟨⟨121, 165, 50, 50, 18, 18, 170⟩, 18, 9, true⟩,
    ⟨⟨112, 153, 46, 46, 17, 14, 149⟩, 17, 10, true⟩,
    ⟨⟨104, 142, 43, 43, 16, 13, 153⟩, 16, 11, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 13, 167⟩, 15, 12, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 10, 142⟩, 16, 14, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 147⟩, 14, 16, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 132⟩, 15, 18, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 144⟩, 14, 21, true⟩,
    ⟨⟨82, 112, 34, 34, 16, 6, 148⟩, 17, 22, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 137⟩, 13, 23, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 143⟩, 12, 24, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 146⟩, 12, 26, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 156⟩, 13, 27, true⟩]

private theorem path7045W152pair_ready : ∀ s ∈ path7045W152pair, ready7045 win704652 s := by
  intro s hs
  simp only [path7045W152pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w152_7045_stage0, by decide +kernel⟩
  · exact ⟨w152_7045_stage1, by decide +kernel⟩
  · exact ⟨w152_7045_stage2, by decide +kernel⟩
  · exact ⟨w152_7045_stage20, by decide +kernel⟩
  · exact ⟨w152_7045_stage4, by decide +kernel⟩
  · exact ⟨w152_7045_stage5, by decide +kernel⟩
  · exact ⟨w152_7045_stage6, by decide +kernel⟩
  · exact ⟨w152_7045_stage7, by decide +kernel⟩
  · exact ⟨w152_7045_stage8, by decide +kernel⟩
  · exact ⟨w152_7045_stage9, by decide +kernel⟩
  · exact ⟨w152_7045_stage10, by decide +kernel⟩
  · exact ⟨w152_7045_stage11, by decide +kernel⟩
  · exact ⟨w152_7045_stage12, by decide +kernel⟩
  · exact ⟨w152_7045_stage13, by decide +kernel⟩
  · exact ⟨w152_7045_stage14, by decide +kernel⟩
  · exact ⟨w152_7045_stage15, by decide +kernel⟩
  · exact ⟨w152_7045_stage16, by decide +kernel⟩
  · exact ⟨w152_7045_stage17, by decide +kernel⟩
  · exact ⟨w152_7045_stage18, by decide +kernel⟩
  · exact ⟨w152_7045_stage19, by decide +kernel⟩

theorem w152_7045_pair : feasible7045 win704652 (.custom 1 1 2) 38400000000000000 := by
  refine ⟨path7045W152pair, path7045W152pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W152pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w152_7045_pair

private def path7045W152triad : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 141⟩, 14, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 137⟩, 15, 6, false⟩,
    ⟨⟨118, 161, 50, 50, 23, 20, 146⟩, 16, 7, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 183⟩, 21, 8, true⟩,
    ⟨⟨121, 165, 50, 50, 18, 18, 170⟩, 18, 9, true⟩,
    ⟨⟨112, 153, 46, 46, 17, 14, 149⟩, 17, 10, true⟩,
    ⟨⟨104, 142, 43, 43, 16, 13, 153⟩, 16, 11, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 13, 167⟩, 15, 12, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 10, 142⟩, 16, 14, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 147⟩, 14, 16, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 132⟩, 15, 18, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 144⟩, 14, 21, true⟩,
    ⟨⟨82, 112, 34, 34, 16, 6, 148⟩, 17, 22, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 137⟩, 13, 23, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 143⟩, 12, 24, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 146⟩, 12, 26, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 156⟩, 13, 27, true⟩]

private theorem path7045W152triad_ready : ∀ s ∈ path7045W152triad, ready7045 win704652 s := by
  intro s hs
  simp only [path7045W152triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w152_7045_stage0, by decide +kernel⟩
  · exact ⟨w152_7045_stage1, by decide +kernel⟩
  · exact ⟨w152_7045_stage2, by decide +kernel⟩
  · exact ⟨w152_7045_stage21, by decide +kernel⟩
  · exact ⟨w152_7045_stage4, by decide +kernel⟩
  · exact ⟨w152_7045_stage5, by decide +kernel⟩
  · exact ⟨w152_7045_stage6, by decide +kernel⟩
  · exact ⟨w152_7045_stage7, by decide +kernel⟩
  · exact ⟨w152_7045_stage8, by decide +kernel⟩
  · exact ⟨w152_7045_stage9, by decide +kernel⟩
  · exact ⟨w152_7045_stage10, by decide +kernel⟩
  · exact ⟨w152_7045_stage11, by decide +kernel⟩
  · exact ⟨w152_7045_stage12, by decide +kernel⟩
  · exact ⟨w152_7045_stage13, by decide +kernel⟩
  · exact ⟨w152_7045_stage14, by decide +kernel⟩
  · exact ⟨w152_7045_stage15, by decide +kernel⟩
  · exact ⟨w152_7045_stage16, by decide +kernel⟩
  · exact ⟨w152_7045_stage17, by decide +kernel⟩
  · exact ⟨w152_7045_stage18, by decide +kernel⟩
  · exact ⟨w152_7045_stage19, by decide +kernel⟩

theorem w152_7045_triad : feasible7045 win704652 (.custom 5 2 3) 57200000000000000 := by
  refine ⟨path7045W152triad, path7045W152triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W152triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w152_7045_triad

end Koala7039
