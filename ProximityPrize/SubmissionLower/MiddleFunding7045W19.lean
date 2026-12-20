import ProximityPrize.SubmissionLower.MiddleDimensions7045W19
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W19 : List Stage := [
    ⟨⟨158, 215, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨150, 204, 65, 65, 31, 45, 137⟩, 9, 3, false⟩,
    ⟨⟨137, 186, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 29, 30, 154⟩, 16, 5, false⟩,
    ⟨⟨133, 182, 56, 56, 27, 27, 167⟩, 19, 6, false⟩,
    ⟨⟨138, 189, 57, 57, 22, 26, 188⟩, 22, 8, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 16, 152⟩, 18, 17, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 6, 125⟩, 13, 33, true⟩]

private theorem path7045W19_ready : ∀ s ∈ path7045W19, ready7045 win704519 s := by
  intro s hs
  simp only [path7045W19, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w19_7045_stage0, by decide +kernel⟩
  · exact ⟨w19_7045_stage1, by decide +kernel⟩
  · exact ⟨w19_7045_stage2, by decide +kernel⟩
  · exact ⟨w19_7045_stage3, by decide +kernel⟩
  · exact ⟨w19_7045_stage4, by decide +kernel⟩
  · exact ⟨w19_7045_stage5, by decide +kernel⟩
  · exact ⟨w19_7045_stage6, by decide +kernel⟩
  · exact ⟨w19_7045_stage7, by decide +kernel⟩

theorem w19_7045_plain : feasible7045 win704519 .plain 50000000000 := by
  refine ⟨path7045W19, path7045W19_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W19
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w19_7045_plain

theorem w19_7045_sizes : sizeOK7045 win704519 ∧ win704519.ones 4 = win704519.ones 5 ∧
    common (xPlan win704519) ∧ win704519.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W19pair : List Stage := [
    ⟨⟨158, 215, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨143, 195, 61, 61, 30, 46, 140⟩, 8, 3, false⟩,
    ⟨⟨137, 186, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 29, 30, 154⟩, 16, 5, false⟩,
    ⟨⟨133, 182, 56, 56, 27, 27, 167⟩, 19, 6, false⟩,
    ⟨⟨138, 189, 57, 57, 22, 26, 188⟩, 22, 7, true⟩,
    ⟨⟨121, 165, 50, 50, 18, 19, 159⟩, 18, 9, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 14, 149⟩, 15, 14, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 7, 118⟩, 14, 21, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 131⟩, 13, 33, true⟩]

private theorem path7045W19pair_ready : ∀ s ∈ path7045W19pair, ready7045 win704519 s := by
  intro s hs
  simp only [path7045W19pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w19_7045_stage0, by decide +kernel⟩
  · exact ⟨w19_7045_stage8, by decide +kernel⟩
  · exact ⟨w19_7045_stage2, by decide +kernel⟩
  · exact ⟨w19_7045_stage3, by decide +kernel⟩
  · exact ⟨w19_7045_stage4, by decide +kernel⟩
  · exact ⟨w19_7045_stage5, by decide +kernel⟩
  · exact ⟨w19_7045_stage9, by decide +kernel⟩
  · exact ⟨w19_7045_stage10, by decide +kernel⟩
  · exact ⟨w19_7045_stage11, by decide +kernel⟩
  · exact ⟨w19_7045_stage12, by decide +kernel⟩

theorem w19_7045_pair : feasible7045 win704519 (.custom 1 1 2) 20500000000000000 := by
  refine ⟨path7045W19pair, path7045W19pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W19pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w19_7045_pair

private def path7045W19triad : List Stage := [
    ⟨⟨159, 216, 69, 69, 34, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨143, 195, 61, 61, 30, 46, 140⟩, 8, 3, false⟩,
    ⟨⟨137, 186, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 29, 30, 154⟩, 16, 5, false⟩,
    ⟨⟨133, 182, 56, 56, 27, 27, 167⟩, 19, 6, false⟩,
    ⟨⟨138, 189, 57, 57, 22, 26, 188⟩, 22, 7, true⟩,
    ⟨⟨121, 165, 50, 50, 18, 19, 159⟩, 18, 8, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 16, 152⟩, 18, 9, true⟩,
    ⟨⟨100, 137, 40, 40, 15, 14, 149⟩, 15, 13, true⟩,
    ⟨⟨84, 115, 34, 34, 13, 8, 125⟩, 14, 16, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 7, 135⟩, 13, 23, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 143⟩, 14, 33, true⟩]

private theorem path7045W19triad_ready : ∀ s ∈ path7045W19triad, ready7045 win704519 s := by
  intro s hs
  simp only [path7045W19triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w19_7045_stage13, by decide +kernel⟩
  · exact ⟨w19_7045_stage8, by decide +kernel⟩
  · exact ⟨w19_7045_stage2, by decide +kernel⟩
  · exact ⟨w19_7045_stage3, by decide +kernel⟩
  · exact ⟨w19_7045_stage4, by decide +kernel⟩
  · exact ⟨w19_7045_stage5, by decide +kernel⟩
  · exact ⟨w19_7045_stage9, by decide +kernel⟩
  · exact ⟨w19_7045_stage6, by decide +kernel⟩
  · exact ⟨w19_7045_stage10, by decide +kernel⟩
  · exact ⟨w19_7045_stage14, by decide +kernel⟩
  · exact ⟨w19_7045_stage15, by decide +kernel⟩
  · exact ⟨w19_7045_stage16, by decide +kernel⟩

theorem w19_7045_triad : feasible7045 win704519 (.custom 5 2 3) 36500000000000000 := by
  refine ⟨path7045W19triad, path7045W19triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W19triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w19_7045_triad

end Koala7039
