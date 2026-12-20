import ProximityPrize.SubmissionLower.MiddleDimensions7045W153
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W153 : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 36, 147⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 141⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 28, 173⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 20, 145⟩, 21, 7, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 181⟩, 21, 8, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 161⟩, 19, 9, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 15, 159⟩, 18, 10, true⟩,
    ⟨⟨103, 141, 42, 42, 17, 14, 164⟩, 17, 11, true⟩,
    ⟨⟨98, 134, 40, 40, 15, 11, 142⟩, 15, 12, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 154⟩, 15, 13, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 9, 137⟩, 15, 14, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 142⟩, 14, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 142⟩, 15, 17, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 139⟩, 15, 18, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 6, 132⟩, 17, 19, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 138⟩, 14, 20, true⟩,
    ⟨⟨82, 112, 34, 34, 16, 6, 143⟩, 17, 21, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 131⟩, 13, 22, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 136⟩, 12, 23, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 139⟩, 12, 24, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 148⟩, 13, 26, true⟩]

private theorem path7045W153_ready : ∀ s ∈ path7045W153, ready7045 win704653 s := by
  intro s hs
  simp only [path7045W153, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w153_7045_stage0, by decide +kernel⟩
  · exact ⟨w153_7045_stage1, by decide +kernel⟩
  · exact ⟨w153_7045_stage2, by decide +kernel⟩
  · exact ⟨w153_7045_stage3, by decide +kernel⟩
  · exact ⟨w153_7045_stage4, by decide +kernel⟩
  · exact ⟨w153_7045_stage5, by decide +kernel⟩
  · exact ⟨w153_7045_stage6, by decide +kernel⟩
  · exact ⟨w153_7045_stage7, by decide +kernel⟩
  · exact ⟨w153_7045_stage8, by decide +kernel⟩
  · exact ⟨w153_7045_stage9, by decide +kernel⟩
  · exact ⟨w153_7045_stage10, by decide +kernel⟩
  · exact ⟨w153_7045_stage11, by decide +kernel⟩
  · exact ⟨w153_7045_stage12, by decide +kernel⟩
  · exact ⟨w153_7045_stage13, by decide +kernel⟩
  · exact ⟨w153_7045_stage14, by decide +kernel⟩
  · exact ⟨w153_7045_stage15, by decide +kernel⟩
  · exact ⟨w153_7045_stage16, by decide +kernel⟩
  · exact ⟨w153_7045_stage17, by decide +kernel⟩
  · exact ⟨w153_7045_stage18, by decide +kernel⟩
  · exact ⟨w153_7045_stage19, by decide +kernel⟩
  · exact ⟨w153_7045_stage20, by decide +kernel⟩
  · exact ⟨w153_7045_stage21, by decide +kernel⟩

theorem w153_7045_plain : feasible7045 win704653 .plain 50000000000 := by
  refine ⟨path7045W153, path7045W153_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W153
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w153_7045_plain

theorem w153_7045_sizes : sizeOK7045 win704653 ∧ win704653.ones 4 = win704653.ones 5 ∧
    common (xPlan win704653) ∧ win704653.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W153pair : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 141⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 28, 173⟩, 19, 7, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 181⟩, 21, 8, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 161⟩, 19, 9, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 15, 159⟩, 18, 10, true⟩,
    ⟨⟨103, 141, 42, 42, 17, 14, 164⟩, 17, 11, true⟩,
    ⟨⟨98, 134, 40, 40, 15, 11, 142⟩, 15, 12, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 154⟩, 15, 13, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 9, 137⟩, 15, 14, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 142⟩, 14, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 142⟩, 15, 17, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 139⟩, 15, 18, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 6, 132⟩, 17, 19, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 138⟩, 14, 20, true⟩,
    ⟨⟨82, 112, 34, 34, 16, 6, 143⟩, 17, 21, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 131⟩, 13, 22, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 136⟩, 12, 23, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 139⟩, 12, 24, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 148⟩, 13, 26, true⟩]

private theorem path7045W153pair_ready : ∀ s ∈ path7045W153pair, ready7045 win704653 s := by
  intro s hs
  simp only [path7045W153pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w153_7045_stage0, by decide +kernel⟩
  · exact ⟨w153_7045_stage2, by decide +kernel⟩
  · exact ⟨w153_7045_stage3, by decide +kernel⟩
  · exact ⟨w153_7045_stage5, by decide +kernel⟩
  · exact ⟨w153_7045_stage6, by decide +kernel⟩
  · exact ⟨w153_7045_stage7, by decide +kernel⟩
  · exact ⟨w153_7045_stage8, by decide +kernel⟩
  · exact ⟨w153_7045_stage9, by decide +kernel⟩
  · exact ⟨w153_7045_stage10, by decide +kernel⟩
  · exact ⟨w153_7045_stage11, by decide +kernel⟩
  · exact ⟨w153_7045_stage12, by decide +kernel⟩
  · exact ⟨w153_7045_stage13, by decide +kernel⟩
  · exact ⟨w153_7045_stage14, by decide +kernel⟩
  · exact ⟨w153_7045_stage15, by decide +kernel⟩
  · exact ⟨w153_7045_stage16, by decide +kernel⟩
  · exact ⟨w153_7045_stage17, by decide +kernel⟩
  · exact ⟨w153_7045_stage18, by decide +kernel⟩
  · exact ⟨w153_7045_stage19, by decide +kernel⟩
  · exact ⟨w153_7045_stage20, by decide +kernel⟩
  · exact ⟨w153_7045_stage21, by decide +kernel⟩

theorem w153_7045_pair : feasible7045 win704653 (.custom 1 1 2) 38400000000000000 := by
  refine ⟨path7045W153pair, path7045W153pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W153pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w153_7045_pair

private def path7045W153triad : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 141⟩, 14, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 136⟩, 15, 6, false⟩,
    ⟨⟨118, 161, 50, 50, 23, 19, 138⟩, 16, 7, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 181⟩, 21, 8, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 161⟩, 19, 9, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 15, 159⟩, 18, 10, true⟩,
    ⟨⟨103, 141, 42, 42, 17, 14, 164⟩, 17, 11, true⟩,
    ⟨⟨98, 134, 40, 40, 15, 11, 142⟩, 15, 12, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 154⟩, 15, 13, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 9, 137⟩, 15, 14, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 142⟩, 14, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 142⟩, 15, 17, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 139⟩, 15, 18, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 6, 132⟩, 17, 19, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 138⟩, 14, 20, true⟩,
    ⟨⟨82, 112, 34, 34, 16, 6, 143⟩, 17, 21, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 131⟩, 13, 22, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 136⟩, 12, 23, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 139⟩, 12, 24, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 148⟩, 13, 26, true⟩]

private theorem path7045W153triad_ready : ∀ s ∈ path7045W153triad, ready7045 win704653 s := by
  intro s hs
  simp only [path7045W153triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w153_7045_stage0, by decide +kernel⟩
  · exact ⟨w153_7045_stage2, by decide +kernel⟩
  · exact ⟨w153_7045_stage22, by decide +kernel⟩
  · exact ⟨w153_7045_stage23, by decide +kernel⟩
  · exact ⟨w153_7045_stage5, by decide +kernel⟩
  · exact ⟨w153_7045_stage6, by decide +kernel⟩
  · exact ⟨w153_7045_stage7, by decide +kernel⟩
  · exact ⟨w153_7045_stage8, by decide +kernel⟩
  · exact ⟨w153_7045_stage9, by decide +kernel⟩
  · exact ⟨w153_7045_stage10, by decide +kernel⟩
  · exact ⟨w153_7045_stage11, by decide +kernel⟩
  · exact ⟨w153_7045_stage12, by decide +kernel⟩
  · exact ⟨w153_7045_stage13, by decide +kernel⟩
  · exact ⟨w153_7045_stage14, by decide +kernel⟩
  · exact ⟨w153_7045_stage15, by decide +kernel⟩
  · exact ⟨w153_7045_stage16, by decide +kernel⟩
  · exact ⟨w153_7045_stage17, by decide +kernel⟩
  · exact ⟨w153_7045_stage18, by decide +kernel⟩
  · exact ⟨w153_7045_stage19, by decide +kernel⟩
  · exact ⟨w153_7045_stage20, by decide +kernel⟩
  · exact ⟨w153_7045_stage21, by decide +kernel⟩

theorem w153_7045_triad : feasible7045 win704653 (.custom 5 2 3) 57200000000000000 := by
  refine ⟨path7045W153triad, path7045W153triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W153triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w153_7045_triad

end Koala7039
