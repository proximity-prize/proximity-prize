import ProximityPrize.SubmissionLower.MiddleDimensions7045W142
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W142 : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 137⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 38, 135⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 25, 128⟩, 12, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 25, 155⟩, 15, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 181⟩, 20, 8, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 199⟩, 21, 9, true⟩,
    ⟨⟨120, 164, 50, 50, 20, 15, 158⟩, 20, 10, true⟩,
    ⟨⟨112, 153, 47, 47, 19, 14, 164⟩, 19, 11, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 11, 143⟩, 18, 13, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 167⟩, 16, 14, true⟩,
    ⟨⟨97, 132, 40, 40, 16, 10, 161⟩, 16, 15, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 8, 141⟩, 16, 16, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 199⟩, 15, 17, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 8, 160⟩, 19, 19, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 139⟩, 17, 20, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 144⟩, 15, 22, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 160⟩, 15, 24, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 147⟩, 17, 25, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 154⟩, 15, 27, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 164⟩, 14, 30, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 182⟩, 14, 32, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 196⟩, 13, 35, true⟩]

private theorem path7045W142_ready : ∀ s ∈ path7045W142, ready7045 win704642 s := by
  intro s hs
  simp only [path7045W142, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w142_7045_stage0, by decide +kernel⟩
  · exact ⟨w142_7045_stage1, by decide +kernel⟩
  · exact ⟨w142_7045_stage2, by decide +kernel⟩
  · exact ⟨w142_7045_stage3, by decide +kernel⟩
  · exact ⟨w142_7045_stage4, by decide +kernel⟩
  · exact ⟨w142_7045_stage5, by decide +kernel⟩
  · exact ⟨w142_7045_stage6, by decide +kernel⟩
  · exact ⟨w142_7045_stage7, by decide +kernel⟩
  · exact ⟨w142_7045_stage8, by decide +kernel⟩
  · exact ⟨w142_7045_stage9, by decide +kernel⟩
  · exact ⟨w142_7045_stage10, by decide +kernel⟩
  · exact ⟨w142_7045_stage11, by decide +kernel⟩
  · exact ⟨w142_7045_stage12, by decide +kernel⟩
  · exact ⟨w142_7045_stage13, by decide +kernel⟩
  · exact ⟨w142_7045_stage14, by decide +kernel⟩
  · exact ⟨w142_7045_stage15, by decide +kernel⟩
  · exact ⟨w142_7045_stage16, by decide +kernel⟩
  · exact ⟨w142_7045_stage17, by decide +kernel⟩
  · exact ⟨w142_7045_stage18, by decide +kernel⟩
  · exact ⟨w142_7045_stage19, by decide +kernel⟩
  · exact ⟨w142_7045_stage20, by decide +kernel⟩
  · exact ⟨w142_7045_stage21, by decide +kernel⟩

theorem w142_7045_plain : feasible7045 win704642 .plain 50000000000 := by
  refine ⟨path7045W142, path7045W142_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W142
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w142_7045_plain

theorem w142_7045_sizes : sizeOK7045 win704642 ∧ win704642.ones 4 = win704642.ones 5 ∧
    common (xPlan win704642) ∧ win704642.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end Koala7039

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W142pencil : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 137⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 38, 135⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 25, 128⟩, 12, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 25, 155⟩, 15, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 181⟩, 20, 8, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 199⟩, 21, 9, true⟩,
    ⟨⟨120, 164, 50, 50, 20, 15, 158⟩, 20, 10, true⟩,
    ⟨⟨112, 153, 47, 47, 19, 14, 164⟩, 19, 11, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 11, 143⟩, 18, 13, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 167⟩, 16, 14, true⟩,
    ⟨⟨97, 132, 40, 40, 16, 10, 161⟩, 16, 15, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 8, 141⟩, 16, 16, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 199⟩, 15, 17, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 8, 160⟩, 19, 19, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 139⟩, 17, 20, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 144⟩, 15, 22, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 160⟩, 15, 24, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 147⟩, 17, 25, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 154⟩, 15, 27, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 164⟩, 14, 30, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 182⟩, 14, 32, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 196⟩, 13, 35, true⟩]

private theorem path7045W142pencil_ready : ∀ s ∈ path7045W142pencil, ready7045 win704642 s := by
  intro s hs
  simp only [path7045W142pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w142_7045_stage0, by decide +kernel⟩
  · exact ⟨w142_7045_stage1, by decide +kernel⟩
  · exact ⟨w142_7045_stage2, by decide +kernel⟩
  · exact ⟨w142_7045_stage3, by decide +kernel⟩
  · exact ⟨w142_7045_stage4, by decide +kernel⟩
  · exact ⟨w142_7045_stage5, by decide +kernel⟩
  · exact ⟨w142_7045_stage6, by decide +kernel⟩
  · exact ⟨w142_7045_stage7, by decide +kernel⟩
  · exact ⟨w142_7045_stage8, by decide +kernel⟩
  · exact ⟨w142_7045_stage9, by decide +kernel⟩
  · exact ⟨w142_7045_stage10, by decide +kernel⟩
  · exact ⟨w142_7045_stage11, by decide +kernel⟩
  · exact ⟨w142_7045_stage12, by decide +kernel⟩
  · exact ⟨w142_7045_stage13, by decide +kernel⟩
  · exact ⟨w142_7045_stage14, by decide +kernel⟩
  · exact ⟨w142_7045_stage15, by decide +kernel⟩
  · exact ⟨w142_7045_stage16, by decide +kernel⟩
  · exact ⟨w142_7045_stage17, by decide +kernel⟩
  · exact ⟨w142_7045_stage18, by decide +kernel⟩
  · exact ⟨w142_7045_stage19, by decide +kernel⟩
  · exact ⟨w142_7045_stage20, by decide +kernel⟩
  · exact ⟨w142_7045_stage21, by decide +kernel⟩

theorem w142_7045_pencil : feasible7045 win704642 (.custom 1 1 2) 38455515748495138 := by
  refine ⟨path7045W142pencil, path7045W142pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W142pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w142_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W142triad : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 137⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 38, 135⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 25, 128⟩, 12, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 25, 155⟩, 15, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 181⟩, 20, 8, false⟩,
    ⟨⟨131, 179, 54, 54, 21, 22, 199⟩, 21, 9, true⟩,
    ⟨⟨120, 164, 50, 50, 20, 15, 158⟩, 20, 10, true⟩,
    ⟨⟨112, 153, 47, 47, 19, 14, 164⟩, 19, 11, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 11, 143⟩, 18, 13, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 167⟩, 16, 14, true⟩,
    ⟨⟨97, 132, 40, 40, 16, 10, 161⟩, 16, 15, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 8, 141⟩, 16, 16, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 199⟩, 15, 17, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 8, 160⟩, 19, 19, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 6, 139⟩, 17, 20, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 144⟩, 15, 22, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 160⟩, 15, 24, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 147⟩, 17, 25, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 154⟩, 15, 27, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 164⟩, 14, 30, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 182⟩, 14, 32, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 196⟩, 13, 35, true⟩]

private theorem path7045W142triad_ready : ∀ s ∈ path7045W142triad, ready7045 win704642 s := by
  intro s hs
  simp only [path7045W142triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w142_7045_stage0, by decide +kernel⟩
  · exact ⟨w142_7045_stage1, by decide +kernel⟩
  · exact ⟨w142_7045_stage2, by decide +kernel⟩
  · exact ⟨w142_7045_stage3, by decide +kernel⟩
  · exact ⟨w142_7045_stage4, by decide +kernel⟩
  · exact ⟨w142_7045_stage5, by decide +kernel⟩
  · exact ⟨w142_7045_stage6, by decide +kernel⟩
  · exact ⟨w142_7045_stage7, by decide +kernel⟩
  · exact ⟨w142_7045_stage8, by decide +kernel⟩
  · exact ⟨w142_7045_stage9, by decide +kernel⟩
  · exact ⟨w142_7045_stage10, by decide +kernel⟩
  · exact ⟨w142_7045_stage11, by decide +kernel⟩
  · exact ⟨w142_7045_stage12, by decide +kernel⟩
  · exact ⟨w142_7045_stage13, by decide +kernel⟩
  · exact ⟨w142_7045_stage14, by decide +kernel⟩
  · exact ⟨w142_7045_stage15, by decide +kernel⟩
  · exact ⟨w142_7045_stage16, by decide +kernel⟩
  · exact ⟨w142_7045_stage17, by decide +kernel⟩
  · exact ⟨w142_7045_stage18, by decide +kernel⟩
  · exact ⟨w142_7045_stage19, by decide +kernel⟩
  · exact ⟨w142_7045_stage20, by decide +kernel⟩
  · exact ⟨w142_7045_stage21, by decide +kernel⟩

theorem w142_7045_triad : feasible7045 win704642 (.custom 5 2 3) 54857095628477018 := by
  refine ⟨path7045W142triad, path7045W142triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W142triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w142_7045_triad

end Koala7039

end BundlePiece2
