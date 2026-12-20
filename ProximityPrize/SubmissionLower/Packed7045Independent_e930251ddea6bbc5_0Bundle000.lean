import ProximityPrize.SubmissionLower.MiddleDimensions7045W144
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W144 : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 59, 132⟩, 4, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 29, 46, 150⟩, 9, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 29, 149⟩, 14, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 22, 136⟩, 15, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 23, 167⟩, 21, 7, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 21, 172⟩, 23, 8, true⟩,
    ⟨⟨124, 169, 52, 52, 21, 18, 170⟩, 21, 9, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 17, 176⟩, 19, 10, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 164⟩, 18, 12, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 155⟩, 16, 14, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 9, 148⟩, 15, 15, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 8, 142⟩, 15, 16, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 135⟩, 19, 17, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 8, 161⟩, 17, 18, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 131⟩, 15, 20, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 144⟩, 15, 21, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 6, 153⟩, 17, 22, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 6, 160⟩, 15, 24, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 144⟩, 14, 26, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 157⟩, 14, 27, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 165⟩, 13, 29, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 177⟩, 12, 30, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 4, 147⟩, 12, 32, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 4, 157⟩, 13, 35, true⟩]

private theorem path7045W144_ready : ∀ s ∈ path7045W144, ready7045 win704644 s := by
  intro s hs
  simp only [path7045W144, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w144_7045_stage0, by decide +kernel⟩
  · exact ⟨w144_7045_stage1, by decide +kernel⟩
  · exact ⟨w144_7045_stage2, by decide +kernel⟩
  · exact ⟨w144_7045_stage3, by decide +kernel⟩
  · exact ⟨w144_7045_stage4, by decide +kernel⟩
  · exact ⟨w144_7045_stage5, by decide +kernel⟩
  · exact ⟨w144_7045_stage6, by decide +kernel⟩
  · exact ⟨w144_7045_stage7, by decide +kernel⟩
  · exact ⟨w144_7045_stage8, by decide +kernel⟩
  · exact ⟨w144_7045_stage9, by decide +kernel⟩
  · exact ⟨w144_7045_stage10, by decide +kernel⟩
  · exact ⟨w144_7045_stage11, by decide +kernel⟩
  · exact ⟨w144_7045_stage12, by decide +kernel⟩
  · exact ⟨w144_7045_stage13, by decide +kernel⟩
  · exact ⟨w144_7045_stage14, by decide +kernel⟩
  · exact ⟨w144_7045_stage15, by decide +kernel⟩
  · exact ⟨w144_7045_stage16, by decide +kernel⟩
  · exact ⟨w144_7045_stage17, by decide +kernel⟩
  · exact ⟨w144_7045_stage18, by decide +kernel⟩
  · exact ⟨w144_7045_stage19, by decide +kernel⟩
  · exact ⟨w144_7045_stage20, by decide +kernel⟩
  · exact ⟨w144_7045_stage21, by decide +kernel⟩
  · exact ⟨w144_7045_stage22, by decide +kernel⟩
  · exact ⟨w144_7045_stage23, by decide +kernel⟩

theorem w144_7045_plain : feasible7045 win704644 .plain 50000000000 := by
  refine ⟨path7045W144, path7045W144_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W144
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w144_7045_plain

theorem w144_7045_sizes : sizeOK7045 win704644 ∧ win704644.ones 4 = win704644.ones 5 ∧
    common (xPlan win704644) ∧ win704644.h0.A ≤ 25000 :=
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

private def path7045W144pencil : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 59, 132⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 36, 129⟩, 8, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 29, 149⟩, 14, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 177⟩, 20, 8, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 18, 170⟩, 21, 9, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 17, 176⟩, 19, 10, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 164⟩, 18, 12, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 155⟩, 16, 14, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 9, 148⟩, 15, 15, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 8, 142⟩, 15, 16, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 135⟩, 19, 17, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 8, 161⟩, 17, 18, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 131⟩, 15, 20, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 144⟩, 15, 21, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 6, 153⟩, 17, 22, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 6, 160⟩, 15, 24, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 144⟩, 14, 26, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 157⟩, 14, 27, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 165⟩, 13, 29, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 177⟩, 12, 30, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 4, 147⟩, 12, 32, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 4, 157⟩, 13, 35, true⟩]

private theorem path7045W144pencil_ready : ∀ s ∈ path7045W144pencil, ready7045 win704644 s := by
  intro s hs
  simp only [path7045W144pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w144_7045_stage0, by decide +kernel⟩
  · exact ⟨w144_7045_stage24, by decide +kernel⟩
  · exact ⟨w144_7045_stage2, by decide +kernel⟩
  · exact ⟨w144_7045_stage25, by decide +kernel⟩
  · exact ⟨w144_7045_stage6, by decide +kernel⟩
  · exact ⟨w144_7045_stage7, by decide +kernel⟩
  · exact ⟨w144_7045_stage8, by decide +kernel⟩
  · exact ⟨w144_7045_stage9, by decide +kernel⟩
  · exact ⟨w144_7045_stage10, by decide +kernel⟩
  · exact ⟨w144_7045_stage11, by decide +kernel⟩
  · exact ⟨w144_7045_stage12, by decide +kernel⟩
  · exact ⟨w144_7045_stage13, by decide +kernel⟩
  · exact ⟨w144_7045_stage14, by decide +kernel⟩
  · exact ⟨w144_7045_stage15, by decide +kernel⟩
  · exact ⟨w144_7045_stage16, by decide +kernel⟩
  · exact ⟨w144_7045_stage17, by decide +kernel⟩
  · exact ⟨w144_7045_stage18, by decide +kernel⟩
  · exact ⟨w144_7045_stage19, by decide +kernel⟩
  · exact ⟨w144_7045_stage20, by decide +kernel⟩
  · exact ⟨w144_7045_stage21, by decide +kernel⟩
  · exact ⟨w144_7045_stage22, by decide +kernel⟩
  · exact ⟨w144_7045_stage23, by decide +kernel⟩

theorem w144_7045_pencil : feasible7045 win704644 (.custom 1 1 2) 38455515748495138 := by
  refine ⟨path7045W144pencil, path7045W144pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W144pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w144_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W144triad : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 59, 132⟩, 4, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 33, 129⟩, 8, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 29, 149⟩, 14, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 177⟩, 20, 8, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 18, 170⟩, 21, 9, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 17, 176⟩, 19, 10, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 164⟩, 18, 12, true⟩,
    ⟨⟨99, 135, 41, 41, 16, 11, 155⟩, 16, 14, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 9, 148⟩, 15, 15, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 8, 142⟩, 15, 16, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 135⟩, 19, 17, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 8, 161⟩, 17, 18, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 131⟩, 15, 20, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 144⟩, 15, 21, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 6, 153⟩, 17, 22, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 6, 160⟩, 15, 24, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 144⟩, 14, 26, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 157⟩, 14, 27, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 5, 165⟩, 13, 29, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 177⟩, 12, 30, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 4, 147⟩, 12, 32, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 4, 157⟩, 13, 35, true⟩]

private theorem path7045W144triad_ready : ∀ s ∈ path7045W144triad, ready7045 win704644 s := by
  intro s hs
  simp only [path7045W144triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w144_7045_stage0, by decide +kernel⟩
  · exact ⟨w144_7045_stage26, by decide +kernel⟩
  · exact ⟨w144_7045_stage2, by decide +kernel⟩
  · exact ⟨w144_7045_stage25, by decide +kernel⟩
  · exact ⟨w144_7045_stage6, by decide +kernel⟩
  · exact ⟨w144_7045_stage7, by decide +kernel⟩
  · exact ⟨w144_7045_stage8, by decide +kernel⟩
  · exact ⟨w144_7045_stage9, by decide +kernel⟩
  · exact ⟨w144_7045_stage10, by decide +kernel⟩
  · exact ⟨w144_7045_stage11, by decide +kernel⟩
  · exact ⟨w144_7045_stage12, by decide +kernel⟩
  · exact ⟨w144_7045_stage13, by decide +kernel⟩
  · exact ⟨w144_7045_stage14, by decide +kernel⟩
  · exact ⟨w144_7045_stage15, by decide +kernel⟩
  · exact ⟨w144_7045_stage16, by decide +kernel⟩
  · exact ⟨w144_7045_stage17, by decide +kernel⟩
  · exact ⟨w144_7045_stage18, by decide +kernel⟩
  · exact ⟨w144_7045_stage19, by decide +kernel⟩
  · exact ⟨w144_7045_stage20, by decide +kernel⟩
  · exact ⟨w144_7045_stage21, by decide +kernel⟩
  · exact ⟨w144_7045_stage22, by decide +kernel⟩
  · exact ⟨w144_7045_stage23, by decide +kernel⟩

theorem w144_7045_triad : feasible7045 win704644 (.custom 5 2 3) 54857095628477018 := by
  refine ⟨path7045W144triad, path7045W144triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W144triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w144_7045_triad

end Koala7039

end BundlePiece2
