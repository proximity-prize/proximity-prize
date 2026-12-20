import ProximityPrize.SubmissionLower.MiddleDimensions7045W143
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W143 : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 137⟩, 4, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 29, 46, 151⟩, 9, 4, false⟩,
    ⟨⟨140, 191, 59, 59, 27, 38, 173⟩, 13, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 25, 181⟩, 21, 7, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 188⟩, 23, 8, true⟩,
    ⟨⟨129, 176, 53, 53, 20, 22, 202⟩, 20, 9, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 177⟩, 19, 10, true⟩,
    ⟨⟨113, 154, 46, 46, 17, 15, 175⟩, 17, 11, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 164⟩, 18, 13, true⟩,
    ⟨⟨99, 135, 40, 40, 16, 12, 181⟩, 16, 14, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 9, 148⟩, 16, 15, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 188⟩, 15, 16, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 8, 148⟩, 15, 17, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 139⟩, 19, 18, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 7, 150⟩, 17, 19, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 137⟩, 15, 21, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 152⟩, 15, 23, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 140⟩, 17, 24, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 154⟩, 14, 28, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 169⟩, 14, 30, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 4, 147⟩, 13, 32, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 196⟩, 12, 33, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 4, 160⟩, 12, 34, true⟩]

private theorem path7045W143_ready : ∀ s ∈ path7045W143, ready7045 win704643 s := by
  intro s hs
  simp only [path7045W143, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w143_7045_stage0, by decide +kernel⟩
  · exact ⟨w143_7045_stage1, by decide +kernel⟩
  · exact ⟨w143_7045_stage2, by decide +kernel⟩
  · exact ⟨w143_7045_stage3, by decide +kernel⟩
  · exact ⟨w143_7045_stage4, by decide +kernel⟩
  · exact ⟨w143_7045_stage5, by decide +kernel⟩
  · exact ⟨w143_7045_stage6, by decide +kernel⟩
  · exact ⟨w143_7045_stage7, by decide +kernel⟩
  · exact ⟨w143_7045_stage8, by decide +kernel⟩
  · exact ⟨w143_7045_stage9, by decide +kernel⟩
  · exact ⟨w143_7045_stage10, by decide +kernel⟩
  · exact ⟨w143_7045_stage11, by decide +kernel⟩
  · exact ⟨w143_7045_stage12, by decide +kernel⟩
  · exact ⟨w143_7045_stage13, by decide +kernel⟩
  · exact ⟨w143_7045_stage14, by decide +kernel⟩
  · exact ⟨w143_7045_stage15, by decide +kernel⟩
  · exact ⟨w143_7045_stage16, by decide +kernel⟩
  · exact ⟨w143_7045_stage17, by decide +kernel⟩
  · exact ⟨w143_7045_stage18, by decide +kernel⟩
  · exact ⟨w143_7045_stage19, by decide +kernel⟩
  · exact ⟨w143_7045_stage20, by decide +kernel⟩
  · exact ⟨w143_7045_stage21, by decide +kernel⟩
  · exact ⟨w143_7045_stage22, by decide +kernel⟩
  · exact ⟨w143_7045_stage23, by decide +kernel⟩
  · exact ⟨w143_7045_stage24, by decide +kernel⟩

theorem w143_7045_plain : feasible7045 win704643 .plain 50000000000 := by
  refine ⟨path7045W143, path7045W143_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W143
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w143_7045_plain

theorem w143_7045_sizes : sizeOK7045 win704643 ∧ win704643.ones 4 = win704643.ones 5 ∧
    common (xPlan win704643) ∧ win704643.h0.A ≤ 25000 :=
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

private def path7045W143pencil : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 137⟩, 4, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 38, 134⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 25, 125⟩, 12, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 179⟩, 20, 8, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 22, 202⟩, 20, 9, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 177⟩, 19, 10, true⟩,
    ⟨⟨113, 154, 46, 46, 17, 15, 175⟩, 17, 11, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 164⟩, 18, 13, true⟩,
    ⟨⟨99, 135, 40, 40, 16, 12, 181⟩, 16, 14, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 9, 148⟩, 16, 15, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 188⟩, 15, 16, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 8, 148⟩, 15, 17, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 139⟩, 19, 18, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 7, 150⟩, 17, 19, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 137⟩, 15, 21, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 152⟩, 15, 23, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 140⟩, 17, 24, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 154⟩, 14, 28, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 169⟩, 14, 30, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 4, 147⟩, 13, 32, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 196⟩, 12, 33, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 4, 160⟩, 12, 34, true⟩]

private theorem path7045W143pencil_ready : ∀ s ∈ path7045W143pencil, ready7045 win704643 s := by
  intro s hs
  simp only [path7045W143pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w143_7045_stage0, by decide +kernel⟩
  · exact ⟨w143_7045_stage25, by decide +kernel⟩
  · exact ⟨w143_7045_stage26, by decide +kernel⟩
  · exact ⟨w143_7045_stage3, by decide +kernel⟩
  · exact ⟨w143_7045_stage27, by decide +kernel⟩
  · exact ⟨w143_7045_stage6, by decide +kernel⟩
  · exact ⟨w143_7045_stage7, by decide +kernel⟩
  · exact ⟨w143_7045_stage8, by decide +kernel⟩
  · exact ⟨w143_7045_stage9, by decide +kernel⟩
  · exact ⟨w143_7045_stage10, by decide +kernel⟩
  · exact ⟨w143_7045_stage11, by decide +kernel⟩
  · exact ⟨w143_7045_stage12, by decide +kernel⟩
  · exact ⟨w143_7045_stage13, by decide +kernel⟩
  · exact ⟨w143_7045_stage14, by decide +kernel⟩
  · exact ⟨w143_7045_stage15, by decide +kernel⟩
  · exact ⟨w143_7045_stage16, by decide +kernel⟩
  · exact ⟨w143_7045_stage17, by decide +kernel⟩
  · exact ⟨w143_7045_stage18, by decide +kernel⟩
  · exact ⟨w143_7045_stage19, by decide +kernel⟩
  · exact ⟨w143_7045_stage20, by decide +kernel⟩
  · exact ⟨w143_7045_stage21, by decide +kernel⟩
  · exact ⟨w143_7045_stage22, by decide +kernel⟩
  · exact ⟨w143_7045_stage23, by decide +kernel⟩
  · exact ⟨w143_7045_stage24, by decide +kernel⟩

theorem w143_7045_pencil : feasible7045 win704643 (.custom 1 1 2) 38455515748495138 := by
  refine ⟨path7045W143pencil, path7045W143pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W143pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w143_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W143triad : List Stage := [
    ⟨⟨150, 204, 65, 65, 31, 61, 137⟩, 4, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 35, 126⟩, 8, 4, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 25, 125⟩, 12, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 25, 23, 143⟩, 15, 6, false⟩,
    ⟨⟨134, 183, 56, 56, 25, 25, 179⟩, 20, 8, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 22, 202⟩, 20, 9, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 17, 177⟩, 19, 10, true⟩,
    ⟨⟨113, 154, 46, 46, 17, 15, 175⟩, 17, 11, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 13, 164⟩, 18, 13, true⟩,
    ⟨⟨99, 135, 40, 40, 16, 12, 181⟩, 16, 14, true⟩,
    ⟨⟨95, 130, 39, 39, 16, 9, 148⟩, 16, 15, true⟩,
    ⟨⟨93, 127, 38, 38, 15, 11, 188⟩, 15, 16, true⟩,
    ⟨⟨91, 124, 37, 37, 15, 8, 148⟩, 15, 17, true⟩,
    ⟨⟨94, 128, 40, 40, 19, 7, 139⟩, 19, 18, true⟩,
    ⟨⟨89, 121, 37, 37, 17, 7, 150⟩, 17, 19, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 6, 137⟩, 15, 21, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 6, 152⟩, 15, 23, true⟩,
    ⟨⟨84, 115, 35, 35, 17, 5, 140⟩, 17, 24, true⟩,
    ⟨⟨80, 109, 33, 33, 15, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 5, 154⟩, 14, 28, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 169⟩, 14, 30, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 4, 147⟩, 13, 32, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 196⟩, 12, 33, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 4, 160⟩, 12, 34, true⟩]

private theorem path7045W143triad_ready : ∀ s ∈ path7045W143triad, ready7045 win704643 s := by
  intro s hs
  simp only [path7045W143triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w143_7045_stage0, by decide +kernel⟩
  · exact ⟨w143_7045_stage28, by decide +kernel⟩
  · exact ⟨w143_7045_stage26, by decide +kernel⟩
  · exact ⟨w143_7045_stage3, by decide +kernel⟩
  · exact ⟨w143_7045_stage27, by decide +kernel⟩
  · exact ⟨w143_7045_stage6, by decide +kernel⟩
  · exact ⟨w143_7045_stage7, by decide +kernel⟩
  · exact ⟨w143_7045_stage8, by decide +kernel⟩
  · exact ⟨w143_7045_stage9, by decide +kernel⟩
  · exact ⟨w143_7045_stage10, by decide +kernel⟩
  · exact ⟨w143_7045_stage11, by decide +kernel⟩
  · exact ⟨w143_7045_stage12, by decide +kernel⟩
  · exact ⟨w143_7045_stage13, by decide +kernel⟩
  · exact ⟨w143_7045_stage14, by decide +kernel⟩
  · exact ⟨w143_7045_stage15, by decide +kernel⟩
  · exact ⟨w143_7045_stage16, by decide +kernel⟩
  · exact ⟨w143_7045_stage17, by decide +kernel⟩
  · exact ⟨w143_7045_stage18, by decide +kernel⟩
  · exact ⟨w143_7045_stage19, by decide +kernel⟩
  · exact ⟨w143_7045_stage20, by decide +kernel⟩
  · exact ⟨w143_7045_stage21, by decide +kernel⟩
  · exact ⟨w143_7045_stage22, by decide +kernel⟩
  · exact ⟨w143_7045_stage23, by decide +kernel⟩
  · exact ⟨w143_7045_stage24, by decide +kernel⟩

theorem w143_7045_triad : feasible7045 win704643 (.custom 5 2 3) 54857095628477018 := by
  refine ⟨path7045W143triad, path7045W143triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W143triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w143_7045_triad

end Koala7039

end BundlePiece2
