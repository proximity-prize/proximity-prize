import ProximityPrize.SubmissionLower.MiddleDimensions7045W18
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W18 : List Stage := [
    ⟨⟨144, 196, 63, 63, 28, 44, 133⟩, 8, 3, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 30, 154⟩, 16, 5, false⟩,
    ⟨⟨130, 177, 55, 55, 25, 27, 167⟩, 18, 6, false⟩,
    ⟨⟨124, 169, 52, 52, 24, 21, 153⟩, 19, 7, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 19, 159⟩, 21, 8, true⟩,
    ⟨⟨113, 154, 46, 46, 17, 15, 142⟩, 17, 9, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 13, 139⟩, 16, 10, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 11, 131⟩, 15, 11, true⟩,
    ⟨⟨91, 125, 36, 36, 13, 11, 142⟩, 13, 12, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 8, 114⟩, 14, 13, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 123⟩, 15, 14, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 8, 133⟩, 15, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 142⟩, 17, 16, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 117⟩, 14, 17, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 6, 124⟩, 13, 18, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 119⟩, 13, 20, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 124⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 130⟩, 14, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 152⟩, 14, 26, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 160⟩, 16, 27, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 5, 165⟩, 18, 28, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 173⟩, 15, 29, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 5, 177⟩, 17, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 147⟩, 13, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 4, 156⟩, 16, 33, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 4, 161⟩, 16, 34, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 165⟩, 14, 35, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 168⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 176⟩, 13, 37, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 4, 177⟩, 17, 38, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 4, 184⟩, 17, 39, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 191⟩, 15, 40, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 196⟩, 15, 41, true⟩]

private theorem path7045W18_ready : ∀ s ∈ path7045W18, ready7045 win704518 s := by
  intro s hs
  simp only [path7045W18, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w18_7045_stage0, by decide +kernel⟩
  · exact ⟨w18_7045_stage1, by decide +kernel⟩
  · exact ⟨w18_7045_stage2, by decide +kernel⟩
  · exact ⟨w18_7045_stage3, by decide +kernel⟩
  · exact ⟨w18_7045_stage4, by decide +kernel⟩
  · exact ⟨w18_7045_stage5, by decide +kernel⟩
  · exact ⟨w18_7045_stage6, by decide +kernel⟩
  · exact ⟨w18_7045_stage7, by decide +kernel⟩
  · exact ⟨w18_7045_stage8, by decide +kernel⟩
  · exact ⟨w18_7045_stage9, by decide +kernel⟩
  · exact ⟨w18_7045_stage10, by decide +kernel⟩
  · exact ⟨w18_7045_stage11, by decide +kernel⟩
  · exact ⟨w18_7045_stage12, by decide +kernel⟩
  · exact ⟨w18_7045_stage13, by decide +kernel⟩
  · exact ⟨w18_7045_stage14, by decide +kernel⟩
  · exact ⟨w18_7045_stage15, by decide +kernel⟩
  · exact ⟨w18_7045_stage16, by decide +kernel⟩
  · exact ⟨w18_7045_stage17, by decide +kernel⟩
  · exact ⟨w18_7045_stage18, by decide +kernel⟩
  · exact ⟨w18_7045_stage19, by decide +kernel⟩
  · exact ⟨w18_7045_stage20, by decide +kernel⟩
  · exact ⟨w18_7045_stage21, by decide +kernel⟩
  · exact ⟨w18_7045_stage22, by decide +kernel⟩
  · exact ⟨w18_7045_stage23, by decide +kernel⟩
  · exact ⟨w18_7045_stage24, by decide +kernel⟩
  · exact ⟨w18_7045_stage25, by decide +kernel⟩
  · exact ⟨w18_7045_stage26, by decide +kernel⟩
  · exact ⟨w18_7045_stage27, by decide +kernel⟩
  · exact ⟨w18_7045_stage28, by decide +kernel⟩
  · exact ⟨w18_7045_stage29, by decide +kernel⟩
  · exact ⟨w18_7045_stage30, by decide +kernel⟩
  · exact ⟨w18_7045_stage31, by decide +kernel⟩
  · exact ⟨w18_7045_stage32, by decide +kernel⟩
  · exact ⟨w18_7045_stage33, by decide +kernel⟩
  · exact ⟨w18_7045_stage34, by decide +kernel⟩
  · exact ⟨w18_7045_stage35, by decide +kernel⟩
  · exact ⟨w18_7045_stage36, by decide +kernel⟩
  · exact ⟨w18_7045_stage37, by decide +kernel⟩
  · exact ⟨w18_7045_stage38, by decide +kernel⟩

theorem w18_7045_plain : feasible7045 win704518 .plain 50000000000 := by
  refine ⟨path7045W18, path7045W18_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W18
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w18_7045_plain

theorem w18_7045_sizes : sizeOK7045 win704518 ∧ win704518.ones 4 = win704518.ones 5 ∧
    common (xPlan win704518) ∧ win704518.h0.A ≤ 25000 :=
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

private def path7045W18pencil : List Stage := [
    ⟨⟨144, 196, 63, 63, 28, 44, 133⟩, 8, 3, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 30, 154⟩, 16, 5, false⟩,
    ⟨⟨130, 177, 55, 55, 25, 27, 167⟩, 18, 6, false⟩,
    ⟨⟨124, 169, 52, 52, 24, 21, 153⟩, 19, 7, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 19, 159⟩, 21, 8, true⟩,
    ⟨⟨113, 154, 46, 46, 17, 15, 142⟩, 17, 9, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 13, 139⟩, 16, 10, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 11, 131⟩, 15, 11, true⟩,
    ⟨⟨91, 125, 36, 36, 13, 11, 142⟩, 13, 12, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 8, 114⟩, 14, 13, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 123⟩, 15, 14, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 8, 133⟩, 15, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 142⟩, 17, 16, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 117⟩, 14, 17, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 6, 124⟩, 13, 18, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 119⟩, 13, 20, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 124⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 130⟩, 14, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 152⟩, 14, 26, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 160⟩, 16, 27, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 5, 165⟩, 18, 28, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 173⟩, 15, 29, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 5, 177⟩, 17, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 147⟩, 13, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 4, 156⟩, 16, 33, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 4, 161⟩, 16, 34, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 165⟩, 14, 35, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 168⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 176⟩, 13, 37, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 4, 177⟩, 17, 38, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 4, 184⟩, 17, 39, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 191⟩, 15, 40, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 196⟩, 15, 41, true⟩]

private theorem path7045W18pencil_ready : ∀ s ∈ path7045W18pencil, ready7045 win704518 s := by
  intro s hs
  simp only [path7045W18pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w18_7045_stage0, by decide +kernel⟩
  · exact ⟨w18_7045_stage1, by decide +kernel⟩
  · exact ⟨w18_7045_stage2, by decide +kernel⟩
  · exact ⟨w18_7045_stage3, by decide +kernel⟩
  · exact ⟨w18_7045_stage4, by decide +kernel⟩
  · exact ⟨w18_7045_stage5, by decide +kernel⟩
  · exact ⟨w18_7045_stage6, by decide +kernel⟩
  · exact ⟨w18_7045_stage7, by decide +kernel⟩
  · exact ⟨w18_7045_stage8, by decide +kernel⟩
  · exact ⟨w18_7045_stage9, by decide +kernel⟩
  · exact ⟨w18_7045_stage10, by decide +kernel⟩
  · exact ⟨w18_7045_stage11, by decide +kernel⟩
  · exact ⟨w18_7045_stage12, by decide +kernel⟩
  · exact ⟨w18_7045_stage13, by decide +kernel⟩
  · exact ⟨w18_7045_stage14, by decide +kernel⟩
  · exact ⟨w18_7045_stage15, by decide +kernel⟩
  · exact ⟨w18_7045_stage16, by decide +kernel⟩
  · exact ⟨w18_7045_stage17, by decide +kernel⟩
  · exact ⟨w18_7045_stage18, by decide +kernel⟩
  · exact ⟨w18_7045_stage19, by decide +kernel⟩
  · exact ⟨w18_7045_stage20, by decide +kernel⟩
  · exact ⟨w18_7045_stage21, by decide +kernel⟩
  · exact ⟨w18_7045_stage22, by decide +kernel⟩
  · exact ⟨w18_7045_stage23, by decide +kernel⟩
  · exact ⟨w18_7045_stage24, by decide +kernel⟩
  · exact ⟨w18_7045_stage25, by decide +kernel⟩
  · exact ⟨w18_7045_stage26, by decide +kernel⟩
  · exact ⟨w18_7045_stage27, by decide +kernel⟩
  · exact ⟨w18_7045_stage28, by decide +kernel⟩
  · exact ⟨w18_7045_stage29, by decide +kernel⟩
  · exact ⟨w18_7045_stage30, by decide +kernel⟩
  · exact ⟨w18_7045_stage31, by decide +kernel⟩
  · exact ⟨w18_7045_stage32, by decide +kernel⟩
  · exact ⟨w18_7045_stage33, by decide +kernel⟩
  · exact ⟨w18_7045_stage34, by decide +kernel⟩
  · exact ⟨w18_7045_stage35, by decide +kernel⟩
  · exact ⟨w18_7045_stage36, by decide +kernel⟩
  · exact ⟨w18_7045_stage37, by decide +kernel⟩
  · exact ⟨w18_7045_stage38, by decide +kernel⟩

theorem w18_7045_pencil : feasible7045 win704518 (.custom 1 1 2) 23500000000000000 := by
  refine ⟨path7045W18pencil, path7045W18pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W18pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w18_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W18triad : List Stage := [
    ⟨⟨144, 196, 63, 63, 28, 44, 133⟩, 8, 3, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 30, 154⟩, 16, 5, false⟩,
    ⟨⟨130, 177, 55, 55, 25, 27, 167⟩, 18, 6, false⟩,
    ⟨⟨123, 168, 52, 52, 26, 22, 160⟩, 19, 7, false⟩,
    ⟨⟨124, 169, 52, 52, 21, 19, 159⟩, 21, 8, true⟩,
    ⟨⟨113, 154, 46, 46, 17, 15, 142⟩, 17, 9, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 13, 139⟩, 16, 10, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 11, 131⟩, 15, 11, true⟩,
    ⟨⟨91, 125, 36, 36, 13, 11, 142⟩, 13, 12, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 8, 114⟩, 14, 13, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 123⟩, 15, 14, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 8, 133⟩, 15, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 8, 142⟩, 17, 16, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 117⟩, 14, 17, true⟩,
    ⟨⟨74, 101, 30, 30, 13, 6, 124⟩, 13, 18, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 119⟩, 13, 20, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 124⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 130⟩, 14, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 146⟩, 15, 25, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 152⟩, 14, 26, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 160⟩, 16, 27, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 5, 165⟩, 18, 28, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 173⟩, 15, 29, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 5, 177⟩, 17, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 147⟩, 13, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 4, 156⟩, 16, 33, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 4, 161⟩, 16, 34, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 165⟩, 14, 35, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 168⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 176⟩, 13, 37, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 4, 177⟩, 17, 38, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 4, 184⟩, 17, 39, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 191⟩, 15, 40, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 196⟩, 15, 41, true⟩]

private theorem path7045W18triad_ready : ∀ s ∈ path7045W18triad, ready7045 win704518 s := by
  intro s hs
  simp only [path7045W18triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w18_7045_stage0, by decide +kernel⟩
  · exact ⟨w18_7045_stage1, by decide +kernel⟩
  · exact ⟨w18_7045_stage2, by decide +kernel⟩
  · exact ⟨w18_7045_stage3, by decide +kernel⟩
  · exact ⟨w18_7045_stage82, by decide +kernel⟩
  · exact ⟨w18_7045_stage5, by decide +kernel⟩
  · exact ⟨w18_7045_stage6, by decide +kernel⟩
  · exact ⟨w18_7045_stage7, by decide +kernel⟩
  · exact ⟨w18_7045_stage8, by decide +kernel⟩
  · exact ⟨w18_7045_stage9, by decide +kernel⟩
  · exact ⟨w18_7045_stage10, by decide +kernel⟩
  · exact ⟨w18_7045_stage11, by decide +kernel⟩
  · exact ⟨w18_7045_stage12, by decide +kernel⟩
  · exact ⟨w18_7045_stage13, by decide +kernel⟩
  · exact ⟨w18_7045_stage14, by decide +kernel⟩
  · exact ⟨w18_7045_stage15, by decide +kernel⟩
  · exact ⟨w18_7045_stage16, by decide +kernel⟩
  · exact ⟨w18_7045_stage17, by decide +kernel⟩
  · exact ⟨w18_7045_stage18, by decide +kernel⟩
  · exact ⟨w18_7045_stage19, by decide +kernel⟩
  · exact ⟨w18_7045_stage20, by decide +kernel⟩
  · exact ⟨w18_7045_stage21, by decide +kernel⟩
  · exact ⟨w18_7045_stage22, by decide +kernel⟩
  · exact ⟨w18_7045_stage23, by decide +kernel⟩
  · exact ⟨w18_7045_stage24, by decide +kernel⟩
  · exact ⟨w18_7045_stage25, by decide +kernel⟩
  · exact ⟨w18_7045_stage26, by decide +kernel⟩
  · exact ⟨w18_7045_stage27, by decide +kernel⟩
  · exact ⟨w18_7045_stage28, by decide +kernel⟩
  · exact ⟨w18_7045_stage29, by decide +kernel⟩
  · exact ⟨w18_7045_stage30, by decide +kernel⟩
  · exact ⟨w18_7045_stage31, by decide +kernel⟩
  · exact ⟨w18_7045_stage32, by decide +kernel⟩
  · exact ⟨w18_7045_stage33, by decide +kernel⟩
  · exact ⟨w18_7045_stage34, by decide +kernel⟩
  · exact ⟨w18_7045_stage35, by decide +kernel⟩
  · exact ⟨w18_7045_stage36, by decide +kernel⟩
  · exact ⟨w18_7045_stage37, by decide +kernel⟩
  · exact ⟨w18_7045_stage38, by decide +kernel⟩

theorem w18_7045_triad : feasible7045 win704518 (.custom 5 2 3) 36500000000000000 := by
  refine ⟨path7045W18triad, path7045W18triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W18triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w18_7045_triad

end Koala7039

end BundlePiece2
