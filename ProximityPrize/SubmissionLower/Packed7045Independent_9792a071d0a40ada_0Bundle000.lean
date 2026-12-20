import ProximityPrize.SubmissionLower.MiddleDimensions7045W16
import ProximityPrize.SubmissionLower.MiddleNumerics7045

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W16 : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 34, 139⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 140⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 26, 161⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 155⟩, 21, 7, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 22, 182⟩, 20, 8, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 17, 161⟩, 19, 9, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 148⟩, 18, 10, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 161⟩, 16, 11, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 11, 143⟩, 15, 13, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 138⟩, 14, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 124⟩, 15, 16, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 134⟩, 15, 17, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 6, 123⟩, 14, 18, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 6, 132⟩, 13, 19, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 133⟩, 14, 20, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 124⟩, 14, 21, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 130⟩, 12, 22, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 132⟩, 12, 23, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 149⟩, 12, 25, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 153⟩, 12, 26, true⟩,
    ⟨⟨71, 97, 29, 29, 14, 5, 160⟩, 14, 27, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 167⟩, 13, 29, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 143⟩, 11, 30, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 4, 144⟩, 12, 32, true⟩,
    ⟨⟨69, 94, 28, 28, 14, 4, 153⟩, 14, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 167⟩, 12, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 175⟩, 11, 38, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 3, 138⟩, 12, 39, true⟩,
    ⟨⟨65, 89, 26, 26, 13, 4, 191⟩, 13, 42, true⟩]

private theorem path7045W16_ready : ∀ s ∈ path7045W16, ready7045 win704516 s := by
  intro s hs
  simp only [path7045W16, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w16_7045_stage0, by decide +kernel⟩
  · exact ⟨w16_7045_stage1, by decide +kernel⟩
  · exact ⟨w16_7045_stage2, by decide +kernel⟩
  · exact ⟨w16_7045_stage3, by decide +kernel⟩
  · exact ⟨w16_7045_stage4, by decide +kernel⟩
  · exact ⟨w16_7045_stage5, by decide +kernel⟩
  · exact ⟨w16_7045_stage6, by decide +kernel⟩
  · exact ⟨w16_7045_stage7, by decide +kernel⟩
  · exact ⟨w16_7045_stage8, by decide +kernel⟩
  · exact ⟨w16_7045_stage9, by decide +kernel⟩
  · exact ⟨w16_7045_stage10, by decide +kernel⟩
  · exact ⟨w16_7045_stage11, by decide +kernel⟩
  · exact ⟨w16_7045_stage12, by decide +kernel⟩
  · exact ⟨w16_7045_stage13, by decide +kernel⟩
  · exact ⟨w16_7045_stage14, by decide +kernel⟩
  · exact ⟨w16_7045_stage15, by decide +kernel⟩
  · exact ⟨w16_7045_stage16, by decide +kernel⟩
  · exact ⟨w16_7045_stage17, by decide +kernel⟩
  · exact ⟨w16_7045_stage18, by decide +kernel⟩
  · exact ⟨w16_7045_stage19, by decide +kernel⟩
  · exact ⟨w16_7045_stage20, by decide +kernel⟩
  · exact ⟨w16_7045_stage21, by decide +kernel⟩
  · exact ⟨w16_7045_stage22, by decide +kernel⟩
  · exact ⟨w16_7045_stage23, by decide +kernel⟩
  · exact ⟨w16_7045_stage24, by decide +kernel⟩
  · exact ⟨w16_7045_stage25, by decide +kernel⟩
  · exact ⟨w16_7045_stage26, by decide +kernel⟩
  · exact ⟨w16_7045_stage27, by decide +kernel⟩
  · exact ⟨w16_7045_stage28, by decide +kernel⟩
  · exact ⟨w16_7045_stage29, by decide +kernel⟩
  · exact ⟨w16_7045_stage30, by decide +kernel⟩

theorem w16_7045_plain : feasible7045 win704516 .plain 50000000000 := by
  refine ⟨path7045W16, path7045W16_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W16
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w16_7045_plain

theorem w16_7045_sizes : sizeOK7045 win704516 ∧ win704516.ones 4 = win704516.ones 5 ∧
    common (xPlan win704516) ∧ win704516.h0.A ≤ 25000 :=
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

private def path7045W16pencil : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 34, 139⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 140⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 26, 161⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 155⟩, 21, 7, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 22, 182⟩, 20, 8, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 17, 161⟩, 19, 9, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 148⟩, 18, 10, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 161⟩, 16, 11, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 11, 143⟩, 15, 13, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 138⟩, 14, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 124⟩, 15, 16, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 134⟩, 15, 17, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 6, 123⟩, 14, 18, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 6, 132⟩, 13, 19, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 133⟩, 14, 20, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 124⟩, 14, 21, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 130⟩, 12, 22, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 132⟩, 12, 23, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 149⟩, 12, 25, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 153⟩, 12, 26, true⟩,
    ⟨⟨71, 97, 29, 29, 14, 5, 160⟩, 14, 27, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 167⟩, 13, 29, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 143⟩, 11, 30, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 4, 144⟩, 12, 32, true⟩,
    ⟨⟨69, 94, 28, 28, 14, 4, 153⟩, 14, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 167⟩, 12, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 175⟩, 11, 38, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 3, 138⟩, 12, 39, true⟩,
    ⟨⟨65, 89, 26, 26, 13, 4, 191⟩, 13, 42, true⟩]

private theorem path7045W16pencil_ready : ∀ s ∈ path7045W16pencil, ready7045 win704516 s := by
  intro s hs
  simp only [path7045W16pencil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w16_7045_stage0, by decide +kernel⟩
  · exact ⟨w16_7045_stage1, by decide +kernel⟩
  · exact ⟨w16_7045_stage2, by decide +kernel⟩
  · exact ⟨w16_7045_stage3, by decide +kernel⟩
  · exact ⟨w16_7045_stage4, by decide +kernel⟩
  · exact ⟨w16_7045_stage5, by decide +kernel⟩
  · exact ⟨w16_7045_stage6, by decide +kernel⟩
  · exact ⟨w16_7045_stage7, by decide +kernel⟩
  · exact ⟨w16_7045_stage8, by decide +kernel⟩
  · exact ⟨w16_7045_stage9, by decide +kernel⟩
  · exact ⟨w16_7045_stage10, by decide +kernel⟩
  · exact ⟨w16_7045_stage11, by decide +kernel⟩
  · exact ⟨w16_7045_stage12, by decide +kernel⟩
  · exact ⟨w16_7045_stage13, by decide +kernel⟩
  · exact ⟨w16_7045_stage14, by decide +kernel⟩
  · exact ⟨w16_7045_stage15, by decide +kernel⟩
  · exact ⟨w16_7045_stage16, by decide +kernel⟩
  · exact ⟨w16_7045_stage17, by decide +kernel⟩
  · exact ⟨w16_7045_stage18, by decide +kernel⟩
  · exact ⟨w16_7045_stage19, by decide +kernel⟩
  · exact ⟨w16_7045_stage20, by decide +kernel⟩
  · exact ⟨w16_7045_stage21, by decide +kernel⟩
  · exact ⟨w16_7045_stage22, by decide +kernel⟩
  · exact ⟨w16_7045_stage23, by decide +kernel⟩
  · exact ⟨w16_7045_stage24, by decide +kernel⟩
  · exact ⟨w16_7045_stage25, by decide +kernel⟩
  · exact ⟨w16_7045_stage26, by decide +kernel⟩
  · exact ⟨w16_7045_stage27, by decide +kernel⟩
  · exact ⟨w16_7045_stage28, by decide +kernel⟩
  · exact ⟨w16_7045_stage29, by decide +kernel⟩
  · exact ⟨w16_7045_stage30, by decide +kernel⟩

theorem w16_7045_pencil : feasible7045 win704516 (.custom 1 1 2) 25700000000000000 := by
  refine ⟨path7045W16pencil, path7045W16pencil_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W16pencil
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w16_7045_pencil

end Koala7039

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W16triad36 : List Stage := [
    ⟨⟨153, 208, 66, 66, 29, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 26, 34, 139⟩, 11, 4, false⟩,
    ⟨⟨134, 183, 57, 57, 26, 28, 140⟩, 14, 5, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 26, 161⟩, 19, 6, false⟩,
    ⟨⟨135, 184, 57, 57, 26, 22, 155⟩, 21, 7, false⟩,
    ⟨⟨129, 176, 53, 53, 20, 22, 182⟩, 20, 8, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 17, 161⟩, 19, 9, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 148⟩, 18, 10, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 161⟩, 16, 11, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 11, 143⟩, 15, 13, true⟩,
    ⟨⟨88, 120, 36, 36, 14, 9, 138⟩, 14, 15, true⟩,
    ⟨⟨85, 116, 35, 35, 15, 7, 124⟩, 15, 16, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 7, 134⟩, 15, 17, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 6, 123⟩, 14, 18, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 6, 132⟩, 13, 19, true⟩,
    ⟨⟨77, 105, 32, 32, 14, 6, 133⟩, 14, 20, true⟩,
    ⟨⟨76, 104, 31, 31, 14, 5, 124⟩, 14, 21, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 5, 130⟩, 12, 22, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 132⟩, 12, 23, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 149⟩, 12, 25, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 153⟩, 12, 26, true⟩,
    ⟨⟨71, 97, 29, 29, 14, 5, 160⟩, 14, 27, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 167⟩, 13, 29, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 143⟩, 11, 30, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 4, 144⟩, 12, 32, true⟩,
    ⟨⟨69, 94, 28, 28, 14, 4, 153⟩, 14, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 167⟩, 12, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 175⟩, 11, 38, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 3, 138⟩, 12, 39, true⟩,
    ⟨⟨65, 89, 26, 26, 13, 4, 191⟩, 13, 42, true⟩]

private theorem path7045W16triad36_ready : ∀ s ∈ path7045W16triad36, ready7045 win704516 s := by
  intro s hs
  simp only [path7045W16triad36, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w16_7045_stage0, by decide +kernel⟩
  · exact ⟨w16_7045_stage1, by decide +kernel⟩
  · exact ⟨w16_7045_stage2, by decide +kernel⟩
  · exact ⟨w16_7045_stage3, by decide +kernel⟩
  · exact ⟨w16_7045_stage4, by decide +kernel⟩
  · exact ⟨w16_7045_stage5, by decide +kernel⟩
  · exact ⟨w16_7045_stage6, by decide +kernel⟩
  · exact ⟨w16_7045_stage7, by decide +kernel⟩
  · exact ⟨w16_7045_stage8, by decide +kernel⟩
  · exact ⟨w16_7045_stage9, by decide +kernel⟩
  · exact ⟨w16_7045_stage10, by decide +kernel⟩
  · exact ⟨w16_7045_stage11, by decide +kernel⟩
  · exact ⟨w16_7045_stage12, by decide +kernel⟩
  · exact ⟨w16_7045_stage13, by decide +kernel⟩
  · exact ⟨w16_7045_stage14, by decide +kernel⟩
  · exact ⟨w16_7045_stage15, by decide +kernel⟩
  · exact ⟨w16_7045_stage16, by decide +kernel⟩
  · exact ⟨w16_7045_stage17, by decide +kernel⟩
  · exact ⟨w16_7045_stage18, by decide +kernel⟩
  · exact ⟨w16_7045_stage19, by decide +kernel⟩
  · exact ⟨w16_7045_stage20, by decide +kernel⟩
  · exact ⟨w16_7045_stage21, by decide +kernel⟩
  · exact ⟨w16_7045_stage22, by decide +kernel⟩
  · exact ⟨w16_7045_stage23, by decide +kernel⟩
  · exact ⟨w16_7045_stage24, by decide +kernel⟩
  · exact ⟨w16_7045_stage25, by decide +kernel⟩
  · exact ⟨w16_7045_stage26, by decide +kernel⟩
  · exact ⟨w16_7045_stage27, by decide +kernel⟩
  · exact ⟨w16_7045_stage28, by decide +kernel⟩
  · exact ⟨w16_7045_stage29, by decide +kernel⟩
  · exact ⟨w16_7045_stage30, by decide +kernel⟩

theorem w16_7045_triad36 : feasible7045 win704516 (.custom 5 2 3) 36000000000000000 := by
  refine ⟨path7045W16triad36, path7045W16triad36_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W16triad36
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w16_7045_triad36

end Koala7039

end BundlePiece2
