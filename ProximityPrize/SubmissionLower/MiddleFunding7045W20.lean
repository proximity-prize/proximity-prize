import ProximityPrize.SubmissionLower.MiddleDimensions7045W20
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W20 : List Stage := [
    ⟨⟨144, 196, 63, 63, 28, 42, 128⟩, 8, 3, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨140, 191, 59, 59, 27, 32, 164⟩, 17, 5, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 28, 173⟩, 19, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 25, 181⟩, 23, 7, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 134⟩, 18, 9, true⟩,
    ⟨⟨98, 134, 40, 40, 14, 13, 139⟩, 14, 10, true⟩,
    ⟨⟨91, 125, 37, 37, 13, 12, 142⟩, 13, 12, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 114⟩, 13, 13, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 8, 124⟩, 15, 14, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 8, 134⟩, 13, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 126⟩, 13, 16, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 125⟩, 13, 18, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 113⟩, 12, 19, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 119⟩, 14, 20, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 130⟩, 15, 22, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 137⟩, 12, 23, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 143⟩, 16, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 149⟩, 15, 25, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 155⟩, 13, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 159⟩, 13, 27, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 167⟩, 17, 28, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 138⟩, 11, 29, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 142⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 148⟩, 13, 32, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 157⟩, 12, 33, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 161⟩, 15, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 172⟩, 14, 38, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 186⟩, 16, 39, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 191⟩, 15, 40, true⟩]

private theorem path7045W20_ready : ∀ s ∈ path7045W20, ready7045 win704520 s := by
  intro s hs
  simp only [path7045W20, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w20_7045_stage0, by decide +kernel⟩
  · exact ⟨w20_7045_stage1, by decide +kernel⟩
  · exact ⟨w20_7045_stage2, by decide +kernel⟩
  · exact ⟨w20_7045_stage3, by decide +kernel⟩
  · exact ⟨w20_7045_stage4, by decide +kernel⟩
  · exact ⟨w20_7045_stage5, by decide +kernel⟩
  · exact ⟨w20_7045_stage6, by decide +kernel⟩
  · exact ⟨w20_7045_stage7, by decide +kernel⟩
  · exact ⟨w20_7045_stage8, by decide +kernel⟩
  · exact ⟨w20_7045_stage9, by decide +kernel⟩
  · exact ⟨w20_7045_stage10, by decide +kernel⟩
  · exact ⟨w20_7045_stage11, by decide +kernel⟩
  · exact ⟨w20_7045_stage12, by decide +kernel⟩
  · exact ⟨w20_7045_stage13, by decide +kernel⟩
  · exact ⟨w20_7045_stage14, by decide +kernel⟩
  · exact ⟨w20_7045_stage15, by decide +kernel⟩
  · exact ⟨w20_7045_stage16, by decide +kernel⟩
  · exact ⟨w20_7045_stage17, by decide +kernel⟩
  · exact ⟨w20_7045_stage18, by decide +kernel⟩
  · exact ⟨w20_7045_stage19, by decide +kernel⟩
  · exact ⟨w20_7045_stage20, by decide +kernel⟩
  · exact ⟨w20_7045_stage21, by decide +kernel⟩
  · exact ⟨w20_7045_stage22, by decide +kernel⟩
  · exact ⟨w20_7045_stage23, by decide +kernel⟩
  · exact ⟨w20_7045_stage24, by decide +kernel⟩
  · exact ⟨w20_7045_stage25, by decide +kernel⟩
  · exact ⟨w20_7045_stage26, by decide +kernel⟩
  · exact ⟨w20_7045_stage27, by decide +kernel⟩
  · exact ⟨w20_7045_stage28, by decide +kernel⟩
  · exact ⟨w20_7045_stage29, by decide +kernel⟩
  · exact ⟨w20_7045_stage30, by decide +kernel⟩
  · exact ⟨w20_7045_stage31, by decide +kernel⟩
  · exact ⟨w20_7045_stage32, by decide +kernel⟩
  · exact ⟨w20_7045_stage33, by decide +kernel⟩

theorem w20_7045_plain : feasible7045 win704520 .plain 50000000000 := by
  refine ⟨path7045W20, path7045W20_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W20
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w20_7045_plain

theorem w20_7045_sizes : sizeOK7045 win704520 ∧ win704520.ones 4 = win704520.ones 5 ∧
    common (xPlan win704520) ∧ win704520.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W20pair : List Stage := [
    ⟨⟨144, 196, 63, 63, 28, 42, 128⟩, 8, 3, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 30, 153⟩, 16, 5, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 28, 173⟩, 19, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 25, 181⟩, 23, 7, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 134⟩, 18, 9, true⟩,
    ⟨⟨98, 134, 40, 40, 14, 13, 139⟩, 14, 10, true⟩,
    ⟨⟨91, 125, 37, 37, 13, 12, 142⟩, 13, 12, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 114⟩, 13, 13, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 8, 124⟩, 15, 14, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 8, 134⟩, 13, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 126⟩, 13, 16, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 125⟩, 13, 18, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 113⟩, 12, 19, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 119⟩, 14, 20, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 130⟩, 15, 22, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 137⟩, 12, 23, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 143⟩, 16, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 149⟩, 15, 25, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 155⟩, 13, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 159⟩, 13, 27, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 167⟩, 17, 28, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 138⟩, 11, 29, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 142⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 148⟩, 13, 32, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 157⟩, 12, 33, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 161⟩, 15, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 172⟩, 14, 38, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 186⟩, 16, 39, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 191⟩, 15, 40, true⟩]

private theorem path7045W20pair_ready : ∀ s ∈ path7045W20pair, ready7045 win704520 s := by
  intro s hs
  simp only [path7045W20pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w20_7045_stage0, by decide +kernel⟩
  · exact ⟨w20_7045_stage1, by decide +kernel⟩
  · exact ⟨w20_7045_stage34, by decide +kernel⟩
  · exact ⟨w20_7045_stage3, by decide +kernel⟩
  · exact ⟨w20_7045_stage4, by decide +kernel⟩
  · exact ⟨w20_7045_stage5, by decide +kernel⟩
  · exact ⟨w20_7045_stage6, by decide +kernel⟩
  · exact ⟨w20_7045_stage7, by decide +kernel⟩
  · exact ⟨w20_7045_stage8, by decide +kernel⟩
  · exact ⟨w20_7045_stage9, by decide +kernel⟩
  · exact ⟨w20_7045_stage10, by decide +kernel⟩
  · exact ⟨w20_7045_stage11, by decide +kernel⟩
  · exact ⟨w20_7045_stage12, by decide +kernel⟩
  · exact ⟨w20_7045_stage13, by decide +kernel⟩
  · exact ⟨w20_7045_stage14, by decide +kernel⟩
  · exact ⟨w20_7045_stage15, by decide +kernel⟩
  · exact ⟨w20_7045_stage16, by decide +kernel⟩
  · exact ⟨w20_7045_stage17, by decide +kernel⟩
  · exact ⟨w20_7045_stage18, by decide +kernel⟩
  · exact ⟨w20_7045_stage19, by decide +kernel⟩
  · exact ⟨w20_7045_stage20, by decide +kernel⟩
  · exact ⟨w20_7045_stage21, by decide +kernel⟩
  · exact ⟨w20_7045_stage22, by decide +kernel⟩
  · exact ⟨w20_7045_stage23, by decide +kernel⟩
  · exact ⟨w20_7045_stage24, by decide +kernel⟩
  · exact ⟨w20_7045_stage25, by decide +kernel⟩
  · exact ⟨w20_7045_stage26, by decide +kernel⟩
  · exact ⟨w20_7045_stage27, by decide +kernel⟩
  · exact ⟨w20_7045_stage28, by decide +kernel⟩
  · exact ⟨w20_7045_stage29, by decide +kernel⟩
  · exact ⟨w20_7045_stage30, by decide +kernel⟩
  · exact ⟨w20_7045_stage31, by decide +kernel⟩
  · exact ⟨w20_7045_stage32, by decide +kernel⟩
  · exact ⟨w20_7045_stage33, by decide +kernel⟩

theorem w20_7045_pair : feasible7045 win704520 (.custom 1 1 2) 23500000000000000 := by
  refine ⟨path7045W20pair, path7045W20pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W20pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w20_7045_pair

private def path7045W20triad : List Stage := [
    ⟨⟨136, 185, 58, 58, 28, 41, 125⟩, 7, 3, false⟩,
    ⟨⟨136, 185, 59, 59, 28, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 30, 153⟩, 16, 5, false⟩,
    ⟨⟨132, 180, 56, 56, 26, 28, 173⟩, 19, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 25, 181⟩, 23, 7, true⟩,
    ⟨⟨118, 161, 49, 49, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨109, 149, 45, 45, 18, 14, 134⟩, 18, 9, true⟩,
    ⟨⟨98, 134, 40, 40, 14, 13, 139⟩, 14, 10, true⟩,
    ⟨⟨91, 125, 37, 37, 13, 12, 142⟩, 13, 12, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 114⟩, 13, 13, true⟩,
    ⟨⟨82, 112, 34, 34, 15, 8, 124⟩, 15, 14, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 8, 134⟩, 13, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 126⟩, 13, 16, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 125⟩, 13, 18, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 5, 113⟩, 12, 19, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 119⟩, 14, 20, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 130⟩, 15, 22, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 137⟩, 12, 23, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 143⟩, 16, 24, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 149⟩, 15, 25, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 155⟩, 13, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 159⟩, 13, 27, true⟩,
    ⟨⟨71, 97, 29, 29, 12, 5, 167⟩, 17, 28, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 138⟩, 11, 29, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 142⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 148⟩, 13, 32, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 157⟩, 12, 33, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 161⟩, 15, 34, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 172⟩, 14, 38, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 186⟩, 16, 39, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 191⟩, 15, 40, true⟩]

private theorem path7045W20triad_ready : ∀ s ∈ path7045W20triad, ready7045 win704520 s := by
  intro s hs
  simp only [path7045W20triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w20_7045_stage35, by decide +kernel⟩
  · exact ⟨w20_7045_stage1, by decide +kernel⟩
  · exact ⟨w20_7045_stage34, by decide +kernel⟩
  · exact ⟨w20_7045_stage3, by decide +kernel⟩
  · exact ⟨w20_7045_stage4, by decide +kernel⟩
  · exact ⟨w20_7045_stage5, by decide +kernel⟩
  · exact ⟨w20_7045_stage6, by decide +kernel⟩
  · exact ⟨w20_7045_stage7, by decide +kernel⟩
  · exact ⟨w20_7045_stage8, by decide +kernel⟩
  · exact ⟨w20_7045_stage9, by decide +kernel⟩
  · exact ⟨w20_7045_stage10, by decide +kernel⟩
  · exact ⟨w20_7045_stage11, by decide +kernel⟩
  · exact ⟨w20_7045_stage12, by decide +kernel⟩
  · exact ⟨w20_7045_stage13, by decide +kernel⟩
  · exact ⟨w20_7045_stage14, by decide +kernel⟩
  · exact ⟨w20_7045_stage15, by decide +kernel⟩
  · exact ⟨w20_7045_stage16, by decide +kernel⟩
  · exact ⟨w20_7045_stage17, by decide +kernel⟩
  · exact ⟨w20_7045_stage18, by decide +kernel⟩
  · exact ⟨w20_7045_stage19, by decide +kernel⟩
  · exact ⟨w20_7045_stage20, by decide +kernel⟩
  · exact ⟨w20_7045_stage21, by decide +kernel⟩
  · exact ⟨w20_7045_stage22, by decide +kernel⟩
  · exact ⟨w20_7045_stage23, by decide +kernel⟩
  · exact ⟨w20_7045_stage24, by decide +kernel⟩
  · exact ⟨w20_7045_stage25, by decide +kernel⟩
  · exact ⟨w20_7045_stage26, by decide +kernel⟩
  · exact ⟨w20_7045_stage27, by decide +kernel⟩
  · exact ⟨w20_7045_stage28, by decide +kernel⟩
  · exact ⟨w20_7045_stage29, by decide +kernel⟩
  · exact ⟨w20_7045_stage30, by decide +kernel⟩
  · exact ⟨w20_7045_stage31, by decide +kernel⟩
  · exact ⟨w20_7045_stage32, by decide +kernel⟩
  · exact ⟨w20_7045_stage33, by decide +kernel⟩

theorem w20_7045_triad : feasible7045 win704520 (.custom 5 2 3) 36500000000000000 := by
  refine ⟨path7045W20triad, path7045W20triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W20triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w20_7045_triad

end Koala7039
