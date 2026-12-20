import ProximityPrize.SubmissionLower.MiddleDimensions7045W21
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W21 : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 29, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 27, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨140, 191, 59, 59, 27, 30, 154⟩, 17, 5, false⟩,
    ⟨⟨128, 175, 54, 54, 25, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 167⟩, 23, 7, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 15, 143⟩, 18, 9, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 11, 130⟩, 13, 11, true⟩,
    ⟨⟨84, 115, 34, 34, 13, 9, 119⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 9, 129⟩, 12, 13, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 7, 111⟩, 14, 14, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 119⟩, 12, 15, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 111⟩, 12, 16, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 135⟩, 15, 17, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 125⟩, 12, 18, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 124⟩, 15, 21, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 131⟩, 12, 22, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 136⟩, 10, 23, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 123⟩, 12, 26, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 161⟩, 16, 27, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 166⟩, 14, 28, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 138⟩, 13, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 139⟩, 13, 30, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 148⟩, 12, 31, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 151⟩, 15, 32, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 154⟩, 15, 33, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 159⟩, 14, 35, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 172⟩, 16, 36, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 175⟩, 15, 38, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 185⟩, 15, 39, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 142⟩, 12, 40, true⟩,
    ⟨⟨61, 83, 24, 24, 11, 3, 147⟩, 14, 41, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 3, 149⟩, 13, 42, true⟩]

private theorem path7045W21_ready : ∀ s ∈ path7045W21, ready7045 win704521 s := by
  intro s hs
  simp only [path7045W21, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w21_7045_stage0, by decide +kernel⟩
  · exact ⟨w21_7045_stage1, by decide +kernel⟩
  · exact ⟨w21_7045_stage2, by decide +kernel⟩
  · exact ⟨w21_7045_stage3, by decide +kernel⟩
  · exact ⟨w21_7045_stage4, by decide +kernel⟩
  · exact ⟨w21_7045_stage5, by decide +kernel⟩
  · exact ⟨w21_7045_stage6, by decide +kernel⟩
  · exact ⟨w21_7045_stage7, by decide +kernel⟩
  · exact ⟨w21_7045_stage8, by decide +kernel⟩
  · exact ⟨w21_7045_stage9, by decide +kernel⟩
  · exact ⟨w21_7045_stage10, by decide +kernel⟩
  · exact ⟨w21_7045_stage11, by decide +kernel⟩
  · exact ⟨w21_7045_stage12, by decide +kernel⟩
  · exact ⟨w21_7045_stage13, by decide +kernel⟩
  · exact ⟨w21_7045_stage14, by decide +kernel⟩
  · exact ⟨w21_7045_stage15, by decide +kernel⟩
  · exact ⟨w21_7045_stage16, by decide +kernel⟩
  · exact ⟨w21_7045_stage17, by decide +kernel⟩
  · exact ⟨w21_7045_stage18, by decide +kernel⟩
  · exact ⟨w21_7045_stage19, by decide +kernel⟩
  · exact ⟨w21_7045_stage20, by decide +kernel⟩
  · exact ⟨w21_7045_stage21, by decide +kernel⟩
  · exact ⟨w21_7045_stage22, by decide +kernel⟩
  · exact ⟨w21_7045_stage23, by decide +kernel⟩
  · exact ⟨w21_7045_stage24, by decide +kernel⟩
  · exact ⟨w21_7045_stage25, by decide +kernel⟩
  · exact ⟨w21_7045_stage26, by decide +kernel⟩
  · exact ⟨w21_7045_stage27, by decide +kernel⟩
  · exact ⟨w21_7045_stage28, by decide +kernel⟩
  · exact ⟨w21_7045_stage29, by decide +kernel⟩
  · exact ⟨w21_7045_stage30, by decide +kernel⟩
  · exact ⟨w21_7045_stage31, by decide +kernel⟩
  · exact ⟨w21_7045_stage32, by decide +kernel⟩
  · exact ⟨w21_7045_stage33, by decide +kernel⟩
  · exact ⟨w21_7045_stage34, by decide +kernel⟩
  · exact ⟨w21_7045_stage35, by decide +kernel⟩
  · exact ⟨w21_7045_stage36, by decide +kernel⟩
  · exact ⟨w21_7045_stage37, by decide +kernel⟩
  · exact ⟨w21_7045_stage38, by decide +kernel⟩

theorem w21_7045_plain : feasible7045 win704521 .plain 50000000000 := by
  refine ⟨path7045W21, path7045W21_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W21
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w21_7045_plain

theorem w21_7045_sizes : sizeOK7045 win704521 ∧ win704521.ones 4 = win704521.ones 5 ∧
    common (xPlan win704521) ∧ win704521.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W21pair : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 29, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 27, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨140, 191, 59, 59, 27, 30, 154⟩, 17, 5, false⟩,
    ⟨⟨128, 175, 54, 54, 25, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 167⟩, 23, 7, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 15, 143⟩, 18, 9, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 11, 130⟩, 13, 11, true⟩,
    ⟨⟨84, 115, 34, 34, 13, 9, 119⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 9, 129⟩, 12, 13, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 7, 111⟩, 14, 14, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 119⟩, 12, 15, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 111⟩, 12, 16, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 135⟩, 15, 17, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 125⟩, 12, 18, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 124⟩, 15, 21, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 131⟩, 12, 22, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 136⟩, 10, 23, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 123⟩, 12, 26, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 161⟩, 16, 27, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 166⟩, 14, 28, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 138⟩, 13, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 139⟩, 13, 30, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 148⟩, 12, 31, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 151⟩, 15, 32, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 154⟩, 15, 33, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 159⟩, 14, 35, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 172⟩, 16, 36, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 175⟩, 15, 38, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 185⟩, 15, 39, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 142⟩, 12, 40, true⟩,
    ⟨⟨61, 83, 24, 24, 11, 3, 147⟩, 14, 41, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 3, 149⟩, 13, 42, true⟩]

private theorem path7045W21pair_ready : ∀ s ∈ path7045W21pair, ready7045 win704521 s := by
  intro s hs
  simp only [path7045W21pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w21_7045_stage0, by decide +kernel⟩
  · exact ⟨w21_7045_stage1, by decide +kernel⟩
  · exact ⟨w21_7045_stage2, by decide +kernel⟩
  · exact ⟨w21_7045_stage3, by decide +kernel⟩
  · exact ⟨w21_7045_stage4, by decide +kernel⟩
  · exact ⟨w21_7045_stage5, by decide +kernel⟩
  · exact ⟨w21_7045_stage6, by decide +kernel⟩
  · exact ⟨w21_7045_stage7, by decide +kernel⟩
  · exact ⟨w21_7045_stage8, by decide +kernel⟩
  · exact ⟨w21_7045_stage9, by decide +kernel⟩
  · exact ⟨w21_7045_stage10, by decide +kernel⟩
  · exact ⟨w21_7045_stage11, by decide +kernel⟩
  · exact ⟨w21_7045_stage12, by decide +kernel⟩
  · exact ⟨w21_7045_stage13, by decide +kernel⟩
  · exact ⟨w21_7045_stage14, by decide +kernel⟩
  · exact ⟨w21_7045_stage15, by decide +kernel⟩
  · exact ⟨w21_7045_stage16, by decide +kernel⟩
  · exact ⟨w21_7045_stage17, by decide +kernel⟩
  · exact ⟨w21_7045_stage18, by decide +kernel⟩
  · exact ⟨w21_7045_stage19, by decide +kernel⟩
  · exact ⟨w21_7045_stage20, by decide +kernel⟩
  · exact ⟨w21_7045_stage21, by decide +kernel⟩
  · exact ⟨w21_7045_stage22, by decide +kernel⟩
  · exact ⟨w21_7045_stage23, by decide +kernel⟩
  · exact ⟨w21_7045_stage24, by decide +kernel⟩
  · exact ⟨w21_7045_stage25, by decide +kernel⟩
  · exact ⟨w21_7045_stage26, by decide +kernel⟩
  · exact ⟨w21_7045_stage27, by decide +kernel⟩
  · exact ⟨w21_7045_stage28, by decide +kernel⟩
  · exact ⟨w21_7045_stage29, by decide +kernel⟩
  · exact ⟨w21_7045_stage30, by decide +kernel⟩
  · exact ⟨w21_7045_stage31, by decide +kernel⟩
  · exact ⟨w21_7045_stage32, by decide +kernel⟩
  · exact ⟨w21_7045_stage33, by decide +kernel⟩
  · exact ⟨w21_7045_stage34, by decide +kernel⟩
  · exact ⟨w21_7045_stage35, by decide +kernel⟩
  · exact ⟨w21_7045_stage36, by decide +kernel⟩
  · exact ⟨w21_7045_stage37, by decide +kernel⟩
  · exact ⟨w21_7045_stage38, by decide +kernel⟩

theorem w21_7045_pair : feasible7045 win704521 (.custom 2 1 2) 16240000000000000 := by
  refine ⟨path7045W21pair, path7045W21pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W21pair
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w21_7045_pair

private def path7045W21triad : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 29, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 27, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 28, 144⟩, 16, 5, false⟩,
    ⟨⟨128, 175, 54, 54, 25, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 167⟩, 23, 7, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 15, 143⟩, 18, 9, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 11, 130⟩, 13, 11, true⟩,
    ⟨⟨84, 115, 34, 34, 13, 9, 119⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 9, 129⟩, 12, 13, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 7, 111⟩, 14, 14, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 119⟩, 12, 15, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 111⟩, 12, 16, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 135⟩, 15, 17, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 125⟩, 12, 18, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 124⟩, 15, 21, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 131⟩, 12, 22, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 136⟩, 10, 23, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 123⟩, 12, 26, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 161⟩, 16, 27, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 166⟩, 14, 28, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 138⟩, 13, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 139⟩, 13, 30, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 148⟩, 12, 31, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 151⟩, 15, 32, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 154⟩, 15, 33, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 159⟩, 14, 35, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 172⟩, 16, 36, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 175⟩, 15, 38, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 185⟩, 15, 39, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 142⟩, 12, 40, true⟩,
    ⟨⟨61, 83, 24, 24, 11, 3, 147⟩, 14, 41, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 3, 149⟩, 13, 42, true⟩]

private theorem path7045W21triad_ready : ∀ s ∈ path7045W21triad, ready7045 win704521 s := by
  intro s hs
  simp only [path7045W21triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w21_7045_stage0, by decide +kernel⟩
  · exact ⟨w21_7045_stage1, by decide +kernel⟩
  · exact ⟨w21_7045_stage2, by decide +kernel⟩
  · exact ⟨w21_7045_stage39, by decide +kernel⟩
  · exact ⟨w21_7045_stage4, by decide +kernel⟩
  · exact ⟨w21_7045_stage5, by decide +kernel⟩
  · exact ⟨w21_7045_stage6, by decide +kernel⟩
  · exact ⟨w21_7045_stage7, by decide +kernel⟩
  · exact ⟨w21_7045_stage8, by decide +kernel⟩
  · exact ⟨w21_7045_stage9, by decide +kernel⟩
  · exact ⟨w21_7045_stage10, by decide +kernel⟩
  · exact ⟨w21_7045_stage11, by decide +kernel⟩
  · exact ⟨w21_7045_stage12, by decide +kernel⟩
  · exact ⟨w21_7045_stage13, by decide +kernel⟩
  · exact ⟨w21_7045_stage14, by decide +kernel⟩
  · exact ⟨w21_7045_stage15, by decide +kernel⟩
  · exact ⟨w21_7045_stage16, by decide +kernel⟩
  · exact ⟨w21_7045_stage17, by decide +kernel⟩
  · exact ⟨w21_7045_stage18, by decide +kernel⟩
  · exact ⟨w21_7045_stage19, by decide +kernel⟩
  · exact ⟨w21_7045_stage20, by decide +kernel⟩
  · exact ⟨w21_7045_stage21, by decide +kernel⟩
  · exact ⟨w21_7045_stage22, by decide +kernel⟩
  · exact ⟨w21_7045_stage23, by decide +kernel⟩
  · exact ⟨w21_7045_stage24, by decide +kernel⟩
  · exact ⟨w21_7045_stage25, by decide +kernel⟩
  · exact ⟨w21_7045_stage26, by decide +kernel⟩
  · exact ⟨w21_7045_stage27, by decide +kernel⟩
  · exact ⟨w21_7045_stage28, by decide +kernel⟩
  · exact ⟨w21_7045_stage29, by decide +kernel⟩
  · exact ⟨w21_7045_stage30, by decide +kernel⟩
  · exact ⟨w21_7045_stage31, by decide +kernel⟩
  · exact ⟨w21_7045_stage32, by decide +kernel⟩
  · exact ⟨w21_7045_stage33, by decide +kernel⟩
  · exact ⟨w21_7045_stage34, by decide +kernel⟩
  · exact ⟨w21_7045_stage35, by decide +kernel⟩
  · exact ⟨w21_7045_stage36, by decide +kernel⟩
  · exact ⟨w21_7045_stage37, by decide +kernel⟩
  · exact ⟨w21_7045_stage38, by decide +kernel⟩

theorem w21_7045_triad : feasible7045 win704521 (.custom 5 2 3) 23750000000000000 := by
  refine ⟨path7045W21triad, path7045W21triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W21triad
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w21_7045_triad

private def path7045W21nine : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 29, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 27, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 28, 144⟩, 16, 5, false⟩,
    ⟨⟨128, 175, 54, 54, 25, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 167⟩, 23, 7, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 15, 143⟩, 18, 9, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 11, 130⟩, 13, 11, true⟩,
    ⟨⟨84, 115, 34, 34, 13, 9, 119⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 9, 129⟩, 12, 13, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 7, 111⟩, 14, 14, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 119⟩, 12, 15, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 111⟩, 12, 16, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 135⟩, 15, 17, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 125⟩, 12, 18, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 124⟩, 15, 21, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 131⟩, 12, 22, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 136⟩, 10, 23, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 123⟩, 12, 26, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 161⟩, 16, 27, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 166⟩, 14, 28, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 138⟩, 13, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 139⟩, 13, 30, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 148⟩, 12, 31, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 151⟩, 15, 32, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 154⟩, 15, 33, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 159⟩, 14, 35, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 172⟩, 16, 36, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 175⟩, 15, 38, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 185⟩, 15, 39, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 142⟩, 12, 40, true⟩,
    ⟨⟨61, 83, 24, 24, 11, 3, 147⟩, 14, 41, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 3, 149⟩, 13, 42, true⟩]

private theorem path7045W21nine_ready : ∀ s ∈ path7045W21nine, ready7045 win704521 s := by
  intro s hs
  simp only [path7045W21nine, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w21_7045_stage0, by decide +kernel⟩
  · exact ⟨w21_7045_stage1, by decide +kernel⟩
  · exact ⟨w21_7045_stage2, by decide +kernel⟩
  · exact ⟨w21_7045_stage39, by decide +kernel⟩
  · exact ⟨w21_7045_stage4, by decide +kernel⟩
  · exact ⟨w21_7045_stage5, by decide +kernel⟩
  · exact ⟨w21_7045_stage6, by decide +kernel⟩
  · exact ⟨w21_7045_stage7, by decide +kernel⟩
  · exact ⟨w21_7045_stage8, by decide +kernel⟩
  · exact ⟨w21_7045_stage9, by decide +kernel⟩
  · exact ⟨w21_7045_stage10, by decide +kernel⟩
  · exact ⟨w21_7045_stage11, by decide +kernel⟩
  · exact ⟨w21_7045_stage12, by decide +kernel⟩
  · exact ⟨w21_7045_stage13, by decide +kernel⟩
  · exact ⟨w21_7045_stage14, by decide +kernel⟩
  · exact ⟨w21_7045_stage15, by decide +kernel⟩
  · exact ⟨w21_7045_stage16, by decide +kernel⟩
  · exact ⟨w21_7045_stage17, by decide +kernel⟩
  · exact ⟨w21_7045_stage18, by decide +kernel⟩
  · exact ⟨w21_7045_stage19, by decide +kernel⟩
  · exact ⟨w21_7045_stage20, by decide +kernel⟩
  · exact ⟨w21_7045_stage21, by decide +kernel⟩
  · exact ⟨w21_7045_stage22, by decide +kernel⟩
  · exact ⟨w21_7045_stage23, by decide +kernel⟩
  · exact ⟨w21_7045_stage24, by decide +kernel⟩
  · exact ⟨w21_7045_stage25, by decide +kernel⟩
  · exact ⟨w21_7045_stage26, by decide +kernel⟩
  · exact ⟨w21_7045_stage27, by decide +kernel⟩
  · exact ⟨w21_7045_stage28, by decide +kernel⟩
  · exact ⟨w21_7045_stage29, by decide +kernel⟩
  · exact ⟨w21_7045_stage30, by decide +kernel⟩
  · exact ⟨w21_7045_stage31, by decide +kernel⟩
  · exact ⟨w21_7045_stage32, by decide +kernel⟩
  · exact ⟨w21_7045_stage33, by decide +kernel⟩
  · exact ⟨w21_7045_stage34, by decide +kernel⟩
  · exact ⟨w21_7045_stage35, by decide +kernel⟩
  · exact ⟨w21_7045_stage36, by decide +kernel⟩
  · exact ⟨w21_7045_stage37, by decide +kernel⟩
  · exact ⟨w21_7045_stage38, by decide +kernel⟩

theorem w21_7045_nine : feasible7045 win704521 (.custom 9 2 3) 26700000000000000 := by
  refine ⟨path7045W21nine, path7045W21nine_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W21nine
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w21_7045_nine

private def path7045W21long : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 72, 145⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 29, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 27, 36, 147⟩, 12, 4, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 28, 144⟩, 16, 5, false⟩,
    ⟨⟨128, 175, 54, 54, 25, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨138, 188, 58, 58, 23, 23, 167⟩, 23, 7, true⟩,
    ⟨⟨117, 160, 48, 48, 19, 20, 167⟩, 19, 8, true⟩,
    ⟨⟨107, 146, 44, 44, 18, 15, 143⟩, 18, 9, true⟩,
    ⟨⟨96, 131, 39, 39, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 11, 130⟩, 13, 11, true⟩,
    ⟨⟨84, 115, 34, 34, 13, 9, 119⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 9, 129⟩, 12, 13, true⟩,
    ⟨⟨79, 108, 33, 33, 14, 7, 111⟩, 14, 14, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 119⟩, 12, 15, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 111⟩, 12, 16, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 135⟩, 15, 17, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 125⟩, 12, 18, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 6, 132⟩, 14, 19, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 119⟩, 12, 20, true⟩,
    ⟨⟨72, 98, 29, 29, 13, 5, 124⟩, 15, 21, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 131⟩, 12, 22, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 136⟩, 10, 23, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 143⟩, 15, 24, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 148⟩, 13, 25, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 123⟩, 12, 26, true⟩,
    ⟨⟨69, 94, 28, 28, 12, 5, 161⟩, 16, 27, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 5, 166⟩, 14, 28, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 138⟩, 13, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 139⟩, 13, 30, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 148⟩, 12, 31, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 151⟩, 15, 32, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 154⟩, 15, 33, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 159⟩, 14, 35, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 172⟩, 16, 36, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 175⟩, 15, 38, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 185⟩, 15, 39, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 142⟩, 12, 40, true⟩,
    ⟨⟨61, 83, 24, 24, 11, 3, 147⟩, 14, 41, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 3, 149⟩, 13, 42, true⟩]

private theorem path7045W21long_ready : ∀ s ∈ path7045W21long, ready7045 win704521 s := by
  intro s hs
  simp only [path7045W21long, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w21_7045_stage0, by decide +kernel⟩
  · exact ⟨w21_7045_stage1, by decide +kernel⟩
  · exact ⟨w21_7045_stage2, by decide +kernel⟩
  · exact ⟨w21_7045_stage39, by decide +kernel⟩
  · exact ⟨w21_7045_stage4, by decide +kernel⟩
  · exact ⟨w21_7045_stage5, by decide +kernel⟩
  · exact ⟨w21_7045_stage6, by decide +kernel⟩
  · exact ⟨w21_7045_stage7, by decide +kernel⟩
  · exact ⟨w21_7045_stage8, by decide +kernel⟩
  · exact ⟨w21_7045_stage9, by decide +kernel⟩
  · exact ⟨w21_7045_stage10, by decide +kernel⟩
  · exact ⟨w21_7045_stage11, by decide +kernel⟩
  · exact ⟨w21_7045_stage12, by decide +kernel⟩
  · exact ⟨w21_7045_stage13, by decide +kernel⟩
  · exact ⟨w21_7045_stage14, by decide +kernel⟩
  · exact ⟨w21_7045_stage15, by decide +kernel⟩
  · exact ⟨w21_7045_stage16, by decide +kernel⟩
  · exact ⟨w21_7045_stage17, by decide +kernel⟩
  · exact ⟨w21_7045_stage18, by decide +kernel⟩
  · exact ⟨w21_7045_stage19, by decide +kernel⟩
  · exact ⟨w21_7045_stage20, by decide +kernel⟩
  · exact ⟨w21_7045_stage21, by decide +kernel⟩
  · exact ⟨w21_7045_stage22, by decide +kernel⟩
  · exact ⟨w21_7045_stage23, by decide +kernel⟩
  · exact ⟨w21_7045_stage24, by decide +kernel⟩
  · exact ⟨w21_7045_stage25, by decide +kernel⟩
  · exact ⟨w21_7045_stage26, by decide +kernel⟩
  · exact ⟨w21_7045_stage27, by decide +kernel⟩
  · exact ⟨w21_7045_stage28, by decide +kernel⟩
  · exact ⟨w21_7045_stage29, by decide +kernel⟩
  · exact ⟨w21_7045_stage30, by decide +kernel⟩
  · exact ⟨w21_7045_stage31, by decide +kernel⟩
  · exact ⟨w21_7045_stage32, by decide +kernel⟩
  · exact ⟨w21_7045_stage33, by decide +kernel⟩
  · exact ⟨w21_7045_stage34, by decide +kernel⟩
  · exact ⟨w21_7045_stage35, by decide +kernel⟩
  · exact ⟨w21_7045_stage36, by decide +kernel⟩
  · exact ⟨w21_7045_stage37, by decide +kernel⟩
  · exact ⟨w21_7045_stage38, by decide +kernel⟩

theorem w21_7045_long : feasible7045 win704521 (.custom 10 2 3) 29800000000000000 := by
  refine ⟨path7045W21long, path7045W21long_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W21long
  simp only [listOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w21_7045_long

end Koala7039
