import ProximityPrize.SubmissionLower.MiddleDimensions7045W23
import ProximityPrize.SubmissionLower.MiddleNumerics7045
import ProximityPrize.SubmissionLower.ScopedNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W23 : List Stage := [
    ⟨⟨157, 214, 69, 69, 32, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 29, 36, 147⟩, 14, 4, false⟩,
    ⟨⟨143, 195, 60, 60, 29, 34, 174⟩, 18, 5, false⟩,
    ⟨⟨131, 178, 56, 56, 26, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem path7045W23_ready : ∀ s ∈ path7045W23, scopedReadyNumerics7045 win704523 s := by
  intro s hs
  simp only [path7045W23, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage1, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage2, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage3, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w23_7045_plain : scopedFeasibleNumerics7045 win704523 .plain 50000000000 := by
  refine ⟨path7045W23, path7045W23_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W23
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_7045_plain

theorem w23_7045_sizes : sizeOK7045 win704523 ∧ win704523.ones 4 = win704523.ones 5 ∧
    common (xPlan win704523) ∧ win704523.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W23pair : List Stage := [
    ⟨⟨157, 214, 69, 69, 32, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 31, 55, 167⟩, 9, 3, false⟩,
    ⟨⟨135, 184, 58, 58, 27, 35, 143⟩, 12, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 31, 159⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 56, 56, 26, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem path7045W23pair_ready : ∀ s ∈ path7045W23pair, scopedReadyNumerics7045 win704523 s := by
  intro s hs
  simp only [path7045W23pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage38, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage39, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w23_7045_pair : scopedFeasibleNumerics7045 win704523 (.custom 2 1 2) 13880000000000000 := by
  refine ⟨path7045W23pair, path7045W23pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W23pair
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_7045_pair

private def path7045W23triad : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 31, 55, 167⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 34, 139⟩, 12, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 31, 159⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 56, 56, 26, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem path7045W23triad_ready : ∀ s ∈ path7045W23triad, scopedReadyNumerics7045 win704523 s := by
  intro s hs
  simp only [path7045W23triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage40, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage41, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage39, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w23_7045_triad : scopedFeasibleNumerics7045 win704523 (.custom 5 2 3) 22240000000000000 := by
  refine ⟨path7045W23triad, path7045W23triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W23triad
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_7045_triad

private def path7045W23nine : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 31, 55, 167⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 34, 139⟩, 12, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 31, 159⟩, 17, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 26, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem path7045W23nine_ready : ∀ s ∈ path7045W23nine, scopedReadyNumerics7045 win704523 s := by
  intro s hs
  simp only [path7045W23nine, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage40, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage41, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage39, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage42, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w23_7045_nine : scopedFeasibleNumerics7045 win704523 (.custom 9 2 3) 24140000000000000 := by
  refine ⟨path7045W23nine, path7045W23nine_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W23nine
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_7045_nine

private def path7045W23long : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 31, 55, 167⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 34, 139⟩, 12, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 31, 159⟩, 17, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 26, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem path7045W23long_ready : ∀ s ∈ path7045W23long, scopedReadyNumerics7045 win704523 s := by
  intro s hs
  simp only [path7045W23long, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage40, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage41, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage39, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage42, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w23_7045_long : scopedFeasibleNumerics7045 win704523 (.custom 10 2 3) 26670000000000000 := by
  refine ⟨path7045W23long, path7045W23long_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W23long
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_7045_long

end Koala7039
