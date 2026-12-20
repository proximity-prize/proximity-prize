import ProximityPrize.SubmissionLower.MiddleDimensions7045W22
import ProximityPrize.SubmissionLower.MiddleNumerics7045
import ProximityPrize.SubmissionLower.ScopedNumerics7045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 34000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A

private def path7045W22 : List Stage := [
    ⟨⟨170, 231, 74, 74, 35, 76, 153⟩, 5, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 37, 151⟩, 14, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 32, 164⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 57, 57, 27, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 24, 174⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 19, 159⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 16, 152⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 38, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 10, 119⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 9, 118⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 8, 114⟩, 12, 13, true⟩,
    ⟨⟨75, 103, 30, 30, 12, 8, 125⟩, 12, 14, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 118⟩, 13, 15, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 127⟩, 13, 16, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 118⟩, 13, 17, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 143⟩, 16, 18, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 112⟩, 11, 19, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 5, 131⟩, 10, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 136⟩, 15, 23, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 149⟩, 11, 25, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 123⟩, 11, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 161⟩, 14, 27, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 132⟩, 13, 28, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 137⟩, 12, 29, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 140⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 146⟩, 15, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 150⟩, 14, 33, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 162⟩, 13, 34, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 24, 24, 11, 4, 172⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 173⟩, 15, 37, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 134⟩, 12, 38, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 186⟩, 14, 39, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 143⟩, 14, 40, true⟩]

private theorem path7045W22_ready : ∀ s ∈ path7045W22, scopedReadyNumerics7045 win704522 s := by
  intro s hs
  simp only [path7045W22, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w22_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage1, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage2, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage3, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w22_7045_plain : scopedFeasibleNumerics7045 win704522 .plain 50000000000 := by
  refine ⟨path7045W22, path7045W22_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W22
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w22_7045_plain

theorem w22_7045_sizes : sizeOK7045 win704522 ∧ win704522.ones 4 = win704522.ones 5 ∧
    common (xPlan win704522) ∧ win704522.h0.A ≤ 25000 :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private def path7045W22pair : List Stage := [
    ⟨⟨170, 231, 74, 74, 35, 76, 153⟩, 5, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 37, 151⟩, 14, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 32, 164⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 57, 57, 27, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 24, 174⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 19, 159⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 16, 152⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 38, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 10, 119⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 9, 118⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 8, 114⟩, 12, 13, true⟩,
    ⟨⟨75, 103, 30, 30, 12, 8, 125⟩, 12, 14, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 118⟩, 13, 15, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 127⟩, 13, 16, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 118⟩, 13, 17, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 143⟩, 16, 18, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 112⟩, 11, 19, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 5, 131⟩, 10, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 136⟩, 15, 23, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 149⟩, 11, 25, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 123⟩, 11, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 161⟩, 14, 27, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 132⟩, 13, 28, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 137⟩, 12, 29, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 140⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 146⟩, 15, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 150⟩, 14, 33, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 162⟩, 13, 34, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 24, 24, 11, 4, 172⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 173⟩, 15, 37, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 134⟩, 12, 38, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 186⟩, 14, 39, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 143⟩, 14, 40, true⟩]

private theorem path7045W22pair_ready : ∀ s ∈ path7045W22pair, scopedReadyNumerics7045 win704522 s := by
  intro s hs
  simp only [path7045W22pair, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w22_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage1, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage2, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage3, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w22_7045_pair : scopedFeasibleNumerics7045 win704522 (.custom 2 1 2) 14225000000000000 := by
  refine ⟨path7045W22pair, path7045W22pair_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W22pair
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w22_7045_pair

private def path7045W22triad : List Stage := [
    ⟨⟨170, 231, 74, 74, 35, 76, 153⟩, 5, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 37, 151⟩, 14, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 32, 164⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 57, 57, 27, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 24, 174⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 19, 159⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 16, 152⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 38, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 10, 119⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 9, 118⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 8, 114⟩, 12, 13, true⟩,
    ⟨⟨75, 103, 30, 30, 12, 8, 125⟩, 12, 14, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 118⟩, 13, 15, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 127⟩, 13, 16, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 118⟩, 13, 17, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 143⟩, 16, 18, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 112⟩, 11, 19, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 5, 131⟩, 10, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 136⟩, 15, 23, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 149⟩, 11, 25, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 123⟩, 11, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 161⟩, 14, 27, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 132⟩, 13, 28, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 137⟩, 12, 29, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 140⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 146⟩, 15, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 150⟩, 14, 33, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 162⟩, 13, 34, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 24, 24, 11, 4, 172⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 173⟩, 15, 37, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 134⟩, 12, 38, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 186⟩, 14, 39, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 143⟩, 14, 40, true⟩]

private theorem path7045W22triad_ready : ∀ s ∈ path7045W22triad, scopedReadyNumerics7045 win704522 s := by
  intro s hs
  simp only [path7045W22triad, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w22_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage1, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage2, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage3, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w22_7045_triad : scopedFeasibleNumerics7045 win704522 (.custom 5 2 3) 21950000000000000 := by
  refine ⟨path7045W22triad, path7045W22triad_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W22triad
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w22_7045_triad

private def path7045W22nine : List Stage := [
    ⟨⟨170, 231, 74, 74, 35, 76, 153⟩, 5, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 37, 151⟩, 14, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 32, 164⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 57, 57, 27, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 24, 174⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 19, 159⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 16, 152⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 38, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 10, 119⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 9, 118⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 8, 114⟩, 12, 13, true⟩,
    ⟨⟨75, 103, 30, 30, 12, 8, 125⟩, 12, 14, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 118⟩, 13, 15, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 127⟩, 13, 16, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 118⟩, 13, 17, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 143⟩, 16, 18, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 112⟩, 11, 19, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 5, 131⟩, 10, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 136⟩, 15, 23, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 149⟩, 11, 25, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 123⟩, 11, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 161⟩, 14, 27, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 132⟩, 13, 28, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 137⟩, 12, 29, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 140⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 146⟩, 15, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 150⟩, 14, 33, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 162⟩, 13, 34, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 24, 24, 11, 4, 172⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 173⟩, 15, 37, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 134⟩, 12, 38, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 186⟩, 14, 39, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 143⟩, 14, 40, true⟩]

private theorem path7045W22nine_ready : ∀ s ∈ path7045W22nine, scopedReadyNumerics7045 win704522 s := by
  intro s hs
  simp only [path7045W22nine, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w22_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage1, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage2, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage3, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w22_7045_nine : scopedFeasibleNumerics7045 win704522 (.custom 9 2 3) 26700000000000000 := by
  refine ⟨path7045W22nine, path7045W22nine_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W22nine
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w22_7045_nine

private def path7045W22long : List Stage := [
    ⟨⟨170, 231, 74, 74, 35, 76, 153⟩, 5, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 48, 146⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 30, 37, 151⟩, 14, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 32, 164⟩, 17, 5, false⟩,
    ⟨⟨131, 178, 57, 57, 27, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 24, 174⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 19, 159⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 16, 152⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 38, 15, 13, 139⟩, 15, 10, true⟩,
    ⟨⟨89, 122, 36, 36, 13, 10, 119⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 9, 118⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 8, 114⟩, 12, 13, true⟩,
    ⟨⟨75, 103, 30, 30, 12, 8, 125⟩, 12, 14, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 118⟩, 13, 15, true⟩,
    ⟨⟨73, 100, 30, 30, 12, 7, 127⟩, 13, 16, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 118⟩, 13, 17, true⟩,
    ⟨⟨77, 105, 31, 31, 13, 7, 143⟩, 16, 18, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 112⟩, 11, 19, true⟩,
    ⟨⟨73, 100, 29, 29, 12, 6, 139⟩, 15, 20, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 125⟩, 12, 21, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 5, 131⟩, 10, 22, true⟩,
    ⟨⟨69, 94, 28, 28, 13, 5, 136⟩, 15, 23, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 141⟩, 13, 24, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 149⟩, 11, 25, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 123⟩, 11, 26, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 161⟩, 14, 27, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 132⟩, 13, 28, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 137⟩, 12, 29, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 140⟩, 12, 30, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 4, 146⟩, 15, 31, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 150⟩, 14, 33, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 162⟩, 13, 34, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨63, 86, 24, 24, 11, 4, 172⟩, 14, 36, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 173⟩, 15, 37, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 134⟩, 12, 38, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 186⟩, 14, 39, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 143⟩, 14, 40, true⟩]

private theorem path7045W22long_ready : ∀ s ∈ path7045W22long, scopedReadyNumerics7045 win704522 s := by
  intro s hs
  simp only [path7045W22long, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w22_7045_stage0, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage1, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage2, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage3, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage4, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage5, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage6, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage7, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage8, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage9, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage10, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage11, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage12, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage13, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage14, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage15, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage16, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage17, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage18, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage19, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage20, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage21, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage22, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage23, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage24, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage25, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage26, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage27, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage28, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage29, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage30, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage31, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage32, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage33, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage34, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage35, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage36, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩
  · exact ⟨⟨w22_7045_stage37, by decide +kernel⟩, by unfold Koala7014.Bezout4Cap.Chamber4; decide +kernel⟩

theorem w22_7045_long : scopedFeasibleNumerics7045 win704522 (.custom 10 2 3) 27250000000000000 := by
  refine ⟨path7045W22long, path7045W22long_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold path7045W22long
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w22_7045_long

end Koala7039
