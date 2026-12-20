import ProximityPrize.SubmissionLower.Costs7044B2
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 75000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def cell21 : WindowCert :=
  { lo := 3201, hi := 3280
    ones := ![
    ⟨191, 260, 84, 84, 40, 1, 178270⟩,
    ⟨191, 260, 84, 84, 40, 1, 178270⟩,
    ⟨191, 260, 84, 84, 40, 1, 178270⟩,
    ⟨191, 260, 84, 84, 40, 1, 178270⟩,
    ⟨191, 260, 84, 84, 40, 1, 178270⟩,
    ⟨191, 260, 84, 84, 40, 1, 178270⟩,
    ⟨323, 439, 143, 143, 67, 7, 382522⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨367, 499, 163, 163, 78, 4, 2454⟩]
    h0 := ⟨44, 60, 18, 18, 8, 2, 100⟩
    h1 := ⟨44, 60, 18, 18, 8, 2, 100⟩
    mI := 0
    skI := ⟨44, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨44, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨44, 229, 73, 73, 35, 6, 1⟩
  }

def path21 : List Stage := [
  ⟨⟨168, 228, 73, 73, 34, 75, 151⟩, 5, 2, false⟩,
  ⟨⟨154, 209, 67, 67, 30, 50, 152⟩, 10, 3, false⟩,
  ⟨⟨140, 190, 60, 60, 28, 37, 151⟩, 13, 4, false⟩,
  ⟨⟨146, 199, 62, 62, 27, 34, 174⟩, 19, 5, false⟩,
  ⟨⟨124, 169, 52, 52, 23, 25, 155⟩, 17, 6, false⟩,
  ⟨⟨134, 183, 55, 55, 22, 24, 174⟩, 22, 7, true⟩,
  ⟨⟨114, 156, 47, 47, 18, 19, 159⟩, 18, 8, true⟩,
  ⟨⟨102, 140, 42, 42, 16, 16, 152⟩, 16, 9, true⟩,
  ⟨⟨95, 130, 38, 38, 15, 14, 149⟩, 15, 10, true⟩,
  ⟨⟨88, 120, 36, 36, 14, 11, 131⟩, 14, 13, true⟩,
  ⟨⟨77, 105, 31, 31, 13, 8, 125⟩, 13, 15, true⟩,
  ⟨⟨71, 97, 29, 29, 12, 6, 111⟩, 12, 18, true⟩,
  ⟨⟨66, 90, 26, 26, 11, 5, 113⟩, 11, 21, true⟩,
  ⟨⟨63, 86, 25, 25, 11, 5, 129⟩, 11, 24, true⟩,
  ⟨⟨63, 86, 25, 25, 12, 5, 147⟩, 12, 29, true⟩,
  ⟨⟨59, 81, 23, 23, 11, 4, 143⟩, 11, 35, true⟩,
  ⟨⟨54, 74, 22, 22, 10, 3, 128⟩, 10, 41, true⟩]

theorem cells21 : sizeOK cell21 ∧ cell21.ones 4 = cell21.ones 5 ∧ common (xPlan cell21) ∧
    cell21.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay21 : listOK cell21 .plain cell21.skI.A path21 ∧ checks (xPlan cell21) .plain ∧
    payTotal cell21 .plain path21 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path21
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_21_4 : rowCheck cell21.lo cell21.hi 1 (cell21.ones 4) = true := by
  change rowCheck 3201 3280 1 ⟨191, 260, 84, 84, 40, 1, 178270⟩ = true
  exact rowCheck_of_vals hTS_m191_260_84_84_40_1 hTR_m191_260_84_84_40_1 hPK_m191_260_84_84_40_1 (by decide +kernel)

private theorem row_21_6 : rowCheck cell21.lo cell21.hi 1 (cell21.ones 6) = true := by
  change rowCheck 3201 3280 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_21_7 : rowCheck cell21.lo cell21.hi 1 (cell21.ones 7) = true := by
  change rowCheck 3201 3280 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_21_8 : rowCheck cell21.lo cell21.hi 1 (cell21.ones 8) = true := by
  change rowCheck 3201 3280 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_21_9 : rowCheck cell21.lo cell21.hi 1 (cell21.ones 9) = true := by
  change rowCheck 3201 3280 1 ⟨367, 499, 163, 163, 78, 4, 2454⟩ = true
  exact rowCheck_of_vals hTS_m367_499_163_163_78_4 hTR_m367_499_163_163_78_4 hPK_m367_499_163_163_78_4 (by decide +kernel)

private theorem row_21_10 : rowCheck cell21.lo cell21.hi 2 cell21.h0 = true := by
  change rowCheck 3201 3280 2 ⟨44, 60, 18, 18, 8, 2, 100⟩ = true
  exact rowCheck_of_vals hTS_m44_60_18_18_8_2 hTR_m44_60_18_18_8_2 hPK_m44_60_18_18_8_2 (by decide +kernel)

theorem window21_ok : windowCheck cell21 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_21_4 row_21_4 row_21_4 row_21_4 row_21_4 row_21_4 row_21_6 row_21_7 row_21_8 row_21_9 row_21_10 row_21_10

private theorem proof21stage0 :
    skewCheck cell21.lo cell21.hi 25000 5 ⟨168, 228, 73, 73, 34, 75, 151⟩ = true := by
  change skewCheck 3201 3280 25000 5 ⟨168, 228, 73, 73, 34, 75, 151⟩ = true
  exact skewCheck_of_vals hTS_m168_228_73_73_34_75 hTR_m168_228_73_73_34_75 hPK_m168_228_73_73_34_5 hPK_m168_228_73_73_34_75 (by decide +kernel)

private theorem proof21stage1 :
    skewCheck cell21.lo cell21.hi 25000 10 ⟨154, 209, 67, 67, 30, 50, 152⟩ = true := by
  change skewCheck 3201 3280 25000 10 ⟨154, 209, 67, 67, 30, 50, 152⟩ = true
  exact skewCheck_of_vals hTS_m154_209_67_67_30_50 hTR_m154_209_67_67_30_50 hPK_m154_209_67_67_30_10 hPK_m154_209_67_67_30_50 (by decide +kernel)

private theorem proof21stage2 :
    skewCheck cell21.lo cell21.hi 25000 13 ⟨140, 190, 60, 60, 28, 37, 151⟩ = true := by
  change skewCheck 3201 3280 25000 13 ⟨140, 190, 60, 60, 28, 37, 151⟩ = true
  exact skewCheck_of_vals hTS_m140_190_60_60_28_37 hTR_m140_190_60_60_28_37 hPK_m140_190_60_60_28_13 hPK_m140_190_60_60_28_37 (by decide +kernel)

private theorem proof21stage3 :
    skewCheck cell21.lo cell21.hi 25000 19 ⟨146, 199, 62, 62, 27, 34, 174⟩ = true := by
  change skewCheck 3201 3280 25000 19 ⟨146, 199, 62, 62, 27, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_m146_199_62_62_27_34 hTR_m146_199_62_62_27_34 hPK_m146_199_62_62_27_19 hPK_m146_199_62_62_27_34 (by decide +kernel)

private theorem proof21stage4 :
    skewCheck cell21.lo cell21.hi 25000 17 ⟨124, 169, 52, 52, 23, 25, 155⟩ = true := by
  change skewCheck 3201 3280 25000 17 ⟨124, 169, 52, 52, 23, 25, 155⟩ = true
  exact skewCheck_of_vals hTS_m124_169_52_52_23_25 hTR_m124_169_52_52_23_25 hPK_m124_169_52_52_23_17 hPK_m124_169_52_52_23_25 (by decide +kernel)

private theorem proof21stage5 :
    skewCheck cell21.lo cell21.hi 25000 22 ⟨134, 183, 55, 55, 22, 24, 174⟩ = true := by
  change skewCheck 3201 3280 25000 22 ⟨134, 183, 55, 55, 22, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_m134_183_55_55_22_24 hTR_m134_183_55_55_22_24 hPK_m134_183_55_55_22_22 hPK_m134_183_55_55_22_24 (by decide +kernel)

private theorem proof21stage6 :
    skewCheck cell21.lo cell21.hi 25000 18 ⟨114, 156, 47, 47, 18, 19, 159⟩ = true := by
  change skewCheck 3201 3280 25000 18 ⟨114, 156, 47, 47, 18, 19, 159⟩ = true
  exact skewCheck_of_vals hTS_m114_156_47_47_18_19 hTR_m114_156_47_47_18_19 hPK_m114_156_47_47_18_18 hPK_m114_156_47_47_18_19 (by decide +kernel)

private theorem proof21stage7 :
    skewCheck cell21.lo cell21.hi 25000 16 ⟨102, 140, 42, 42, 16, 16, 152⟩ = true := by
  change skewCheck 3201 3280 25000 16 ⟨102, 140, 42, 42, 16, 16, 152⟩ = true
  exact skewCheck_of_vals hTS_m102_140_42_42_16_16 hTR_m102_140_42_42_16_16 hPK_m102_140_42_42_16_16 hPK_m102_140_42_42_16_16 (by decide +kernel)

private theorem proof21stage8 :
    skewCheck cell21.lo cell21.hi 25000 15 ⟨95, 130, 38, 38, 15, 14, 149⟩ = true := by
  change skewCheck 3201 3280 25000 15 ⟨95, 130, 38, 38, 15, 14, 149⟩ = true
  exact skewCheck_of_vals hTS_m95_130_38_38_15_14 hTR_m95_130_38_38_15_14 hPK_m95_130_38_38_15_15 hPK_m95_130_38_38_15_14 (by decide +kernel)

private theorem proof21stage9 :
    skewCheck cell21.lo cell21.hi 25000 14 ⟨88, 120, 36, 36, 14, 11, 131⟩ = true := by
  change skewCheck 3201 3280 25000 14 ⟨88, 120, 36, 36, 14, 11, 131⟩ = true
  exact skewCheck_of_vals hTS_m88_120_36_36_14_11 hTR_m88_120_36_36_14_11 hPK_m88_120_36_36_14_14 hPK_m88_120_36_36_14_11 (by decide +kernel)

private theorem proof21stage10 :
    skewCheck cell21.lo cell21.hi 25000 13 ⟨77, 105, 31, 31, 13, 8, 125⟩ = true := by
  change skewCheck 3201 3280 25000 13 ⟨77, 105, 31, 31, 13, 8, 125⟩ = true
  exact skewCheck_of_vals hTS_m77_105_31_31_13_8 hTR_m77_105_31_31_13_8 hPK_m77_105_31_31_13_13 hPK_m77_105_31_31_13_8 (by decide +kernel)

private theorem proof21stage11 :
    skewCheck cell21.lo cell21.hi 25000 12 ⟨71, 97, 29, 29, 12, 6, 111⟩ = true := by
  change skewCheck 3201 3280 25000 12 ⟨71, 97, 29, 29, 12, 6, 111⟩ = true
  exact skewCheck_of_vals hTS_m71_97_29_29_12_6 hTR_m71_97_29_29_12_6 hPK_m71_97_29_29_12_12 hPK_m71_97_29_29_12_6 (by decide +kernel)

private theorem proof21stage12 :
    skewCheck cell21.lo cell21.hi 25000 11 ⟨66, 90, 26, 26, 11, 5, 113⟩ = true := by
  change skewCheck 3201 3280 25000 11 ⟨66, 90, 26, 26, 11, 5, 113⟩ = true
  exact skewCheck_of_vals hTS_m66_90_26_26_11_5 hTR_m66_90_26_26_11_5 hPK_m66_90_26_26_11_11 hPK_m66_90_26_26_11_5 (by decide +kernel)

private theorem proof21stage13 :
    skewCheck cell21.lo cell21.hi 25000 11 ⟨63, 86, 25, 25, 11, 5, 129⟩ = true := by
  change skewCheck 3201 3280 25000 11 ⟨63, 86, 25, 25, 11, 5, 129⟩ = true
  exact skewCheck_of_vals hTS_m63_86_25_25_11_5 hTR_m63_86_25_25_11_5 hPK_m63_86_25_25_11_11 hPK_m63_86_25_25_11_5 (by decide +kernel)

private theorem proof21stage14 :
    skewCheck cell21.lo cell21.hi 25000 12 ⟨63, 86, 25, 25, 12, 5, 147⟩ = true := by
  change skewCheck 3201 3280 25000 12 ⟨63, 86, 25, 25, 12, 5, 147⟩ = true
  exact skewCheck_of_vals hTS_m63_86_25_25_12_5 hTR_m63_86_25_25_12_5 hPK_m63_86_25_25_12_12 hPK_m63_86_25_25_12_5 (by decide +kernel)

private theorem proof21stage15 :
    skewCheck cell21.lo cell21.hi 25000 11 ⟨59, 81, 23, 23, 11, 4, 143⟩ = true := by
  change skewCheck 3201 3280 25000 11 ⟨59, 81, 23, 23, 11, 4, 143⟩ = true
  exact skewCheck_of_vals hTS_m59_81_23_23_11_4 hTR_m59_81_23_23_11_4 hPK_m59_81_23_23_11_11 hPK_m59_81_23_23_11_4 (by decide +kernel)

private theorem proof21stage16 :
    skewCheck cell21.lo cell21.hi 25000 10 ⟨54, 74, 22, 22, 10, 3, 128⟩ = true := by
  change skewCheck 3201 3280 25000 10 ⟨54, 74, 22, 22, 10, 3, 128⟩ = true
  exact skewCheck_of_vals hTS_m54_74_22_22_10_3 hTR_m54_74_22_22_10_3 hPK_m54_74_22_22_10_10 hPK_m54_74_22_22_10_3 (by decide +kernel)

private theorem ready21 : ∀ s ∈ path21, ready cell21 s := by
  intro s hs
  simp only [path21, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof21stage0, by decide +kernel⟩
  · exact ⟨proof21stage1, by decide +kernel⟩
  · exact ⟨proof21stage2, by decide +kernel⟩
  · exact ⟨proof21stage3, by decide +kernel⟩
  · exact ⟨proof21stage4, by decide +kernel⟩
  · exact ⟨proof21stage5, by decide +kernel⟩
  · exact ⟨proof21stage6, by decide +kernel⟩
  · exact ⟨proof21stage7, by decide +kernel⟩
  · exact ⟨proof21stage8, by decide +kernel⟩
  · exact ⟨proof21stage9, by decide +kernel⟩
  · exact ⟨proof21stage10, by decide +kernel⟩
  · exact ⟨proof21stage11, by decide +kernel⟩
  · exact ⟨proof21stage12, by decide +kernel⟩
  · exact ⟨proof21stage13, by decide +kernel⟩
  · exact ⟨proof21stage14, by decide +kernel⟩
  · exact ⟨proof21stage15, by decide +kernel⟩
  · exact ⟨proof21stage16, by decide +kernel⟩

theorem schedule21_ok : feasible cell21 .plain 50000000000 :=
  ⟨path21,ready21,pay21⟩

private lemma endPair21 : feasible cell21 (.custom 2 1 2) 16240000000000000 := by
  refine ⟨path21, ready21, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path21
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endTri21 : feasible cell21 (.custom 5 2 3) 23750000000000000 := by
  refine ⟨path21, ready21, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path21
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endNine21 : feasible cell21 (.custom 9 2 3) 26700000000000000 := by
  refine ⟨path21, ready21, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path21
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endLong21 : feasible cell21 (.custom 10 2 3) 29550000000000000 := by
  refine ⟨path21, ready21, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path21
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding21 : Funding cell21 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2600) h)
  midPair := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2900) h)
  upperPair := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 3200) h)
  endPair := fun _ _ => endPair21
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2750) h)
  tallTri := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 2900) h)
  upperTri := fun h _ => False.elim ((by decide +kernel : ¬cell21.lo ≤ 3200) h)
  endTri := fun _ _ => endTri21
  endNine := fun _ _ => endNine21
  endLong := fun _ _ => endLong21


end Koala7039
