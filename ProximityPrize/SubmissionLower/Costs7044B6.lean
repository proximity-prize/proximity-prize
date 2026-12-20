import ProximityPrize.SubmissionLower.Costs7044B3
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 75000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def cell22 : WindowCert :=
  { lo := 3281, hi := 3349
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
    h0 := ⟨44, 60, 18, 18, 8, 2, 97⟩
    h1 := ⟨44, 60, 18, 18, 8, 2, 97⟩
    mI := 0
    skI := ⟨44, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨44, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨44, 229, 73, 73, 35, 6, 1⟩
  }

def path22 : List Stage := [
  ⟨⟨167, 227, 73, 73, 35, 77, 155⟩, 5, 2, false⟩,
  ⟨⟨147, 200, 63, 63, 29, 47, 143⟩, 9, 3, false⟩,
  ⟨⟨135, 184, 57, 57, 26, 39, 159⟩, 12, 4, false⟩,
  ⟨⟨120, 164, 51, 51, 24, 27, 139⟩, 13, 5, false⟩,
  ⟨⟨137, 187, 58, 58, 26, 28, 173⟩, 21, 6, false⟩,
  ⟨⟨131, 179, 54, 54, 21, 24, 174⟩, 21, 7, true⟩,
  ⟨⟨114, 156, 46, 46, 18, 21, 175⟩, 18, 9, true⟩,
  ⟨⟨93, 127, 38, 38, 15, 13, 139⟩, 15, 14, true⟩,
  ⟨⟨72, 99, 29, 29, 12, 7, 119⟩, 12, 22, true⟩,
  ⟨⟨65, 89, 26, 26, 13, 5, 136⟩, 13, 40, true⟩]

theorem cells22 : sizeOK cell22 ∧ cell22.ones 4 = cell22.ones 5 ∧ common (xPlan cell22) ∧
    cell22.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay22 : listOK cell22 .plain cell22.skI.A path22 ∧ checks (xPlan cell22) .plain ∧
    payTotal cell22 .plain path22 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path22
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_22_4 : rowCheck cell22.lo cell22.hi 1 (cell22.ones 4) = true := by
  change rowCheck 3281 3349 1 ⟨191, 260, 84, 84, 40, 1, 178270⟩ = true
  exact rowCheck_of_vals hTS_m191_260_84_84_40_1 hTR_m191_260_84_84_40_1 hPK_m191_260_84_84_40_1 (by decide +kernel)

private theorem row_22_6 : rowCheck cell22.lo cell22.hi 1 (cell22.ones 6) = true := by
  change rowCheck 3281 3349 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_22_7 : rowCheck cell22.lo cell22.hi 1 (cell22.ones 7) = true := by
  change rowCheck 3281 3349 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_22_8 : rowCheck cell22.lo cell22.hi 1 (cell22.ones 8) = true := by
  change rowCheck 3281 3349 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_22_9 : rowCheck cell22.lo cell22.hi 1 (cell22.ones 9) = true := by
  change rowCheck 3281 3349 1 ⟨367, 499, 163, 163, 78, 4, 2454⟩ = true
  exact rowCheck_of_vals hTS_m367_499_163_163_78_4 hTR_m367_499_163_163_78_4 hPK_m367_499_163_163_78_4 (by decide +kernel)

private theorem row_22_10 : rowCheck cell22.lo cell22.hi 2 cell22.h0 = true := by
  change rowCheck 3281 3349 2 ⟨44, 60, 18, 18, 8, 2, 97⟩ = true
  exact rowCheck_of_vals hTS_m44_60_18_18_8_2 hTR_m44_60_18_18_8_2 hPK_m44_60_18_18_8_2 (by decide +kernel)

theorem window22_ok : windowCheck cell22 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_22_4 row_22_4 row_22_4 row_22_4 row_22_4 row_22_4 row_22_6 row_22_7 row_22_8 row_22_9 row_22_10 row_22_10

private theorem proof22stage0 :
    skewCheck cell22.lo cell22.hi 25000 5 ⟨167, 227, 73, 73, 35, 77, 155⟩ = true := by
  change skewCheck 3281 3349 25000 5 ⟨167, 227, 73, 73, 35, 77, 155⟩ = true
  exact skewCheck_of_vals hTS_m167_227_73_73_35_77 hTR_m167_227_73_73_35_77 hPK_m167_227_73_73_35_5 hPK_m167_227_73_73_35_77 (by decide +kernel)

private theorem proof22stage1 :
    skewCheck cell22.lo cell22.hi 25000 9 ⟨147, 200, 63, 63, 29, 47, 143⟩ = true := by
  change skewCheck 3281 3349 25000 9 ⟨147, 200, 63, 63, 29, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_m147_200_63_63_29_47 hTR_m147_200_63_63_29_47 hPK_m147_200_63_63_29_9 hPK_m147_200_63_63_29_47 (by decide +kernel)

private theorem proof22stage2 :
    skewCheck cell22.lo cell22.hi 25000 12 ⟨135, 184, 57, 57, 26, 39, 159⟩ = true := by
  change skewCheck 3281 3349 25000 12 ⟨135, 184, 57, 57, 26, 39, 159⟩ = true
  exact skewCheck_of_vals hTS_m135_184_57_57_26_39 hTR_m135_184_57_57_26_39 hPK_m135_184_57_57_26_12 hPK_m135_184_57_57_26_39 (by decide +kernel)

private theorem proof22stage3 :
    skewCheck cell22.lo cell22.hi 25000 13 ⟨120, 164, 51, 51, 24, 27, 139⟩ = true := by
  change skewCheck 3281 3349 25000 13 ⟨120, 164, 51, 51, 24, 27, 139⟩ = true
  exact skewCheck_of_vals hTS_m120_164_51_51_24_27 hTR_m120_164_51_51_24_27 hPK_m120_164_51_51_24_13 hPK_m120_164_51_51_24_27 (by decide +kernel)

private theorem proof22stage4 :
    skewCheck cell22.lo cell22.hi 25000 21 ⟨137, 187, 58, 58, 26, 28, 173⟩ = true := by
  change skewCheck 3281 3349 25000 21 ⟨137, 187, 58, 58, 26, 28, 173⟩ = true
  exact skewCheck_of_vals hTS_m137_187_58_58_26_28 hTR_m137_187_58_58_26_28 hPK_m137_187_58_58_26_21 hPK_m137_187_58_58_26_28 (by decide +kernel)

private theorem proof22stage5 :
    skewCheck cell22.lo cell22.hi 25000 21 ⟨131, 179, 54, 54, 21, 24, 174⟩ = true := by
  change skewCheck 3281 3349 25000 21 ⟨131, 179, 54, 54, 21, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_m131_179_54_54_21_24 hTR_m131_179_54_54_21_24 hPK_m131_179_54_54_21_21 hPK_m131_179_54_54_21_24 (by decide +kernel)

private theorem proof22stage6 :
    skewCheck cell22.lo cell22.hi 25000 18 ⟨114, 156, 46, 46, 18, 21, 175⟩ = true := by
  change skewCheck 3281 3349 25000 18 ⟨114, 156, 46, 46, 18, 21, 175⟩ = true
  exact skewCheck_of_vals hTS_m114_156_46_46_18_21 hTR_m114_156_46_46_18_21 hPK_m114_156_46_46_18_18 hPK_m114_156_46_46_18_21 (by decide +kernel)

private theorem proof22stage7 :
    skewCheck cell22.lo cell22.hi 25000 15 ⟨93, 127, 38, 38, 15, 13, 139⟩ = true := by
  change skewCheck 3281 3349 25000 15 ⟨93, 127, 38, 38, 15, 13, 139⟩ = true
  exact skewCheck_of_vals hTS_m93_127_38_38_15_13 hTR_m93_127_38_38_15_13 hPK_m93_127_38_38_15_15 hPK_m93_127_38_38_15_13 (by decide +kernel)

private theorem proof22stage8 :
    skewCheck cell22.lo cell22.hi 25000 12 ⟨72, 99, 29, 29, 12, 7, 119⟩ = true := by
  change skewCheck 3281 3349 25000 12 ⟨72, 99, 29, 29, 12, 7, 119⟩ = true
  exact skewCheck_of_vals hTS_m72_99_29_29_12_7 hTR_m72_99_29_29_12_7 hPK_m72_99_29_29_12_12 hPK_m72_99_29_29_12_7 (by decide +kernel)

private theorem proof22stage9 :
    skewCheck cell22.lo cell22.hi 25000 13 ⟨65, 89, 26, 26, 13, 5, 136⟩ = true := by
  change skewCheck 3281 3349 25000 13 ⟨65, 89, 26, 26, 13, 5, 136⟩ = true
  exact skewCheck_of_vals hTS_m65_89_26_26_13_5 hTR_m65_89_26_26_13_5 hPK_m65_89_26_26_13_13 hPK_m65_89_26_26_13_5 (by decide +kernel)

private theorem ready22 : ∀ s ∈ path22, ready cell22 s := by
  intro s hs
  simp only [path22, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof22stage0, by decide +kernel⟩
  · exact ⟨proof22stage1, by decide +kernel⟩
  · exact ⟨proof22stage2, by decide +kernel⟩
  · exact ⟨proof22stage3, by decide +kernel⟩
  · exact ⟨proof22stage4, by decide +kernel⟩
  · exact ⟨proof22stage5, by decide +kernel⟩
  · exact ⟨proof22stage6, by decide +kernel⟩
  · exact ⟨proof22stage7, by decide +kernel⟩
  · exact ⟨proof22stage8, by decide +kernel⟩
  · exact ⟨proof22stage9, by decide +kernel⟩

theorem schedule22_ok : feasible cell22 .plain 50000000000 :=
  ⟨path22,ready22,pay22⟩

private lemma endPair22 : feasible cell22 (.custom 2 1 2) 16240000000000000 := by
  refine ⟨path22, ready22, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path22
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endTri22 : feasible cell22 (.custom 5 2 3) 23750000000000000 := by
  refine ⟨path22, ready22, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path22
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endNine22 : feasible cell22 (.custom 9 2 3) 26700000000000000 := by
  refine ⟨path22, ready22, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path22
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endLong22 : feasible cell22 (.custom 10 2 3) 29550000000000000 := by
  refine ⟨path22, ready22, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path22
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding22 : Funding cell22 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2600) h)
  midPair := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2900) h)
  upperPair := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 3200) h)
  endPair := fun _ _ => endPair22
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2750) h)
  tallTri := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 2900) h)
  upperTri := fun h _ => False.elim ((by decide +kernel : ¬cell22.lo ≤ 3200) h)
  endTri := fun _ _ => endTri22
  endNine := fun _ _ => endNine22
  endLong := fun _ _ => endLong22


def cell23 : WindowCert :=
  { lo := 3350, hi := 3429
    ones := ![
    ⟨193, 263, 84, 84, 39, 1, 213017⟩,
    ⟨193, 263, 84, 84, 39, 1, 213017⟩,
    ⟨193, 263, 84, 84, 39, 1, 213017⟩,
    ⟨193, 263, 84, 84, 39, 1, 213017⟩,
    ⟨193, 263, 84, 84, 39, 1, 213017⟩,
    ⟨193, 263, 84, 84, 39, 1, 213017⟩,
    ⟨323, 439, 143, 143, 67, 7, 382522⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨367, 499, 163, 163, 78, 4, 2454⟩]
    h0 := ⟨45, 61, 18, 18, 8, 2, 93⟩
    h1 := ⟨45, 61, 18, 18, 8, 2, 93⟩
    mI := 0
    skI := ⟨45, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨45, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨45, 229, 73, 73, 35, 6, 1⟩
  }

def path23 : List Stage := [
  ⟨⟨167, 227, 73, 73, 35, 77, 155⟩, 5, 2, false⟩,
  ⟨⟨146, 199, 63, 63, 29, 48, 146⟩, 9, 3, false⟩,
  ⟨⟨140, 191, 59, 59, 27, 40, 163⟩, 13, 4, false⟩,
  ⟨⟨145, 198, 62, 62, 27, 34, 174⟩, 19, 5, false⟩,
  ⟨⟨134, 183, 56, 56, 25, 27, 167⟩, 20, 6, false⟩,
  ⟨⟨129, 176, 53, 53, 20, 24, 174⟩, 20, 8, true⟩,
  ⟨⟨100, 137, 41, 41, 16, 15, 143⟩, 16, 15, true⟩,
  ⟨⟨72, 98, 29, 29, 13, 6, 111⟩, 13, 23, true⟩,
  ⟨⟨60, 82, 24, 24, 11, 4, 114⟩, 11, 38, true⟩]

theorem cells23 : sizeOK cell23 ∧ cell23.ones 4 = cell23.ones 5 ∧ common (xPlan cell23) ∧
    cell23.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay23 : listOK cell23 .plain cell23.skI.A path23 ∧ checks (xPlan cell23) .plain ∧
    payTotal cell23 .plain path23 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path23
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_23_4 : rowCheck cell23.lo cell23.hi 1 (cell23.ones 4) = true := by
  change rowCheck 3350 3429 1 ⟨193, 263, 84, 84, 39, 1, 213017⟩ = true
  exact rowCheck_of_vals hTS_m193_263_84_84_39_1 hTR_m193_263_84_84_39_1 hPK_m193_263_84_84_39_1 (by decide +kernel)

private theorem row_23_6 : rowCheck cell23.lo cell23.hi 1 (cell23.ones 6) = true := by
  change rowCheck 3350 3429 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_23_7 : rowCheck cell23.lo cell23.hi 1 (cell23.ones 7) = true := by
  change rowCheck 3350 3429 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_23_8 : rowCheck cell23.lo cell23.hi 1 (cell23.ones 8) = true := by
  change rowCheck 3350 3429 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_23_9 : rowCheck cell23.lo cell23.hi 1 (cell23.ones 9) = true := by
  change rowCheck 3350 3429 1 ⟨367, 499, 163, 163, 78, 4, 2454⟩ = true
  exact rowCheck_of_vals hTS_m367_499_163_163_78_4 hTR_m367_499_163_163_78_4 hPK_m367_499_163_163_78_4 (by decide +kernel)

private theorem row_23_10 : rowCheck cell23.lo cell23.hi 2 cell23.h0 = true := by
  change rowCheck 3350 3429 2 ⟨45, 61, 18, 18, 8, 2, 93⟩ = true
  exact rowCheck_of_vals hTS_m45_61_18_18_8_2 hTR_m45_61_18_18_8_2 hPK_m45_61_18_18_8_2 (by decide +kernel)

theorem window23_ok : windowCheck cell23 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_23_4 row_23_4 row_23_4 row_23_4 row_23_4 row_23_4 row_23_6 row_23_7 row_23_8 row_23_9 row_23_10 row_23_10

private theorem proof23stage0 :
    skewCheck cell23.lo cell23.hi 25000 5 ⟨167, 227, 73, 73, 35, 77, 155⟩ = true := by
  change skewCheck 3350 3429 25000 5 ⟨167, 227, 73, 73, 35, 77, 155⟩ = true
  exact skewCheck_of_vals hTS_m167_227_73_73_35_77 hTR_m167_227_73_73_35_77 hPK_m167_227_73_73_35_5 hPK_m167_227_73_73_35_77 (by decide +kernel)

private theorem proof23stage1 :
    skewCheck cell23.lo cell23.hi 25000 9 ⟨146, 199, 63, 63, 29, 48, 146⟩ = true := by
  change skewCheck 3350 3429 25000 9 ⟨146, 199, 63, 63, 29, 48, 146⟩ = true
  exact skewCheck_of_vals hTS_m146_199_63_63_29_48 hTR_m146_199_63_63_29_48 hPK_m146_199_63_63_29_9 hPK_m146_199_63_63_29_48 (by decide +kernel)

private theorem proof23stage2 :
    skewCheck cell23.lo cell23.hi 25000 13 ⟨140, 191, 59, 59, 27, 40, 163⟩ = true := by
  change skewCheck 3350 3429 25000 13 ⟨140, 191, 59, 59, 27, 40, 163⟩ = true
  exact skewCheck_of_vals hTS_m140_191_59_59_27_40 hTR_m140_191_59_59_27_40 hPK_m140_191_59_59_27_13 hPK_m140_191_59_59_27_40 (by decide +kernel)

private theorem proof23stage3 :
    skewCheck cell23.lo cell23.hi 25000 19 ⟨145, 198, 62, 62, 27, 34, 174⟩ = true := by
  change skewCheck 3350 3429 25000 19 ⟨145, 198, 62, 62, 27, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_m145_198_62_62_27_34 hTR_m145_198_62_62_27_34 hPK_m145_198_62_62_27_19 hPK_m145_198_62_62_27_34 (by decide +kernel)

private theorem proof23stage4 :
    skewCheck cell23.lo cell23.hi 25000 20 ⟨134, 183, 56, 56, 25, 27, 167⟩ = true := by
  change skewCheck 3350 3429 25000 20 ⟨134, 183, 56, 56, 25, 27, 167⟩ = true
  exact skewCheck_of_vals hTS_m134_183_56_56_25_27 hTR_m134_183_56_56_25_27 hPK_m134_183_56_56_25_20 hPK_m134_183_56_56_25_27 (by decide +kernel)

private theorem proof23stage5 :
    skewCheck cell23.lo cell23.hi 25000 20 ⟨129, 176, 53, 53, 20, 24, 174⟩ = true := by
  change skewCheck 3350 3429 25000 20 ⟨129, 176, 53, 53, 20, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_m129_176_53_53_20_24 hTR_m129_176_53_53_20_24 hPK_m129_176_53_53_20_20 hPK_m129_176_53_53_20_24 (by decide +kernel)

private theorem proof23stage6 :
    skewCheck cell23.lo cell23.hi 25000 16 ⟨100, 137, 41, 41, 16, 15, 143⟩ = true := by
  change skewCheck 3350 3429 25000 16 ⟨100, 137, 41, 41, 16, 15, 143⟩ = true
  exact skewCheck_of_vals hTS_m100_137_41_41_16_15 hTR_m100_137_41_41_16_15 hPK_m100_137_41_41_16_16 hPK_m100_137_41_41_16_15 (by decide +kernel)

private theorem proof23stage7 :
    skewCheck cell23.lo cell23.hi 25000 13 ⟨72, 98, 29, 29, 13, 6, 111⟩ = true := by
  change skewCheck 3350 3429 25000 13 ⟨72, 98, 29, 29, 13, 6, 111⟩ = true
  exact skewCheck_of_vals hTS_m72_98_29_29_13_6 hTR_m72_98_29_29_13_6 hPK_m72_98_29_29_13_13 hPK_m72_98_29_29_13_6 (by decide +kernel)

private theorem proof23stage8 :
    skewCheck cell23.lo cell23.hi 25000 11 ⟨60, 82, 24, 24, 11, 4, 114⟩ = true := by
  change skewCheck 3350 3429 25000 11 ⟨60, 82, 24, 24, 11, 4, 114⟩ = true
  exact skewCheck_of_vals hTS_m60_82_24_24_11_4 hTR_m60_82_24_24_11_4 hPK_m60_82_24_24_11_11 hPK_m60_82_24_24_11_4 (by decide +kernel)

private theorem ready23 : ∀ s ∈ path23, ready cell23 s := by
  intro s hs
  simp only [path23, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof23stage0, by decide +kernel⟩
  · exact ⟨proof23stage1, by decide +kernel⟩
  · exact ⟨proof23stage2, by decide +kernel⟩
  · exact ⟨proof23stage3, by decide +kernel⟩
  · exact ⟨proof23stage4, by decide +kernel⟩
  · exact ⟨proof23stage5, by decide +kernel⟩
  · exact ⟨proof23stage6, by decide +kernel⟩
  · exact ⟨proof23stage7, by decide +kernel⟩
  · exact ⟨proof23stage8, by decide +kernel⟩

theorem schedule23_ok : feasible cell23 .plain 50000000000 :=
  ⟨path23,ready23,pay23⟩

private lemma endPair23 : feasible cell23 (.custom 2 1 2) 16240000000000000 := by
  refine ⟨path23, ready23, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path23
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endTri23 : feasible cell23 (.custom 5 2 3) 23750000000000000 := by
  refine ⟨path23, ready23, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path23
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endNine23 : feasible cell23 (.custom 9 2 3) 26700000000000000 := by
  refine ⟨path23, ready23, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path23
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma endLong23 : feasible cell23 (.custom 10 2 3) 29550000000000000 := by
  refine ⟨path23, ready23, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path23
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding23 : Funding cell23 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2600) h)
  midPair := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2900) h)
  upperPair := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 3200) h)
  endPair := fun _ _ => endPair23
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2750) h)
  tallTri := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 2900) h)
  upperTri := fun h _ => False.elim ((by decide +kernel : ¬cell23.lo ≤ 3200) h)
  endTri := fun _ _ => endTri23
  endNine := fun _ _ => endNine23
  endLong := fun _ _ => endLong23


end Koala7039
