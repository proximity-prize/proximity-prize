import ProximityPrize.SubmissionLower.Costs7044B1
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 75000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def cell18 : WindowCert :=
  { lo := 2901, hi := 3000
    ones := ![
    ⟨189, 257, 83, 83, 39, 1, 107882⟩,
    ⟨189, 257, 83, 83, 39, 1, 107882⟩,
    ⟨189, 257, 83, 83, 39, 1, 107882⟩,
    ⟨189, 257, 83, 83, 39, 1, 107882⟩,
    ⟨189, 257, 83, 83, 39, 1, 107882⟩,
    ⟨189, 257, 83, 83, 39, 1, 107882⟩,
    ⟨323, 439, 143, 143, 67, 7, 382522⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨367, 499, 163, 163, 78, 4, 2454⟩]
    h0 := ⟨49, 67, 20, 20, 9, 2, 98⟩
    h1 := ⟨49, 67, 20, 20, 9, 2, 98⟩
    mI := 0
    skI := ⟨49, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨49, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨49, 229, 73, 73, 35, 6, 1⟩
  }

def path18 : List Stage := [
  ⟨⟨168, 228, 73, 73, 34, 76, 153⟩, 5, 2, false⟩,
  ⟨⟨155, 211, 67, 67, 30, 49, 149⟩, 10, 4, false⟩,
  ⟨⟨131, 178, 56, 56, 26, 29, 149⟩, 15, 5, false⟩,
  ⟨⟨125, 171, 53, 53, 24, 26, 161⟩, 17, 6, false⟩,
  ⟨⟨138, 188, 58, 58, 23, 25, 181⟩, 23, 7, true⟩,
  ⟨⟨121, 165, 50, 50, 20, 20, 167⟩, 20, 8, true⟩,
  ⟨⟨109, 149, 45, 45, 18, 16, 152⟩, 18, 10, true⟩,
  ⟨⟨95, 130, 39, 39, 16, 11, 131⟩, 16, 15, true⟩,
  ⟨⟨76, 104, 31, 31, 13, 7, 127⟩, 13, 21, true⟩,
  ⟨⟨69, 94, 28, 28, 13, 5, 131⟩, 13, 29, true⟩,
  ⟨⟨65, 89, 26, 26, 13, 5, 177⟩, 13, 40, true⟩]

theorem cells18 : sizeOK cell18 ∧ cell18.ones 4 = cell18.ones 5 ∧ common (xPlan cell18) ∧
    cell18.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay18 : listOK cell18 .plain cell18.skI.A path18 ∧ checks (xPlan cell18) .plain ∧
    payTotal cell18 .plain path18 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path18
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_18_4 : rowCheck cell18.lo cell18.hi 1 (cell18.ones 4) = true := by
  change rowCheck 2901 3000 1 ⟨189, 257, 83, 83, 39, 1, 107882⟩ = true
  exact rowCheck_of_vals hTS_m189_257_83_83_39_1 hTR_m189_257_83_83_39_1 hPK_m189_257_83_83_39_1 (by decide +kernel)

private theorem row_18_6 : rowCheck cell18.lo cell18.hi 1 (cell18.ones 6) = true := by
  change rowCheck 2901 3000 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_18_7 : rowCheck cell18.lo cell18.hi 1 (cell18.ones 7) = true := by
  change rowCheck 2901 3000 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_18_8 : rowCheck cell18.lo cell18.hi 1 (cell18.ones 8) = true := by
  change rowCheck 2901 3000 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_18_9 : rowCheck cell18.lo cell18.hi 1 (cell18.ones 9) = true := by
  change rowCheck 2901 3000 1 ⟨367, 499, 163, 163, 78, 4, 2454⟩ = true
  exact rowCheck_of_vals hTS_m367_499_163_163_78_4 hTR_m367_499_163_163_78_4 hPK_m367_499_163_163_78_4 (by decide +kernel)

private theorem row_18_10 : rowCheck cell18.lo cell18.hi 2 cell18.h0 = true := by
  change rowCheck 2901 3000 2 ⟨49, 67, 20, 20, 9, 2, 98⟩ = true
  exact rowCheck_of_vals hTS_m49_67_20_20_9_2 hTR_m49_67_20_20_9_2 hPK_m49_67_20_20_9_2 (by decide +kernel)

theorem window18_ok : windowCheck cell18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_18_4 row_18_4 row_18_4 row_18_4 row_18_4 row_18_4 row_18_6 row_18_7 row_18_8 row_18_9 row_18_10 row_18_10

private theorem proof18stage0 :
    skewCheck cell18.lo cell18.hi 25000 5 ⟨168, 228, 73, 73, 34, 76, 153⟩ = true := by
  change skewCheck 2901 3000 25000 5 ⟨168, 228, 73, 73, 34, 76, 153⟩ = true
  exact skewCheck_of_vals hTS_m168_228_73_73_34_76 hTR_m168_228_73_73_34_76 hPK_m168_228_73_73_34_5 hPK_m168_228_73_73_34_76 (by decide +kernel)

private theorem proof18stage1 :
    skewCheck cell18.lo cell18.hi 25000 10 ⟨155, 211, 67, 67, 30, 49, 149⟩ = true := by
  change skewCheck 2901 3000 25000 10 ⟨155, 211, 67, 67, 30, 49, 149⟩ = true
  exact skewCheck_of_vals hTS_m155_211_67_67_30_49 hTR_m155_211_67_67_30_49 hPK_m155_211_67_67_30_10 hPK_m155_211_67_67_30_49 (by decide +kernel)

private theorem proof18stage2 :
    skewCheck cell18.lo cell18.hi 25000 15 ⟨131, 178, 56, 56, 26, 29, 149⟩ = true := by
  change skewCheck 2901 3000 25000 15 ⟨131, 178, 56, 56, 26, 29, 149⟩ = true
  exact skewCheck_of_vals hTS_m131_178_56_56_26_29 hTR_m131_178_56_56_26_29 hPK_m131_178_56_56_26_15 hPK_m131_178_56_56_26_29 (by decide +kernel)

private theorem proof18stage3 :
    skewCheck cell18.lo cell18.hi 25000 17 ⟨125, 171, 53, 53, 24, 26, 161⟩ = true := by
  change skewCheck 2901 3000 25000 17 ⟨125, 171, 53, 53, 24, 26, 161⟩ = true
  exact skewCheck_of_vals hTS_m125_171_53_53_24_26 hTR_m125_171_53_53_24_26 hPK_m125_171_53_53_24_17 hPK_m125_171_53_53_24_26 (by decide +kernel)

private theorem proof18stage4 :
    skewCheck cell18.lo cell18.hi 25000 23 ⟨138, 188, 58, 58, 23, 25, 181⟩ = true := by
  change skewCheck 2901 3000 25000 23 ⟨138, 188, 58, 58, 23, 25, 181⟩ = true
  exact skewCheck_of_vals hTS_m138_188_58_58_23_25 hTR_m138_188_58_58_23_25 hPK_m138_188_58_58_23_23 hPK_m138_188_58_58_23_25 (by decide +kernel)

private theorem proof18stage5 :
    skewCheck cell18.lo cell18.hi 25000 20 ⟨121, 165, 50, 50, 20, 20, 167⟩ = true := by
  change skewCheck 2901 3000 25000 20 ⟨121, 165, 50, 50, 20, 20, 167⟩ = true
  exact skewCheck_of_vals hTS_m121_165_50_50_20_20 hTR_m121_165_50_50_20_20 hPK_m121_165_50_50_20_20 hPK_m121_165_50_50_20_20 (by decide +kernel)

private theorem proof18stage6 :
    skewCheck cell18.lo cell18.hi 25000 18 ⟨109, 149, 45, 45, 18, 16, 152⟩ = true := by
  change skewCheck 2901 3000 25000 18 ⟨109, 149, 45, 45, 18, 16, 152⟩ = true
  exact skewCheck_of_vals hTS_m109_149_45_45_18_16 hTR_m109_149_45_45_18_16 hPK_m109_149_45_45_18_18 hPK_m109_149_45_45_18_16 (by decide +kernel)

private theorem proof18stage7 :
    skewCheck cell18.lo cell18.hi 25000 16 ⟨95, 130, 39, 39, 16, 11, 131⟩ = true := by
  change skewCheck 2901 3000 25000 16 ⟨95, 130, 39, 39, 16, 11, 131⟩ = true
  exact skewCheck_of_vals hTS_m95_130_39_39_16_11 hTR_m95_130_39_39_16_11 hPK_m95_130_39_39_16_16 hPK_m95_130_39_39_16_11 (by decide +kernel)

private theorem proof18stage8 :
    skewCheck cell18.lo cell18.hi 25000 13 ⟨76, 104, 31, 31, 13, 7, 127⟩ = true := by
  change skewCheck 2901 3000 25000 13 ⟨76, 104, 31, 31, 13, 7, 127⟩ = true
  exact skewCheck_of_vals hTS_m76_104_31_31_13_7 hTR_m76_104_31_31_13_7 hPK_m76_104_31_31_13_13 hPK_m76_104_31_31_13_7 (by decide +kernel)

private theorem proof18stage9 :
    skewCheck cell18.lo cell18.hi 25000 13 ⟨69, 94, 28, 28, 13, 5, 131⟩ = true := by
  change skewCheck 2901 3000 25000 13 ⟨69, 94, 28, 28, 13, 5, 131⟩ = true
  exact skewCheck_of_vals hTS_m69_94_28_28_13_5 hTR_m69_94_28_28_13_5 hPK_m69_94_28_28_13_13 hPK_m69_94_28_28_13_5 (by decide +kernel)

private theorem proof18stage10 :
    skewCheck cell18.lo cell18.hi 25000 13 ⟨65, 89, 26, 26, 13, 5, 177⟩ = true := by
  change skewCheck 2901 3000 25000 13 ⟨65, 89, 26, 26, 13, 5, 177⟩ = true
  exact skewCheck_of_vals hTS_m65_89_26_26_13_5 hTR_m65_89_26_26_13_5 hPK_m65_89_26_26_13_13 hPK_m65_89_26_26_13_5 (by decide +kernel)

private theorem ready18 : ∀ s ∈ path18, ready cell18 s := by
  intro s hs
  simp only [path18, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof18stage0, by decide +kernel⟩
  · exact ⟨proof18stage1, by decide +kernel⟩
  · exact ⟨proof18stage2, by decide +kernel⟩
  · exact ⟨proof18stage3, by decide +kernel⟩
  · exact ⟨proof18stage4, by decide +kernel⟩
  · exact ⟨proof18stage5, by decide +kernel⟩
  · exact ⟨proof18stage6, by decide +kernel⟩
  · exact ⟨proof18stage7, by decide +kernel⟩
  · exact ⟨proof18stage8, by decide +kernel⟩
  · exact ⟨proof18stage9, by decide +kernel⟩
  · exact ⟨proof18stage10, by decide +kernel⟩

theorem schedule18_ok : feasible cell18 .plain 50000000000 :=
  ⟨path18,ready18,pay18⟩

private lemma upperPair18 : feasible cell18 (.custom 1 1 2) 23500000000000000 := by
  refine ⟨path18, ready18, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path18
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma upperTri18 : feasible cell18 (.custom 5 2 3) 36500000000000000 := by
  refine ⟨path18, ready18, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path18
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding18 : Funding cell18 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2600) h)
  midPair := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  upperPair := fun _ _ => upperPair18
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell18.hi) h)
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2750) h)
  tallTri := fun h _ => False.elim ((by decide +kernel : ¬cell18.lo ≤ 2900) h)
  upperTri := fun _ _ => upperTri18
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell18.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell18.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell18.hi) h)


def cell19 : WindowCert :=
  { lo := 3001, hi := 3100
    ones := ![
    ⟨190, 259, 83, 83, 39, 1, 217830⟩,
    ⟨190, 259, 83, 83, 39, 1, 217830⟩,
    ⟨190, 259, 83, 83, 39, 1, 217830⟩,
    ⟨190, 259, 83, 83, 39, 1, 217830⟩,
    ⟨190, 259, 83, 83, 39, 1, 217830⟩,
    ⟨190, 259, 83, 83, 39, 1, 217830⟩,
    ⟨323, 439, 143, 143, 67, 7, 382522⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨367, 499, 163, 163, 78, 4, 2454⟩]
    h0 := ⟨48, 65, 20, 20, 9, 2, 95⟩
    h1 := ⟨48, 65, 20, 20, 9, 2, 95⟩
    mI := 0
    skI := ⟨48, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨48, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨48, 229, 73, 73, 35, 6, 1⟩
  }

def path19 : List Stage := [
  ⟨⟨168, 228, 73, 73, 34, 76, 153⟩, 5, 2, false⟩,
  ⟨⟨154, 210, 67, 67, 30, 50, 152⟩, 10, 4, false⟩,
  ⟨⟨135, 184, 57, 57, 26, 30, 154⟩, 16, 5, false⟩,
  ⟨⟨128, 175, 54, 54, 25, 27, 167⟩, 18, 7, false⟩,
  ⟨⟨118, 161, 49, 49, 19, 19, 159⟩, 19, 9, true⟩,
  ⟨⟨99, 135, 40, 40, 16, 14, 149⟩, 16, 15, true⟩,
  ⟨⟨73, 100, 30, 30, 12, 7, 127⟩, 12, 23, true⟩,
  ⟨⟨65, 89, 26, 26, 12, 5, 142⟩, 12, 39, true⟩]

theorem cells19 : sizeOK cell19 ∧ cell19.ones 4 = cell19.ones 5 ∧ common (xPlan cell19) ∧
    cell19.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay19 : listOK cell19 .plain cell19.skI.A path19 ∧ checks (xPlan cell19) .plain ∧
    payTotal cell19 .plain path19 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path19
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_19_4 : rowCheck cell19.lo cell19.hi 1 (cell19.ones 4) = true := by
  change rowCheck 3001 3100 1 ⟨190, 259, 83, 83, 39, 1, 217830⟩ = true
  exact rowCheck_of_vals hTS_m190_259_83_83_39_1 hTR_m190_259_83_83_39_1 hPK_m190_259_83_83_39_1 (by decide +kernel)

private theorem row_19_6 : rowCheck cell19.lo cell19.hi 1 (cell19.ones 6) = true := by
  change rowCheck 3001 3100 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_19_7 : rowCheck cell19.lo cell19.hi 1 (cell19.ones 7) = true := by
  change rowCheck 3001 3100 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_19_8 : rowCheck cell19.lo cell19.hi 1 (cell19.ones 8) = true := by
  change rowCheck 3001 3100 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_19_9 : rowCheck cell19.lo cell19.hi 1 (cell19.ones 9) = true := by
  change rowCheck 3001 3100 1 ⟨367, 499, 163, 163, 78, 4, 2454⟩ = true
  exact rowCheck_of_vals hTS_m367_499_163_163_78_4 hTR_m367_499_163_163_78_4 hPK_m367_499_163_163_78_4 (by decide +kernel)

private theorem row_19_10 : rowCheck cell19.lo cell19.hi 2 cell19.h0 = true := by
  change rowCheck 3001 3100 2 ⟨48, 65, 20, 20, 9, 2, 95⟩ = true
  exact rowCheck_of_vals hTS_m48_65_20_20_9_2 hTR_m48_65_20_20_9_2 hPK_m48_65_20_20_9_2 (by decide +kernel)

theorem window19_ok : windowCheck cell19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_19_4 row_19_4 row_19_4 row_19_4 row_19_4 row_19_4 row_19_6 row_19_7 row_19_8 row_19_9 row_19_10 row_19_10

private theorem proof19stage0 :
    skewCheck cell19.lo cell19.hi 25000 5 ⟨168, 228, 73, 73, 34, 76, 153⟩ = true := by
  change skewCheck 3001 3100 25000 5 ⟨168, 228, 73, 73, 34, 76, 153⟩ = true
  exact skewCheck_of_vals hTS_m168_228_73_73_34_76 hTR_m168_228_73_73_34_76 hPK_m168_228_73_73_34_5 hPK_m168_228_73_73_34_76 (by decide +kernel)

private theorem proof19stage1 :
    skewCheck cell19.lo cell19.hi 25000 10 ⟨154, 210, 67, 67, 30, 50, 152⟩ = true := by
  change skewCheck 3001 3100 25000 10 ⟨154, 210, 67, 67, 30, 50, 152⟩ = true
  exact skewCheck_of_vals hTS_m154_210_67_67_30_50 hTR_m154_210_67_67_30_50 hPK_m154_210_67_67_30_10 hPK_m154_210_67_67_30_50 (by decide +kernel)

private theorem proof19stage2 :
    skewCheck cell19.lo cell19.hi 25000 16 ⟨135, 184, 57, 57, 26, 30, 154⟩ = true := by
  change skewCheck 3001 3100 25000 16 ⟨135, 184, 57, 57, 26, 30, 154⟩ = true
  exact skewCheck_of_vals hTS_m135_184_57_57_26_30 hTR_m135_184_57_57_26_30 hPK_m135_184_57_57_26_16 hPK_m135_184_57_57_26_30 (by decide +kernel)

private theorem proof19stage3 :
    skewCheck cell19.lo cell19.hi 25000 18 ⟨128, 175, 54, 54, 25, 27, 167⟩ = true := by
  change skewCheck 3001 3100 25000 18 ⟨128, 175, 54, 54, 25, 27, 167⟩ = true
  exact skewCheck_of_vals hTS_m128_175_54_54_25_27 hTR_m128_175_54_54_25_27 hPK_m128_175_54_54_25_18 hPK_m128_175_54_54_25_27 (by decide +kernel)

private theorem proof19stage4 :
    skewCheck cell19.lo cell19.hi 25000 19 ⟨118, 161, 49, 49, 19, 19, 159⟩ = true := by
  change skewCheck 3001 3100 25000 19 ⟨118, 161, 49, 49, 19, 19, 159⟩ = true
  exact skewCheck_of_vals hTS_m118_161_49_49_19_19 hTR_m118_161_49_49_19_19 hPK_m118_161_49_49_19_19 hPK_m118_161_49_49_19_19 (by decide +kernel)

private theorem proof19stage5 :
    skewCheck cell19.lo cell19.hi 25000 16 ⟨99, 135, 40, 40, 16, 14, 149⟩ = true := by
  change skewCheck 3001 3100 25000 16 ⟨99, 135, 40, 40, 16, 14, 149⟩ = true
  exact skewCheck_of_vals hTS_m99_135_40_40_16_14 hTR_m99_135_40_40_16_14 hPK_m99_135_40_40_16_16 hPK_m99_135_40_40_16_14 (by decide +kernel)

private theorem proof19stage6 :
    skewCheck cell19.lo cell19.hi 25000 12 ⟨73, 100, 30, 30, 12, 7, 127⟩ = true := by
  change skewCheck 3001 3100 25000 12 ⟨73, 100, 30, 30, 12, 7, 127⟩ = true
  exact skewCheck_of_vals hTS_m73_100_30_30_12_7 hTR_m73_100_30_30_12_7 hPK_m73_100_30_30_12_12 hPK_m73_100_30_30_12_7 (by decide +kernel)

private theorem proof19stage7 :
    skewCheck cell19.lo cell19.hi 25000 12 ⟨65, 89, 26, 26, 12, 5, 142⟩ = true := by
  change skewCheck 3001 3100 25000 12 ⟨65, 89, 26, 26, 12, 5, 142⟩ = true
  exact skewCheck_of_vals hTS_m65_89_26_26_12_5 hTR_m65_89_26_26_12_5 hPK_m65_89_26_26_12_12 hPK_m65_89_26_26_12_5 (by decide +kernel)

private theorem ready19 : ∀ s ∈ path19, ready cell19 s := by
  intro s hs
  simp only [path19, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof19stage0, by decide +kernel⟩
  · exact ⟨proof19stage1, by decide +kernel⟩
  · exact ⟨proof19stage2, by decide +kernel⟩
  · exact ⟨proof19stage3, by decide +kernel⟩
  · exact ⟨proof19stage4, by decide +kernel⟩
  · exact ⟨proof19stage5, by decide +kernel⟩
  · exact ⟨proof19stage6, by decide +kernel⟩
  · exact ⟨proof19stage7, by decide +kernel⟩

theorem schedule19_ok : feasible cell19 .plain 50000000000 :=
  ⟨path19,ready19,pay19⟩

private lemma upperPair19 : feasible cell19 (.custom 1 1 2) 23500000000000000 := by
  refine ⟨path19, ready19, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path19
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma upperTri19 : feasible cell19 (.custom 5 2 3) 36500000000000000 := by
  refine ⟨path19, ready19, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path19
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding19 : Funding cell19 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2600) h)
  midPair := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  upperPair := fun _ _ => upperPair19
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell19.hi) h)
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2750) h)
  tallTri := fun h _ => False.elim ((by decide +kernel : ¬cell19.lo ≤ 2900) h)
  upperTri := fun _ _ => upperTri19
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell19.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell19.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell19.hi) h)


def cell20 : WindowCert :=
  { lo := 3101, hi := 3200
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
    h0 := ⟨46, 63, 19, 19, 8, 2, 98⟩
    h1 := ⟨46, 63, 19, 19, 8, 2, 98⟩
    mI := 0
    skI := ⟨46, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨46, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨46, 229, 73, 73, 35, 6, 1⟩
  }

def path20 : List Stage := [
  ⟨⟨168, 228, 73, 73, 34, 76, 153⟩, 5, 2, false⟩,
  ⟨⟨154, 209, 67, 67, 31, 50, 152⟩, 10, 4, false⟩,
  ⟨⟨130, 177, 55, 55, 25, 30, 154⟩, 15, 6, false⟩,
  ⟨⟨133, 182, 55, 55, 21, 25, 181⟩, 21, 7, true⟩,
  ⟨⟨117, 160, 48, 48, 19, 19, 159⟩, 19, 9, true⟩,
  ⟨⟨96, 131, 39, 39, 15, 13, 139⟩, 15, 14, true⟩,
  ⟨⟨77, 105, 32, 32, 14, 8, 134⟩, 14, 19, true⟩,
  ⟨⟨66, 90, 26, 26, 11, 5, 119⟩, 11, 27, true⟩,
  ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 11, 40, true⟩]

theorem cells20 : sizeOK cell20 ∧ cell20.ones 4 = cell20.ones 5 ∧ common (xPlan cell20) ∧
    cell20.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay20 : listOK cell20 .plain cell20.skI.A path20 ∧ checks (xPlan cell20) .plain ∧
    payTotal cell20 .plain path20 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path20
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_20_4 : rowCheck cell20.lo cell20.hi 1 (cell20.ones 4) = true := by
  change rowCheck 3101 3200 1 ⟨191, 260, 84, 84, 40, 1, 178270⟩ = true
  exact rowCheck_of_vals hTS_m191_260_84_84_40_1 hTR_m191_260_84_84_40_1 hPK_m191_260_84_84_40_1 (by decide +kernel)

private theorem row_20_6 : rowCheck cell20.lo cell20.hi 1 (cell20.ones 6) = true := by
  change rowCheck 3101 3200 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_20_7 : rowCheck cell20.lo cell20.hi 1 (cell20.ones 7) = true := by
  change rowCheck 3101 3200 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_20_8 : rowCheck cell20.lo cell20.hi 1 (cell20.ones 8) = true := by
  change rowCheck 3101 3200 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_20_9 : rowCheck cell20.lo cell20.hi 1 (cell20.ones 9) = true := by
  change rowCheck 3101 3200 1 ⟨367, 499, 163, 163, 78, 4, 2454⟩ = true
  exact rowCheck_of_vals hTS_m367_499_163_163_78_4 hTR_m367_499_163_163_78_4 hPK_m367_499_163_163_78_4 (by decide +kernel)

private theorem row_20_10 : rowCheck cell20.lo cell20.hi 2 cell20.h0 = true := by
  change rowCheck 3101 3200 2 ⟨46, 63, 19, 19, 8, 2, 98⟩ = true
  exact rowCheck_of_vals hTS_m46_63_19_19_8_2 hTR_m46_63_19_19_8_2 hPK_m46_63_19_19_8_2 (by decide +kernel)

theorem window20_ok : windowCheck cell20 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_20_4 row_20_4 row_20_4 row_20_4 row_20_4 row_20_4 row_20_6 row_20_7 row_20_8 row_20_9 row_20_10 row_20_10

private theorem proof20stage0 :
    skewCheck cell20.lo cell20.hi 25000 5 ⟨168, 228, 73, 73, 34, 76, 153⟩ = true := by
  change skewCheck 3101 3200 25000 5 ⟨168, 228, 73, 73, 34, 76, 153⟩ = true
  exact skewCheck_of_vals hTS_m168_228_73_73_34_76 hTR_m168_228_73_73_34_76 hPK_m168_228_73_73_34_5 hPK_m168_228_73_73_34_76 (by decide +kernel)

private theorem proof20stage1 :
    skewCheck cell20.lo cell20.hi 25000 10 ⟨154, 209, 67, 67, 31, 50, 152⟩ = true := by
  change skewCheck 3101 3200 25000 10 ⟨154, 209, 67, 67, 31, 50, 152⟩ = true
  exact skewCheck_of_vals hTS_m154_209_67_67_31_50 hTR_m154_209_67_67_31_50 hPK_m154_209_67_67_31_10 hPK_m154_209_67_67_31_50 (by decide +kernel)

private theorem proof20stage2 :
    skewCheck cell20.lo cell20.hi 25000 15 ⟨130, 177, 55, 55, 25, 30, 154⟩ = true := by
  change skewCheck 3101 3200 25000 15 ⟨130, 177, 55, 55, 25, 30, 154⟩ = true
  exact skewCheck_of_vals hTS_m130_177_55_55_25_30 hTR_m130_177_55_55_25_30 hPK_m130_177_55_55_25_15 hPK_m130_177_55_55_25_30 (by decide +kernel)

private theorem proof20stage3 :
    skewCheck cell20.lo cell20.hi 25000 21 ⟨133, 182, 55, 55, 21, 25, 181⟩ = true := by
  change skewCheck 3101 3200 25000 21 ⟨133, 182, 55, 55, 21, 25, 181⟩ = true
  exact skewCheck_of_vals hTS_m133_182_55_55_21_25 hTR_m133_182_55_55_21_25 hPK_m133_182_55_55_21_21 hPK_m133_182_55_55_21_25 (by decide +kernel)

private theorem proof20stage4 :
    skewCheck cell20.lo cell20.hi 25000 19 ⟨117, 160, 48, 48, 19, 19, 159⟩ = true := by
  change skewCheck 3101 3200 25000 19 ⟨117, 160, 48, 48, 19, 19, 159⟩ = true
  exact skewCheck_of_vals hTS_m117_160_48_48_19_19 hTR_m117_160_48_48_19_19 hPK_m117_160_48_48_19_19 hPK_m117_160_48_48_19_19 (by decide +kernel)

private theorem proof20stage5 :
    skewCheck cell20.lo cell20.hi 25000 15 ⟨96, 131, 39, 39, 15, 13, 139⟩ = true := by
  change skewCheck 3101 3200 25000 15 ⟨96, 131, 39, 39, 15, 13, 139⟩ = true
  exact skewCheck_of_vals hTS_m96_131_39_39_15_13 hTR_m96_131_39_39_15_13 hPK_m96_131_39_39_15_15 hPK_m96_131_39_39_15_13 (by decide +kernel)

private theorem proof20stage6 :
    skewCheck cell20.lo cell20.hi 25000 14 ⟨77, 105, 32, 32, 14, 8, 134⟩ = true := by
  change skewCheck 3101 3200 25000 14 ⟨77, 105, 32, 32, 14, 8, 134⟩ = true
  exact skewCheck_of_vals hTS_m77_105_32_32_14_8 hTR_m77_105_32_32_14_8 hPK_m77_105_32_32_14_14 hPK_m77_105_32_32_14_8 (by decide +kernel)

private theorem proof20stage7 :
    skewCheck cell20.lo cell20.hi 25000 11 ⟨66, 90, 26, 26, 11, 5, 119⟩ = true := by
  change skewCheck 3101 3200 25000 11 ⟨66, 90, 26, 26, 11, 5, 119⟩ = true
  exact skewCheck_of_vals hTS_m66_90_26_26_11_5 hTR_m66_90_26_26_11_5 hPK_m66_90_26_26_11_11 hPK_m66_90_26_26_11_5 (by decide +kernel)

private theorem proof20stage8 :
    skewCheck cell20.lo cell20.hi 25000 11 ⟨60, 82, 24, 24, 11, 4, 133⟩ = true := by
  change skewCheck 3101 3200 25000 11 ⟨60, 82, 24, 24, 11, 4, 133⟩ = true
  exact skewCheck_of_vals hTS_m60_82_24_24_11_4 hTR_m60_82_24_24_11_4 hPK_m60_82_24_24_11_11 hPK_m60_82_24_24_11_4 (by decide +kernel)

private theorem ready20 : ∀ s ∈ path20, ready cell20 s := by
  intro s hs
  simp only [path20, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof20stage0, by decide +kernel⟩
  · exact ⟨proof20stage1, by decide +kernel⟩
  · exact ⟨proof20stage2, by decide +kernel⟩
  · exact ⟨proof20stage3, by decide +kernel⟩
  · exact ⟨proof20stage4, by decide +kernel⟩
  · exact ⟨proof20stage5, by decide +kernel⟩
  · exact ⟨proof20stage6, by decide +kernel⟩
  · exact ⟨proof20stage7, by decide +kernel⟩
  · exact ⟨proof20stage8, by decide +kernel⟩

theorem schedule20_ok : feasible cell20 .plain 50000000000 :=
  ⟨path20,ready20,pay20⟩

private lemma upperPair20 : feasible cell20 (.custom 1 1 2) 23500000000000000 := by
  refine ⟨path20, ready20, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path20
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma upperTri20 : feasible cell20 (.custom 5 2 3) 36500000000000000 := by
  refine ⟨path20, ready20, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path20
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding20 : Funding cell20 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2600) h)
  midPair := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2900) h)
  upperPair := fun _ _ => upperPair20
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell20.hi) h)
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2750) h)
  tallTri := fun h _ => False.elim ((by decide +kernel : ¬cell20.lo ≤ 2900) h)
  upperTri := fun _ _ => upperTri20
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell20.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell20.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell20.hi) h)


end Koala7039
