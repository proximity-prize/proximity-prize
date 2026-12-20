import ProximityPrize.SubmissionLower.Grades7044B14
import ProximityPrize.SubmissionLower.Grades7044B15
import ProximityPrize.SubmissionLower.Grades7044B16
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 75000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
def cell15 : WindowCert :=
  { lo := 2341, hi := 2600
    ones := ![
    ⟨203, 276, 90, 90, 42, 2, 106573⟩,
    ⟨203, 276, 90, 90, 42, 2, 106573⟩,
    ⟨203, 276, 90, 90, 42, 2, 106573⟩,
    ⟨203, 276, 90, 90, 42, 2, 106573⟩,
    ⟨203, 276, 90, 90, 42, 2, 106573⟩,
    ⟨203, 276, 90, 90, 42, 2, 106573⟩,
    ⟨330, 449, 146, 146, 68, 10, 303397⟩,
    ⟨330, 449, 146, 146, 68, 10, 303397⟩,
    ⟨330, 449, 146, 146, 68, 10, 303397⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨61, 83, 26, 26, 12, 3, 118⟩
    h1 := ⟨61, 83, 26, 26, 12, 3, 118⟩
    mI := 0
    skI := ⟨61, 265, 86, 86, 42, 7, 2⟩
    mT := 0
    skT := ⟨61, 265, 86, 86, 42, 7, 2⟩
    mU := 0
    skU := ⟨61, 265, 86, 86, 42, 7, 2⟩
  }

def path15 : List Stage := [
  ⟨⟨144, 196, 63, 63, 28, 47, 143⟩, 8, 3, false⟩,
  ⟨⟨135, 184, 58, 58, 26, 36, 147⟩, 11, 5, false⟩,
  ⟨⟨135, 184, 58, 58, 27, 27, 167⟩, 19, 8, false⟩,
  ⟨⟨120, 164, 50, 50, 20, 17, 161⟩, 20, 18, true⟩,
  ⟨⟨82, 112, 34, 34, 15, 7, 150⟩, 15, 32, true⟩]

theorem cells15 : sizeOK cell15 ∧ cell15.ones 4 = cell15.ones 5 ∧ common (xPlan cell15) ∧
    cell15.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay15 : listOK cell15 .plain cell15.skI.A path15 ∧ checks (xPlan cell15) .plain ∧
    payTotal cell15 .plain path15 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_15_4 : rowCheck cell15.lo cell15.hi 1 (cell15.ones 4) = true := by
  change rowCheck 2341 2600 1 ⟨203, 276, 90, 90, 42, 2, 106573⟩ = true
  exact rowCheck_of_vals hTS_m203_276_90_90_42_2 hTR_m203_276_90_90_42_2 hPK_m203_276_90_90_42_2 (by decide +kernel)

private theorem row_15_6 : rowCheck cell15.lo cell15.hi 1 (cell15.ones 6) = true := by
  change rowCheck 2341 2600 1 ⟨330, 449, 146, 146, 68, 10, 303397⟩ = true
  exact rowCheck_of_vals hTS_m330_449_146_146_68_10 hTR_m330_449_146_146_68_10 hPK_m330_449_146_146_68_10 (by decide +kernel)

private theorem row_15_7 : rowCheck cell15.lo cell15.hi 1 (cell15.ones 7) = true := by
  change rowCheck 2341 2600 1 ⟨330, 449, 146, 146, 68, 10, 303397⟩ = true
  exact rowCheck_of_vals hTS_m330_449_146_146_68_10 hTR_m330_449_146_146_68_10 hPK_m330_449_146_146_68_10 (by decide +kernel)

private theorem row_15_8 : rowCheck cell15.lo cell15.hi 1 (cell15.ones 8) = true := by
  change rowCheck 2341 2600 1 ⟨330, 449, 146, 146, 68, 10, 303397⟩ = true
  exact rowCheck_of_vals hTS_m330_449_146_146_68_10 hTR_m330_449_146_146_68_10 hPK_m330_449_146_146_68_10 (by decide +kernel)

private theorem row_15_9 : rowCheck cell15.lo cell15.hi 1 (cell15.ones 9) = true := by
  change rowCheck 2341 2600 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_15_10 : rowCheck cell15.lo cell15.hi 2 cell15.h0 = true := by
  change rowCheck 2341 2600 2 ⟨61, 83, 26, 26, 12, 3, 118⟩ = true
  exact rowCheck_of_vals hTS_m61_83_26_26_12_3 hTR_m61_83_26_26_12_3 hPK_m61_83_26_26_12_3 (by decide +kernel)

theorem window15_ok : windowCheck cell15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_15_4 row_15_4 row_15_4 row_15_4 row_15_4 row_15_4 row_15_6 row_15_7 row_15_8 row_15_9 row_15_10 row_15_10

private theorem proof15stage0 :
    skewCheck cell15.lo cell15.hi 25000 8 ⟨144, 196, 63, 63, 28, 47, 143⟩ = true := by
  change skewCheck 2341 2600 25000 8 ⟨144, 196, 63, 63, 28, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_m144_196_63_63_28_47 hTR_m144_196_63_63_28_47 hPK_m144_196_63_63_28_8 hPK_m144_196_63_63_28_47 (by decide +kernel)

private theorem proof15stage1 :
    skewCheck cell15.lo cell15.hi 25000 11 ⟨135, 184, 58, 58, 26, 36, 147⟩ = true := by
  change skewCheck 2341 2600 25000 11 ⟨135, 184, 58, 58, 26, 36, 147⟩ = true
  exact skewCheck_of_vals hTS_m135_184_58_58_26_36 hTR_m135_184_58_58_26_36 hPK_m135_184_58_58_26_11 hPK_m135_184_58_58_26_36 (by decide +kernel)

private theorem proof15stage2 :
    skewCheck cell15.lo cell15.hi 25000 19 ⟨135, 184, 58, 58, 27, 27, 167⟩ = true := by
  change skewCheck 2341 2600 25000 19 ⟨135, 184, 58, 58, 27, 27, 167⟩ = true
  exact skewCheck_of_vals hTS_m135_184_58_58_27_27 hTR_m135_184_58_58_27_27 hPK_m135_184_58_58_27_19 hPK_m135_184_58_58_27_27 (by decide +kernel)

private theorem proof15stage3 :
    skewCheck cell15.lo cell15.hi 25000 20 ⟨120, 164, 50, 50, 20, 17, 161⟩ = true := by
  change skewCheck 2341 2600 25000 20 ⟨120, 164, 50, 50, 20, 17, 161⟩ = true
  exact skewCheck_of_vals hTS_m120_164_50_50_20_17 hTR_m120_164_50_50_20_17 hPK_m120_164_50_50_20_20 hPK_m120_164_50_50_20_17 (by decide +kernel)

private theorem proof15stage4 :
    skewCheck cell15.lo cell15.hi 25000 15 ⟨82, 112, 34, 34, 15, 7, 150⟩ = true := by
  change skewCheck 2341 2600 25000 15 ⟨82, 112, 34, 34, 15, 7, 150⟩ = true
  exact skewCheck_of_vals hTS_m82_112_34_34_15_7 hTR_m82_112_34_34_15_7 hPK_m82_112_34_34_15_15 hPK_m82_112_34_34_15_7 (by decide +kernel)

private theorem ready15 : ∀ s ∈ path15, ready cell15 s := by
  intro s hs
  simp only [path15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof15stage0, by decide +kernel⟩
  · exact ⟨proof15stage1, by decide +kernel⟩
  · exact ⟨proof15stage2, by decide +kernel⟩
  · exact ⟨proof15stage3, by decide +kernel⟩
  · exact ⟨proof15stage4, by decide +kernel⟩

theorem schedule15_ok : feasible cell15 .plain 50000000000 :=
  ⟨path15,ready15,pay15⟩

private lemma latePair15 : feasible cell15 (.custom 1 1 2) 38400000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lateTri15 : feasible cell15 (.custom 5 2 3) 57200000000000000 := by
  refine ⟨path15, ready15, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path15
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding15 : Funding cell15 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2340) h)
  latePair := fun _ _ => latePair15
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell15.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell15.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell15.hi) h)
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell15.lo ≤ 2340) h)
  lateTri := fun _ _ => lateTri15
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell15.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell15.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell15.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell15.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell15.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell15.hi) h)


def cell16 : WindowCert :=
  { lo := 2601, hi := 2750
    ones := ![
    ⟨188, 256, 82, 82, 39, 1, 83891⟩,
    ⟨188, 256, 82, 82, 39, 1, 83891⟩,
    ⟨188, 256, 82, 82, 39, 1, 83891⟩,
    ⟨188, 256, 82, 82, 39, 1, 83891⟩,
    ⟨188, 256, 82, 82, 39, 1, 83891⟩,
    ⟨188, 256, 82, 82, 39, 1, 83891⟩,
    ⟨323, 439, 143, 143, 67, 7, 382522⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨368, 500, 163, 163, 78, 11, 159272⟩,
    ⟨304, 413, 136, 136, 64, 3, 1955⟩]
    h0 := ⟨53, 72, 22, 22, 10, 2, 100⟩
    h1 := ⟨53, 72, 22, 22, 10, 2, 100⟩
    mI := 0
    skI := ⟨53, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨53, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨53, 229, 73, 73, 35, 6, 1⟩
  }

def path16 : List Stage := [
  ⟨⟨168, 229, 73, 73, 34, 81, 163⟩, 5, 2, false⟩,
  ⟨⟨149, 203, 65, 65, 29, 47, 143⟩, 9, 3, false⟩,
  ⟨⟨148, 202, 63, 63, 28, 39, 159⟩, 14, 5, false⟩,
  ⟨⟨138, 188, 58, 58, 26, 28, 173⟩, 20, 7, false⟩,
  ⟨⟨128, 175, 53, 53, 22, 23, 191⟩, 22, 8, true⟩,
  ⟨⟨114, 156, 48, 48, 19, 17, 161⟩, 19, 9, true⟩,
  ⟨⟨107, 146, 44, 44, 18, 15, 159⟩, 18, 10, true⟩,
  ⟨⟨99, 135, 41, 41, 16, 13, 153⟩, 16, 12, true⟩,
  ⟨⟨91, 124, 37, 37, 15, 10, 142⟩, 15, 14, true⟩,
  ⟨⟨85, 116, 35, 35, 15, 8, 134⟩, 15, 17, true⟩,
  ⟨⟨80, 109, 33, 33, 15, 7, 143⟩, 15, 19, true⟩,
  ⟨⟨76, 104, 31, 31, 14, 6, 139⟩, 14, 22, true⟩,
  ⟨⟨72, 98, 29, 29, 13, 5, 137⟩, 13, 25, true⟩,
  ⟨⟨71, 97, 29, 29, 14, 5, 155⟩, 14, 30, true⟩,
  ⟨⟨69, 94, 28, 28, 14, 4, 148⟩, 14, 36, true⟩,
  ⟨⟨63, 86, 26, 26, 12, 4, 175⟩, 12, 41, true⟩]

theorem cells16 : sizeOK cell16 ∧ cell16.ones 4 = cell16.ones 5 ∧ common (xPlan cell16) ∧
    cell16.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay16 : listOK cell16 .plain cell16.skI.A path16 ∧ checks (xPlan cell16) .plain ∧
    payTotal cell16 .plain path16 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_16_4 : rowCheck cell16.lo cell16.hi 1 (cell16.ones 4) = true := by
  change rowCheck 2601 2750 1 ⟨188, 256, 82, 82, 39, 1, 83891⟩ = true
  exact rowCheck_of_vals hTS_m188_256_82_82_39_1 hTR_m188_256_82_82_39_1 hPK_m188_256_82_82_39_1 (by decide +kernel)

private theorem row_16_6 : rowCheck cell16.lo cell16.hi 1 (cell16.ones 6) = true := by
  change rowCheck 2601 2750 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_16_7 : rowCheck cell16.lo cell16.hi 1 (cell16.ones 7) = true := by
  change rowCheck 2601 2750 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_16_8 : rowCheck cell16.lo cell16.hi 1 (cell16.ones 8) = true := by
  change rowCheck 2601 2750 1 ⟨368, 500, 163, 163, 78, 11, 159272⟩ = true
  exact rowCheck_of_vals hTS_m368_500_163_163_78_11 hTR_m368_500_163_163_78_11 hPK_m368_500_163_163_78_11 (by decide +kernel)

private theorem row_16_9 : rowCheck cell16.lo cell16.hi 1 (cell16.ones 9) = true := by
  change rowCheck 2601 2750 1 ⟨304, 413, 136, 136, 64, 3, 1955⟩ = true
  exact rowCheck_of_vals hTS_m304_413_136_136_64_3 hTR_m304_413_136_136_64_3 hPK_m304_413_136_136_64_3 (by decide +kernel)

private theorem row_16_10 : rowCheck cell16.lo cell16.hi 2 cell16.h0 = true := by
  change rowCheck 2601 2750 2 ⟨53, 72, 22, 22, 10, 2, 100⟩ = true
  exact rowCheck_of_vals hTS_m53_72_22_22_10_2 hTR_m53_72_22_22_10_2 hPK_m53_72_22_22_10_2 (by decide +kernel)

theorem window16_ok : windowCheck cell16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_16_4 row_16_4 row_16_4 row_16_4 row_16_4 row_16_4 row_16_6 row_16_7 row_16_8 row_16_9 row_16_10 row_16_10

private theorem proof16stage0 :
    skewCheck cell16.lo cell16.hi 25000 5 ⟨168, 229, 73, 73, 34, 81, 163⟩ = true := by
  change skewCheck 2601 2750 25000 5 ⟨168, 229, 73, 73, 34, 81, 163⟩ = true
  exact skewCheck_of_vals hTS_m168_229_73_73_34_81 hTR_m168_229_73_73_34_81 hPK_m168_229_73_73_34_5 hPK_m168_229_73_73_34_81 (by decide +kernel)

private theorem proof16stage1 :
    skewCheck cell16.lo cell16.hi 25000 9 ⟨149, 203, 65, 65, 29, 47, 143⟩ = true := by
  change skewCheck 2601 2750 25000 9 ⟨149, 203, 65, 65, 29, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_m149_203_65_65_29_47 hTR_m149_203_65_65_29_47 hPK_m149_203_65_65_29_9 hPK_m149_203_65_65_29_47 (by decide +kernel)

private theorem proof16stage2 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨148, 202, 63, 63, 28, 39, 159⟩ = true := by
  change skewCheck 2601 2750 25000 14 ⟨148, 202, 63, 63, 28, 39, 159⟩ = true
  exact skewCheck_of_vals hTS_m148_202_63_63_28_39 hTR_m148_202_63_63_28_39 hPK_m148_202_63_63_28_14 hPK_m148_202_63_63_28_39 (by decide +kernel)

private theorem proof16stage3 :
    skewCheck cell16.lo cell16.hi 25000 20 ⟨138, 188, 58, 58, 26, 28, 173⟩ = true := by
  change skewCheck 2601 2750 25000 20 ⟨138, 188, 58, 58, 26, 28, 173⟩ = true
  exact skewCheck_of_vals hTS_m138_188_58_58_26_28 hTR_m138_188_58_58_26_28 hPK_m138_188_58_58_26_20 hPK_m138_188_58_58_26_28 (by decide +kernel)

private theorem proof16stage4 :
    skewCheck cell16.lo cell16.hi 25000 22 ⟨128, 175, 53, 53, 22, 23, 191⟩ = true := by
  change skewCheck 2601 2750 25000 22 ⟨128, 175, 53, 53, 22, 23, 191⟩ = true
  exact skewCheck_of_vals hTS_m128_175_53_53_22_23 hTR_m128_175_53_53_22_23 hPK_m128_175_53_53_22_22 hPK_m128_175_53_53_22_23 (by decide +kernel)

private theorem proof16stage5 :
    skewCheck cell16.lo cell16.hi 25000 19 ⟨114, 156, 48, 48, 19, 17, 161⟩ = true := by
  change skewCheck 2601 2750 25000 19 ⟨114, 156, 48, 48, 19, 17, 161⟩ = true
  exact skewCheck_of_vals hTS_m114_156_48_48_19_17 hTR_m114_156_48_48_19_17 hPK_m114_156_48_48_19_19 hPK_m114_156_48_48_19_17 (by decide +kernel)

private theorem proof16stage6 :
    skewCheck cell16.lo cell16.hi 25000 18 ⟨107, 146, 44, 44, 18, 15, 159⟩ = true := by
  change skewCheck 2601 2750 25000 18 ⟨107, 146, 44, 44, 18, 15, 159⟩ = true
  exact skewCheck_of_vals hTS_m107_146_44_44_18_15 hTR_m107_146_44_44_18_15 hPK_m107_146_44_44_18_18 hPK_m107_146_44_44_18_15 (by decide +kernel)

private theorem proof16stage7 :
    skewCheck cell16.lo cell16.hi 25000 16 ⟨99, 135, 41, 41, 16, 13, 153⟩ = true := by
  change skewCheck 2601 2750 25000 16 ⟨99, 135, 41, 41, 16, 13, 153⟩ = true
  exact skewCheck_of_vals hTS_m99_135_41_41_16_13 hTR_m99_135_41_41_16_13 hPK_m99_135_41_41_16_16 hPK_m99_135_41_41_16_13 (by decide +kernel)

private theorem proof16stage8 :
    skewCheck cell16.lo cell16.hi 25000 15 ⟨91, 124, 37, 37, 15, 10, 142⟩ = true := by
  change skewCheck 2601 2750 25000 15 ⟨91, 124, 37, 37, 15, 10, 142⟩ = true
  exact skewCheck_of_vals hTS_m91_124_37_37_15_10 hTR_m91_124_37_37_15_10 hPK_m91_124_37_37_15_15 hPK_m91_124_37_37_15_10 (by decide +kernel)

private theorem proof16stage9 :
    skewCheck cell16.lo cell16.hi 25000 15 ⟨85, 116, 35, 35, 15, 8, 134⟩ = true := by
  change skewCheck 2601 2750 25000 15 ⟨85, 116, 35, 35, 15, 8, 134⟩ = true
  exact skewCheck_of_vals hTS_m85_116_35_35_15_8 hTR_m85_116_35_35_15_8 hPK_m85_116_35_35_15_15 hPK_m85_116_35_35_15_8 (by decide +kernel)

private theorem proof16stage10 :
    skewCheck cell16.lo cell16.hi 25000 15 ⟨80, 109, 33, 33, 15, 7, 143⟩ = true := by
  change skewCheck 2601 2750 25000 15 ⟨80, 109, 33, 33, 15, 7, 143⟩ = true
  exact skewCheck_of_vals hTS_m80_109_33_33_15_7 hTR_m80_109_33_33_15_7 hPK_m80_109_33_33_15_15 hPK_m80_109_33_33_15_7 (by decide +kernel)

private theorem proof16stage11 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨76, 104, 31, 31, 14, 6, 139⟩ = true := by
  change skewCheck 2601 2750 25000 14 ⟨76, 104, 31, 31, 14, 6, 139⟩ = true
  exact skewCheck_of_vals hTS_m76_104_31_31_14_6 hTR_m76_104_31_31_14_6 hPK_m76_104_31_31_14_14 hPK_m76_104_31_31_14_6 (by decide +kernel)

private theorem proof16stage12 :
    skewCheck cell16.lo cell16.hi 25000 13 ⟨72, 98, 29, 29, 13, 5, 137⟩ = true := by
  change skewCheck 2601 2750 25000 13 ⟨72, 98, 29, 29, 13, 5, 137⟩ = true
  exact skewCheck_of_vals hTS_m72_98_29_29_13_5 hTR_m72_98_29_29_13_5 hPK_m72_98_29_29_13_13 hPK_m72_98_29_29_13_5 (by decide +kernel)

private theorem proof16stage13 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨71, 97, 29, 29, 14, 5, 155⟩ = true := by
  change skewCheck 2601 2750 25000 14 ⟨71, 97, 29, 29, 14, 5, 155⟩ = true
  exact skewCheck_of_vals hTS_m71_97_29_29_14_5 hTR_m71_97_29_29_14_5 hPK_m71_97_29_29_14_14 hPK_m71_97_29_29_14_5 (by decide +kernel)

private theorem proof16stage14 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨69, 94, 28, 28, 14, 4, 148⟩ = true := by
  change skewCheck 2601 2750 25000 14 ⟨69, 94, 28, 28, 14, 4, 148⟩ = true
  exact skewCheck_of_vals hTS_m69_94_28_28_14_4 hTR_m69_94_28_28_14_4 hPK_m69_94_28_28_14_14 hPK_m69_94_28_28_14_4 (by decide +kernel)

private theorem proof16stage15 :
    skewCheck cell16.lo cell16.hi 25000 12 ⟨63, 86, 26, 26, 12, 4, 175⟩ = true := by
  change skewCheck 2601 2750 25000 12 ⟨63, 86, 26, 26, 12, 4, 175⟩ = true
  exact skewCheck_of_vals hTS_m63_86_26_26_12_4 hTR_m63_86_26_26_12_4 hPK_m63_86_26_26_12_12 hPK_m63_86_26_26_12_4 (by decide +kernel)

private theorem ready16 : ∀ s ∈ path16, ready cell16 s := by
  intro s hs
  simp only [path16, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof16stage0, by decide +kernel⟩
  · exact ⟨proof16stage1, by decide +kernel⟩
  · exact ⟨proof16stage2, by decide +kernel⟩
  · exact ⟨proof16stage3, by decide +kernel⟩
  · exact ⟨proof16stage4, by decide +kernel⟩
  · exact ⟨proof16stage5, by decide +kernel⟩
  · exact ⟨proof16stage6, by decide +kernel⟩
  · exact ⟨proof16stage7, by decide +kernel⟩
  · exact ⟨proof16stage8, by decide +kernel⟩
  · exact ⟨proof16stage9, by decide +kernel⟩
  · exact ⟨proof16stage10, by decide +kernel⟩
  · exact ⟨proof16stage11, by decide +kernel⟩
  · exact ⟨proof16stage12, by decide +kernel⟩
  · exact ⟨proof16stage13, by decide +kernel⟩
  · exact ⟨proof16stage14, by decide +kernel⟩
  · exact ⟨proof16stage15, by decide +kernel⟩

theorem schedule16_ok : feasible cell16 .plain 50000000000 :=
  ⟨path16,ready16,pay16⟩

private lemma midPair16 : feasible cell16 (.custom 1 1 2) 25700000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma midTri16 : feasible cell16 (.custom 5 2 3) 35100000000000000 := by
  refine ⟨path16, ready16, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path16
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding16 : Funding cell16 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2600) h)
  midPair := fun _ _ => midPair16
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell16.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell16.hi) h)
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell16.lo ≤ 2600) h)
  midTri := fun _ _ => midTri16
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell16.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell16.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell16.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell16.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell16.hi) h)


def cell17 : WindowCert :=
  { lo := 2751, hi := 2900
    ones := ![
    ⟨188, 256, 83, 83, 39, 1, 83715⟩,
    ⟨188, 256, 83, 83, 39, 1, 83715⟩,
    ⟨188, 256, 83, 83, 39, 1, 83715⟩,
    ⟨188, 256, 83, 83, 39, 1, 83715⟩,
    ⟨188, 256, 83, 83, 39, 1, 83715⟩,
    ⟨188, 256, 83, 83, 39, 1, 83715⟩,
    ⟨323, 439, 143, 143, 67, 7, 382522⟩,
    ⟨366, 498, 162, 162, 78, 9, 147503⟩,
    ⟨368, 500, 163, 163, 78, 11, 159272⟩,
    ⟨304, 413, 136, 136, 64, 3, 1955⟩]
    h0 := ⟨51, 69, 21, 21, 9, 2, 100⟩
    h1 := ⟨51, 69, 21, 21, 9, 2, 100⟩
    mI := 0
    skI := ⟨51, 229, 73, 73, 35, 6, 1⟩
    mT := 0
    skT := ⟨51, 229, 73, 73, 35, 6, 1⟩
    mU := 0
    skU := ⟨51, 229, 73, 73, 35, 6, 1⟩
  }

def path17 : List Stage := [
  ⟨⟨168, 228, 73, 73, 34, 77, 155⟩, 5, 2, false⟩,
  ⟨⟨149, 203, 64, 64, 29, 48, 146⟩, 9, 3, false⟩,
  ⟨⟨146, 199, 63, 63, 30, 39, 159⟩, 14, 5, false⟩,
  ⟨⟨130, 177, 55, 55, 25, 26, 161⟩, 18, 6, false⟩,
  ⟨⟨140, 191, 58, 58, 23, 26, 188⟩, 23, 7, true⟩,
  ⟨⟨124, 169, 52, 52, 21, 20, 167⟩, 21, 8, true⟩,
  ⟨⟨112, 153, 47, 47, 19, 16, 152⟩, 19, 10, true⟩,
  ⟨⟨97, 132, 40, 40, 16, 12, 142⟩, 16, 15, true⟩,
  ⟨⟨79, 108, 33, 33, 14, 7, 127⟩, 14, 18, true⟩,
  ⟨⟨74, 101, 30, 30, 13, 6, 131⟩, 13, 21, true⟩,
  ⟨⟨69, 94, 28, 28, 12, 5, 130⟩, 12, 27, true⟩,
  ⟨⟨69, 94, 28, 28, 14, 4, 133⟩, 14, 34, true⟩,
  ⟨⟨63, 86, 25, 25, 12, 4, 167⟩, 12, 41, true⟩]

theorem cells17 : sizeOK cell17 ∧ cell17.ones 4 = cell17.ones 5 ∧ common (xPlan cell17) ∧
    cell17.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay17 : listOK cell17 .plain cell17.skI.A path17 ∧ checks (xPlan cell17) .plain ∧
    payTotal cell17 .plain path17 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path17
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_17_4 : rowCheck cell17.lo cell17.hi 1 (cell17.ones 4) = true := by
  change rowCheck 2751 2900 1 ⟨188, 256, 83, 83, 39, 1, 83715⟩ = true
  exact rowCheck_of_vals hTS_m188_256_83_83_39_1 hTR_m188_256_83_83_39_1 hPK_m188_256_83_83_39_1 (by decide +kernel)

private theorem row_17_6 : rowCheck cell17.lo cell17.hi 1 (cell17.ones 6) = true := by
  change rowCheck 2751 2900 1 ⟨323, 439, 143, 143, 67, 7, 382522⟩ = true
  exact rowCheck_of_vals hTS_m323_439_143_143_67_7 hTR_m323_439_143_143_67_7 hPK_m323_439_143_143_67_7 (by decide +kernel)

private theorem row_17_7 : rowCheck cell17.lo cell17.hi 1 (cell17.ones 7) = true := by
  change rowCheck 2751 2900 1 ⟨366, 498, 162, 162, 78, 9, 147503⟩ = true
  exact rowCheck_of_vals hTS_m366_498_162_162_78_9 hTR_m366_498_162_162_78_9 hPK_m366_498_162_162_78_9 (by decide +kernel)

private theorem row_17_8 : rowCheck cell17.lo cell17.hi 1 (cell17.ones 8) = true := by
  change rowCheck 2751 2900 1 ⟨368, 500, 163, 163, 78, 11, 159272⟩ = true
  exact rowCheck_of_vals hTS_m368_500_163_163_78_11 hTR_m368_500_163_163_78_11 hPK_m368_500_163_163_78_11 (by decide +kernel)

private theorem row_17_9 : rowCheck cell17.lo cell17.hi 1 (cell17.ones 9) = true := by
  change rowCheck 2751 2900 1 ⟨304, 413, 136, 136, 64, 3, 1955⟩ = true
  exact rowCheck_of_vals hTS_m304_413_136_136_64_3 hTR_m304_413_136_136_64_3 hPK_m304_413_136_136_64_3 (by decide +kernel)

private theorem row_17_10 : rowCheck cell17.lo cell17.hi 2 cell17.h0 = true := by
  change rowCheck 2751 2900 2 ⟨51, 69, 21, 21, 9, 2, 100⟩ = true
  exact rowCheck_of_vals hTS_m51_69_21_21_9_2 hTR_m51_69_21_21_9_2 hPK_m51_69_21_21_9_2 (by decide +kernel)

theorem window17_ok : windowCheck cell17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_17_4 row_17_4 row_17_4 row_17_4 row_17_4 row_17_4 row_17_6 row_17_7 row_17_8 row_17_9 row_17_10 row_17_10

private theorem proof17stage0 :
    skewCheck cell17.lo cell17.hi 25000 5 ⟨168, 228, 73, 73, 34, 77, 155⟩ = true := by
  change skewCheck 2751 2900 25000 5 ⟨168, 228, 73, 73, 34, 77, 155⟩ = true
  exact skewCheck_of_vals hTS_m168_228_73_73_34_77 hTR_m168_228_73_73_34_77 hPK_m168_228_73_73_34_5 hPK_m168_228_73_73_34_77 (by decide +kernel)

private theorem proof17stage1 :
    skewCheck cell17.lo cell17.hi 25000 9 ⟨149, 203, 64, 64, 29, 48, 146⟩ = true := by
  change skewCheck 2751 2900 25000 9 ⟨149, 203, 64, 64, 29, 48, 146⟩ = true
  exact skewCheck_of_vals hTS_m149_203_64_64_29_48 hTR_m149_203_64_64_29_48 hPK_m149_203_64_64_29_9 hPK_m149_203_64_64_29_48 (by decide +kernel)

private theorem proof17stage2 :
    skewCheck cell17.lo cell17.hi 25000 14 ⟨146, 199, 63, 63, 30, 39, 159⟩ = true := by
  change skewCheck 2751 2900 25000 14 ⟨146, 199, 63, 63, 30, 39, 159⟩ = true
  exact skewCheck_of_vals hTS_m146_199_63_63_30_39 hTR_m146_199_63_63_30_39 hPK_m146_199_63_63_30_14 hPK_m146_199_63_63_30_39 (by decide +kernel)

private theorem proof17stage3 :
    skewCheck cell17.lo cell17.hi 25000 18 ⟨130, 177, 55, 55, 25, 26, 161⟩ = true := by
  change skewCheck 2751 2900 25000 18 ⟨130, 177, 55, 55, 25, 26, 161⟩ = true
  exact skewCheck_of_vals hTS_m130_177_55_55_25_26 hTR_m130_177_55_55_25_26 hPK_m130_177_55_55_25_18 hPK_m130_177_55_55_25_26 (by decide +kernel)

private theorem proof17stage4 :
    skewCheck cell17.lo cell17.hi 25000 23 ⟨140, 191, 58, 58, 23, 26, 188⟩ = true := by
  change skewCheck 2751 2900 25000 23 ⟨140, 191, 58, 58, 23, 26, 188⟩ = true
  exact skewCheck_of_vals hTS_m140_191_58_58_23_26 hTR_m140_191_58_58_23_26 hPK_m140_191_58_58_23_23 hPK_m140_191_58_58_23_26 (by decide +kernel)

private theorem proof17stage5 :
    skewCheck cell17.lo cell17.hi 25000 21 ⟨124, 169, 52, 52, 21, 20, 167⟩ = true := by
  change skewCheck 2751 2900 25000 21 ⟨124, 169, 52, 52, 21, 20, 167⟩ = true
  exact skewCheck_of_vals hTS_m124_169_52_52_21_20 hTR_m124_169_52_52_21_20 hPK_m124_169_52_52_21_21 hPK_m124_169_52_52_21_20 (by decide +kernel)

private theorem proof17stage6 :
    skewCheck cell17.lo cell17.hi 25000 19 ⟨112, 153, 47, 47, 19, 16, 152⟩ = true := by
  change skewCheck 2751 2900 25000 19 ⟨112, 153, 47, 47, 19, 16, 152⟩ = true
  exact skewCheck_of_vals hTS_m112_153_47_47_19_16 hTR_m112_153_47_47_19_16 hPK_m112_153_47_47_19_19 hPK_m112_153_47_47_19_16 (by decide +kernel)

private theorem proof17stage7 :
    skewCheck cell17.lo cell17.hi 25000 16 ⟨97, 132, 40, 40, 16, 12, 142⟩ = true := by
  change skewCheck 2751 2900 25000 16 ⟨97, 132, 40, 40, 16, 12, 142⟩ = true
  exact skewCheck_of_vals hTS_m97_132_40_40_16_12 hTR_m97_132_40_40_16_12 hPK_m97_132_40_40_16_16 hPK_m97_132_40_40_16_12 (by decide +kernel)

private theorem proof17stage8 :
    skewCheck cell17.lo cell17.hi 25000 14 ⟨79, 108, 33, 33, 14, 7, 127⟩ = true := by
  change skewCheck 2751 2900 25000 14 ⟨79, 108, 33, 33, 14, 7, 127⟩ = true
  exact skewCheck_of_vals hTS_m79_108_33_33_14_7 hTR_m79_108_33_33_14_7 hPK_m79_108_33_33_14_14 hPK_m79_108_33_33_14_7 (by decide +kernel)

private theorem proof17stage9 :
    skewCheck cell17.lo cell17.hi 25000 13 ⟨74, 101, 30, 30, 13, 6, 131⟩ = true := by
  change skewCheck 2751 2900 25000 13 ⟨74, 101, 30, 30, 13, 6, 131⟩ = true
  exact skewCheck_of_vals hTS_m74_101_30_30_13_6 hTR_m74_101_30_30_13_6 hPK_m74_101_30_30_13_13 hPK_m74_101_30_30_13_6 (by decide +kernel)

private theorem proof17stage10 :
    skewCheck cell17.lo cell17.hi 25000 12 ⟨69, 94, 28, 28, 12, 5, 130⟩ = true := by
  change skewCheck 2751 2900 25000 12 ⟨69, 94, 28, 28, 12, 5, 130⟩ = true
  exact skewCheck_of_vals hTS_m69_94_28_28_12_5 hTR_m69_94_28_28_12_5 hPK_m69_94_28_28_12_12 hPK_m69_94_28_28_12_5 (by decide +kernel)

private theorem proof17stage11 :
    skewCheck cell17.lo cell17.hi 25000 14 ⟨69, 94, 28, 28, 14, 4, 133⟩ = true := by
  change skewCheck 2751 2900 25000 14 ⟨69, 94, 28, 28, 14, 4, 133⟩ = true
  exact skewCheck_of_vals hTS_m69_94_28_28_14_4 hTR_m69_94_28_28_14_4 hPK_m69_94_28_28_14_14 hPK_m69_94_28_28_14_4 (by decide +kernel)

private theorem proof17stage12 :
    skewCheck cell17.lo cell17.hi 25000 12 ⟨63, 86, 25, 25, 12, 4, 167⟩ = true := by
  change skewCheck 2751 2900 25000 12 ⟨63, 86, 25, 25, 12, 4, 167⟩ = true
  exact skewCheck_of_vals hTS_m63_86_25_25_12_4 hTR_m63_86_25_25_12_4 hPK_m63_86_25_25_12_12 hPK_m63_86_25_25_12_4 (by decide +kernel)

private theorem ready17 : ∀ s ∈ path17, ready cell17 s := by
  intro s hs
  simp only [path17, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof17stage0, by decide +kernel⟩
  · exact ⟨proof17stage1, by decide +kernel⟩
  · exact ⟨proof17stage2, by decide +kernel⟩
  · exact ⟨proof17stage3, by decide +kernel⟩
  · exact ⟨proof17stage4, by decide +kernel⟩
  · exact ⟨proof17stage5, by decide +kernel⟩
  · exact ⟨proof17stage6, by decide +kernel⟩
  · exact ⟨proof17stage7, by decide +kernel⟩
  · exact ⟨proof17stage8, by decide +kernel⟩
  · exact ⟨proof17stage9, by decide +kernel⟩
  · exact ⟨proof17stage10, by decide +kernel⟩
  · exact ⟨proof17stage11, by decide +kernel⟩
  · exact ⟨proof17stage12, by decide +kernel⟩

theorem schedule17_ok : feasible cell17 .plain 50000000000 :=
  ⟨path17,ready17,pay17⟩

private lemma midPair17 : feasible cell17 (.custom 1 1 2) 25700000000000000 := by
  refine ⟨path17, ready17, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path17
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma tallTri17 : feasible cell17 (.custom 5 2 3) 37200000000000000 := by
  refine ⟨path17, ready17, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path17
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding17 : Funding cell17 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2030) h)
  lowPair := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2340) h)
  latePair := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2600) h)
  midPair := fun _ _ => midPair17
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell17.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell17.hi) h)
  lowTri := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2340) h)
  lateTri := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2600) h)
  midTri := fun h _ => False.elim ((by decide +kernel : ¬cell17.lo ≤ 2750) h)
  tallTri := fun _ _ => tallTri17
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell17.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell17.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell17.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell17.hi) h)


end Koala7039
