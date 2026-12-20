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
def cell11 : WindowCert :=
  { lo := 1181, hi := 1480
    ones := ![
    ⟨216, 294, 95, 94, 44, 5, 98087⟩,
    ⟨216, 294, 95, 94, 44, 5, 98087⟩,
    ⟨216, 294, 95, 94, 44, 5, 98087⟩,
    ⟨216, 294, 95, 94, 44, 5, 98087⟩,
    ⟨216, 294, 95, 94, 44, 5, 98087⟩,
    ⟨216, 294, 95, 94, 44, 5, 98087⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨97, 132, 42, 42, 19, 5, 161⟩
    h1 := ⟨97, 132, 42, 42, 19, 5, 161⟩
    mI := 0
    skI := ⟨97, 278, 94, 94, 44, 6, 4⟩
    mT := 0
    skT := ⟨97, 278, 94, 94, 44, 6, 4⟩
    mU := 0
    skU := ⟨97, 278, 94, 94, 44, 6, 4⟩
  }

def path11 : List Stage := [
  ⟨⟨163, 222, 70, 70, 32, 38, 194⟩, 22, 10, false⟩,
  ⟨⟨138, 188, 59, 59, 28, 17, 197⟩, 28, 26, true⟩]

theorem cells11 : sizeOK cell11 ∧ cell11.ones 4 = cell11.ones 5 ∧ common (xPlan cell11) ∧
    cell11.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay11 : listOK cell11 .plain cell11.skI.A path11 ∧ checks (xPlan cell11) .plain ∧
    payTotal cell11 .plain path11 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path11
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_11_4 : rowCheck cell11.lo cell11.hi 1 (cell11.ones 4) = true := by
  change rowCheck 1181 1480 1 ⟨216, 294, 95, 94, 44, 5, 98087⟩ = true
  exact rowCheck_of_vals hTS_m216_294_95_94_44_5 hTR_m216_294_95_94_44_5 hPK_m216_294_95_94_44_5 (by decide +kernel)

private theorem row_11_6 : rowCheck cell11.lo cell11.hi 1 (cell11.ones 6) = true := by
  change rowCheck 1181 1480 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_11_7 : rowCheck cell11.lo cell11.hi 1 (cell11.ones 7) = true := by
  change rowCheck 1181 1480 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_11_8 : rowCheck cell11.lo cell11.hi 1 (cell11.ones 8) = true := by
  change rowCheck 1181 1480 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_11_9 : rowCheck cell11.lo cell11.hi 1 (cell11.ones 9) = true := by
  change rowCheck 1181 1480 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_11_10 : rowCheck cell11.lo cell11.hi 2 cell11.h0 = true := by
  change rowCheck 1181 1480 2 ⟨97, 132, 42, 42, 19, 5, 161⟩ = true
  exact rowCheck_of_vals hTS_m97_132_42_42_19_5 hTR_m97_132_42_42_19_5 hPK_m97_132_42_42_19_5 (by decide +kernel)

theorem window11_ok : windowCheck cell11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_11_4 row_11_4 row_11_4 row_11_4 row_11_4 row_11_4 row_11_6 row_11_7 row_11_8 row_11_9 row_11_10 row_11_10

private theorem proof11stage0 :
    skewCheck cell11.lo cell11.hi 25000 22 ⟨163, 222, 70, 70, 32, 38, 194⟩ = true := by
  change skewCheck 1181 1480 25000 22 ⟨163, 222, 70, 70, 32, 38, 194⟩ = true
  exact skewCheck_of_vals hTS_m163_222_70_70_32_38 hTR_m163_222_70_70_32_38 hPK_m163_222_70_70_32_22 hPK_m163_222_70_70_32_38 (by decide +kernel)

private theorem proof11stage1 :
    skewCheck cell11.lo cell11.hi 25000 28 ⟨138, 188, 59, 59, 28, 17, 197⟩ = true := by
  change skewCheck 1181 1480 25000 28 ⟨138, 188, 59, 59, 28, 17, 197⟩ = true
  exact skewCheck_of_vals hTS_m138_188_59_59_28_17 hTR_m138_188_59_59_28_17 hPK_m138_188_59_59_28_28 hPK_m138_188_59_59_28_17 (by decide +kernel)

private theorem ready11 : ∀ s ∈ path11, ready cell11 s := by
  intro s hs
  simp only [path11, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨proof11stage0, by decide +kernel⟩
  · exact ⟨proof11stage1, by decide +kernel⟩

theorem schedule11_ok : feasible cell11 .plain 50000000000 :=
  ⟨path11,ready11,pay11⟩

theorem funding11 : Funding cell11 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell11.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell11.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell11.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell11.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell11.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell11.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell11.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell11.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell11.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell11.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell11.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell11.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell11.hi) h)


def cell12 : WindowCert :=
  { lo := 1481, hi := 1760
    ones := ![
    ⟨204, 278, 89, 89, 42, 3, 96970⟩,
    ⟨204, 278, 89, 89, 42, 3, 96970⟩,
    ⟨204, 278, 89, 89, 42, 3, 96970⟩,
    ⟨204, 278, 89, 89, 42, 3, 96970⟩,
    ⟨204, 278, 89, 89, 42, 3, 96970⟩,
    ⟨204, 278, 89, 89, 42, 3, 96970⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨86, 117, 37, 37, 17, 5, 161⟩
    h1 := ⟨86, 117, 37, 37, 17, 5, 161⟩
    mI := 0
    skI := ⟨86, 265, 86, 86, 42, 6, 3⟩
    mT := 0
    skT := ⟨86, 265, 86, 86, 42, 6, 3⟩
    mU := 0
    skU := ⟨86, 265, 86, 86, 42, 6, 3⟩
  }

def path12 : List Stage := [
  ⟨⟨160, 218, 69, 69, 32, 41, 167⟩, 16, 8, false⟩,
  ⟨⟨138, 188, 59, 59, 25, 21, 197⟩, 25, 26, true⟩]

theorem cells12 : sizeOK cell12 ∧ cell12.ones 4 = cell12.ones 5 ∧ common (xPlan cell12) ∧
    cell12.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay12 : listOK cell12 .plain cell12.skI.A path12 ∧ checks (xPlan cell12) .plain ∧
    payTotal cell12 .plain path12 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path12
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_12_4 : rowCheck cell12.lo cell12.hi 1 (cell12.ones 4) = true := by
  change rowCheck 1481 1760 1 ⟨204, 278, 89, 89, 42, 3, 96970⟩ = true
  exact rowCheck_of_vals hTS_m204_278_89_89_42_3 hTR_m204_278_89_89_42_3 hPK_m204_278_89_89_42_3 (by decide +kernel)

private theorem row_12_6 : rowCheck cell12.lo cell12.hi 1 (cell12.ones 6) = true := by
  change rowCheck 1481 1760 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_12_7 : rowCheck cell12.lo cell12.hi 1 (cell12.ones 7) = true := by
  change rowCheck 1481 1760 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_12_8 : rowCheck cell12.lo cell12.hi 1 (cell12.ones 8) = true := by
  change rowCheck 1481 1760 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_12_9 : rowCheck cell12.lo cell12.hi 1 (cell12.ones 9) = true := by
  change rowCheck 1481 1760 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_12_10 : rowCheck cell12.lo cell12.hi 2 cell12.h0 = true := by
  change rowCheck 1481 1760 2 ⟨86, 117, 37, 37, 17, 5, 161⟩ = true
  exact rowCheck_of_vals hTS_m86_117_37_37_17_5 hTR_m86_117_37_37_17_5 hPK_m86_117_37_37_17_5 (by decide +kernel)

theorem window12_ok : windowCheck cell12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_12_4 row_12_4 row_12_4 row_12_4 row_12_4 row_12_4 row_12_6 row_12_7 row_12_8 row_12_9 row_12_10 row_12_10

private theorem proof12stage0 :
    skewCheck cell12.lo cell12.hi 25000 16 ⟨160, 218, 69, 69, 32, 41, 167⟩ = true := by
  change skewCheck 1481 1760 25000 16 ⟨160, 218, 69, 69, 32, 41, 167⟩ = true
  exact skewCheck_of_vals hTS_m160_218_69_69_32_41 hTR_m160_218_69_69_32_41 hPK_m160_218_69_69_32_16 hPK_m160_218_69_69_32_41 (by decide +kernel)

private theorem proof12stage1 :
    skewCheck cell12.lo cell12.hi 25000 25 ⟨138, 188, 59, 59, 25, 21, 197⟩ = true := by
  change skewCheck 1481 1760 25000 25 ⟨138, 188, 59, 59, 25, 21, 197⟩ = true
  exact skewCheck_of_vals hTS_m138_188_59_59_25_21 hTR_m138_188_59_59_25_21 hPK_m138_188_59_59_25_25 hPK_m138_188_59_59_25_21 (by decide +kernel)

private theorem ready12 : ∀ s ∈ path12, ready cell12 s := by
  intro s hs
  simp only [path12, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨proof12stage0, by decide +kernel⟩
  · exact ⟨proof12stage1, by decide +kernel⟩

theorem schedule12_ok : feasible cell12 .plain 50000000000 :=
  ⟨path12,ready12,pay12⟩

theorem funding12 : Funding cell12 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell12.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell12.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell12.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell12.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell12.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell12.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell12.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell12.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell12.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell12.hi) h)


def cell13 : WindowCert :=
  { lo := 1761, hi := 2030
    ones := ![
    ⟨196, 266, 86, 86, 40, 2, 212968⟩,
    ⟨196, 266, 86, 86, 40, 2, 212968⟩,
    ⟨196, 266, 86, 86, 40, 2, 212968⟩,
    ⟨196, 266, 86, 86, 40, 2, 212968⟩,
    ⟨196, 266, 86, 86, 40, 2, 212968⟩,
    ⟨196, 266, 86, 86, 40, 2, 212968⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨80, 109, 34, 34, 16, 5, 155⟩
    h1 := ⟨80, 109, 34, 34, 16, 5, 155⟩
    mI := 0
    skI := ⟨80, 265, 86, 86, 42, 7, 2⟩
    mT := 0
    skT := ⟨80, 265, 86, 86, 42, 7, 2⟩
    mU := 0
    skU := ⟨80, 265, 86, 86, 42, 7, 2⟩
  }

def path13 : List Stage := [
  ⟨⟨163, 222, 71, 71, 32, 53, 161⟩, 11, 6, false⟩,
  ⟨⟨130, 177, 55, 55, 25, 24, 174⟩, 18, 8, false⟩,
  ⟨⟨133, 182, 56, 56, 24, 21, 197⟩, 24, 21, true⟩,
  ⟨⟨94, 128, 40, 40, 19, 7, 172⟩, 19, 25, true⟩]

theorem cells13 : sizeOK cell13 ∧ cell13.ones 4 = cell13.ones 5 ∧ common (xPlan cell13) ∧
    cell13.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay13 : listOK cell13 .plain cell13.skI.A path13 ∧ checks (xPlan cell13) .plain ∧
    payTotal cell13 .plain path13 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_13_4 : rowCheck cell13.lo cell13.hi 1 (cell13.ones 4) = true := by
  change rowCheck 1761 2030 1 ⟨196, 266, 86, 86, 40, 2, 212968⟩ = true
  exact rowCheck_of_vals hTS_m196_266_86_86_40_2 hTR_m196_266_86_86_40_2 hPK_m196_266_86_86_40_2 (by decide +kernel)

private theorem row_13_6 : rowCheck cell13.lo cell13.hi 1 (cell13.ones 6) = true := by
  change rowCheck 1761 2030 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_13_7 : rowCheck cell13.lo cell13.hi 1 (cell13.ones 7) = true := by
  change rowCheck 1761 2030 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_13_8 : rowCheck cell13.lo cell13.hi 1 (cell13.ones 8) = true := by
  change rowCheck 1761 2030 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_13_9 : rowCheck cell13.lo cell13.hi 1 (cell13.ones 9) = true := by
  change rowCheck 1761 2030 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_13_10 : rowCheck cell13.lo cell13.hi 2 cell13.h0 = true := by
  change rowCheck 1761 2030 2 ⟨80, 109, 34, 34, 16, 5, 155⟩ = true
  exact rowCheck_of_vals hTS_m80_109_34_34_16_5 hTR_m80_109_34_34_16_5 hPK_m80_109_34_34_16_5 (by decide +kernel)

theorem window13_ok : windowCheck cell13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_13_4 row_13_4 row_13_4 row_13_4 row_13_4 row_13_4 row_13_6 row_13_7 row_13_8 row_13_9 row_13_10 row_13_10

private theorem proof13stage0 :
    skewCheck cell13.lo cell13.hi 25000 11 ⟨163, 222, 71, 71, 32, 53, 161⟩ = true := by
  change skewCheck 1761 2030 25000 11 ⟨163, 222, 71, 71, 32, 53, 161⟩ = true
  exact skewCheck_of_vals hTS_m163_222_71_71_32_53 hTR_m163_222_71_71_32_53 hPK_m163_222_71_71_32_11 hPK_m163_222_71_71_32_53 (by decide +kernel)

private theorem proof13stage1 :
    skewCheck cell13.lo cell13.hi 25000 18 ⟨130, 177, 55, 55, 25, 24, 174⟩ = true := by
  change skewCheck 1761 2030 25000 18 ⟨130, 177, 55, 55, 25, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_m130_177_55_55_25_24 hTR_m130_177_55_55_25_24 hPK_m130_177_55_55_25_18 hPK_m130_177_55_55_25_24 (by decide +kernel)

private theorem proof13stage2 :
    skewCheck cell13.lo cell13.hi 25000 24 ⟨133, 182, 56, 56, 24, 21, 197⟩ = true := by
  change skewCheck 1761 2030 25000 24 ⟨133, 182, 56, 56, 24, 21, 197⟩ = true
  exact skewCheck_of_vals hTS_m133_182_56_56_24_21 hTR_m133_182_56_56_24_21 hPK_m133_182_56_56_24_24 hPK_m133_182_56_56_24_21 (by decide +kernel)

private theorem proof13stage3 :
    skewCheck cell13.lo cell13.hi 25000 19 ⟨94, 128, 40, 40, 19, 7, 172⟩ = true := by
  change skewCheck 1761 2030 25000 19 ⟨94, 128, 40, 40, 19, 7, 172⟩ = true
  exact skewCheck_of_vals hTS_m94_128_40_40_19_7 hTR_m94_128_40_40_19_7 hPK_m94_128_40_40_19_19 hPK_m94_128_40_40_19_7 (by decide +kernel)

private theorem ready13 : ∀ s ∈ path13, ready cell13 s := by
  intro s hs
  simp only [path13, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨proof13stage0, by decide +kernel⟩
  · exact ⟨proof13stage1, by decide +kernel⟩
  · exact ⟨proof13stage2, by decide +kernel⟩
  · exact ⟨proof13stage3, by decide +kernel⟩

theorem schedule13_ok : feasible cell13 .plain 50000000000 :=
  ⟨path13,ready13,pay13⟩

private lemma earlyPair13 : feasible cell13 (.custom 4 1 2) 43300000000000000 := by
  refine ⟨path13, ready13, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path13
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding13 : Funding cell13 where
  separated := by decide +kernel
  earlyPair := fun _ _ => earlyPair13
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell13.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell13.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell13.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell13.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell13.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell13.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell13.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell13.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell13.hi) h)


def cell14 : WindowCert :=
  { lo := 2031, hi := 2340
    ones := ![
    ⟨200, 272, 88, 88, 41, 2, 81011⟩,
    ⟨200, 272, 88, 88, 41, 2, 81011⟩,
    ⟨200, 272, 88, 88, 41, 2, 81011⟩,
    ⟨200, 272, 88, 88, 41, 2, 81011⟩,
    ⟨200, 272, 88, 88, 41, 2, 81011⟩,
    ⟨200, 272, 88, 88, 41, 2, 81011⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨68, 93, 29, 29, 14, 3, 118⟩
    h1 := ⟨68, 93, 29, 29, 14, 3, 118⟩
    mI := 0
    skI := ⟨68, 265, 86, 86, 42, 7, 2⟩
    mT := 0
    skT := ⟨68, 265, 86, 86, 42, 7, 2⟩
    mU := 0
    skU := ⟨68, 265, 86, 86, 42, 7, 2⟩
  }

def path14 : List Stage := [
  ⟨⟨153, 208, 66, 66, 29, 50, 152⟩, 9, 4, false⟩,
  ⟨⟨134, 183, 57, 57, 26, 30, 154⟩, 14, 6, false⟩,
  ⟨⟨135, 184, 57, 57, 26, 24, 174⟩, 21, 8, false⟩,
  ⟨⟨127, 173, 53, 53, 22, 19, 179⟩, 22, 19, true⟩,
  ⟨⟨89, 121, 37, 37, 17, 7, 159⟩, 17, 24, true⟩,
  ⟨⟨84, 115, 35, 35, 17, 6, 174⟩, 17, 32, true⟩]

theorem cells14 : sizeOK cell14 ∧ cell14.ones 4 = cell14.ones 5 ∧ common (xPlan cell14) ∧
    cell14.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay14 : listOK cell14 .plain cell14.skI.A path14 ∧ checks (xPlan cell14) .plain ∧
    payTotal cell14 .plain path14 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_14_4 : rowCheck cell14.lo cell14.hi 1 (cell14.ones 4) = true := by
  change rowCheck 2031 2340 1 ⟨200, 272, 88, 88, 41, 2, 81011⟩ = true
  exact rowCheck_of_vals hTS_m200_272_88_88_41_2 hTR_m200_272_88_88_41_2 hPK_m200_272_88_88_41_2 (by decide +kernel)

private theorem row_14_6 : rowCheck cell14.lo cell14.hi 1 (cell14.ones 6) = true := by
  change rowCheck 2031 2340 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_14_7 : rowCheck cell14.lo cell14.hi 1 (cell14.ones 7) = true := by
  change rowCheck 2031 2340 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_14_8 : rowCheck cell14.lo cell14.hi 1 (cell14.ones 8) = true := by
  change rowCheck 2031 2340 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_14_9 : rowCheck cell14.lo cell14.hi 1 (cell14.ones 9) = true := by
  change rowCheck 2031 2340 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_14_10 : rowCheck cell14.lo cell14.hi 2 cell14.h0 = true := by
  change rowCheck 2031 2340 2 ⟨68, 93, 29, 29, 14, 3, 118⟩ = true
  exact rowCheck_of_vals hTS_m68_93_29_29_14_3 hTR_m68_93_29_29_14_3 hPK_m68_93_29_29_14_3 (by decide +kernel)

theorem window14_ok : windowCheck cell14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_14_4 row_14_4 row_14_4 row_14_4 row_14_4 row_14_4 row_14_6 row_14_7 row_14_8 row_14_9 row_14_10 row_14_10

private theorem proof14stage0 :
    skewCheck cell14.lo cell14.hi 25000 9 ⟨153, 208, 66, 66, 29, 50, 152⟩ = true := by
  change skewCheck 2031 2340 25000 9 ⟨153, 208, 66, 66, 29, 50, 152⟩ = true
  exact skewCheck_of_vals hTS_m153_208_66_66_29_50 hTR_m153_208_66_66_29_50 hPK_m153_208_66_66_29_9 hPK_m153_208_66_66_29_50 (by decide +kernel)

private theorem proof14stage1 :
    skewCheck cell14.lo cell14.hi 25000 14 ⟨134, 183, 57, 57, 26, 30, 154⟩ = true := by
  change skewCheck 2031 2340 25000 14 ⟨134, 183, 57, 57, 26, 30, 154⟩ = true
  exact skewCheck_of_vals hTS_m134_183_57_57_26_30 hTR_m134_183_57_57_26_30 hPK_m134_183_57_57_26_14 hPK_m134_183_57_57_26_30 (by decide +kernel)

private theorem proof14stage2 :
    skewCheck cell14.lo cell14.hi 25000 21 ⟨135, 184, 57, 57, 26, 24, 174⟩ = true := by
  change skewCheck 2031 2340 25000 21 ⟨135, 184, 57, 57, 26, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_m135_184_57_57_26_24 hTR_m135_184_57_57_26_24 hPK_m135_184_57_57_26_21 hPK_m135_184_57_57_26_24 (by decide +kernel)

private theorem proof14stage3 :
    skewCheck cell14.lo cell14.hi 25000 22 ⟨127, 173, 53, 53, 22, 19, 179⟩ = true := by
  change skewCheck 2031 2340 25000 22 ⟨127, 173, 53, 53, 22, 19, 179⟩ = true
  exact skewCheck_of_vals hTS_m127_173_53_53_22_19 hTR_m127_173_53_53_22_19 hPK_m127_173_53_53_22_22 hPK_m127_173_53_53_22_19 (by decide +kernel)

private theorem proof14stage4 :
    skewCheck cell14.lo cell14.hi 25000 17 ⟨89, 121, 37, 37, 17, 7, 159⟩ = true := by
  change skewCheck 2031 2340 25000 17 ⟨89, 121, 37, 37, 17, 7, 159⟩ = true
  exact skewCheck_of_vals hTS_m89_121_37_37_17_7 hTR_m89_121_37_37_17_7 hPK_m89_121_37_37_17_17 hPK_m89_121_37_37_17_7 (by decide +kernel)

private theorem proof14stage5 :
    skewCheck cell14.lo cell14.hi 25000 17 ⟨84, 115, 35, 35, 17, 6, 174⟩ = true := by
  change skewCheck 2031 2340 25000 17 ⟨84, 115, 35, 35, 17, 6, 174⟩ = true
  exact skewCheck_of_vals hTS_m84_115_35_35_17_6 hTR_m84_115_35_35_17_6 hPK_m84_115_35_35_17_17 hPK_m84_115_35_35_17_6 (by decide +kernel)

private theorem ready14 : ∀ s ∈ path14, ready cell14 s := by
  intro s hs
  simp only [path14, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨proof14stage0, by decide +kernel⟩
  · exact ⟨proof14stage1, by decide +kernel⟩
  · exact ⟨proof14stage2, by decide +kernel⟩
  · exact ⟨proof14stage3, by decide +kernel⟩
  · exact ⟨proof14stage4, by decide +kernel⟩
  · exact ⟨proof14stage5, by decide +kernel⟩

theorem schedule14_ok : feasible cell14 .plain 50000000000 :=
  ⟨path14,ready14,pay14⟩

private lemma lowPair14 : feasible cell14 (.custom 1 1 2) 42700000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private lemma lowTri14 : feasible cell14 (.custom 5 2 3) 58200000000000000 := by
  refine ⟨path14, ready14, ?_⟩
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path14
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


theorem funding14 : Funding cell14 where
  separated := by decide +kernel
  earlyPair := fun h _ => False.elim ((by decide +kernel : ¬cell14.lo ≤ 2030) h)
  lowPair := fun _ _ => lowPair14
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell14.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell14.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)
  lowTri := fun _ _ => lowTri14
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell14.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell14.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell14.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell14.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell14.hi) h)


end Koala7039
