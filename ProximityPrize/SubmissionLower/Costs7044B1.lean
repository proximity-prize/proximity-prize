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
def cell1 : WindowCert :=
  { lo := 151, hi := 160
    ones := ![
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨162, 220, 71, 71, 33, 5, 147⟩
    h1 := ⟨162, 220, 71, 71, 33, 5, 147⟩
    mI := 0
    skI := ⟨162, 340, 112, 112, 54, 1, 7⟩
    mT := 0
    skT := ⟨162, 340, 112, 112, 54, 1, 7⟩
    mU := 0
    skU := ⟨162, 340, 112, 112, 54, 1, 7⟩
  }

def path1 : List Stage := [
  ⟨⟨167, 227, 74, 74, 37, 24, 199⟩, 37, 24, true⟩]

theorem cells1 : sizeOK cell1 ∧ cell1.ones 4 = cell1.ones 5 ∧ common (xPlan cell1) ∧
    cell1.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay1 : listOK cell1 .plain cell1.skI.A path1 ∧ checks (xPlan cell1) .plain ∧
    payTotal cell1 .plain path1 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path1
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_1_4 : rowCheck cell1.lo cell1.hi 1 (cell1.ones 4) = true := by
  change rowCheck 151 160 1 ⟨189, 257, 83, 83, 40, 22, 33567⟩ = true
  exact rowCheck_of_vals hTS_m189_257_83_83_40_22 hTR_m189_257_83_83_40_22 hPK_m189_257_83_83_40_22 (by decide +kernel)

private theorem row_1_6 : rowCheck cell1.lo cell1.hi 1 (cell1.ones 6) = true := by
  change rowCheck 151 160 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_1_7 : rowCheck cell1.lo cell1.hi 1 (cell1.ones 7) = true := by
  change rowCheck 151 160 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_1_8 : rowCheck cell1.lo cell1.hi 1 (cell1.ones 8) = true := by
  change rowCheck 151 160 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_1_9 : rowCheck cell1.lo cell1.hi 1 (cell1.ones 9) = true := by
  change rowCheck 151 160 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_1_10 : rowCheck cell1.lo cell1.hi 2 cell1.h0 = true := by
  change rowCheck 151 160 2 ⟨162, 220, 71, 71, 33, 5, 147⟩ = true
  exact rowCheck_of_vals hTS_m162_220_71_71_33_5 hTR_m162_220_71_71_33_5 hPK_m162_220_71_71_33_5 (by decide +kernel)

theorem window1_ok : windowCheck cell1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_1_4 row_1_4 row_1_4 row_1_4 row_1_4 row_1_4 row_1_6 row_1_7 row_1_8 row_1_9 row_1_10 row_1_10

private theorem proof1stage0 :
    skewCheck cell1.lo cell1.hi 25000 37 ⟨167, 227, 74, 74, 37, 24, 199⟩ = true := by
  change skewCheck 151 160 25000 37 ⟨167, 227, 74, 74, 37, 24, 199⟩ = true
  exact skewCheck_of_vals hTS_m167_227_74_74_37_24 hTR_m167_227_74_74_37_24 hPK_m167_227_74_74_37_37 hPK_m167_227_74_74_37_24 (by decide +kernel)

private theorem ready1 : ∀ s ∈ path1, ready cell1 s := by
  intro s hs
  simp only [path1, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof1stage0, by decide +kernel⟩

theorem schedule1_ok : feasible cell1 .plain 50000000000 :=
  ⟨path1,ready1,pay1⟩

theorem funding1 : Funding cell1 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell1.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell1.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell1.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell1.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell1.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell1.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell1.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell1.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell1.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell1.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell1.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell1.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell1.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell1.hi) h)


def cell2 : WindowCert :=
  { lo := 161, hi := 180
    ones := ![
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨161, 219, 71, 71, 33, 5, 147⟩
    h1 := ⟨161, 219, 71, 71, 33, 5, 147⟩
    mI := 0
    skI := ⟨161, 340, 112, 112, 54, 1, 10⟩
    mT := 0
    skT := ⟨161, 340, 112, 112, 54, 1, 10⟩
    mU := 0
    skU := ⟨161, 340, 112, 112, 54, 1, 10⟩
  }

def path2 : List Stage := [
  ⟨⟨164, 223, 72, 72, 36, 18, 208⟩, 36, 24, true⟩]

theorem cells2 : sizeOK cell2 ∧ cell2.ones 4 = cell2.ones 5 ∧ common (xPlan cell2) ∧
    cell2.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay2 : listOK cell2 .plain cell2.skI.A path2 ∧ checks (xPlan cell2) .plain ∧
    payTotal cell2 .plain path2 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path2
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_2_4 : rowCheck cell2.lo cell2.hi 1 (cell2.ones 4) = true := by
  change rowCheck 161 180 1 ⟨189, 257, 83, 83, 40, 22, 33567⟩ = true
  exact rowCheck_of_vals hTS_m189_257_83_83_40_22 hTR_m189_257_83_83_40_22 hPK_m189_257_83_83_40_22 (by decide +kernel)

private theorem row_2_6 : rowCheck cell2.lo cell2.hi 1 (cell2.ones 6) = true := by
  change rowCheck 161 180 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_2_7 : rowCheck cell2.lo cell2.hi 1 (cell2.ones 7) = true := by
  change rowCheck 161 180 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_2_8 : rowCheck cell2.lo cell2.hi 1 (cell2.ones 8) = true := by
  change rowCheck 161 180 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_2_9 : rowCheck cell2.lo cell2.hi 1 (cell2.ones 9) = true := by
  change rowCheck 161 180 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_2_10 : rowCheck cell2.lo cell2.hi 2 cell2.h0 = true := by
  change rowCheck 161 180 2 ⟨161, 219, 71, 71, 33, 5, 147⟩ = true
  exact rowCheck_of_vals hTS_m161_219_71_71_33_5 hTR_m161_219_71_71_33_5 hPK_m161_219_71_71_33_5 (by decide +kernel)

theorem window2_ok : windowCheck cell2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_2_4 row_2_4 row_2_4 row_2_4 row_2_4 row_2_4 row_2_6 row_2_7 row_2_8 row_2_9 row_2_10 row_2_10

private theorem proof2stage0 :
    skewCheck cell2.lo cell2.hi 25000 36 ⟨164, 223, 72, 72, 36, 18, 208⟩ = true := by
  change skewCheck 161 180 25000 36 ⟨164, 223, 72, 72, 36, 18, 208⟩ = true
  exact skewCheck_of_vals hTS_m164_223_72_72_36_18 hTR_m164_223_72_72_36_18 hPK_m164_223_72_72_36_36 hPK_m164_223_72_72_36_18 (by decide +kernel)

private theorem ready2 : ∀ s ∈ path2, ready cell2 s := by
  intro s hs
  simp only [path2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof2stage0, by decide +kernel⟩

theorem schedule2_ok : feasible cell2 .plain 50000000000 :=
  ⟨path2,ready2,pay2⟩

theorem funding2 : Funding cell2 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell2.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell2.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell2.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell2.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell2.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell2.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell2.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell2.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell2.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell2.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell2.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell2.hi) h)


def cell3 : WindowCert :=
  { lo := 181, hi := 210
    ones := ![
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨189, 257, 83, 83, 40, 22, 33567⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨173, 235, 76, 76, 36, 7, 127⟩
    h1 := ⟨173, 235, 76, 76, 36, 7, 127⟩
    mI := 0
    skI := ⟨173, 300, 99, 99, 48, 6, 14⟩
    mT := 0
    skT := ⟨173, 300, 99, 99, 48, 6, 14⟩
    mU := 0
    skU := ⟨173, 300, 99, 99, 48, 6, 14⟩
  }

def path3 : List Stage := [
  ⟨⟨160, 218, 70, 70, 34, 14, 223⟩, 34, 15, true⟩]

theorem cells3 : sizeOK cell3 ∧ cell3.ones 4 = cell3.ones 5 ∧ common (xPlan cell3) ∧
    cell3.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay3 : listOK cell3 .plain cell3.skI.A path3 ∧ checks (xPlan cell3) .plain ∧
    payTotal cell3 .plain path3 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path3
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_3_4 : rowCheck cell3.lo cell3.hi 1 (cell3.ones 4) = true := by
  change rowCheck 181 210 1 ⟨189, 257, 83, 83, 40, 22, 33567⟩ = true
  exact rowCheck_of_vals hTS_m189_257_83_83_40_22 hTR_m189_257_83_83_40_22 hPK_m189_257_83_83_40_22 (by decide +kernel)

private theorem row_3_6 : rowCheck cell3.lo cell3.hi 1 (cell3.ones 6) = true := by
  change rowCheck 181 210 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_3_7 : rowCheck cell3.lo cell3.hi 1 (cell3.ones 7) = true := by
  change rowCheck 181 210 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_3_8 : rowCheck cell3.lo cell3.hi 1 (cell3.ones 8) = true := by
  change rowCheck 181 210 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_3_9 : rowCheck cell3.lo cell3.hi 1 (cell3.ones 9) = true := by
  change rowCheck 181 210 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_3_10 : rowCheck cell3.lo cell3.hi 2 cell3.h0 = true := by
  change rowCheck 181 210 2 ⟨173, 235, 76, 76, 36, 7, 127⟩ = true
  exact rowCheck_of_vals hTS_m173_235_76_76_36_7 hTR_m173_235_76_76_36_7 hPK_m173_235_76_76_36_7 (by decide +kernel)

theorem window3_ok : windowCheck cell3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_3_4 row_3_4 row_3_4 row_3_4 row_3_4 row_3_4 row_3_6 row_3_7 row_3_8 row_3_9 row_3_10 row_3_10

private theorem proof3stage0 :
    skewCheck cell3.lo cell3.hi 25000 34 ⟨160, 218, 70, 70, 34, 14, 223⟩ = true := by
  change skewCheck 181 210 25000 34 ⟨160, 218, 70, 70, 34, 14, 223⟩ = true
  exact skewCheck_of_vals hTS_m160_218_70_70_34_14 hTR_m160_218_70_70_34_14 hPK_m160_218_70_70_34_34 hPK_m160_218_70_70_34_14 (by decide +kernel)

private theorem ready3 : ∀ s ∈ path3, ready cell3 s := by
  intro s hs
  simp only [path3, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof3stage0, by decide +kernel⟩

theorem schedule3_ok : feasible cell3 .plain 50000000000 :=
  ⟨path3,ready3,pay3⟩

theorem funding3 : Funding cell3 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell3.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell3.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell3.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell3.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell3.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell3.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell3.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell3.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell3.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell3.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell3.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell3.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell3.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell3.hi) h)


def cell4 : WindowCert :=
  { lo := 211, hi := 250
    ones := ![
    ⟨186, 253, 82, 82, 39, 14, 13598⟩,
    ⟨186, 253, 82, 82, 39, 14, 13598⟩,
    ⟨186, 253, 82, 82, 39, 14, 13598⟩,
    ⟨186, 253, 82, 82, 39, 14, 13598⟩,
    ⟨186, 253, 82, 82, 39, 14, 13598⟩,
    ⟨186, 253, 82, 82, 39, 14, 13598⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨155, 211, 68, 68, 32, 5, 160⟩
    h1 := ⟨155, 211, 68, 68, 32, 5, 160⟩
    mI := 0
    skI := ⟨155, 300, 99, 99, 48, 7, 9⟩
    mT := 0
    skT := ⟨155, 300, 99, 99, 48, 7, 9⟩
    mU := 0
    skU := ⟨155, 300, 99, 99, 48, 7, 9⟩
  }

def path4 : List Stage := [
  ⟨⟨164, 223, 72, 72, 36, 20, 209⟩, 36, 26, true⟩]

theorem cells4 : sizeOK cell4 ∧ cell4.ones 4 = cell4.ones 5 ∧ common (xPlan cell4) ∧
    cell4.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay4 : listOK cell4 .plain cell4.skI.A path4 ∧ checks (xPlan cell4) .plain ∧
    payTotal cell4 .plain path4 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path4
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_4_4 : rowCheck cell4.lo cell4.hi 1 (cell4.ones 4) = true := by
  change rowCheck 211 250 1 ⟨186, 253, 82, 82, 39, 14, 13598⟩ = true
  exact rowCheck_of_vals hTS_m186_253_82_82_39_14 hTR_m186_253_82_82_39_14 hPK_m186_253_82_82_39_14 (by decide +kernel)

private theorem row_4_6 : rowCheck cell4.lo cell4.hi 1 (cell4.ones 6) = true := by
  change rowCheck 211 250 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_4_7 : rowCheck cell4.lo cell4.hi 1 (cell4.ones 7) = true := by
  change rowCheck 211 250 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_4_8 : rowCheck cell4.lo cell4.hi 1 (cell4.ones 8) = true := by
  change rowCheck 211 250 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_4_9 : rowCheck cell4.lo cell4.hi 1 (cell4.ones 9) = true := by
  change rowCheck 211 250 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_4_10 : rowCheck cell4.lo cell4.hi 2 cell4.h0 = true := by
  change rowCheck 211 250 2 ⟨155, 211, 68, 68, 32, 5, 160⟩ = true
  exact rowCheck_of_vals hTS_m155_211_68_68_32_5 hTR_m155_211_68_68_32_5 hPK_m155_211_68_68_32_5 (by decide +kernel)

theorem window4_ok : windowCheck cell4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_4_4 row_4_4 row_4_4 row_4_4 row_4_4 row_4_4 row_4_6 row_4_7 row_4_8 row_4_9 row_4_10 row_4_10

private theorem proof4stage0 :
    skewCheck cell4.lo cell4.hi 25000 36 ⟨164, 223, 72, 72, 36, 20, 209⟩ = true := by
  change skewCheck 211 250 25000 36 ⟨164, 223, 72, 72, 36, 20, 209⟩ = true
  exact skewCheck_of_vals hTS_m164_223_72_72_36_20 hTR_m164_223_72_72_36_20 hPK_m164_223_72_72_36_36 hPK_m164_223_72_72_36_20 (by decide +kernel)

private theorem ready4 : ∀ s ∈ path4, ready cell4 s := by
  intro s hs
  simp only [path4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof4stage0, by decide +kernel⟩

theorem schedule4_ok : feasible cell4 .plain 50000000000 :=
  ⟨path4,ready4,pay4⟩

theorem funding4 : Funding cell4 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell4.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell4.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell4.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell4.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell4.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell4.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell4.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell4.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell4.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell4.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell4.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell4.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell4.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell4.hi) h)


def cell5 : WindowCert :=
  { lo := 251, hi := 310
    ones := ![
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨150, 204, 66, 66, 31, 5, 169⟩
    h1 := ⟨150, 204, 66, 66, 31, 5, 169⟩
    mI := 0
    skI := ⟨150, 300, 99, 99, 48, 7, 6⟩
    mT := 0
    skT := ⟨150, 300, 99, 99, 48, 7, 6⟩
    mU := 0
    skU := ⟨150, 300, 99, 99, 48, 7, 6⟩
  }

def path5 : List Stage := [
  ⟨⟨170, 231, 74, 74, 37, 29, 209⟩, 37, 28, true⟩]

theorem cells5 : sizeOK cell5 ∧ cell5.ones 4 = cell5.ones 5 ∧ common (xPlan cell5) ∧
    cell5.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay5 : listOK cell5 .plain cell5.skI.A path5 ∧ checks (xPlan cell5) .plain ∧
    payTotal cell5 .plain path5 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path5
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_5_4 : rowCheck cell5.lo cell5.hi 1 (cell5.ones 4) = true := by
  change rowCheck 251 310 1 ⟨194, 264, 85, 85, 39, 12, 103348⟩ = true
  exact rowCheck_of_vals hTS_m194_264_85_85_39_12 hTR_m194_264_85_85_39_12 hPK_m194_264_85_85_39_12 (by decide +kernel)

private theorem row_5_6 : rowCheck cell5.lo cell5.hi 1 (cell5.ones 6) = true := by
  change rowCheck 251 310 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_5_7 : rowCheck cell5.lo cell5.hi 1 (cell5.ones 7) = true := by
  change rowCheck 251 310 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_5_8 : rowCheck cell5.lo cell5.hi 1 (cell5.ones 8) = true := by
  change rowCheck 251 310 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_5_9 : rowCheck cell5.lo cell5.hi 1 (cell5.ones 9) = true := by
  change rowCheck 251 310 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_5_10 : rowCheck cell5.lo cell5.hi 2 cell5.h0 = true := by
  change rowCheck 251 310 2 ⟨150, 204, 66, 66, 31, 5, 169⟩ = true
  exact rowCheck_of_vals hTS_m150_204_66_66_31_5 hTR_m150_204_66_66_31_5 hPK_m150_204_66_66_31_5 (by decide +kernel)

theorem window5_ok : windowCheck cell5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_5_4 row_5_4 row_5_4 row_5_4 row_5_4 row_5_4 row_5_6 row_5_7 row_5_8 row_5_9 row_5_10 row_5_10

private theorem proof5stage0 :
    skewCheck cell5.lo cell5.hi 25000 37 ⟨170, 231, 74, 74, 37, 29, 209⟩ = true := by
  change skewCheck 251 310 25000 37 ⟨170, 231, 74, 74, 37, 29, 209⟩ = true
  exact skewCheck_of_vals hTS_m170_231_74_74_37_29 hTR_m170_231_74_74_37_29 hPK_m170_231_74_74_37_37 hPK_m170_231_74_74_37_29 (by decide +kernel)

private theorem ready5 : ∀ s ∈ path5, ready cell5 s := by
  intro s hs
  simp only [path5, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof5stage0, by decide +kernel⟩

theorem schedule5_ok : feasible cell5 .plain 50000000000 :=
  ⟨path5,ready5,pay5⟩

theorem funding5 : Funding cell5 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell5.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell5.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell5.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell5.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell5.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell5.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell5.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell5.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell5.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell5.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell5.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell5.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell5.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell5.hi) h)


def cell6 : WindowCert :=
  { lo := 311, hi := 390
    ones := ![
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨194, 264, 85, 85, 39, 12, 103348⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨144, 196, 63, 63, 30, 5, 176⟩
    h1 := ⟨144, 196, 63, 63, 30, 5, 176⟩
    mI := 0
    skI := ⟨144, 300, 99, 99, 48, 7, 8⟩
    mT := 0
    skT := ⟨144, 300, 99, 99, 48, 7, 8⟩
    mU := 0
    skU := ⟨144, 300, 99, 99, 48, 7, 8⟩
  }

def path6 : List Stage := [
  ⟨⟨164, 223, 72, 72, 36, 24, 224⟩, 36, 29, true⟩]

theorem cells6 : sizeOK cell6 ∧ cell6.ones 4 = cell6.ones 5 ∧ common (xPlan cell6) ∧
    cell6.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay6 : listOK cell6 .plain cell6.skI.A path6 ∧ checks (xPlan cell6) .plain ∧
    payTotal cell6 .plain path6 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path6
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_6_4 : rowCheck cell6.lo cell6.hi 1 (cell6.ones 4) = true := by
  change rowCheck 311 390 1 ⟨194, 264, 85, 85, 39, 12, 103348⟩ = true
  exact rowCheck_of_vals hTS_m194_264_85_85_39_12 hTR_m194_264_85_85_39_12 hPK_m194_264_85_85_39_12 (by decide +kernel)

private theorem row_6_6 : rowCheck cell6.lo cell6.hi 1 (cell6.ones 6) = true := by
  change rowCheck 311 390 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_6_7 : rowCheck cell6.lo cell6.hi 1 (cell6.ones 7) = true := by
  change rowCheck 311 390 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_6_8 : rowCheck cell6.lo cell6.hi 1 (cell6.ones 8) = true := by
  change rowCheck 311 390 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_6_9 : rowCheck cell6.lo cell6.hi 1 (cell6.ones 9) = true := by
  change rowCheck 311 390 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_6_10 : rowCheck cell6.lo cell6.hi 2 cell6.h0 = true := by
  change rowCheck 311 390 2 ⟨144, 196, 63, 63, 30, 5, 176⟩ = true
  exact rowCheck_of_vals hTS_m144_196_63_63_30_5 hTR_m144_196_63_63_30_5 hPK_m144_196_63_63_30_5 (by decide +kernel)

theorem window6_ok : windowCheck cell6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_6_4 row_6_4 row_6_4 row_6_4 row_6_4 row_6_4 row_6_6 row_6_7 row_6_8 row_6_9 row_6_10 row_6_10

private theorem proof6stage0 :
    skewCheck cell6.lo cell6.hi 25000 36 ⟨164, 223, 72, 72, 36, 24, 224⟩ = true := by
  change skewCheck 311 390 25000 36 ⟨164, 223, 72, 72, 36, 24, 224⟩ = true
  exact skewCheck_of_vals hTS_m164_223_72_72_36_24 hTR_m164_223_72_72_36_24 hPK_m164_223_72_72_36_36 hPK_m164_223_72_72_36_24 (by decide +kernel)

private theorem ready6 : ∀ s ∈ path6, ready cell6 s := by
  intro s hs
  simp only [path6, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof6stage0, by decide +kernel⟩

theorem schedule6_ok : feasible cell6 .plain 50000000000 :=
  ⟨path6,ready6,pay6⟩

theorem funding6 : Funding cell6 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell6.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell6.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell6.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell6.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell6.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell6.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell6.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell6.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell6.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell6.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell6.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell6.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell6.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell6.hi) h)


def cell7 : WindowCert :=
  { lo := 391, hi := 500
    ones := ![
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨141, 192, 62, 62, 29, 5, 165⟩
    h1 := ⟨141, 192, 62, 62, 29, 5, 165⟩
    mI := 0
    skI := ⟨141, 265, 86, 86, 42, 6, 6⟩
    mT := 0
    skT := ⟨141, 265, 86, 86, 42, 6, 6⟩
    mU := 0
    skU := ⟨141, 265, 86, 86, 42, 6, 6⟩
  }

def path7 : List Stage := [
  ⟨⟨169, 230, 74, 74, 36, 29, 209⟩, 36, 27, true⟩]

theorem cells7 : sizeOK cell7 ∧ cell7.ones 4 = cell7.ones 5 ∧ common (xPlan cell7) ∧
    cell7.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay7 : listOK cell7 .plain cell7.skI.A path7 ∧ checks (xPlan cell7) .plain ∧
    payTotal cell7 .plain path7 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path7
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_7_4 : rowCheck cell7.lo cell7.hi 1 (cell7.ones 4) = true := by
  change rowCheck 391 500 1 ⟨203, 276, 89, 89, 41, 9, 35362⟩ = true
  exact rowCheck_of_vals hTS_m203_276_89_89_41_9 hTR_m203_276_89_89_41_9 hPK_m203_276_89_89_41_9 (by decide +kernel)

private theorem row_7_6 : rowCheck cell7.lo cell7.hi 1 (cell7.ones 6) = true := by
  change rowCheck 391 500 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_7_7 : rowCheck cell7.lo cell7.hi 1 (cell7.ones 7) = true := by
  change rowCheck 391 500 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_7_8 : rowCheck cell7.lo cell7.hi 1 (cell7.ones 8) = true := by
  change rowCheck 391 500 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_7_9 : rowCheck cell7.lo cell7.hi 1 (cell7.ones 9) = true := by
  change rowCheck 391 500 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_7_10 : rowCheck cell7.lo cell7.hi 2 cell7.h0 = true := by
  change rowCheck 391 500 2 ⟨141, 192, 62, 62, 29, 5, 165⟩ = true
  exact rowCheck_of_vals hTS_m141_192_62_62_29_5 hTR_m141_192_62_62_29_5 hPK_m141_192_62_62_29_5 (by decide +kernel)

theorem window7_ok : windowCheck cell7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_7_4 row_7_4 row_7_4 row_7_4 row_7_4 row_7_4 row_7_6 row_7_7 row_7_8 row_7_9 row_7_10 row_7_10

private theorem proof7stage0 :
    skewCheck cell7.lo cell7.hi 25000 36 ⟨169, 230, 74, 74, 36, 29, 209⟩ = true := by
  change skewCheck 391 500 25000 36 ⟨169, 230, 74, 74, 36, 29, 209⟩ = true
  exact skewCheck_of_vals hTS_m169_230_74_74_36_29 hTR_m169_230_74_74_36_29 hPK_m169_230_74_74_36_36 hPK_m169_230_74_74_36_29 (by decide +kernel)

private theorem ready7 : ∀ s ∈ path7, ready cell7 s := by
  intro s hs
  simp only [path7, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof7stage0, by decide +kernel⟩

theorem schedule7_ok : feasible cell7 .plain 50000000000 :=
  ⟨path7,ready7,pay7⟩

theorem funding7 : Funding cell7 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell7.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell7.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell7.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell7.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell7.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell7.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell7.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell7.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell7.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell7.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell7.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell7.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell7.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell7.hi) h)


def cell8 : WindowCert :=
  { lo := 501, hi := 650
    ones := ![
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨203, 276, 89, 89, 41, 9, 35362⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨137, 186, 60, 60, 27, 5, 158⟩
    h1 := ⟨137, 186, 60, 60, 27, 5, 158⟩
    mI := 0
    skI := ⟨137, 265, 86, 86, 42, 6, 7⟩
    mT := 0
    skT := ⟨137, 265, 86, 86, 42, 6, 7⟩
    mU := 0
    skU := ⟨137, 265, 86, 86, 42, 6, 7⟩
  }

def path8 : List Stage := [
  ⟨⟨166, 226, 72, 72, 36, 27, 223⟩, 36, 26, true⟩]

theorem cells8 : sizeOK cell8 ∧ cell8.ones 4 = cell8.ones 5 ∧ common (xPlan cell8) ∧
    cell8.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay8 : listOK cell8 .plain cell8.skI.A path8 ∧ checks (xPlan cell8) .plain ∧
    payTotal cell8 .plain path8 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path8
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_8_4 : rowCheck cell8.lo cell8.hi 1 (cell8.ones 4) = true := by
  change rowCheck 501 650 1 ⟨203, 276, 89, 89, 41, 9, 35362⟩ = true
  exact rowCheck_of_vals hTS_m203_276_89_89_41_9 hTR_m203_276_89_89_41_9 hPK_m203_276_89_89_41_9 (by decide +kernel)

private theorem row_8_6 : rowCheck cell8.lo cell8.hi 1 (cell8.ones 6) = true := by
  change rowCheck 501 650 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_8_7 : rowCheck cell8.lo cell8.hi 1 (cell8.ones 7) = true := by
  change rowCheck 501 650 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_8_8 : rowCheck cell8.lo cell8.hi 1 (cell8.ones 8) = true := by
  change rowCheck 501 650 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_8_9 : rowCheck cell8.lo cell8.hi 1 (cell8.ones 9) = true := by
  change rowCheck 501 650 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_8_10 : rowCheck cell8.lo cell8.hi 2 cell8.h0 = true := by
  change rowCheck 501 650 2 ⟨137, 186, 60, 60, 27, 5, 158⟩ = true
  exact rowCheck_of_vals hTS_m137_186_60_60_27_5 hTR_m137_186_60_60_27_5 hPK_m137_186_60_60_27_5 (by decide +kernel)

theorem window8_ok : windowCheck cell8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_8_4 row_8_4 row_8_4 row_8_4 row_8_4 row_8_4 row_8_6 row_8_7 row_8_8 row_8_9 row_8_10 row_8_10

private theorem proof8stage0 :
    skewCheck cell8.lo cell8.hi 25000 36 ⟨166, 226, 72, 72, 36, 27, 223⟩ = true := by
  change skewCheck 501 650 25000 36 ⟨166, 226, 72, 72, 36, 27, 223⟩ = true
  exact skewCheck_of_vals hTS_m166_226_72_72_36_27 hTR_m166_226_72_72_36_27 hPK_m166_226_72_72_36_36 hPK_m166_226_72_72_36_27 (by decide +kernel)

private theorem ready8 : ∀ s ∈ path8, ready cell8 s := by
  intro s hs
  simp only [path8, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof8stage0, by decide +kernel⟩

theorem schedule8_ok : feasible cell8 .plain 50000000000 :=
  ⟨path8,ready8,pay8⟩

theorem funding8 : Funding cell8 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell8.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell8.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell8.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell8.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell8.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell8.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell8.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell8.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell8.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell8.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell8.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell8.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell8.hi) h)


def cell9 : WindowCert :=
  { lo := 651, hi := 875
    ones := ![
    ⟨201, 274, 88, 88, 41, 6, 130508⟩,
    ⟨201, 274, 88, 88, 41, 6, 130508⟩,
    ⟨201, 274, 88, 88, 41, 6, 130508⟩,
    ⟨201, 274, 88, 88, 41, 6, 130508⟩,
    ⟨201, 274, 88, 88, 41, 6, 130508⟩,
    ⟨201, 274, 88, 88, 41, 6, 130508⟩,
    ⟨244, 332, 108, 108, 50, 16, 42285⟩,
    ⟨202, 275, 88, 88, 41, 6, 39768⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨117, 159, 51, 51, 24, 5, 185⟩
    h1 := ⟨117, 159, 51, 51, 24, 5, 185⟩
    mI := 0
    skI := ⟨117, 278, 94, 94, 44, 6, 5⟩
    mT := 0
    skT := ⟨117, 278, 94, 94, 44, 6, 5⟩
    mU := 0
    skU := ⟨117, 278, 94, 94, 44, 6, 5⟩
  }

def path9 : List Stage := [
  ⟨⟨177, 241, 77, 77, 36, 36, 221⟩, 36, 30, true⟩]

theorem cells9 : sizeOK cell9 ∧ cell9.ones 4 = cell9.ones 5 ∧ common (xPlan cell9) ∧
    cell9.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay9 : listOK cell9 .plain cell9.skI.A path9 ∧ checks (xPlan cell9) .plain ∧
    payTotal cell9 .plain path9 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path9
  refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_9_4 : rowCheck cell9.lo cell9.hi 1 (cell9.ones 4) = true := by
  change rowCheck 651 875 1 ⟨201, 274, 88, 88, 41, 6, 130508⟩ = true
  exact rowCheck_of_vals hTS_m201_274_88_88_41_6 hTR_m201_274_88_88_41_6 hPK_m201_274_88_88_41_6 (by decide +kernel)

private theorem row_9_6 : rowCheck cell9.lo cell9.hi 1 (cell9.ones 6) = true := by
  change rowCheck 651 875 1 ⟨244, 332, 108, 108, 50, 16, 42285⟩ = true
  exact rowCheck_of_vals hTS_m244_332_108_108_50_16 hTR_m244_332_108_108_50_16 hPK_m244_332_108_108_50_16 (by decide +kernel)

private theorem row_9_7 : rowCheck cell9.lo cell9.hi 1 (cell9.ones 7) = true := by
  change rowCheck 651 875 1 ⟨202, 275, 88, 88, 41, 6, 39768⟩ = true
  exact rowCheck_of_vals hTS_m202_275_88_88_41_6 hTR_m202_275_88_88_41_6 hPK_m202_275_88_88_41_6 (by decide +kernel)

private theorem row_9_8 : rowCheck cell9.lo cell9.hi 1 (cell9.ones 8) = true := by
  change rowCheck 651 875 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_9_9 : rowCheck cell9.lo cell9.hi 1 (cell9.ones 9) = true := by
  change rowCheck 651 875 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_9_10 : rowCheck cell9.lo cell9.hi 2 cell9.h0 = true := by
  change rowCheck 651 875 2 ⟨117, 159, 51, 51, 24, 5, 185⟩ = true
  exact rowCheck_of_vals hTS_m117_159_51_51_24_5 hTR_m117_159_51_51_24_5 hPK_m117_159_51_51_24_5 (by decide +kernel)

theorem window9_ok : windowCheck cell9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_9_4 row_9_4 row_9_4 row_9_4 row_9_4 row_9_4 row_9_6 row_9_7 row_9_8 row_9_9 row_9_10 row_9_10

private theorem proof9stage0 :
    skewCheck cell9.lo cell9.hi 25000 36 ⟨177, 241, 77, 77, 36, 36, 221⟩ = true := by
  change skewCheck 651 875 25000 36 ⟨177, 241, 77, 77, 36, 36, 221⟩ = true
  exact skewCheck_of_vals hTS_m177_241_77_77_36_36 hTR_m177_241_77_77_36_36 hPK_m177_241_77_77_36_36 hPK_m177_241_77_77_36_36 (by decide +kernel)

private theorem ready9 : ∀ s ∈ path9, ready cell9 s := by
  intro s hs
  simp only [path9, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨proof9stage0, by decide +kernel⟩

theorem schedule9_ok : feasible cell9 .plain 50000000000 :=
  ⟨path9,ready9,pay9⟩

theorem funding9 : Funding cell9 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell9.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell9.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell9.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell9.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell9.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell9.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell9.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell9.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell9.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell9.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell9.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell9.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell9.hi) h)


def cell10 : WindowCert :=
  { lo := 876, hi := 1180
    ones := ![
    ⟨213, 290, 93, 93, 44, 6, 190703⟩,
    ⟨213, 290, 93, 93, 44, 6, 190703⟩,
    ⟨213, 290, 93, 93, 44, 6, 190703⟩,
    ⟨213, 290, 93, 93, 44, 6, 190703⟩,
    ⟨213, 290, 93, 93, 44, 6, 190703⟩,
    ⟨213, 290, 93, 93, 44, 6, 190703⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨300, 408, 132, 132, 62, 9, 193855⟩,
    ⟨285, 387, 127, 127, 59, 2, 1470⟩]
    h0 := ⟨106, 144, 46, 46, 21, 5, 179⟩
    h1 := ⟨106, 144, 46, 46, 21, 5, 179⟩
    mI := 0
    skI := ⟨106, 278, 94, 94, 44, 6, 5⟩
    mT := 0
    skT := ⟨106, 278, 94, 94, 44, 6, 5⟩
    mU := 0
    skU := ⟨106, 278, 94, 94, 44, 6, 5⟩
  }

def path10 : List Stage := [
  ⟨⟨159, 216, 69, 69, 32, 30, 185⟩, 24, 10, false⟩,
  ⟨⟨148, 202, 64, 64, 32, 18, 208⟩, 32, 29, true⟩]

theorem cells10 : sizeOK cell10 ∧ cell10.ones 4 = cell10.ones 5 ∧ common (xPlan cell10) ∧
    cell10.h0.A ≤ 25000 := ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem pay10 : listOK cell10 .plain cell10.skI.A path10 ∧ checks (xPlan cell10) .plain ∧
    payTotal cell10 .plain path10 + 50000000000 ≤ middleCap := by
  refine ⟨?_,by decide +kernel, by decide +kernel⟩
  unfold path10
  refine ⟨by decide +kernel, ?_⟩; refine ⟨by decide +kernel, ?_⟩; rw [listOK]; decide +kernel


private theorem row_10_4 : rowCheck cell10.lo cell10.hi 1 (cell10.ones 4) = true := by
  change rowCheck 876 1180 1 ⟨213, 290, 93, 93, 44, 6, 190703⟩ = true
  exact rowCheck_of_vals hTS_m213_290_93_93_44_6 hTR_m213_290_93_93_44_6 hPK_m213_290_93_93_44_6 (by decide +kernel)

private theorem row_10_6 : rowCheck cell10.lo cell10.hi 1 (cell10.ones 6) = true := by
  change rowCheck 876 1180 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_10_7 : rowCheck cell10.lo cell10.hi 1 (cell10.ones 7) = true := by
  change rowCheck 876 1180 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_10_8 : rowCheck cell10.lo cell10.hi 1 (cell10.ones 8) = true := by
  change rowCheck 876 1180 1 ⟨300, 408, 132, 132, 62, 9, 193855⟩ = true
  exact rowCheck_of_vals hTS_m300_408_132_132_62_9 hTR_m300_408_132_132_62_9 hPK_m300_408_132_132_62_9 (by decide +kernel)

private theorem row_10_9 : rowCheck cell10.lo cell10.hi 1 (cell10.ones 9) = true := by
  change rowCheck 876 1180 1 ⟨285, 387, 127, 127, 59, 2, 1470⟩ = true
  exact rowCheck_of_vals hTS_m285_387_127_127_59_2 hTR_m285_387_127_127_59_2 hPK_m285_387_127_127_59_2 (by decide +kernel)

private theorem row_10_10 : rowCheck cell10.lo cell10.hi 2 cell10.h0 = true := by
  change rowCheck 876 1180 2 ⟨106, 144, 46, 46, 21, 5, 179⟩ = true
  exact rowCheck_of_vals hTS_m106_144_46_46_21_5 hTR_m106_144_46_46_21_5 hPK_m106_144_46_46_21_5 (by decide +kernel)

theorem window10_ok : windowCheck cell10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_10_4 row_10_4 row_10_4 row_10_4 row_10_4 row_10_4 row_10_6 row_10_7 row_10_8 row_10_9 row_10_10 row_10_10

private theorem proof10stage0 :
    skewCheck cell10.lo cell10.hi 25000 24 ⟨159, 216, 69, 69, 32, 30, 185⟩ = true := by
  change skewCheck 876 1180 25000 24 ⟨159, 216, 69, 69, 32, 30, 185⟩ = true
  exact skewCheck_of_vals hTS_m159_216_69_69_32_30 hTR_m159_216_69_69_32_30 hPK_m159_216_69_69_32_24 hPK_m159_216_69_69_32_30 (by decide +kernel)

private theorem proof10stage1 :
    skewCheck cell10.lo cell10.hi 25000 32 ⟨148, 202, 64, 64, 32, 18, 208⟩ = true := by
  change skewCheck 876 1180 25000 32 ⟨148, 202, 64, 64, 32, 18, 208⟩ = true
  exact skewCheck_of_vals hTS_m148_202_64_64_32_18 hTR_m148_202_64_64_32_18 hPK_m148_202_64_64_32_32 hPK_m148_202_64_64_32_18 (by decide +kernel)

private theorem ready10 : ∀ s ∈ path10, ready cell10 s := by
  intro s hs
  simp only [path10, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨proof10stage0, by decide +kernel⟩
  · exact ⟨proof10stage1, by decide +kernel⟩

theorem schedule10_ok : feasible cell10 .plain 50000000000 :=
  ⟨path10,ready10,pay10⟩

theorem funding10 : Funding cell10 where
  separated := by decide +kernel
  earlyPair := fun _ h => False.elim ((by decide +kernel : ¬1761 ≤ cell10.hi) h)
  lowPair := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell10.hi) h)
  latePair := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell10.hi) h)
  midPair := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell10.hi) h)
  upperPair := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  endPair := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell10.hi) h)
  lowTri := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell10.hi) h)
  lateTri := fun _ h => False.elim ((by decide +kernel : ¬2341 ≤ cell10.hi) h)
  midTri := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell10.hi) h)
  tallTri := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell10.hi) h)
  upperTri := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell10.hi) h)
  endTri := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell10.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell10.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell10.hi) h)


end Koala7039
