import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g9_4_10 : List AQInterval := [⟨13, 266, 4, 1288219, 1736838, 25629715608, 24720268008, 0⟩, ⟨8, 231, 3, 1736839, 2870611, 81065871413, 80468828803, 0⟩, ⟨8, 232, 3, 2870612, 2933352, 0, 0, 0⟩, ⟨8, 188, 0, 2933353, 4486000, 434600000000, 434513731900, 0⟩, ⟨8, 188, 0, 4486001, 4550000, 434600000000, 434513731900, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_4_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | 13 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | 13 => (458160, 75769820, 24953020, 14968583540)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_10 : checkProfileCanon true 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_10) (ySt := yStLit)
    (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_39.symm
      · exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_274_79_39.symm
      · exact groupStats_290_84_39.symm)
    (by decide +kernel)

private def ivs_g9_4_11 : List AQInterval := [⟨13, 266, 4, 1419290, 2637950, 0, 0, 0⟩, ⟨13, 266, 3, 2637951, 2649353, 152146812618, 151660321275, 0⟩, ⟨13, 236, 2, 2649354, 4486000, 366433479051, 365943658603, 0⟩, ⟨13, 236, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_4_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456320, 75236220, 24850520, 14813839540)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_11 : checkProfileCanon true 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_11) (ySt := yStLit)
    (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_84_39.symm)
    (by decide +kernel)

private def ivs_g9_4_12 : List AQInterval := [⟨13, 260, 4, 1550361, 2377081, 0, 0, 0⟩, ⟨13, 260, 3, 2377082, 2396439, 172650832453, 172170180583, 0⟩, ⟨13, 260, 3, 2396440, 4068065, 97987864153, 97297960969, 0⟩, ⟨13, 260, 3, 4068066, 4077143, 0, 0, 0⟩, ⟨13, 186, 0, 4077144, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_4_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454480, 74704460, 24748020, 14660160900)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_12 : checkProfileCanon true 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_12) (ySt := yStLit)
    (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_84_39.symm)
    (by decide +kernel)

private def ivs_g9_4_13 : List AQInterval := [⟨13, 263, 4, 1681432, 2129111, 0, 0, 0⟩, ⟨13, 249, 3, 2129112, 2145008, 217666865778, 217194976095, 0⟩, ⟨13, 251, 3, 2145009, 3295978, 200942391765, 200242270344, 0⟩, ⟨13, 251, 3, 3295979, 3355952, 0, 0, 0⟩, ⟨13, 216, 1, 3355953, 4486000, 664135660034, 663934778034, 0⟩, ⟨13, 216, 1, 4486001, 4550000, 664135660034, 663934778034, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_4_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (452640, 74174540, 24645520, 14507543940)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_13 : checkProfileCanon true 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_13) (ySt := yStLit)
    (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_84_39.symm)
    (by decide +kernel)

private def ivs_g9_4_14 : List AQInterval := [⟨0, 156, 2, 1812503, 1932080, 17119812043, 17043493954, 0⟩, ⟨0, 155, 2, 1932081, 2735426, 12151643998, 12043749729, 0⟩, ⟨0, 163, 2, 2735427, 3371607, 0, 0, 0⟩, ⟨0, 164, 2, 3371608, 3379103, 0, 0, 0⟩, ⟨0, 138, 1, 3379104, 4486000, 64626352521, 64566594246, 0⟩, ⟨0, 138, 1, 4486001, 4550000, 64626352521, 64566594246, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 0)
private def pTbl_g9_4_14 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_49_21, tailRank_49_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_14 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90915, 8624484, 2859318, 976981522)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_14 : checkProfileCanon true 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_14) (ySt := yStLit)
    (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_49_21.symm)
    (by
      intro i hi
      simp only [mask_g9_4_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_166_49_21.symm)
    (by decide +kernel)

private def ivs_g9_4_15 : List AQInterval := [⟨0, 157, 2, 1943574, 2879991, 5632080574, 5524833371, 0⟩, ⟨0, 157, 2, 2879992, 2926810, 0, 0, 0⟩, ⟨13, 260, 3, 2926811, 3253940, 94847037254, 93995543351, 0⟩, ⟨0, 141, 1, 3253941, 4486000, 75935916904, 75895391144, 0⟩, ⟨0, 141, 1, 4486001, 4550000, 75935916904, 75895391144, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 0) || (i == 13)
private def pTbl_g9_4_15 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_49_21, tailRank_49_21)
  | 13 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_15 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90277, 8518576, 2838759, 959400794)
  | 13 => (448960, 73120220, 24440520, 14205480340)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_15 : checkProfileCanon true 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_15) (ySt := yStLit)
    (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_15, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_49_21.symm
      · exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_15, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_165_49_21.symm
      · exact groupStats_285_84_39.symm)
    (by decide +kernel)

private def ivs_g9_4_16 : List AQInterval := [⟨8, 248, 3, 2074645, 3476692, 68493346160, 67898799196, 0⟩, ⟨8, 248, 3, 3476693, 3568302, 0, 0, 0⟩, ⟨8, 224, 2, 3568303, 4486000, 25947983978, 25555532613, 0⟩, ⟨8, 224, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_16 : checkProfileCanon true 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_16) (ySt := yStLit)
    (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_17 : List AQInterval := [⟨8, 252, 3, 2205716, 3787165, 47733820115, 47143393917, 0⟩, ⟨8, 252, 3, 3787166, 3815399, 0, 0, 0⟩, ⟨8, 208, 1, 3815400, 4486000, 247695710568, 247531638408, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 247695710568, 247531638408, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_17 : checkProfileCanon true 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_17) (ySt := yStLit)
    (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_18 : List AQInterval := [⟨8, 255, 3, 2336787, 3982628, 32499447742, 31912045567, 0⟩, ⟨8, 255, 3, 3982629, 4002633, 0, 0, 0⟩, ⟨8, 207, 1, 4002634, 4486000, 236111714616, 235951548936, 0⟩, ⟨8, 207, 1, 4486001, 4550000, 236111714616, 235951548936, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_18 : checkProfileCanon true 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_18) (ySt := yStLit)
    (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_19 : List AQInterval := [⟨8, 258, 3, 2467858, 4144817, 20395372100, 19810372585, 0⟩, ⟨8, 258, 3, 4144818, 4163044, 0, 0, 0⟩, ⟨8, 208, 1, 4163045, 4486000, 229551714616, 229392851096, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 229551714616, 229392851096, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_19 : checkProfileCanon true 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_19) (ySt := yStLit)
    (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_20 : List AQInterval := [⟨8, 261, 3, 2598929, 4274624, 11111795469, 10528638743, 0⟩, ⟨8, 261, 3, 4274625, 4303772, 0, 0, 0⟩, ⟨8, 208, 1, 4303773, 4486000, 220479716640, 220323457440, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 220479716640, 220323457440, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_20 : checkProfileCanon true 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_20) (ySt := yStLit)
    (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_21 : List AQInterval := [⟨8, 264, 3, 2730000, 4384570, 3031710850, 2450158021, 0⟩, ⟨8, 264, 3, 4384571, 4410099, 0, 0, 0⟩, ⟨8, 265, 3, 4410100, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4486000, 225503712592, 225344849072, 0⟩, ⟨8, 210, 1, 4486001, 4550000, 225503712592, 225344849072, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_21 : checkProfileCanon true 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_21) (ySt := yStLit)
    (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_22 : List AQInterval := [⟨8, 268, 3, 2861071, 4312357, 4777774879, 4195875456, 0⟩, ⟨8, 268, 3, 4312358, 4422951, 0, 0, 0⟩, ⟨8, 269, 3, 4422952, 4425425, 992569201, 408668527, 0⟩, ⟨8, 215, 1, 4425426, 4486000, 225870978847, 225578216907, 0⟩, ⟨8, 215, 1, 4486001, 4550000, 225870978847, 225578216907, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_22 : checkProfileCanon true 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_22) (ySt := yStLit)
    (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_23 : List AQInterval := [⟨8, 265, 3, 2992142, 4111437, 0, 0, 0⟩, ⟨8, 264, 3, 4111438, 4142971, 0, 0, 0⟩, ⟨8, 253, 2, 4142972, 4167294, 96769342366, 96489052823, 0⟩, ⟨8, 229, 2, 4167295, 4486000, 27927455544, 27705762804, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 27927455544, 27705762804, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_23 : checkProfileCanon true 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_23) (ySt := yStLit)
    (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_24 : List AQInterval := [⟨13, 275, 3, 3123213, 4486000, 0, 0, 0⟩, ⟨13, 284, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_4_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432400, 68466860, 23518020, 12897775780)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_24 : checkProfileCanon true 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_24) (ySt := yStLit)
    (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_84_39.symm)
    (by decide +kernel)

private def ivs_g9_4_25 : List AQInterval := [⟨2, 194, 2, 3254284, 4348945, 22065093459, 21880080189, 0⟩, ⟨2, 194, 2, 4348946, 4410861, 0, 0, 0⟩, ⟨2, 193, 2, 4410862, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_4_25 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_27, tailRank_62_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_25 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156240, 16786644, 6211758, 2129852004)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_25 : checkProfileCanon true 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_25) (ySt := yStLit)
    (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_27.symm)
    (by
      intro i hi
      simp only [mask_g9_4_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_185_62_27.symm)
    (by decide +kernel)

private def ivs_g9_4_26 : List AQInterval := [⟨2, 194, 2, 3385355, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_4_26 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_27, tailRank_62_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_26 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155232, 16600164, 6170556, 2095353204)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_26 : checkProfileCanon true 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_26) (ySt := yStLit)
    (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_27.symm)
    (by
      intro i hi
      simp only [mask_g9_4_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_184_62_27.symm)
    (by decide +kernel)

private def ivs_g9_4_27 : List AQInterval := [⟨2, 195, 2, 3516426, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_4_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_27, tailRank_62_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154224, 16414692, 6129354, 2061226356)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_27 : checkProfileCanon true 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_27) (ySt := yStLit)
    (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_27.symm)
    (by
      intro i hi
      simp only [mask_g9_4_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_183_62_27.symm)
    (by decide +kernel)

private def ivs_g9_4_28 : List AQInterval := [⟨2, 198, 2, 3647497, 4486000, 0, 0, 0⟩, ⟨2, 199, 2, 4486001, 4550000, 0, 0, 3604⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_4_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_27, tailRank_62_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153216, 16230228, 6088152, 2027469444)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_28 : checkProfileCanon true 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_28) (ySt := yStLit)
    (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_27.symm)
    (by
      intro i hi
      simp only [mask_g9_4_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_182_62_27.symm)
    (by decide +kernel)

private def ivs_g9_4_29 : List AQInterval := [⟨12, 280, 3, 3778568, 4486000, 0, 0, 0⟩, ⟨12, 287, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_4_29 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_43, tailRank_91_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_29 : Nat → Nat × Nat × Nat × Nat
  | 12 => (499114, 79843148, 29376798, 15091349966)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_29 : checkProfileCanon true 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_29) (ySt := yStLit)
    (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_43.symm)
    (by
      intro i hi
      simp only [mask_g9_4_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_91_43.symm)
    (by decide +kernel)

private def ivs_g9_4_30 : List AQInterval := [⟨12, 282, 3, 3909639, 4486000, 0, 0, 0⟩, ⟨12, 290, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_4_30 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_43, tailRank_91_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_30 : Nat → Nat × Nat × Nat × Nat
  | 12 => (496958, 79248092, 29246536, 14927114510)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_30 : checkProfileCanon true 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_30) (ySt := yStLit)
    (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_43.symm)
    (by
      intro i hi
      simp only [mask_g9_4_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_91_43.symm)
    (by decide +kernel)

private def ivs_g9_4_31 : List AQInterval := [⟨12, 286, 3, 4040710, 4486000, 0, 0, 0⟩, ⟨12, 292, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_4_31 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_43, tailRank_91_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_31 : Nat → Nat × Nat × Nat × Nat
  | 12 => (494802, 78655192, 29116274, 14764067010)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_31 : checkProfileCanon true 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_31) (ySt := yStLit)
    (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_43.symm)
    (by
      intro i hi
      simp only [mask_g9_4_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_91_43.symm)
    (by decide +kernel)

private def ivs_g9_4_32 : List AQInterval := [⟨12, 292, 3, 4171781, 4486000, 0, 0, 0⟩, ⟨12, 297, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_4_32 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_43, tailRank_91_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_32 : Nat → Nat × Nat × Nat × Nat
  | 12 => (492646, 78064448, 28986012, 14602203154)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_32 : checkProfileCanon true 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_32) (ySt := yStLit)
    (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_43.symm)
    (by
      intro i hi
      simp only [mask_g9_4_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_91_43.symm)
    (by decide +kernel)

private def ivs_g9_4_5 : List AQInterval := [⟨8, 238, 4, 632864, 2199811, 20097358500, 19318767795, 0⟩, ⟨8, 238, 4, 2199812, 2209628, 0, 0, 0⟩, ⟨8, 185, 0, 2209629, 4486000, 437880000000, 437793080820, 0⟩, ⟨8, 185, 0, 4486001, 4550000, 437880000000, 437793080820, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394420, 62587320, 20258920, 11886315740)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_5 : checkProfileCanon true 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_5) (ySt := yStLit)
    (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_6 : List AQInterval := [⟨8, 241, 4, 763935, 2327160, 4445520495, 3670036679, 0⟩, ⟨8, 241, 4, 2327161, 2336762, 0, 0, 0⟩, ⟨8, 186, 0, 2336763, 4486000, 437880000000, 437793080820, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 437880000000, 437793080820, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_6 : checkProfileCanon true 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_6) (ySt := yStLit)
    (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_7 : List AQInterval := [⟨8, 246, 4, 895006, 2378019, 2945534681, 2170348613, 0⟩, ⟨8, 246, 4, 2378020, 2398925, 0, 0, 0⟩, ⟨8, 192, 0, 2398926, 4486000, 457560000000, 457469174340, 0⟩, ⟨8, 192, 0, 4486001, 4550000, 457560000000, 457469174340, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_7 : checkProfileCanon true 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_7) (ySt := yStLit)
    (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_8 : List AQInterval := [⟨8, 245, 4, 1026077, 2245674, 0, 0, 0⟩, ⟨8, 244, 4, 2245675, 2246367, 0, 0, 0⟩, ⟨8, 245, 3, 2246368, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4486000, 145663810096, 145247595140, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_8 : checkProfileCanon true 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_8) (ySt := yStLit)
    (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_9 : List AQInterval := [⟨8, 239, 4, 1157148, 1930058, 0, 0, 0⟩, ⟨8, 239, 3, 1930059, 1951652, 82063004556, 81651523584, 0⟩, ⟨8, 241, 3, 1951653, 3649406, 48249733782, 47659205175, 0⟩, ⟨8, 241, 3, 3649407, 3658645, 0, 0, 0⟩, ⟨8, 174, 0, 3658646, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_4_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_39, tailRank_79_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_9 : checkProfileCanon true 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_9) (ySt := yStLit)
    (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_39.symm)
    (by
      intro i hi
      simp only [mask_g9_4_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_79_39.symm)
    (by decide +kernel)

private def ivs_g9_4_33 : List AQInterval := [⟨11, 299, 3, 4302852, 4550000, 0, 0, 0⟩]
private def mask_g9_4_33 (i : Nat) : Bool := (i == 11)
private def pTbl_g9_4_33 : Nat → BTree Nat × BTree Nat
  | 11 => (baseRank_98_45, tailRank_98_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_4_33 : Nat → Nat × Nat × Nat × Nat
  | 11 => (553932, 88108515, 34948983, 16425654723)
  | _ => (0, 0, 0, 0)
theorem standard_H10_g9_4_33 : checkProfileCanon true 33 9 4 ivs_g9_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4_33) (ySt := yStLit)
    (pSt := pSt_g9_4_33) (mask := mask_g9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_4_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_45.symm)
    (by
      intro i hi
      simp only [mask_g9_4_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_98_45.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g9_4_5, standard_H10_g9_4_5⟩
  | 6 => exact ⟨ivs_g9_4_6, standard_H10_g9_4_6⟩
  | 7 => exact ⟨ivs_g9_4_7, standard_H10_g9_4_7⟩
  | 8 => exact ⟨ivs_g9_4_8, standard_H10_g9_4_8⟩
  | 9 => exact ⟨ivs_g9_4_9, standard_H10_g9_4_9⟩
  | 10 => exact ⟨ivs_g9_4_10, standard_H10_g9_4_10⟩
  | 11 => exact ⟨ivs_g9_4_11, standard_H10_g9_4_11⟩
  | 12 => exact ⟨ivs_g9_4_12, standard_H10_g9_4_12⟩
  | 13 => exact ⟨ivs_g9_4_13, standard_H10_g9_4_13⟩
  | 14 => exact ⟨ivs_g9_4_14, standard_H10_g9_4_14⟩
  | 15 => exact ⟨ivs_g9_4_15, standard_H10_g9_4_15⟩
  | 16 => exact ⟨ivs_g9_4_16, standard_H10_g9_4_16⟩
  | 17 => exact ⟨ivs_g9_4_17, standard_H10_g9_4_17⟩
  | 18 => exact ⟨ivs_g9_4_18, standard_H10_g9_4_18⟩
  | 19 => exact ⟨ivs_g9_4_19, standard_H10_g9_4_19⟩
  | 20 => exact ⟨ivs_g9_4_20, standard_H10_g9_4_20⟩
  | 21 => exact ⟨ivs_g9_4_21, standard_H10_g9_4_21⟩
  | 22 => exact ⟨ivs_g9_4_22, standard_H10_g9_4_22⟩
  | 23 => exact ⟨ivs_g9_4_23, standard_H10_g9_4_23⟩
  | 24 => exact ⟨ivs_g9_4_24, standard_H10_g9_4_24⟩
  | 25 => exact ⟨ivs_g9_4_25, standard_H10_g9_4_25⟩
  | 26 => exact ⟨ivs_g9_4_26, standard_H10_g9_4_26⟩
  | 27 => exact ⟨ivs_g9_4_27, standard_H10_g9_4_27⟩
  | 28 => exact ⟨ivs_g9_4_28, standard_H10_g9_4_28⟩
  | 29 => exact ⟨ivs_g9_4_29, standard_H10_g9_4_29⟩
  | 30 => exact ⟨ivs_g9_4_30, standard_H10_g9_4_30⟩
  | 31 => exact ⟨ivs_g9_4_31, standard_H10_g9_4_31⟩
  | 32 => exact ⟨ivs_g9_4_32, standard_H10_g9_4_32⟩
  | 33 => exact ⟨ivs_g9_4_33, standard_H10_g9_4_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
