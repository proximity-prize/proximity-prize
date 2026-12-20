import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g13_3_0 := baseRank_87_44
private abbrev pT_g13_3_0 := tailRank_87_44
private theorem hpT_g13_3_0 : buildWUTables 87 44 = (pB_g13_3_0, pT_g13_3_0) := rank_eq_87_44
private abbrev pB_g13_3_1 := baseRank_58_28
private abbrev pT_g13_3_1 := tailRank_58_28
private theorem hpT_g13_3_1 : buildWUTables 58 28 = (pB_g13_3_1, pT_g13_3_1) := rank_eq_58_28
private abbrev pB_g13_3_2 := baseRank_80_40
private abbrev pT_g13_3_2 := tailRank_80_40
private theorem hpT_g13_3_2 : buildWUTables 80 40 = (pB_g13_3_2, pT_g13_3_2) := rank_eq_80_40
private abbrev pB_g13_3_9 := baseRank_58_29
private abbrev pT_g13_3_9 := tailRank_58_29
private theorem hpT_g13_3_9 : buildWUTables 58 29 = (pB_g13_3_9, pT_g13_3_9) := rank_eq_58_29
private abbrev pB_g13_3_11 := baseRank_75_40
private abbrev pT_g13_3_11 := tailRank_75_40
private theorem hpT_g13_3_11 : buildWUTables 75 40 = (pB_g13_3_11, pT_g13_3_11) := rank_eq_75_40
private abbrev pB_g13_3_14 := baseRank_66_33
private abbrev pT_g13_3_14 := tailRank_66_33
private theorem hpT_g13_3_14 : buildWUTables 66 33 = (pB_g13_3_14, pT_g13_3_14) := rank_eq_66_33
private abbrev pB_g13_3_15 := baseRank_53_27
private abbrev pT_g13_3_15 := tailRank_53_27
private theorem hpT_g13_3_15 : buildWUTables 53 27 = (pB_g13_3_15, pT_g13_3_15) := rank_eq_53_27
private def pTbl_g13_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_3_0, pT_g13_3_0)
  | 1 => (pB_g13_3_1, pT_g13_3_1)
  | 2 => (pB_g13_3_2, pT_g13_3_2)
  | 9 => (pB_g13_3_9, pT_g13_3_9)
  | 11 => (pB_g13_3_11, pT_g13_3_11)
  | 14 => (pB_g13_3_14, pT_g13_3_14)
  | 15 => (pB_g13_3_15, pT_g13_3_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_3_10_0 : statsWU 295 87 44 = (499950, 84289920, 28260540, 16949462970) := groupStats_295_87_44
private def ivs_g13_3_10 : List AQInterval := [⟨0, 261, 3, 1277207, 3135668, 1836659415, 1038805430, 0⟩, ⟨0, 259, 2, 3135669, 5962558, 121864705644, 121229533286, 0⟩, ⟨0, 267, 2, 5962559, 6560000, 0, 0, 0⟩]
private def mask_g13_3_10 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499950, 84289920, 28260540, 16949462970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_10 : checkProfileCanon true 10 13 3 ivs_g13_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_10) (mask := mask_g13_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_10_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_11_0 : statsWU 294 87 44 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_44
private def ivs_g13_3_11 : List AQInterval := [⟨0, 265, 3, 1408278, 3117632, 0, 0, 0⟩, ⟨0, 257, 2, 3117633, 5799864, 112081587529, 111483977164, 0⟩, ⟨0, 265, 2, 5799865, 6560000, 0, 0, 0⟩]
private def mask_g13_3_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497970, 83705820, 28146030, 16777153470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_11 : checkProfileCanon true 11 13 3 ivs_g13_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_11) (mask := mask_g13_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_12_0 : statsWU 293 87 44 = (495990, 83123700, 28031520, 16606010190) := groupStats_293_87_44
private def ivs_g13_3_12 : List AQInterval := [⟨0, 261, 3, 1539349, 2898629, 0, 0, 0⟩, ⟨0, 252, 2, 2898630, 5119669, 176290804159, 175155274835, 0⟩, ⟨0, 263, 2, 5119670, 6560000, 0, 0, 0⟩]
private def mask_g13_3_12 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495990, 83123700, 28031520, 16606010190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_12 : checkProfileCanon true 12 13 3 ivs_g13_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_12) (mask := mask_g13_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_12_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_13_0 : statsWU 292 87 44 = (494010, 82543560, 27917010, 16436029170) := groupStats_292_87_44
private theorem hst_g13_3_13_11 : statsWU 271 75 40 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_40
private def ivs_g13_3_13 : List AQInterval := [⟨0, 259, 3, 1670420, 2521454, 0, 0, 0⟩, ⟨11, 238, 2, 2521455, 4961883, 40391742846, 39738567445, 0⟩, ⟨11, 259, 2, 4961884, 6560000, 0, 0, 0⟩]
private def mask_g13_3_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494010, 82543560, 27917010, 16436029170)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_13 : checkProfileCanon true 13 13 3 ivs_g13_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_13) (mask := mask_g13_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_13_0.symm | inr hi => subst hi; exact hst_g13_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_14_0 : statsWU 291 87 44 = (492030, 81965400, 27802500, 16267206450) := groupStats_291_87_44
private theorem hst_g13_3_14_11 : statsWU 270 75 40 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_40
private def ivs_g13_3_14 : List AQInterval := [⟨0, 261, 3, 1801491, 2358869, 0, 0, 0⟩, ⟨11, 235, 2, 2358870, 4511557, 58573028838, 57829171789, 0⟩, ⟨11, 259, 2, 4511558, 6560000, 0, 0, 0⟩]
private def mask_g13_3_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492030, 81965400, 27802500, 16267206450)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_14 : checkProfileCanon true 14 13 3 ivs_g13_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_14) (mask := mask_g13_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_14_0.symm | inr hi => subst hi; exact hst_g13_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_15_0 : statsWU 290 87 44 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_44
private theorem hst_g13_3_15_11 : statsWU 269 75 40 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_40
private def ivs_g13_3_15 : List AQInterval := [⟨0, 263, 3, 1932562, 2313806, 0, 0, 0⟩, ⟨11, 233, 2, 2313807, 4208045, 66632846341, 65569531203, 0⟩, ⟨11, 260, 2, 4208046, 6560000, 0, 0, 0⟩]
private def mask_g13_3_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490050, 81389220, 27687990, 16099538070)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_15 : checkProfileCanon true 15 13 3 ivs_g13_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_15) (mask := mask_g13_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_15_0.symm | inr hi => subst hi; exact hst_g13_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_16_14 : statsWU 258 66 33 = (261256, 37901483, 11230472, 6635593459) := groupStats_258_66_33
private def ivs_g13_3_16 : List AQInterval := [⟨14, 233, 2, 2063633, 5468496, 12878200575, 12544576103, 0⟩, ⟨14, 208, 1, 5468497, 6560000, 0, 0, 0⟩]
private def mask_g13_3_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261256, 37901483, 11230472, 6635593459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_16 : checkProfileCanon true 16 13 3 ivs_g13_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_16) (mask := mask_g13_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_17_14 : statsWU 257 66 33 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_33
private def ivs_g13_3_17 : List AQInterval := [⟨14, 234, 2, 2194704, 5575335, 1210673778, 905928108, 0⟩, ⟨14, 209, 1, 5575336, 6560000, 0, 0, 0⟩]
private def mask_g13_3_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260100, 37603235, 11179795, 6558645475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_17 : checkProfileCanon true 17 13 3 ivs_g13_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_17) (mask := mask_g13_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_18_14 : statsWU 256 66 33 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_33
private def ivs_g13_3_18 : List AQInterval := [⟨14, 237, 2, 2325775, 5653995, 0, 0, 0⟩, ⟨14, 209, 1, 5653996, 6560000, 0, 0, 0⟩]
private def mask_g13_3_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258944, 37306143, 11129118, 6482292831)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_18 : checkProfileCanon true 18 13 3 ivs_g13_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_18) (mask := mask_g13_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_19_11 : statsWU 265 75 40 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_40
private def ivs_g13_3_19 : List AQInterval := [⟨11, 240, 2, 2456846, 4507214, 58370582858, 57483273953, 0⟩, ⟨11, 211, 1, 4507215, 6560000, 131760845338, 131591097219, 0⟩]
private def mask_g13_3_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_19 : checkProfileCanon true 19 13 3 ivs_g13_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_19) (mask := mask_g13_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_20_11 : statsWU 264 75 40 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_40
private def ivs_g13_3_20 : List AQInterval := [⟨11, 242, 2, 2587917, 4775954, 43859289681, 43103988301, 0⟩, ⟨11, 212, 1, 4775955, 6560000, 101441795008, 101302957327, 0⟩]
private def mask_g13_3_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_20 : checkProfileCanon true 20 13 3 ivs_g13_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_20) (mask := mask_g13_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_21_11 : statsWU 263 75 40 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_40
private def ivs_g13_3_21 : List AQInterval := [⟨11, 245, 2, 2718988, 4986015, 36798979465, 36124727655, 0⟩, ⟨11, 213, 1, 4986016, 6560000, 84654455760, 84521059386, 0⟩]
private def mask_g13_3_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_21 : checkProfileCanon true 21 13 3 ivs_g13_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_21) (mask := mask_g13_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_22_11 : statsWU 262 75 40 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_40
private def ivs_g13_3_22 : List AQInterval := [⟨11, 247, 2, 2850059, 5162721, 27514627225, 26935638462, 0⟩, ⟨11, 214, 1, 5162722, 6560000, 72073989957, 71942927187, 0⟩]
private def mask_g13_3_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_22 : checkProfileCanon true 22 13 3 ivs_g13_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_22) (mask := mask_g13_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_23_11 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_40
private def ivs_g13_3_23 : List AQInterval := [⟨11, 249, 2, 2981130, 5316730, 19484409129, 18979765969, 0⟩, ⟨11, 215, 1, 5316731, 6560000, 62633043751, 62502150090, 0⟩]
private def mask_g13_3_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_23 : checkProfileCanon true 23 13 3 ivs_g13_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_23) (mask := mask_g13_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_24_11 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_40
private def ivs_g13_3_24 : List AQInterval := [⟨11, 251, 2, 3112201, 5454211, 12313781790, 11868987463, 0⟩, ⟨11, 216, 1, 5454212, 6560000, 55509074639, 55376925926, 0⟩]
private def mask_g13_3_24 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_24 : checkProfileCanon true 24 13 3 ivs_g13_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_24) (mask := mask_g13_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_25_2 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_40
private def ivs_g13_3_25 : List AQInterval := [⟨2, 258, 2, 3243272, 4995341, 115757297964, 114462220669, 0⟩, ⟨2, 271, 2, 4995342, 6560000, 0, 0, 0⟩]
private def mask_g13_3_25 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_25 : checkProfileCanon true 25 13 3 ivs_g13_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_25) (mask := mask_g13_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_25_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_26_2 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g13_3_26 : List AQInterval := [⟨2, 261, 2, 3374343, 5362799, 86240536596, 85138145479, 0⟩, ⟨2, 272, 2, 5362800, 6560000, 0, 0, 0⟩]
private def mask_g13_3_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_26 : checkProfileCanon true 26 13 3 ivs_g13_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_26) (mask := mask_g13_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_27_2 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g13_3_27 : List AQInterval := [⟨2, 264, 2, 3505414, 5610927, 69635384257, 68983667622, 0⟩, ⟨2, 273, 2, 5610928, 6560000, 0, 0, 0⟩]
private def mask_g13_3_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_27 : checkProfileCanon true 27 13 3 ivs_g13_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_27) (mask := mask_g13_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_28_2 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g13_3_28 : List AQInterval := [⟨2, 267, 2, 3636485, 5799308, 59222916951, 58489687657, 0⟩, ⟨2, 274, 2, 5799309, 6560000, 0, 0, 0⟩]
private def mask_g13_3_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_28 : checkProfileCanon true 28 13 3 ivs_g13_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_28) (mask := mask_g13_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_29_2 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private def ivs_g13_3_29 : List AQInterval := [⟨2, 269, 2, 3767556, 5971397, 42814449150, 42193079485, 0⟩, ⟨2, 275, 2, 5971398, 6560000, 0, 0, 0⟩]
private def mask_g13_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_29 : checkProfileCanon true 29 13 3 ivs_g13_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_29) (mask := mask_g13_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_30_2 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private def ivs_g13_3_30 : List AQInterval := [⟨2, 270, 2, 3898627, 6124535, 20863550756, 20352212335, 0⟩, ⟨2, 276, 2, 6124536, 6560000, 0, 0, 0⟩]
private def mask_g13_3_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_30 : checkProfileCanon true 30 13 3 ivs_g13_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_30) (mask := mask_g13_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_31_2 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_40
private def ivs_g13_3_31 : List AQInterval := [⟨2, 272, 2, 4029698, 6255983, 8767743702, 8242151279, 0⟩, ⟨2, 277, 2, 6255984, 6560000, 0, 0, 0⟩]
private def mask_g13_3_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_31 : checkProfileCanon true 31 13 3 ivs_g13_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_31) (mask := mask_g13_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_32_2 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_40
private def ivs_g13_3_32 : List AQInterval := [⟨2, 275, 2, 4160769, 6360389, 5868078541, 5403267382, 0⟩, ⟨2, 279, 2, 6360390, 6560000, 0, 0, 0⟩]
private def mask_g13_3_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_32 : checkProfileCanon true 32 13 3 ivs_g13_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_32) (mask := mask_g13_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_33_2 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_40
private def ivs_g13_3_33 : List AQInterval := [⟨2, 277, 2, 4291840, 6412820, 0, 0, 0⟩, ⟨2, 282, 2, 6412821, 6560000, 0, 0, 0⟩]
private def mask_g13_3_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_33 : checkProfileCanon true 33 13 3 ivs_g13_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_33) (mask := mask_g13_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_34_2 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_40
private def ivs_g13_3_34 : List AQInterval := [⟨2, 280, 2, 4422911, 6390658, 0, 0, 0⟩, ⟨2, 233, 1, 6390659, 6560000, 202058523326, 201605243177, 0⟩]
private def mask_g13_3_34 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_34 : checkProfileCanon true 34 13 3 ivs_g13_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_34) (mask := mask_g13_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_34_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_35_0 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_44
private def ivs_g13_3_35 : List AQInterval := [⟨0, 277, 2, 4553982, 6560000, 0, 0, 0⟩]
private def mask_g13_3_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_35 : checkProfileCanon true 35 13 3 ivs_g13_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_35) (mask := mask_g13_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_36_0 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_44
private def ivs_g13_3_36 : List AQInterval := [⟨0, 278, 2, 4685053, 6560000, 0, 0, 0⟩]
private def mask_g13_3_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_36 : checkProfileCanon true 36 13 3 ivs_g13_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_36) (mask := mask_g13_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_37_0 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_44
private def ivs_g13_3_37 : List AQInterval := [⟨0, 279, 2, 4816124, 6560000, 0, 0, 0⟩]
private def mask_g13_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_37 : checkProfileCanon true 37 13 3 ivs_g13_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_37) (mask := mask_g13_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_38_0 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_44
private def ivs_g13_3_38 : List AQInterval := [⟨0, 280, 2, 4947195, 6560000, 0, 0, 0⟩]
private def mask_g13_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_38 : checkProfileCanon true 38 13 3 ivs_g13_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_38) (mask := mask_g13_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_39_0 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_44
private def ivs_g13_3_39 : List AQInterval := [⟨0, 282, 2, 5078266, 6560000, 0, 0, 0⟩]
private def mask_g13_3_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_39 : checkProfileCanon true 39 13 3 ivs_g13_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_39) (mask := mask_g13_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_40_0 : statsWU 265 87 44 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_44
private def ivs_g13_3_40 : List AQInterval := [⟨0, 285, 2, 5209337, 6560000, 0, 0, 0⟩]
private def mask_g13_3_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_40 : checkProfileCanon true 40 13 3 ivs_g13_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_40) (mask := mask_g13_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_41_0 : statsWU 264 87 44 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_44
private theorem hst_g13_3_41_1 : statsWU 169 58 28 = (126759, 12481716, 4743327, 1448519144) := groupStats_169_58_28
private def ivs_g13_3_41 : List AQInterval := [⟨0, 286, 2, 5340408, 6122054, 0, 0, 0⟩, ⟨1, 176, 1, 6122055, 6560000, 0, 0, 0⟩]
private def mask_g13_3_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | 1 => (126759, 12481716, 4743327, 1448519144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_41 : checkProfileCanon true 41 13 3 ivs_g13_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_41) (mask := mask_g13_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_1.symm)
    (by intro i hi; unfold mask_g13_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_41_0.symm | inr hi => subst hi; exact hst_g13_3_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_3_42_0 : statsWU 263 87 44 = (436590, 66580800, 24596220, 11994362490) := groupStats_263_87_44
private theorem hst_g13_3_42_1 : statsWU 168 58 28 = (125860, 12329785, 4708730, 1422842805) := groupStats_168_58_28
private def ivs_g13_3_42 : List AQInterval := [⟨0, 288, 2, 5471479, 5931460, 0, 0, 0⟩, ⟨1, 178, 1, 5931461, 6560000, 7030075698, 6953019251, 0⟩]
private def mask_g13_3_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436590, 66580800, 24596220, 11994362490)
  | 1 => (125860, 12329785, 4708730, 1422842805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_42 : checkProfileCanon true 42 13 3 ivs_g13_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_42) (mask := mask_g13_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_1.symm)
    (by intro i hi; unfold mask_g13_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_42_0.symm | inr hi => subst hi; exact hst_g13_3_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_3_43_15 : statsWU 148 53 27 = (92610, 8032626, 3161592, 818327412) := groupStats_148_53_27
private def ivs_g13_3_43 : List AQInterval := [⟨15, 172, 1, 5602550, 6560000, 4453870554, 4386308458, 0⟩]
private def mask_g13_3_43 (i : Nat) : Bool := (i == 15)
private def pSt_g13_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (92610, 8032626, 3161592, 818327412)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_43 : checkProfileCanon true 43 13 3 ivs_g13_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_43) (mask := mask_g13_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_15.symm)
    (by intro i hi; unfold mask_g13_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_43_15.symm)
    (by decide +kernel)

private theorem hst_g13_3_44_15 : statsWU 147 53 27 = (91854, 7920738, 3135006, 801767988) := groupStats_147_53_27
private def ivs_g13_3_44 : List AQInterval := [⟨15, 172, 1, 5733621, 6560000, 0, 0, 0⟩]
private def mask_g13_3_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91854, 7920738, 3135006, 801767988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_44 : checkProfileCanon true 44 13 3 ivs_g13_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_44) (mask := mask_g13_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_15.symm)
    (by intro i hi; unfold mask_g13_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_3_45_15 : statsWU 146 53 27 = (91098, 7809606, 3108420, 785431584) := groupStats_146_53_27
private def ivs_g13_3_45 : List AQInterval := [⟨15, 173, 1, 5864692, 6560000, 0, 0, 0⟩]
private def mask_g13_3_45 (i : Nat) : Bool := (i == 15)
private def pSt_g13_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91098, 7809606, 3108420, 785431584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_45 : checkProfileCanon true 45 13 3 ivs_g13_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_45) (mask := mask_g13_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_15.symm)
    (by intro i hi; unfold mask_g13_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_3_46_9 : statsWU 145 58 29 = (105300, 9093675, 3919785, 913284675) := groupStats_145_58_29
private def ivs_g13_3_46 : List AQInterval := [⟨9, 174, 1, 5995763, 6560000, 0, 0, 0⟩]
private def mask_g13_3_46 (i : Nat) : Bool := (i == 9)
private def pSt_g13_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (105300, 9093675, 3919785, 913284675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_46 : checkProfileCanon true 46 13 3 ivs_g13_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_46) (mask := mask_g13_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_9.symm)
    (by intro i hi; unfold mask_g13_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_46_9.symm)
    (by decide +kernel)

theorem groupHi_13_3_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => exact ⟨ivs_g13_3_10, hpr_g13_3_10⟩
  | 11 => exact ⟨ivs_g13_3_11, hpr_g13_3_11⟩
  | 12 => exact ⟨ivs_g13_3_12, hpr_g13_3_12⟩
  | 13 => exact ⟨ivs_g13_3_13, hpr_g13_3_13⟩
  | 14 => exact ⟨ivs_g13_3_14, hpr_g13_3_14⟩
  | 15 => exact ⟨ivs_g13_3_15, hpr_g13_3_15⟩
  | 16 => exact ⟨ivs_g13_3_16, hpr_g13_3_16⟩
  | 17 => exact ⟨ivs_g13_3_17, hpr_g13_3_17⟩
  | 18 => exact ⟨ivs_g13_3_18, hpr_g13_3_18⟩
  | 19 => exact ⟨ivs_g13_3_19, hpr_g13_3_19⟩
  | 20 => exact ⟨ivs_g13_3_20, hpr_g13_3_20⟩
  | 21 => exact ⟨ivs_g13_3_21, hpr_g13_3_21⟩
  | 22 => exact ⟨ivs_g13_3_22, hpr_g13_3_22⟩
  | 23 => exact ⟨ivs_g13_3_23, hpr_g13_3_23⟩
  | 24 => exact ⟨ivs_g13_3_24, hpr_g13_3_24⟩
  | 25 => exact ⟨ivs_g13_3_25, hpr_g13_3_25⟩
  | 26 => exact ⟨ivs_g13_3_26, hpr_g13_3_26⟩
  | 27 => exact ⟨ivs_g13_3_27, hpr_g13_3_27⟩
  | 28 => exact ⟨ivs_g13_3_28, hpr_g13_3_28⟩
  | 29 => exact ⟨ivs_g13_3_29, hpr_g13_3_29⟩
  | 30 => exact ⟨ivs_g13_3_30, hpr_g13_3_30⟩
  | 31 => exact ⟨ivs_g13_3_31, hpr_g13_3_31⟩
  | 32 => exact ⟨ivs_g13_3_32, hpr_g13_3_32⟩
  | 33 => exact ⟨ivs_g13_3_33, hpr_g13_3_33⟩
  | 34 => exact ⟨ivs_g13_3_34, hpr_g13_3_34⟩
  | 35 => exact ⟨ivs_g13_3_35, hpr_g13_3_35⟩
  | 36 => exact ⟨ivs_g13_3_36, hpr_g13_3_36⟩
  | 37 => exact ⟨ivs_g13_3_37, hpr_g13_3_37⟩
  | 38 => exact ⟨ivs_g13_3_38, hpr_g13_3_38⟩
  | 39 => exact ⟨ivs_g13_3_39, hpr_g13_3_39⟩
  | 40 => exact ⟨ivs_g13_3_40, hpr_g13_3_40⟩
  | 41 => exact ⟨ivs_g13_3_41, hpr_g13_3_41⟩
  | 42 => exact ⟨ivs_g13_3_42, hpr_g13_3_42⟩
  | 43 => exact ⟨ivs_g13_3_43, hpr_g13_3_43⟩
  | 44 => exact ⟨ivs_g13_3_44, hpr_g13_3_44⟩
  | 45 => exact ⟨ivs_g13_3_45, hpr_g13_3_45⟩
  | 46 => exact ⟨ivs_g13_3_46, hpr_g13_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
