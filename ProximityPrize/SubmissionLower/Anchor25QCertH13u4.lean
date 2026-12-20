import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g13_4_0 := baseRank_87_43
private abbrev pT_g13_4_0 := tailRank_87_43
private theorem hpT_g13_4_0 : buildWUTables 87 43 = (pB_g13_4_0, pT_g13_4_0) := rank_eq_87_43
private abbrev pB_g13_4_1 := baseRank_58_27
private abbrev pT_g13_4_1 := tailRank_58_27
private theorem hpT_g13_4_1 : buildWUTables 58 27 = (pB_g13_4_1, pT_g13_4_1) := rank_eq_58_27
private abbrev pB_g13_4_2 := baseRank_80_39
private abbrev pT_g13_4_2 := tailRank_80_39
private theorem hpT_g13_4_2 : buildWUTables 80 39 = (pB_g13_4_2, pT_g13_4_2) := rank_eq_80_39
private abbrev pB_g13_4_9 := baseRank_58_28
private abbrev pT_g13_4_9 := tailRank_58_28
private theorem hpT_g13_4_9 : buildWUTables 58 28 = (pB_g13_4_9, pT_g13_4_9) := rank_eq_58_28
private abbrev pB_g13_4_11 := baseRank_75_39
private abbrev pT_g13_4_11 := tailRank_75_39
private theorem hpT_g13_4_11 : buildWUTables 75 39 = (pB_g13_4_11, pT_g13_4_11) := rank_eq_75_39
private abbrev pB_g13_4_14 := baseRank_66_32
private abbrev pT_g13_4_14 := tailRank_66_32
private theorem hpT_g13_4_14 : buildWUTables 66 32 = (pB_g13_4_14, pT_g13_4_14) := rank_eq_66_32
private abbrev pB_g13_4_15 := baseRank_53_26
private abbrev pT_g13_4_15 := tailRank_53_26
private theorem hpT_g13_4_15 : buildWUTables 53 26 = (pB_g13_4_15, pT_g13_4_15) := rank_eq_53_26
private def pTbl_g13_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_4_0, pT_g13_4_0)
  | 1 => (pB_g13_4_1, pT_g13_4_1)
  | 2 => (pB_g13_4_2, pT_g13_4_2)
  | 9 => (pB_g13_4_9, pT_g13_4_9)
  | 11 => (pB_g13_4_11, pT_g13_4_11)
  | 14 => (pB_g13_4_14, pT_g13_4_14)
  | 15 => (pB_g13_4_15, pT_g13_4_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_4_9_0 : statsWU 296 87 43 = (501930, 84876000, 28375050, 17122942650) := groupStats_296_87_43
private def ivs_g13_4_9 : List AQInterval := [⟨0, 258, 3, 1146136, 3024367, 18616513772, 17716828767, 0⟩, ⟨0, 257, 2, 3024368, 5874120, 117210381379, 116634720494, 0⟩, ⟨0, 266, 2, 5874121, 6560000, 0, 0, 0⟩]
private def mask_g13_4_9 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501930, 84876000, 28375050, 17122942650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_9 : checkProfileCanon true 9 13 4 ivs_g13_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_9) (mask := mask_g13_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_9_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_10_0 : statsWU 295 87 43 = (499950, 84289920, 28260540, 16949462970) := groupStats_295_87_43
private def ivs_g13_4_10 : List AQInterval := [⟨0, 261, 3, 1277207, 3135668, 1836659415, 1038805430, 0⟩, ⟨0, 259, 2, 3135669, 5962558, 121864705644, 121229533286, 0⟩, ⟨0, 267, 2, 5962559, 6560000, 0, 0, 0⟩]
private def mask_g13_4_10 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499950, 84289920, 28260540, 16949462970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_10 : checkProfileCanon true 10 13 4 ivs_g13_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_10) (mask := mask_g13_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_10_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_11_0 : statsWU 294 87 43 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_43
private def ivs_g13_4_11 : List AQInterval := [⟨0, 265, 3, 1408278, 3117632, 0, 0, 0⟩, ⟨0, 257, 2, 3117633, 5799864, 112081587529, 111483977164, 0⟩, ⟨0, 265, 2, 5799865, 6560000, 0, 0, 0⟩]
private def mask_g13_4_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497970, 83705820, 28146030, 16777153470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_11 : checkProfileCanon true 11 13 4 ivs_g13_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_11) (mask := mask_g13_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_12_0 : statsWU 293 87 43 = (495990, 83123700, 28031520, 16606010190) := groupStats_293_87_43
private def ivs_g13_4_12 : List AQInterval := [⟨0, 261, 3, 1539349, 2898629, 0, 0, 0⟩, ⟨0, 252, 2, 2898630, 5119669, 176290804159, 175155274835, 0⟩, ⟨0, 263, 2, 5119670, 6560000, 0, 0, 0⟩]
private def mask_g13_4_12 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495990, 83123700, 28031520, 16606010190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_12 : checkProfileCanon true 12 13 4 ivs_g13_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_12) (mask := mask_g13_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_12_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_13_0 : statsWU 292 87 43 = (494010, 82543560, 27917010, 16436029170) := groupStats_292_87_43
private theorem hst_g13_4_13_11 : statsWU 271 75 39 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_39
private def ivs_g13_4_13 : List AQInterval := [⟨0, 259, 3, 1670420, 2521454, 0, 0, 0⟩, ⟨11, 238, 2, 2521455, 4961883, 40391742846, 39738567445, 0⟩, ⟨11, 259, 2, 4961884, 6560000, 0, 0, 0⟩]
private def mask_g13_4_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494010, 82543560, 27917010, 16436029170)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_13 : checkProfileCanon true 13 13 4 ivs_g13_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_13) (mask := mask_g13_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_13_0.symm | inr hi => subst hi; exact hst_g13_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_14_0 : statsWU 291 87 43 = (492030, 81965400, 27802500, 16267206450) := groupStats_291_87_43
private theorem hst_g13_4_14_11 : statsWU 270 75 39 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_39
private def ivs_g13_4_14 : List AQInterval := [⟨0, 261, 3, 1801491, 2358869, 0, 0, 0⟩, ⟨11, 235, 2, 2358870, 4511557, 58573028838, 57829171789, 0⟩, ⟨11, 259, 2, 4511558, 6560000, 0, 0, 0⟩]
private def mask_g13_4_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492030, 81965400, 27802500, 16267206450)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_14 : checkProfileCanon true 14 13 4 ivs_g13_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_14) (mask := mask_g13_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_14_0.symm | inr hi => subst hi; exact hst_g13_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_15_0 : statsWU 290 87 43 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_43
private theorem hst_g13_4_15_11 : statsWU 269 75 39 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_39
private def ivs_g13_4_15 : List AQInterval := [⟨0, 263, 3, 1932562, 2313806, 0, 0, 0⟩, ⟨11, 233, 2, 2313807, 4208045, 66632846341, 65569531203, 0⟩, ⟨11, 260, 2, 4208046, 6560000, 0, 0, 0⟩]
private def mask_g13_4_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490050, 81389220, 27687990, 16099538070)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_15 : checkProfileCanon true 15 13 4 ivs_g13_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_15) (mask := mask_g13_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_15_0.symm | inr hi => subst hi; exact hst_g13_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_16_14 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) := groupStats_258_66_32
private def ivs_g13_4_16 : List AQInterval := [⟨14, 233, 2, 2063633, 5470759, 10595222875, 10261881720, 0⟩, ⟨14, 208, 1, 5470760, 6560000, 0, 0, 0⟩]
private def mask_g13_4_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261030, 37868600, 11215556, 6629847070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_16 : checkProfileCanon true 16 13 4 ivs_g13_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_16) (mask := mask_g13_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_17_14 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) := groupStats_257_66_32
private def ivs_g13_4_17 : List AQInterval := [⟨14, 235, 2, 2194704, 5569959, 4004697076, 3700265995, 0⟩, ⟨14, 209, 1, 5569960, 6560000, 0, 0, 0⟩]
private def mask_g13_4_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259875, 37570610, 11164945, 6552965650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_17 : checkProfileCanon true 17 13 4 ivs_g13_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_17) (mask := mask_g13_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_18_14 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) := groupStats_256_66_32
private def ivs_g13_4_18 : List AQInterval := [⟨14, 237, 2, 2325775, 5625147, 0, 0, 0⟩, ⟨14, 209, 1, 5625148, 6560000, 0, 0, 0⟩]
private def mask_g13_4_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258720, 37273775, 11114334, 6476679055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_18 : checkProfileCanon true 18 13 4 ivs_g13_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_18) (mask := mask_g13_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_19_11 : statsWU 265 75 39 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_39
private def ivs_g13_4_19 : List AQInterval := [⟨11, 240, 2, 2456846, 4507214, 58370582858, 57483273953, 0⟩, ⟨11, 211, 1, 4507215, 6560000, 131760845338, 131591097219, 0⟩]
private def mask_g13_4_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_19 : checkProfileCanon true 19 13 4 ivs_g13_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_19) (mask := mask_g13_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_20_11 : statsWU 264 75 39 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_39
private def ivs_g13_4_20 : List AQInterval := [⟨11, 242, 2, 2587917, 4775954, 43859289681, 43103988301, 0⟩, ⟨11, 212, 1, 4775955, 6560000, 101441795008, 101302957327, 0⟩]
private def mask_g13_4_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_20 : checkProfileCanon true 20 13 4 ivs_g13_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_20) (mask := mask_g13_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_21_11 : statsWU 263 75 39 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_39
private def ivs_g13_4_21 : List AQInterval := [⟨11, 245, 2, 2718988, 4986015, 36798979465, 36124727655, 0⟩, ⟨11, 213, 1, 4986016, 6560000, 84654455760, 84521059386, 0⟩]
private def mask_g13_4_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_21 : checkProfileCanon true 21 13 4 ivs_g13_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_21) (mask := mask_g13_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_22_11 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_39
private def ivs_g13_4_22 : List AQInterval := [⟨11, 247, 2, 2850059, 5162721, 27514627225, 26935638462, 0⟩, ⟨11, 214, 1, 5162722, 6560000, 72073989957, 71942927187, 0⟩]
private def mask_g13_4_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_22 : checkProfileCanon true 22 13 4 ivs_g13_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_22) (mask := mask_g13_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_23_11 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_39
private def ivs_g13_4_23 : List AQInterval := [⟨11, 249, 2, 2981130, 5316730, 19484409129, 18979765969, 0⟩, ⟨11, 215, 1, 5316731, 6560000, 62633043751, 62502150090, 0⟩]
private def mask_g13_4_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_23 : checkProfileCanon true 23 13 4 ivs_g13_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_23) (mask := mask_g13_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_24_11 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_39
private def ivs_g13_4_24 : List AQInterval := [⟨11, 251, 2, 3112201, 5454211, 12313781790, 11868987463, 0⟩, ⟨11, 216, 1, 5454212, 6560000, 55509074639, 55376925926, 0⟩]
private def mask_g13_4_24 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_24 : checkProfileCanon true 24 13 4 ivs_g13_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_24) (mask := mask_g13_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_25_2 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private def ivs_g13_4_25 : List AQInterval := [⟨2, 259, 2, 3243272, 5056419, 114609727675, 113311022051, 0⟩, ⟨2, 271, 2, 5056420, 6560000, 0, 0, 0⟩]
private def mask_g13_4_25 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396480, 62210260, 20604120, 11656752940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_25 : checkProfileCanon true 25 13 4 ivs_g13_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_25) (mask := mask_g13_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_25_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_26_2 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g13_4_26 : List AQInterval := [⟨2, 262, 2, 3374343, 5387787, 89204967438, 88100427042, 0⟩, ⟨2, 272, 2, 5387788, 6560000, 0, 0, 0⟩]
private def mask_g13_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_26 : checkProfileCanon true 26 13 4 ivs_g13_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_26) (mask := mask_g13_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_27_2 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private def ivs_g13_4_27 : List AQInterval := [⟨2, 264, 2, 3505414, 5618484, 66607654037, 65956313109, 0⟩, ⟨2, 273, 2, 5618485, 6560000, 0, 0, 0⟩]
private def mask_g13_4_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_27 : checkProfileCanon true 27 13 4 ivs_g13_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_27) (mask := mask_g13_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_28_2 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g13_4_28 : List AQInterval := [⟨2, 267, 2, 3636485, 5810414, 55846580007, 55113769703, 0⟩, ⟨2, 274, 2, 5810415, 6560000, 0, 0, 0⟩]
private def mask_g13_4_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_28 : checkProfileCanon true 28 13 4 ivs_g13_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_28) (mask := mask_g13_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_29_2 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g13_4_29 : List AQInterval := [⟨2, 269, 2, 3767556, 5977784, 39955393230, 39334378364, 0⟩, ⟨2, 275, 2, 5977785, 6560000, 0, 0, 0⟩]
private def mask_g13_4_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_29 : checkProfileCanon true 29 13 4 ivs_g13_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_29) (mask := mask_g13_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_30_2 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g13_4_30 : List AQInterval := [⟨2, 270, 2, 3898627, 6126268, 18491246396, 18024504368, 0⟩, ⟨2, 276, 2, 6126269, 6560000, 0, 0, 0⟩]
private def mask_g13_4_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_30 : checkProfileCanon true 30 13 4 ivs_g13_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_30) (mask := mask_g13_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_31_2 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) := groupStats_269_80_39
private def ivs_g13_4_31 : List AQInterval := [⟨2, 272, 2, 4029698, 6258407, 6342027564, 5816736157, 0⟩, ⟨2, 277, 2, 6258408, 6560000, 0, 0, 0⟩]
private def mask_g13_4_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386400, 59463460, 20068320, 10908220540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_31 : checkProfileCanon true 31 13 4 ivs_g13_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_31) (mask := mask_g13_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_32_2 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) := groupStats_268_80_39
private def ivs_g13_4_32 : List AQInterval := [⟨2, 275, 2, 4160769, 6360023, 3724720433, 3260175252, 0⟩, ⟨2, 279, 2, 6360024, 6560000, 0, 0, 0⟩]
private def mask_g13_4_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384720, 59011540, 19979020, 10786654060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_32 : checkProfileCanon true 32 13 4 ivs_g13_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_32) (mask := mask_g13_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_33_2 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) := groupStats_267_80_39
private def ivs_g13_4_33 : List AQInterval := [⟨2, 277, 2, 4291840, 6390429, 0, 0, 0⟩, ⟨2, 232, 1, 6390430, 6560000, 178942668045, 178699587299, 0⟩]
private def mask_g13_4_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383040, 58561300, 19889720, 10665989740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_33 : checkProfileCanon true 33 13 4 ivs_g13_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_33) (mask := mask_g13_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_34_2 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) := groupStats_266_80_39
private def ivs_g13_4_34 : List AQInterval := [⟨2, 280, 2, 4422911, 6349382, 0, 0, 0⟩, ⟨2, 234, 1, 6349383, 6560000, 193564169004, 193232396525, 0⟩]
private def mask_g13_4_34 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381360, 58112740, 19800420, 10546224220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_34 : checkProfileCanon true 34 13 4 ivs_g13_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_34) (mask := mask_g13_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_34_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_35_0 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_43
private def ivs_g13_4_35 : List AQInterval := [⟨0, 277, 2, 4553982, 6560000, 0, 0, 0⟩]
private def mask_g13_4_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_35 : checkProfileCanon true 35 13 4 ivs_g13_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_35) (mask := mask_g13_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_36_0 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_43
private def ivs_g13_4_36 : List AQInterval := [⟨0, 278, 2, 4685053, 6560000, 0, 0, 0⟩]
private def mask_g13_4_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_36 : checkProfileCanon true 36 13 4 ivs_g13_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_36) (mask := mask_g13_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_37_0 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_43
private def ivs_g13_4_37 : List AQInterval := [⟨0, 279, 2, 4816124, 6560000, 0, 0, 0⟩]
private def mask_g13_4_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_37 : checkProfileCanon true 37 13 4 ivs_g13_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_37) (mask := mask_g13_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_38_0 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_43
private def ivs_g13_4_38 : List AQInterval := [⟨0, 280, 2, 4947195, 6560000, 0, 0, 0⟩]
private def mask_g13_4_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_38 : checkProfileCanon true 38 13 4 ivs_g13_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_38) (mask := mask_g13_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_39_0 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_43
private def ivs_g13_4_39 : List AQInterval := [⟨0, 282, 2, 5078266, 6560000, 0, 0, 0⟩]
private def mask_g13_4_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_39 : checkProfileCanon true 39 13 4 ivs_g13_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_39) (mask := mask_g13_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_40_0 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_43
private def ivs_g13_4_40 : List AQInterval := [⟨0, 285, 2, 5209337, 6560000, 0, 0, 0⟩]
private def mask_g13_4_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_40 : checkProfileCanon true 40 13 4 ivs_g13_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_40) (mask := mask_g13_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_41_0 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_43
private theorem hst_g13_4_41_1 : statsWU 169 58 27 = (126336, 12439840, 4719218, 1443672608) := groupStats_169_58_27
private def ivs_g13_4_41 : List AQInterval := [⟨0, 286, 2, 5340408, 6122054, 0, 0, 0⟩, ⟨1, 176, 1, 6122055, 6560000, 0, 0, 0⟩]
private def mask_g13_4_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | 1 => (126336, 12439840, 4719218, 1443672608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_41 : checkProfileCanon true 41 13 4 ivs_g13_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_41) (mask := mask_g13_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_1.symm)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_41_0.symm | inr hi => subst hi; exact hst_g13_4_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_4_42_0 : statsWU 263 87 43 = (436590, 66580800, 24596220, 11994362490) := groupStats_263_87_43
private theorem hst_g13_4_42_1 : statsWU 168 58 27 = (125440, 12288416, 4684792, 1418081952) := groupStats_168_58_27
private def ivs_g13_4_42 : List AQInterval := [⟨0, 288, 2, 5471479, 5931460, 0, 0, 0⟩, ⟨1, 178, 1, 5931461, 6560000, 5210761604, 5147790809, 0⟩]
private def mask_g13_4_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436590, 66580800, 24596220, 11994362490)
  | 1 => (125440, 12288416, 4684792, 1418081952)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_42 : checkProfileCanon true 42 13 4 ivs_g13_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_42) (mask := mask_g13_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_1.symm)
    (by intro i hi; unfold mask_g13_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_42_0.symm | inr hi => subst hi; exact hst_g13_4_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_4_43_0 : statsWU 262 87 43 = (434610, 66060060, 24481710, 11857407870) := groupStats_262_87_43
private theorem hst_g13_4_43_1 : statsWU 167 58 27 = (124544, 12137888, 4650366, 1392793248) := groupStats_167_58_27
private def ivs_g13_4_43 : List AQInterval := [⟨0, 290, 2, 5602550, 5875097, 0, 0, 0⟩, ⟨1, 183, 1, 5875098, 6560000, 20920732925, 20792403657, 0⟩]
private def mask_g13_4_43 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (434610, 66060060, 24481710, 11857407870)
  | 1 => (124544, 12137888, 4650366, 1392793248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_43 : checkProfileCanon true 43 13 4 ivs_g13_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_43) (mask := mask_g13_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_1.symm)
    (by intro i hi; unfold mask_g13_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_43_0.symm | inr hi => subst hi; exact hst_g13_4_43_1.symm)
    (by decide +kernel)

private theorem hst_g13_4_44_15 : statsWU 147 53 26 = (91854, 7920738, 3135006, 801767988) := groupStats_147_53_26
private def ivs_g13_4_44 : List AQInterval := [⟨15, 172, 1, 5733621, 6560000, 0, 0, 0⟩]
private def mask_g13_4_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91854, 7920738, 3135006, 801767988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_44 : checkProfileCanon true 44 13 4 ivs_g13_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_44) (mask := mask_g13_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_15.symm)
    (by intro i hi; unfold mask_g13_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_4_45_15 : statsWU 146 53 26 = (91098, 7809606, 3108420, 785431584) := groupStats_146_53_26
private def ivs_g13_4_45 : List AQInterval := [⟨15, 173, 1, 5864692, 6560000, 0, 0, 0⟩]
private def mask_g13_4_45 (i : Nat) : Bool := (i == 15)
private def pSt_g13_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91098, 7809606, 3108420, 785431584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_45 : checkProfileCanon true 45 13 4 ivs_g13_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_45) (mask := mask_g13_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_15.symm)
    (by intro i hi; unfold mask_g13_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_4_46_9 : statsWU 145 58 28 = (105183, 9083496, 3912999, 912265644) := groupStats_145_58_28
private def ivs_g13_4_46 : List AQInterval := [⟨9, 174, 1, 5995763, 6560000, 0, 0, 0⟩]
private def mask_g13_4_46 (i : Nat) : Bool := (i == 9)
private def pSt_g13_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (105183, 9083496, 3912999, 912265644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_46 : checkProfileCanon true 46 13 4 ivs_g13_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_46) (mask := mask_g13_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_9.symm)
    (by intro i hi; unfold mask_g13_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_46_9.symm)
    (by decide +kernel)

theorem groupHi_13_4_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 4 ivs = true := by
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
  | 9 => exact ⟨ivs_g13_4_9, hpr_g13_4_9⟩
  | 10 => exact ⟨ivs_g13_4_10, hpr_g13_4_10⟩
  | 11 => exact ⟨ivs_g13_4_11, hpr_g13_4_11⟩
  | 12 => exact ⟨ivs_g13_4_12, hpr_g13_4_12⟩
  | 13 => exact ⟨ivs_g13_4_13, hpr_g13_4_13⟩
  | 14 => exact ⟨ivs_g13_4_14, hpr_g13_4_14⟩
  | 15 => exact ⟨ivs_g13_4_15, hpr_g13_4_15⟩
  | 16 => exact ⟨ivs_g13_4_16, hpr_g13_4_16⟩
  | 17 => exact ⟨ivs_g13_4_17, hpr_g13_4_17⟩
  | 18 => exact ⟨ivs_g13_4_18, hpr_g13_4_18⟩
  | 19 => exact ⟨ivs_g13_4_19, hpr_g13_4_19⟩
  | 20 => exact ⟨ivs_g13_4_20, hpr_g13_4_20⟩
  | 21 => exact ⟨ivs_g13_4_21, hpr_g13_4_21⟩
  | 22 => exact ⟨ivs_g13_4_22, hpr_g13_4_22⟩
  | 23 => exact ⟨ivs_g13_4_23, hpr_g13_4_23⟩
  | 24 => exact ⟨ivs_g13_4_24, hpr_g13_4_24⟩
  | 25 => exact ⟨ivs_g13_4_25, hpr_g13_4_25⟩
  | 26 => exact ⟨ivs_g13_4_26, hpr_g13_4_26⟩
  | 27 => exact ⟨ivs_g13_4_27, hpr_g13_4_27⟩
  | 28 => exact ⟨ivs_g13_4_28, hpr_g13_4_28⟩
  | 29 => exact ⟨ivs_g13_4_29, hpr_g13_4_29⟩
  | 30 => exact ⟨ivs_g13_4_30, hpr_g13_4_30⟩
  | 31 => exact ⟨ivs_g13_4_31, hpr_g13_4_31⟩
  | 32 => exact ⟨ivs_g13_4_32, hpr_g13_4_32⟩
  | 33 => exact ⟨ivs_g13_4_33, hpr_g13_4_33⟩
  | 34 => exact ⟨ivs_g13_4_34, hpr_g13_4_34⟩
  | 35 => exact ⟨ivs_g13_4_35, hpr_g13_4_35⟩
  | 36 => exact ⟨ivs_g13_4_36, hpr_g13_4_36⟩
  | 37 => exact ⟨ivs_g13_4_37, hpr_g13_4_37⟩
  | 38 => exact ⟨ivs_g13_4_38, hpr_g13_4_38⟩
  | 39 => exact ⟨ivs_g13_4_39, hpr_g13_4_39⟩
  | 40 => exact ⟨ivs_g13_4_40, hpr_g13_4_40⟩
  | 41 => exact ⟨ivs_g13_4_41, hpr_g13_4_41⟩
  | 42 => exact ⟨ivs_g13_4_42, hpr_g13_4_42⟩
  | 43 => exact ⟨ivs_g13_4_43, hpr_g13_4_43⟩
  | 44 => exact ⟨ivs_g13_4_44, hpr_g13_4_44⟩
  | 45 => exact ⟨ivs_g13_4_45, hpr_g13_4_45⟩
  | 46 => exact ⟨ivs_g13_4_46, hpr_g13_4_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
