import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g14_7_5 := baseRank_74_36
private abbrev pT_g14_7_5 := tailRank_74_36
private theorem hpT_g14_7_5 : buildWUTables 74 36 = (pB_g14_7_5, pT_g14_7_5) := rank_eq_74_36
private abbrev pB_g14_7_13 := baseRank_66_29
private abbrev pT_g14_7_13 := tailRank_66_29
private theorem hpT_g14_7_13 : buildWUTables 66 29 = (pB_g14_7_13, pT_g14_7_13) := rank_eq_66_29
private abbrev pB_g14_7_14 := baseRank_65_29
private abbrev pT_g14_7_14 := tailRank_65_29
private theorem hpT_g14_7_14 : buildWUTables 65 29 = (pB_g14_7_14, pT_g14_7_14) := rank_eq_65_29
private abbrev pB_g14_7_36 := baseRank_86_40
private abbrev pT_g14_7_36 := tailRank_86_40
private theorem hpT_g14_7_36 : buildWUTables 86 40 = (pB_g14_7_36, pT_g14_7_36) := rank_eq_86_40
private abbrev pB_g14_7_39 := baseRank_49_21
private abbrev pT_g14_7_39 := tailRank_49_21
private theorem hpT_g14_7_39 : buildWUTables 49 21 = (pB_g14_7_39, pT_g14_7_39) := rank_eq_49_21
private abbrev pB_g14_7_42 := baseRank_89_40
private abbrev pT_g14_7_42 := tailRank_89_40
private theorem hpT_g14_7_42 : buildWUTables 89 40 = (pB_g14_7_42, pT_g14_7_42) := rank_eq_89_40
private abbrev pB_g14_7_49 := baseRank_104_47
private abbrev pT_g14_7_49 := tailRank_104_47
private theorem hpT_g14_7_49 : buildWUTables 104 47 = (pB_g14_7_49, pT_g14_7_49) := rank_eq_104_47
private abbrev pB_g14_7_51 := baseRank_79_36
private abbrev pT_g14_7_51 := tailRank_79_36
private theorem hpT_g14_7_51 : buildWUTables 79 36 = (pB_g14_7_51, pT_g14_7_51) := rank_eq_79_36
private abbrev pB_g14_7_55 := baseRank_57_24
private abbrev pT_g14_7_55 := tailRank_57_24
private theorem hpT_g14_7_55 : buildWUTables 57 24 = (pB_g14_7_55, pT_g14_7_55) := rank_eq_57_24
private abbrev pB_g14_7_61 := baseRank_108_48
private abbrev pT_g14_7_61 := tailRank_108_48
private theorem hpT_g14_7_61 : buildWUTables 108 48 = (pB_g14_7_61, pT_g14_7_61) := rank_eq_108_48
private abbrev pB_g14_7_86 := baseRank_61_27
private abbrev pT_g14_7_86 := tailRank_61_27
private theorem hpT_g14_7_86 : buildWUTables 61 27 = (pB_g14_7_86, pT_g14_7_86) := rank_eq_61_27
private def pTbl_g14_7 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g14_7_5, pT_g14_7_5)
  | 13 => (pB_g14_7_13, pT_g14_7_13)
  | 14 => (pB_g14_7_14, pT_g14_7_14)
  | 36 => (pB_g14_7_36, pT_g14_7_36)
  | 39 => (pB_g14_7_39, pT_g14_7_39)
  | 42 => (pB_g14_7_42, pT_g14_7_42)
  | 49 => (pB_g14_7_49, pT_g14_7_49)
  | 51 => (pB_g14_7_51, pT_g14_7_51)
  | 55 => (pB_g14_7_55, pT_g14_7_55)
  | 61 => (pB_g14_7_61, pT_g14_7_61)
  | 86 => (pB_g14_7_86, pT_g14_7_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_7_7_14 : statsWU 267 65 29 = (261405, 39040550, 11017765, 7063423580) := groupStats_267_65_29
private def ivs_g14_7_7 : List AQInterval := [⟨14, 223, 2, 879764, 4598677, 7550719455, 7152989716, 0⟩, ⟨14, 203, 1, 4598678, 6950000, 0, 0, 0⟩]
private def mask_g14_7_7 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261405, 39040550, 11017765, 7063423580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_7 : checkProfileCanon true 7 14 7 ivs_g14_7_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_7) (mask := mask_g14_7_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_7_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_8_14 : statsWU 266 65 29 = (260295, 38744180, 10970090, 6984292790) := groupStats_266_65_29
private def ivs_g14_7_8 : List AQInterval := [⟨14, 225, 2, 1010835, 4696446, 3019000307, 2620532466, 0⟩, ⟨14, 204, 1, 4696447, 6950000, 0, 0, 0⟩]
private def mask_g14_7_8 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260295, 38744180, 10970090, 6984292790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_8 : checkProfileCanon true 8 14 7 ivs_g14_7_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_8) (mask := mask_g14_7_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_8_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_9_14 : statsWU 265 65 29 = (259185, 38448920, 10922415, 6905753630) := groupStats_265_65_29
private def ivs_g14_7_9 : List AQInterval := [⟨14, 227, 2, 1141906, 4753563, 0, 0, 0⟩, ⟨14, 204, 1, 4753564, 6950000, 0, 0, 0⟩]
private def mask_g14_7_9 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259185, 38448920, 10922415, 6905753630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_9 : checkProfileCanon true 9 14 7 ivs_g14_7_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_9) (mask := mask_g14_7_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_9_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_10_14 : statsWU 264 65 29 = (258075, 38154770, 10874740, 6827803880) := groupStats_264_65_29
private def ivs_g14_7_10 : List AQInterval := [⟨14, 230, 2, 1272977, 4767658, 993673878, 630206790, 0⟩, ⟨14, 204, 1, 4767659, 6950000, 0, 0, 0⟩]
private def mask_g14_7_10 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258075, 38154770, 10874740, 6827803880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_10 : checkProfileCanon true 10 14 7 ivs_g14_7_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_10) (mask := mask_g14_7_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_10_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_11_14 : statsWU 263 65 29 = (256965, 37861730, 10827065, 6750441320) := groupStats_263_65_29
private def ivs_g14_7_11 : List AQInterval := [⟨14, 232, 2, 1404048, 4719092, 0, 0, 0⟩, ⟨14, 204, 1, 4719093, 6950000, 0, 0, 0⟩]
private def mask_g14_7_11 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256965, 37861730, 10827065, 6750441320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_11 : checkProfileCanon true 11 14 7 ivs_g14_7_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_11) (mask := mask_g14_7_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_11_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_12_14 : statsWU 262 65 29 = (255855, 37569800, 10779390, 6673663730) := groupStats_262_65_29
private def ivs_g14_7_12 : List AQInterval := [⟨14, 232, 2, 1535119, 4544566, 0, 0, 0⟩, ⟨14, 203, 1, 4544567, 6950000, 0, 0, 0⟩]
private def mask_g14_7_12 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255855, 37569800, 10779390, 6673663730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_12 : checkProfileCanon true 12 14 7 ivs_g14_7_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_12) (mask := mask_g14_7_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_12_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_13_14 : statsWU 261 65 29 = (254745, 37278980, 10731715, 6597468890) := groupStats_261_65_29
private def ivs_g14_7_13 : List AQInterval := [⟨14, 229, 2, 1666190, 4276545, 0, 0, 0⟩, ⟨14, 201, 1, 4276546, 6950000, 0, 0, 0⟩]
private def mask_g14_7_13 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254745, 37278980, 10731715, 6597468890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_13 : checkProfileCanon true 13 14 7 ivs_g14_7_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_13) (mask := mask_g14_7_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_13_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_14_14 : statsWU 260 65 29 = (253635, 36989270, 10684040, 6521854580) := groupStats_260_65_29
private def ivs_g14_7_14 : List AQInterval := [⟨14, 225, 2, 1797261, 3844018, 0, 0, 0⟩, ⟨14, 199, 1, 3844019, 6950000, 37332096071, 37212072482, 0⟩]
private def mask_g14_7_14 (i : Nat) : Bool := (i == 14)
private def pSt_g14_7_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (253635, 36989270, 10684040, 6521854580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_14 : checkProfileCanon true 14 14 7 ivs_g14_7_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_14) (mask := mask_g14_7_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_14.symm)
    (by intro i hi; unfold mask_g14_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_14_14.symm)
    (by decide +kernel)

private theorem hst_g14_7_15_5 : statsWU 269 74 36 = (336219, 51267866, 16179175, 9378929534) := groupStats_269_74_36
private def ivs_g14_7_15 : List AQInterval := [⟨5, 238, 2, 1928332, 4286775, 50118856280, 49357161673, 0⟩, ⟨5, 209, 1, 4286776, 6950000, 113700896471, 113548454048, 0⟩]
private def mask_g14_7_15 (i : Nat) : Bool := (i == 5)
private def pSt_g14_7_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336219, 51267866, 16179175, 9378929534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_15 : checkProfileCanon true 15 14 7 ivs_g14_7_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_15) (mask := mask_g14_7_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_5.symm)
    (by intro i hi; unfold mask_g14_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_15_5.symm)
    (by decide +kernel)

private theorem hst_g14_7_16_5 : statsWU 268 74 36 = (334776, 50879699, 16108246, 9274512611) := groupStats_268_74_36
private def ivs_g14_7_16 : List AQInterval := [⟨5, 239, 2, 2059403, 4462206, 35051078804, 34380596975, 0⟩, ⟨5, 210, 1, 4462207, 6950000, 99035399097, 98885576539, 0⟩]
private def mask_g14_7_16 (i : Nat) : Bool := (i == 5)
private def pSt_g14_7_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334776, 50879699, 16108246, 9274512611)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_16 : checkProfileCanon true 16 14 7 ivs_g14_7_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_16) (mask := mask_g14_7_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_5.symm)
    (by intro i hi; unfold mask_g14_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_16_5.symm)
    (by decide +kernel)

private theorem hst_g14_7_17_5 : statsWU 267 74 36 = (333333, 50492975, 16037317, 9170870579) := groupStats_267_74_36
private def ivs_g14_7_17 : List AQInterval := [⟨5, 241, 2, 2190474, 4615174, 25946078207, 25295530679, 0⟩, ⟨5, 211, 1, 4615175, 6950000, 88468098491, 88317428200, 0⟩]
private def mask_g14_7_17 (i : Nat) : Bool := (i == 5)
private def pSt_g14_7_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333333, 50492975, 16037317, 9170870579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_17 : checkProfileCanon true 17 14 7 ivs_g14_7_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_17) (mask := mask_g14_7_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_5.symm)
    (by intro i hi; unfold mask_g14_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_17_5.symm)
    (by decide +kernel)

private theorem hst_g14_7_18_51 : statsWU 282 79 36 = (396418, 63500140, 20291762, 12184864494) := groupStats_282_79_36
private def ivs_g14_7_18 : List AQInterval := [⟨51, 251, 2, 2321545, 4272321, 86050945023, 84442291130, 0⟩, ⟨51, 273, 2, 4272322, 6323945, 0, 0, 0⟩, ⟨51, 232, 1, 6323946, 6950000, 0, 0, 0⟩]
private def mask_g14_7_18 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396418, 63500140, 20291762, 12184864494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_18 : checkProfileCanon true 18 14 7 ivs_g14_7_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_18) (mask := mask_g14_7_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_18_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_19_51 : statsWU 281 79 36 = (394790, 63041044, 20206588, 12055399422) := groupStats_281_79_36
private def ivs_g14_7_19 : List AQInterval := [⟨51, 253, 2, 2452616, 4566592, 65671795763, 64785214250, 0⟩, ⟨51, 226, 1, 4566593, 6950000, 211600468845, 211184699224, 0⟩]
private def mask_g14_7_19 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394790, 63041044, 20206588, 12055399422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_19 : checkProfileCanon true 19 14 7 ivs_g14_7_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_19) (mask := mask_g14_7_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_19_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_20_51 : statsWU 280 79 36 = (393162, 62583576, 20121414, 11926850914) := groupStats_280_79_36
private def ivs_g14_7_20 : List AQInterval := [⟨51, 256, 2, 2583687, 4783468, 56015169255, 55162835007, 0⟩, ⟨51, 226, 1, 4783469, 6950000, 183931869124, 183652960351, 0⟩]
private def mask_g14_7_20 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393162, 62583576, 20121414, 11926850914)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_20 : checkProfileCanon true 20 14 7 ivs_g14_7_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_20) (mask := mask_g14_7_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_20_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_21_51 : statsWU 279 79 36 = (391534, 62127736, 20036240, 11799215714) := groupStats_279_79_36
private def ivs_g14_7_21 : List AQInterval := [⟨51, 258, 2, 2714758, 4961103, 43924746218, 43162340090, 0⟩, ⟨51, 226, 1, 4961104, 6950000, 175055677025, 174791025262, 0⟩]
private def mask_g14_7_21 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391534, 62127736, 20036240, 11799215714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_21 : checkProfileCanon true 21 14 7 ivs_g14_7_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_21) (mask := mask_g14_7_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_21_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_22_51 : statsWU 278 79 36 = (389906, 61673524, 19951066, 11672490566) := groupStats_278_79_36
private def ivs_g14_7_22 : List AQInterval := [⟨51, 260, 2, 2845829, 5121181, 33111431863, 32424249041, 0⟩, ⟨51, 226, 1, 5121182, 6950000, 174783634404, 174507337367, 0⟩]
private def mask_g14_7_22 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389906, 61673524, 19951066, 11672490566)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_22 : checkProfileCanon true 22 14 7 ivs_g14_7_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_22) (mask := mask_g14_7_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_22_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_23_51 : statsWU 277 79 36 = (388278, 61220940, 19865892, 11546672214) := groupStats_277_79_36
private def ivs_g14_7_23 : List AQInterval := [⟨51, 262, 2, 2976900, 5262483, 23579525652, 22859199484, 0⟩, ⟨51, 227, 1, 5262484, 6950000, 156507669201, 156254243575, 0⟩]
private def mask_g14_7_23 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388278, 61220940, 19865892, 11546672214)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_23 : checkProfileCanon true 23 14 7 ivs_g14_7_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_23) (mask := mask_g14_7_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_23_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_24_51 : statsWU 276 79 36 = (386650, 60769984, 19780718, 11421757402) := groupStats_276_79_36
private def ivs_g14_7_24 : List AQInterval := [⟨51, 263, 2, 3107971, 5395037, 9681453207, 9113811007, 0⟩, ⟨51, 227, 1, 5395038, 6950000, 164227533568, 163925358368, 0⟩]
private def mask_g14_7_24 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386650, 60769984, 19780718, 11421757402)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_24 : checkProfileCanon true 24 14 7 ivs_g14_7_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_24) (mask := mask_g14_7_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_24_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_25_51 : statsWU 275 79 36 = (385022, 60320656, 19695544, 11297742874) := groupStats_275_79_36
private def ivs_g14_7_25 : List AQInterval := [⟨51, 265, 2, 3239042, 5508340, 2073936948, 1508412934, 0⟩, ⟨51, 228, 1, 5508341, 6950000, 150216574142, 149948568308, 0⟩]
private def mask_g14_7_25 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385022, 60320656, 19695544, 11297742874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_25 : checkProfileCanon true 25 14 7 ivs_g14_7_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_25) (mask := mask_g14_7_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_25_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_26_51 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) := groupStats_274_79_36
private def ivs_g14_7_26 : List AQInterval := [⟨51, 268, 2, 3370113, 5581715, 837439893, 274533464, 0⟩, ⟨51, 229, 1, 5581716, 6950000, 149404701310, 149101788943, 0⟩]
private def mask_g14_7_26 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383394, 59872956, 19610370, 11174625374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_26 : checkProfileCanon true 26 14 7 ivs_g14_7_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_26) (mask := mask_g14_7_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_26_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_27_51 : statsWU 273 79 36 = (381766, 59426884, 19525196, 11052401646) := groupStats_273_79_36
private def ivs_g14_7_27 : List AQInterval := [⟨51, 270, 2, 3501184, 5538644, 0, 0, 0⟩, ⟨51, 231, 1, 5538645, 6950000, 171266866796, 170612095784, 0⟩]
private def mask_g14_7_27 (i : Nat) : Bool := (i == 51)
private def pSt_g14_7_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381766, 59426884, 19525196, 11052401646)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_27 : checkProfileCanon true 27 14 7 ivs_g14_7_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_27) (mask := mask_g14_7_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_51.symm)
    (by intro i hi; unfold mask_g14_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_27_51.symm)
    (by decide +kernel)

private theorem hst_g14_7_28_36 : statsWU 277 86 40 = (452845, 72143026, 25207087, 13650289900) := groupStats_277_86_40
private def ivs_g14_7_28 : List AQInterval := [⟨36, 270, 2, 3632255, 5578311, 48607594447, 47566448884, 0⟩, ⟨36, 288, 2, 5578312, 6922228, 0, 0, 0⟩, ⟨36, 290, 2, 6922229, 6950000, 0, 0, 0⟩]
private def mask_g14_7_28 (i : Nat) : Bool := (i == 36)
private def pSt_g14_7_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452845, 72143026, 25207087, 13650289900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_28 : checkProfileCanon true 28 14 7 ivs_g14_7_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_28) (mask := mask_g14_7_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_28_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_29_36 : statsWU 276 86 40 = (450918, 71609247, 25097166, 13502433117) := groupStats_276_86_40
private def ivs_g14_7_29 : List AQInterval := [⟨36, 272, 2, 3763326, 5782103, 32317975553, 31434024360, 0⟩, ⟨36, 238, 1, 5782104, 6950000, 212134054852, 211499138104, 0⟩]
private def mask_g14_7_29 (i : Nat) : Bool := (i == 36)
private def pSt_g14_7_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450918, 71609247, 25097166, 13502433117)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_29 : checkProfileCanon true 29 14 7 ivs_g14_7_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_29) (mask := mask_g14_7_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_29_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_30_36 : statsWU 275 86 40 = (448991, 71077395, 24987245, 13355641965) := groupStats_275_86_40
private def ivs_g14_7_30 : List AQInterval := [⟨36, 274, 2, 3894397, 5954243, 18448997718, 17686067207, 0⟩, ⟨36, 237, 1, 5954244, 6950000, 197323256448, 196748926302, 0⟩]
private def mask_g14_7_30 (i : Nat) : Bool := (i == 36)
private def pSt_g14_7_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448991, 71077395, 24987245, 13355641965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_30 : checkProfileCanon true 30 14 7 ivs_g14_7_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_30) (mask := mask_g14_7_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_30_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_31_36 : statsWU 274 86 40 = (447064, 70547470, 24877324, 13209912590) := groupStats_274_86_40
private def ivs_g14_7_31 : List AQInterval := [⟨36, 276, 2, 4025468, 6105132, 6243196507, 5576670928, 0⟩, ⟨36, 237, 1, 6105133, 6950000, 180505144742, 180080186607, 0⟩]
private def mask_g14_7_31 (i : Nat) : Bool := (i == 36)
private def pSt_g14_7_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447064, 70547470, 24877324, 13209912590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_31 : checkProfileCanon true 31 14 7 ivs_g14_7_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_31) (mask := mask_g14_7_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_31_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_32_36 : statsWU 273 86 40 = (445137, 70019472, 24767403, 13065241138) := groupStats_273_86_40
private def ivs_g14_7_32 : List AQInterval := [⟨36, 279, 2, 4156539, 6224233, 948980041, 286410475, 0⟩, ⟨36, 237, 1, 6224234, 6950000, 180003342833, 179522233996, 0⟩]
private def mask_g14_7_32 (i : Nat) : Bool := (i == 36)
private def pSt_g14_7_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445137, 70019472, 24767403, 13065241138)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_32 : checkProfileCanon true 32 14 7 ivs_g14_7_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_32) (mask := mask_g14_7_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_32_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_33_36 : statsWU 272 86 40 = (443210, 69493401, 24657482, 12921623755) := groupStats_272_86_40
private def ivs_g14_7_33 : List AQInterval := [⟨36, 281, 2, 4287610, 6175320, 0, 0, 0⟩, ⟨36, 240, 1, 6175321, 6950000, 210468802908, 208608358960, 0⟩]
private def mask_g14_7_33 (i : Nat) : Bool := (i == 36)
private def pSt_g14_7_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443210, 69493401, 24657482, 12921623755)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_33 : checkProfileCanon true 33 14 7 ivs_g14_7_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_33) (mask := mask_g14_7_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_33_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_34_5 : statsWU 250 74 36 = (308802, 44139446, 14831524, 7524717824) := groupStats_250_74_36
private theorem hst_g14_7_34_36 : statsWU 271 86 40 = (441283, 68969257, 24547561, 12779056587) := groupStats_271_86_40
private def ivs_g14_7_34 : List AQInterval := [⟨36, 279, 2, 4418681, 5893939, 0, 0, 0⟩, ⟨5, 223, 1, 5893940, 6950000, 102886267690, 102390946577, 0⟩]
private def mask_g14_7_34 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g14_7_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (308802, 44139446, 14831524, 7524717824)
  | 36 => (441283, 68969257, 24547561, 12779056587)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_34 : checkProfileCanon true 34 14 7 ivs_g14_7_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_34) (mask := mask_g14_7_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_5.symm | inr hi => subst hi; exact hpT_g14_7_36.symm)
    (by intro i hi; unfold mask_g14_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_34_5.symm | inr hi => subst hi; exact hst_g14_7_34_36.symm)
    (by decide +kernel)

private theorem hst_g14_7_35_36 : statsWU 270 86 40 = (439356, 68447040, 24437640, 12637535780) := groupStats_270_86_40
private theorem hst_g14_7_35_55 : statsWU 175 57 24 = (125375, 12693900, 4568175, 1521783900) := groupStats_175_57_24
private def ivs_g14_7_35 : List AQInterval := [⟨36, 278, 2, 4549752, 5264425, 0, 0, 0⟩, ⟨55, 179, 1, 5264426, 6950000, 844614709, 745172049, 0⟩]
private def mask_g14_7_35 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g14_7_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439356, 68447040, 24437640, 12637535780)
  | 55 => (125375, 12693900, 4568175, 1521783900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_35 : checkProfileCanon true 35 14 7 ivs_g14_7_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_35) (mask := mask_g14_7_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_36.symm | inr hi => subst hi; exact hpT_g14_7_55.symm)
    (by intro i hi; unfold mask_g14_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_35_36.symm | inr hi => subst hi; exact hst_g14_7_35_55.symm)
    (by decide +kernel)

private theorem hst_g14_7_36_36 : statsWU 269 86 40 = (437429, 67926750, 24327719, 12497057480) := groupStats_269_86_40
private theorem hst_g14_7_36_39 : statsWU 181 49 21 = (100485, 10289664, 3167703, 1266901482) := groupStats_181_49_21
private def ivs_g14_7_36 : List AQInterval := [⟨36, 280, 2, 4680823, 5096743, 0, 0, 0⟩, ⟨39, 183, 1, 5096744, 6950000, 0, 0, 0⟩]
private def mask_g14_7_36 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g14_7_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437429, 67926750, 24327719, 12497057480)
  | 39 => (100485, 10289664, 3167703, 1266901482)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_36 : checkProfileCanon true 36 14 7 ivs_g14_7_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_36) (mask := mask_g14_7_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_36.symm | inr hi => subst hi; exact hpT_g14_7_39.symm)
    (by intro i hi; unfold mask_g14_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_36_36.symm | inr hi => subst hi; exact hst_g14_7_36_39.symm)
    (by decide +kernel)

private theorem hst_g14_7_37_42 : statsWU 318 89 40 = (562725, 101636950, 32430590, 21988392250) := groupStats_318_89_40
private def ivs_g14_7_37 : List AQInterval := [⟨42, 306, 2, 4811894, 6950000, 0, 0, 0⟩]
private def mask_g14_7_37 (i : Nat) : Bool := (i == 42)
private def pSt_g14_7_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (562725, 101636950, 32430590, 21988392250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_37 : checkProfileCanon true 37 14 7 ivs_g14_7_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_37) (mask := mask_g14_7_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_42.symm)
    (by intro i hi; unfold mask_g14_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_37_42.symm)
    (by decide +kernel)

private theorem hst_g14_7_38_42 : statsWU 317 89 40 = (560675, 100985050, 32309845, 21781088050) := groupStats_317_89_40
private def ivs_g14_7_38 : List AQInterval := [⟨42, 308, 2, 4942965, 6950000, 0, 0, 0⟩]
private def mask_g14_7_38 (i : Nat) : Bool := (i == 42)
private def pSt_g14_7_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (560675, 100985050, 32309845, 21781088050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_38 : checkProfileCanon true 38 14 7 ivs_g14_7_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_38) (mask := mask_g14_7_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_42.symm)
    (by intro i hi; unfold mask_g14_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_38_42.symm)
    (by decide +kernel)

private theorem hst_g14_7_39_42 : statsWU 316 89 40 = (558625, 100335200, 32189100, 21575085600) := groupStats_316_89_40
private def ivs_g14_7_39 : List AQInterval := [⟨42, 309, 2, 5074036, 6950000, 0, 0, 0⟩]
private def mask_g14_7_39 (i : Nat) : Bool := (i == 42)
private def pSt_g14_7_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (558625, 100335200, 32189100, 21575085600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_39 : checkProfileCanon true 39 14 7 ivs_g14_7_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_39) (mask := mask_g14_7_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_42.symm)
    (by intro i hi; unfold mask_g14_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_39_42.symm)
    (by decide +kernel)

private theorem hst_g14_7_40_42 : statsWU 315 89 40 = (556575, 99687400, 32068355, 21370380800) := groupStats_315_89_40
private def ivs_g14_7_40 : List AQInterval := [⟨42, 312, 2, 5205107, 6950000, 0, 0, 0⟩]
private def mask_g14_7_40 (i : Nat) : Bool := (i == 42)
private def pSt_g14_7_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (556575, 99687400, 32068355, 21370380800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_40 : checkProfileCanon true 40 14 7 ivs_g14_7_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_40) (mask := mask_g14_7_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_42.symm)
    (by intro i hi; unfold mask_g14_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_40_42.symm)
    (by decide +kernel)

private theorem hst_g14_7_41_49 : statsWU 279 104 47 = (634752, 104394200, 42408592, 20068011368) := groupStats_279_104_47
private def ivs_g14_7_41 : List AQInterval := [⟨49, 295, 2, 5336178, 6950000, 30779864339, 29639737326, 0⟩]
private def mask_g14_7_41 (i : Nat) : Bool := (i == 49)
private def pSt_g14_7_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (634752, 104394200, 42408592, 20068011368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_41 : checkProfileCanon true 41 14 7 ivs_g14_7_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_41) (mask := mask_g14_7_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_49.symm)
    (by intro i hi; unfold mask_g14_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_41_49.symm)
    (by decide +kernel)

private theorem hst_g14_7_42_61 : statsWU 294 108 48 = (720349, 124578531, 49939232, 25214220619) := groupStats_294_108_48
private def ivs_g14_7_42 : List AQInterval := [⟨61, 307, 2, 5467249, 6950000, 73762529455, 70641839633, 0⟩]
private def mask_g14_7_42 (i : Nat) : Bool := (i == 61)
private def pSt_g14_7_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (720349, 124578531, 49939232, 25214220619)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_42 : checkProfileCanon true 42 14 7 ivs_g14_7_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_42) (mask := mask_g14_7_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_61.symm)
    (by intro i hi; unfold mask_g14_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_42_61.symm)
    (by decide +kernel)

private theorem hst_g14_7_43_61 : statsWU 293 108 48 = (717360, 123699765, 49725690, 24955863415) := groupStats_293_108_48
private def ivs_g14_7_43 : List AQInterval := [⟨61, 306, 2, 5598320, 6950000, 38576591805, 36736110605, 0⟩]
private def mask_g14_7_43 (i : Nat) : Bool := (i == 61)
private def pSt_g14_7_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (717360, 123699765, 49725690, 24955863415)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_43 : checkProfileCanon true 43 14 7 ivs_g14_7_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_43) (mask := mask_g14_7_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_61.symm)
    (by intro i hi; unfold mask_g14_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_43_61.symm)
    (by decide +kernel)

private theorem hst_g14_7_44_61 : statsWU 292 108 48 = (714371, 122823988, 49512148, 24699260754) := groupStats_292_108_48
private def ivs_g14_7_44 : List AQInterval := [⟨61, 305, 2, 5729391, 6950000, 30493727568, 29259124251, 0⟩]
private def mask_g14_7_44 (i : Nat) : Bool := (i == 61)
private def pSt_g14_7_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (714371, 122823988, 49512148, 24699260754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_44 : checkProfileCanon true 44 14 7 ivs_g14_7_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_44) (mask := mask_g14_7_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_61.symm)
    (by intro i hi; unfold mask_g14_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_44_61.symm)
    (by decide +kernel)

private theorem hst_g14_7_45_61 : statsWU 291 108 48 = (711382, 121951200, 49298606, 24444406658) := groupStats_291_108_48
private def ivs_g14_7_45 : List AQInterval := [⟨61, 306, 2, 5860462, 6950000, 0, 0, 0⟩]
private def mask_g14_7_45 (i : Nat) : Bool := (i == 61)
private def pSt_g14_7_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (711382, 121951200, 49298606, 24444406658)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_45 : checkProfileCanon true 45 14 7 ivs_g14_7_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_45) (mask := mask_g14_7_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_61.symm)
    (by intro i hi; unfold mask_g14_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_45_61.symm)
    (by decide +kernel)

private theorem hst_g14_7_46_61 : statsWU 290 108 48 = (708393, 121081401, 49085064, 24191295149) := groupStats_290_108_48
private def ivs_g14_7_46 : List AQInterval := [⟨61, 306, 2, 5991533, 6950000, 0, 0, 0⟩]
private def mask_g14_7_46 (i : Nat) : Bool := (i == 61)
private def pSt_g14_7_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (708393, 121081401, 49085064, 24191295149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_46 : checkProfileCanon true 46 14 7 ivs_g14_7_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_46) (mask := mask_g14_7_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_61.symm)
    (by intro i hi; unfold mask_g14_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_46_61.symm)
    (by decide +kernel)

private theorem hst_g14_7_47_55 : statsWU 163 57 24 = (115175, 10965000, 4186275, 1228613800) := groupStats_163_57_24
private def ivs_g14_7_47 : List AQInterval := [⟨55, 189, 1, 6122604, 6950000, 0, 0, 0⟩]
private def mask_g14_7_47 (i : Nat) : Bool := (i == 55)
private def pSt_g14_7_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (115175, 10965000, 4186275, 1228613800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_47 : checkProfileCanon true 47 14 7 ivs_g14_7_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_47) (mask := mask_g14_7_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_55.symm)
    (by intro i hi; unfold mask_g14_7_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_47_55.symm)
    (by decide +kernel)

private theorem hst_g14_7_48_86 : statsWU 169 61 27 = (136710, 13554870, 5341602, 1577045400) := groupStats_169_61_27
private def ivs_g14_7_48 : List AQInterval := [⟨86, 195, 1, 6253675, 6950000, 10519160496, 9228255269, 0⟩]
private def mask_g14_7_48 (i : Nat) : Bool := (i == 86)
private def pSt_g14_7_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (136710, 13554870, 5341602, 1577045400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_48 : checkProfileCanon true 48 14 7 ivs_g14_7_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_48) (mask := mask_g14_7_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_86.symm)
    (by intro i hi; unfold mask_g14_7_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_48_86.symm)
    (by decide +kernel)

private theorem hst_g14_7_49_86 : statsWU 168 61 27 = (135730, 13389250, 5302136, 1549055620) := groupStats_168_61_27
private def ivs_g14_7_49 : List AQInterval := [⟨86, 193, 1, 6384746, 6950000, 5237463340, 5022265168, 0⟩]
private def mask_g14_7_49 (i : Nat) : Bool := (i == 86)
private def pSt_g14_7_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (135730, 13389250, 5302136, 1549055620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_49 : checkProfileCanon true 49 14 7 ivs_g14_7_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_49) (mask := mask_g14_7_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_86.symm)
    (by intro i hi; unfold mask_g14_7_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_49_86.symm)
    (by decide +kernel)

private theorem hst_g14_7_50_13 : statsWU 167 66 29 = (153900, 15278755, 6480935, 1765491875) := groupStats_167_66_29
private def ivs_g14_7_50 : List AQInterval := [⟨13, 196, 1, 6515817, 6950000, 10646466726, 10385913597, 0⟩]
private def mask_g14_7_50 (i : Nat) : Bool := (i == 13)
private def pSt_g14_7_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (153900, 15278755, 6480935, 1765491875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_50 : checkProfileCanon true 50 14 7 ivs_g14_7_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_50) (mask := mask_g14_7_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_13.symm)
    (by intro i hi; unfold mask_g14_7_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_50_13.symm)
    (by decide +kernel)

theorem groupHi_14_7_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 7 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g14_7_7, hpr_g14_7_7⟩
  | 8 => exact ⟨ivs_g14_7_8, hpr_g14_7_8⟩
  | 9 => exact ⟨ivs_g14_7_9, hpr_g14_7_9⟩
  | 10 => exact ⟨ivs_g14_7_10, hpr_g14_7_10⟩
  | 11 => exact ⟨ivs_g14_7_11, hpr_g14_7_11⟩
  | 12 => exact ⟨ivs_g14_7_12, hpr_g14_7_12⟩
  | 13 => exact ⟨ivs_g14_7_13, hpr_g14_7_13⟩
  | 14 => exact ⟨ivs_g14_7_14, hpr_g14_7_14⟩
  | 15 => exact ⟨ivs_g14_7_15, hpr_g14_7_15⟩
  | 16 => exact ⟨ivs_g14_7_16, hpr_g14_7_16⟩
  | 17 => exact ⟨ivs_g14_7_17, hpr_g14_7_17⟩
  | 18 => exact ⟨ivs_g14_7_18, hpr_g14_7_18⟩
  | 19 => exact ⟨ivs_g14_7_19, hpr_g14_7_19⟩
  | 20 => exact ⟨ivs_g14_7_20, hpr_g14_7_20⟩
  | 21 => exact ⟨ivs_g14_7_21, hpr_g14_7_21⟩
  | 22 => exact ⟨ivs_g14_7_22, hpr_g14_7_22⟩
  | 23 => exact ⟨ivs_g14_7_23, hpr_g14_7_23⟩
  | 24 => exact ⟨ivs_g14_7_24, hpr_g14_7_24⟩
  | 25 => exact ⟨ivs_g14_7_25, hpr_g14_7_25⟩
  | 26 => exact ⟨ivs_g14_7_26, hpr_g14_7_26⟩
  | 27 => exact ⟨ivs_g14_7_27, hpr_g14_7_27⟩
  | 28 => exact ⟨ivs_g14_7_28, hpr_g14_7_28⟩
  | 29 => exact ⟨ivs_g14_7_29, hpr_g14_7_29⟩
  | 30 => exact ⟨ivs_g14_7_30, hpr_g14_7_30⟩
  | 31 => exact ⟨ivs_g14_7_31, hpr_g14_7_31⟩
  | 32 => exact ⟨ivs_g14_7_32, hpr_g14_7_32⟩
  | 33 => exact ⟨ivs_g14_7_33, hpr_g14_7_33⟩
  | 34 => exact ⟨ivs_g14_7_34, hpr_g14_7_34⟩
  | 35 => exact ⟨ivs_g14_7_35, hpr_g14_7_35⟩
  | 36 => exact ⟨ivs_g14_7_36, hpr_g14_7_36⟩
  | 37 => exact ⟨ivs_g14_7_37, hpr_g14_7_37⟩
  | 38 => exact ⟨ivs_g14_7_38, hpr_g14_7_38⟩
  | 39 => exact ⟨ivs_g14_7_39, hpr_g14_7_39⟩
  | 40 => exact ⟨ivs_g14_7_40, hpr_g14_7_40⟩
  | 41 => exact ⟨ivs_g14_7_41, hpr_g14_7_41⟩
  | 42 => exact ⟨ivs_g14_7_42, hpr_g14_7_42⟩
  | 43 => exact ⟨ivs_g14_7_43, hpr_g14_7_43⟩
  | 44 => exact ⟨ivs_g14_7_44, hpr_g14_7_44⟩
  | 45 => exact ⟨ivs_g14_7_45, hpr_g14_7_45⟩
  | 46 => exact ⟨ivs_g14_7_46, hpr_g14_7_46⟩
  | 47 => exact ⟨ivs_g14_7_47, hpr_g14_7_47⟩
  | 48 => exact ⟨ivs_g14_7_48, hpr_g14_7_48⟩
  | 49 => exact ⟨ivs_g14_7_49, hpr_g14_7_49⟩
  | 50 => exact ⟨ivs_g14_7_50, hpr_g14_7_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
