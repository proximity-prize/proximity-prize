import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup37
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

private abbrev pB_g14_6_5 := baseRank_74_37
private abbrev pT_g14_6_5 := tailRank_74_37
private theorem hpT_g14_6_5 : buildWUTables 74 37 = (pB_g14_6_5, pT_g14_6_5) := rank_eq_74_37
private abbrev pB_g14_6_14 := baseRank_65_30
private abbrev pT_g14_6_14 := tailRank_65_30
private theorem hpT_g14_6_14 : buildWUTables 65 30 = (pB_g14_6_14, pT_g14_6_14) := rank_eq_65_30
private abbrev pB_g14_6_36 := baseRank_86_41
private abbrev pT_g14_6_36 := tailRank_86_41
private theorem hpT_g14_6_36 : buildWUTables 86 41 = (pB_g14_6_36, pT_g14_6_36) := rank_eq_86_41
private abbrev pB_g14_6_39 := baseRank_49_22
private abbrev pT_g14_6_39 := tailRank_49_22
private theorem hpT_g14_6_39 : buildWUTables 49 22 = (pB_g14_6_39, pT_g14_6_39) := rank_eq_49_22
private abbrev pB_g14_6_42 := baseRank_89_41
private abbrev pT_g14_6_42 := tailRank_89_41
private theorem hpT_g14_6_42 : buildWUTables 89 41 = (pB_g14_6_42, pT_g14_6_42) := rank_eq_89_41
private abbrev pB_g14_6_49 := baseRank_104_48
private abbrev pT_g14_6_49 := tailRank_104_48
private theorem hpT_g14_6_49 : buildWUTables 104 48 = (pB_g14_6_49, pT_g14_6_49) := rank_eq_104_48
private abbrev pB_g14_6_51 := baseRank_79_37
private abbrev pT_g14_6_51 := tailRank_79_37
private theorem hpT_g14_6_51 : buildWUTables 79 37 = (pB_g14_6_51, pT_g14_6_51) := rank_eq_79_37
private abbrev pB_g14_6_55 := baseRank_57_25
private abbrev pT_g14_6_55 := tailRank_57_25
private theorem hpT_g14_6_55 : buildWUTables 57 25 = (pB_g14_6_55, pT_g14_6_55) := rank_eq_57_25
private abbrev pB_g14_6_61 := baseRank_108_49
private abbrev pT_g14_6_61 := tailRank_108_49
private theorem hpT_g14_6_61 : buildWUTables 108 49 = (pB_g14_6_61, pT_g14_6_61) := rank_eq_108_49
private abbrev pB_g14_6_86 := baseRank_61_28
private abbrev pT_g14_6_86 := tailRank_61_28
private theorem hpT_g14_6_86 : buildWUTables 61 28 = (pB_g14_6_86, pT_g14_6_86) := rank_eq_61_28
private def pTbl_g14_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g14_6_5, pT_g14_6_5)
  | 14 => (pB_g14_6_14, pT_g14_6_14)
  | 36 => (pB_g14_6_36, pT_g14_6_36)
  | 39 => (pB_g14_6_39, pT_g14_6_39)
  | 42 => (pB_g14_6_42, pT_g14_6_42)
  | 49 => (pB_g14_6_49, pT_g14_6_49)
  | 51 => (pB_g14_6_51, pT_g14_6_51)
  | 55 => (pB_g14_6_55, pT_g14_6_55)
  | 61 => (pB_g14_6_61, pT_g14_6_61)
  | 86 => (pB_g14_6_86, pT_g14_6_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_6_8_14 : statsWU 266 65 30 = (261702, 38954166, 11058010, 7022081436) := groupStats_266_65_30
private def ivs_g14_6_8 : List AQInterval := [⟨14, 224, 2, 1010835, 4692899, 9654175508, 9253251977, 0⟩, ⟨14, 204, 1, 4692900, 6950000, 0, 0, 0⟩]
private def mask_g14_6_8 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261702, 38954166, 11058010, 7022081436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_8 : checkProfileCanon true 8 14 6 ivs_g14_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_8) (mask := mask_g14_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_8_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_9_14 : statsWU 265 65 30 = (260586, 38657310, 11009960, 6943117740) := groupStats_265_65_30
private def ivs_g14_6_9 : List AQInterval := [⟨14, 225, 2, 1141906, 4797735, 1459272416, 1086759738, 0⟩, ⟨14, 204, 1, 4797736, 6950000, 0, 0, 0⟩]
private def mask_g14_6_9 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260586, 38657310, 11009960, 6943117740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_9 : checkProfileCanon true 9 14 6 ivs_g14_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_9) (mask := mask_g14_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_9_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_10_14 : statsWU 264 65 30 = (259470, 38361570, 10961910, 6864746640) := groupStats_264_65_30
private def ivs_g14_6_10 : List AQInterval := [⟨14, 228, 2, 1272977, 4882018, 685593724, 313962840, 0⟩, ⟨14, 205, 1, 4882019, 6950000, 0, 0, 0⟩]
private def mask_g14_6_10 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259470, 38361570, 10961910, 6864746640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_10 : checkProfileCanon true 10 14 6 ivs_g14_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_10) (mask := mask_g14_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_10_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_11_14 : statsWU 263 65 30 = (258354, 38066946, 10913860, 6786965904) := groupStats_263_65_30
private def ivs_g14_6_11 : List AQInterval := [⟨14, 231, 2, 1404048, 4884047, 2283236624, 1885817823, 0⟩, ⟨14, 205, 1, 4884048, 6950000, 0, 0, 0⟩]
private def mask_g14_6_11 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258354, 38066946, 10913860, 6786965904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_11 : checkProfileCanon true 11 14 6 ivs_g14_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_11) (mask := mask_g14_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_11_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_12_14 : statsWU 262 65 30 = (257238, 37773438, 10865810, 6709773300) := groupStats_262_65_30
private def ivs_g14_6_12 : List AQInterval := [⟨14, 233, 2, 1535119, 4874908, 381013489, 22179828, 0⟩, ⟨14, 205, 1, 4874909, 6950000, 0, 0, 0⟩]
private def mask_g14_6_12 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257238, 37773438, 10865810, 6709773300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_12 : checkProfileCanon true 12 14 6 ivs_g14_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_12) (mask := mask_g14_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_12_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_13_14 : statsWU 261 65 30 = (256122, 37481046, 10817760, 6633166596) := groupStats_261_65_30
private def ivs_g14_6_13 : List AQInterval := [⟨14, 235, 2, 1666190, 4733236, 0, 0, 0⟩, ⟨14, 204, 1, 4733237, 6950000, 0, 0, 0⟩]
private def mask_g14_6_13 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256122, 37481046, 10817760, 6633166596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_13 : checkProfileCanon true 13 14 6 ivs_g14_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_13) (mask := mask_g14_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_13_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_14_14 : statsWU 260 65 30 = (255006, 37189770, 10769710, 6557143560) := groupStats_260_65_30
private def ivs_g14_6_14 : List AQInterval := [⟨14, 232, 2, 1797261, 4473402, 0, 0, 0⟩, ⟨14, 202, 1, 4473403, 6950000, 0, 0, 0⟩]
private def mask_g14_6_14 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255006, 37189770, 10769710, 6557143560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_14 : checkProfileCanon true 14 14 6 ivs_g14_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_14) (mask := mask_g14_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_14_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_15_14 : statsWU 259 65 30 = (253890, 36899610, 10721660, 6481701960) := groupStats_259_65_30
private def ivs_g14_6_15 : List AQInterval := [⟨14, 227, 2, 1928332, 4081831, 0, 0, 0⟩, ⟨14, 200, 1, 4081832, 6950000, 16622111259, 16510384233, 0⟩]
private def mask_g14_6_15 (i : Nat) : Bool := (i == 14)
private def pSt_g14_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (253890, 36899610, 10721660, 6481701960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_15 : checkProfileCanon true 15 14 6 ivs_g14_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_15) (mask := mask_g14_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_14.symm)
    (by intro i hi; unfold mask_g14_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_15_14.symm)
    (by decide +kernel)

private theorem hst_g14_6_16_5 : statsWU 268 74 37 = (335008, 50915079, 16125414, 9280948639) := groupStats_268_74_37
private def ivs_g14_6_16 : List AQInterval := [⟨5, 239, 2, 2059403, 4452205, 37308489208, 36578426232, 0⟩, ⟨5, 210, 1, 4452206, 6950000, 101312440781, 101160953620, 0⟩]
private def mask_g14_6_16 (i : Nat) : Bool := (i == 5)
private def pSt_g14_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335008, 50915079, 16125414, 9280948639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_16 : checkProfileCanon true 16 14 6 ivs_g14_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_16) (mask := mask_g14_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_5.symm)
    (by intro i hi; unfold mask_g14_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_16_5.symm)
    (by decide +kernel)

private theorem hst_g14_6_17_5 : statsWU 267 74 37 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_37
private def ivs_g14_6_17 : List AQInterval := [⟨5, 241, 2, 2190474, 4607094, 28060204395, 27409216825, 0⟩, ⟨5, 211, 1, 4607095, 6950000, 90396761457, 90244778525, 0⟩]
private def mask_g14_6_17 (i : Nat) : Bool := (i == 5)
private def pSt_g14_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_17 : checkProfileCanon true 17 14 6 ivs_g14_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_17) (mask := mask_g14_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_5.symm)
    (by intro i hi; unfold mask_g14_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_17_5.symm)
    (by decide +kernel)

private theorem hst_g14_6_18_5 : statsWU 266 74 37 = (332120, 50142539, 15983408, 9074293467) := groupStats_266_74_37
private def ivs_g14_6_18 : List AQInterval := [⟨5, 243, 2, 2321545, 4746747, 19756008039, 19170868309, 0⟩, ⟨5, 212, 1, 4746748, 6950000, 82236796627, 82082288196, 0⟩]
private def mask_g14_6_18 (i : Nat) : Bool := (i == 5)
private def pSt_g14_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_18 : checkProfileCanon true 18 14 6 ivs_g14_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_18) (mask := mask_g14_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_5.symm)
    (by intro i hi; unfold mask_g14_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_18_5.symm)
    (by decide +kernel)

private theorem hst_g14_6_19_51 : statsWU 281 79 37 = (396245, 63274199, 20317878, 12099893367) := groupStats_281_79_37
private def ivs_g14_6_19 : List AQInterval := [⟨51, 252, 2, 2452616, 4375355, 84409173193, 83015113080, 0⟩, ⟨51, 274, 2, 4375356, 6414894, 0, 0, 0⟩, ⟨51, 232, 1, 6414895, 6950000, 0, 0, 0⟩]
private def mask_g14_6_19 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396245, 63274199, 20317878, 12099893367)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_19 : checkProfileCanon true 19 14 6 ivs_g14_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_19) (mask := mask_g14_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_19_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_20_51 : statsWU 280 79 37 = (394611, 62815045, 20232245, 11970871093) := groupStats_280_79_37
private def ivs_g14_6_20 : List AQInterval := [⟨51, 255, 2, 2583687, 4659909, 69789987739, 68645537310, 0⟩, ⟨51, 228, 1, 4659910, 6950000, 206001745909, 205591512895, 0⟩]
private def mask_g14_6_20 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394611, 62815045, 20232245, 11970871093)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_20 : checkProfileCanon true 20 14 6 ivs_g14_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_20) (mask := mask_g14_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_20_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_21_51 : statsWU 279 79 37 = (392977, 62357525, 20146612, 11842765493) := groupStats_279_79_37
private def ivs_g14_6_21 : List AQInterval := [⟨51, 257, 2, 2714758, 4883675, 54410855906, 53446331149, 0⟩, ⟨51, 227, 1, 4883676, 6950000, 187769069759, 187455339843, 0⟩]
private def mask_g14_6_21 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392977, 62357525, 20146612, 11842765493)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_21 : checkProfileCanon true 21 14 6 ivs_g14_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_21) (mask := mask_g14_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_21_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_22_51 : statsWU 278 79 37 = (391343, 61901639, 20060979, 11715573299) := groupStats_278_79_37
private def ivs_g14_6_22 : List AQInterval := [⟨51, 259, 2, 2845829, 5068771, 41739367895, 40910147585, 0⟩, ⟨51, 227, 1, 5068772, 6950000, 174539357751, 174243331344, 0⟩]
private def mask_g14_6_22 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391343, 61901639, 20060979, 11715573299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_22 : checkProfileCanon true 22 14 6 ivs_g14_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_22) (mask := mask_g14_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_22_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_23_51 : statsWU 277 79 37 = (389709, 61447387, 19975346, 11589291243) := groupStats_277_79_37
private def ivs_g14_6_23 : List AQInterval := [⟨51, 261, 2, 2976900, 5227469, 31002647635, 30205265250, 0⟩, ⟨51, 227, 1, 5227470, 6950000, 171453539140, 171172224198, 0⟩]
private def mask_g14_6_23 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389709, 61447387, 19975346, 11589291243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_23 : checkProfileCanon true 23 14 6 ivs_g14_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_23) (mask := mask_g14_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_23_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_24_51 : statsWU 276 79 37 = (388075, 60994769, 19889713, 11463916057) := groupStats_276_79_37
private def ivs_g14_6_24 : List AQInterval := [⟨51, 262, 2, 3107971, 5365939, 16517654153, 15812493494, 0⟩, ⟨51, 228, 1, 5365940, 6950000, 154859224244, 154578845754, 0⟩]
private def mask_g14_6_24 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388075, 60994769, 19889713, 11463916057)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_24 : checkProfileCanon true 24 14 6 ivs_g14_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_24) (mask := mask_g14_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_24_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_25_51 : statsWU 275 79 37 = (386441, 60543785, 19804080, 11339444473) := groupStats_275_79_37
private def ivs_g14_6_25 : List AQInterval := [⟨51, 264, 2, 3239042, 5493068, 8081597666, 7452045536, 0⟩, ⟨51, 228, 1, 5493069, 6950000, 160793724609, 160490063082, 0⟩]
private def mask_g14_6_25 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386441, 60543785, 19804080, 11339444473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_25 : checkProfileCanon true 25 14 6 ivs_g14_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_25) (mask := mask_g14_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_25_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_26_51 : statsWU 274 79 37 = (384807, 60094435, 19718447, 11215873223) := groupStats_274_79_37
private def ivs_g14_6_26 : List AQInterval := [⟨51, 266, 2, 3370113, 5606348, 246556226, 0, 0⟩, ⟨51, 229, 1, 5606349, 6950000, 148155687673, 147853416433, 0⟩]
private def mask_g14_6_26 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384807, 60094435, 19718447, 11215873223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_26 : checkProfileCanon true 26 14 6 ivs_g14_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_26) (mask := mask_g14_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_26_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_27_51 : statsWU 273 79 37 = (383173, 59646719, 19632814, 11093199039) := groupStats_273_79_37
private def ivs_g14_6_27 : List AQInterval := [⟨51, 269, 2, 3501184, 5663311, 0, 0, 0⟩, ⟨51, 230, 1, 5663312, 6950000, 152070233446, 151719450626, 0⟩]
private def mask_g14_6_27 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383173, 59646719, 19632814, 11093199039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_27 : checkProfileCanon true 27 14 6 ivs_g14_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_27) (mask := mask_g14_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_27_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_28_51 : statsWU 272 79 37 = (381539, 59200637, 19547181, 10971418653) := groupStats_272_79_37
private def ivs_g14_6_28 : List AQInterval := [⟨51, 272, 2, 3632255, 5613656, 1227852381, 683816352, 0⟩, ⟨51, 233, 1, 5613657, 6950000, 165011715682, 164589605942, 0⟩]
private def mask_g14_6_28 (i : Nat) : Bool := (i == 51)
private def pSt_g14_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381539, 59200637, 19547181, 10971418653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_28 : checkProfileCanon true 28 14 6 ivs_g14_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_28) (mask := mask_g14_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_51.symm)
    (by intro i hi; unfold mask_g14_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_28_51.symm)
    (by decide +kernel)

private theorem hst_g14_6_29_36 : statsWU 276 86 41 = (452088, 71795857, 25195436, 13537536397) := groupStats_276_86_41
private def ivs_g14_6_29 : List AQInterval := [⟨36, 272, 2, 3763326, 5742561, 43520598567, 42634315430, 0⟩, ⟨36, 289, 2, 5742562, 6950000, 0, 0, 0⟩]
private def mask_g14_6_29 (i : Nat) : Bool := (i == 36)
private def pSt_g14_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452088, 71795857, 25195436, 13537536397)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_29 : checkProfileCanon true 29 14 6 ivs_g14_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_29) (mask := mask_g14_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_36.symm)
    (by intro i hi; unfold mask_g14_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_29_36.symm)
    (by decide +kernel)

private theorem hst_g14_6_30_36 : statsWU 275 86 41 = (450156, 71262625, 25085095, 13390364365) := groupStats_275_86_41
private def ivs_g14_6_30 : List AQInterval := [⟨36, 274, 2, 3894397, 5934718, 28120878866, 27355935043, 0⟩, ⟨36, 238, 1, 5934719, 6950000, 196608027767, 196144948065, 0⟩]
private def mask_g14_6_30 (i : Nat) : Bool := (i == 36)
private def pSt_g14_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450156, 71262625, 25085095, 13390364365)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_30 : checkProfileCanon true 30 14 6 ivs_g14_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_30) (mask := mask_g14_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_36.symm)
    (by intro i hi; unfold mask_g14_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_30_36.symm)
    (by decide +kernel)

private theorem hst_g14_6_31_36 : statsWU 274 86 41 = (448224, 70731325, 24974754, 13244256865) := groupStats_274_86_41
private def ivs_g14_6_31 : List AQInterval := [⟨36, 276, 2, 4025468, 6095283, 15092917341, 14342424975, 0⟩, ⟨36, 237, 1, 6095284, 6950000, 192246950691, 191720818808, 0⟩]
private def mask_g14_6_31 (i : Nat) : Bool := (i == 36)
private def pSt_g14_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448224, 70731325, 24974754, 13244256865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_31 : checkProfileCanon true 31 14 6 ivs_g14_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_31) (mask := mask_g14_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_36.symm)
    (by intro i hi; unfold mask_g14_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_31_36.symm)
    (by decide +kernel)

private theorem hst_g14_6_32_36 : statsWU 273 86 41 = (446292, 70201957, 24864413, 13099210033) := groupStats_273_86_41
private def ivs_g14_6_32 : List AQInterval := [⟨36, 278, 2, 4156539, 6235296, 3545656218, 2881260520, 0⟩, ⟨36, 237, 1, 6235297, 6950000, 181564232527, 181079401059, 0⟩]
private def mask_g14_6_32 (i : Nat) : Bool := (i == 36)
private def pSt_g14_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446292, 70201957, 24864413, 13099210033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_32 : checkProfileCanon true 32 14 6 ivs_g14_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_32) (mask := mask_g14_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_36.symm)
    (by intro i hi; unfold mask_g14_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_32_36.symm)
    (by decide +kernel)

private theorem hst_g14_6_33_36 : statsWU 272 86 41 = (444360, 69674521, 24754072, 12955220005) := groupStats_272_86_41
private def ivs_g14_6_33 : List AQInterval := [⟨36, 281, 2, 4287610, 6291047, 1480591558, 819225223, 0⟩, ⟨36, 238, 1, 6291048, 6950000, 185262801966, 184684961558, 0⟩]
private def mask_g14_6_33 (i : Nat) : Bool := (i == 36)
private def pSt_g14_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444360, 69674521, 24754072, 12955220005)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_33 : checkProfileCanon true 33 14 6 ivs_g14_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_33) (mask := mask_g14_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_36.symm)
    (by intro i hi; unfold mask_g14_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_33_36.symm)
    (by decide +kernel)

private theorem hst_g14_6_34_5 : statsWU 250 74 37 = (309016, 44170155, 14847360, 7529941243) := groupStats_250_74_37
private theorem hst_g14_6_34_36 : statsWU 271 86 41 = (442428, 69149017, 24643731, 12812282917) := groupStats_271_86_41
private def ivs_g14_6_34 : List AQInterval := [⟨36, 282, 2, 4418681, 6164864, 0, 0, 0⟩, ⟨5, 220, 1, 6164865, 6950000, 71675227784, 71416611179, 0⟩]
private def mask_g14_6_34 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g14_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (309016, 44170155, 14847360, 7529941243)
  | 36 => (442428, 69149017, 24643731, 12812282917)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_34 : checkProfileCanon true 34 14 6 ivs_g14_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_34) (mask := mask_g14_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_5.symm | inr hi => subst hi; exact hpT_g14_6_36.symm)
    (by intro i hi; unfold mask_g14_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_34_5.symm | inr hi => subst hi; exact hst_g14_6_34_36.symm)
    (by decide +kernel)

private theorem hst_g14_6_35_36 : statsWU 270 86 41 = (440496, 68625445, 24533390, 12670394905) := groupStats_270_86_41
private theorem hst_g14_6_35_55 : statsWU 175 57 25 = (126555, 12813944, 4631263, 1536138604) := groupStats_175_57_25
private def ivs_g14_6_35 : List AQInterval := [⟨36, 277, 2, 4549752, 5659335, 0, 0, 0⟩, ⟨55, 178, 1, 5659336, 6950000, 0, 0, 0⟩]
private def mask_g14_6_35 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g14_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440496, 68625445, 24533390, 12670394905)
  | 55 => (126555, 12813944, 4631263, 1536138604)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_35 : checkProfileCanon true 35 14 6 ivs_g14_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_35) (mask := mask_g14_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_36.symm | inr hi => subst hi; exact hpT_g14_6_55.symm)
    (by intro i hi; unfold mask_g14_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_35_36.symm | inr hi => subst hi; exact hst_g14_6_35_55.symm)
    (by decide +kernel)

private theorem hst_g14_6_36_36 : statsWU 269 86 41 = (438564, 68103805, 24423049, 12529552105) := groupStats_269_86_41
private theorem hst_g14_6_36_39 : statsWU 181 49 22 = (101430, 10386754, 3211628, 1278831372) := groupStats_181_49_22
private def ivs_g14_6_36 : List AQInterval := [⟨36, 279, 2, 4680823, 5227433, 0, 0, 0⟩, ⟨39, 180, 1, 5227434, 6950000, 0, 0, 0⟩]
private def mask_g14_6_36 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g14_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (438564, 68103805, 24423049, 12529552105)
  | 39 => (101430, 10386754, 3211628, 1278831372)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_36 : checkProfileCanon true 36 14 6 ivs_g14_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_36) (mask := mask_g14_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_36.symm | inr hi => subst hi; exact hpT_g14_6_39.symm)
    (by intro i hi; unfold mask_g14_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_36_36.symm | inr hi => subst hi; exact hst_g14_6_36_39.symm)
    (by decide +kernel)

private theorem hst_g14_6_37_42 : statsWU 318 89 41 = (564921, 102034954, 32618306, 22074321346) := groupStats_318_89_41
private def ivs_g14_6_37 : List AQInterval := [⟨42, 306, 2, 4811894, 6950000, 14229861318, 13453370157, 0⟩]
private def mask_g14_6_37 (i : Nat) : Bool := (i == 42)
private def pSt_g14_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (564921, 102034954, 32618306, 22074321346)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_37 : checkProfileCanon true 37 14 6 ivs_g14_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_37) (mask := mask_g14_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_42.symm)
    (by intro i hi; unfold mask_g14_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_37_42.symm)
    (by decide +kernel)

private theorem hst_g14_6_38_42 : statsWU 317 89 41 = (562863, 101380510, 32496877, 21866208154) := groupStats_317_89_41
private def ivs_g14_6_38 : List AQInterval := [⟨42, 307, 2, 4942965, 6950000, 6605822224, 5837961689, 0⟩]
private def mask_g14_6_38 (i : Nat) : Bool := (i == 42)
private def pSt_g14_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (562863, 101380510, 32496877, 21866208154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_38 : checkProfileCanon true 38 14 6 ivs_g14_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_38) (mask := mask_g14_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_42.symm)
    (by intro i hi; unfold mask_g14_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_38_42.symm)
    (by decide +kernel)

private theorem hst_g14_6_39_42 : statsWU 316 89 41 = (560805, 100728124, 32375448, 21659401792) := groupStats_316_89_41
private def ivs_g14_6_39 : List AQInterval := [⟨42, 308, 2, 5074036, 6950000, 0, 0, 0⟩]
private def mask_g14_6_39 (i : Nat) : Bool := (i == 42)
private def pSt_g14_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (560805, 100728124, 32375448, 21659401792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_39 : checkProfileCanon true 39 14 6 ivs_g14_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_39) (mask := mask_g14_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_42.symm)
    (by intro i hi; unfold mask_g14_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_39_42.symm)
    (by decide +kernel)

private theorem hst_g14_6_40_42 : statsWU 315 89 41 = (558747, 100077796, 32254019, 21453898144) := groupStats_315_89_41
private def ivs_g14_6_40 : List AQInterval := [⟨42, 309, 2, 5205107, 6950000, 1043328039, 300949838, 0⟩]
private def mask_g14_6_40 (i : Nat) : Bool := (i == 42)
private def pSt_g14_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (558747, 100077796, 32254019, 21453898144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_40 : checkProfileCanon true 40 14 6 ivs_g14_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_40) (mask := mask_g14_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_42.symm)
    (by intro i hi; unfold mask_g14_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_40_42.symm)
    (by decide +kernel)

private theorem hst_g14_6_41_49 : statsWU 279 104 48 = (636804, 104733776, 42613732, 20133102164) := groupStats_279_104_48
private def ivs_g14_6_41 : List AQInterval := [⟨49, 296, 2, 5336178, 6950000, 55709307856, 51776320207, 0⟩]
private def mask_g14_6_41 (i : Nat) : Bool := (i == 49)
private def pSt_g14_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (636804, 104733776, 42613732, 20133102164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_41 : checkProfileCanon true 41 14 6 ivs_g14_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_41) (mask := mask_g14_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_49.symm)
    (by intro i hi; unfold mask_g14_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_41_49.symm)
    (by decide +kernel)

private theorem hst_g14_6_42_49 : statsWU 278 104 48 = (634011, 103954529, 42421064, 19915692251) := groupStats_278_104_48
private def ivs_g14_6_42 : List AQInterval := [⟨49, 295, 2, 5467249, 6950000, 17040317501, 16156325205, 0⟩]
private def mask_g14_6_42 (i : Nat) : Bool := (i == 49)
private def pSt_g14_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (634011, 103954529, 42421064, 19915692251)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_42 : checkProfileCanon true 42 14 6 ivs_g14_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_42) (mask := mask_g14_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_49.symm)
    (by intro i hi; unfold mask_g14_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_42_49.symm)
    (by decide +kernel)

private theorem hst_g14_6_43_61 : statsWU 293 108 49 = (720000, 124157750, 49997500, 25047999250) := groupStats_293_108_49
private def ivs_g14_6_43 : List AQInterval := [⟨61, 307, 2, 5598320, 6950000, 61546108620, 59670466767, 0⟩]
private def mask_g14_6_43 (i : Nat) : Bool := (i == 61)
private def pSt_g14_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (720000, 124157750, 49997500, 25047999250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_43 : checkProfileCanon true 43 14 6 ivs_g14_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_43) (mask := mask_g14_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_61.symm)
    (by intro i hi; unfold mask_g14_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_43_61.symm)
    (by decide +kernel)

private theorem hst_g14_6_44_61 : statsWU 292 108 49 = (717000, 123278750, 49782825, 24790452250) := groupStats_292_108_49
private def ivs_g14_6_44 : List AQInterval := [⟨61, 306, 2, 5729391, 6950000, 39044848557, 37780004174, 0⟩]
private def mask_g14_6_44 (i : Nat) : Bool := (i == 61)
private def pSt_g14_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (717000, 123278750, 49782825, 24790452250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_44 : checkProfileCanon true 44 14 6 ivs_g14_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_44) (mask := mask_g14_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_61.symm)
    (by intro i hi; unfold mask_g14_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_44_61.symm)
    (by decide +kernel)

private theorem hst_g14_6_45_61 : statsWU 291 108 49 = (714000, 122402750, 49568150, 24534660250) := groupStats_291_108_49
private def ivs_g14_6_45 : List AQInterval := [⟨61, 306, 2, 5860462, 6950000, 14889202144, 13966481520, 0⟩]
private def mask_g14_6_45 (i : Nat) : Bool := (i == 61)
private def pSt_g14_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (714000, 122402750, 49568150, 24534660250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_45 : checkProfileCanon true 45 14 6 ivs_g14_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_45) (mask := mask_g14_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_61.symm)
    (by intro i hi; unfold mask_g14_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_45_61.symm)
    (by decide +kernel)

private theorem hst_g14_6_46_61 : statsWU 290 108 49 = (711000, 121529750, 49353475, 24280617250) := groupStats_290_108_49
private def ivs_g14_6_46 : List AQInterval := [⟨61, 306, 2, 5991533, 6950000, 8865167255, 8093348951, 0⟩]
private def mask_g14_6_46 (i : Nat) : Bool := (i == 61)
private def pSt_g14_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (711000, 121529750, 49353475, 24280617250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_46 : checkProfileCanon true 46 14 6 ivs_g14_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_46) (mask := mask_g14_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_61.symm)
    (by intro i hi; unfold mask_g14_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_46_61.symm)
    (by decide +kernel)

private theorem hst_g14_6_47_61 : statsWU 289 108 49 = (708000, 120659750, 49138800, 24028317250) := groupStats_289_108_49
private def ivs_g14_6_47 : List AQInterval := [⟨61, 307, 2, 6122604, 6950000, 0, 0, 0⟩]
private def mask_g14_6_47 (i : Nat) : Bool := (i == 61)
private def pSt_g14_6_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (708000, 120659750, 49138800, 24028317250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_47 : checkProfileCanon true 47 14 6 ivs_g14_6_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_47) (mask := mask_g14_6_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_61.symm)
    (by intro i hi; unfold mask_g14_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_47_61.symm)
    (by decide +kernel)

private theorem hst_g14_6_48_55 : statsWU 162 57 25 = (115401, 10928918, 4211974, 1217413054) := groupStats_162_57_25
private def ivs_g14_6_48 : List AQInterval := [⟨55, 189, 1, 6253675, 6950000, 369645203, 338565336, 0⟩]
private def mask_g14_6_48 (i : Nat) : Bool := (i == 55)
private def pSt_g14_6_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (115401, 10928918, 4211974, 1217413054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_48 : checkProfileCanon true 48 14 6 ivs_g14_6_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_48) (mask := mask_g14_6_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_55.symm)
    (by intro i hi; unfold mask_g14_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_48_55.symm)
    (by decide +kernel)

private theorem hst_g14_6_49_86 : statsWU 168 61 28 = (136561, 13471718, 5350732, 1558569214) := groupStats_168_61_28
private def ivs_g14_6_49 : List AQInterval := [⟨86, 194, 1, 6384746, 6950000, 5001893829, 4879902151, 0⟩]
private def mask_g14_6_49 (i : Nat) : Bool := (i == 86)
private def pSt_g14_6_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (136561, 13471718, 5350732, 1558569214)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_49 : checkProfileCanon true 49 14 6 ivs_g14_6_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_49) (mask := mask_g14_6_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_86.symm)
    (by intro i hi; unfold mask_g14_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_49_86.symm)
    (by decide +kernel)

private theorem hst_g14_6_50_86 : statsWU 167 61 28 = (135575, 13306070, 5310915, 1530740350) := groupStats_167_61_28
private def ivs_g14_6_50 : List AQInterval := [⟨86, 193, 1, 6515817, 6950000, 3677409493, 3573266800, 0⟩]
private def mask_g14_6_50 (i : Nat) : Bool := (i == 86)
private def pSt_g14_6_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (135575, 13306070, 5310915, 1530740350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_50 : checkProfileCanon true 50 14 6 ivs_g14_6_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_50) (mask := mask_g14_6_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_86.symm)
    (by intro i hi; unfold mask_g14_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_50_86.symm)
    (by decide +kernel)

theorem groupHi_14_6_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g14_6_8, hpr_g14_6_8⟩
  | 9 => exact ⟨ivs_g14_6_9, hpr_g14_6_9⟩
  | 10 => exact ⟨ivs_g14_6_10, hpr_g14_6_10⟩
  | 11 => exact ⟨ivs_g14_6_11, hpr_g14_6_11⟩
  | 12 => exact ⟨ivs_g14_6_12, hpr_g14_6_12⟩
  | 13 => exact ⟨ivs_g14_6_13, hpr_g14_6_13⟩
  | 14 => exact ⟨ivs_g14_6_14, hpr_g14_6_14⟩
  | 15 => exact ⟨ivs_g14_6_15, hpr_g14_6_15⟩
  | 16 => exact ⟨ivs_g14_6_16, hpr_g14_6_16⟩
  | 17 => exact ⟨ivs_g14_6_17, hpr_g14_6_17⟩
  | 18 => exact ⟨ivs_g14_6_18, hpr_g14_6_18⟩
  | 19 => exact ⟨ivs_g14_6_19, hpr_g14_6_19⟩
  | 20 => exact ⟨ivs_g14_6_20, hpr_g14_6_20⟩
  | 21 => exact ⟨ivs_g14_6_21, hpr_g14_6_21⟩
  | 22 => exact ⟨ivs_g14_6_22, hpr_g14_6_22⟩
  | 23 => exact ⟨ivs_g14_6_23, hpr_g14_6_23⟩
  | 24 => exact ⟨ivs_g14_6_24, hpr_g14_6_24⟩
  | 25 => exact ⟨ivs_g14_6_25, hpr_g14_6_25⟩
  | 26 => exact ⟨ivs_g14_6_26, hpr_g14_6_26⟩
  | 27 => exact ⟨ivs_g14_6_27, hpr_g14_6_27⟩
  | 28 => exact ⟨ivs_g14_6_28, hpr_g14_6_28⟩
  | 29 => exact ⟨ivs_g14_6_29, hpr_g14_6_29⟩
  | 30 => exact ⟨ivs_g14_6_30, hpr_g14_6_30⟩
  | 31 => exact ⟨ivs_g14_6_31, hpr_g14_6_31⟩
  | 32 => exact ⟨ivs_g14_6_32, hpr_g14_6_32⟩
  | 33 => exact ⟨ivs_g14_6_33, hpr_g14_6_33⟩
  | 34 => exact ⟨ivs_g14_6_34, hpr_g14_6_34⟩
  | 35 => exact ⟨ivs_g14_6_35, hpr_g14_6_35⟩
  | 36 => exact ⟨ivs_g14_6_36, hpr_g14_6_36⟩
  | 37 => exact ⟨ivs_g14_6_37, hpr_g14_6_37⟩
  | 38 => exact ⟨ivs_g14_6_38, hpr_g14_6_38⟩
  | 39 => exact ⟨ivs_g14_6_39, hpr_g14_6_39⟩
  | 40 => exact ⟨ivs_g14_6_40, hpr_g14_6_40⟩
  | 41 => exact ⟨ivs_g14_6_41, hpr_g14_6_41⟩
  | 42 => exact ⟨ivs_g14_6_42, hpr_g14_6_42⟩
  | 43 => exact ⟨ivs_g14_6_43, hpr_g14_6_43⟩
  | 44 => exact ⟨ivs_g14_6_44, hpr_g14_6_44⟩
  | 45 => exact ⟨ivs_g14_6_45, hpr_g14_6_45⟩
  | 46 => exact ⟨ivs_g14_6_46, hpr_g14_6_46⟩
  | 47 => exact ⟨ivs_g14_6_47, hpr_g14_6_47⟩
  | 48 => exact ⟨ivs_g14_6_48, hpr_g14_6_48⟩
  | 49 => exact ⟨ivs_g14_6_49, hpr_g14_6_49⟩
  | 50 => exact ⟨ivs_g14_6_50, hpr_g14_6_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
