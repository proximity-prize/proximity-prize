import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g14_5_5 := baseRank_74_38
private abbrev pT_g14_5_5 := tailRank_74_38
private theorem hpT_g14_5_5 : buildWUTables 74 38 = (pB_g14_5_5, pT_g14_5_5) := rank_eq_74_38
private abbrev pB_g14_5_13 := baseRank_66_31
private abbrev pT_g14_5_13 := tailRank_66_31
private theorem hpT_g14_5_13 : buildWUTables 66 31 = (pB_g14_5_13, pT_g14_5_13) := rank_eq_66_31
private abbrev pB_g14_5_14 := baseRank_65_31
private abbrev pT_g14_5_14 := tailRank_65_31
private theorem hpT_g14_5_14 : buildWUTables 65 31 = (pB_g14_5_14, pT_g14_5_14) := rank_eq_65_31
private abbrev pB_g14_5_36 := baseRank_86_42
private abbrev pT_g14_5_36 := tailRank_86_42
private theorem hpT_g14_5_36 : buildWUTables 86 42 = (pB_g14_5_36, pT_g14_5_36) := rank_eq_86_42
private abbrev pB_g14_5_42 := baseRank_89_42
private abbrev pT_g14_5_42 := tailRank_89_42
private theorem hpT_g14_5_42 : buildWUTables 89 42 = (pB_g14_5_42, pT_g14_5_42) := rank_eq_89_42
private abbrev pB_g14_5_49 := baseRank_104_49
private abbrev pT_g14_5_49 := tailRank_104_49
private theorem hpT_g14_5_49 : buildWUTables 104 49 = (pB_g14_5_49, pT_g14_5_49) := rank_eq_104_49
private abbrev pB_g14_5_51 := baseRank_79_38
private abbrev pT_g14_5_51 := tailRank_79_38
private theorem hpT_g14_5_51 : buildWUTables 79 38 = (pB_g14_5_51, pT_g14_5_51) := rank_eq_79_38
private abbrev pB_g14_5_55 := baseRank_57_26
private abbrev pT_g14_5_55 := tailRank_57_26
private theorem hpT_g14_5_55 : buildWUTables 57 26 = (pB_g14_5_55, pT_g14_5_55) := rank_eq_57_26
private abbrev pB_g14_5_61 := baseRank_108_50
private abbrev pT_g14_5_61 := tailRank_108_50
private theorem hpT_g14_5_61 : buildWUTables 108 50 = (pB_g14_5_61, pT_g14_5_61) := rank_eq_108_50
private def pTbl_g14_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g14_5_5, pT_g14_5_5)
  | 13 => (pB_g14_5_13, pT_g14_5_13)
  | 14 => (pB_g14_5_14, pT_g14_5_14)
  | 36 => (pB_g14_5_36, pT_g14_5_36)
  | 42 => (pB_g14_5_42, pT_g14_5_42)
  | 49 => (pB_g14_5_49, pT_g14_5_49)
  | 51 => (pB_g14_5_51, pT_g14_5_51)
  | 55 => (pB_g14_5_55, pT_g14_5_55)
  | 61 => (pB_g14_5_61, pT_g14_5_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_5_9_14 : statsWU 265 65 31 = (261520, 38796240, 11069264, 6968027360) := groupStats_265_65_31
private def ivs_g14_5_9 : List AQInterval := [⟨14, 225, 2, 1141906, 4788405, 8366766589, 7966737630, 0⟩, ⟨14, 204, 1, 4788406, 6950000, 0, 0, 0⟩]
private def mask_g14_5_9 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261520, 38796240, 11069264, 6968027360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_9 : checkProfileCanon true 9 14 5 ivs_g14_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_9) (mask := mask_g14_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_9_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_10_14 : statsWU 264 65 31 = (260400, 38499440, 11020960, 6889375360) := groupStats_264_65_31
private def ivs_g14_5_10 : List AQInterval := [⟨14, 227, 2, 1272977, 4892308, 3521373432, 3148281573, 0⟩, ⟨14, 205, 1, 4892309, 6950000, 0, 0, 0⟩]
private def mask_g14_5_10 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260400, 38499440, 11020960, 6889375360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_10 : checkProfileCanon true 10 14 5 ivs_g14_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_10) (mask := mask_g14_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_10_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_11_14 : statsWU 263 65 31 = (259280, 38203760, 10972656, 6811315840) := groupStats_263_65_31
private def ivs_g14_5_11 : List AQInterval := [⟨14, 229, 2, 1404048, 4959876, 0, 0, 0⟩, ⟨14, 205, 1, 4959877, 6950000, 0, 0, 0⟩]
private def mask_g14_5_11 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259280, 38203760, 10972656, 6811315840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_11 : checkProfileCanon true 11 14 5 ivs_g14_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_11) (mask := mask_g14_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_11_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_12_14 : statsWU 262 65 31 = (258160, 37909200, 10924352, 6733846560) := groupStats_262_65_31
private def ivs_g14_5_12 : List AQInterval := [⟨14, 232, 2, 1535119, 4990487, 587994804, 226199995, 0⟩, ⟨14, 205, 1, 4990488, 6950000, 0, 0, 0⟩]
private def mask_g14_5_12 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258160, 37909200, 10924352, 6733846560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_12 : checkProfileCanon true 12 14 5 ivs_g14_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_12) (mask := mask_g14_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_12_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_13_14 : statsWU 261 65 31 = (257040, 37615760, 10876048, 6656965280) := groupStats_261_65_31
private def ivs_g14_5_13 : List AQInterval := [⟨14, 234, 2, 1666190, 4941224, 0, 0, 0⟩, ⟨14, 205, 1, 4941225, 6950000, 0, 0, 0⟩]
private def mask_g14_5_13 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257040, 37615760, 10876048, 6656965280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_13 : checkProfileCanon true 13 14 5 ivs_g14_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_13) (mask := mask_g14_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_13_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_14_14 : statsWU 260 65 31 = (255920, 37323440, 10827744, 6580669760) := groupStats_260_65_31
private def ivs_g14_5_14 : List AQInterval := [⟨14, 235, 2, 1797261, 4782132, 0, 0, 0⟩, ⟨14, 204, 1, 4782133, 6950000, 0, 0, 0⟩]
private def mask_g14_5_14 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255920, 37323440, 10827744, 6580669760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_14 : checkProfileCanon true 14 14 5 ivs_g14_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_14) (mask := mask_g14_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_14_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_15_14 : statsWU 259 65 31 = (254800, 37032240, 10779440, 6504957760) := groupStats_259_65_31
private def ivs_g14_5_15 : List AQInterval := [⟨14, 232, 2, 1928332, 4499029, 0, 0, 0⟩, ⟨14, 203, 1, 4499030, 6950000, 0, 0, 0⟩]
private def mask_g14_5_15 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254800, 37032240, 10779440, 6504957760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_15 : checkProfileCanon true 15 14 5 ivs_g14_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_15) (mask := mask_g14_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_15_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_16_14 : statsWU 258 65 31 = (253680, 36742160, 10731136, 6429827040) := groupStats_258_65_31
private def ivs_g14_5_16 : List AQInterval := [⟨14, 226, 2, 2059403, 3977107, 0, 0, 0⟩, ⟨14, 200, 1, 3977108, 6950000, 57908044691, 57775986631, 0⟩]
private def mask_g14_5_16 (i : Nat) : Bool := (i == 14)
private def pSt_g14_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (253680, 36742160, 10731136, 6429827040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_16 : checkProfileCanon true 16 14 5 ivs_g14_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_16) (mask := mask_g14_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_14.symm)
    (by intro i hi; unfold mask_g14_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g14_5_17_5 : statsWU 267 74 38 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_38
private def ivs_g14_5_17 : List AQInterval := [⟨5, 241, 2, 2190474, 4607094, 28060204395, 27409216825, 0⟩, ⟨5, 211, 1, 4607095, 6950000, 90396761457, 90244778525, 0⟩]
private def mask_g14_5_17 (i : Nat) : Bool := (i == 5)
private def pSt_g14_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_17 : checkProfileCanon true 17 14 5 ivs_g14_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_17) (mask := mask_g14_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_5.symm)
    (by intro i hi; unfold mask_g14_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_17_5.symm)
    (by decide +kernel)

private theorem hst_g14_5_18_5 : statsWU 266 74 38 = (332120, 50142539, 15983408, 9074293467) := groupStats_266_74_38
private def ivs_g14_5_18 : List AQInterval := [⟨5, 243, 2, 2321545, 4746747, 19756008039, 19170868309, 0⟩, ⟨5, 212, 1, 4746748, 6950000, 82236796627, 82082288196, 0⟩]
private def mask_g14_5_18 (i : Nat) : Bool := (i == 5)
private def pSt_g14_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_18 : checkProfileCanon true 18 14 5 ivs_g14_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_18) (mask := mask_g14_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_5.symm)
    (by intro i hi; unfold mask_g14_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_18_5.symm)
    (by decide +kernel)

private theorem hst_g14_5_19_5 : statsWU 265 74 38 = (330676, 49758435, 15912405, 8972121803) := groupStats_265_74_38
private def ivs_g14_5_19 : List AQInterval := [⟨5, 245, 2, 2452616, 4873314, 12155734218, 11626436032, 0⟩, ⟨5, 213, 1, 4873315, 6950000, 76350435980, 76192024085, 0⟩]
private def mask_g14_5_19 (i : Nat) : Bool := (i == 5)
private def pSt_g14_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330676, 49758435, 15912405, 8972121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_19 : checkProfileCanon true 19 14 5 ivs_g14_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_19) (mask := mask_g14_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_5.symm)
    (by intro i hi; unfold mask_g14_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_19_5.symm)
    (by decide +kernel)

private theorem hst_g14_5_20_51 : statsWU 280 79 38 = (395577, 62969361, 20307105, 12000218139) := groupStats_280_79_38
private def ivs_g14_5_20 : List AQInterval := [⟨51, 254, 2, 2583687, 4565458, 78175429615, 77029794480, 0⟩, ⟨51, 276, 2, 4565459, 6512735, 0, 0, 0⟩, ⟨51, 233, 1, 6512736, 6950000, 0, 0, 0⟩]
private def mask_g14_5_20 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (395577, 62969361, 20307105, 12000218139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_20 : checkProfileCanon true 20 14 5 ivs_g14_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_20) (mask := mask_g14_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_21_51 : statsWU 279 79 38 = (393939, 62510721, 20221162, 11871798939) := groupStats_279_79_38
private def ivs_g14_5_21 : List AQInterval := [⟨51, 256, 2, 2714758, 4817046, 60712427144, 59746516627, 0⟩, ⟨51, 228, 1, 4817047, 6950000, 201586966729, 201199860447, 0⟩]
private def mask_g14_5_21 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393939, 62510721, 20221162, 11871798939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_21 : checkProfileCanon true 21 14 5 ivs_g14_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_21) (mask := mask_g14_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_21_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_22_51 : statsWU 278 79 38 = (392301, 62053719, 20135219, 11744295381) := groupStats_278_79_38
private def ivs_g14_5_22 : List AQInterval := [⟨51, 258, 2, 2845829, 5016934, 46912609904, 45999853529, 0⟩, ⟨51, 227, 1, 5016935, 6950000, 202411999445, 201911343361, 0⟩]
private def mask_g14_5_22 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392301, 62053719, 20135219, 11744295381)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_22 : checkProfileCanon true 22 14 5 ivs_g14_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_22) (mask := mask_g14_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_22_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_23_51 : statsWU 277 79 38 = (390663, 61598355, 20049276, 11617704189) := groupStats_277_79_38
private def ivs_g14_5_23 : List AQInterval := [⟨51, 260, 2, 2976900, 5189328, 35181026172, 34382289853, 0⟩, ⟨51, 228, 1, 5189329, 6950000, 168104383239, 167807575791, 0⟩]
private def mask_g14_5_23 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390663, 61598355, 20049276, 11617704189)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_23 : checkProfileCanon true 23 14 5 ivs_g14_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_23) (mask := mask_g14_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_23_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_24_51 : statsWU 276 79 38 = (389025, 61144629, 19963333, 11492022087) := groupStats_276_79_38
private def ivs_g14_5_24 : List AQInterval := [⟨51, 262, 2, 3107971, 5342415, 24850033191, 24143138170, 0⟩, ⟨51, 228, 1, 5342416, 6950000, 164480517497, 164196841026, 0⟩]
private def mask_g14_5_24 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389025, 61144629, 19963333, 11492022087)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_24 : checkProfileCanon true 24 14 5 ivs_g14_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_24) (mask := mask_g14_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_24_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_25_51 : statsWU 275 79 38 = (387387, 60692541, 19877390, 11367245799) := groupStats_275_79_38
private def ivs_g14_5_25 : List AQInterval := [⟨51, 264, 2, 3239042, 5481465, 15521133828, 14890033177, 0⟩, ⟨51, 228, 1, 5481466, 6950000, 169154757365, 168771959429, 0⟩]
private def mask_g14_5_25 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387387, 60692541, 19877390, 11367245799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_25 : checkProfileCanon true 25 14 5 ivs_g14_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_25) (mask := mask_g14_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_25_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_26_51 : statsWU 274 79 38 = (385749, 60242091, 19791447, 11243372049) := groupStats_274_79_38
private def ivs_g14_5_26 : List AQInterval := [⟨51, 266, 2, 3370113, 5607993, 6934461723, 6367169450, 0⟩, ⟨51, 229, 1, 5607994, 6950000, 151259116403, 150956225790, 0⟩]
private def mask_g14_5_26 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385749, 60242091, 19791447, 11243372049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_26 : checkProfileCanon true 26 14 5 ivs_g14_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_26) (mask := mask_g14_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_26_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_27_51 : statsWU 273 79 38 = (384111, 59793279, 19705504, 11120397561) := groupStats_273_79_38
private def ivs_g14_5_27 : List AQInterval := [⟨51, 268, 2, 3501184, 5704004, 0, 0, 0⟩, ⟨51, 230, 1, 5704005, 6950000, 144544937871, 144242285027, 0⟩]
private def mask_g14_5_27 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384111, 59793279, 19705504, 11120397561)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_27 : checkProfileCanon true 27 14 5 ivs_g14_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_27) (mask := mask_g14_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_27_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_28_51 : statsWU 272 79 38 = (382473, 59346105, 19619561, 10998319059) := groupStats_272_79_38
private def ivs_g14_5_28 : List AQInterval := [⟨51, 271, 2, 3632255, 5732802, 0, 0, 0⟩, ⟨51, 231, 1, 5732803, 6950000, 157244847024, 156827373780, 0⟩]
private def mask_g14_5_28 (i : Nat) : Bool := (i == 51)
private def pSt_g14_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382473, 59346105, 19619561, 10998319059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_28 : checkProfileCanon true 28 14 5 ivs_g14_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_28) (mask := mask_g14_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_51.symm)
    (by intro i hi; unfold mask_g14_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_28_51.symm)
    (by decide +kernel)

private theorem hst_g14_5_29_36 : statsWU 276 86 42 = (452790, 71907825, 25255104, 13558598535) := groupStats_276_86_42
private def ivs_g14_5_29 : List AQInterval := [⟨36, 271, 2, 3763326, 5711969, 45391341700, 44504929883, 0⟩, ⟨36, 287, 2, 5711970, 6950000, 0, 0, 0⟩]
private def mask_g14_5_29 (i : Nat) : Bool := (i == 36)
private def pSt_g14_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452790, 71907825, 25255104, 13558598535)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_29 : checkProfileCanon true 29 14 5 ivs_g14_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_29) (mask := mask_g14_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_29_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_30_36 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) := groupStats_275_86_42
private def ivs_g14_5_30 : List AQInterval := [⟨36, 274, 2, 3894397, 5918236, 34233039710, 33375922527, 0⟩, ⟨36, 290, 2, 5918237, 6950000, 0, 0, 0⟩]
private def mask_g14_5_30 (i : Nat) : Bool := (i == 36)
private def pSt_g14_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450855, 71373765, 25144508, 13411197975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_30 : checkProfileCanon true 30 14 5 ivs_g14_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_30) (mask := mask_g14_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_30_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_31_36 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) := groupStats_274_86_42
private def ivs_g14_5_31 : List AQInterval := [⟨36, 276, 2, 4025468, 6086298, 20617872610, 19866230191, 0⟩, ⟨36, 237, 1, 6086299, 6950000, 203507017480, 202693304831, 0⟩]
private def mask_g14_5_31 (i : Nat) : Bool := (i == 36)
private def pSt_g14_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448920, 70841640, 25033912, 13264863600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_31 : checkProfileCanon true 31 14 5 ivs_g14_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_31) (mask := mask_g14_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_31_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_32_36 : statsWU 273 86 42 = (446985, 70311450, 24923316, 13119591540) := groupStats_273_86_42
private def ivs_g14_5_32 : List AQInterval := [⟨36, 278, 2, 4156539, 6234735, 8435190464, 7769776976, 0⟩, ⟨36, 237, 1, 6234736, 6950000, 185441011172, 184849247360, 0⟩]
private def mask_g14_5_32 (i : Nat) : Bool := (i == 36)
private def pSt_g14_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446985, 70311450, 24923316, 13119591540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_32 : checkProfileCanon true 32 14 5 ivs_g14_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_32) (mask := mask_g14_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_32_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_33_36 : statsWU 272 86 42 = (445050, 69783195, 24812720, 12975377925) := groupStats_272_86_42
private def ivs_g14_5_33 : List AQInterval := [⟨36, 280, 2, 4287610, 6323468, 0, 0, 0⟩, ⟨36, 238, 1, 6323469, 6950000, 173581334150, 173121413108, 0⟩]
private def mask_g14_5_33 (i : Nat) : Bool := (i == 36)
private def pSt_g14_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445050, 69783195, 24812720, 12975377925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_33 : checkProfileCanon true 33 14 5 ivs_g14_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_33) (mask := mask_g14_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_33_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_34_36 : statsWU 271 86 42 = (443115, 69256875, 24702124, 12832218885) := groupStats_271_86_42
private def ivs_g14_5_34 : List AQInterval := [⟨36, 283, 2, 4418681, 6302954, 0, 0, 0⟩, ⟨36, 241, 1, 6302955, 6950000, 185868107003, 185157088286, 0⟩]
private def mask_g14_5_34 (i : Nat) : Bool := (i == 36)
private def pSt_g14_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443115, 69256875, 24702124, 12832218885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_34 : checkProfileCanon true 34 14 5 ivs_g14_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_34) (mask := mask_g14_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_34_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_35_5 : statsWU 249 74 38 = (307572, 43809155, 14776357, 7439691243) := groupStats_249_74_38
private theorem hst_g14_5_35_36 : statsWU 270 86 42 = (441180, 68732490, 24591528, 12690110550) := groupStats_270_86_42
private def ivs_g14_5_35 : List AQInterval := [⟨36, 280, 2, 4549752, 5969710, 0, 0, 0⟩, ⟨5, 223, 1, 5969711, 6950000, 113573921146, 112416526438, 0⟩]
private def mask_g14_5_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g14_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307572, 43809155, 14776357, 7439691243)
  | 36 => (441180, 68732490, 24591528, 12690110550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_35 : checkProfileCanon true 35 14 5 ivs_g14_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_35) (mask := mask_g14_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_5.symm | inr hi => subst hi; exact hpT_g14_5_36.symm)
    (by intro i hi; unfold mask_g14_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_35_5.symm | inr hi => subst hi; exact hst_g14_5_35_36.symm)
    (by decide +kernel)

private theorem hst_g14_5_36_36 : statsWU 269 86 42 = (439245, 68210040, 24480932, 12549049050) := groupStats_269_86_42
private theorem hst_g14_5_36_55 : statsWU 174 57 26 = (126576, 12752784, 4646898, 1520445024) := groupStats_174_57_26
private def ivs_g14_5_36 : List AQInterval := [⟨36, 279, 2, 4680823, 5349267, 0, 0, 0⟩, ⟨55, 179, 1, 5349268, 6950000, 8732450707, 8603122225, 0⟩]
private def mask_g14_5_36 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g14_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439245, 68210040, 24480932, 12549049050)
  | 55 => (126576, 12752784, 4646898, 1520445024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_36 : checkProfileCanon true 36 14 5 ivs_g14_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_36) (mask := mask_g14_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_36.symm | inr hi => subst hi; exact hpT_g14_5_55.symm)
    (by intro i hi; unfold mask_g14_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_36_36.symm | inr hi => subst hi; exact hst_g14_5_36_55.symm)
    (by decide +kernel)

private theorem hst_g14_5_37_42 : statsWU 318 89 42 = (566568, 102333464, 32760754, 22138768784) := groupStats_318_89_42
private def ivs_g14_5_37 : List AQInterval := [⟨42, 306, 2, 4811894, 6950000, 30192042058, 28976984381, 0⟩]
private def mask_g14_5_37 (i : Nat) : Bool := (i == 42)
private def pSt_g14_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (566568, 102333464, 32760754, 22138768784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_37 : checkProfileCanon true 37 14 5 ivs_g14_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_37) (mask := mask_g14_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_42.symm)
    (by intro i hi; unfold mask_g14_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_37_42.symm)
    (by decide +kernel)

private theorem hst_g14_5_38_42 : statsWU 317 89 42 = (564504, 101677112, 32638806, 21930048848) := groupStats_317_89_42
private def ivs_g14_5_38 : List AQInterval := [⟨42, 307, 2, 4942965, 6950000, 19909645933, 18962562937, 0⟩]
private def mask_g14_5_38 (i : Nat) : Bool := (i == 42)
private def pSt_g14_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (564504, 101677112, 32638806, 21930048848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_38 : checkProfileCanon true 38 14 5 ivs_g14_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_38) (mask := mask_g14_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_42.symm)
    (by intro i hi; unfold mask_g14_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_38_42.symm)
    (by decide +kernel)

private theorem hst_g14_5_39_42 : statsWU 316 89 42 = (562440, 101022824, 32516858, 21722639552) := groupStats_316_89_42
private def ivs_g14_5_39 : List AQInterval := [⟨42, 308, 2, 5074036, 6950000, 14724032095, 13604712248, 0⟩]
private def mask_g14_5_39 (i : Nat) : Bool := (i == 42)
private def pSt_g14_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (562440, 101022824, 32516858, 21722639552)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_39 : checkProfileCanon true 39 14 5 ivs_g14_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_39) (mask := mask_g14_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_42.symm)
    (by intro i hi; unfold mask_g14_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_39_42.symm)
    (by decide +kernel)

private theorem hst_g14_5_40_42 : statsWU 315 89 42 = (560376, 100370600, 32394910, 21516536768) := groupStats_315_89_42
private def ivs_g14_5_40 : List AQInterval := [⟨42, 310, 2, 5205107, 6950000, 0, 0, 0⟩]
private def mask_g14_5_40 (i : Nat) : Bool := (i == 42)
private def pSt_g14_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (560376, 100370600, 32394910, 21516536768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_40 : checkProfileCanon true 40 14 5 ivs_g14_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_40) (mask := mask_g14_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_42.symm)
    (by intro i hi; unfold mask_g14_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_40_42.symm)
    (by decide +kernel)

private theorem hst_g14_5_41_42 : statsWU 314 89 42 = (558312, 99720440, 32272962, 21311736368) := groupStats_314_89_42
private def ivs_g14_5_41 : List AQInterval := [⟨42, 311, 2, 5336178, 6950000, 0, 0, 0⟩]
private def mask_g14_5_41 (i : Nat) : Bool := (i == 42)
private def pSt_g14_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (558312, 99720440, 32272962, 21311736368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_41 : checkProfileCanon true 41 14 5 ivs_g14_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_41) (mask := mask_g14_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_42.symm)
    (by intro i hi; unfold mask_g14_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_41_42.symm)
    (by decide +kernel)

private theorem hst_g14_5_42_49 : statsWU 278 104 49 = (635600, 104216700, 42581525, 19965774500) := groupStats_278_104_49
private def ivs_g14_5_42 : List AQInterval := [⟨49, 295, 2, 5467249, 6950000, 35900353147, 33805797330, 0⟩]
private def mask_g14_5_42 (i : Nat) : Bool := (i == 49)
private def pSt_g14_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (635600, 104216700, 42581525, 19965774500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_42 : checkProfileCanon true 42 14 5 ivs_g14_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_42) (mask := mask_g14_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_49.symm)
    (by intro i hi; unfold mask_g14_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_42_49.symm)
    (by decide +kernel)

private theorem hst_g14_5_43_61 : statsWU 293 108 50 = (722160, 124532480, 50222080, 25123384720) := groupStats_293_108_50
private def ivs_g14_5_43 : List AQInterval := [⟨61, 308, 2, 5598320, 6950000, 86093386007, 83761506033, 0⟩]
private def mask_g14_5_43 (i : Nat) : Bool := (i == 61)
private def pSt_g14_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (722160, 124532480, 50222080, 25123384720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_43 : checkProfileCanon true 43 14 5 ivs_g14_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_43) (mask := mask_g14_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_61.symm)
    (by intro i hi; unfold mask_g14_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_43_61.symm)
    (by decide +kernel)

private theorem hst_g14_5_44_61 : statsWU 292 108 50 = (719151, 123650843, 50006469, 24865065079) := groupStats_292_108_50
private def ivs_g14_5_44 : List AQInterval := [⟨61, 307, 2, 5729391, 6950000, 47467157974, 45866391169, 0⟩]
private def mask_g14_5_44 (i : Nat) : Bool := (i == 61)
private def pSt_g14_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (719151, 123650843, 50006469, 24865065079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_44 : checkProfileCanon true 44 14 5 ivs_g14_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_44) (mask := mask_g14_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_61.symm)
    (by intro i hi; unfold mask_g14_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_44_61.symm)
    (by decide +kernel)

private theorem hst_g14_5_45_61 : statsWU 291 108 50 = (716142, 122772215, 49790858, 24608505703) := groupStats_291_108_50
private def ivs_g14_5_45 : List AQInterval := [⟨61, 306, 2, 5860462, 6950000, 39343417800, 36275327853, 0⟩]
private def mask_g14_5_45 (i : Nat) : Bool := (i == 61)
private def pSt_g14_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (716142, 122772215, 49790858, 24608505703)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_45 : checkProfileCanon true 45 14 5 ivs_g14_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_45) (mask := mask_g14_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_61.symm)
    (by intro i hi; unfold mask_g14_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_45_61.symm)
    (by decide +kernel)

private theorem hst_g14_5_46_61 : statsWU 290 108 50 = (713133, 121896596, 49575247, 24353700574) := groupStats_290_108_50
private def ivs_g14_5_46 : List AQInterval := [⟨61, 306, 2, 5991533, 6950000, 26844838383, 25493786448, 0⟩]
private def mask_g14_5_46 (i : Nat) : Bool := (i == 61)
private def pSt_g14_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (713133, 121896596, 49575247, 24353700574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_46 : checkProfileCanon true 46 14 5 ivs_g14_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_46) (mask := mask_g14_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_61.symm)
    (by intro i hi; unfold mask_g14_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_46_61.symm)
    (by decide +kernel)

private theorem hst_g14_5_47_61 : statsWU 289 108 50 = (710124, 121023986, 49359636, 24100643674) := groupStats_289_108_50
private def ivs_g14_5_47 : List AQInterval := [⟨61, 307, 2, 6122604, 6950000, 0, 0, 0⟩]
private def mask_g14_5_47 (i : Nat) : Bool := (i == 61)
private def pSt_g14_5_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (710124, 121023986, 49359636, 24100643674)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_47 : checkProfileCanon true 47 14 5 ivs_g14_5_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_47) (mask := mask_g14_5_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_61.symm)
    (by intro i hi; unfold mask_g14_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_47_61.symm)
    (by decide +kernel)

private theorem hst_g14_5_48_61 : statsWU 288 108 50 = (707115, 120154385, 49144025, 23849328985) := groupStats_288_108_50
private def ivs_g14_5_48 : List AQInterval := [⟨61, 308, 2, 6253675, 6950000, 0, 0, 0⟩]
private def mask_g14_5_48 (i : Nat) : Bool := (i == 61)
private def pSt_g14_5_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (707115, 120154385, 49144025, 23849328985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_48 : checkProfileCanon true 48 14 5 ivs_g14_5_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_48) (mask := mask_g14_5_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_61.symm)
    (by intro i hi; unfold mask_g14_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_48_61.symm)
    (by decide +kernel)

private theorem hst_g14_5_49_55 : statsWU 161 57 26 = (115344, 10865808, 4223358, 1203275808) := groupStats_161_57_26
private def ivs_g14_5_49 : List AQInterval := [⟨55, 189, 1, 6384746, 6950000, 0, 0, 0⟩]
private def mask_g14_5_49 (i : Nat) : Bool := (i == 55)
private def pSt_g14_5_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (115344, 10865808, 4223358, 1203275808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_49 : checkProfileCanon true 49 14 5 ivs_g14_5_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_49) (mask := mask_g14_5_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_55.symm)
    (by intro i hi; unfold mask_g14_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_49_55.symm)
    (by decide +kernel)

private theorem hst_g14_5_50_13 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) := groupStats_167_66_31
private theorem hst_g14_5_50_55 : statsWU 160 57 26 = (114480, 10726704, 4190778, 1180880064) := groupStats_160_57_26
private def ivs_g14_5_50 : List AQInterval := [⟨55, 192, 1, 6515817, 6644359, 0, 0, 0⟩, ⟨13, 194, 1, 6644360, 6950000, 5480102621, 5324263290, 0⟩]
private def mask_g14_5_50 (i : Nat) : Bool := (i == 13) || ((i == 55))
private def pSt_g14_5_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (155520, 15440736, 6583632, 1784150880)
  | 55 => (114480, 10726704, 4190778, 1180880064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_50 : checkProfileCanon true 50 14 5 ivs_g14_5_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_50) (mask := mask_g14_5_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_13.symm | inr hi => subst hi; exact hpT_g14_5_55.symm)
    (by intro i hi; unfold mask_g14_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_50_13.symm | inr hi => subst hi; exact hst_g14_5_50_55.symm)
    (by decide +kernel)

theorem groupHi_14_5_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 5 ivs = true := by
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
  | 9 => exact ⟨ivs_g14_5_9, hpr_g14_5_9⟩
  | 10 => exact ⟨ivs_g14_5_10, hpr_g14_5_10⟩
  | 11 => exact ⟨ivs_g14_5_11, hpr_g14_5_11⟩
  | 12 => exact ⟨ivs_g14_5_12, hpr_g14_5_12⟩
  | 13 => exact ⟨ivs_g14_5_13, hpr_g14_5_13⟩
  | 14 => exact ⟨ivs_g14_5_14, hpr_g14_5_14⟩
  | 15 => exact ⟨ivs_g14_5_15, hpr_g14_5_15⟩
  | 16 => exact ⟨ivs_g14_5_16, hpr_g14_5_16⟩
  | 17 => exact ⟨ivs_g14_5_17, hpr_g14_5_17⟩
  | 18 => exact ⟨ivs_g14_5_18, hpr_g14_5_18⟩
  | 19 => exact ⟨ivs_g14_5_19, hpr_g14_5_19⟩
  | 20 => exact ⟨ivs_g14_5_20, hpr_g14_5_20⟩
  | 21 => exact ⟨ivs_g14_5_21, hpr_g14_5_21⟩
  | 22 => exact ⟨ivs_g14_5_22, hpr_g14_5_22⟩
  | 23 => exact ⟨ivs_g14_5_23, hpr_g14_5_23⟩
  | 24 => exact ⟨ivs_g14_5_24, hpr_g14_5_24⟩
  | 25 => exact ⟨ivs_g14_5_25, hpr_g14_5_25⟩
  | 26 => exact ⟨ivs_g14_5_26, hpr_g14_5_26⟩
  | 27 => exact ⟨ivs_g14_5_27, hpr_g14_5_27⟩
  | 28 => exact ⟨ivs_g14_5_28, hpr_g14_5_28⟩
  | 29 => exact ⟨ivs_g14_5_29, hpr_g14_5_29⟩
  | 30 => exact ⟨ivs_g14_5_30, hpr_g14_5_30⟩
  | 31 => exact ⟨ivs_g14_5_31, hpr_g14_5_31⟩
  | 32 => exact ⟨ivs_g14_5_32, hpr_g14_5_32⟩
  | 33 => exact ⟨ivs_g14_5_33, hpr_g14_5_33⟩
  | 34 => exact ⟨ivs_g14_5_34, hpr_g14_5_34⟩
  | 35 => exact ⟨ivs_g14_5_35, hpr_g14_5_35⟩
  | 36 => exact ⟨ivs_g14_5_36, hpr_g14_5_36⟩
  | 37 => exact ⟨ivs_g14_5_37, hpr_g14_5_37⟩
  | 38 => exact ⟨ivs_g14_5_38, hpr_g14_5_38⟩
  | 39 => exact ⟨ivs_g14_5_39, hpr_g14_5_39⟩
  | 40 => exact ⟨ivs_g14_5_40, hpr_g14_5_40⟩
  | 41 => exact ⟨ivs_g14_5_41, hpr_g14_5_41⟩
  | 42 => exact ⟨ivs_g14_5_42, hpr_g14_5_42⟩
  | 43 => exact ⟨ivs_g14_5_43, hpr_g14_5_43⟩
  | 44 => exact ⟨ivs_g14_5_44, hpr_g14_5_44⟩
  | 45 => exact ⟨ivs_g14_5_45, hpr_g14_5_45⟩
  | 46 => exact ⟨ivs_g14_5_46, hpr_g14_5_46⟩
  | 47 => exact ⟨ivs_g14_5_47, hpr_g14_5_47⟩
  | 48 => exact ⟨ivs_g14_5_48, hpr_g14_5_48⟩
  | 49 => exact ⟨ivs_g14_5_49, hpr_g14_5_49⟩
  | 50 => exact ⟨ivs_g14_5_50, hpr_g14_5_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
