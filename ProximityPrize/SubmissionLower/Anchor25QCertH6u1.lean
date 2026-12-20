import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g6_1_0 := baseRank_65_31
private abbrev pT_g6_1_0 := tailRank_65_31
private theorem hpT_g6_1_0 : buildWUTables 65 31 = (pB_g6_1_0, pT_g6_1_0) := rank_eq_65_31
private abbrev pB_g6_1_5 := baseRank_82_42
private abbrev pT_g6_1_5 := tailRank_82_42
private theorem hpT_g6_1_5 : buildWUTables 82 42 = (pB_g6_1_5, pT_g6_1_5) := rank_eq_82_42
private abbrev pB_g6_1_9 := baseRank_79_39
private abbrev pT_g6_1_9 := tailRank_79_39
private theorem hpT_g6_1_9 : buildWUTables 79 39 = (pB_g6_1_9, pT_g6_1_9) := rank_eq_79_39
private abbrev pB_g6_1_13 := baseRank_74_35
private abbrev pT_g6_1_13 := tailRank_74_35
private theorem hpT_g6_1_13 : buildWUTables 74 35 = (pB_g6_1_13, pT_g6_1_13) := rank_eq_74_35
private abbrev pB_g6_1_14 := baseRank_73_35
private abbrev pT_g6_1_14 := tailRank_73_35
private theorem hpT_g6_1_14 : buildWUTables 73 35 = (pB_g6_1_14, pT_g6_1_14) := rank_eq_73_35
private abbrev pB_g6_1_23 := baseRank_93_46
private abbrev pT_g6_1_23 := tailRank_93_46
private theorem hpT_g6_1_23 : buildWUTables 93 46 = (pB_g6_1_23, pT_g6_1_23) := rank_eq_93_46
private abbrev pB_g6_1_36 := baseRank_94_46
private abbrev pT_g6_1_36 := tailRank_94_46
private theorem hpT_g6_1_36 : buildWUTables 94 46 = (pB_g6_1_36, pT_g6_1_36) := rank_eq_94_46
private abbrev pB_g6_1_42 := baseRank_97_46
private abbrev pT_g6_1_42 := tailRank_97_46
private theorem hpT_g6_1_42 : buildWUTables 97 46 = (pB_g6_1_42, pT_g6_1_42) := rank_eq_97_46
private abbrev pB_g6_1_44 := baseRank_106_50
private abbrev pT_g6_1_44 := tailRank_106_50
private theorem hpT_g6_1_44 : buildWUTables 106 50 = (pB_g6_1_44, pT_g6_1_44) := rank_eq_106_50
private abbrev pB_g6_1_48 := baseRank_116_54
private abbrev pT_g6_1_48 := tailRank_116_54
private theorem hpT_g6_1_48 : buildWUTables 116 54 = (pB_g6_1_48, pT_g6_1_48) := rank_eq_116_54
private abbrev pB_g6_1_51 := baseRank_87_42
private abbrev pT_g6_1_51 := tailRank_87_42
private theorem hpT_g6_1_51 : buildWUTables 87 42 = (pB_g6_1_51, pT_g6_1_51) := rank_eq_87_42
private abbrev pB_g6_1_54 := baseRank_85_42
private abbrev pT_g6_1_54 := tailRank_85_42
private theorem hpT_g6_1_54 : buildWUTables 85 42 = (pB_g6_1_54, pT_g6_1_54) := rank_eq_85_42
private abbrev pB_g6_1_57 := baseRank_84_43
private abbrev pT_g6_1_57 := tailRank_84_43
private theorem hpT_g6_1_57 : buildWUTables 84 43 = (pB_g6_1_57, pT_g6_1_57) := rank_eq_84_43
private abbrev pB_g6_1_68 := baseRank_137_69
private abbrev pT_g6_1_68 := tailRank_137_69
private theorem hpT_g6_1_68 : buildWUTables 137 69 = (pB_g6_1_68, pT_g6_1_68) := rank_eq_137_69
private abbrev pB_g6_1_70 := baseRank_116_55
private abbrev pT_g6_1_70 := tailRank_116_55
private theorem hpT_g6_1_70 : buildWUTables 116 55 = (pB_g6_1_70, pT_g6_1_70) := rank_eq_116_55
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 5 => (pB_g6_1_5, pT_g6_1_5)
  | 9 => (pB_g6_1_9, pT_g6_1_9)
  | 13 => (pB_g6_1_13, pT_g6_1_13)
  | 14 => (pB_g6_1_14, pT_g6_1_14)
  | 23 => (pB_g6_1_23, pT_g6_1_23)
  | 36 => (pB_g6_1_36, pT_g6_1_36)
  | 42 => (pB_g6_1_42, pT_g6_1_42)
  | 44 => (pB_g6_1_44, pT_g6_1_44)
  | 48 => (pB_g6_1_48, pT_g6_1_48)
  | 51 => (pB_g6_1_51, pT_g6_1_51)
  | 54 => (pB_g6_1_54, pT_g6_1_54)
  | 57 => (pB_g6_1_57, pT_g6_1_57)
  | 68 => (pB_g6_1_68, pT_g6_1_68)
  | 70 => (pB_g6_1_70, pT_g6_1_70)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_14 : statsWU 269 73 35 = (327834, 49911966, 15559386, 9126843804) := groupStats_269_73_35
private def ivs_g6_1_5 : List AQInterval := [⟨14, 226, 6, 645062, 1296876, 0, 0, 0⟩, ⟨14, 222, 4, 1296877, 2850800, 91119597764, 89582291108, 0⟩, ⟨14, 257, 3, 2850801, 6950000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (327834, 49911966, 15559386, 9126843804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon true 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_14 : statsWU 268 73 35 = (326430, 49534290, 15491340, 9025248960) := groupStats_268_73_35
private def ivs_g6_1_6 : List AQInterval := [⟨14, 231, 6, 776133, 993076, 0, 0, 0⟩, ⟨14, 228, 5, 993077, 2224074, 43299272015, 41113515248, 0⟩, ⟨14, 204, 2, 2224075, 6950000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (326430, 49534290, 15491340, 9025248960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon true 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_5 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_42
private def ivs_g6_1_7 : List AQInterval := [⟨5, 247, 6, 907204, 1622305, 0, 0, 0⟩, ⟨5, 255, 5, 1622306, 2631349, 7978221490, 6773285126, 0⟩, ⟨5, 222, 2, 2631350, 6950000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 5)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon true 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_5.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_5.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_14 : statsWU 266 73 35 = (323622, 48783150, 15355248, 8824318308) := groupStats_266_73_35
private def ivs_g6_1_8 : List AQInterval := [⟨14, 233, 5, 1038275, 2260332, 38643772373, 37464448241, 0⟩, ⟨14, 206, 2, 2260333, 6950000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (323622, 48783150, 15355248, 8824318308)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon true 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_14 : statsWU 265 73 35 = (322218, 48409686, 15287202, 8724976884) := groupStats_265_73_35
private def ivs_g6_1_9 : List AQInterval := [⟨14, 238, 5, 1169346, 2437052, 18595679637, 17660307765, 0⟩, ⟨14, 207, 2, 2437053, 6950000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (322218, 48409686, 15287202, 8724976884)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon true 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_14 : statsWU 264 73 35 = (320814, 48037626, 15219156, 8626380984) := groupStats_264_73_35
private def ivs_g6_1_10 : List AQInterval := [⟨14, 242, 5, 1300417, 2548241, 3234670144, 2309475331, 0⟩, ⟨14, 209, 2, 2548242, 6950000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (320814, 48037626, 15219156, 8626380984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon true 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_14 : statsWU 263 73 35 = (319410, 47666970, 15151110, 8528527800) := groupStats_263_73_35
private def ivs_g6_1_11 : List AQInterval := [⟨14, 245, 5, 1431488, 2461573, 0, 0, 0⟩, ⟨14, 191, 1, 2461574, 6950000, 299030937246, 298970838000, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319410, 47666970, 15151110, 8528527800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon true 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_11_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_0 : statsWU 179 65 31 = (165200, 17365040, 6915120, 2140228160) := groupStats_179_65_31
private theorem hst_g6_1_12_5 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_42
private theorem hst_g6_1_12_14 : statsWU 262 73 35 = (318006, 47297718, 15083064, 8431414524) := groupStats_262_73_35
private def ivs_g6_1_12 : List AQInterval := [⟨14, 246, 5, 1562559, 1655830, 0, 0, 0⟩, ⟨5, 254, 5, 1655831, 2347483, 16616028427, 15413626149, 0⟩, ⟨0, 154, 2, 2347484, 5219968, 59861318179, 59655374233, 0⟩, ⟨5, 285, 3, 5219969, 6950000, 0, 0, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 14)))
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165200, 17365040, 6915120, 2140228160)
  | 5 => (409248, 63788151, 21787318, 11837991879)
  | 14 => (318006, 47297718, 15083064, 8431414524)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon true 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_5.symm | inr hi => subst hi; exact hst_g6_1_12_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_5 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private theorem hst_g6_1_13_9 : statsWU 286 79 39 = (405900, 65836160, 20861620, 12805783380) := groupStats_286_79_39
private def ivs_g6_1_13 : List AQInterval := [⟨9, 269, 5, 1693630, 2823893, 5691335235, 4518475523, 0⟩, ⟨5, 229, 2, 2823894, 5367061, 249872532526, 249348629181, 0⟩, ⟨5, 287, 3, 5367062, 6950000, 0, 0, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 5) || ((i == 9))
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407484, 63308343, 21691173, 11707484103)
  | 9 => (405900, 65836160, 20861620, 12805783380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon true 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_9.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_13_5.symm | inr hi => subst hi; exact hst_g6_1_13_9.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_5 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private theorem hst_g6_1_14_42 : statsWU 341 97 46 = (717314, 139196798, 45211368, 32307155348) := groupStats_341_97_46
private def ivs_g6_1_14 : List AQInterval := [⟨42, 326, 6, 1824701, 2864269, 32348996244, 29861658871, 0⟩, ⟨5, 226, 2, 2864270, 4928359, 255709840548, 254948728666, 0⟩, ⟨5, 289, 3, 4928360, 6950000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (405720, 62830299, 21595028, 11577934179)
  | 42 => (717314, 139196798, 45211368, 32307155348)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon true 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_42.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_14_5.symm | inr hi => subst hi; exact hst_g6_1_14_42.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_0 : statsWU 176 65 31 = (161840, 16766960, 6770208, 2033767680) := groupStats_176_65_31
private theorem hst_g6_1_15_42 : statsWU 340 97 46 = (714870, 138363394, 45053918, 32022964584) := groupStats_340_97_46
private def ivs_g6_1_15 : List AQInterval := [⟨42, 331, 6, 1955772, 2970121, 0, 0, 0⟩, ⟨0, 134, 1, 2970122, 6950000, 60500937785, 60481203234, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 0) || ((i == 42))
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161840, 16766960, 6770208, 2033767680)
  | 42 => (714870, 138363394, 45053918, 32022964584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon true 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_42.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_15_0.symm | inr hi => subst hi; exact hst_g6_1_15_42.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_0 : statsWU 175 65 31 = (160720, 16569840, 6721904, 1999074560) := groupStats_175_65_31
private theorem hst_g6_1_16_70 : statsWU 405 116 55 = (1208256, 278701780, 91104440, 76830685820) := groupStats_405_116_55
private def ivs_g6_1_16 : List AQInterval := [⟨70, 396, 7, 2086843, 3028839, 3851122440, 0, 0⟩, ⟨0, 134, 1, 3028840, 6950000, 70156576384, 70127880760, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 0) || ((i == 70))
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160720, 16569840, 6721904, 1999074560)
  | 70 => (1208256, 278701780, 91104440, 76830685820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon true 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_70.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_16_0.symm | inr hi => subst hi; exact hst_g6_1_16_70.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_0 : statsWU 174 65 31 = (159600, 16373840, 6673600, 1964774560) := groupStats_174_65_31
private theorem hst_g6_1_17_44 : statsWU 338 106 50 = (831402, 161830752, 57112078, 37369060578) := groupStats_338_106_50
private def ivs_g6_1_17 : List AQInterval := [⟨44, 339, 6, 2217914, 3217347, 25583488381, 22586550303, 0⟩, ⟨0, 135, 1, 3217348, 6950000, 52423833444, 52399745655, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 0) || ((i == 44))
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159600, 16373840, 6673600, 1964774560)
  | 44 => (831402, 161830752, 57112078, 37369060578)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon true 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_44.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_17_0.symm | inr hi => subst hi; exact hst_g6_1_17_44.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_5 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_42
private theorem hst_g6_1_18_23 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) := groupStats_288_93_46
private def ivs_g6_1_18 : List AQInterval := [⟨23, 292, 5, 2348985, 3470421, 1501486985, 0, 0⟩, ⟨5, 235, 2, 3470422, 5803265, 197914716045, 197368571594, 0⟩, ⟨5, 295, 3, 5803266, 6950000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 5) || ((i == 23))
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398664, 60935763, 21210448, 11069242443)
  | 23 => (547080, 91075096, 32979712, 17945149712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon true 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_23.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_18_5.symm | inr hi => subst hi; exact hst_g6_1_18_23.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_5 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_42
private theorem hst_g6_1_19_48 : statsWU 336 116 54 = (966735, 189437325, 72419655, 43672817265) := groupStats_336_116_54
private def ivs_g6_1_19 : List AQInterval := [⟨48, 348, 6, 2480056, 3589749, 6890427062, 3520894680, 0⟩, ⟨5, 236, 2, 3589750, 5881216, 186831942686, 186300530636, 0⟩, ⟨5, 296, 3, 5881217, 6950000, 0, 0, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 5) || ((i == 48))
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396900, 60466539, 21114303, 10944428859)
  | 48 => (966735, 189437325, 72419655, 43672817265)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon true 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_48.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_19_5.symm | inr hi => subst hi; exact hst_g6_1_19_48.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_5 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private theorem hst_g6_1_20_68 : statsWU 420 137 69 = (1702575, 413910070, 151330340, 118937449120) := groupStats_420_137_69
private def ivs_g6_1_20 : List AQInterval := [⟨68, 435, 7, 2611127, 3703279, 0, 0, 0⟩, ⟨5, 237, 2, 3703280, 5939846, 179217253114, 178614727958, 0⟩, ⟨5, 297, 3, 5939847, 6950000, 0, 0, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 5) || ((i == 68))
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395136, 59999079, 21018158, 10820551959)
  | 68 => (1702575, 413910070, 151330340, 118937449120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon true 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_68.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_20_5.symm | inr hi => subst hi; exact hst_g6_1_20_68.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_5 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private theorem hst_g6_1_21_57 : statsWU 238 84 43 = (364253, 50710674, 19769379, 8293719084) := groupStats_238_84_43
private def ivs_g6_1_21 : List AQInterval := [⟨57, 255, 4, 2742198, 4086148, 657178115, 0, 0⟩, ⟨5, 209, 1, 4086149, 6950000, 330199060754, 330041851798, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 5) || ((i == 57))
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393372, 59533383, 20922013, 10697608215)
  | 57 => (364253, 50710674, 19769379, 8293719084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon true 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_57.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_21_5.symm | inr hi => subst hi; exact hst_g6_1_21_57.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_5 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private theorem hst_g6_1_22_54 : statsWU 252 85 42 = (398266, 58346442, 21905576, 10080948724) := groupStats_252_85_42
private def ivs_g6_1_22 : List AQInterval := [⟨54, 267, 4, 2873269, 3932161, 4766098968, 3784142520, 0⟩, ⟨5, 239, 2, 3932162, 6104433, 157123889580, 156566016982, 0⟩, ⟨5, 299, 3, 6104434, 6950000, 0, 0, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391608, 59069451, 20825868, 10575594099)
  | 54 => (398266, 58346442, 21905576, 10080948724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon true 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_22_5.symm | inr hi => subst hi; exact hst_g6_1_22_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_5 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private theorem hst_g6_1_23_54 : statsWU 251 85 42 = (396374, 57869658, 21798678, 9960799156) := groupStats_251_85_42
private def ivs_g6_1_23 : List AQInterval := [⟨54, 271, 4, 3004340, 3973264, 0, 0, 0⟩, ⟨5, 238, 2, 3973265, 5880825, 165702632827, 164952611324, 0⟩, ⟨5, 300, 3, 5880826, 6950000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389844, 58607283, 20729723, 10454506083)
  | 54 => (396374, 57869658, 21798678, 9960799156)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_23_5.symm | inr hi => subst hi; exact hst_g6_1_23_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_5 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_42
private theorem hst_g6_1_24_13 : statsWU 193 74 35 = (226080, 25825560, 10754190, 3441600600) := groupStats_193_74_35
private def ivs_g6_1_24 : List AQInterval := [⟨13, 213, 3, 3135411, 5020239, 10984842267, 10315852492, 0⟩, ⟨5, 242, 2, 5020240, 6950000, 0, 0, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (388080, 58146879, 20633578, 10334340639)
  | 13 => (226080, 25825560, 10754190, 3441600600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon true 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_24_5.symm | inr hi => subst hi; exact hst_g6_1_24_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_36 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) := groupStats_280_94_46
private def ivs_g6_1_25 : List AQInterval := [⟨36, 299, 4, 3266482, 4261277, 51557637220, 49658409166, 0⟩, ⟨36, 294, 3, 4261278, 6136489, 50200955967, 48964469034, 0⟩, ⟨36, 308, 3, 6136490, 6950000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 36)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (538902, 87668301, 32791524, 16823905539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon true 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_36.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_36 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) := groupStats_279_94_46
private def ivs_g6_1_26 : List AQInterval := [⟨36, 304, 4, 3397553, 4469302, 26818037337, 25472616831, 0⟩, ⟨36, 261, 2, 4469303, 6614619, 245626611783, 244601690551, 0⟩, ⟨36, 311, 3, 6614620, 6950000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 36)
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (536599, 87023461, 32647610, 16643350339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon true 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_26_36.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_36 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) := groupStats_278_94_46
private def ivs_g6_1_27 : List AQInterval := [⟨36, 308, 4, 3528624, 4637738, 1398214767, 0, 0⟩, ⟨36, 264, 2, 4637739, 6950000, 218678776535, 217839466870, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 36)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534296, 86380924, 32503696, 16464082516)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon true 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_36.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_36 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) := groupStats_277_94_46
private def ivs_g6_1_28 : List AQInterval := [⟨36, 312, 4, 3659695, 4674195, 0, 0, 0⟩, ⟨36, 263, 2, 4674196, 6791437, 218934129326, 218038573896, 0⟩, ⟨36, 314, 3, 6791438, 6950000, 0, 0, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 36)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (531993, 85740690, 32359782, 16286097464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon true 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_36.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_0 : statsWU 162 65 31 = (146160, 14109200, 6093952, 1583022560) := groupStats_162_65_31
private def ivs_g6_1_29 : List AQInterval := [⟨0, 181, 2, 3790766, 6630488, 18968237828, 18653405808, 0⟩, ⟨0, 192, 2, 6630489, 6950000, 0, 0, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146160, 14109200, 6093952, 1583022560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon true 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_0 : statsWU 161 65 31 = (145040, 13927760, 6045648, 1553629280) := groupStats_161_65_31
private def ivs_g6_1_30 : List AQInterval := [⟨0, 185, 2, 3921837, 6947787, 11197169916, 10978264921, 0⟩, ⟨0, 195, 2, 6947788, 6950000, 0, 0, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145040, 13927760, 6045648, 1553629280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon true 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_0 : statsWU 160 65 31 = (143920, 13747440, 5997344, 1524597760) := groupStats_160_65_31
private def ivs_g6_1_31 : List AQInterval := [⟨0, 184, 2, 4052908, 6950000, 0, 0, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143920, 13747440, 5997344, 1524597760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon true 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_0 : statsWU 159 65 31 = (142800, 13568240, 5949040, 1495925760) := groupStats_159_65_31
private def ivs_g6_1_32 : List AQInterval := [⟨0, 186, 2, 4183979, 6950000, 0, 0, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142800, 13568240, 5949040, 1495925760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon true 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_33_0 : statsWU 158 65 31 = (141680, 13390160, 5900736, 1467611040) := groupStats_158_65_31
private def ivs_g6_1_33 : List AQInterval := [⟨0, 187, 2, 4315050, 6950000, 0, 0, 0⟩]
private def mask_g6_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141680, 13390160, 5900736, 1467611040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_33 : checkProfileCanon true 33 6 1 ivs_g6_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_33) (mask := mask_g6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_34_0 : statsWU 157 65 31 = (140560, 13213200, 5852432, 1439651360) := groupStats_157_65_31
private def ivs_g6_1_34 : List AQInterval := [⟨0, 189, 2, 4446121, 6950000, 0, 0, 0⟩]
private def mask_g6_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140560, 13213200, 5852432, 1439651360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_34 : checkProfileCanon true 34 6 1 ivs_g6_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_34) (mask := mask_g6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_35_0 : statsWU 156 65 31 = (139440, 13037360, 5804128, 1412044480) := groupStats_156_65_31
private def ivs_g6_1_35 : List AQInterval := [⟨0, 190, 2, 4577192, 6950000, 0, 0, 0⟩]
private def mask_g6_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139440, 13037360, 5804128, 1412044480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_35 : checkProfileCanon true 35 6 1 ivs_g6_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_35) (mask := mask_g6_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_36_0 : statsWU 155 65 31 = (138320, 12862640, 5755824, 1384788160) := groupStats_155_65_31
private def ivs_g6_1_36 : List AQInterval := [⟨0, 193, 2, 4708263, 6950000, 0, 0, 0⟩]
private def mask_g6_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138320, 12862640, 5755824, 1384788160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_36 : checkProfileCanon true 36 6 1 ivs_g6_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_36) (mask := mask_g6_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_37_0 : statsWU 154 65 31 = (137200, 12689040, 5707520, 1357880160) := groupStats_154_65_31
private def ivs_g6_1_37 : List AQInterval := [⟨0, 197, 2, 4839334, 6887452, 0, 0, 0⟩, ⟨0, 156, 1, 6887453, 6950000, 0, 0, 0⟩]
private def mask_g6_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137200, 12689040, 5707520, 1357880160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_37 : checkProfileCanon true 37 6 1 ivs_g6_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_37) (mask := mask_g6_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_38_0 : statsWU 153 65 31 = (136080, 12516560, 5659216, 1331318240) := groupStats_153_65_31
private def ivs_g6_1_38 : List AQInterval := [⟨0, 197, 2, 4970405, 5610204, 0, 0, 0⟩, ⟨0, 149, 1, 5610205, 6950000, 0, 0, 0⟩]
private def mask_g6_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136080, 12516560, 5659216, 1331318240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_38 : checkProfileCanon true 38 6 1 ivs_g6_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_38) (mask := mask_g6_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_39_0 : statsWU 152 65 31 = (134960, 12345200, 5610912, 1305100160) := groupStats_152_65_31
private def ivs_g6_1_39 : List AQInterval := [⟨0, 198, 2, 5101476, 5324141, 0, 0, 0⟩, ⟨0, 147, 1, 5324142, 6950000, 19146522190, 19138930200, 0⟩]
private def mask_g6_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (134960, 12345200, 5610912, 1305100160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_39 : checkProfileCanon true 39 6 1 ivs_g6_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_39) (mask := mask_g6_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_40_51 : statsWU 260 87 42 = (430215, 64958509, 24215063, 11574881169) := groupStats_260_87_42
private def ivs_g6_1_40 : List AQInterval := [⟨51, 310, 3, 5232547, 6377917, 0, 0, 0⟩, ⟨51, 268, 2, 6377918, 6950000, 0, 0, 0⟩]
private def mask_g6_1_40 (i : Nat) : Bool := (i == 51)
private def pSt_g6_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430215, 64958509, 24215063, 11574881169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_40 : checkProfileCanon true 40 6 1 ivs_g6_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_40) (mask := mask_g6_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_51.symm)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_40_51.symm)
    (by decide +kernel)

private theorem hst_g6_1_41_51 : statsWU 259 87 42 = (428237, 64444229, 24100726, 11441168369) := groupStats_259_87_42
private def ivs_g6_1_41 : List AQInterval := [⟨51, 310, 3, 5363618, 6182711, 0, 0, 0⟩, ⟨51, 266, 2, 6182712, 6950000, 0, 0, 0⟩]
private def mask_g6_1_41 (i : Nat) : Bool := (i == 51)
private def pSt_g6_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428237, 64444229, 24100726, 11441168369)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_41 : checkProfileCanon true 41 6 1 ivs_g6_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_41) (mask := mask_g6_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_51.symm)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_41_51.symm)
    (by decide +kernel)

private theorem hst_g6_1_42_0 : statsWU 149 65 31 = (131600, 11837840, 5466000, 1228486560) := groupStats_149_65_31
private def ivs_g6_1_42 : List AQInterval := [⟨0, 155, 1, 5494689, 6950000, 47875872097, 47736984229, 0⟩]
private def mask_g6_1_42 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (131600, 11837840, 5466000, 1228486560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_42 : checkProfileCanon true 42 6 1 ivs_g6_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_42) (mask := mask_g6_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_42_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_43_0 : statsWU 148 65 31 = (130480, 11670960, 5417696, 1203621440) := groupStats_148_65_31
private def ivs_g6_1_43 : List AQInterval := [⟨0, 152, 1, 5625760, 6950000, 29721203954, 29721333337, 0⟩]
private def mask_g6_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130480, 11670960, 5417696, 1203621440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_43 : checkProfileCanon true 43 6 1 ivs_g6_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_43) (mask := mask_g6_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_44_0 : statsWU 147 65 31 = (129360, 11505200, 5369392, 1179088960) := groupStats_147_65_31
private def ivs_g6_1_44 : List AQInterval := [⟨0, 151, 1, 5756831, 6950000, 20105819269, 20130934384, 0⟩]
private def mask_g6_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (129360, 11505200, 5369392, 1179088960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_44 : checkProfileCanon true 44 6 1 ivs_g6_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_44) (mask := mask_g6_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_45_0 : statsWU 146 65 31 = (128240, 11340560, 5321088, 1154886880) := groupStats_146_65_31
private def ivs_g6_1_45 : List AQInterval := [⟨0, 150, 1, 5887902, 6950000, 14544627076, 14679402876, 0⟩]
private def mask_g6_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (128240, 11340560, 5321088, 1154886880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_45 : checkProfileCanon true 45 6 1 ivs_g6_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_45) (mask := mask_g6_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_46_0 : statsWU 145 65 31 = (127120, 11177040, 5272784, 1131012960) := groupStats_145_65_31
private def ivs_g6_1_46 : List AQInterval := [⟨0, 151, 1, 6018973, 6950000, 2686667108, 2699727797, 0⟩]
private def mask_g6_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (127120, 11177040, 5272784, 1131012960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_46 : checkProfileCanon true 46 6 1 ivs_g6_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_46) (mask := mask_g6_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_47_0 : statsWU 144 65 31 = (126000, 11014640, 5224480, 1107464960) := groupStats_144_65_31
private def ivs_g6_1_47 : List AQInterval := [⟨0, 152, 1, 6150044, 6950000, 0, 0, 0⟩]
private def mask_g6_1_47 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126000, 11014640, 5224480, 1107464960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_47 : checkProfileCanon true 47 6 1 ivs_g6_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_47) (mask := mask_g6_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_47_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_48_0 : statsWU 143 65 31 = (124880, 10853360, 5176176, 1084240640) := groupStats_143_65_31
private def ivs_g6_1_48 : List AQInterval := [⟨0, 153, 1, 6281115, 6950000, 0, 0, 0⟩]
private def mask_g6_1_48 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (124880, 10853360, 5176176, 1084240640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_48 : checkProfileCanon true 48 6 1 ivs_g6_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_48) (mask := mask_g6_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_48_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_49_0 : statsWU 142 65 31 = (123760, 10693200, 5127872, 1061337760) := groupStats_142_65_31
private def ivs_g6_1_49 : List AQInterval := [⟨0, 153, 1, 6412186, 6950000, 0, 0, 0⟩]
private def mask_g6_1_49 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123760, 10693200, 5127872, 1061337760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_49 : checkProfileCanon true 49 6 1 ivs_g6_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_49) (mask := mask_g6_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_49_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_50_0 : statsWU 141 65 31 = (122640, 10534160, 5079568, 1038754080) := groupStats_141_65_31
private def ivs_g6_1_50 : List AQInterval := [⟨0, 154, 1, 6543257, 6950000, 0, 0, 0⟩]
private def mask_g6_1_50 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122640, 10534160, 5079568, 1038754080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_50 : checkProfileCanon true 50 6 1 ivs_g6_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_50) (mask := mask_g6_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_50_0.symm)
    (by decide +kernel)

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | 33 => exact ⟨ivs_g6_1_33, hpr_g6_1_33⟩
  | 34 => exact ⟨ivs_g6_1_34, hpr_g6_1_34⟩
  | 35 => exact ⟨ivs_g6_1_35, hpr_g6_1_35⟩
  | 36 => exact ⟨ivs_g6_1_36, hpr_g6_1_36⟩
  | 37 => exact ⟨ivs_g6_1_37, hpr_g6_1_37⟩
  | 38 => exact ⟨ivs_g6_1_38, hpr_g6_1_38⟩
  | 39 => exact ⟨ivs_g6_1_39, hpr_g6_1_39⟩
  | 40 => exact ⟨ivs_g6_1_40, hpr_g6_1_40⟩
  | 41 => exact ⟨ivs_g6_1_41, hpr_g6_1_41⟩
  | 42 => exact ⟨ivs_g6_1_42, hpr_g6_1_42⟩
  | 43 => exact ⟨ivs_g6_1_43, hpr_g6_1_43⟩
  | 44 => exact ⟨ivs_g6_1_44, hpr_g6_1_44⟩
  | 45 => exact ⟨ivs_g6_1_45, hpr_g6_1_45⟩
  | 46 => exact ⟨ivs_g6_1_46, hpr_g6_1_46⟩
  | 47 => exact ⟨ivs_g6_1_47, hpr_g6_1_47⟩
  | 48 => exact ⟨ivs_g6_1_48, hpr_g6_1_48⟩
  | 49 => exact ⟨ivs_g6_1_49, hpr_g6_1_49⟩
  | 50 => exact ⟨ivs_g6_1_50, hpr_g6_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
