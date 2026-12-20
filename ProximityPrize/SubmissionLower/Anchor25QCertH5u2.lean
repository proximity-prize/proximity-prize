import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g5_2_0 := baseRank_66_30
private abbrev pT_g5_2_0 := tailRank_66_30
private theorem hpT_g5_2_0 : buildWUTables 66 30 = (pB_g5_2_0, pT_g5_2_0) := rank_eq_66_30
private abbrev pB_g5_2_1 := baseRank_68_34
private abbrev pT_g5_2_1 := tailRank_68_34
private theorem hpT_g5_2_1 : buildWUTables 68 34 = (pB_g5_2_1, pT_g5_2_1) := rank_eq_68_34
private abbrev pB_g5_2_5 := baseRank_83_41
private abbrev pT_g5_2_5 := tailRank_83_41
private theorem hpT_g5_2_5 : buildWUTables 83 41 = (pB_g5_2_5, pT_g5_2_5) := rank_eq_83_41
private abbrev pB_g5_2_14 := baseRank_74_34
private abbrev pT_g5_2_14 := tailRank_74_34
private theorem hpT_g5_2_14 : buildWUTables 74 34 = (pB_g5_2_14, pT_g5_2_14) := rank_eq_74_34
private abbrev pB_g5_2_18 := baseRank_61_28
private abbrev pT_g5_2_18 := tailRank_61_28
private theorem hpT_g5_2_18 : buildWUTables 61 28 = (pB_g5_2_18, pT_g5_2_18) := rank_eq_61_28
private abbrev pB_g5_2_20 := baseRank_78_36
private abbrev pT_g5_2_20 := tailRank_78_36
private theorem hpT_g5_2_20 : buildWUTables 78 36 = (pB_g5_2_20, pT_g5_2_20) := rank_eq_78_36
private abbrev pB_g5_2_36 := baseRank_95_45
private abbrev pT_g5_2_36 := tailRank_95_45
private theorem hpT_g5_2_36 : buildWUTables 95 45 = (pB_g5_2_36, pT_g5_2_36) := rank_eq_95_45
private abbrev pB_g5_2_41 := baseRank_92_42
private abbrev pT_g5_2_41 := tailRank_92_42
private theorem hpT_g5_2_41 : buildWUTables 92 42 = (pB_g5_2_41, pT_g5_2_41) := rank_eq_92_42
private abbrev pB_g5_2_46 := baseRank_113_55
private abbrev pT_g5_2_46 := tailRank_113_55
private theorem hpT_g5_2_46 : buildWUTables 113 55 = (pB_g5_2_46, pT_g5_2_46) := rank_eq_113_55
private abbrev pB_g5_2_48 := baseRank_117_53
private abbrev pT_g5_2_48 := tailRank_117_53
private theorem hpT_g5_2_48 : buildWUTables 117 53 = (pB_g5_2_48, pT_g5_2_48) := rank_eq_117_53
private abbrev pB_g5_2_49 := baseRank_113_52
private abbrev pT_g5_2_49 := tailRank_113_52
private theorem hpT_g5_2_49 : buildWUTables 113 52 = (pB_g5_2_49, pT_g5_2_49) := rank_eq_113_52
private abbrev pB_g5_2_55 := baseRank_66_29
private abbrev pT_g5_2_55 := tailRank_66_29
private theorem hpT_g5_2_55 : buildWUTables 66 29 = (pB_g5_2_55, pT_g5_2_55) := rank_eq_66_29
private abbrev pB_g5_2_56 := baseRank_53_23
private abbrev pT_g5_2_56 := tailRank_53_23
private theorem hpT_g5_2_56 : buildWUTables 53 23 = (pB_g5_2_56, pT_g5_2_56) := rank_eq_53_23
private abbrev pB_g5_2_68 := baseRank_138_68
private abbrev pT_g5_2_68 := tailRank_138_68
private theorem hpT_g5_2_68 : buildWUTables 138 68 = (pB_g5_2_68, pT_g5_2_68) := rank_eq_138_68
private abbrev pB_g5_2_74 := baseRank_96_44
private abbrev pT_g5_2_74 := tailRank_96_44
private theorem hpT_g5_2_74 : buildWUTables 96 44 = (pB_g5_2_74, pT_g5_2_74) := rank_eq_96_44
private abbrev pB_g5_2_75 := baseRank_117_54
private abbrev pT_g5_2_75 := tailRank_117_54
private theorem hpT_g5_2_75 : buildWUTables 117 54 = (pB_g5_2_75, pT_g5_2_75) := rank_eq_117_54
private abbrev pB_g5_2_76 := baseRank_117_57
private abbrev pT_g5_2_76 := tailRank_117_57
private theorem hpT_g5_2_76 : buildWUTables 117 57 = (pB_g5_2_76, pT_g5_2_76) := rank_eq_117_57
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_2_0, pT_g5_2_0)
  | 1 => (pB_g5_2_1, pT_g5_2_1)
  | 5 => (pB_g5_2_5, pT_g5_2_5)
  | 14 => (pB_g5_2_14, pT_g5_2_14)
  | 18 => (pB_g5_2_18, pT_g5_2_18)
  | 20 => (pB_g5_2_20, pT_g5_2_20)
  | 36 => (pB_g5_2_36, pT_g5_2_36)
  | 41 => (pB_g5_2_41, pT_g5_2_41)
  | 46 => (pB_g5_2_46, pT_g5_2_46)
  | 48 => (pB_g5_2_48, pT_g5_2_48)
  | 49 => (pB_g5_2_49, pT_g5_2_49)
  | 55 => (pB_g5_2_55, pT_g5_2_55)
  | 56 => (pB_g5_2_56, pT_g5_2_56)
  | 68 => (pB_g5_2_68, pT_g5_2_68)
  | 74 => (pB_g5_2_74, pT_g5_2_74)
  | 75 => (pB_g5_2_75, pT_g5_2_75)
  | 76 => (pB_g5_2_76, pT_g5_2_76)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_14 : statsWU 271 74 34 = (337225, 51759015, 16184980, 9536862195) := groupStats_271_74_34
private def ivs_g5_2_3 : List AQInterval := [⟨14, 227, 7, 386350, 1459081, 15221783846, 13437803449, 0⟩, ⟨14, 196, 2, 1459082, 6950000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (337225, 51759015, 16184980, 9536862195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon true 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_14 : statsWU 270 74 34 = (335790, 51370130, 16114630, 9431474360) := groupStats_270_74_34
private def ivs_g5_2_4 : List AQInterval := [⟨14, 233, 7, 517421, 1537716, 0, 0, 0⟩, ⟨14, 197, 2, 1537717, 6950000, 0, 0, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (335790, 51370130, 16114630, 9431474360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon true 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_14 : statsWU 269 74 34 = (334355, 50982680, 16044280, 9326862860) := groupStats_269_74_34
private def ivs_g5_2_5 : List AQInterval := [⟨14, 229, 7, 648492, 905741, 0, 0, 0⟩, ⟨14, 231, 6, 905742, 1971819, 27174352653, 25704380062, 0⟩, ⟨14, 200, 2, 1971820, 6950000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (334355, 50982680, 16044280, 9326862860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon true 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_5_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_1 : statsWU 263 68 34 = (281750, 41714925, 12477150, 7446874225) := groupStats_263_68_34
private theorem hst_g5_2_6_5 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private def ivs_g5_2_6 : List AQInterval := [⟨1, 232, 6, 779563, 1869609, 0, 0, 0⟩, ⟨5, 216, 2, 1869610, 6950000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 1) || ((i == 5))
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (281750, 41714925, 12477150, 7446874225)
  | 5 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon true 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_6_1.symm | inr hi => subst hi; exact hst_g5_2_6_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_14 : statsWU 267 74 34 = (331485, 50212085, 15903580, 9119957385) := groupStats_267_74_34
private def ivs_g5_2_7 : List AQInterval := [⟨14, 234, 6, 910634, 1887661, 34373439626, 32871826546, 0⟩, ⟨14, 188, 1, 1887662, 6950000, 188812083130, 188817156902, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (331485, 50212085, 15903580, 9119957385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon true 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_7_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_14 : statsWU 266 74 34 = (330050, 49828940, 15833230, 9017657670) := groupStats_266_74_34
private def ivs_g5_2_8 : List AQInterval := [⟨14, 239, 6, 1041705, 2038314, 10268701214, 9151286144, 0⟩, ⟨14, 189, 1, 2038315, 6950000, 201756561661, 201736182852, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (330050, 49828940, 15833230, 9017657670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon true 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_8_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_14 : statsWU 265 74 34 = (328615, 49447230, 15762880, 8916122810) := groupStats_265_74_34
private def ivs_g5_2_9 : List AQInterval := [⟨14, 241, 6, 1172776, 1466828, 0, 0, 0⟩, ⟨14, 236, 5, 1466829, 2585751, 47977824788, 46752095876, 0⟩, ⟨14, 206, 2, 2585752, 6950000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (328615, 49447230, 15762880, 8916122810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon true 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_9_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_0 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) := groupStats_181_66_30
private theorem hst_g5_2_10_41 : statsWU 326 92 42 = (616233, 114212902, 36753175, 25337024332) := groupStats_326_92_42
private def ivs_g5_2_10 : List AQInterval := [⟨41, 302, 7, 1303847, 2175540, 42075228638, 39648517316, 0⟩, ⟨0, 130, 1, 2175541, 6950000, 97913643296, 97919090331, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 0) || ((i == 41))
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170903, 18175362, 7241786, 2265607162)
  | 41 => (616233, 114212902, 36753175, 25337024332)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon true 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_41.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_10_0.symm | inr hi => subst hi; exact hst_g5_2_10_41.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_0 : statsWU 180 66 30 = (169756, 17967755, 7191690, 2228030295) := groupStats_180_66_30
private theorem hst_g5_2_11_41 : statsWU 325 92 42 = (614040, 113497984, 36619488, 25103961064) := groupStats_325_92_42
private def ivs_g5_2_11 : List AQInterval := [⟨41, 307, 7, 1434918, 2295297, 2744172729, 330686133, 0⟩, ⟨0, 130, 1, 2295298, 6950000, 96328064533, 96328771945, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 0) || ((i == 41))
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169756, 17967755, 7191690, 2228030295)
  | 41 => (614040, 113497984, 36619488, 25103961064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon true 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_41.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_11_0.symm | inr hi => subst hi; exact hst_g5_2_11_41.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_5 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_41
private theorem hst_g5_2_12_18 : statsWU 179 61 28 = (147407, 15358922, 5788719, 1887051170) := groupStats_179_61_28
private theorem hst_g5_2_12_46 : statsWU 365 113 55 = (1022588, 214599756, 75020092, 53479571544) := groupStats_365_113_55
private def ivs_g5_2_12 : List AQInterval := [⟨46, 349, 8, 1565989, 2165143, 51564173449, 46488798721, 0⟩, ⟨18, 173, 3, 2165144, 4349645, 16042236733, 15757820173, 0⟩, ⟨5, 278, 3, 4349646, 6950000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 5) || ((i == 18) || ((i == 46)))
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418089, 65263723, 22521121, 12117559573)
  | 18 => (147407, 15358922, 5788719, 1887051170)
  | 46 => (1022588, 214599756, 75020092, 53479571544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon true 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_18.symm | inr hi => subst hi; exact hpT_g5_2_46.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_12_18.symm | inr hi => subst hi; exact hst_g5_2_12_46.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_0 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) := groupStats_178_66_30
private theorem hst_g5_2_13_5 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_41
private theorem hst_g5_2_13_75 : statsWU 374 117 54 = (1114080, 239875680, 84392220, 61277687680) := groupStats_374_117_54
private def ivs_g5_2_13 : List AQInterval := [⟨75, 363, 8, 1697060, 2426349, 77042595668, 71847475390, 0⟩, ⟨0, 155, 2, 2426350, 5487816, 60025352052, 59845599215, 0⟩, ⟨5, 279, 3, 5487817, 6950000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 75)))
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167462, 17555982, 7091498, 2154116468)
  | 5 => (416283, 64772491, 22421490, 11983944469)
  | 75 => (1114080, 239875680, 84392220, 61277687680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon true 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => subst hi; exact hpT_g5_2_75.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_13_5.symm | inr hi => subst hi; exact hst_g5_2_13_75.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_0 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) := groupStats_177_66_30
private theorem hst_g5_2_14_75 : statsWU 373 117 54 = (1110560, 238559200, 84118980, 60785324160) := groupStats_373_117_54
private def ivs_g5_2_14 : List AQInterval := [⟨75, 372, 8, 1828131, 2598994, 8177428628, 3095102017, 0⟩, ⟨0, 132, 1, 2598995, 6950000, 117292235520, 117616113734, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 0) || ((i == 75))
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166315, 17351816, 7041402, 2117774920)
  | 75 => (1110560, 238559200, 84118980, 60785324160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon true 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_75.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_14_0.symm | inr hi => subst hi; exact hst_g5_2_14_75.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_0 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) := groupStats_176_66_30
private theorem hst_g5_2_15_68 : statsWU 425 138 68 = (1748943, 429988496, 156598099, 125002145884) := groupStats_425_138_68
private def ivs_g5_2_15 : List AQInterval := [⟨68, 430, 9, 1959202, 2753682, 0, 0, 0⟩, ⟨0, 133, 1, 2753683, 6950000, 98227049208, 98225470169, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 0) || ((i == 68))
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165168, 17148797, 6991306, 2081840557)
  | 68 => (1748943, 429988496, 156598099, 125002145884)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon true 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_68.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_15_0.symm | inr hi => subst hi; exact hst_g5_2_15_68.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_0 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) := groupStats_175_66_30
private theorem hst_g5_2_16_5 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_41
private theorem hst_g5_2_16_76 : statsWU 344 117 57 = (1013637, 202950294, 76784286, 47866143314) := groupStats_344_117_57
private def ivs_g5_2_16 : List AQInterval := [⟨76, 348, 7, 2090273, 2780118, 87871863917, 79767399704, 0⟩, ⟨0, 162, 2, 2780119, 5966423, 50492075256, 50271689180, 0⟩, ⟨5, 285, 3, 5966424, 6950000, 0, 0, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 76)))
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164021, 16946925, 6941210, 2046311085)
  | 5 => (410865, 63309631, 22122597, 11588968657)
  | 76 => (1013637, 202950294, 76784286, 47866143314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon true 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => subst hi; exact hpT_g5_2_76.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_16_5.symm | inr hi => subst hi; exact hst_g5_2_16_76.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_0 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) := groupStats_174_66_30
private theorem hst_g5_2_17_48 : statsWU 338 117 53 = (984555, 194143950, 74240100, 45030250980) := groupStats_338_117_53
private def ivs_g5_2_17 : List AQInterval := [⟨48, 353, 7, 2221344, 3147933, 6100629351, 2071899801, 0⟩, ⟨0, 135, 1, 3147934, 6950000, 52968103965, 52949794750, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 0) || ((i == 48))
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162874, 16746200, 6891114, 2011184210)
  | 48 => (984555, 194143950, 74240100, 45030250980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon true 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_48.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_17_0.symm | inr hi => subst hi; exact hst_g5_2_17_48.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_5 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_41
private theorem hst_g5_2_18_49 : statsWU 302 113 52 = (809999, 144281688, 58889466, 30025111938) := groupStats_302_113_52
private theorem hst_g5_2_18_56 : statsWU 162 53 23 = (101556, 9524068, 3450008, 1057330144) := groupStats_162_53_23
private def ivs_g5_2_18 : List AQInterval := [⟨49, 316, 6, 2352415, 3438182, 44946397322, 42229643965, 0⟩, ⟨56, 143, 1, 3438183, 6020866, 70968732450, 70859615665, 0⟩, ⟨5, 287, 3, 6020867, 6950000, 0, 0, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 5) || ((i == 49) || ((i == 56)))
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 62343421, 21923335, 11330506579)
  | 49 => (809999, 144281688, 58889466, 30025111938)
  | 56 => (101556, 9524068, 3450008, 1057330144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon true 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_49.symm | inr hi => subst hi; exact hpT_g5_2_56.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_18_49.symm | inr hi => subst hi; exact hst_g5_2_18_56.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_5 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_41
private theorem hst_g5_2_19_74 : statsWU 253 96 44 = (491310, 73461975, 30304260, 12820072215) := groupStats_253_96_44
private def ivs_g5_2_19 : List AQInterval := [⟨74, 273, 5, 2483486, 3792098, 2404494022, 0, 0⟩, ⟨5, 207, 1, 3792099, 6950000, 293477684957, 293333927283, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 5) || ((i == 74))
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (405447, 61863025, 21823704, 11202721243)
  | 74 => (491310, 73461975, 30304260, 12820072215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon true 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => subst hi; exact hpT_g5_2_74.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_19_5.symm | inr hi => subst hi; exact hst_g5_2_19_74.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_5 : statsWU 264 83 41 = (403641, 61384435, 21724073, 11075894893) := groupStats_264_83_41
private theorem hst_g5_2_20_20 : statsWU 203 78 36 = (262515, 31551121, 13145027, 4422625207) := groupStats_203_78_36
private def ivs_g5_2_20 : List AQInterval := [⟨20, 226, 4, 2614557, 3988613, 1097088365, 507520383, 0⟩, ⟨5, 235, 2, 3988614, 6950000, 0, 0, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403641, 61384435, 21724073, 11075894893)
  | 20 => (262515, 31551121, 13145027, 4422625207)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon true 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => subst hi; exact hpT_g5_2_20.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_20_5.symm | inr hi => subst hi; exact hst_g5_2_20_20.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_36 : statsWU 284 95 45 = (557175, 91890865, 34229405, 17882946085) := groupStats_284_95_45
private def ivs_g5_2_21 : List AQInterval := [⟨36, 303, 5, 2745628, 3522527, 27866538532, 26176435368, 0⟩, ⟨36, 272, 3, 3522528, 4888806, 172955689751, 171604824263, 0⟩, ⟨36, 301, 3, 4888807, 6950000, 0, 0, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 36)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (557175, 91890865, 34229405, 17882946085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon true 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_36.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_36.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_0 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) := groupStats_169_66_30
private def ivs_g5_2_22 : List AQInterval := [⟨0, 191, 3, 2876699, 4795777, 2989328060, 2706588100, 0⟩, ⟨0, 173, 2, 4795778, 6950000, 0, 0, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157139, 15759780, 6640634, 1841508500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon true 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_0 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) := groupStats_168_66_30
private def ivs_g5_2_23 : List AQInterval := [⟨0, 195, 3, 3007770, 4885219, 0, 0, 0⟩, ⟨0, 174, 2, 4885220, 6950000, 0, 0, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155992, 15565937, 6590538, 1808749033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon true 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_0 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) := groupStats_167_66_30
private def ivs_g5_2_24 : List AQInterval := [⟨0, 195, 3, 3138841, 4601158, 0, 0, 0⟩, ⟨0, 174, 2, 4601159, 6950000, 0, 0, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154845, 15373241, 6540442, 1776376105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon true 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_55 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) := groupStats_185_66_29
private def ivs_g5_2_25 : List AQInterval := [⟨55, 211, 3, 3269912, 4075453, 843657750, 512916841, 0⟩, ⟨55, 197, 2, 4075454, 5794221, 18659332975, 18426001349, 0⟩, ⟨55, 212, 2, 5794222, 6950000, 0, 0, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 55)
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (174420, 18900535, 7374725, 2405288375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon true 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_55.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_25_55.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_55 : statsWU 184 66 29 = (173280, 18689635, 7325070, 2366271875) := groupStats_184_66_29
private def ivs_g5_2_26 : List AQInterval := [⟨55, 214, 3, 3400983, 4122142, 0, 0, 0⟩, ⟨55, 198, 2, 4122143, 5809960, 22522494953, 22263179390, 0⟩, ⟨55, 212, 2, 5809961, 6950000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 55)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (173280, 18689635, 7325070, 2366271875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon true 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_55.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_55.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_36 : statsWU 278 95 45 = (543099, 87928471, 33341375, 16767491119) := groupStats_278_95_45
private def ivs_g5_2_27 : List AQInterval := [⟨36, 302, 4, 3532054, 4579952, 44600428140, 42980810342, 0⟩, ⟨36, 262, 2, 4579953, 6898795, 249053513820, 248167264193, 0⟩, ⟨36, 316, 3, 6898796, 6950000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 36)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (543099, 87928471, 33341375, 16767491119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon true 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_36.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_36.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_0 : statsWU 163 66 30 = (150257, 14613927, 6340058, 1650703903) := groupStats_163_66_30
private def ivs_g5_2_28 : List AQInterval := [⟨0, 176, 2, 3663125, 6486143, 30949005827, 30509810843, 0⟩, ⟨0, 190, 2, 6486144, 6950000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150257, 14613927, 6340058, 1650703903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon true 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_0 : statsWU 162 66 30 = (149110, 14426966, 6289962, 1620229260) := groupStats_162_66_30
private def ivs_g5_2_29 : List AQInterval := [⟨0, 181, 2, 3794196, 6852296, 25360321720, 25110988567, 0⟩, ⟨0, 194, 2, 6852297, 6950000, 0, 0, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149110, 14426966, 6289962, 1620229260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon true 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_0 : statsWU 161 66 30 = (147963, 14241152, 6239866, 1590127392) := groupStats_161_66_30
private def ivs_g5_2_30 : List AQInterval := [⟨0, 179, 2, 3925267, 6950000, 469860277, 299656456, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147963, 14241152, 6239866, 1590127392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon true 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_0 : statsWU 160 66 30 = (146816, 14056485, 6189770, 1560396005) := groupStats_160_66_30
private def ivs_g5_2_31 : List AQInterval := [⟨0, 180, 2, 4056338, 6950000, 0, 0, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146816, 14056485, 6189770, 1560396005)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon true 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_0 : statsWU 159 66 30 = (145669, 13872965, 6139674, 1531032805) := groupStats_159_66_30
private def ivs_g5_2_32 : List AQInterval := [⟨0, 181, 2, 4187409, 6950000, 0, 0, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145669, 13872965, 6139674, 1531032805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon true 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_33_0 : statsWU 158 66 30 = (144522, 13690592, 6089578, 1502035498) := groupStats_158_66_30
private def ivs_g5_2_33 : List AQInterval := [⟨0, 182, 2, 4318480, 6950000, 0, 0, 0⟩]
private def mask_g5_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144522, 13690592, 6089578, 1502035498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_33 : checkProfileCanon true 33 5 2 ivs_g5_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_33) (mask := mask_g5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_34_0 : statsWU 157 66 30 = (143375, 13509366, 6039482, 1473401790) := groupStats_157_66_30
private def ivs_g5_2_34 : List AQInterval := [⟨0, 183, 2, 4449551, 6950000, 0, 0, 0⟩]
private def mask_g5_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143375, 13509366, 6039482, 1473401790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_34 : checkProfileCanon true 34 5 2 ivs_g5_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_34) (mask := mask_g5_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_35_0 : statsWU 156 66 30 = (142228, 13329287, 5989386, 1445129387) := groupStats_156_66_30
private def ivs_g5_2_35 : List AQInterval := [⟨0, 185, 2, 4580622, 6950000, 0, 0, 0⟩]
private def mask_g5_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142228, 13329287, 5989386, 1445129387)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_35 : checkProfileCanon true 35 5 2 ivs_g5_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_35) (mask := mask_g5_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_36_0 : statsWU 155 66 30 = (141081, 13150355, 5939290, 1417215995) := groupStats_155_66_30
private def ivs_g5_2_36 : List AQInterval := [⟨0, 186, 2, 4711693, 6950000, 0, 0, 0⟩]
private def mask_g5_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141081, 13150355, 5939290, 1417215995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_36 : checkProfileCanon true 36 5 2 ivs_g5_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_36) (mask := mask_g5_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_37_0 : statsWU 154 66 30 = (139934, 12972570, 5889194, 1389659320) := groupStats_154_66_30
private def ivs_g5_2_37 : List AQInterval := [⟨0, 188, 2, 4842764, 6950000, 0, 0, 0⟩]
private def mask_g5_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139934, 12972570, 5889194, 1389659320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_37 : checkProfileCanon true 37 5 2 ivs_g5_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_37) (mask := mask_g5_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_38_0 : statsWU 153 66 30 = (138787, 12795932, 5839098, 1362457068) := groupStats_153_66_30
private def ivs_g5_2_38 : List AQInterval := [⟨0, 190, 2, 4973835, 6950000, 0, 0, 0⟩]
private def mask_g5_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138787, 12795932, 5839098, 1362457068)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_38 : checkProfileCanon true 38 5 2 ivs_g5_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_38) (mask := mask_g5_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_39_0 : statsWU 152 66 30 = (137640, 12620441, 5789002, 1335606945) := groupStats_152_66_30
private def ivs_g5_2_39 : List AQInterval := [⟨0, 192, 2, 5104906, 6950000, 0, 0, 0⟩]
private def mask_g5_2_39 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137640, 12620441, 5789002, 1335606945)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_39 : checkProfileCanon true 39 5 2 ivs_g5_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_39) (mask := mask_g5_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_39_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_40_0 : statsWU 151 66 30 = (136493, 12446097, 5738906, 1309106657) := groupStats_151_66_30
private def ivs_g5_2_40 : List AQInterval := [⟨0, 197, 2, 5235977, 6762742, 0, 0, 0⟩, ⟨0, 155, 1, 6762743, 6950000, 0, 0, 0⟩]
private def mask_g5_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136493, 12446097, 5738906, 1309106657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_40 : checkProfileCanon true 40 5 2 ivs_g5_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_40) (mask := mask_g5_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_41_0 : statsWU 150 66 30 = (135346, 12272900, 5688810, 1282953910) := groupStats_150_66_30
private def ivs_g5_2_41 : List AQInterval := [⟨0, 149, 1, 5367048, 6950000, 42428593233, 42461491081, 0⟩]
private def mask_g5_2_41 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135346, 12272900, 5688810, 1282953910)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_41 : checkProfileCanon true 41 5 2 ivs_g5_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_41) (mask := mask_g5_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_41_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_42_0 : statsWU 149 66 30 = (134199, 12100850, 5638714, 1257146410) := groupStats_149_66_30
private def ivs_g5_2_42 : List AQInterval := [⟨0, 148, 1, 5498119, 6950000, 27191043120, 27201449205, 0⟩]
private def mask_g5_2_42 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (134199, 12100850, 5638714, 1257146410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_42 : checkProfileCanon true 42 5 2 ivs_g5_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_42) (mask := mask_g5_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_42_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_43_0 : statsWU 148 66 30 = (133052, 11929947, 5588618, 1231681863) := groupStats_148_66_30
private def ivs_g5_2_43 : List AQInterval := [⟨0, 149, 1, 5629190, 6950000, 15423414279, 15414940481, 0⟩]
private def mask_g5_2_43 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (133052, 11929947, 5588618, 1231681863)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_43 : checkProfileCanon true 43 5 2 ivs_g5_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_43) (mask := mask_g5_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_43_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_44_0 : statsWU 147 66 30 = (131905, 11760191, 5538522, 1206557975) := groupStats_147_66_30
private def ivs_g5_2_44 : List AQInterval := [⟨0, 150, 1, 5760261, 6950000, 6394126908, 6380822846, 0⟩]
private def mask_g5_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (131905, 11760191, 5538522, 1206557975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_44 : checkProfileCanon true 44 5 2 ivs_g5_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_44) (mask := mask_g5_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_45_0 : statsWU 146 66 30 = (130758, 11591582, 5488426, 1181772452) := groupStats_146_66_30
private def ivs_g5_2_45 : List AQInterval := [⟨0, 150, 1, 5891332, 6950000, 0, 0, 0⟩]
private def mask_g5_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130758, 11591582, 5488426, 1181772452)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_45 : checkProfileCanon true 45 5 2 ivs_g5_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_45) (mask := mask_g5_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_46_0 : statsWU 145 66 30 = (129611, 11424120, 5438330, 1157323000) := groupStats_145_66_30
private def ivs_g5_2_46 : List AQInterval := [⟨0, 151, 1, 6022403, 6950000, 0, 0, 0⟩]
private def mask_g5_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (129611, 11424120, 5438330, 1157323000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_46 : checkProfileCanon true 46 5 2 ivs_g5_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_46) (mask := mask_g5_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_47_0 : statsWU 144 66 30 = (128464, 11257805, 5388234, 1133207325) := groupStats_144_66_30
private def ivs_g5_2_47 : List AQInterval := [⟨0, 152, 1, 6153474, 6950000, 0, 0, 0⟩]
private def mask_g5_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (128464, 11257805, 5388234, 1133207325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_47 : checkProfileCanon true 47 5 2 ivs_g5_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_47) (mask := mask_g5_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_48_0 : statsWU 143 66 30 = (127317, 11092637, 5338138, 1109423133) := groupStats_143_66_30
private def ivs_g5_2_48 : List AQInterval := [⟨0, 153, 1, 6284545, 6950000, 0, 0, 0⟩]
private def mask_g5_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (127317, 11092637, 5338138, 1109423133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_48 : checkProfileCanon true 48 5 2 ivs_g5_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_48) (mask := mask_g5_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_49_0 : statsWU 142 66 30 = (126170, 10928616, 5288042, 1085968130) := groupStats_142_66_30
private def ivs_g5_2_49 : List AQInterval := [⟨0, 153, 1, 6415616, 6950000, 0, 0, 0⟩]
private def mask_g5_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126170, 10928616, 5288042, 1085968130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_49 : checkProfileCanon true 49 5 2 ivs_g5_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_49) (mask := mask_g5_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_50_0 : statsWU 141 66 30 = (125023, 10765742, 5237946, 1062840022) := groupStats_141_66_30
private def ivs_g5_2_50 : List AQInterval := [⟨0, 154, 1, 6546687, 6950000, 0, 0, 0⟩]
private def mask_g5_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125023, 10765742, 5237946, 1062840022)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_50 : checkProfileCanon true 50 5 2 ivs_g5_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_50) (mask := mask_g5_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g5_2_3, hpr_g5_2_3⟩
  | 4 => exact ⟨ivs_g5_2_4, hpr_g5_2_4⟩
  | 5 => exact ⟨ivs_g5_2_5, hpr_g5_2_5⟩
  | 6 => exact ⟨ivs_g5_2_6, hpr_g5_2_6⟩
  | 7 => exact ⟨ivs_g5_2_7, hpr_g5_2_7⟩
  | 8 => exact ⟨ivs_g5_2_8, hpr_g5_2_8⟩
  | 9 => exact ⟨ivs_g5_2_9, hpr_g5_2_9⟩
  | 10 => exact ⟨ivs_g5_2_10, hpr_g5_2_10⟩
  | 11 => exact ⟨ivs_g5_2_11, hpr_g5_2_11⟩
  | 12 => exact ⟨ivs_g5_2_12, hpr_g5_2_12⟩
  | 13 => exact ⟨ivs_g5_2_13, hpr_g5_2_13⟩
  | 14 => exact ⟨ivs_g5_2_14, hpr_g5_2_14⟩
  | 15 => exact ⟨ivs_g5_2_15, hpr_g5_2_15⟩
  | 16 => exact ⟨ivs_g5_2_16, hpr_g5_2_16⟩
  | 17 => exact ⟨ivs_g5_2_17, hpr_g5_2_17⟩
  | 18 => exact ⟨ivs_g5_2_18, hpr_g5_2_18⟩
  | 19 => exact ⟨ivs_g5_2_19, hpr_g5_2_19⟩
  | 20 => exact ⟨ivs_g5_2_20, hpr_g5_2_20⟩
  | 21 => exact ⟨ivs_g5_2_21, hpr_g5_2_21⟩
  | 22 => exact ⟨ivs_g5_2_22, hpr_g5_2_22⟩
  | 23 => exact ⟨ivs_g5_2_23, hpr_g5_2_23⟩
  | 24 => exact ⟨ivs_g5_2_24, hpr_g5_2_24⟩
  | 25 => exact ⟨ivs_g5_2_25, hpr_g5_2_25⟩
  | 26 => exact ⟨ivs_g5_2_26, hpr_g5_2_26⟩
  | 27 => exact ⟨ivs_g5_2_27, hpr_g5_2_27⟩
  | 28 => exact ⟨ivs_g5_2_28, hpr_g5_2_28⟩
  | 29 => exact ⟨ivs_g5_2_29, hpr_g5_2_29⟩
  | 30 => exact ⟨ivs_g5_2_30, hpr_g5_2_30⟩
  | 31 => exact ⟨ivs_g5_2_31, hpr_g5_2_31⟩
  | 32 => exact ⟨ivs_g5_2_32, hpr_g5_2_32⟩
  | 33 => exact ⟨ivs_g5_2_33, hpr_g5_2_33⟩
  | 34 => exact ⟨ivs_g5_2_34, hpr_g5_2_34⟩
  | 35 => exact ⟨ivs_g5_2_35, hpr_g5_2_35⟩
  | 36 => exact ⟨ivs_g5_2_36, hpr_g5_2_36⟩
  | 37 => exact ⟨ivs_g5_2_37, hpr_g5_2_37⟩
  | 38 => exact ⟨ivs_g5_2_38, hpr_g5_2_38⟩
  | 39 => exact ⟨ivs_g5_2_39, hpr_g5_2_39⟩
  | 40 => exact ⟨ivs_g5_2_40, hpr_g5_2_40⟩
  | 41 => exact ⟨ivs_g5_2_41, hpr_g5_2_41⟩
  | 42 => exact ⟨ivs_g5_2_42, hpr_g5_2_42⟩
  | 43 => exact ⟨ivs_g5_2_43, hpr_g5_2_43⟩
  | 44 => exact ⟨ivs_g5_2_44, hpr_g5_2_44⟩
  | 45 => exact ⟨ivs_g5_2_45, hpr_g5_2_45⟩
  | 46 => exact ⟨ivs_g5_2_46, hpr_g5_2_46⟩
  | 47 => exact ⟨ivs_g5_2_47, hpr_g5_2_47⟩
  | 48 => exact ⟨ivs_g5_2_48, hpr_g5_2_48⟩
  | 49 => exact ⟨ivs_g5_2_49, hpr_g5_2_49⟩
  | 50 => exact ⟨ivs_g5_2_50, hpr_g5_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
