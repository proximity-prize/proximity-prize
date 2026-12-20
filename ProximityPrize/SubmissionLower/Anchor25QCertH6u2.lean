import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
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

private abbrev pB_g6_2_0 := baseRank_65_30
private abbrev pT_g6_2_0 := tailRank_65_30
private theorem hpT_g6_2_0 : buildWUTables 65 30 = (pB_g6_2_0, pT_g6_2_0) := rank_eq_65_30
private abbrev pB_g6_2_2 := baseRank_64_32
private abbrev pT_g6_2_2 := tailRank_64_32
private theorem hpT_g6_2_2 : buildWUTables 64 32 = (pB_g6_2_2, pT_g6_2_2) := rank_eq_64_32
private abbrev pB_g6_2_5 := baseRank_82_41
private abbrev pT_g6_2_5 := tailRank_82_41
private theorem hpT_g6_2_5 : buildWUTables 82 41 = (pB_g6_2_5, pT_g6_2_5) := rank_eq_82_41
private abbrev pB_g6_2_9 := baseRank_79_38
private abbrev pT_g6_2_9 := tailRank_79_38
private theorem hpT_g6_2_9 : buildWUTables 79 38 = (pB_g6_2_9, pT_g6_2_9) := rank_eq_79_38
private abbrev pB_g6_2_14 := baseRank_73_34
private abbrev pT_g6_2_14 := tailRank_73_34
private theorem hpT_g6_2_14 : buildWUTables 73 34 = (pB_g6_2_14, pT_g6_2_14) := rank_eq_73_34
private abbrev pB_g6_2_36 := baseRank_94_45
private abbrev pT_g6_2_36 := tailRank_94_45
private theorem hpT_g6_2_36 : buildWUTables 94 45 = (pB_g6_2_36, pT_g6_2_36) := rank_eq_94_45
private abbrev pB_g6_2_42 := baseRank_97_45
private abbrev pT_g6_2_42 := tailRank_97_45
private theorem hpT_g6_2_42 : buildWUTables 97 45 = (pB_g6_2_42, pT_g6_2_42) := rank_eq_97_45
private abbrev pB_g6_2_44 := baseRank_106_49
private abbrev pT_g6_2_44 := tailRank_106_49
private theorem hpT_g6_2_44 : buildWUTables 106 49 = (pB_g6_2_44, pT_g6_2_44) := rank_eq_106_49
private abbrev pB_g6_2_48 := baseRank_116_53
private abbrev pT_g6_2_48 := tailRank_116_53
private theorem hpT_g6_2_48 : buildWUTables 116 53 = (pB_g6_2_48, pT_g6_2_48) := rank_eq_116_53
private abbrev pB_g6_2_51 := baseRank_87_41
private abbrev pT_g6_2_51 := tailRank_87_41
private theorem hpT_g6_2_51 : buildWUTables 87 41 = (pB_g6_2_51, pT_g6_2_51) := rank_eq_87_41
private abbrev pB_g6_2_54 := baseRank_85_41
private abbrev pT_g6_2_54 := tailRank_85_41
private theorem hpT_g6_2_54 : buildWUTables 85 41 = (pB_g6_2_54, pT_g6_2_54) := rank_eq_85_41
private abbrev pB_g6_2_55 := baseRank_65_29
private abbrev pT_g6_2_55 := tailRank_65_29
private theorem hpT_g6_2_55 : buildWUTables 65 29 = (pB_g6_2_55, pT_g6_2_55) := rank_eq_65_29
private abbrev pB_g6_2_57 := baseRank_84_42
private abbrev pT_g6_2_57 := tailRank_84_42
private theorem hpT_g6_2_57 : buildWUTables 84 42 = (pB_g6_2_57, pT_g6_2_57) := rank_eq_84_42
private abbrev pB_g6_2_63 := baseRank_129_60
private abbrev pT_g6_2_63 := tailRank_129_60
private theorem hpT_g6_2_63 : buildWUTables 129 60 = (pB_g6_2_63, pT_g6_2_63) := rank_eq_129_60
private abbrev pB_g6_2_64 := baseRank_117_58
private abbrev pT_g6_2_64 := tailRank_117_58
private theorem hpT_g6_2_64 : buildWUTables 117 58 = (pB_g6_2_64, pT_g6_2_64) := rank_eq_117_58
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 2 => (pB_g6_2_2, pT_g6_2_2)
  | 5 => (pB_g6_2_5, pT_g6_2_5)
  | 9 => (pB_g6_2_9, pT_g6_2_9)
  | 14 => (pB_g6_2_14, pT_g6_2_14)
  | 36 => (pB_g6_2_36, pT_g6_2_36)
  | 42 => (pB_g6_2_42, pT_g6_2_42)
  | 44 => (pB_g6_2_44, pT_g6_2_44)
  | 48 => (pB_g6_2_48, pT_g6_2_48)
  | 51 => (pB_g6_2_51, pT_g6_2_51)
  | 54 => (pB_g6_2_54, pT_g6_2_54)
  | 55 => (pB_g6_2_55, pT_g6_2_55)
  | 57 => (pB_g6_2_57, pT_g6_2_57)
  | 63 => (pB_g6_2_63, pT_g6_2_63)
  | 64 => (pB_g6_2_64, pT_g6_2_64)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_14 : statsWU 270 73 34 = (328300, 50147300, 15560370, 9202867800) := groupStats_270_73_34
private def ivs_g6_2_4 : List AQInterval := [⟨14, 228, 6, 513991, 1577177, 0, 0, 0⟩, ⟨14, 186, 1, 1577178, 6950000, 97500100308, 97575933391, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (328300, 50147300, 15560370, 9202867800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_14 : statsWU 269 73 34 = (326900, 49769300, 15492610, 9100807800) := groupStats_269_73_34
private def ivs_g6_2_5 : List AQInterval := [⟨14, 226, 6, 645062, 993435, 0, 0, 0⟩, ⟨14, 230, 5, 993436, 2346264, 31144277483, 28934861330, 0⟩, ⟨14, 204, 2, 2346265, 6950000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (326900, 49769300, 15492610, 9100807800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_14 : statsWU 268 73 34 = (325500, 49392700, 15424850, 8999502400) := groupStats_268_73_34
private def ivs_g6_2_6 : List AQInterval := [⟨14, 231, 6, 776133, 910587, 0, 0, 0⟩, ⟨14, 228, 5, 910588, 2150555, 49189864894, 47628244664, 0⟩, ⟨14, 204, 2, 2150556, 6950000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (325500, 49392700, 15424850, 8999502400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_14 : statsWU 267 73 34 = (324100, 49017500, 15357090, 8898948800) := groupStats_267_73_34
private def ivs_g6_2_7 : List AQInterval := [⟨14, 231, 5, 907204, 2151402, 50024320781, 48461880663, 0⟩, ⟨14, 205, 2, 2151403, 6950000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (324100, 49017500, 15357090, 8898948800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_14 : statsWU 266 73 34 = (322700, 48643700, 15289330, 8799144200) := groupStats_266_73_34
private def ivs_g6_2_8 : List AQInterval := [⟨14, 236, 5, 1038275, 2332355, 29450745333, 28267777483, 0⟩, ⟨14, 207, 2, 2332356, 6950000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (322700, 48643700, 15289330, 8799144200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_14 : statsWU 265 73 34 = (321300, 48271300, 15221570, 8700085800) := groupStats_265_73_34
private def ivs_g6_2_9 : List AQInterval := [⟨14, 240, 5, 1169346, 2466881, 10704335206, 9769301436, 0⟩, ⟨14, 208, 2, 2466882, 6950000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (321300, 48271300, 15221570, 8700085800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_14 : statsWU 264 73 34 = (319900, 47900300, 15153810, 8601770800) := groupStats_264_73_34
private def ivs_g6_2_10 : List AQInterval := [⟨14, 244, 5, 1300417, 2516268, 0, 0, 0⟩, ⟨14, 209, 2, 2516269, 6950000, 1963061146, 1747300583, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319900, 47900300, 15153810, 8601770800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_2 : statsWU 248 64 32 = (236313, 32985084, 9847024, 5552806644) := groupStats_248_64_32
private theorem hst_g6_2_11_5 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_41
private theorem hst_g6_2_11_14 : statsWU 263 73 34 = (318500, 47530700, 15086050, 8504196400) := groupStats_263_73_34
private def ivs_g6_2_11 : List AQInterval := [⟨14, 243, 5, 1431488, 1598729, 0, 0, 0⟩, ⟨2, 223, 4, 1598730, 2940285, 9577734601, 9040267809, 0⟩, ⟨5, 227, 2, 2940286, 6950000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 14)))
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (236313, 32985084, 9847024, 5552806644)
  | 5 => (411012, 64269723, 21883463, 11969461035)
  | 14 => (318500, 47530700, 15086050, 8504196400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_5.symm | inr hi => subst hi; exact hst_g6_2_11_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_5 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_41
private theorem hst_g6_2_12_9 : statsWU 287 79 38 = (407043, 66225705, 20908706, 12925065699) := groupStats_287_79_38
private def ivs_g6_2_12 : List AQInterval := [⟨9, 266, 5, 1562559, 2763579, 14513383730, 13330718249, 0⟩, ⟨5, 202, 1, 2763580, 6950000, 387531206235, 387406852331, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 5) || ((i == 9))
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (409248, 63788151, 21787318, 11837991879)
  | 9 => (407043, 66225705, 20908706, 12925065699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_9.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_12_5.symm | inr hi => subst hi; exact hst_g6_2_12_9.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_5 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private theorem hst_g6_2_13_9 : statsWU 286 79 38 = (405405, 65755599, 20822763, 12790145277) := groupStats_286_79_38
private def ivs_g6_2_13 : List AQInterval := [⟨9, 270, 5, 1693630, 2815082, 3526503494, 2358232990, 0⟩, ⟨5, 228, 2, 2815083, 5324624, 240739614931, 240227829098, 0⟩, ⟨5, 287, 3, 5324625, 6950000, 0, 0, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 5) || ((i == 9))
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407484, 63308343, 21691173, 11707484103)
  | 9 => (405405, 65755599, 20822763, 12790145277)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_9.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_13_5.symm | inr hi => subst hi; exact hst_g6_2_13_9.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_5 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private theorem hst_g6_2_14_42 : statsWU 341 97 45 = (715553, 138853852, 45044971, 32227724522) := groupStats_341_97_45
private def ivs_g6_2_14 : List AQInterval := [⟨42, 327, 6, 1824701, 2868957, 9055559575, 6576829128, 0⟩, ⟨5, 226, 2, 2868958, 4968497, 249449205467, 248897113076, 0⟩, ⟨5, 289, 3, 4968498, 6950000, 0, 0, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (405720, 62830299, 21595028, 11577934179)
  | 42 => (715553, 138853852, 45044971, 32227724522)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_42.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_14_5.symm | inr hi => subst hi; exact hst_g6_2_14_42.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_0 : statsWU 176 65 30 = (161262, 16706706, 6733510, 2026480416) := groupStats_176_65_30
private theorem hst_g6_2_15_64 : statsWU 415 117 58 = (1265550, 298574810, 96413670, 84292328860) := groupStats_415_117_58
private def ivs_g6_2_15 : List AQInterval := [⟨64, 399, 7, 1955772, 2944402, 25711161895, 20686343279, 0⟩, ⟨0, 134, 1, 2944403, 6950000, 66974362680, 66950318332, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 0) || ((i == 64))
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161262, 16706706, 6733510, 2026480416)
  | 64 => (1265550, 298574810, 96413670, 84292328860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_64.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_15_0.symm | inr hi => subst hi; exact hst_g6_2_15_64.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_0 : statsWU 175 65 30 = (160146, 16510290, 6685460, 1991911200) := groupStats_175_65_30
private theorem hst_g6_2_16_44 : statsWU 339 106 49 = (832300, 162422475, 57109825, 37612169875) := groupStats_339_106_49
private def ivs_g6_2_16 : List AQInterval := [⟨44, 333, 6, 2086843, 3099203, 23043622620, 17329663966, 0⟩, ⟨0, 135, 1, 3099204, 6950000, 56902504680, 56877933645, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 0) || ((i == 44))
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160146, 16510290, 6685460, 1991911200)
  | 44 => (832300, 162422475, 57109825, 37612169875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_44.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_16_0.symm | inr hi => subst hi; exact hst_g6_2_16_44.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_0 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) := groupStats_174_65_30
private theorem hst_g6_2_17_44 : statsWU 338 106 49 = (829400, 161439375, 56905900, 37278898975) := groupStats_338_106_49
private def ivs_g6_2_17 : List AQInterval := [⟨44, 340, 6, 2217914, 3194044, 0, 0, 0⟩, ⟨0, 135, 1, 3194045, 6950000, 57476267839, 57448911717, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 0) || ((i == 44))
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159030, 16314990, 6637410, 1957733700)
  | 44 => (829400, 161439375, 56905900, 37278898975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_44.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_17_0.symm | inr hi => subst hi; exact hst_g6_2_17_44.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_36 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) := groupStats_287_94_45
private def ivs_g6_2_18 : List AQInterval := [⟨36, 291, 5, 2348985, 3043898, 2006288213, 347136008, 0⟩, ⟨36, 291, 4, 3043899, 4294803, 20462787730, 19180243612, 0⟩, ⟨36, 248, 2, 4294804, 6950000, 0, 0, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (554300, 92125925, 33731685, 18100562425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_5 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_41
private theorem hst_g6_2_19_48 : statsWU 336 116 53 = (964224, 188942688, 72138483, 43559083296) := groupStats_336_116_53
private def ivs_g6_2_19 : List AQInterval := [⟨48, 351, 6, 2480056, 3576423, 4142851023, 297544661, 0⟩, ⟨5, 236, 2, 3576424, 5816812, 197649125582, 197016803523, 0⟩, ⟨5, 296, 3, 5816813, 6950000, 0, 0, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 5) || ((i == 48))
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396900, 60466539, 21114303, 10944428859)
  | 48 => (964224, 188942688, 72138483, 43559083296)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_48.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_19_5.symm | inr hi => subst hi; exact hst_g6_2_19_48.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_5 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private theorem hst_g6_2_20_63 : statsWU 346 129 60 = (1206275, 246054480, 100241910, 58643398590) := groupStats_346_129_60
private def ivs_g6_2_20 : List AQInterval := [⟨63, 362, 6, 2611127, 3743892, 101185878747, 93829785949, 0⟩, ⟨5, 239, 2, 3743893, 6101170, 184033286858, 183395185287, 0⟩, ⟨5, 297, 3, 6101171, 6950000, 0, 0, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 5) || ((i == 63))
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395136, 59999079, 21018158, 10820551959)
  | 63 => (1206275, 246054480, 100241910, 58643398590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_63.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_20_5.symm | inr hi => subst hi; exact hst_g6_2_20_63.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_5 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private theorem hst_g6_2_21_57 : statsWU 238 84 42 = (364253, 50710674, 19769379, 8293719084) := groupStats_238_84_42
private def ivs_g6_2_21 : List AQInterval := [⟨57, 255, 4, 2742198, 4086148, 657178115, 0, 0⟩, ⟨5, 209, 1, 4086149, 6950000, 330199060754, 330041851798, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 5) || ((i == 57))
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393372, 59533383, 20922013, 10697608215)
  | 57 => (364253, 50710674, 19769379, 8293719084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_57.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_21_5.symm | inr hi => subst hi; exact hst_g6_2_21_57.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_5 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private theorem hst_g6_2_22_54 : statsWU 252 85 41 = (397845, 58284450, 21870002, 10070265870) := groupStats_252_85_41
private def ivs_g6_2_22 : List AQInterval := [⟨54, 267, 4, 2873269, 3926341, 51159123, 0, 0⟩, ⟨5, 239, 2, 3926342, 6087316, 160290722168, 159732700833, 0⟩, ⟨5, 299, 3, 6087317, 6950000, 0, 0, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391608, 59069451, 20825868, 10575594099)
  | 54 => (397845, 58284450, 21870002, 10070265870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_22_5.symm | inr hi => subst hi; exact hst_g6_2_22_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_5 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private theorem hst_g6_2_23_54 : statsWU 251 85 41 = (395955, 57808170, 21763273, 9950243310) := groupStats_251_85_41
private def ivs_g6_2_23 : List AQInterval := [⟨54, 272, 4, 3004340, 3921774, 0, 0, 0⟩, ⟨5, 273, 3, 3921775, 5720600, 14078412604, 13266454367, 0⟩, ⟨5, 300, 3, 5720601, 6950000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389844, 58607283, 20729723, 10454506083)
  | 54 => (395955, 57808170, 21763273, 9950243310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_23_5.symm | inr hi => subst hi; exact hst_g6_2_23_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_36 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) := groupStats_281_94_45
private def ivs_g6_2_24 : List AQInterval := [⟨36, 291, 4, 3135411, 3940264, 63316303238, 61160042209, 0⟩, ⟨36, 286, 3, 3940265, 5619398, 91247035162, 89857318725, 0⟩, ⟨36, 308, 3, 5619399, 6950000, 0, 0, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (540500, 88199825, 32869875, 16983546725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_36 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) := groupStats_280_94_45
private def ivs_g6_2_25 : List AQInterval := [⟨36, 299, 4, 3266482, 4274410, 40053653917, 38156821030, 0⟩, ⟨36, 294, 3, 4274411, 6157655, 35273387281, 34225847664, 0⟩, ⟨36, 309, 3, 6157656, 6950000, 0, 0, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (538200, 87553525, 32726240, 16801936425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_36 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) := groupStats_279_94_45
private def ivs_g6_2_26 : List AQInterval := [⟨36, 304, 4, 3397553, 4469195, 18683629444, 17339902581, 0⟩, ⟨36, 261, 2, 4469196, 6624499, 239463623920, 238440081080, 0⟩, ⟨36, 312, 3, 6624500, 6950000, 0, 0, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (535900, 86909525, 32582605, 16621616425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_36 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) := groupStats_278_94_45
private def ivs_g6_2_27 : List AQInterval := [⟨36, 308, 4, 3528624, 4603635, 0, 0, 0⟩, ⟨36, 263, 2, 4603636, 6832625, 220259107989, 219274983423, 0⟩, ⟨36, 315, 3, 6832626, 6950000, 0, 0, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (533600, 86267825, 32438970, 16442582125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_36 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) := groupStats_277_94_45
private def ivs_g6_2_28 : List AQInterval := [⟨36, 312, 4, 3659695, 4616250, 0, 0, 0⟩, ⟨36, 261, 2, 4616251, 6538070, 227819916488, 226784169786, 0⟩, ⟨36, 310, 3, 6538071, 6950000, 0, 0, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (531300, 85628425, 32295335, 16264828925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_0 : statsWU 162 65 30 = (145638, 14058438, 6060810, 1577345100) := groupStats_162_65_30
private def ivs_g6_2_29 : List AQInterval := [⟨0, 182, 2, 3790766, 6668985, 17430208816, 17108953391, 0⟩, ⟨0, 192, 2, 6668986, 6950000, 0, 0, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145638, 14058438, 6060810, 1577345100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_0 : statsWU 161 65 30 = (144522, 13877646, 6012760, 1548056796) := groupStats_161_65_30
private def ivs_g6_2_30 : List AQInterval := [⟨0, 186, 2, 3921837, 6950000, 11494224144, 11250740858, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144522, 13877646, 6012760, 1548056796)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_0 : statsWU 160 65 30 = (143406, 13697970, 5964710, 1519128960) := groupStats_160_65_30
private def ivs_g6_2_31 : List AQInterval := [⟨0, 185, 2, 4052908, 6950000, 0, 0, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143406, 13697970, 5964710, 1519128960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_0 : statsWU 159 65 30 = (142290, 13519410, 5916660, 1490559360) := groupStats_159_65_30
private def ivs_g6_2_32 : List AQInterval := [⟨0, 186, 2, 4183979, 6950000, 0, 0, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142290, 13519410, 5916660, 1490559360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_33_0 : statsWU 158 65 30 = (141174, 13341966, 5868610, 1462345764) := groupStats_158_65_30
private def ivs_g6_2_33 : List AQInterval := [⟨0, 188, 2, 4315050, 6950000, 0, 0, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141174, 13341966, 5868610, 1462345764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_33 : checkProfileCanon true 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_34_0 : statsWU 157 65 30 = (140058, 13165638, 5820560, 1434485940) := groupStats_157_65_30
private def ivs_g6_2_34 : List AQInterval := [⟨0, 190, 2, 4446121, 6950000, 0, 0, 0⟩]
private def mask_g6_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140058, 13165638, 5820560, 1434485940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_34 : checkProfileCanon true 34 6 2 ivs_g6_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_34) (mask := mask_g6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_35_0 : statsWU 156 65 30 = (138942, 12990426, 5772510, 1406977656) := groupStats_156_65_30
private def ivs_g6_2_35 : List AQInterval := [⟨0, 192, 2, 4577192, 6950000, 0, 0, 0⟩]
private def mask_g6_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138942, 12990426, 5772510, 1406977656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_35 : checkProfileCanon true 35 6 2 ivs_g6_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_35) (mask := mask_g6_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_36_0 : statsWU 155 65 30 = (137826, 12816330, 5724460, 1379818680) := groupStats_155_65_30
private def ivs_g6_2_36 : List AQInterval := [⟨0, 195, 2, 4708263, 6950000, 0, 0, 0⟩]
private def mask_g6_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137826, 12816330, 5724460, 1379818680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_36 : checkProfileCanon true 36 6 2 ivs_g6_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_36) (mask := mask_g6_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_37_0 : statsWU 154 65 30 = (136710, 12643350, 5676410, 1353006780) := groupStats_154_65_30
private def ivs_g6_2_37 : List AQInterval := [⟨0, 194, 2, 4839334, 5957068, 0, 0, 0⟩, ⟨0, 151, 1, 5957069, 6950000, 0, 0, 0⟩]
private def mask_g6_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136710, 12643350, 5676410, 1353006780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_37 : checkProfileCanon true 37 6 2 ivs_g6_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_37) (mask := mask_g6_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_38_0 : statsWU 153 65 30 = (135594, 12471486, 5628360, 1326539724) := groupStats_153_65_30
private def ivs_g6_2_38 : List AQInterval := [⟨0, 197, 2, 4970405, 5345936, 0, 0, 0⟩, ⟨0, 147, 1, 5345937, 6950000, 1150084590, 1125476774, 0⟩]
private def mask_g6_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135594, 12471486, 5628360, 1326539724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_38 : checkProfileCanon true 38 6 2 ivs_g6_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_38) (mask := mask_g6_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_39_51 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) := groupStats_261_87_41
private def ivs_g6_2_39 : List AQInterval := [⟨51, 307, 3, 5101476, 6296234, 0, 0, 0⟩, ⟨51, 267, 2, 6296235, 6950000, 0, 0, 0⟩]
private def mask_g6_2_39 (i : Nat) : Bool := (i == 51)
private def pSt_g6_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431319, 65341703, 24254678, 11685888193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_39 : checkProfileCanon true 39 6 2 ivs_g6_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_39) (mask := mask_g6_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_51.symm)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_39_51.symm)
    (by decide +kernel)

private theorem hst_g6_2_40_51 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) := groupStats_260_87_41
private def ivs_g6_2_40 : List AQInterval := [⟨51, 309, 3, 5232547, 6261501, 0, 0, 0⟩, ⟨51, 266, 2, 6261502, 6950000, 0, 0, 0⟩]
private def mask_g6_2_40 (i : Nat) : Bool := (i == 51)
private def pSt_g6_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429345, 64826489, 24140683, 11551417339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_40 : checkProfileCanon true 40 6 2 ivs_g6_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_40) (mask := mask_g6_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_51.symm)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_40_51.symm)
    (by decide +kernel)

private theorem hst_g6_2_41_55 : statsWU 169 65 29 = (152625, 15272120, 6345615, 1782970430) := groupStats_169_65_29
private def ivs_g6_2_41 : List AQInterval := [⟨55, 216, 2, 5363618, 6153346, 0, 0, 0⟩, ⟨55, 171, 1, 6153347, 6950000, 34480609351, 34385989662, 0⟩]
private def mask_g6_2_41 (i : Nat) : Bool := (i == 55)
private def pSt_g6_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (152625, 15272120, 6345615, 1782970430)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_41 : checkProfileCanon true 41 6 2 ivs_g6_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_41) (mask := mask_g6_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_55.symm)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_41_55.symm)
    (by decide +kernel)

private theorem hst_g6_2_42_0 : statsWU 149 65 30 = (131130, 11795190, 5436160, 1224075300) := groupStats_149_65_30
private def ivs_g6_2_42 : List AQInterval := [⟨0, 156, 1, 5494689, 6950000, 42760396451, 42662900110, 0⟩]
private def mask_g6_2_42 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (131130, 11795190, 5436160, 1224075300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_42 : checkProfileCanon true 42 6 2 ivs_g6_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_42) (mask := mask_g6_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_42_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_43_0 : statsWU 148 65 30 = (130014, 11628906, 5388110, 1199298984) := groupStats_148_65_30
private def ivs_g6_2_43 : List AQInterval := [⟨0, 152, 1, 5625760, 6950000, 33267395311, 33372976137, 0⟩]
private def mask_g6_2_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130014, 11628906, 5388110, 1199298984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_43 : checkProfileCanon true 43 6 2 ivs_g6_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_43) (mask := mask_g6_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_44_0 : statsWU 147 65 30 = (128898, 11463738, 5340060, 1174854120) := groupStats_147_65_30
private def ivs_g6_2_44 : List AQInterval := [⟨0, 151, 1, 5756831, 6950000, 21943374157, 22066276280, 0⟩]
private def mask_g6_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (128898, 11463738, 5340060, 1174854120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_44 : checkProfileCanon true 44 6 2 ivs_g6_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_44) (mask := mask_g6_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_45_0 : statsWU 146 65 30 = (127782, 11299686, 5292010, 1150738476) := groupStats_146_65_30
private def ivs_g6_2_45 : List AQInterval := [⟨0, 150, 1, 5887902, 6950000, 18286227740, 18420225478, 0⟩]
private def mask_g6_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (127782, 11299686, 5292010, 1150738476)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_45 : checkProfileCanon true 45 6 2 ivs_g6_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_45) (mask := mask_g6_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_46_0 : statsWU 145 65 30 = (126666, 11136750, 5243960, 1126949820) := groupStats_145_65_30
private def ivs_g6_2_46 : List AQInterval := [⟨0, 151, 1, 6018973, 6950000, 3871839411, 3911977477, 0⟩]
private def mask_g6_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126666, 11136750, 5243960, 1126949820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_46 : checkProfileCanon true 46 6 2 ivs_g6_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_46) (mask := mask_g6_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_47_0 : statsWU 144 65 30 = (125550, 10974930, 5195910, 1103485920) := groupStats_144_65_30
private def ivs_g6_2_47 : List AQInterval := [⟨0, 152, 1, 6150044, 6950000, 0, 0, 0⟩]
private def mask_g6_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125550, 10974930, 5195910, 1103485920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_47 : checkProfileCanon true 47 6 2 ivs_g6_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_47) (mask := mask_g6_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_48_0 : statsWU 143 65 30 = (124434, 10814226, 5147860, 1080344544) := groupStats_143_65_30
private def ivs_g6_2_48 : List AQInterval := [⟨0, 153, 1, 6281115, 6950000, 0, 0, 0⟩]
private def mask_g6_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (124434, 10814226, 5147860, 1080344544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_48 : checkProfileCanon true 48 6 2 ivs_g6_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_48) (mask := mask_g6_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_49_0 : statsWU 142 65 30 = (123318, 10654638, 5099810, 1057523460) := groupStats_142_65_30
private def ivs_g6_2_49 : List AQInterval := [⟨0, 153, 1, 6412186, 6950000, 0, 0, 0⟩]
private def mask_g6_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123318, 10654638, 5099810, 1057523460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_49 : checkProfileCanon true 49 6 2 ivs_g6_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_49) (mask := mask_g6_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_50_0 : statsWU 141 65 30 = (122202, 10496166, 5051760, 1035020436) := groupStats_141_65_30
private def ivs_g6_2_50 : List AQInterval := [⟨0, 154, 1, 6543257, 6950000, 0, 0, 0⟩]
private def mask_g6_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122202, 10496166, 5051760, 1035020436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_50 : checkProfileCanon true 50 6 2 ivs_g6_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_50) (mask := mask_g6_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | 33 => exact ⟨ivs_g6_2_33, hpr_g6_2_33⟩
  | 34 => exact ⟨ivs_g6_2_34, hpr_g6_2_34⟩
  | 35 => exact ⟨ivs_g6_2_35, hpr_g6_2_35⟩
  | 36 => exact ⟨ivs_g6_2_36, hpr_g6_2_36⟩
  | 37 => exact ⟨ivs_g6_2_37, hpr_g6_2_37⟩
  | 38 => exact ⟨ivs_g6_2_38, hpr_g6_2_38⟩
  | 39 => exact ⟨ivs_g6_2_39, hpr_g6_2_39⟩
  | 40 => exact ⟨ivs_g6_2_40, hpr_g6_2_40⟩
  | 41 => exact ⟨ivs_g6_2_41, hpr_g6_2_41⟩
  | 42 => exact ⟨ivs_g6_2_42, hpr_g6_2_42⟩
  | 43 => exact ⟨ivs_g6_2_43, hpr_g6_2_43⟩
  | 44 => exact ⟨ivs_g6_2_44, hpr_g6_2_44⟩
  | 45 => exact ⟨ivs_g6_2_45, hpr_g6_2_45⟩
  | 46 => exact ⟨ivs_g6_2_46, hpr_g6_2_46⟩
  | 47 => exact ⟨ivs_g6_2_47, hpr_g6_2_47⟩
  | 48 => exact ⟨ivs_g6_2_48, hpr_g6_2_48⟩
  | 49 => exact ⟨ivs_g6_2_49, hpr_g6_2_49⟩
  | 50 => exact ⟨ivs_g6_2_50, hpr_g6_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
