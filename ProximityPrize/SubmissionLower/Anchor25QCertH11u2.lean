import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g11_2_0 := baseRank_60_30
private abbrev pT_g11_2_0 := tailRank_60_30
private theorem hpT_g11_2_0 : buildWUTables 60 30 = (pB_g11_2_0, pT_g11_2_0) := rank_eq_60_30
private abbrev pB_g11_2_5 := baseRank_77_41
private abbrev pT_g11_2_5 := tailRank_77_41
private theorem hpT_g11_2_5 : buildWUTables 77 41 = (pB_g11_2_5, pT_g11_2_5) := rank_eq_77_41
private abbrev pB_g11_2_6 := baseRank_66_36
private abbrev pT_g11_2_6 := tailRank_66_36
private theorem hpT_g11_2_6 : buildWUTables 66 36 = (pB_g11_2_6, pT_g11_2_6) := rank_eq_66_36
private abbrev pB_g11_2_14 := baseRank_68_34
private abbrev pT_g11_2_14 := tailRank_68_34
private theorem hpT_g11_2_14 : buildWUTables 68 34 = (pB_g11_2_14, pT_g11_2_14) := rank_eq_68_34
private abbrev pB_g11_2_19 := baseRank_73_36
private abbrev pT_g11_2_19 := tailRank_73_36
private theorem hpT_g11_2_19 : buildWUTables 73 36 = (pB_g11_2_19, pT_g11_2_19) := rank_eq_73_36
private abbrev pB_g11_2_36 := baseRank_89_45
private abbrev pT_g11_2_36 := tailRank_89_45
private theorem hpT_g11_2_36 : buildWUTables 89 45 = (pB_g11_2_36, pT_g11_2_36) := rank_eq_89_45
private abbrev pB_g11_2_40 := baseRank_63_32
private abbrev pT_g11_2_40 := tailRank_63_32
private theorem hpT_g11_2_40 : buildWUTables 63 32 = (pB_g11_2_40, pT_g11_2_40) := rank_eq_63_32
private abbrev pB_g11_2_51 := baseRank_82_41
private abbrev pT_g11_2_51 := tailRank_82_41
private theorem hpT_g11_2_51 : buildWUTables 82 41 = (pB_g11_2_51, pT_g11_2_51) := rank_eq_82_41
private def pTbl_g11_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_2_0, pT_g11_2_0)
  | 5 => (pB_g11_2_5, pT_g11_2_5)
  | 6 => (pB_g11_2_6, pT_g11_2_6)
  | 14 => (pB_g11_2_14, pT_g11_2_14)
  | 19 => (pB_g11_2_19, pT_g11_2_19)
  | 36 => (pB_g11_2_36, pT_g11_2_36)
  | 40 => (pB_g11_2_40, pT_g11_2_40)
  | 51 => (pB_g11_2_51, pT_g11_2_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_2_9_5 : statsWU 275 77 41 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_41
private def ivs_g11_2_9 : List AQInterval := [⟨5, 240, 3, 1152196, 2985962, 20373248642, 19563070070, 0⟩, ⟨5, 203, 1, 2985963, 6950000, 240556898211, 240400536225, 0⟩]
private def mask_g11_2_9 (i : Nat) : Bool := (i == 5)
private def pSt_g11_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370500, 57873140, 18551780, 10829497640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_9 : checkProfileCanon true 9 11 2 ivs_g11_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_9) (mask := mask_g11_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_5.symm)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_9_5.symm)
    (by decide +kernel)

private theorem hst_g11_2_10_51 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) := groupStats_290_82_41
private def ivs_g11_2_10 : List AQInterval := [⟨51, 248, 3, 1283267, 2691214, 98941752546, 96499945731, 0⟩, ⟨51, 243, 2, 2691215, 4943450, 150296239918, 149578935631, 0⟩, ⟨51, 257, 2, 4943451, 6950000, 0, 0, 0⟩]
private def mask_g11_2_10 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (441000, 72726339, 23517928, 14354946459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_10 : checkProfileCanon true 10 11 2 ivs_g11_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_10) (mask := mask_g11_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_11_51 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) := groupStats_289_82_41
private def ivs_g11_2_11 : List AQInterval := [⟨51, 252, 3, 1414338, 2981900, 75012878667, 73191792224, 0⟩, ⟨51, 249, 2, 2981901, 5551611, 122260260612, 121598152180, 0⟩, ⟨51, 259, 2, 5551612, 6950000, 0, 0, 0⟩]
private def mask_g11_2_11 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (439236, 72214779, 23421783, 14206594059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_11 : checkProfileCanon true 11 11 2 ivs_g11_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_11) (mask := mask_g11_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_12_51 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) := groupStats_288_82_41
private def ivs_g11_2_12 : List AQInterval := [⟨51, 255, 3, 1545409, 3189892, 54276125514, 53158311625, 0⟩, ⟨51, 253, 2, 3189893, 5868818, 113212179168, 112536800883, 0⟩, ⟨51, 262, 2, 5868819, 6950000, 0, 0, 0⟩]
private def mask_g11_2_12 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (437472, 71704983, 23325638, 14059263015)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_12 : checkProfileCanon true 12 11 2 ivs_g11_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_12) (mask := mask_g11_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_12_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_13_51 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) := groupStats_287_82_41
private def ivs_g11_2_13 : List AQInterval := [⟨51, 258, 3, 1676480, 3357087, 38352932792, 37174429615, 0⟩, ⟨51, 255, 2, 3357088, 6076600, 94176465041, 93575239707, 0⟩, ⟨51, 264, 2, 6076601, 6950000, 0, 0, 0⟩]
private def mask_g11_2_13 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435708, 71196951, 23229493, 13912949799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_13 : checkProfileCanon true 13 11 2 ivs_g11_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_13) (mask := mask_g11_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_13_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_14_51 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) := groupStats_286_82_41
private def ivs_g11_2_14 : List AQInterval := [⟨51, 260, 3, 1807551, 3496649, 19551399125, 18621475055, 0⟩, ⟨51, 257, 2, 3496650, 6226615, 86039922607, 85439402622, 0⟩, ⟨51, 266, 2, 6226616, 6950000, 0, 0, 0⟩]
private def mask_g11_2_14 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433944, 70690683, 23133348, 13767650883)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_14 : checkProfileCanon true 14 11 2 ivs_g11_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_14) (mask := mask_g11_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_14_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_15_51 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) := groupStats_285_82_41
private def ivs_g11_2_15 : List AQInterval := [⟨51, 263, 3, 1938622, 3621455, 8499677110, 7529684228, 0⟩, ⟨51, 258, 2, 3621456, 6343739, 69418372272, 68828851899, 0⟩, ⟨51, 267, 2, 6343740, 6950000, 0, 0, 0⟩]
private def mask_g11_2_15 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432180, 70186179, 23037203, 13623362739)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_15 : checkProfileCanon true 15 11 2 ivs_g11_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_15) (mask := mask_g11_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_15_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_16_51 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) := groupStats_284_82_41
private def ivs_g11_2_16 : List AQInterval := [⟨51, 267, 3, 2069693, 3714387, 4730203660, 3888908056, 0⟩, ⟨51, 259, 2, 3714388, 6403608, 64073563600, 63440262779, 0⟩, ⟨51, 268, 2, 6403609, 6950000, 0, 0, 0⟩]
private def mask_g11_2_16 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430416, 69683439, 22941058, 13480081839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_16 : checkProfileCanon true 16 11 2 ivs_g11_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_16) (mask := mask_g11_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_16_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_17_51 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) := groupStats_283_82_41
private def ivs_g11_2_17 : List AQInterval := [⟨51, 270, 3, 2200764, 3695281, 0, 0, 0⟩, ⟨51, 258, 2, 3695282, 6245456, 71485028577, 70819600022, 0⟩, ⟨51, 266, 2, 6245457, 6950000, 0, 0, 0⟩]
private def mask_g11_2_17 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428652, 69182463, 22844913, 13337804655)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_17 : checkProfileCanon true 17 11 2 ivs_g11_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_17) (mask := mask_g11_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_17_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_18_51 : statsWU 282 82 41 = (426888, 68683251, 22748768, 13196527659) := groupStats_282_82_41
private def ivs_g11_2_18 : List AQInterval := [⟨51, 265, 3, 2331835, 3423217, 0, 0, 0⟩, ⟨51, 251, 2, 3423218, 5394733, 113657786753, 112518402779, 0⟩, ⟨51, 264, 2, 5394734, 6950000, 0, 0, 0⟩]
private def mask_g11_2_18 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (426888, 68683251, 22748768, 13196527659)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_18 : checkProfileCanon true 18 11 2 ivs_g11_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_18) (mask := mask_g11_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_18_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_19_36 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_45
private def ivs_g11_2_19 : List AQInterval := [⟨36, 273, 3, 2462906, 3909520, 21148962863, 19893935733, 0⟩, ⟨36, 263, 2, 3909521, 6368170, 107744839436, 106802834885, 0⟩, ⟨36, 272, 2, 6368171, 6950000, 0, 0, 0⟩]
private def mask_g11_2_19 (i : Nat) : Bool := (i == 36)
private def pSt_g11_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501975, 82594380, 28986210, 16136195790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_19 : checkProfileCanon true 19 11 2 ivs_g11_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_19) (mask := mask_g11_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_20_36 : statsWU 285 89 45 = (499905, 82002360, 28863735, 15966878070) := groupStats_285_89_45
private def ivs_g11_2_20 : List AQInterval := [⟨36, 276, 3, 2593977, 4051795, 4813048821, 3817376967, 0⟩, ⟨36, 265, 2, 4051796, 6581307, 87679488219, 86758162053, 0⟩, ⟨36, 274, 2, 6581308, 6950000, 0, 0, 0⟩]
private def mask_g11_2_20 (i : Nat) : Bool := (i == 36)
private def pSt_g11_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499905, 82002360, 28863735, 15966878070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_20 : checkProfileCanon true 20 11 2 ivs_g11_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_20) (mask := mask_g11_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_20_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_21_36 : statsWU 284 89 45 = (497835, 81412410, 28741260, 15798742320) := groupStats_284_89_45
private def ivs_g11_2_21 : List AQInterval := [⟨36, 280, 3, 2725048, 4053119, 0, 0, 0⟩, ⟨36, 265, 2, 4053120, 6466738, 103708034356, 102782814970, 0⟩, ⟨36, 273, 2, 6466739, 6950000, 0, 0, 0⟩]
private def mask_g11_2_21 (i : Nat) : Bool := (i == 36)
private def pSt_g11_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497835, 81412410, 28741260, 15798742320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_21 : checkProfileCanon true 21 11 2 ivs_g11_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_21) (mask := mask_g11_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_21_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_22_5 : statsWU 262 77 41 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_41
private theorem hst_g11_2_22_36 : statsWU 283 89 45 = (495765, 80824530, 28618785, 15631784400) := groupStats_283_89_45
private def ivs_g11_2_22 : List AQInterval := [⟨36, 276, 3, 2856119, 3421043, 0, 0, 0⟩, ⟨5, 238, 2, 3421044, 4959791, 75817282243, 74615723272, 0⟩, ⟨5, 258, 2, 4959792, 6950000, 0, 0, 0⟩]
private def mask_g11_2_22 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 36 => (495765, 80824530, 28618785, 15631784400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_22 : checkProfileCanon true 22 11 2 ivs_g11_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_22) (mask := mask_g11_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_22_5.symm | inr hi => subst hi; exact hst_g11_2_22_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_23_5 : statsWU 261 77 41 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_41
private theorem hst_g11_2_23_40 : statsWU 232 63 32 = (212784, 27941408, 8715696, 4407700528) := groupStats_232_63_32
private def ivs_g11_2_23 : List AQInterval := [⟨40, 223, 2, 2987190, 5627365, 8001265040, 7686654559, 0⟩, ⟨5, 258, 2, 5627366, 6950000, 0, 0, 0⟩]
private def mask_g11_2_23 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 40 => (212784, 27941408, 8715696, 4407700528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_23 : checkProfileCanon true 23 11 2 ivs_g11_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_23) (mask := mask_g11_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_40.symm)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_23_5.symm | inr hi => subst hi; exact hst_g11_2_23_40.symm)
    (by decide +kernel)

private theorem hst_g11_2_24_5 : statsWU 260 77 41 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_41
private theorem hst_g11_2_24_40 : statsWU 231 63 32 = (211728, 27696416, 8671520, 4350862384) := groupStats_231_63_32
private def ivs_g11_2_24 : List AQInterval := [⟨40, 224, 2, 3118261, 5712480, 1070130370, 767353966, 0⟩, ⟨5, 259, 2, 5712481, 6950000, 0, 0, 0⟩]
private def mask_g11_2_24 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347100, 51601940, 17354480, 9148379240)
  | 40 => (211728, 27696416, 8671520, 4350862384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_24 : checkProfileCanon true 24 11 2 ivs_g11_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_24) (mask := mask_g11_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_40.symm)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_24_5.symm | inr hi => subst hi; exact hst_g11_2_24_40.symm)
    (by decide +kernel)

private theorem hst_g11_2_25_5 : statsWU 259 77 41 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_41
private theorem hst_g11_2_25_40 : statsWU 230 63 32 = (210672, 27452480, 8627344, 4294513168) := groupStats_230_63_32
private def ivs_g11_2_25 : List AQInterval := [⟨40, 227, 2, 3249332, 5751044, 0, 0, 0⟩, ⟨5, 260, 2, 5751045, 6950000, 0, 0, 0⟩]
private def mask_g11_2_25 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345540, 51196340, 17274660, 9042923240)
  | 40 => (210672, 27452480, 8627344, 4294513168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_25 : checkProfileCanon true 25 11 2 ivs_g11_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_25) (mask := mask_g11_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_40.symm)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_25_5.symm | inr hi => subst hi; exact hst_g11_2_25_40.symm)
    (by decide +kernel)

private theorem hst_g11_2_26_5 : statsWU 258 77 41 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_41
private theorem hst_g11_2_26_40 : statsWU 229 63 32 = (209616, 27209600, 8583168, 4238650768) := groupStats_229_63_32
private def ivs_g11_2_26 : List AQInterval := [⟨40, 229, 2, 3380403, 5561928, 0, 0, 0⟩, ⟨5, 260, 2, 5561929, 6950000, 0, 0, 0⟩]
private def mask_g11_2_26 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343980, 50792300, 17194840, 8938276880)
  | 40 => (209616, 27209600, 8583168, 4238650768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_26 : checkProfileCanon true 26 11 2 ivs_g11_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_26) (mask := mask_g11_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_40.symm)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_26_5.symm | inr hi => subst hi; exact hst_g11_2_26_40.symm)
    (by decide +kernel)

private theorem hst_g11_2_27_5 : statsWU 257 77 41 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_41
private theorem hst_g11_2_27_6 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_36
private def ivs_g11_2_27 : List AQInterval := [⟨6, 238, 2, 3511474, 5981779, 1451707259, 1105097657, 0⟩, ⟨5, 261, 2, 5981780, 6950000, 0, 0, 0⟩]
private def mask_g11_2_27 (i : Nat) : Bool := (i == 5) || ((i == 6))
private def pSt_g11_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_27 : checkProfileCanon true 27 11 2 ivs_g11_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_27) (mask := mask_g11_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_6.symm)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_27_5.symm | inr hi => subst hi; exact hst_g11_2_27_6.symm)
    (by decide +kernel)

private theorem hst_g11_2_28_5 : statsWU 256 77 41 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_41
private theorem hst_g11_2_28_6 : statsWU 241 66 36 = (241604, 32988483, 10368963, 5406871811) := groupStats_241_66_36
private def ivs_g11_2_28 : List AQInterval := [⟨6, 241, 2, 3642545, 6001178, 200346122, 0, 0⟩, ⟨5, 262, 2, 6001179, 6950000, 0, 0, 0⟩]
private def mask_g11_2_28 (i : Nat) : Bool := (i == 5) || ((i == 6))
private def pSt_g11_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340860, 49988900, 17035200, 8731400600)
  | 6 => (241604, 32988483, 10368963, 5406871811)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_28 : checkProfileCanon true 28 11 2 ivs_g11_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_28) (mask := mask_g11_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_6.symm)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_28_5.symm | inr hi => subst hi; exact hst_g11_2_28_6.symm)
    (by decide +kernel)

private theorem hst_g11_2_29_14 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) := groupStats_245_68_34
private def ivs_g11_2_29 : List AQInterval := [⟨14, 243, 2, 3773616, 6029628, 19729457482, 19230502215, 0⟩, ⟨14, 252, 2, 6029629, 6950000, 0, 0, 0⟩]
private def mask_g11_2_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259700, 36103200, 11481120, 6018096700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_29 : checkProfileCanon true 29 11 2 ivs_g11_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_29) (mask := mask_g11_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_30_14 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) := groupStats_244_68_34
private def ivs_g11_2_30 : List AQInterval := [⟨14, 245, 2, 3904687, 6181395, 11604171766, 11133950300, 0⟩, ⟨14, 255, 2, 6181396, 6950000, 0, 0, 0⟩]
private def mask_g11_2_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258475, 35803075, 11425785, 5944566075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_30 : checkProfileCanon true 30 11 2 ivs_g11_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_30) (mask := mask_g11_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_31_14 : statsWU 243 68 34 = (257250, 35504175, 11370450, 5871634475) := groupStats_243_68_34
private def ivs_g11_2_31 : List AQInterval := [⟨14, 246, 2, 4035758, 6178775, 6252793658, 5631919213, 0⟩, ⟨14, 212, 1, 6178776, 6950000, 0, 0, 0⟩]
private def mask_g11_2_31 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257250, 35504175, 11370450, 5871634475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_31 : checkProfileCanon true 31 11 2 ivs_g11_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_31) (mask := mask_g11_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_31_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_32_14 : statsWU 242 68 34 = (256025, 35206500, 11315115, 5799299450) := groupStats_242_68_34
private def ivs_g11_2_32 : List AQInterval := [⟨14, 247, 2, 4166829, 6100994, 1661682425, 1296505392, 0⟩, ⟨14, 212, 1, 6100995, 6950000, 7503543003, 7377349739, 0⟩]
private def mask_g11_2_32 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256025, 35206500, 11315115, 5799299450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_32 : checkProfileCanon true 32 11 2 ivs_g11_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_32) (mask := mask_g11_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_32_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_33_5 : statsWU 251 77 41 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_41
private theorem hst_g11_2_33_19 : statsWU 234 73 36 = (279091, 37582380, 13206558, 6009810618) := groupStats_234_73_36
private def ivs_g11_2_33 : List AQInterval := [⟨19, 245, 2, 4297900, 6820960, 1951765720, 1536159148, 0⟩, ⟨5, 267, 2, 6820961, 6950000, 0, 0, 0⟩]
private def mask_g11_2_33 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 19 => (279091, 37582380, 13206558, 6009810618)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_33 : checkProfileCanon true 33 11 2 ivs_g11_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_33) (mask := mask_g11_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_19.symm)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_33_5.symm | inr hi => subst hi; exact hst_g11_2_33_19.symm)
    (by decide +kernel)

private theorem hst_g11_2_34_5 : statsWU 250 77 41 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_41
private def ivs_g11_2_34 : List AQInterval := [⟨5, 260, 2, 4428971, 6195088, 25720842751, 25105692688, 0⟩, ⟨5, 268, 2, 6195089, 6950000, 0, 0, 0⟩]
private def mask_g11_2_34 (i : Nat) : Bool := (i == 5)
private def pSt_g11_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_34 : checkProfileCanon true 34 11 2 ivs_g11_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_34) (mask := mask_g11_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_5.symm)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_34_5.symm)
    (by decide +kernel)

private theorem hst_g11_2_35_5 : statsWU 249 77 41 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_41
private def ivs_g11_2_35 : List AQInterval := [⟨5, 262, 2, 4560042, 6378231, 13800500313, 13211122253, 0⟩, ⟨5, 270, 2, 6378232, 6950000, 0, 0, 0⟩]
private def mask_g11_2_35 (i : Nat) : Bool := (i == 5)
private def pSt_g11_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_35 : checkProfileCanon true 35 11 2 ivs_g11_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_35) (mask := mask_g11_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_5.symm)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_35_5.symm)
    (by decide +kernel)

private theorem hst_g11_2_36_5 : statsWU 248 77 41 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_41
private def ivs_g11_2_36 : List AQInterval := [⟨5, 264, 2, 4691113, 6514934, 4767699332, 4080110789, 0⟩, ⟨5, 273, 2, 6514935, 6950000, 0, 0, 0⟩]
private def mask_g11_2_36 (i : Nat) : Bool := (i == 5)
private def pSt_g11_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_36 : checkProfileCanon true 36 11 2 ivs_g11_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_36) (mask := mask_g11_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_5.symm)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_36_5.symm)
    (by decide +kernel)

private theorem hst_g11_2_37_5 : statsWU 247 77 41 = (326820, 46450820, 16316820, 7839710840) := groupStats_247_77_41
private def ivs_g11_2_37 : List AQInterval := [⟨5, 266, 2, 4822184, 6563428, 0, 0, 0⟩, ⟨5, 222, 1, 6563429, 6950000, 85406648697, 85185293437, 0⟩]
private def mask_g11_2_37 (i : Nat) : Bool := (i == 5)
private def pSt_g11_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326820, 46450820, 16316820, 7839710840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_37 : checkProfileCanon true 37 11 2 ivs_g11_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_37) (mask := mask_g11_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_5.symm)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_37_5.symm)
    (by decide +kernel)

private theorem hst_g11_2_38_5 : statsWU 246 77 41 = (325260, 46065500, 16237000, 7744536800) := groupStats_246_77_41
private def ivs_g11_2_38 : List AQInterval := [⟨5, 268, 2, 4953255, 6416204, 0, 0, 0⟩, ⟨5, 224, 1, 6416205, 6950000, 136342063537, 135683709424, 0⟩]
private def mask_g11_2_38 (i : Nat) : Bool := (i == 5)
private def pSt_g11_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (325260, 46065500, 16237000, 7744536800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_38 : checkProfileCanon true 38 11 2 ivs_g11_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_38) (mask := mask_g11_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_5.symm)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_38_5.symm)
    (by decide +kernel)

private theorem hst_g11_2_39_51 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g11_2_39 : List AQInterval := [⟨51, 277, 2, 5084326, 6807251, 27536508738, 26345336143, 0⟩, ⟨51, 276, 2, 6807252, 6950000, 0, 0, 0⟩]
private def mask_g11_2_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_39 : checkProfileCanon true 39 11 2 ivs_g11_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_39) (mask := mask_g11_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_40_51 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_41
private def ivs_g11_2_40 : List AQInterval := [⟨51, 278, 2, 5215397, 6950000, 9111666880, 8543219480, 0⟩]
private def mask_g11_2_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_40 : checkProfileCanon true 40 11 2 ivs_g11_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_40) (mask := mask_g11_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_41_51 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_41
private def ivs_g11_2_41 : List AQInterval := [⟨51, 278, 2, 5346468, 6950000, 0, 0, 0⟩]
private def mask_g11_2_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_41 : checkProfileCanon true 41 11 2 ivs_g11_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_41) (mask := mask_g11_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_41_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_42_51 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) := groupStats_258_82_41
private def ivs_g11_2_42 : List AQInterval := [⟨51, 280, 2, 5477539, 6950000, 0, 0, 0⟩]
private def mask_g11_2_42 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_42 : checkProfileCanon true 42 11 2 ivs_g11_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_42) (mask := mask_g11_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_42_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_43_51 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) := groupStats_257_82_41
private def ivs_g11_2_43 : List AQInterval := [⟨51, 281, 2, 5608610, 6950000, 0, 0, 0⟩]
private def mask_g11_2_43 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382788, 56776251, 20345143, 9979344459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_43 : checkProfileCanon true 43 11 2 ivs_g11_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_43) (mask := mask_g11_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_43_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_44_51 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) := groupStats_256_82_41
private def ivs_g11_2_44 : List AQInterval := [⟨51, 283, 2, 5739681, 6950000, 0, 0, 0⟩]
private def mask_g11_2_44 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_44 : checkProfileCanon true 44 11 2 ivs_g11_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_44) (mask := mask_g11_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_44_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_45_36 : statsWU 260 89 45 = (448155, 67874610, 25801860, 12107311320) := groupStats_260_89_45
private def ivs_g11_2_45 : List AQInterval := [⟨36, 281, 2, 5870752, 6950000, 0, 0, 0⟩]
private def mask_g11_2_45 (i : Nat) : Bool := (i == 36)
private def pSt_g11_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448155, 67874610, 25801860, 12107311320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_45 : checkProfileCanon true 45 11 2 ivs_g11_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_45) (mask := mask_g11_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_45_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_46_0 : statsWU 145 60 30 = (111476, 9677270, 4287300, 973944670) := groupStats_145_60_30
private def ivs_g11_2_46 : List AQInterval := [⟨0, 170, 1, 6001823, 6950000, 14419555247, 14263735809, 0⟩]
private def mask_g11_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111476, 9677270, 4287300, 973944670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_46 : checkProfileCanon true 46 11 2 ivs_g11_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_46) (mask := mask_g11_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_47_0 : statsWU 144 60 30 = (110515, 9537925, 4249015, 953739645) := groupStats_144_60_30
private def ivs_g11_2_47 : List AQInterval := [⟨0, 169, 1, 6132894, 6950000, 6600992613, 6524586061, 0⟩]
private def mask_g11_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110515, 9537925, 4249015, 953739645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_47 : checkProfileCanon true 47 11 2 ivs_g11_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_47) (mask := mask_g11_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_48_0 : statsWU 143 60 30 = (109554, 9399541, 4210730, 933812349) := groupStats_143_60_30
private def ivs_g11_2_48 : List AQInterval := [⟨0, 169, 1, 6263965, 6950000, 0, 0, 0⟩]
private def mask_g11_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (109554, 9399541, 4210730, 933812349)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_48 : checkProfileCanon true 48 11 2 ivs_g11_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_48) (mask := mask_g11_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_49_0 : statsWU 142 60 30 = (108593, 9262118, 4172445, 914160860) := groupStats_142_60_30
private def ivs_g11_2_49 : List AQInterval := [⟨0, 169, 1, 6395036, 6950000, 0, 0, 0⟩]
private def mask_g11_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (108593, 9262118, 4172445, 914160860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_49 : checkProfileCanon true 49 11 2 ivs_g11_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_49) (mask := mask_g11_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_50_0 : statsWU 141 60 30 = (107632, 9125656, 4134160, 894783256) := groupStats_141_60_30
private def ivs_g11_2_50 : List AQInterval := [⟨0, 169, 1, 6526107, 6950000, 0, 0, 0⟩]
private def mask_g11_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107632, 9125656, 4134160, 894783256)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_50 : checkProfileCanon true 50 11 2 ivs_g11_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_50) (mask := mask_g11_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_11_2_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 2 ivs = true := by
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
  | 9 => exact ⟨ivs_g11_2_9, hpr_g11_2_9⟩
  | 10 => exact ⟨ivs_g11_2_10, hpr_g11_2_10⟩
  | 11 => exact ⟨ivs_g11_2_11, hpr_g11_2_11⟩
  | 12 => exact ⟨ivs_g11_2_12, hpr_g11_2_12⟩
  | 13 => exact ⟨ivs_g11_2_13, hpr_g11_2_13⟩
  | 14 => exact ⟨ivs_g11_2_14, hpr_g11_2_14⟩
  | 15 => exact ⟨ivs_g11_2_15, hpr_g11_2_15⟩
  | 16 => exact ⟨ivs_g11_2_16, hpr_g11_2_16⟩
  | 17 => exact ⟨ivs_g11_2_17, hpr_g11_2_17⟩
  | 18 => exact ⟨ivs_g11_2_18, hpr_g11_2_18⟩
  | 19 => exact ⟨ivs_g11_2_19, hpr_g11_2_19⟩
  | 20 => exact ⟨ivs_g11_2_20, hpr_g11_2_20⟩
  | 21 => exact ⟨ivs_g11_2_21, hpr_g11_2_21⟩
  | 22 => exact ⟨ivs_g11_2_22, hpr_g11_2_22⟩
  | 23 => exact ⟨ivs_g11_2_23, hpr_g11_2_23⟩
  | 24 => exact ⟨ivs_g11_2_24, hpr_g11_2_24⟩
  | 25 => exact ⟨ivs_g11_2_25, hpr_g11_2_25⟩
  | 26 => exact ⟨ivs_g11_2_26, hpr_g11_2_26⟩
  | 27 => exact ⟨ivs_g11_2_27, hpr_g11_2_27⟩
  | 28 => exact ⟨ivs_g11_2_28, hpr_g11_2_28⟩
  | 29 => exact ⟨ivs_g11_2_29, hpr_g11_2_29⟩
  | 30 => exact ⟨ivs_g11_2_30, hpr_g11_2_30⟩
  | 31 => exact ⟨ivs_g11_2_31, hpr_g11_2_31⟩
  | 32 => exact ⟨ivs_g11_2_32, hpr_g11_2_32⟩
  | 33 => exact ⟨ivs_g11_2_33, hpr_g11_2_33⟩
  | 34 => exact ⟨ivs_g11_2_34, hpr_g11_2_34⟩
  | 35 => exact ⟨ivs_g11_2_35, hpr_g11_2_35⟩
  | 36 => exact ⟨ivs_g11_2_36, hpr_g11_2_36⟩
  | 37 => exact ⟨ivs_g11_2_37, hpr_g11_2_37⟩
  | 38 => exact ⟨ivs_g11_2_38, hpr_g11_2_38⟩
  | 39 => exact ⟨ivs_g11_2_39, hpr_g11_2_39⟩
  | 40 => exact ⟨ivs_g11_2_40, hpr_g11_2_40⟩
  | 41 => exact ⟨ivs_g11_2_41, hpr_g11_2_41⟩
  | 42 => exact ⟨ivs_g11_2_42, hpr_g11_2_42⟩
  | 43 => exact ⟨ivs_g11_2_43, hpr_g11_2_43⟩
  | 44 => exact ⟨ivs_g11_2_44, hpr_g11_2_44⟩
  | 45 => exact ⟨ivs_g11_2_45, hpr_g11_2_45⟩
  | 46 => exact ⟨ivs_g11_2_46, hpr_g11_2_46⟩
  | 47 => exact ⟨ivs_g11_2_47, hpr_g11_2_47⟩
  | 48 => exact ⟨ivs_g11_2_48, hpr_g11_2_48⟩
  | 49 => exact ⟨ivs_g11_2_49, hpr_g11_2_49⟩
  | 50 => exact ⟨ivs_g11_2_50, hpr_g11_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
