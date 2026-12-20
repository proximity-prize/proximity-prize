import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g7_1_0 := baseRank_64_31
private abbrev pT_g7_1_0 := tailRank_64_31
private theorem hpT_g7_1_0 : buildWUTables 64 31 = (pB_g7_1_0, pT_g7_1_0) := rank_eq_64_31
private abbrev pB_g7_1_5 := baseRank_81_42
private abbrev pT_g7_1_5 := tailRank_81_42
private theorem hpT_g7_1_5 : buildWUTables 81 42 = (pB_g7_1_5, pT_g7_1_5) := rank_eq_81_42
private abbrev pB_g7_1_14 := baseRank_72_35
private abbrev pT_g7_1_14 := tailRank_72_35
private theorem hpT_g7_1_14 : buildWUTables 72 35 = (pB_g7_1_14, pT_g7_1_14) := rank_eq_72_35
private abbrev pB_g7_1_19 := baseRank_77_37
private abbrev pT_g7_1_19 := tailRank_77_37
private theorem hpT_g7_1_19 : buildWUTables 77 37 = (pB_g7_1_19, pT_g7_1_19) := rank_eq_77_37
private abbrev pB_g7_1_25 := baseRank_81_39
private abbrev pT_g7_1_25 := tailRank_81_39
private theorem hpT_g7_1_25 : buildWUTables 81 39 = (pB_g7_1_25, pT_g7_1_25) := rank_eq_81_39
private abbrev pB_g7_1_36 := baseRank_93_46
private abbrev pT_g7_1_36 := tailRank_93_46
private theorem hpT_g7_1_36 : buildWUTables 93 46 = (pB_g7_1_36, pT_g7_1_36) := rank_eq_93_46
private abbrev pB_g7_1_44 := baseRank_105_50
private abbrev pT_g7_1_44 := tailRank_105_50
private theorem hpT_g7_1_44 : buildWUTables 105 50 = (pB_g7_1_44, pT_g7_1_44) := rank_eq_105_50
private abbrev pB_g7_1_51 := baseRank_86_42
private abbrev pT_g7_1_51 := tailRank_86_42
private theorem hpT_g7_1_51 : buildWUTables 86 42 = (pB_g7_1_51, pT_g7_1_51) := rank_eq_86_42
private abbrev pB_g7_1_54 := baseRank_84_42
private abbrev pT_g7_1_54 := tailRank_84_42
private theorem hpT_g7_1_54 : buildWUTables 84 42 = (pB_g7_1_54, pT_g7_1_54) := rank_eq_84_42
private abbrev pB_g7_1_55 := baseRank_64_30
private abbrev pT_g7_1_55 := tailRank_64_30
private theorem hpT_g7_1_55 : buildWUTables 64 30 = (pB_g7_1_55, pT_g7_1_55) := rank_eq_64_30
private abbrev pB_g7_1_58 := baseRank_84_41
private abbrev pT_g7_1_58 := tailRank_84_41
private theorem hpT_g7_1_58 : buildWUTables 84 41 = (pB_g7_1_58, pT_g7_1_58) := rank_eq_84_41
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_1_0, pT_g7_1_0)
  | 5 => (pB_g7_1_5, pT_g7_1_5)
  | 14 => (pB_g7_1_14, pT_g7_1_14)
  | 19 => (pB_g7_1_19, pT_g7_1_19)
  | 25 => (pB_g7_1_25, pT_g7_1_25)
  | 36 => (pB_g7_1_36, pT_g7_1_36)
  | 44 => (pB_g7_1_44, pT_g7_1_44)
  | 51 => (pB_g7_1_51, pT_g7_1_51)
  | 54 => (pB_g7_1_54, pT_g7_1_54)
  | 55 => (pB_g7_1_55, pT_g7_1_55)
  | 58 => (pB_g7_1_58, pT_g7_1_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_14 : statsWU 268 72 35 = (318744, 48293022, 14930262, 8795178546) := groupStats_268_72_35
private def ivs_g7_1_6 : List AQInterval := [⟨14, 227, 5, 772703, 1804775, 0, 0, 0⟩, ⟨14, 209, 2, 1804776, 5274597, 211307256660, 210902655229, 0⟩, ⟨14, 268, 3, 5274598, 6950000, 0, 0, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (318744, 48293022, 14930262, 8795178546)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon true 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_6_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_14 : statsWU 267 72 35 = (317376, 47926398, 14864844, 8696923314) := groupStats_267_72_35
private def ivs_g7_1_7 : List AQInterval := [⟨14, 230, 5, 903774, 1269083, 0, 0, 0⟩, ⟨14, 228, 4, 1269084, 2845733, 52550981942, 51071159883, 0⟩, ⟨14, 209, 2, 2845734, 6950000, 0, 0, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (317376, 47926398, 14864844, 8696923314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon true 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_7_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_5 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_42
private def ivs_g7_1_8 : List AQInterval := [⟨5, 248, 5, 1034845, 2028732, 3595352165, 2401782387, 0⟩, ⟨5, 236, 3, 2028733, 3567444, 149845669702, 148893215194, 0⟩, ⟨5, 287, 3, 3567445, 6950000, 0, 0, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 5)
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon true 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_5.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_8_5.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_51 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) := groupStats_291_86_42
private def ivs_g7_1_9 : List AQInterval := [⟨51, 258, 5, 1165916, 1933586, 77149026311, 73897528884, 0⟩, ⟨51, 260, 4, 1933587, 3064929, 65820132037, 63978554940, 0⟩, ⟨51, 238, 2, 3064930, 6950000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 51)
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (481815, 80150925, 26914044, 15900180735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon true 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_9_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_51 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) := groupStats_290_86_42
private def ivs_g7_1_10 : List AQInterval := [⟨51, 264, 5, 1296987, 2184427, 42957953904, 40942619967, 0⟩, ⟨51, 268, 4, 2184428, 3433141, 33960797571, 32662989747, 0⟩, ⟨51, 239, 2, 3433142, 6950000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 51)
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (479880, 79587840, 26803448, 15736323000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon true 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_10_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_14 : statsWU 263 72 35 = (311904, 46473582, 14603172, 8311193826) := groupStats_263_72_35
private def ivs_g7_1_11 : List AQInterval := [⟨14, 234, 4, 1428058, 2749455, 51755914017, 42838874624, 0⟩, ⟨14, 193, 1, 2749456, 6950000, 165195680346, 165112322054, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (311904, 46473582, 14603172, 8311193826)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon true 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_11_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_14 : statsWU 262 72 35 = (310536, 46113798, 14537754, 8216570634) := groupStats_262_72_35
private def ivs_g7_1_12 : List AQInterval := [⟨14, 240, 4, 1559129, 3059655, 30207613278, 28703123142, 0⟩, ⟨14, 215, 2, 3059656, 6950000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (310536, 46113798, 14537754, 8216570634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon true 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_12_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_14 : statsWU 261 72 35 = (309168, 45755382, 14472336, 8122665642) := groupStats_261_72_35
private def ivs_g7_1_13 : List AQInterval := [⟨14, 243, 4, 1690200, 3196482, 13847564772, 12688149759, 0⟩, ⟨14, 217, 2, 3196483, 6950000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (309168, 45755382, 14472336, 8122665642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon true 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_13_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_14 : statsWU 260 72 35 = (307800, 45398334, 14406918, 8029476114) := groupStats_260_72_35
private def ivs_g7_1_14 : List AQInterval := [⟨14, 246, 4, 1821271, 3279542, 2463063572, 1724150281, 0⟩, ⟨14, 218, 2, 3279543, 6950000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (307800, 45398334, 14406918, 8029476114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon true 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_14_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_14 : statsWU 259 72 35 = (306432, 45042654, 14341500, 7936999314) := groupStats_259_72_35
private def ivs_g7_1_15 : List AQInterval := [⟨14, 246, 4, 1952342, 2436126, 0, 0, 0⟩, ⟨14, 229, 3, 2436127, 4092721, 61256189317, 60257455957, 0⟩, ⟨14, 223, 2, 4092722, 6950000, 0, 0, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (306432, 45042654, 14341500, 7936999314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon true 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_15_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_5 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g7_1_16 : List AQInterval := [⟨5, 256, 4, 2083413, 2838368, 37182571641, 35347664045, 0⟩, ⟨5, 251, 3, 2838369, 4342018, 73825096882, 72395368038, 0⟩, ⟨5, 238, 2, 4342019, 6950000, 0, 0, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 5)
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon true 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_5.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_16_5.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_5 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g7_1_17 : List AQInterval := [⟨5, 261, 4, 2214484, 3117840, 12020464287, 11037732005, 0⟩, ⟨5, 258, 3, 3117841, 4819612, 36587273050, 35804423549, 0⟩, ⟨5, 239, 2, 4819613, 6950000, 0, 0, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 5)
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon true 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_5.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_17_5.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_5 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private theorem hst_g7_1_18_36 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) := groupStats_287_93_46
private def ivs_g7_1_18 : List AQInterval := [⟨5, 263, 4, 2345555, 2708796, 0, 0, 0⟩, ⟨36, 283, 4, 2708797, 3730777, 34371737744, 32594574473, 0⟩, ⟨5, 210, 1, 3730778, 6950000, 330380595210, 330140759724, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (390033, 59525522, 20502706, 10807813282)
  | 36 => (544824, 90425368, 32840216, 17758028048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon true 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_18_5.symm | inr hi => subst hi; exact hst_g7_1_18_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_5 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private theorem hst_g7_1_19_44 : statsWU 336 105 50 = (812532, 157151876, 55318850, 36068821936) := groupStats_336_105_50
private def ivs_g7_1_19 : List AQInterval := [⟨44, 333, 5, 2476626, 3749485, 46702127812, 44252804459, 0⟩, ⟨5, 242, 2, 3749486, 6290003, 151572594514, 151016155576, 0⟩, ⟨5, 310, 3, 6290004, 6950000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 5) || ((i == 44))
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (388311, 59067470, 20410005, 10685971450)
  | 44 => (812532, 157151876, 55318850, 36068821936)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon true 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_44.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_19_5.symm | inr hi => subst hi; exact hst_g7_1_19_44.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_0 : statsWU 171 64 31 = (152320, 15361744, 6273888, 1811794992) := groupStats_171_64_31
private theorem hst_g7_1_20_5 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_42
private theorem hst_g7_1_20_51 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private theorem hst_g7_1_20_58 : statsWU 254 84 41 = (393624, 57971606, 21403375, 10086467314) := groupStats_254_84_41
private def ivs_g7_1_20 : List AQInterval := [⟨58, 262, 4, 2607697, 2619313, 0, 0, 0⟩, ⟨51, 278, 4, 2619314, 3331650, 35509956884, 33377879036, 0⟩, ⟨0, 174, 2, 3331651, 6590427, 6405948044, 6205983987, 0⟩, ⟨5, 259, 2, 6590428, 6950000, 0, 0, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 51) || ((i == 58))))
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152320, 15361744, 6273888, 1811794992)
  | 5 => (386589, 58611140, 20317304, 10565044000)
  | 51 => (460530, 74063415, 25697488, 14158940025)
  | 58 => (393624, 57971606, 21403375, 10086467314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon true 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_51.symm | inr hi => subst hi; exact hpT_g7_1_58.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_51.symm | inr hi => subst hi; exact hst_g7_1_20_58.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_51 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private def ivs_g7_1_21 : List AQInterval := [⟨51, 283, 4, 2738768, 3565281, 10133493671, 8976700717, 0⟩, ⟨51, 277, 3, 3565282, 5147439, 63321080717, 62249423874, 0⟩, ⟨51, 312, 3, 5147440, 6950000, 0, 0, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 51)
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon true 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_36 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) := groupStats_283_93_46
private def ivs_g7_1_22 : List AQInterval := [⟨36, 290, 4, 2869839, 3810811, 27363201944, 26021051043, 0⟩, ⟨36, 286, 3, 3810812, 5561909, 61575174750, 60399811363, 0⟩, ⟨36, 312, 3, 5561910, 6950000, 0, 0, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 36)
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (535800, 87849016, 32282232, 17022468272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon true 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_22_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_36 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) := groupStats_282_93_46
private def ivs_g7_1_23 : List AQInterval := [⟨36, 295, 4, 3000910, 4014606, 3408350548, 2076595866, 0⟩, ⟨36, 290, 3, 4014607, 5841135, 21845648027, 20770386708, 0⟩, ⟨36, 313, 3, 5841136, 6950000, 0, 0, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 36)
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (533544, 87210568, 32142736, 16841787488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon true 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_23_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_36 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private def ivs_g7_1_24 : List AQInterval := [⟨36, 300, 4, 3131981, 4051154, 2478131135, 1116024568, 0⟩, ⟨36, 291, 3, 4051155, 5838334, 30961771926, 29868558348, 0⟩, ⟨36, 313, 3, 5838335, 6950000, 0, 0, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 36)
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon true 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_24_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_5 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_42
private theorem hst_g7_1_25_19 : statsWU 242 77 37 = (318611, 44482458, 15886432, 7362029864) := groupStats_242_77_37
private theorem hst_g7_1_25_36 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) := groupStats_280_93_46
private def ivs_g7_1_25 : List AQInterval := [⟨36, 298, 4, 3263052, 3420660, 0, 0, 0⟩, ⟨19, 248, 3, 3420661, 5163422, 19549432396, 18768176764, 0⟩, ⟨5, 246, 2, 5163423, 6950000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36)))
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377979, 56355320, 19853799, 9974001940)
  | 19 => (318611, 44482458, 15886432, 7362029864)
  | 36 => (529032, 85940440, 31863744, 16484245328)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon true 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_19.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_25_19.symm | inr hi => subst hi; exact hst_g7_1_25_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_5 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private theorem hst_g7_1_26_25 : statsWU 213 81 39 = (298420, 37577700, 15561620, 5523090280) := groupStats_213_81_39
private def ivs_g7_1_26 : List AQInterval := [⟨25, 236, 3, 3394123, 5347649, 6298708249, 5737930770, 0⟩, ⟨5, 246, 2, 5347650, 6950000, 0, 0, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376257, 55909322, 19761098, 9858488458)
  | 25 => (298420, 37577700, 15561620, 5523090280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon true 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_25.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_26_5.symm | inr hi => subst hi; exact hst_g7_1_26_25.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_5 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_42
private theorem hst_g7_1_27_25 : statsWU 212 81 39 = (296700, 37211340, 15469080, 5445055600) := groupStats_212_81_39
private def ivs_g7_1_27 : List AQInterval := [⟨25, 240, 3, 3525194, 5448525, 0, 0, 0⟩, ⟨5, 247, 2, 5448526, 6950000, 0, 0, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374535, 55465046, 19668397, 9743865250)
  | 25 => (296700, 37211340, 15469080, 5445055600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon true 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_25.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_27_5.symm | inr hi => subst hi; exact hst_g7_1_27_25.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_5 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private theorem hst_g7_1_28_54 : statsWU 246 84 42 = (379045, 54297734, 20595323, 9163658792) := groupStats_246_84_42
private def ivs_g7_1_28 : List AQInterval := [⟨54, 263, 3, 3656265, 5086020, 35993963929, 34840990325, 0⟩, ⟨5, 247, 2, 5086021, 6950000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372813, 55022492, 19575696, 9630128872)
  | 54 => (379045, 54297734, 20595323, 9163658792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon true 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_54.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_28_5.symm | inr hi => subst hi; exact hst_g7_1_28_54.symm)
    (by decide +kernel)

private theorem hst_g7_1_29_0 : statsWU 162 64 31 = (142528, 13726480, 5857872, 1538640624) := groupStats_162_64_31
private def ivs_g7_1_29 : List AQInterval := [⟨0, 182, 2, 3787336, 6356844, 12056101485, 11809581567, 0⟩, ⟨0, 189, 2, 6356845, 6950000, 0, 0, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142528, 13726480, 5857872, 1538640624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_29 : checkProfileCanon true 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_30_0 : statsWU 161 64 31 = (141440, 13550224, 5811648, 1510087152) := groupStats_161_64_31
private def ivs_g7_1_30 : List AQInterval := [⟨0, 186, 2, 3918407, 6687184, 3461764328, 3276566423, 0⟩, ⟨0, 192, 2, 6687185, 6950000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141440, 13550224, 5811648, 1510087152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon true 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_0 : statsWU 160 64 31 = (140352, 13375056, 5765424, 1481885104) := groupStats_160_64_31
private def ivs_g7_1_31 : List AQInterval := [⟨0, 190, 2, 4049478, 6855233, 1701497524, 1511410203, 0⟩, ⟨0, 194, 2, 6855234, 6950000, 0, 0, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140352, 13375056, 5765424, 1481885104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_31 : checkProfileCanon true 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_32_0 : statsWU 159 64 31 = (139264, 13200976, 5719200, 1454032304) := groupStats_159_64_31
private def ivs_g7_1_32 : List AQInterval := [⟨0, 193, 2, 4180549, 6886397, 1253556457, 1081773269, 0⟩, ⟨0, 194, 2, 6886398, 6950000, 0, 0, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139264, 13200976, 5719200, 1454032304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_32 : checkProfileCanon true 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_33_0 : statsWU 158 64 31 = (138176, 13027984, 5672976, 1426526576) := groupStats_158_64_31
private def ivs_g7_1_33 : List AQInterval := [⟨0, 195, 2, 4311620, 6805754, 0, 0, 0⟩, ⟨0, 156, 1, 6805755, 6950000, 0, 0, 0⟩]
private def mask_g7_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138176, 13027984, 5672976, 1426526576)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_33 : checkProfileCanon true 33 7 1 ivs_g7_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_33) (mask := mask_g7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_34_0 : statsWU 157 64 31 = (137088, 12856080, 5626752, 1399365744) := groupStats_157_64_31
private def ivs_g7_1_34 : List AQInterval := [⟨0, 190, 2, 4442691, 5326217, 0, 0, 0⟩, ⟨0, 147, 1, 5326218, 6950000, 0, 0, 0⟩]
private def mask_g7_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137088, 12856080, 5626752, 1399365744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_34 : checkProfileCanon true 34 7 1 ivs_g7_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_34) (mask := mask_g7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_35_51 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) := groupStats_265_86_42
private def ivs_g7_1_35 : List AQInterval := [⟨51, 297, 3, 4573762, 5719525, 0, 0, 0⟩, ⟨51, 262, 2, 5719526, 6950000, 0, 0, 0⟩]
private def mask_g7_1_35 (i : Nat) : Bool := (i == 51)
private def pSt_g7_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_35 : checkProfileCanon true 35 7 1 ivs_g7_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_35) (mask := mask_g7_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_35_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_36_51 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) := groupStats_264_86_42
private def ivs_g7_1_36 : List AQInterval := [⟨51, 300, 3, 4704833, 5743709, 0, 0, 0⟩, ⟨51, 262, 2, 5743710, 6950000, 0, 0, 0⟩]
private def mask_g7_1_36 (i : Nat) : Bool := (i == 51)
private def pSt_g7_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_36 : checkProfileCanon true 36 7 1 ivs_g7_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_36) (mask := mask_g7_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_36_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_37_55 : statsWU 173 64 30 = (154070, 15693440, 6339500, 1871353750) := groupStats_173_64_30
private def ivs_g7_1_37 : List AQInterval := [⟨55, 213, 2, 4835904, 5944420, 0, 0, 0⟩, ⟨55, 170, 1, 5944421, 6950000, 34508239227, 34412108016, 0⟩]
private def mask_g7_1_37 (i : Nat) : Bool := (i == 55)
private def pSt_g7_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (154070, 15693440, 6339500, 1871353750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_37 : checkProfileCanon true 37 7 1 ivs_g7_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_37) (mask := mask_g7_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_55.symm)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_37_55.symm)
    (by decide +kernel)

private theorem hst_g7_1_38_55 : statsWU 172 64 30 = (152985, 15505735, 6293465, 1838880785) := groupStats_172_64_30
private def ivs_g7_1_38 : List AQInterval := [⟨55, 211, 2, 4966975, 5705217, 0, 0, 0⟩, ⟨55, 174, 1, 5705218, 6950000, 65153838438, 64871437671, 0⟩]
private def mask_g7_1_38 (i : Nat) : Bool := (i == 55)
private def pSt_g7_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (152985, 15505735, 6293465, 1838880785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_38 : checkProfileCanon true 38 7 1 ivs_g7_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_38) (mask := mask_g7_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_55.symm)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_38_55.symm)
    (by decide +kernel)

private theorem hst_g7_1_39_36 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) := groupStats_266_93_46
private def ivs_g7_1_39 : List AQInterval := [⟨36, 316, 3, 5098046, 6279988, 0, 0, 0⟩, ⟨36, 271, 2, 6279989, 6950000, 0, 0, 0⟩]
private def mask_g7_1_39 (i : Nat) : Bool := (i == 36)
private def pSt_g7_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497448, 77302216, 29910800, 14121177824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_39 : checkProfileCanon true 39 7 1 ivs_g7_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_39) (mask := mask_g7_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_39_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_40_36 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) := groupStats_265_93_46
private def ivs_g7_1_40 : List AQInterval := [⟨36, 310, 3, 5229117, 5804924, 0, 0, 0⟩, ⟨36, 267, 2, 5804925, 6950000, 0, 0, 0⟩]
private def mask_g7_1_40 (i : Nat) : Bool := (i == 36)
private def pSt_g7_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (495192, 76702120, 29771304, 13961552288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_40 : checkProfileCanon true 40 7 1 ivs_g7_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_40) (mask := mask_g7_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_40_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_41_5 : statsWU 243 81 42 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_42
private theorem hst_g7_1_41_36 : statsWU 264 93 46 = (492936, 76104280, 29631808, 13803124688) := groupStats_264_93_46
private def ivs_g7_1_41 : List AQInterval := [⟨36, 313, 3, 5360188, 5530692, 0, 0, 0⟩, ⟨5, 256, 2, 5530693, 6950000, 35016873476, 34510907028, 0⟩]
private def mask_g7_1_41 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350427, 49425992, 18370583, 8230690468)
  | 36 => (492936, 76104280, 29631808, 13803124688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_41 : checkProfileCanon true 41 7 1 ivs_g7_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_41) (mask := mask_g7_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_41_5.symm | inr hi => subst hi; exact hst_g7_1_41_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_42_5 : statsWU 242 81 42 = (348705, 49007546, 18277882, 8129008090) := groupStats_242_81_42
private theorem hst_g7_1_42_58 : statsWU 232 84 41 = (352968, 48071870, 19133877, 7674245194) := groupStats_232_84_41
private def ivs_g7_1_42 : List AQInterval := [⟨58, 260, 2, 5491259, 6906244, 74675288167, 73749542264, 0⟩, ⟨5, 263, 2, 6906245, 6950000, 0, 0, 0⟩]
private def mask_g7_1_42 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g7_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348705, 49007546, 18277882, 8129008090)
  | 58 => (352968, 48071870, 19133877, 7674245194)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_42 : checkProfileCanon true 42 7 1 ivs_g7_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_42) (mask := mask_g7_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_58.symm)
    (by intro i hi; unfold mask_g7_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_42_5.symm | inr hi => subst hi; exact hst_g7_1_42_58.symm)
    (by decide +kernel)

private theorem hst_g7_1_43_0 : statsWU 148 64 31 = (127296, 11357904, 5210736, 1170079536) := groupStats_148_64_31
private def ivs_g7_1_43 : List AQInterval := [⟨0, 161, 1, 5622330, 6950000, 45843735469, 45578318107, 0⟩]
private def mask_g7_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (127296, 11357904, 5210736, 1170079536)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_43 : checkProfileCanon true 43 7 1 ivs_g7_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_43) (mask := mask_g7_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_44_0 : statsWU 147 64 31 = (126208, 11196880, 5164512, 1146247984) := groupStats_147_64_31
private def ivs_g7_1_44 : List AQInterval := [⟨0, 157, 1, 5753401, 6950000, 25375642670, 25315119807, 0⟩]
private def mask_g7_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126208, 11196880, 5164512, 1146247984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_44 : checkProfileCanon true 44 7 1 ivs_g7_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_44) (mask := mask_g7_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_45_0 : statsWU 146 64 31 = (125120, 11036944, 5118288, 1122737392) := groupStats_146_64_31
private def ivs_g7_1_45 : List AQInterval := [⟨0, 155, 1, 5884472, 6950000, 20742977704, 20770496164, 0⟩]
private def mask_g7_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125120, 11036944, 5118288, 1122737392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_45 : checkProfileCanon true 45 7 1 ivs_g7_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_45) (mask := mask_g7_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_46_0 : statsWU 145 64 31 = (124032, 10878096, 5072064, 1099545584) := groupStats_145_64_31
private def ivs_g7_1_46 : List AQInterval := [⟨0, 154, 1, 6015543, 6950000, 19751902806, 20078796493, 0⟩]
private def mask_g7_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (124032, 10878096, 5072064, 1099545584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_46 : checkProfileCanon true 46 7 1 ivs_g7_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_46) (mask := mask_g7_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_47_0 : statsWU 144 64 31 = (122944, 10720336, 5025840, 1076670384) := groupStats_144_64_31
private def ivs_g7_1_47 : List AQInterval := [⟨0, 154, 1, 6146614, 6950000, 6996831516, 7053385026, 0⟩]
private def mask_g7_1_47 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122944, 10720336, 5025840, 1076670384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_47 : checkProfileCanon true 47 7 1 ivs_g7_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_47) (mask := mask_g7_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_47_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_48_0 : statsWU 143 64 31 = (121856, 10563664, 4979616, 1054109616) := groupStats_143_64_31
private def ivs_g7_1_48 : List AQInterval := [⟨0, 154, 1, 6277685, 6950000, 479195053, 539786782, 0⟩]
private def mask_g7_1_48 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121856, 10563664, 4979616, 1054109616)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_48 : checkProfileCanon true 48 7 1 ivs_g7_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_48) (mask := mask_g7_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_48_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_49_0 : statsWU 142 64 31 = (120768, 10408080, 4933392, 1031861104) := groupStats_142_64_31
private def ivs_g7_1_49 : List AQInterval := [⟨0, 154, 1, 6408756, 6950000, 0, 0, 0⟩]
private def mask_g7_1_49 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120768, 10408080, 4933392, 1031861104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_49 : checkProfileCanon true 49 7 1 ivs_g7_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_49) (mask := mask_g7_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_49_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_50_0 : statsWU 141 64 31 = (119680, 10253584, 4887168, 1009922672) := groupStats_141_64_31
private def ivs_g7_1_50 : List AQInterval := [⟨0, 154, 1, 6539827, 6950000, 0, 0, 0⟩]
private def mask_g7_1_50 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119680, 10253584, 4887168, 1009922672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_50 : checkProfileCanon true 50 7 1 ivs_g7_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_50) (mask := mask_g7_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_50_0.symm)
    (by decide +kernel)

theorem groupHi_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, hpr_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, hpr_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, hpr_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, hpr_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, hpr_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, hpr_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, hpr_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, hpr_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, hpr_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, hpr_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, hpr_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, hpr_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, hpr_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, hpr_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, hpr_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, hpr_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, hpr_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, hpr_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, hpr_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, hpr_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, hpr_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, hpr_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, hpr_g7_1_28⟩
  | 29 => exact ⟨ivs_g7_1_29, hpr_g7_1_29⟩
  | 30 => exact ⟨ivs_g7_1_30, hpr_g7_1_30⟩
  | 31 => exact ⟨ivs_g7_1_31, hpr_g7_1_31⟩
  | 32 => exact ⟨ivs_g7_1_32, hpr_g7_1_32⟩
  | 33 => exact ⟨ivs_g7_1_33, hpr_g7_1_33⟩
  | 34 => exact ⟨ivs_g7_1_34, hpr_g7_1_34⟩
  | 35 => exact ⟨ivs_g7_1_35, hpr_g7_1_35⟩
  | 36 => exact ⟨ivs_g7_1_36, hpr_g7_1_36⟩
  | 37 => exact ⟨ivs_g7_1_37, hpr_g7_1_37⟩
  | 38 => exact ⟨ivs_g7_1_38, hpr_g7_1_38⟩
  | 39 => exact ⟨ivs_g7_1_39, hpr_g7_1_39⟩
  | 40 => exact ⟨ivs_g7_1_40, hpr_g7_1_40⟩
  | 41 => exact ⟨ivs_g7_1_41, hpr_g7_1_41⟩
  | 42 => exact ⟨ivs_g7_1_42, hpr_g7_1_42⟩
  | 43 => exact ⟨ivs_g7_1_43, hpr_g7_1_43⟩
  | 44 => exact ⟨ivs_g7_1_44, hpr_g7_1_44⟩
  | 45 => exact ⟨ivs_g7_1_45, hpr_g7_1_45⟩
  | 46 => exact ⟨ivs_g7_1_46, hpr_g7_1_46⟩
  | 47 => exact ⟨ivs_g7_1_47, hpr_g7_1_47⟩
  | 48 => exact ⟨ivs_g7_1_48, hpr_g7_1_48⟩
  | 49 => exact ⟨ivs_g7_1_49, hpr_g7_1_49⟩
  | 50 => exact ⟨ivs_g7_1_50, hpr_g7_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
