import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup33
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

private abbrev pB_g7_2_0 := baseRank_64_30
private abbrev pT_g7_2_0 := tailRank_64_30
private theorem hpT_g7_2_0 : buildWUTables 64 30 = (pB_g7_2_0, pT_g7_2_0) := rank_eq_64_30
private abbrev pB_g7_2_5 := baseRank_81_41
private abbrev pT_g7_2_5 := tailRank_81_41
private theorem hpT_g7_2_5 : buildWUTables 81 41 = (pB_g7_2_5, pT_g7_2_5) := rank_eq_81_41
private abbrev pB_g7_2_14 := baseRank_72_34
private abbrev pT_g7_2_14 := tailRank_72_34
private theorem hpT_g7_2_14 : buildWUTables 72 34 = (pB_g7_2_14, pT_g7_2_14) := rank_eq_72_34
private abbrev pB_g7_2_19 := baseRank_77_36
private abbrev pT_g7_2_19 := tailRank_77_36
private theorem hpT_g7_2_19 : buildWUTables 77 36 = (pB_g7_2_19, pT_g7_2_19) := rank_eq_77_36
private abbrev pB_g7_2_25 := baseRank_81_38
private abbrev pT_g7_2_25 := tailRank_81_38
private theorem hpT_g7_2_25 : buildWUTables 81 38 = (pB_g7_2_25, pT_g7_2_25) := rank_eq_81_38
private abbrev pB_g7_2_36 := baseRank_93_45
private abbrev pT_g7_2_36 := tailRank_93_45
private theorem hpT_g7_2_36 : buildWUTables 93 45 = (pB_g7_2_36, pT_g7_2_36) := rank_eq_93_45
private abbrev pB_g7_2_44 := baseRank_105_49
private abbrev pT_g7_2_44 := tailRank_105_49
private theorem hpT_g7_2_44 : buildWUTables 105 49 = (pB_g7_2_44, pT_g7_2_44) := rank_eq_105_49
private abbrev pB_g7_2_51 := baseRank_86_41
private abbrev pT_g7_2_51 := tailRank_86_41
private theorem hpT_g7_2_51 : buildWUTables 86 41 = (pB_g7_2_51, pT_g7_2_51) := rank_eq_86_41
private abbrev pB_g7_2_54 := baseRank_84_41
private abbrev pT_g7_2_54 := tailRank_84_41
private theorem hpT_g7_2_54 : buildWUTables 84 41 = (pB_g7_2_54, pT_g7_2_54) := rank_eq_84_41
private abbrev pB_g7_2_55 := baseRank_64_29
private abbrev pT_g7_2_55 := tailRank_64_29
private theorem hpT_g7_2_55 : buildWUTables 64 29 = (pB_g7_2_55, pT_g7_2_55) := rank_eq_64_29
private abbrev pB_g7_2_56 := baseRank_51_23
private abbrev pT_g7_2_56 := tailRank_51_23
private theorem hpT_g7_2_56 : buildWUTables 51 23 = (pB_g7_2_56, pT_g7_2_56) := rank_eq_51_23
private abbrev pB_g7_2_58 := baseRank_84_40
private abbrev pT_g7_2_58 := tailRank_84_40
private theorem hpT_g7_2_58 : buildWUTables 84 40 = (pB_g7_2_58, pT_g7_2_58) := rank_eq_84_40
private abbrev pB_g7_2_78 := baseRank_75_35
private abbrev pT_g7_2_78 := tailRank_75_35
private theorem hpT_g7_2_78 : buildWUTables 75 35 = (pB_g7_2_78, pT_g7_2_78) := rank_eq_75_35
private def pTbl_g7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_2_0, pT_g7_2_0)
  | 5 => (pB_g7_2_5, pT_g7_2_5)
  | 14 => (pB_g7_2_14, pT_g7_2_14)
  | 19 => (pB_g7_2_19, pT_g7_2_19)
  | 25 => (pB_g7_2_25, pT_g7_2_25)
  | 36 => (pB_g7_2_36, pT_g7_2_36)
  | 44 => (pB_g7_2_44, pT_g7_2_44)
  | 51 => (pB_g7_2_51, pT_g7_2_51)
  | 54 => (pB_g7_2_54, pT_g7_2_54)
  | 55 => (pB_g7_2_55, pT_g7_2_55)
  | 56 => (pB_g7_2_56, pT_g7_2_56)
  | 58 => (pB_g7_2_58, pT_g7_2_58)
  | 78 => (pB_g7_2_78, pT_g7_2_78)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_2_5_14 : statsWU 269 72 34 = (319410, 48553960, 14945840, 8874639410) := groupStats_269_72_34
private def ivs_g7_2_5 : List AQInterval := [⟨14, 232, 5, 641632, 2007966, 0, 0, 0⟩, ⟨14, 207, 2, 2007967, 6950000, 0, 0, 0⟩]
private def mask_g7_2_5 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319410, 48553960, 14945840, 8874639410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_5 : checkProfileCanon true 5 7 2 ivs_g7_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_5) (mask := mask_g7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_5_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_6_14 : statsWU 268 72 34 = (318045, 48186775, 14880635, 8775866645) := groupStats_268_72_34
private def ivs_g7_2_6 : List AQInterval := [⟨14, 226, 5, 772703, 1386975, 0, 0, 0⟩, ⟨14, 232, 4, 1386976, 3175234, 17536316914, 16801553861, 0⟩, ⟨14, 269, 3, 3175235, 6950000, 0, 0, 0⟩]
private def mask_g7_2_6 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (318045, 48186775, 14880635, 8775866645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_6 : checkProfileCanon true 6 7 2 ivs_g7_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_6) (mask := mask_g7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_6_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_7_14 : statsWU 267 72 34 = (316680, 47820955, 14815430, 8677826885) := groupStats_267_72_34
private def ivs_g7_2_7 : List AQInterval := [⟨14, 230, 5, 903774, 1176849, 0, 0, 0⟩, ⟨14, 225, 4, 1176850, 2617180, 65796622216, 63476073228, 0⟩, ⟨14, 210, 2, 2617181, 6950000, 0, 0, 0⟩]
private def mask_g7_2_7 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (316680, 47820955, 14815430, 8677826885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_7 : checkProfileCanon true 7 7 2 ivs_g7_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_7) (mask := mask_g7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_7_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_8_5 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_41
private def ivs_g7_2_8 : List AQInterval := [⟨5, 248, 5, 1034845, 2028732, 3595352165, 2401782387, 0⟩, ⟨5, 236, 3, 2028733, 3567444, 149845669702, 148893215194, 0⟩, ⟨5, 287, 3, 3567445, 6950000, 0, 0, 0⟩]
private def mask_g7_2_8 (i : Nat) : Bool := (i == 5)
private def pSt_g7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_8 : checkProfileCanon true 8 7 2 ivs_g7_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_8) (mask := mask_g7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_5.symm)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_8_5.symm)
    (by decide +kernel)

private theorem hst_g7_2_9_51 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) := groupStats_291_86_41
private def ivs_g7_2_9 : List AQInterval := [⟨51, 259, 5, 1165916, 2016165, 58633113160, 55386910236, 0⟩, ⟨51, 264, 4, 2016166, 3228196, 61435105641, 59937835014, 0⟩, ⟨51, 238, 2, 3228197, 6950000, 0, 0, 0⟩]
private def mask_g7_2_9 (i : Nat) : Bool := (i == 51)
private def pSt_g7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (481068, 80026177, 26850551, 15875488237)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_9 : checkProfileCanon true 9 7 2 ivs_g7_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_9) (mask := mask_g7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_9_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_10_51 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) := groupStats_290_86_41
private def ivs_g7_2_10 : List AQInterval := [⟨51, 264, 5, 1296987, 2207623, 28192807779, 26180547749, 0⟩, ⟨51, 269, 4, 2207624, 3474549, 25863098859, 24545228984, 0⟩, ⟨51, 239, 2, 3474550, 6950000, 0, 0, 0⟩]
private def mask_g7_2_10 (i : Nat) : Bool := (i == 51)
private def pSt_g7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (479136, 79463965, 26740210, 15711884545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_10 : checkProfileCanon true 10 7 2 ivs_g7_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_10) (mask := mask_g7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_10_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_11_14 : statsWU 263 72 34 = (311220, 46371325, 14554610, 8292943295) := groupStats_263_72_34
private def ivs_g7_2_11 : List AQInterval := [⟨14, 237, 4, 1428058, 2931164, 37754572247, 36547172652, 0⟩, ⟨14, 215, 2, 2931165, 6950000, 0, 0, 0⟩]
private def mask_g7_2_11 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (311220, 46371325, 14554610, 8292943295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_11 : checkProfileCanon true 11 7 2 ivs_g7_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_11) (mask := mask_g7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_11_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_12_14 : statsWU 262 72 34 = (309855, 46012330, 14489405, 8198527610) := groupStats_262_72_34
private def ivs_g7_2_12 : List AQInterval := [⟨14, 241, 4, 1559129, 3090134, 23087411237, 22155178298, 0⟩, ⟨14, 216, 2, 3090135, 6950000, 0, 0, 0⟩]
private def mask_g7_2_12 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (309855, 46012330, 14489405, 8198527610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_12 : checkProfileCanon true 12 7 2 ivs_g7_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_12) (mask := mask_g7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_12_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_13_14 : statsWU 261 72 34 = (308490, 45654700, 14424200, 8104828550) := groupStats_261_72_34
private def ivs_g7_2_13 : List AQInterval := [⟨14, 244, 4, 1690200, 3211837, 8215067554, 7263884125, 0⟩, ⟨14, 217, 2, 3211838, 6950000, 0, 0, 0⟩]
private def mask_g7_2_13 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (308490, 45654700, 14424200, 8104828550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_13 : checkProfileCanon true 13 7 2 ivs_g7_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_13) (mask := mask_g7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_13_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_14_14 : statsWU 260 72 34 = (307125, 45298435, 14358995, 8011843385) := groupStats_260_72_34
private def ivs_g7_2_14 : List AQInterval := [⟨14, 247, 4, 1821271, 3232718, 0, 0, 0⟩, ⟨14, 218, 2, 3232719, 6950000, 0, 0, 0⟩]
private def mask_g7_2_14 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (307125, 45298435, 14358995, 8011843385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_14 : checkProfileCanon true 14 7 2 ivs_g7_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_14) (mask := mask_g7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_14_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_15_5 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_41
private theorem hst_g7_2_15_14 : statsWU 259 72 34 = (305760, 44943535, 14293790, 7919569385) := groupStats_259_72_34
private theorem hst_g7_2_15_19 : statsWU 252 77 36 = (333333, 48213886, 16618328, 8295139594) := groupStats_252_77_36
private def ivs_g7_2_15 : List AQInterval := [⟨14, 246, 4, 1952342, 2125546, 0, 0, 0⟩, ⟨19, 242, 4, 2125547, 3413292, 0, 0, 0⟩, ⟨5, 205, 1, 3413293, 6950000, 295593339117, 295442973325, 0⟩]
private def mask_g7_2_15 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 19)))
private def pSt_g7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395199, 60910010, 20780809, 11178859510)
  | 14 => (305760, 44943535, 14293790, 7919569385)
  | 19 => (333333, 48213886, 16618328, 8295139594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_15 : checkProfileCanon true 15 7 2 ivs_g7_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_15) (mask := mask_g7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_14.symm | inr hi => subst hi; exact hpT_g7_2_19.symm)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_15_14.symm | inr hi => subst hi; exact hst_g7_2_15_19.symm)
    (by decide +kernel)

private theorem hst_g7_2_16_5 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_41
private def ivs_g7_2_16 : List AQInterval := [⟨5, 256, 4, 2083413, 2838368, 37182571641, 35347664045, 0⟩, ⟨5, 251, 3, 2838369, 4342018, 73825096882, 72395368038, 0⟩, ⟨5, 238, 2, 4342019, 6950000, 0, 0, 0⟩]
private def mask_g7_2_16 (i : Nat) : Bool := (i == 5)
private def pSt_g7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_16 : checkProfileCanon true 16 7 2 ivs_g7_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_16) (mask := mask_g7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_5.symm)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_16_5.symm)
    (by decide +kernel)

private theorem hst_g7_2_17_5 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_41
private def ivs_g7_2_17 : List AQInterval := [⟨5, 261, 4, 2214484, 3117840, 12020464287, 11037732005, 0⟩, ⟨5, 258, 3, 3117841, 4819612, 36587273050, 35804423549, 0⟩, ⟨5, 239, 2, 4819613, 6950000, 0, 0, 0⟩]
private def mask_g7_2_17 (i : Nat) : Bool := (i == 5)
private def pSt_g7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_17 : checkProfileCanon true 17 7 2 ivs_g7_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_17) (mask := mask_g7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_5.symm)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_17_5.symm)
    (by decide +kernel)

private theorem hst_g7_2_18_5 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_41
private theorem hst_g7_2_18_36 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) := groupStats_287_93_45
private def ivs_g7_2_18 : List AQInterval := [⟨5, 263, 4, 2345555, 2708796, 0, 0, 0⟩, ⟨36, 283, 4, 2708797, 3735201, 27184428365, 25408761498, 0⟩, ⟨5, 209, 1, 3735202, 6950000, 344699894211, 344489085988, 0⟩]
private def mask_g7_2_18 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (390033, 59525522, 20502706, 10807813282)
  | 36 => (544341, 90344828, 32795539, 17742250554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_18 : checkProfileCanon true 18 7 2 ivs_g7_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_18) (mask := mask_g7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_18_5.symm | inr hi => subst hi; exact hst_g7_2_18_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_19_5 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_41
private theorem hst_g7_2_19_44 : statsWU 336 105 49 = (810825, 156820300, 55143900, 35992898900) := groupStats_336_105_49
private theorem hst_g7_2_19_56 : statsWU 161 51 23 = (95004, 8818088, 3119128, 971565076) := groupStats_161_51_23
private def ivs_g7_2_19 : List AQInterval := [⟨44, 335, 5, 2476626, 3780876, 33118840781, 30666587314, 0⟩, ⟨56, 147, 1, 3780877, 6458695, 47528203595, 47451129908, 0⟩, ⟨5, 310, 3, 6458696, 6950000, 0, 0, 0⟩]
private def mask_g7_2_19 (i : Nat) : Bool := (i == 5) || ((i == 44) || ((i == 56)))
private def pSt_g7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (388311, 59067470, 20410005, 10685971450)
  | 44 => (810825, 156820300, 55143900, 35992898900)
  | 56 => (95004, 8818088, 3119128, 971565076)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_19 : checkProfileCanon true 19 7 2 ivs_g7_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_19) (mask := mask_g7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_44.symm | inr hi => subst hi; exact hpT_g7_2_56.symm)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_19_44.symm | inr hi => subst hi; exact hst_g7_2_19_56.symm)
    (by decide +kernel)

private theorem hst_g7_2_20_51 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) := groupStats_280_86_41
private def ivs_g7_2_20 : List AQInterval := [⟨51, 280, 4, 2607697, 3400131, 28236003488, 26240893556, 0⟩, ⟨51, 273, 3, 3400132, 4918996, 72686446100, 71494019666, 0⟩, ⟨51, 252, 2, 4918997, 6950000, 0, 0, 0⟩]
private def mask_g7_2_20 (i : Nat) : Bool := (i == 51)
private def pSt_g7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (459816, 73948105, 25636800, 14136947125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_20 : checkProfileCanon true 20 7 2 ivs_g7_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_20) (mask := mask_g7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_20_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_21_51 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) := groupStats_279_86_41
private def ivs_g7_2_21 : List AQInterval := [⟨51, 283, 4, 2738768, 3565374, 1783191236, 628137336, 0⟩, ⟨51, 277, 3, 3565375, 5153836, 55370710607, 54300653574, 0⟩, ⟨51, 254, 2, 5153837, 6950000, 0, 0, 0⟩]
private def mask_g7_2_21 (i : Nat) : Bool := (i == 51)
private def pSt_g7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (457884, 73407145, 25526459, 13985478325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_21 : checkProfileCanon true 21 7 2 ivs_g7_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_21) (mask := mask_g7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_21_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_22_36 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) := groupStats_283_93_45
private def ivs_g7_2_22 : List AQInterval := [⟨36, 291, 4, 2869839, 3830685, 26371308260, 25025605232, 0⟩, ⟨36, 287, 3, 3830686, 5597233, 64265232916, 62852022862, 0⟩, ⟨36, 312, 3, 5597234, 6950000, 0, 0, 0⟩]
private def mask_g7_2_22 (i : Nat) : Bool := (i == 36)
private def pSt_g7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (535325, 87770760, 32238295, 17007342870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_22 : checkProfileCanon true 22 7 2 ivs_g7_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_22) (mask := mask_g7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_22_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_23_36 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) := groupStats_282_93_45
private def ivs_g7_2_23 : List AQInterval := [⟨36, 295, 4, 3000910, 4001799, 0, 0, 0⟩, ⟨36, 290, 3, 4001800, 5820542, 25926026178, 24852547495, 0⟩, ⟨36, 313, 3, 5820543, 6950000, 0, 0, 0⟩]
private def mask_g7_2_23 (i : Nat) : Bool := (i == 36)
private def pSt_g7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (533071, 87132878, 32098984, 16826822264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_23 : checkProfileCanon true 23 7 2 ivs_g7_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_23) (mask := mask_g7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_23_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_24_36 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) := groupStats_281_93_45
private def ivs_g7_2_24 : List AQInterval := [⟨36, 299, 4, 3131981, 3969238, 0, 0, 0⟩, ⟨36, 289, 3, 3969239, 5705005, 38314077879, 37251198267, 0⟩, ⟨36, 314, 3, 5705006, 6950000, 0, 0, 0⟩]
private def mask_g7_2_24 (i : Nat) : Bool := (i == 36)
private def pSt_g7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (530817, 86497250, 31959673, 16647575168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_24 : checkProfileCanon true 24 7 2 ivs_g7_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_24) (mask := mask_g7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_24_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_25_5 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_41
private theorem hst_g7_2_25_78 : statsWU 214 75 35 = (261990, 32762280, 12664350, 4817163390) := groupStats_214_75_35
private def ivs_g7_2_25 : List AQInterval := [⟨78, 232, 3, 3263052, 4967126, 1842717877, 1333916595, 0⟩, ⟨5, 246, 2, 4967127, 6950000, 0, 0, 0⟩]
private def mask_g7_2_25 (i : Nat) : Bool := (i == 5) || ((i == 78))
private def pSt_g7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377979, 56355320, 19853799, 9974001940)
  | 78 => (261990, 32762280, 12664350, 4817163390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_25 : checkProfileCanon true 25 7 2 ivs_g7_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_25) (mask := mask_g7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_78.symm)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_25_5.symm | inr hi => subst hi; exact hst_g7_2_25_78.symm)
    (by decide +kernel)

private theorem hst_g7_2_26_5 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_41
private theorem hst_g7_2_26_25 : statsWU 213 81 38 = (297726, 37489738, 15506452, 5510200124) := groupStats_213_81_38
private def ivs_g7_2_26 : List AQInterval := [⟨25, 236, 3, 3394123, 5340589, 1750553, 0, 0⟩, ⟨5, 246, 2, 5340590, 6950000, 0, 0, 0⟩]
private def mask_g7_2_26 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376257, 55909322, 19761098, 9858488458)
  | 25 => (297726, 37489738, 15506452, 5510200124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_26 : checkProfileCanon true 26 7 2 ivs_g7_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_26) (mask := mask_g7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_25.symm)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_26_5.symm | inr hi => subst hi; exact hst_g7_2_26_25.symm)
    (by decide +kernel)

private theorem hst_g7_2_27_5 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_41
private theorem hst_g7_2_27_25 : statsWU 212 81 38 = (296010, 37124230, 15414230, 5432346920) := groupStats_212_81_38
private def ivs_g7_2_27 : List AQInterval := [⟨25, 241, 3, 3525194, 5354158, 2172470941, 1667126439, 0⟩, ⟨5, 247, 2, 5354159, 6950000, 0, 0, 0⟩]
private def mask_g7_2_27 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374535, 55465046, 19668397, 9743865250)
  | 25 => (296010, 37124230, 15414230, 5432346920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_27 : checkProfileCanon true 27 7 2 ivs_g7_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_27) (mask := mask_g7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_25.symm)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_27_5.symm | inr hi => subst hi; exact hst_g7_2_27_25.symm)
    (by decide +kernel)

private theorem hst_g7_2_28_5 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_41
private theorem hst_g7_2_28_54 : statsWU 246 84 41 = (378840, 54268214, 20578103, 9158690002) := groupStats_246_84_41
private def ivs_g7_2_28 : List AQInterval := [⟨54, 263, 3, 3656265, 5091275, 33338894928, 32186474342, 0⟩, ⟨5, 247, 2, 5091276, 6950000, 0, 0, 0⟩]
private def mask_g7_2_28 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372813, 55022492, 19575696, 9630128872)
  | 54 => (378840, 54268214, 20578103, 9158690002)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_28 : checkProfileCanon true 28 7 2 ivs_g7_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_28) (mask := mask_g7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_54.symm)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_28_5.symm | inr hi => subst hi; exact hst_g7_2_28_54.symm)
    (by decide +kernel)

private theorem hst_g7_2_29_0 : statsWU 162 64 30 = (142135, 13688360, 5833115, 1534380960) := groupStats_162_64_30
private def ivs_g7_2_29 : List AQInterval := [⟨0, 183, 2, 3787336, 6388133, 11108249058, 10857095278, 0⟩, ⟨0, 189, 2, 6388134, 6950000, 0, 0, 0⟩]
private def mask_g7_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142135, 13688360, 5833115, 1534380960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_29 : checkProfileCanon true 29 7 2 ivs_g7_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_29) (mask := mask_g7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_30_0 : statsWU 161 64 30 = (141050, 13512590, 5787080, 1505906220) := groupStats_161_64_30
private def ivs_g7_2_30 : List AQInterval := [⟨0, 186, 2, 3918407, 6681567, 1024294721, 839604497, 0⟩, ⟨0, 192, 2, 6681568, 6950000, 0, 0, 0⟩]
private def mask_g7_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141050, 13512590, 5787080, 1505906220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_30 : checkProfileCanon true 30 7 2 ivs_g7_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_30) (mask := mask_g7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_31_0 : statsWU 160 64 30 = (139965, 13337905, 5741045, 1477781935) := groupStats_160_64_30
private def ivs_g7_2_31 : List AQInterval := [⟨0, 190, 2, 4049478, 6827182, 0, 0, 0⟩, ⟨0, 194, 2, 6827183, 6950000, 0, 0, 0⟩]
private def mask_g7_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139965, 13337905, 5741045, 1477781935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_31 : checkProfileCanon true 31 7 2 ivs_g7_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_31) (mask := mask_g7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_32_0 : statsWU 159 64 30 = (138880, 13164305, 5695010, 1450005935) := groupStats_159_64_30
private def ivs_g7_2_32 : List AQInterval := [⟨0, 193, 2, 4180549, 6834995, 0, 0, 0⟩, ⟨0, 196, 2, 6834996, 6950000, 0, 0, 0⟩]
private def mask_g7_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138880, 13164305, 5695010, 1450005935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_32 : checkProfileCanon true 32 7 2 ivs_g7_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_32) (mask := mask_g7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_33_0 : statsWU 158 64 30 = (137795, 12991790, 5648975, 1422576050) := groupStats_158_64_30
private def ivs_g7_2_33 : List AQInterval := [⟨0, 195, 2, 4311620, 6617585, 0, 0, 0⟩, ⟨0, 154, 1, 6617586, 6950000, 0, 0, 0⟩]
private def mask_g7_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137795, 12991790, 5648975, 1422576050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_33 : checkProfileCanon true 33 7 2 ivs_g7_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_33) (mask := mask_g7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_34_0 : statsWU 157 64 30 = (136710, 12820360, 5602940, 1395490110) := groupStats_157_64_30
private def ivs_g7_2_34 : List AQInterval := [⟨0, 191, 2, 4442691, 4903532, 0, 0, 0⟩, ⟨0, 145, 1, 4903533, 6950000, 28912177465, 28899106033, 0⟩]
private def mask_g7_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136710, 12820360, 5602940, 1395490110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_34 : checkProfileCanon true 34 7 2 ivs_g7_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_34) (mask := mask_g7_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_35_51 : statsWU 265 86 41 = (430836, 66036565, 23981685, 11976555745) := groupStats_265_86_41
private def ivs_g7_2_35 : List AQInterval := [⟨51, 298, 3, 4573762, 5698066, 3876529206, 2978226465, 0⟩, ⟨51, 262, 2, 5698067, 6950000, 0, 0, 0⟩]
private def mask_g7_2_35 (i : Nat) : Bool := (i == 51)
private def pSt_g7_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430836, 66036565, 23981685, 11976555745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_35 : checkProfileCanon true 35 7 2 ivs_g7_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_35) (mask := mask_g7_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_35_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_36_51 : statsWU 264 86 41 = (428904, 65524585, 23871344, 11840881045) := groupStats_264_86_41
private def ivs_g7_2_36 : List AQInterval := [⟨51, 300, 3, 4704833, 5666319, 0, 0, 0⟩, ⟨51, 263, 2, 5666320, 6950000, 0, 0, 0⟩]
private def mask_g7_2_36 (i : Nat) : Bool := (i == 51)
private def pSt_g7_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428904, 65524585, 23871344, 11840881045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_36 : checkProfileCanon true 36 7 2 ivs_g7_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_36) (mask := mask_g7_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_36_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_37_55 : statsWU 173 64 29 = (153360, 15620670, 6295490, 1862701650) := groupStats_173_64_29
private def ivs_g7_2_37 : List AQInterval := [⟨55, 212, 2, 4835904, 5736987, 0, 0, 0⟩, ⟨55, 171, 1, 5736988, 6950000, 53323218204, 53097618915, 0⟩]
private def mask_g7_2_37 (i : Nat) : Bool := (i == 55)
private def pSt_g7_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (153360, 15620670, 6295490, 1862701650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_37 : checkProfileCanon true 37 7 2 ivs_g7_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_37) (mask := mask_g7_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_55.symm)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_37_55.symm)
    (by decide +kernel)

private theorem hst_g7_2_38_36 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) := groupStats_267_93_45
private def ivs_g7_2_38 : List AQInterval := [⟨36, 315, 3, 4966975, 6366798, 0, 0, 0⟩, ⟨36, 272, 2, 6366799, 6950000, 0, 0, 0⟩]
private def mask_g7_2_38 (i : Nat) : Bool := (i == 36)
private def pSt_g7_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499261, 77835128, 30009319, 14269309894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_38 : checkProfileCanon true 38 7 2 ivs_g7_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_38) (mask := mask_g7_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_38_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_39_36 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) := groupStats_266_93_45
private def ivs_g7_2_39 : List AQInterval := [⟨36, 315, 3, 5098046, 6184361, 0, 0, 0⟩, ⟨36, 270, 2, 6184362, 6950000, 0, 0, 0⟩]
private def mask_g7_2_39 (i : Nat) : Bool := (i == 36)
private def pSt_g7_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497007, 77233310, 29870008, 14108624488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_39 : checkProfileCanon true 39 7 2 ivs_g7_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_39) (mask := mask_g7_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_39_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_40_36 : statsWU 265 93 45 = (494753, 76633746, 29730697, 13949140464) := groupStats_265_93_45
private def ivs_g7_2_40 : List AQInterval := [⟨36, 310, 3, 5229117, 5687756, 0, 0, 0⟩, ⟨36, 267, 2, 5687757, 6950000, 25886091472, 25370486357, 0⟩]
private def mask_g7_2_40 (i : Nat) : Bool := (i == 36)
private def pSt_g7_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (494753, 76633746, 29730697, 13949140464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_40 : checkProfileCanon true 40 7 2 ivs_g7_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_40) (mask := mask_g7_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_40_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_41_5 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_41
private theorem hst_g7_2_41_58 : statsWU 233 84 40 = (354240, 48423255, 19189230, 7761911925) := groupStats_233_84_40
private def ivs_g7_2_41 : List AQInterval := [⟨58, 256, 2, 5360188, 6565133, 80480343478, 79472107207, 0⟩, ⟨5, 259, 2, 6565134, 6950000, 0, 0, 0⟩]
private def mask_g7_2_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g7_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350427, 49425992, 18370583, 8230690468)
  | 58 => (354240, 48423255, 19189230, 7761911925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_41 : checkProfileCanon true 41 7 2 ivs_g7_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_41) (mask := mask_g7_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_58.symm)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_41_5.symm | inr hi => subst hi; exact hst_g7_2_41_58.symm)
    (by decide +kernel)

private theorem hst_g7_2_42_5 : statsWU 242 81 41 = (348705, 49007546, 18277882, 8129008090) := groupStats_242_81_41
private theorem hst_g7_2_42_58 : statsWU 232 84 40 = (352395, 47993370, 19086320, 7661748720) := groupStats_232_84_40
private def ivs_g7_2_42 : List AQInterval := [⟨58, 260, 2, 5491259, 6930390, 67579151127, 66654882136, 0⟩, ⟨5, 263, 2, 6930391, 6950000, 0, 0, 0⟩]
private def mask_g7_2_42 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g7_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348705, 49007546, 18277882, 8129008090)
  | 58 => (352395, 47993370, 19086320, 7661748720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_42 : checkProfileCanon true 42 7 2 ivs_g7_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_42) (mask := mask_g7_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_58.symm)
    (by intro i hi; unfold mask_g7_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_42_5.symm | inr hi => subst hi; exact hst_g7_2_42_58.symm)
    (by decide +kernel)

private theorem hst_g7_2_43_0 : statsWU 148 64 30 = (126945, 11326315, 5188625, 1166836125) := groupStats_148_64_30
private def ivs_g7_2_43 : List AQInterval := [⟨0, 161, 1, 5622330, 6950000, 43279284622, 43058686683, 0⟩]
private def mask_g7_2_43 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126945, 11326315, 5188625, 1166836125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_43 : checkProfileCanon true 43 7 2 ivs_g7_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_43) (mask := mask_g7_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_43_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_44_0 : statsWU 147 64 30 = (125860, 11165735, 5142590, 1143070285) := groupStats_147_64_30
private def ivs_g7_2_44 : List AQInterval := [⟨0, 157, 1, 5753401, 6950000, 25493415228, 25464504619, 0⟩]
private def mask_g7_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125860, 11165735, 5142590, 1143070285)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_44 : checkProfileCanon true 44 7 2 ivs_g7_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_44) (mask := mask_g7_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_45_0 : statsWU 146 64 30 = (124775, 11006240, 5096555, 1119624520) := groupStats_146_64_30
private def ivs_g7_2_45 : List AQInterval := [⟨0, 155, 1, 5884472, 6950000, 26168863401, 26880835348, 0⟩]
private def mask_g7_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (124775, 11006240, 5096555, 1119624520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_45 : checkProfileCanon true 45 7 2 ivs_g7_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_45) (mask := mask_g7_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_46_0 : statsWU 145 64 30 = (123690, 10847830, 5050520, 1096496660) := groupStats_145_64_30
private def ivs_g7_2_46 : List AQInterval := [⟨0, 155, 1, 6015543, 6950000, 10320278771, 10357312591, 0⟩]
private def mask_g7_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123690, 10847830, 5050520, 1096496660)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_46 : checkProfileCanon true 46 7 2 ivs_g7_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_46) (mask := mask_g7_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_47_0 : statsWU 144 64 30 = (122605, 10690505, 5004485, 1073684535) := groupStats_144_64_30
private def ivs_g7_2_47 : List AQInterval := [⟨0, 154, 1, 6146614, 6950000, 10381343394, 10605858952, 0⟩]
private def mask_g7_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122605, 10690505, 5004485, 1073684535)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_47 : checkProfileCanon true 47 7 2 ivs_g7_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_47) (mask := mask_g7_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_48_0 : statsWU 143 64 30 = (121520, 10534265, 4958450, 1051185975) := groupStats_143_64_30
private def ivs_g7_2_48 : List AQInterval := [⟨0, 154, 1, 6277685, 6950000, 2679502194, 2861986873, 0⟩]
private def mask_g7_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121520, 10534265, 4958450, 1051185975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_48 : checkProfileCanon true 48 7 2 ivs_g7_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_48) (mask := mask_g7_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_49_0 : statsWU 142 64 30 = (120435, 10379110, 4912415, 1028998810) := groupStats_142_64_30
private def ivs_g7_2_49 : List AQInterval := [⟨0, 154, 1, 6408756, 6950000, 0, 0, 0⟩]
private def mask_g7_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120435, 10379110, 4912415, 1028998810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_49 : checkProfileCanon true 49 7 2 ivs_g7_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_49) (mask := mask_g7_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_50_0 : statsWU 141 64 30 = (119350, 10225040, 4866380, 1007120870) := groupStats_141_64_30
private def ivs_g7_2_50 : List AQInterval := [⟨0, 154, 1, 6539827, 6950000, 0, 0, 0⟩]
private def mask_g7_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119350, 10225040, 4866380, 1007120870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_50 : checkProfileCanon true 50 7 2 ivs_g7_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_50) (mask := mask_g7_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g7_2_5, hpr_g7_2_5⟩
  | 6 => exact ⟨ivs_g7_2_6, hpr_g7_2_6⟩
  | 7 => exact ⟨ivs_g7_2_7, hpr_g7_2_7⟩
  | 8 => exact ⟨ivs_g7_2_8, hpr_g7_2_8⟩
  | 9 => exact ⟨ivs_g7_2_9, hpr_g7_2_9⟩
  | 10 => exact ⟨ivs_g7_2_10, hpr_g7_2_10⟩
  | 11 => exact ⟨ivs_g7_2_11, hpr_g7_2_11⟩
  | 12 => exact ⟨ivs_g7_2_12, hpr_g7_2_12⟩
  | 13 => exact ⟨ivs_g7_2_13, hpr_g7_2_13⟩
  | 14 => exact ⟨ivs_g7_2_14, hpr_g7_2_14⟩
  | 15 => exact ⟨ivs_g7_2_15, hpr_g7_2_15⟩
  | 16 => exact ⟨ivs_g7_2_16, hpr_g7_2_16⟩
  | 17 => exact ⟨ivs_g7_2_17, hpr_g7_2_17⟩
  | 18 => exact ⟨ivs_g7_2_18, hpr_g7_2_18⟩
  | 19 => exact ⟨ivs_g7_2_19, hpr_g7_2_19⟩
  | 20 => exact ⟨ivs_g7_2_20, hpr_g7_2_20⟩
  | 21 => exact ⟨ivs_g7_2_21, hpr_g7_2_21⟩
  | 22 => exact ⟨ivs_g7_2_22, hpr_g7_2_22⟩
  | 23 => exact ⟨ivs_g7_2_23, hpr_g7_2_23⟩
  | 24 => exact ⟨ivs_g7_2_24, hpr_g7_2_24⟩
  | 25 => exact ⟨ivs_g7_2_25, hpr_g7_2_25⟩
  | 26 => exact ⟨ivs_g7_2_26, hpr_g7_2_26⟩
  | 27 => exact ⟨ivs_g7_2_27, hpr_g7_2_27⟩
  | 28 => exact ⟨ivs_g7_2_28, hpr_g7_2_28⟩
  | 29 => exact ⟨ivs_g7_2_29, hpr_g7_2_29⟩
  | 30 => exact ⟨ivs_g7_2_30, hpr_g7_2_30⟩
  | 31 => exact ⟨ivs_g7_2_31, hpr_g7_2_31⟩
  | 32 => exact ⟨ivs_g7_2_32, hpr_g7_2_32⟩
  | 33 => exact ⟨ivs_g7_2_33, hpr_g7_2_33⟩
  | 34 => exact ⟨ivs_g7_2_34, hpr_g7_2_34⟩
  | 35 => exact ⟨ivs_g7_2_35, hpr_g7_2_35⟩
  | 36 => exact ⟨ivs_g7_2_36, hpr_g7_2_36⟩
  | 37 => exact ⟨ivs_g7_2_37, hpr_g7_2_37⟩
  | 38 => exact ⟨ivs_g7_2_38, hpr_g7_2_38⟩
  | 39 => exact ⟨ivs_g7_2_39, hpr_g7_2_39⟩
  | 40 => exact ⟨ivs_g7_2_40, hpr_g7_2_40⟩
  | 41 => exact ⟨ivs_g7_2_41, hpr_g7_2_41⟩
  | 42 => exact ⟨ivs_g7_2_42, hpr_g7_2_42⟩
  | 43 => exact ⟨ivs_g7_2_43, hpr_g7_2_43⟩
  | 44 => exact ⟨ivs_g7_2_44, hpr_g7_2_44⟩
  | 45 => exact ⟨ivs_g7_2_45, hpr_g7_2_45⟩
  | 46 => exact ⟨ivs_g7_2_46, hpr_g7_2_46⟩
  | 47 => exact ⟨ivs_g7_2_47, hpr_g7_2_47⟩
  | 48 => exact ⟨ivs_g7_2_48, hpr_g7_2_48⟩
  | 49 => exact ⟨ivs_g7_2_49, hpr_g7_2_49⟩
  | 50 => exact ⟨ivs_g7_2_50, hpr_g7_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
