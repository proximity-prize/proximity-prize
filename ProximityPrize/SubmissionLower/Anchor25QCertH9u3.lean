import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup4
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

private abbrev pB_g9_3_0 := baseRank_62_29
private abbrev pT_g9_3_0 := tailRank_62_29
private theorem hpT_g9_3_0 : buildWUTables 62 29 = (pB_g9_3_0, pT_g9_3_0) := rank_eq_62_29
private abbrev pB_g9_3_5 := baseRank_79_40
private abbrev pT_g9_3_5 := tailRank_79_40
private theorem hpT_g9_3_5 : buildWUTables 79 40 = (pB_g9_3_5, pT_g9_3_5) := rank_eq_79_40
private abbrev pB_g9_3_13 := baseRank_71_33
private abbrev pT_g9_3_13 := tailRank_71_33
private theorem hpT_g9_3_13 : buildWUTables 71 33 = (pB_g9_3_13, pT_g9_3_13) := rank_eq_71_33
private abbrev pB_g9_3_14 := baseRank_70_33
private abbrev pT_g9_3_14 := tailRank_70_33
private theorem hpT_g9_3_14 : buildWUTables 70 33 = (pB_g9_3_14, pT_g9_3_14) := rank_eq_70_33
private abbrev pB_g9_3_20 := baseRank_74_35
private abbrev pT_g9_3_20 := tailRank_74_35
private theorem hpT_g9_3_20 : buildWUTables 74 35 = (pB_g9_3_20, pT_g9_3_20) := rank_eq_74_35
private abbrev pB_g9_3_36 := baseRank_91_44
private abbrev pT_g9_3_36 := tailRank_91_44
private theorem hpT_g9_3_36 : buildWUTables 91 44 = (pB_g9_3_36, pT_g9_3_36) := rank_eq_91_44
private abbrev pB_g9_3_51 := baseRank_84_40
private abbrev pT_g9_3_51 := tailRank_84_40
private theorem hpT_g9_3_51 : buildWUTables 84 40 = (pB_g9_3_51, pT_g9_3_51) := rank_eq_84_40
private abbrev pB_g9_3_54 := baseRank_82_40
private abbrev pT_g9_3_54 := tailRank_82_40
private theorem hpT_g9_3_54 : buildWUTables 82 40 = (pB_g9_3_54, pT_g9_3_54) := rank_eq_82_40
private abbrev pB_g9_3_58 := baseRank_82_39
private abbrev pT_g9_3_58 := tailRank_82_39
private theorem hpT_g9_3_58 : buildWUTables 82 39 = (pB_g9_3_58, pT_g9_3_58) := rank_eq_82_39
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_3_0, pT_g9_3_0)
  | 5 => (pB_g9_3_5, pT_g9_3_5)
  | 13 => (pB_g9_3_13, pT_g9_3_13)
  | 14 => (pB_g9_3_14, pT_g9_3_14)
  | 20 => (pB_g9_3_20, pT_g9_3_20)
  | 36 => (pB_g9_3_36, pT_g9_3_36)
  | 51 => (pB_g9_3_51, pT_g9_3_51)
  | 54 => (pB_g9_3_54, pT_g9_3_54)
  | 58 => (pB_g9_3_58, pT_g9_3_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_51 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) := groupStats_294_84_40
private def ivs_g9_3_6 : List AQInterval := [⟨51, 245, 4, 765843, 1889098, 99199298068, 96122009910, 0⟩, ⟨51, 249, 3, 1889099, 3481216, 121447740608, 120076841807, 0⟩, ⟨51, 243, 2, 3481217, 6950000, 0, 0, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (466785, 78135135, 25466740, 15640737195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon true 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_6_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_51 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) := groupStats_293_84_40
private def ivs_g9_3_7 : List AQInterval := [⟨51, 250, 4, 896914, 2149302, 70548240922, 68344519565, 0⟩, ⟨51, 233, 2, 2149303, 4231835, 278898902486, 277901619504, 0⟩, ⟨51, 244, 2, 4231836, 6950000, 0, 0, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (464940, 77592705, 25363830, 15481262775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon true 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_7_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_51 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) := groupStats_292_84_40
private def ivs_g9_3_8 : List AQInterval := [⟨51, 254, 4, 1027985, 2332989, 47360359398, 45665313245, 0⟩, ⟨51, 236, 2, 2332990, 4597694, 250674879699, 249964644105, 0⟩, ⟨51, 248, 2, 4597695, 6950000, 0, 0, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (463095, 77052120, 25260920, 15322871370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon true 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_51 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) := groupStats_291_84_40
private def ivs_g9_3_9 : List AQInterval := [⟨51, 257, 4, 1159056, 2481435, 23345547800, 21983192852, 0⟩, ⟨51, 238, 2, 2481436, 4759177, 240007084558, 239307020441, 0⟩, ⟨51, 250, 2, 4759178, 6950000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (461250, 76513380, 25158010, 15165559290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon true 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_51 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) := groupStats_290_84_40
private def ivs_g9_3_10 : List AQInterval := [⟨51, 261, 4, 1290127, 2608952, 8836502281, 7714148614, 0⟩, ⟨51, 239, 2, 2608953, 4827478, 228597208618, 227920689400, 0⟩, ⟨51, 250, 2, 4827479, 6950000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (459405, 75976485, 25055100, 15009322845)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon true 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_14 : statsWU 263 70 33 = (295868, 43944473, 13458679, 7851858357) := groupStats_263_70_33
private def ivs_g9_3_11 : List AQInterval := [⟨14, 228, 3, 1421198, 3368356, 59071001481, 57851030534, 0⟩, ⟨14, 224, 2, 3368357, 6950000, 0, 0, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (295868, 43944473, 13458679, 7851858357)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon true 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_11_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_14 : statsWU 262 70 33 = (294576, 43604677, 13398686, 7762492009) := groupStats_262_70_33
private def ivs_g9_3_12 : List AQInterval := [⟨14, 232, 3, 1552269, 3608355, 45607592082, 44645915438, 0⟩, ⟨14, 225, 2, 3608356, 6950000, 0, 0, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (294576, 43604677, 13398686, 7762492009)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon true 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_12_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_14 : statsWU 261 70 33 = (293284, 43266173, 13338693, 7673803961) := groupStats_261_70_33
private def ivs_g9_3_13 : List AQInterval := [⟨14, 235, 3, 1683340, 3785708, 33036116016, 32250471947, 0⟩, ⟨14, 226, 2, 3785709, 6950000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (293284, 43266173, 13338693, 7673803961)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon true 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_13_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_14 : statsWU 260 70 33 = (291992, 42928961, 13278700, 7585791629) := groupStats_260_70_33
private def ivs_g9_3_14 : List AQInterval := [⟨14, 238, 3, 1814411, 3931448, 22787740886, 22129605967, 0⟩, ⟨14, 227, 2, 3931449, 6950000, 0, 0, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291992, 42928961, 13278700, 7585791629)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon true 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_14_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_14 : statsWU 259 70 33 = (290700, 42593041, 13218707, 7498452429) := groupStats_259_70_33
private def ivs_g9_3_15 : List AQInterval := [⟨14, 240, 3, 1945482, 4056996, 10325948155, 9764930422, 0⟩, ⟨14, 228, 2, 4056997, 6950000, 0, 0, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290700, 42593041, 13218707, 7498452429)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon true 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_15_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_14 : statsWU 258 70 33 = (289408, 42258413, 13158714, 7411783777) := groupStats_258_70_33
private def ivs_g9_3_16 : List AQInterval := [⟨14, 242, 3, 2076553, 4147170, 0, 0, 0⟩, ⟨14, 228, 2, 4147171, 6950000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289408, 42258413, 13158714, 7411783777)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon true 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_14 : statsWU 257 70 33 = (288116, 41925077, 13098721, 7325783089) := groupStats_257_70_33
private def ivs_g9_3_17 : List AQInterval := [⟨14, 246, 3, 2207624, 4145162, 81752229, 0, 0⟩, ⟨14, 229, 2, 4145163, 6950000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288116, 41925077, 13098721, 7325783089)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon true 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_17_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_14 : statsWU 256 70 33 = (286824, 41593033, 13038728, 7240447781) := groupStats_256_70_33
private def ivs_g9_3_18 : List AQInterval := [⟨14, 242, 3, 2338695, 3177983, 0, 0, 0⟩, ⟨14, 224, 2, 3177984, 5880780, 79742306507, 78864373744, 0⟩, ⟨14, 243, 2, 5880781, 6950000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 14)
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (286824, 41593033, 13038728, 7240447781)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon true 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_18_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_5 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_40
private def ivs_g9_3_19 : List AQInterval := [⟨5, 254, 3, 2469766, 3789903, 38045701264, 37118357873, 0⟩, ⟨5, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨5, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon true 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_19_5.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_5 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private def ivs_g9_3_20 : List AQInterval := [⟨5, 257, 3, 2600837, 3964107, 22367421649, 21482370197, 0⟩, ⟨5, 248, 2, 3964108, 6584266, 67594315481, 67019349449, 0⟩, ⟨5, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon true 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_20_5.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_5 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private def ivs_g9_3_21 : List AQInterval := [⟨5, 259, 3, 2731908, 4103007, 5354991910, 4628573843, 0⟩, ⟨5, 250, 2, 4103008, 6764991, 56066138187, 55498177455, 0⟩, ⟨5, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon true 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_21_5.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_5 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_40
private def ivs_g9_3_22 : List AQInterval := [⟨5, 262, 3, 2862979, 4143038, 0, 0, 0⟩, ⟨5, 250, 2, 4143039, 6738654, 53681996409, 53109937442, 0⟩, ⟨5, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon true 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_22_5.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_51 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) := groupStats_277_84_40
private def ivs_g9_3_23 : List AQInterval := [⟨51, 272, 3, 2994050, 4085540, 53941507550, 51082836141, 0⟩, ⟨51, 256, 2, 4085541, 6083023, 121966343466, 120939081189, 0⟩, ⟨51, 264, 2, 6083024, 6950000, 0, 0, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435420, 69164745, 23717270, 13074452895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon true 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_23_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_51 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private def ivs_g9_3_24 : List AQInterval := [⟨51, 275, 3, 3125121, 4387984, 21666460029, 20808493913, 0⟩, ⟨51, 263, 2, 4387985, 6768496, 96094927585, 95318553626, 0⟩, ⟨51, 272, 2, 6768497, 6950000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon true 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_51 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) := groupStats_275_84_40
private def ivs_g9_3_25 : List AQInterval := [⟨51, 278, 3, 3256192, 4535118, 7589121848, 6390511971, 0⟩, ⟨51, 264, 2, 4535119, 6950000, 62859799627, 62223873160, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431730, 68144460, 23511450, 12792343170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon true 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_51 : statsWU 274 84 40 = (429885, 67637085, 23408540, 12652815045) := groupStats_274_84_40
private def ivs_g9_3_26 : List AQInterval := [⟨51, 282, 3, 3387263, 4631502, 3466630017, 2606509107, 0⟩, ⟨51, 263, 2, 4631503, 6950000, 31261279226, 30685581690, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429885, 67637085, 23408540, 12652815045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon true 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_51 : statsWU 273 84 40 = (428040, 67131555, 23305630, 12514299825) := groupStats_273_84_40
private def ivs_g9_3_27 : List AQInterval := [⟨51, 282, 3, 3518334, 4455842, 0, 0, 0⟩, ⟨51, 261, 2, 4455843, 6493010, 91953880200, 91171783666, 0⟩, ⟨51, 269, 2, 6493011, 6950000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 51)
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428040, 67131555, 23305630, 12514299825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon true 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_27_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_36 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) := groupStats_277_91_44
private def ivs_g9_3_28 : List AQInterval := [⟨36, 290, 3, 3649405, 5034353, 11280620094, 10278358283, 0⟩, ⟨36, 265, 2, 5034354, 6950000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 36)
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502200, 80590320, 29590290, 15285148200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon true 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_28_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_29_36 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) := groupStats_276_91_44
private def ivs_g9_3_29 : List AQInterval := [⟨36, 294, 3, 3780476, 5142612, 5513244483, 4502318885, 0⟩, ⟨36, 265, 2, 5142613, 6950000, 0, 0, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 36)
private def pSt_g9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500040, 79992000, 29459670, 15119413560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_29 : checkProfileCanon true 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_30_36 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) := groupStats_275_91_44
private def ivs_g9_3_30 : List AQInterval := [⟨36, 297, 3, 3911547, 5131305, 0, 0, 0⟩, ⟨36, 266, 2, 5131306, 6950000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 36)
private def pSt_g9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497880, 79395840, 29329050, 14954873400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_30 : checkProfileCanon true 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_31_5 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_40
private theorem hst_g9_3_31_14 : statsWU 243 70 33 = (270028, 37394033, 12258819, 6190462637) := groupStats_243_70_33
private theorem hst_g9_3_31_36 : statsWU 274 91 44 = (495720, 78801840, 29198430, 14791523400) := groupStats_274_91_44
private def ivs_g9_3_31 : List AQInterval := [⟨36, 293, 3, 4042618, 4442323, 0, 0, 0⟩, ⟨14, 241, 2, 4442324, 6864090, 27328502429, 26826445698, 0⟩, ⟨5, 262, 2, 6864091, 6950000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 14 => (270028, 37394033, 12258819, 6190462637)
  | 36 => (495720, 78801840, 29198430, 14791523400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_31 : checkProfileCanon true 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_14.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_31_14.symm | inr hi => subst hi; exact hst_g9_3_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_32_5 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_40
private theorem hst_g9_3_32_13 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) := groupStats_185_71_33
private theorem hst_g9_3_32_36 : statsWU 273 91 44 = (493560, 78210000, 29067810, 14629359240) := groupStats_273_91_44
private def ivs_g9_3_32 : List AQInterval := [⟨36, 296, 3, 4173689, 4312908, 0, 0, 0⟩, ⟨13, 210, 2, 4312909, 6790027, 0, 0, 0⟩, ⟨5, 261, 2, 6790028, 6950000, 0, 0, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (199563, 21854027, 9096666, 2792017865)
  | 36 => (493560, 78210000, 29067810, 14629359240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_32 : checkProfileCanon true 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_32_13.symm | inr hi => subst hi; exact hst_g9_3_32_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_33_5 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_40
private theorem hst_g9_3_33_13 : statsWU 184 71 33 = (198237, 21608717, 9034259, 2746635515) := groupStats_184_71_33
private def ivs_g9_3_33 : List AQInterval := [⟨13, 211, 2, 4304760, 6640627, 0, 0, 0⟩, ⟨5, 260, 2, 6640628, 6950000, 0, 0, 0⟩]
private def mask_g9_3_33 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 13 => (198237, 21608717, 9034259, 2746635515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_33 : checkProfileCanon true 33 9 3 ivs_g9_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_33) (mask := mask_g9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_33_5.symm | inr hi => subst hi; exact hst_g9_3_33_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_34_20 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) := groupStats_189_74_35
private def ivs_g9_3_34 : List AQInterval := [⟨20, 216, 2, 4435831, 6950000, 0, 0, 0⟩]
private def mask_g9_3_34 (i : Nat) : Bool := (i == 20)
private def pSt_g9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (220320, 24722520, 10471350, 3230361240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_34 : checkProfileCanon true 34 9 3 ivs_g9_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_34) (mask := mask_g9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_34_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_35_20 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) := groupStats_188_74_35
private def ivs_g9_3_35 : List AQInterval := [⟨20, 219, 2, 4566902, 6950000, 0, 0, 0⟩]
private def mask_g9_3_35 (i : Nat) : Bool := (i == 20)
private def pSt_g9_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (218880, 24450360, 10400640, 3178923000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_35 : checkProfileCanon true 35 9 3 ivs_g9_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_35) (mask := mask_g9_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_36_5 : statsWU 248 79 40 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_40
private theorem hst_g9_3_36_20 : statsWU 187 74 35 = (217440, 24179640, 10329930, 3128027640) := groupStats_187_74_35
private def ivs_g9_3_36 : List AQInterval := [⟨20, 219, 2, 4697973, 5391684, 0, 0, 0⟩, ⟨5, 257, 2, 5391685, 6950000, 0, 0, 0⟩]
private def mask_g9_3_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (217440, 24179640, 10329930, 3128027640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_36 : checkProfileCanon true 36 9 3 ivs_g9_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_36) (mask := mask_g9_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_36_5.symm | inr hi => subst hi; exact hst_g9_3_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_37_5 : statsWU 247 79 40 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_40
private theorem hst_g9_3_37_20 : statsWU 186 74 35 = (216000, 23910360, 10259220, 3077672280) := groupStats_186_74_35
private def ivs_g9_3_37 : List AQInterval := [⟨20, 220, 2, 4829044, 5031272, 0, 0, 0⟩, ⟨5, 259, 2, 5031273, 6707568, 47117713733, 46176334693, 0⟩, ⟨5, 260, 2, 6707569, 6950000, 0, 0, 0⟩]
private def mask_g9_3_37 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (216000, 23910360, 10259220, 3077672280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_37 : checkProfileCanon true 37 9 3 ivs_g9_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_37) (mask := mask_g9_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_37_5.symm | inr hi => subst hi; exact hst_g9_3_37_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_38_5 : statsWU 246 79 40 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_40
private theorem hst_g9_3_38_54 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) := groupStats_236_82_40
private def ivs_g9_3_38 : List AQInterval := [⟨54, 254, 2, 4960115, 6843572, 65643930539, 63611042717, 0⟩, ⟨5, 262, 2, 6843573, 6950000, 0, 0, 0⟩]
private def mask_g9_3_38 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g9_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 54 => (345548, 47599237, 18310026, 7713581617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_38 : checkProfileCanon true 38 9 3 ivs_g9_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_38) (mask := mask_g9_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_54.symm)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_38_5.symm | inr hi => subst hi; exact hst_g9_3_38_54.symm)
    (by decide +kernel)

private theorem hst_g9_3_39_5 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_40
private theorem hst_g9_3_39_58 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) := groupStats_235_82_39
private def ivs_g9_3_39 : List AQInterval := [⟨58, 258, 2, 5091186, 6426489, 44961011958, 43645030233, 0⟩, ⟨5, 260, 2, 6426490, 6950000, 0, 0, 0⟩]
private def mask_g9_3_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (343200, 47102440, 18166580, 7602395240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_39 : checkProfileCanon true 39 9 3 ivs_g9_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_39) (mask := mask_g9_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_39_5.symm | inr hi => subst hi; exact hst_g9_3_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_40_5 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_40
private theorem hst_g9_3_40_58 : statsWU 234 82 39 = (341440, 46688840, 18070760, 7505199240) := groupStats_234_82_39
private def ivs_g9_3_40 : List AQInterval := [⟨58, 261, 2, 5222257, 6698940, 30805881544, 30162339488, 0⟩, ⟨5, 261, 2, 6698941, 6950000, 0, 0, 0⟩]
private def mask_g9_3_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (341440, 46688840, 18070760, 7505199240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_40 : checkProfileCanon true 40 9 3 ivs_g9_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_40) (mask := mask_g9_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_40_5.symm | inr hi => subst hi; exact hst_g9_3_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_41_5 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_40
private theorem hst_g9_3_41_58 : statsWU 233 82 39 = (339680, 46277000, 17974940, 7408828680) := groupStats_233_82_39
private def ivs_g9_3_41 : List AQInterval := [⟨58, 264, 2, 5353328, 6918751, 22032619493, 21466133505, 0⟩, ⟨5, 263, 2, 6918752, 6950000, 0, 0, 0⟩]
private def mask_g9_3_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | 58 => (339680, 46277000, 17974940, 7408828680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_41 : checkProfileCanon true 41 9 3 ivs_g9_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_41) (mask := mask_g9_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_41_5.symm | inr hi => subst hi; exact hst_g9_3_41_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_42_5 : statsWU 242 79 40 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_40
private def ivs_g9_3_42 : List AQInterval := [⟨5, 263, 2, 5484399, 6950000, 8371238900, 7924101262, 0⟩]
private def mask_g9_3_42 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_42 : checkProfileCanon true 42 9 3 ivs_g9_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_42) (mask := mask_g9_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_42_5.symm)
    (by decide +kernel)

private theorem hst_g9_3_43_5 : statsWU 241 79 40 = (332100, 46352960, 16987120, 7649770980) := groupStats_241_79_40
private def ivs_g9_3_43 : List AQInterval := [⟨5, 263, 2, 5615470, 6950000, 0, 0, 0⟩]
private def mask_g9_3_43 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332100, 46352960, 16987120, 7649770980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_43 : checkProfileCanon true 43 9 3 ivs_g9_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_43) (mask := mask_g9_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_43_5.symm)
    (by decide +kernel)

private theorem hst_g9_3_44_36 : statsWU 261 91 44 = (467640, 71276400, 27500370, 12774312360) := groupStats_261_91_44
private def ivs_g9_3_44 : List AQInterval := [⟨36, 276, 2, 5746541, 6950000, 60130311467, 59015731530, 0⟩]
private def mask_g9_3_44 (i : Nat) : Bool := (i == 36)
private def pSt_g9_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (467640, 71276400, 27500370, 12774312360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_44 : checkProfileCanon true 44 9 3 ivs_g9_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_44) (mask := mask_g9_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_44_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_45_0 : statsWU 146 62 29 = (118320, 10384025, 4687550, 1054053125) := groupStats_146_62_29
private def ivs_g9_3_45 : List AQInterval := [⟨0, 165, 1, 5877612, 6950000, 22309405726, 22195743470, 0⟩]
private def mask_g9_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118320, 10384025, 4687550, 1054053125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_45 : checkProfileCanon true 45 9 3 ivs_g9_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_45) (mask := mask_g9_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_46_0 : statsWU 145 62 29 = (117300, 10235105, 4645635, 1032310805) := groupStats_145_62_29
private def ivs_g9_3_46 : List AQInterval := [⟨0, 163, 1, 6008683, 6950000, 17912810855, 17842637123, 0⟩]
private def mask_g9_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117300, 10235105, 4645635, 1032310805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_46 : checkProfileCanon true 46 9 3 ivs_g9_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_46) (mask := mask_g9_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_46_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_47_0 : statsWU 144 62 29 = (116280, 10087205, 4603720, 1010865305) := groupStats_144_62_29
private def ivs_g9_3_47 : List AQInterval := [⟨0, 163, 1, 6139754, 6950000, 5742171017, 5696973060, 0⟩]
private def mask_g9_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116280, 10087205, 4603720, 1010865305)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_47 : checkProfileCanon true 47 9 3 ivs_g9_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_47) (mask := mask_g9_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_48_0 : statsWU 143 62 29 = (115260, 9940325, 4561805, 989714585) := groupStats_143_62_29
private def ivs_g9_3_48 : List AQInterval := [⟨0, 162, 1, 6270825, 6950000, 4268231340, 4281706888, 0⟩]
private def mask_g9_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115260, 9940325, 4561805, 989714585)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_48 : checkProfileCanon true 48 9 3 ivs_g9_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_48) (mask := mask_g9_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_49_0 : statsWU 142 62 29 = (114240, 9794465, 4519890, 968856605) := groupStats_142_62_29
private def ivs_g9_3_49 : List AQInterval := [⟨0, 162, 1, 6401896, 6950000, 0, 0, 0⟩]
private def mask_g9_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114240, 9794465, 4519890, 968856605)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_49 : checkProfileCanon true 49 9 3 ivs_g9_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_49) (mask := mask_g9_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_50_0 : statsWU 141 62 29 = (113220, 9649625, 4477975, 948289325) := groupStats_141_62_29
private def ivs_g9_3_50 : List AQInterval := [⟨0, 162, 1, 6532967, 6950000, 0, 0, 0⟩]
private def mask_g9_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113220, 9649625, 4477975, 948289325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_50 : checkProfileCanon true 50 9 3 ivs_g9_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_50) (mask := mask_g9_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, hpr_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, hpr_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, hpr_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, hpr_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, hpr_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, hpr_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, hpr_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, hpr_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, hpr_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, hpr_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, hpr_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, hpr_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, hpr_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, hpr_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, hpr_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, hpr_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, hpr_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, hpr_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, hpr_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, hpr_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, hpr_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, hpr_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, hpr_g9_3_28⟩
  | 29 => exact ⟨ivs_g9_3_29, hpr_g9_3_29⟩
  | 30 => exact ⟨ivs_g9_3_30, hpr_g9_3_30⟩
  | 31 => exact ⟨ivs_g9_3_31, hpr_g9_3_31⟩
  | 32 => exact ⟨ivs_g9_3_32, hpr_g9_3_32⟩
  | 33 => exact ⟨ivs_g9_3_33, hpr_g9_3_33⟩
  | 34 => exact ⟨ivs_g9_3_34, hpr_g9_3_34⟩
  | 35 => exact ⟨ivs_g9_3_35, hpr_g9_3_35⟩
  | 36 => exact ⟨ivs_g9_3_36, hpr_g9_3_36⟩
  | 37 => exact ⟨ivs_g9_3_37, hpr_g9_3_37⟩
  | 38 => exact ⟨ivs_g9_3_38, hpr_g9_3_38⟩
  | 39 => exact ⟨ivs_g9_3_39, hpr_g9_3_39⟩
  | 40 => exact ⟨ivs_g9_3_40, hpr_g9_3_40⟩
  | 41 => exact ⟨ivs_g9_3_41, hpr_g9_3_41⟩
  | 42 => exact ⟨ivs_g9_3_42, hpr_g9_3_42⟩
  | 43 => exact ⟨ivs_g9_3_43, hpr_g9_3_43⟩
  | 44 => exact ⟨ivs_g9_3_44, hpr_g9_3_44⟩
  | 45 => exact ⟨ivs_g9_3_45, hpr_g9_3_45⟩
  | 46 => exact ⟨ivs_g9_3_46, hpr_g9_3_46⟩
  | 47 => exact ⟨ivs_g9_3_47, hpr_g9_3_47⟩
  | 48 => exact ⟨ivs_g9_3_48, hpr_g9_3_48⟩
  | 49 => exact ⟨ivs_g9_3_49, hpr_g9_3_49⟩
  | 50 => exact ⟨ivs_g9_3_50, hpr_g9_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
