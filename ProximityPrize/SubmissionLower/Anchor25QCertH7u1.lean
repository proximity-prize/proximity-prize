import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup35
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

private abbrev pB_g7_1_0 := baseRank_93_46
private abbrev pT_g7_1_0 := tailRank_93_46
private theorem hpT_g7_1_0 : buildWUTables 93 46 = (pB_g7_1_0, pT_g7_1_0) := rank_eq_93_46
private abbrev pB_g7_1_1 := baseRank_64_30
private abbrev pT_g7_1_1 := tailRank_64_30
private theorem hpT_g7_1_1 : buildWUTables 64 30 = (pB_g7_1_1, pT_g7_1_1) := rank_eq_64_30
private abbrev pB_g7_1_2 := baseRank_86_42
private abbrev pT_g7_1_2 := tailRank_86_42
private theorem hpT_g7_1_2 : buildWUTables 86 42 = (pB_g7_1_2, pT_g7_1_2) := rank_eq_86_42
private abbrev pB_g7_1_9 := baseRank_64_31
private abbrev pT_g7_1_9 := tailRank_64_31
private theorem hpT_g7_1_9 : buildWUTables 64 31 = (pB_g7_1_9, pT_g7_1_9) := rank_eq_64_31
private abbrev pB_g7_1_11 := baseRank_81_42
private abbrev pT_g7_1_11 := tailRank_81_42
private theorem hpT_g7_1_11 : buildWUTables 81 42 = (pB_g7_1_11, pT_g7_1_11) := rank_eq_81_42
private abbrev pB_g7_1_16 := baseRank_77_37
private abbrev pT_g7_1_16 := tailRank_77_37
private theorem hpT_g7_1_16 : buildWUTables 77 37 = (pB_g7_1_16, pT_g7_1_16) := rank_eq_77_37
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_1_0, pT_g7_1_0)
  | 1 => (pB_g7_1_1, pT_g7_1_1)
  | 2 => (pB_g7_1_2, pT_g7_1_2)
  | 9 => (pB_g7_1_9, pT_g7_1_9)
  | 11 => (pB_g7_1_11, pT_g7_1_11)
  | 16 => (pB_g7_1_16, pT_g7_1_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_2 : statsWU 294 86 42 = (487620, 81851790, 27245832, 16398538050) := groupStats_294_86_42
private def ivs_g7_1_6 : List AQInterval := [⟨2, 252, 6, 773131, 1240317, 0, 0, 0⟩, ⟨2, 254, 5, 1240318, 2132113, 20990143155, 20250371370, 0⟩, ⟨2, 257, 5, 2132114, 2254859, 0, 0, 0⟩, ⟨2, 230, 2, 2254860, 6560000, 0, 0, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487620, 81851790, 27245832, 16398538050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon true 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_6_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_2 : statsWU 293 86 42 = (485685, 81282900, 27135236, 16231284390) := groupStats_293_86_42
private def ivs_g7_1_7 : List AQInterval := [⟨2, 256, 6, 904202, 1116226, 0, 0, 0⟩, ⟨2, 252, 5, 1116227, 1902648, 107050854104, 106265052154, 0⟩, ⟨2, 253, 5, 1902649, 2079312, 0, 0, 0⟩, ⟨2, 245, 3, 2079313, 3531977, 263576532978, 263120225148, 0⟩, ⟨2, 245, 3, 3531978, 4064488, 0, 0, 0⟩, ⟨2, 284, 3, 4064489, 6560000, 0, 0, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (485685, 81282900, 27135236, 16231284390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon true 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_7_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_2 : statsWU 292 86 42 = (483750, 80715945, 27024640, 16065166575) := groupStats_292_86_42
private def ivs_g7_1_8 : List AQInterval := [⟨2, 261, 6, 1035273, 1118336, 0, 0, 0⟩, ⟨2, 255, 5, 1118337, 1931811, 111534021049, 110734540067, 0⟩, ⟨2, 256, 5, 1931812, 2149360, 0, 0, 0⟩, ⟨2, 263, 4, 2149361, 3340160, 0, 0, 0⟩, ⟨2, 286, 3, 3340161, 6560000, 0, 0, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483750, 80715945, 27024640, 16065166575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon true 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_2 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) := groupStats_291_86_42
private def ivs_g7_1_9 : List AQInterval := [⟨2, 259, 5, 1166344, 1912287, 117201177380, 116383656718, 0⟩, ⟨2, 260, 5, 1912288, 2247149, 0, 0, 0⟩, ⟨2, 267, 4, 2247150, 3486921, 0, 0, 0⟩, ⟨2, 288, 3, 3486922, 6560000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481815, 80150925, 26914044, 15900180735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon true 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_2 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) := groupStats_290_86_42
private def ivs_g7_1_10 : List AQInterval := [⟨2, 264, 5, 1297415, 2266891, 35646032041, 34860329738, 0⟩, ⟨2, 265, 5, 2266892, 2364974, 0, 0, 0⟩, ⟨2, 250, 3, 2364975, 3698050, 245259719514, 244800338904, 0⟩, ⟨2, 250, 3, 3698051, 4119205, 0, 0, 0⟩, ⟨2, 289, 3, 4119206, 6560000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479880, 79587840, 26803448, 15736323000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon true 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_10_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_2 : statsWU 289 86 42 = (477945, 79026690, 26692852, 15573589500) := groupStats_289_86_42
private def ivs_g7_1_11 : List AQInterval := [⟨2, 268, 5, 1428486, 2402569, 0, 0, 0⟩, ⟨2, 270, 5, 2402570, 2459725, 0, 0, 0⟩, ⟨2, 253, 3, 2459726, 3883664, 220491719514, 220035411684, 0⟩, ⟨2, 253, 3, 3883665, 4253273, 0, 0, 0⟩, ⟨2, 291, 3, 4253274, 6560000, 0, 0, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477945, 79026690, 26692852, 15573589500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon true 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_11_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_2 : statsWU 288 86 42 = (476010, 78467475, 26582256, 15411976365) := groupStats_288_86_42
private def ivs_g7_1_12 : List AQInterval := [⟨2, 275, 5, 1559557, 2468488, 0, 0, 0⟩, ⟨2, 276, 4, 2468489, 3771660, 0, 0, 0⟩, ⟨2, 277, 4, 3771661, 3810494, 0, 0, 0⟩, ⟨2, 292, 3, 3810495, 6560000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476010, 78467475, 26582256, 15411976365)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon true 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_12_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_2 : statsWU 287 86 42 = (474075, 77910195, 26471660, 15251479725) := groupStats_287_86_42
private def ivs_g7_1_13 : List AQInterval := [⟨2, 271, 5, 1690628, 2028457, 497210085, 0, 0⟩, ⟨2, 259, 4, 2028458, 2808630, 126155301103, 125544587666, 0⟩, ⟨2, 261, 4, 2808631, 3079331, 0, 0, 0⟩, ⟨2, 245, 2, 3079332, 5568642, 404095272945, 403756498950, 0⟩, ⟨2, 242, 2, 5568643, 6560000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474075, 77910195, 26471660, 15251479725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon true 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_0 : statsWU 291 93 46 = (553848, 93037816, 33398200, 18514343024) := groupStats_291_93_46
private def ivs_g7_1_14 : List AQInterval := [⟨0, 281, 5, 1821699, 2651800, 0, 0, 0⟩, ⟨0, 283, 5, 2651801, 2705113, 0, 0, 0⟩, ⟨0, 285, 4, 2705114, 3993336, 27867043454, 27166237219, 0⟩, ⟨0, 285, 4, 3993337, 4027682, 0, 0, 0⟩, ⟨0, 296, 3, 4027683, 6560000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553848, 93037816, 33398200, 18514343024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon true 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_11 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g7_1_15 : List AQInterval := [⟨11, 253, 4, 1952770, 2181086, 52102644921, 51554335914, 0⟩, ⟨11, 256, 4, 2181087, 3164145, 0, 0, 0⟩, ⟨11, 256, 3, 3164146, 4897412, 0, 0, 0⟩, ⟨11, 291, 3, 4897413, 6560000, 0, 0, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon true 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_11 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g7_1_16 : List AQInterval := [⟨11, 257, 4, 2083841, 2860868, 34882644921, 34337754084, 0⟩, ⟨11, 260, 4, 2860869, 3259970, 0, 0, 0⟩, ⟨11, 234, 2, 3259971, 5486184, 173441386728, 173163489507, 0⟩, ⟨11, 231, 2, 5486185, 6294296, 0, 0, 0⟩, ⟨11, 234, 2, 6294297, 6560000, 0, 0, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon true 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_11 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g7_1_17 : List AQInterval := [⟨11, 263, 4, 2214912, 3293244, 0, 0, 0⟩, ⟨11, 264, 4, 3293245, 3327370, 0, 0, 0⟩, ⟨11, 233, 2, 3327371, 5433182, 156401398872, 156131705259, 0⟩, ⟨11, 233, 2, 5433183, 6396835, 0, 0, 0⟩, ⟨11, 235, 2, 6396836, 6560000, 0, 0, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon true 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_11 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g7_1_18 : List AQInterval := [⟨11, 265, 4, 2345983, 3210294, 442644921, 0, 0⟩, ⟨11, 261, 3, 3210295, 4915981, 39239034636, 38847995988, 0⟩, ⟨11, 261, 3, 4915982, 5072875, 0, 0, 0⟩, ⟨11, 295, 3, 5072876, 6560000, 0, 0, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon true 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_2 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) := groupStats_281_86_42
private def ivs_g7_1_19 : List AQInterval := [⟨2, 278, 4, 2477054, 3244240, 88648003682, 88003267345, 0⟩, ⟨2, 278, 4, 3244241, 3581318, 0, 0, 0⟩, ⟨2, 276, 3, 3581319, 5171890, 88123685889, 87670450839, 0⟩, ⟨2, 276, 3, 5171891, 5340556, 0, 0, 0⟩, ⟨2, 301, 3, 5340557, 6560000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462465, 74607150, 25808084, 14311729560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon true 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_19_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_2 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private def ivs_g7_1_20 : List AQInterval := [⟨2, 282, 4, 2608125, 3440868, 57688003682, 57047108320, 0⟩, ⟨2, 283, 4, 3440869, 3716483, 0, 0, 0⟩, ⟨2, 282, 3, 3716484, 5484909, 73304465778, 72845085168, 0⟩, ⟨2, 280, 3, 5484910, 5532775, 0, 0, 0⟩, ⟨2, 302, 3, 5532776, 6560000, 0, 0, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon true 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_20_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_2 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private def ivs_g7_1_21 : List AQInterval := [⟨2, 285, 4, 2739196, 3715645, 0, 0, 0⟩, ⟨2, 287, 4, 3715646, 3783346, 0, 0, 0⟩, ⟨2, 281, 3, 3783347, 5556009, 0, 0, 0⟩, ⟨2, 282, 3, 5556010, 5609162, 0, 0, 0⟩, ⟨2, 302, 3, 5609163, 6560000, 0, 0, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon true 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_21_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_2 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) := groupStats_278_86_42
private def ivs_g7_1_22 : List AQInterval := [⟨2, 288, 4, 2870267, 3661312, 0, 0, 0⟩, ⟨2, 279, 3, 3661313, 5284450, 63355685889, 62905523619, 0⟩, ⟨2, 280, 3, 5284451, 5468337, 0, 0, 0⟩, ⟨2, 303, 3, 5468338, 6560000, 0, 0, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456660, 72981750, 25476296, 13856613690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon true 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_22_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_0 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) := groupStats_282_93_46
private def ivs_g7_1_23 : List AQInterval := [⟨0, 297, 4, 3001338, 4113060, 0, 0, 0⟩, ⟨0, 298, 4, 4113061, 4145969, 0, 0, 0⟩, ⟨0, 258, 2, 4145970, 6185902, 353717573169, 353345438073, 0⟩, ⟨0, 258, 2, 6185903, 6560000, 0, 0, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533544, 87210568, 32142736, 16841787488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon true 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_0 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private def ivs_g7_1_24 : List AQInterval := [⟨0, 302, 4, 3132409, 4157092, 0, 0, 0⟩, ⟨0, 293, 3, 4157093, 6030977, 0, 0, 0⟩, ⟨0, 294, 3, 6030978, 6083327, 0, 0, 0⟩, ⟨0, 304, 3, 6083328, 6560000, 0, 0, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon true 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_0 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) := groupStats_280_93_46
private def ivs_g7_1_25 : List AQInterval := [⟨0, 298, 4, 3263480, 3613511, 0, 0, 0⟩, ⟨0, 277, 3, 3613512, 4764903, 172331509470, 171797789022, 0⟩, ⟨0, 279, 3, 4764904, 5195558, 0, 0, 0⟩, ⟨0, 305, 3, 5195559, 6560000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529032, 85940440, 31863744, 16484245328)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon true 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_0 : statsWU 279 93 46 = (526776, 85308760, 31724248, 16307374928) := groupStats_279_93_46
private theorem hst_g7_1_26_11 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private theorem hst_g7_1_26_16 : statsWU 241 77 37 = (317053, 44105422, 15806765, 7270787152) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 77 37 = (59983, 3231292, 2661710, 188594342)) (by decide +kernel : tailPlate 77 37 = (1558, 79667)) (by decide +kernel)
private def ivs_g7_1_26 : List AQInterval := [⟨0, 302, 4, 3394551, 3483817, 0, 0, 0⟩, ⟨16, 254, 3, 3483818, 5296622, 41842353609, 41501145210, 0⟩, ⟨11, 243, 2, 5296623, 6560000, 0, 0, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 16))))
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526776, 85308760, 31724248, 16307374928)
  | 11 => (376257, 55909322, 19761098, 9858488458)
  | 16 => (317053, 44105422, 15806765, 7270787152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon true 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_11.symm | inr hi => subst hi; exact hpT_g7_1_16.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_26_11.symm | inr hi => subst hi; exact hst_g7_1_26_16.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_16 : statsWU 240 77 37 = (315495, 43729944, 15727098, 7180296954) := groupStats_240_77_37
private def ivs_g7_1_27 : List AQInterval := [⟨16, 255, 3, 3525622, 5201829, 43624748215, 43281177269, 0⟩, ⟨16, 254, 3, 5201830, 5456399, 0, 0, 0⟩, ⟨16, 233, 2, 5456400, 6560000, 17106721587, 16914669264, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 16)
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (315495, 43729944, 15727098, 7180296954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon true 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_16.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_27_16.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_11 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private def ivs_g7_1_28 : List AQInterval := [⟨11, 268, 3, 3656693, 4788907, 31523010550, 31123941386, 0⟩, ⟨11, 270, 3, 4788908, 5110232, 0, 0, 0⟩, ⟨11, 243, 2, 5110233, 6560000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon true 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_29_11 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_42
private def ivs_g7_1_29 : List AQInterval := [⟨11, 273, 3, 3787764, 5040001, 20860998575, 20459291743, 0⟩, ⟨11, 273, 3, 5040002, 5199029, 0, 0, 0⟩, ⟨11, 244, 2, 5199030, 6560000, 0, 0, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_29 : checkProfileCanon true 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_30_11 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_42
private def ivs_g7_1_30 : List AQInterval := [⟨11, 274, 3, 3918835, 5173844, 0, 0, 0⟩, ⟨11, 276, 3, 5173845, 5267634, 0, 0, 0⟩, ⟨11, 244, 2, 5267635, 6560000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon true 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_2 : statsWU 269 86 42 = (439245, 68210040, 24480932, 12549049050) := groupStats_269_86_42
private def ivs_g7_1_31 : List AQInterval := [⟨2, 284, 3, 4049906, 5066735, 78680452414, 78215099336, 0⟩, ⟨2, 286, 3, 5066736, 5431300, 0, 0, 0⟩, ⟨2, 257, 2, 5431301, 6560000, 0, 0, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439245, 68210040, 24480932, 12549049050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_31 : checkProfileCanon true 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_32_2 : statsWU 268 86 42 = (437310, 67689525, 24370336, 12409030515) := groupStats_268_86_42
private def ivs_g7_1_32 : List AQInterval := [⟨2, 290, 3, 4180977, 5370339, 63080432453, 62609090233, 0⟩, ⟨2, 290, 3, 5370340, 5595999, 0, 0, 0⟩, ⟨2, 257, 2, 5596000, 6560000, 0, 0, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437310, 67689525, 24370336, 12409030515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_32 : checkProfileCanon true 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_33_2 : statsWU 267 86 42 = (435375, 67170945, 24259740, 12270051075) := groupStats_267_86_42
private def ivs_g7_1_33 : List AQInterval := [⟨2, 294, 3, 4312048, 5583259, 41326825826, 40855551493, 0⟩, ⟨2, 293, 3, 5583260, 5693732, 0, 0, 0⟩, ⟨2, 260, 2, 5693733, 6560000, 116245722312, 115962258357, 0⟩]
private def mask_g7_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435375, 67170945, 24259740, 12270051075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_33 : checkProfileCanon true 33 7 1 ivs_g7_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_33) (mask := mask_g7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_34_2 : statsWU 266 86 42 = (433440, 66654300, 24149144, 12132106860) := groupStats_266_86_42
private def ivs_g7_1_34 : List AQInterval := [⟨2, 296, 3, 4443119, 5776072, 0, 0, 0⟩, ⟨2, 297, 3, 5776073, 5822589, 0, 0, 0⟩, ⟨2, 261, 2, 5822590, 6560000, 93455326800, 93176472015, 0⟩]
private def mask_g7_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433440, 66654300, 24149144, 12132106860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_34 : checkProfileCanon true 34 7 1 ivs_g7_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_34) (mask := mask_g7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_35_2 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) := groupStats_265_86_42
private def ivs_g7_1_35 : List AQInterval := [⟨2, 300, 3, 4574190, 5883277, 0, 0, 0⟩, ⟨2, 301, 3, 5883278, 5925502, 0, 0, 0⟩, ⟨2, 262, 2, 5925503, 6560000, 70664931288, 70390685673, 0⟩]
private def mask_g7_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_35 : checkProfileCanon true 35 7 1 ivs_g7_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_35) (mask := mask_g7_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_36_2 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) := groupStats_264_86_42
private def ivs_g7_1_36 : List AQInterval := [⟨2, 303, 3, 4705261, 5905150, 0, 0, 0⟩, ⟨2, 263, 2, 5905151, 6560000, 101884117824, 101600653869, 0⟩]
private def mask_g7_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_36 : checkProfileCanon true 36 7 1 ivs_g7_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_36) (mask := mask_g7_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_37_2 : statsWU 263 86 42 = (427635, 65115975, 23817356, 11724446865) := groupStats_263_86_42
private def ivs_g7_1_37 : List AQInterval := [⟨2, 300, 3, 4836332, 5571042, 0, 0, 0⟩, ⟨2, 261, 2, 5571043, 6560000, 0, 0, 0⟩]
private def mask_g7_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427635, 65115975, 23817356, 11724446865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_37 : checkProfileCanon true 37 7 1 ivs_g7_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_37) (mask := mask_g7_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_38_1 : statsWU 172 64 30 = (152985, 15505735, 6293465, 1838880785) := groupStats_172_64_30
private def ivs_g7_1_38 : List AQInterval := [⟨1, 213, 2, 4967403, 5829298, 0, 0, 0⟩, ⟨1, 171, 1, 5829299, 6560000, 82793464208, 82729283203, 0⟩]
private def mask_g7_1_38 (i : Nat) : Bool := (i == 1)
private def pSt_g7_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (152985, 15505735, 6293465, 1838880785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_38 : checkProfileCanon true 38 7 1 ivs_g7_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_38) (mask := mask_g7_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_1.symm)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_38_1.symm)
    (by decide +kernel)

private theorem hst_g7_1_39_0 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) := groupStats_266_93_46
private def ivs_g7_1_39 : List AQInterval := [⟨0, 318, 3, 5098474, 6379239, 0, 0, 0⟩, ⟨0, 272, 2, 6379240, 6560000, 74879214624, 74558130552, 0⟩]
private def mask_g7_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497448, 77302216, 29910800, 14121177824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_39 : checkProfileCanon true 39 7 1 ivs_g7_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_39) (mask := mask_g7_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_40_0 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) := groupStats_265_93_46
private def ivs_g7_1_40 : List AQInterval := [⟨0, 311, 3, 5229545, 6021167, 0, 0, 0⟩, ⟨0, 268, 2, 6021168, 6560000, 118194414624, 117867956760, 0⟩]
private def mask_g7_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495192, 76702120, 29771304, 13961552288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_40 : checkProfileCanon true 40 7 1 ivs_g7_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_40) (mask := mask_g7_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_41_0 : statsWU 264 93 46 = (492936, 76104280, 29631808, 13803124688) := groupStats_264_93_46
private def ivs_g7_1_41 : List AQInterval := [⟨0, 313, 3, 5360616, 5654375, 0, 0, 0⟩, ⟨0, 266, 2, 5654376, 6560000, 108056824992, 107735740920, 0⟩]
private def mask_g7_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492936, 76104280, 29631808, 13803124688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_41 : checkProfileCanon true 41 7 1 ivs_g7_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_41) (mask := mask_g7_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_41_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_42_0 : statsWU 263 93 46 = (490680, 75508696, 29492312, 13645890512) := groupStats_263_93_46
private theorem hst_g7_1_42_11 : statsWU 242 81 42 = (348705, 49007546, 18277882, 8129008090) := groupStats_242_81_42
private def ivs_g7_1_42 : List AQInterval := [⟨0, 317, 3, 5491687, 5569689, 0, 0, 0⟩, ⟨11, 255, 2, 5569690, 6560000, 42749398872, 42502265181, 0⟩]
private def mask_g7_1_42 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490680, 75508696, 29492312, 13645890512)
  | 11 => (348705, 49007546, 18277882, 8129008090)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_42 : checkProfileCanon true 42 7 1 ivs_g7_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_42) (mask := mask_g7_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_42_0.symm | inr hi => subst hi; exact hst_g7_1_42_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_43_9 : statsWU 148 64 31 = (127296, 11357904, 5210736, 1170079536) := groupStats_148_64_31
private def ivs_g7_1_43 : List AQInterval := [⟨9, 158, 1, 5622758, 6560000, 55273479247, 55218682925, 0⟩]
private def mask_g7_1_43 (i : Nat) : Bool := (i == 9)
private def pSt_g7_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (127296, 11357904, 5210736, 1170079536)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_43 : checkProfileCanon true 43 7 1 ivs_g7_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_43) (mask := mask_g7_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_9.symm)
    (by intro i hi; unfold mask_g7_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_43_9.symm)
    (by decide +kernel)

private theorem hst_g7_1_44_11 : statsWU 240 81 42 = (345261, 48175820, 18092480, 7928145400) := groupStats_240_81_42
private def ivs_g7_1_44 : List AQInterval := [⟨11, 259, 2, 5753829, 6560000, 36869390776, 36620210153, 0⟩]
private def mask_g7_1_44 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345261, 48175820, 18092480, 7928145400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_44 : checkProfileCanon true 44 7 1 ivs_g7_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_44) (mask := mask_g7_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_44_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_45_0 : statsWU 260 93 46 = (483912, 73735480, 29073824, 13181303408) := groupStats_260_93_46
private def ivs_g7_1_45 : List AQInterval := [⟨0, 271, 2, 5884900, 6560000, 164930388705, 164587842813, 0⟩]
private def mask_g7_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (483912, 73735480, 29073824, 13181303408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_45 : checkProfileCanon true 45 7 1 ivs_g7_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_45) (mask := mask_g7_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_46_0 : statsWU 259 93 46 = (481656, 73148920, 28934328, 13028797808) := groupStats_259_93_46
private def ivs_g7_1_46 : List AQInterval := [⟨0, 271, 2, 6015971, 6560000, 133288799072, 132954294415, 0⟩]
private def mask_g7_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (481656, 73148920, 28934328, 13028797808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_46 : checkProfileCanon true 46 7 1 ivs_g7_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_46) (mask := mask_g7_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_46_0.symm)
    (by decide +kernel)

theorem groupHi_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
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
  | _ + 47 => omega

end Koala7000.Anchor25QCert
