import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup40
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

private abbrev pB_g12_4_0 := baseRank_59_28
private abbrev pT_g12_4_0 := tailRank_59_28
private theorem hpT_g12_4_0 : buildWUTables 59 28 = (pB_g12_4_0, pT_g12_4_0) := rank_eq_59_28
private abbrev pB_g12_4_5 := baseRank_76_39
private abbrev pT_g12_4_5 := tailRank_76_39
private theorem hpT_g12_4_5 : buildWUTables 76 39 = (pB_g12_4_5, pT_g12_4_5) := rank_eq_76_39
private abbrev pB_g12_4_14 := baseRank_67_32
private abbrev pT_g12_4_14 := tailRank_67_32
private theorem hpT_g12_4_14 : buildWUTables 67 32 = (pB_g12_4_14, pT_g12_4_14) := rank_eq_67_32
private abbrev pB_g12_4_36 := baseRank_88_43
private abbrev pT_g12_4_36 := tailRank_88_43
private theorem hpT_g12_4_36 : buildWUTables 88 43 = (pB_g12_4_36, pT_g12_4_36) := rank_eq_88_43
private abbrev pB_g12_4_51 := baseRank_81_39
private abbrev pT_g12_4_51 := tailRank_81_39
private theorem hpT_g12_4_51 : buildWUTables 81 39 = (pB_g12_4_51, pT_g12_4_51) := rank_eq_81_39
private abbrev pB_g12_4_55 := baseRank_59_27
private abbrev pT_g12_4_55 := tailRank_59_27
private theorem hpT_g12_4_55 : buildWUTables 59 27 = (pB_g12_4_55, pT_g12_4_55) := rank_eq_59_27
private def pTbl_g12_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_4_0, pT_g12_4_0)
  | 5 => (pB_g12_4_5, pT_g12_4_5)
  | 14 => (pB_g12_4_14, pT_g12_4_14)
  | 36 => (pB_g12_4_36, pT_g12_4_36)
  | 51 => (pB_g12_4_51, pT_g12_4_51)
  | 55 => (pB_g12_4_55, pT_g12_4_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_4_8_51 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) := groupStats_292_81_39
private def ivs_g12_4_8 : List AQInterval := [⟨51, 251, 3, 1017695, 2941596, 22063906710, 21136115985, 0⟩, ⟨51, 217, 1, 2941597, 6950000, 299379470103, 299147454108, 0⟩]
private def mask_g12_4_8 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434300, 71955340, 22872280, 14291290800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_8 : checkProfileCanon true 8 12 4 ivs_g12_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_8) (mask := mask_g12_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_9_51 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) := groupStats_291_81_39
private def ivs_g12_4_9 : List AQInterval := [⟨51, 254, 3, 1148766, 3062637, 11489947718, 10548705401, 0⟩, ⟨51, 218, 1, 3062638, 6950000, 302419511572, 302177747847, 0⟩]
private def mask_g12_4_9 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432580, 71453100, 22779740, 14144636720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_9 : checkProfileCanon true 9 12 4 ivs_g12_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_9) (mask := mask_g12_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_10_51 : statsWU 290 81 39 = (430860, 70952580, 22687200, 13998985400) := groupStats_290_81_39
private def ivs_g12_4_10 : List AQInterval := [⟨51, 257, 3, 1279837, 3157921, 2884749821, 2050957050, 0⟩, ⟨51, 219, 1, 3157922, 6950000, 317306605711, 317031624468, 0⟩]
private def mask_g12_4_10 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430860, 70952580, 22687200, 13998985400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_10 : checkProfileCanon true 10 12 4 ivs_g12_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_10) (mask := mask_g12_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_10_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_11_51 : statsWU 289 81 39 = (429140, 70453780, 22594660, 13854333400) := groupStats_289_81_39
private def ivs_g12_4_11 : List AQInterval := [⟨51, 260, 3, 1410908, 3164328, 0, 0, 0⟩, ⟨51, 255, 2, 3164329, 5945744, 71434894108, 70831061365, 0⟩, ⟨51, 263, 2, 5945745, 6950000, 0, 0, 0⟩]
private def mask_g12_4_11 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429140, 70453780, 22594660, 13854333400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_11 : checkProfileCanon true 11 12 4 ivs_g12_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_11) (mask := mask_g12_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_11_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_12_51 : statsWU 288 81 39 = (427420, 69956700, 22502120, 13710677280) := groupStats_288_81_39
private def ivs_g12_4_12 : List AQInterval := [⟨51, 259, 3, 1541979, 3004667, 0, 0, 0⟩, ⟨51, 251, 2, 3004668, 5467634, 93467422024, 92696360302, 0⟩, ⟨51, 264, 2, 5467635, 6950000, 0, 0, 0⟩]
private def mask_g12_4_12 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (427420, 69956700, 22502120, 13710677280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_12 : checkProfileCanon true 12 12 4 ivs_g12_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_12) (mask := mask_g12_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_12_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_13_51 : statsWU 287 81 39 = (425700, 69461340, 22409580, 13568013600) := groupStats_287_81_39
private def ivs_g12_4_13 : List AQInterval := [⟨51, 254, 3, 1673050, 2750845, 0, 0, 0⟩, ⟨51, 242, 2, 2750846, 4507613, 119035468028, 117735458490, 0⟩, ⟨51, 265, 2, 4507614, 6950000, 0, 0, 0⟩]
private def mask_g12_4_13 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (425700, 69461340, 22409580, 13568013600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_13 : checkProfileCanon true 13 12 4 ivs_g12_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_13) (mask := mask_g12_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_14_36 : statsWU 291 88 43 = (501952, 83735410, 28675636, 16625805438) := groupStats_291_88_43
private def ivs_g12_4_14 : List AQInterval := [⟨36, 265, 3, 1804121, 3397681, 21920137125, 20765880286, 0⟩, ⟨36, 258, 2, 3397682, 5914466, 103675373007, 102889483785, 0⟩, ⟨36, 267, 2, 5914467, 6950000, 0, 0, 0⟩]
private def mask_g12_4_14 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501952, 83735410, 28675636, 16625805438)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_14 : checkProfileCanon true 14 12 4 ivs_g12_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_14) (mask := mask_g12_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_14_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_15_36 : statsWU 290 88 43 = (499928, 83146426, 28557254, 16454411094) := groupStats_290_88_43
private def ivs_g12_4_15 : List AQInterval := [⟨36, 267, 3, 1935192, 3528722, 1847334274, 858870659, 0⟩, ⟨36, 260, 2, 3528723, 6079575, 93050421145, 92169722002, 0⟩, ⟨36, 268, 2, 6079576, 6950000, 0, 0, 0⟩]
private def mask_g12_4_15 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499928, 83146426, 28557254, 16454411094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_15 : checkProfileCanon true 15 12 4 ivs_g12_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_15) (mask := mask_g12_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_15_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_16_36 : statsWU 289 88 43 = (497904, 82559466, 28438872, 16284192694) := groupStats_289_88_43
private def ivs_g12_4_16 : List AQInterval := [⟨36, 271, 3, 2066263, 3534827, 0, 0, 0⟩, ⟨36, 259, 2, 3534828, 5959911, 92419641321, 91488571428, 0⟩, ⟨36, 267, 2, 5959912, 6950000, 0, 0, 0⟩]
private def mask_g12_4_16 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497904, 82559466, 28438872, 16284192694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_16 : checkProfileCanon true 16 12 4 ivs_g12_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_16) (mask := mask_g12_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_16_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_17_14 : statsWU 257 67 32 = (266706, 38621088, 11622622, 6739209774) := groupStats_257_67_32
private def ivs_g12_4_17 : List AQInterval := [⟨14, 226, 2, 2197334, 4664606, 62840581363, 61513751946, 0⟩, ⟨14, 248, 2, 4664607, 6950000, 0, 0, 0⟩]
private def mask_g12_4_17 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (266706, 38621088, 11622622, 6739209774)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_17 : checkProfileCanon true 17 12 4 ivs_g12_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_17) (mask := mask_g12_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_17_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_18_14 : statsWU 256 67 32 = (265518, 38315772, 11569800, 6660743562) := groupStats_256_67_32
private def ivs_g12_4_18 : List AQInterval := [⟨14, 229, 2, 2328405, 5090031, 45912250715, 45047172559, 0⟩, ⟨14, 250, 2, 5090032, 6950000, 0, 0, 0⟩]
private def mask_g12_4_18 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265518, 38315772, 11569800, 6660743562)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_18 : checkProfileCanon true 18 12 4 ivs_g12_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_18) (mask := mask_g12_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_18_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_19_14 : statsWU 255 67 32 = (264330, 38011644, 11516978, 6582886794) := groupStats_255_67_32
private def ivs_g12_4_19 : List AQInterval := [⟨14, 232, 2, 2459476, 5327743, 37597751163, 37062992631, 0⟩, ⟨14, 251, 2, 5327744, 6950000, 0, 0, 0⟩]
private def mask_g12_4_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264330, 38011644, 11516978, 6582886794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_19 : checkProfileCanon true 19 12 4 ivs_g12_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_19) (mask := mask_g12_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_20_14 : statsWU 254 67 32 = (263142, 37708704, 11464156, 6505637094) := groupStats_254_67_32
private def ivs_g12_4_20 : List AQInterval := [⟨14, 234, 2, 2590547, 5503597, 28890456241, 28419225834, 0⟩, ⟨14, 253, 2, 5503598, 6950000, 0, 0, 0⟩]
private def mask_g12_4_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263142, 37708704, 11464156, 6505637094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_20 : checkProfileCanon true 20 12 4 ivs_g12_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_20) (mask := mask_g12_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_21_14 : statsWU 253 67 32 = (261954, 37406952, 11411334, 6428992086) := groupStats_253_67_32
private def ivs_g12_4_21 : List AQInterval := [⟨14, 236, 2, 2721618, 5648351, 21622468698, 21050805894, 0⟩, ⟨14, 256, 2, 5648352, 6950000, 0, 0, 0⟩]
private def mask_g12_4_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261954, 37406952, 11411334, 6428992086)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_21 : checkProfileCanon true 21 12 4 ivs_g12_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_21) (mask := mask_g12_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_22_14 : statsWU 252 67 32 = (260766, 37106388, 11358512, 6352949394) := groupStats_252_67_32
private def ivs_g12_4_22 : List AQInterval := [⟨14, 237, 2, 2852689, 5773730, 11993296124, 11551671141, 0⟩, ⟨14, 210, 1, 5773731, 6950000, 0, 0, 0⟩]
private def mask_g12_4_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260766, 37106388, 11358512, 6352949394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_22 : checkProfileCanon true 22 12 4 ivs_g12_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_22) (mask := mask_g12_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_23_14 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) := groupStats_251_67_32
private def ivs_g12_4_23 : List AQInterval := [⟨14, 239, 2, 2983760, 5877586, 6617873159, 6193792786, 0⟩, ⟨14, 210, 1, 5877587, 6950000, 0, 0, 0⟩]
private def mask_g12_4_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259578, 36807012, 11305690, 6277506642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_23 : checkProfileCanon true 23 12 4 ivs_g12_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_23) (mask := mask_g12_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_24_14 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) := groupStats_250_67_32
private def ivs_g12_4_24 : List AQInterval := [⟨14, 241, 2, 3114831, 5968284, 1642358296, 1270021378, 0⟩, ⟨14, 211, 1, 5968285, 6950000, 0, 0, 0⟩]
private def mask_g12_4_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258390, 36508824, 11252868, 6202661454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_24 : checkProfileCanon true 24 12 4 ivs_g12_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_24) (mask := mask_g12_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_25_14 : statsWU 249 67 32 = (257202, 36211824, 11200046, 6128411454) := groupStats_249_67_32
private def ivs_g12_4_25 : List AQInterval := [⟨14, 243, 2, 3245902, 5963753, 0, 0, 0⟩, ⟨14, 211, 1, 5963754, 6950000, 0, 0, 0⟩]
private def mask_g12_4_25 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257202, 36211824, 11200046, 6128411454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_25 : checkProfileCanon true 25 12 4 ivs_g12_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_25) (mask := mask_g12_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_25_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_26_14 : statsWU 248 67 32 = (256014, 35916012, 11147224, 6054754266) := groupStats_248_67_32
private def ivs_g12_4_26 : List AQInterval := [⟨14, 246, 2, 3376973, 5878336, 0, 0, 0⟩, ⟨14, 210, 1, 5878337, 6950000, 0, 0, 0⟩]
private def mask_g12_4_26 (i : Nat) : Bool := (i == 14)
private def pSt_g12_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256014, 35916012, 11147224, 6054754266)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_26 : checkProfileCanon true 26 12 4 ivs_g12_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_26) (mask := mask_g12_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_26_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_27_5 : statsWU 257 76 39 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_39
private def ivs_g12_4_27 : List AQInterval := [⟨5, 249, 2, 3508044, 5216757, 48662793240, 46662558891, 0⟩, ⟨5, 269, 2, 5216758, 6874791, 0, 0, 0⟩, ⟨5, 272, 2, 6874792, 6950000, 0, 0, 0⟩]
private def mask_g12_4_27 (i : Nat) : Bool := (i == 5)
private def pSt_g12_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_27 : checkProfileCanon true 27 12 4 ivs_g12_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_27) (mask := mask_g12_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_5.symm)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_27_5.symm)
    (by decide +kernel)

private theorem hst_g12_4_28_5 : statsWU 256 76 39 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_39
private def ivs_g12_4_28 : List AQInterval := [⟨5, 252, 2, 3639115, 5526796, 33537059091, 32864200829, 0⟩, ⟨5, 217, 1, 5526797, 6950000, 136726809526, 136479853041, 0⟩]
private def mask_g12_4_28 (i : Nat) : Bool := (i == 5)
private def pSt_g12_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_28 : checkProfileCanon true 28 12 4 ivs_g12_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_28) (mask := mask_g12_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_5.symm)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_28_5.symm)
    (by decide +kernel)

private theorem hst_g12_4_29_5 : statsWU 255 76 39 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_39
private def ivs_g12_4_29 : List AQInterval := [⟨5, 254, 2, 3770186, 5714730, 21601652321, 21033921614, 0⟩, ⟨5, 217, 1, 5714731, 6950000, 119552850538, 119322739006, 0⟩]
private def mask_g12_4_29 (i : Nat) : Bool := (i == 5)
private def pSt_g12_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_29 : checkProfileCanon true 29 12 4 ivs_g12_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_29) (mask := mask_g12_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_5.symm)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_29_5.symm)
    (by decide +kernel)

private theorem hst_g12_4_30_5 : statsWU 254 76 39 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_39
private def ivs_g12_4_30 : List AQInterval := [⟨5, 256, 2, 3901257, 5876151, 11361184244, 10874137774, 0⟩, ⟨5, 218, 1, 5876152, 6950000, 100941301787, 100741157898, 0⟩]
private def mask_g12_4_30 (i : Nat) : Bool := (i == 5)
private def pSt_g12_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_30 : checkProfileCanon true 30 12 4 ivs_g12_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_30) (mask := mask_g12_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_5.symm)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_30_5.symm)
    (by decide +kernel)

private theorem hst_g12_4_31_5 : statsWU 253 76 39 = (328536, 47609328, 16207152, 8218060344) := groupStats_253_76_39
private def ivs_g12_4_31 : List AQInterval := [⟨5, 258, 2, 4032328, 6007631, 2936557696, 2346004602, 0⟩, ⟨5, 219, 1, 6007632, 6950000, 89636006441, 89435317095, 0⟩]
private def mask_g12_4_31 (i : Nat) : Bool := (i == 5)
private def pSt_g12_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328536, 47609328, 16207152, 8218060344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_31 : checkProfileCanon true 31 12 4 ivs_g12_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_31) (mask := mask_g12_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_5.symm)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_31_5.symm)
    (by decide +kernel)

private theorem hst_g12_4_32_5 : statsWU 252 76 39 = (327015, 47224515, 16130335, 8120702655) := groupStats_252_76_39
private def ivs_g12_4_32 : List AQInterval := [⟨5, 261, 2, 4163399, 6051590, 2490520585, 2006623937, 0⟩, ⟨5, 219, 1, 6051591, 6950000, 100196625724, 99971508853, 0⟩]
private def mask_g12_4_32 (i : Nat) : Bool := (i == 5)
private def pSt_g12_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (327015, 47224515, 16130335, 8120702655)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_32 : checkProfileCanon true 32 12 4 ivs_g12_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_32) (mask := mask_g12_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_5.symm)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_32_5.symm)
    (by decide +kernel)

private theorem hst_g12_4_33_51 : statsWU 267 81 39 = (391300, 59915340, 20558780, 10917854800) := groupStats_267_81_39
private def ivs_g12_4_33 : List AQInterval := [⟨51, 270, 2, 4294470, 5978059, 52262567094, 51149084783, 0⟩, ⟨51, 278, 2, 5978060, 6950000, 0, 0, 0⟩]
private def mask_g12_4_33 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391300, 59915340, 20558780, 10917854800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_33 : checkProfileCanon true 33 12 4 ivs_g12_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_33) (mask := mask_g12_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_33_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_34_51 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) := groupStats_266_81_39
private def ivs_g12_4_34 : List AQInterval := [⟨51, 272, 2, 4425541, 6226411, 34276913286, 33415980521, 0⟩, ⟨51, 279, 2, 6226412, 6950000, 0, 0, 0⟩]
private def mask_g12_4_34 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389580, 59456100, 20466240, 10795237720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_34 : checkProfileCanon true 34 12 4 ivs_g12_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_34) (mask := mask_g12_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_35_51 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) := groupStats_265_81_39
private def ivs_g12_4_35 : List AQInterval := [⟨51, 274, 2, 4556612, 6417835, 20472383343, 19778218757, 0⟩, ⟨51, 280, 2, 6417836, 6950000, 0, 0, 0⟩]
private def mask_g12_4_35 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387860, 58998580, 20373700, 10673537400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_35 : checkProfileCanon true 35 12 4 ivs_g12_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_35) (mask := mask_g12_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_36_51 : statsWU 264 81 39 = (386140, 58542780, 20281160, 10552750400) := groupStats_264_81_39
private def ivs_g12_4_36 : List AQInterval := [⟨51, 276, 2, 4687683, 6576224, 9194392857, 8521978116, 0⟩, ⟨51, 282, 2, 6576225, 6950000, 0, 0, 0⟩]
private def mask_g12_4_36 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386140, 58542780, 20281160, 10552750400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_36 : checkProfileCanon true 36 12 4 ivs_g12_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_36) (mask := mask_g12_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_36_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_37_51 : statsWU 263 81 39 = (384420, 58088700, 20188620, 10432873280) := groupStats_263_81_39
private def ivs_g12_4_37 : List AQInterval := [⟨51, 278, 2, 4818754, 6700500, 0, 0, 0⟩, ⟨51, 283, 2, 6700501, 6950000, 0, 0, 0⟩]
private def mask_g12_4_37 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384420, 58088700, 20188620, 10432873280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_37 : checkProfileCanon true 37 12 4 ivs_g12_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_37) (mask := mask_g12_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_37_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_38_51 : statsWU 262 81 39 = (382700, 57636340, 20096080, 10313902600) := groupStats_262_81_39
private def ivs_g12_4_38 : List AQInterval := [⟨51, 281, 2, 4949825, 6750995, 0, 0, 0⟩, ⟨51, 236, 1, 6750996, 6950000, 153954494585, 153313303136, 0⟩]
private def mask_g12_4_38 (i : Nat) : Bool := (i == 51)
private def pSt_g12_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382700, 57636340, 20096080, 10313902600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_38 : checkProfileCanon true 38 12 4 ivs_g12_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_38) (mask := mask_g12_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_38_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_39_36 : statsWU 266 88 43 = (451352, 69618010, 25716086, 12684419638) := groupStats_266_88_43
private def ivs_g12_4_39 : List AQInterval := [⟨36, 281, 2, 5080896, 6950000, 2358000881, 1702698284, 0⟩]
private def mask_g12_4_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451352, 69618010, 25716086, 12684419638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_39 : checkProfileCanon true 39 12 4 ivs_g12_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_39) (mask := mask_g12_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_40_36 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) := groupStats_265_88_43
private def ivs_g12_4_40 : List AQInterval := [⟨36, 282, 2, 5211967, 6950000, 0, 0, 0⟩]
private def mask_g12_4_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449328, 69079626, 25597704, 12541209494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_40 : checkProfileCanon true 40 12 4 ivs_g12_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_40) (mask := mask_g12_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_41_36 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) := groupStats_264_88_43
private def ivs_g12_4_41 : List AQInterval := [⟨36, 283, 2, 5343038, 6950000, 0, 0, 0⟩]
private def mask_g12_4_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447304, 68543266, 25479322, 12399074094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_41 : checkProfileCanon true 41 12 4 ivs_g12_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_41) (mask := mask_g12_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_41_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_42_36 : statsWU 263 88 43 = (445280, 68008930, 25360940, 12258009390) := groupStats_263_88_43
private def ivs_g12_4_42 : List AQInterval := [⟨36, 284, 2, 5474109, 6950000, 0, 0, 0⟩]
private def mask_g12_4_42 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445280, 68008930, 25360940, 12258009390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_42 : checkProfileCanon true 42 12 4 ivs_g12_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_42) (mask := mask_g12_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_42_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_43_36 : statsWU 262 88 43 = (443256, 67476618, 25242558, 12118011334) := groupStats_262_88_43
private def ivs_g12_4_43 : List AQInterval := [⟨36, 286, 2, 5605180, 6950000, 0, 0, 0⟩]
private def mask_g12_4_43 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443256, 67476618, 25242558, 12118011334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_43 : checkProfileCanon true 43 12 4 ivs_g12_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_43) (mask := mask_g12_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_43_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_44_36 : statsWU 261 88 43 = (441232, 66946330, 25124176, 11979075878) := groupStats_261_88_43
private def ivs_g12_4_44 : List AQInterval := [⟨36, 288, 2, 5736251, 6950000, 0, 0, 0⟩]
private def mask_g12_4_44 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (441232, 66946330, 25124176, 11979075878)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_44 : checkProfileCanon true 44 12 4 ivs_g12_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_44) (mask := mask_g12_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_44_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_45_36 : statsWU 260 88 43 = (439208, 66418066, 25005794, 11841198974) := groupStats_260_88_43
private theorem hst_g12_4_45_55 : statsWU 165 59 27 = (126126, 12193720, 4780580, 1384490338) := groupStats_165_59_27
private def ivs_g12_4_45 : List AQInterval := [⟨36, 290, 2, 5867322, 6516184, 0, 0, 0⟩, ⟨55, 178, 1, 6516185, 6950000, 0, 0, 0⟩]
private def mask_g12_4_45 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439208, 66418066, 25005794, 11841198974)
  | 55 => (126126, 12193720, 4780580, 1384490338)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_45 : checkProfileCanon true 45 12 4 ivs_g12_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_45) (mask := mask_g12_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_55.symm)
    (by intro i hi; unfold mask_g12_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_45_36.symm | inr hi => subst hi; exact hst_g12_4_45_55.symm)
    (by decide +kernel)

private theorem hst_g12_4_46_36 : statsWU 259 88 43 = (437184, 65891826, 24887412, 11704376574) := groupStats_259_88_43
private theorem hst_g12_4_46_55 : statsWU 164 59 27 = (125202, 12041260, 4744502, 1359334438) := groupStats_164_59_27
private def ivs_g12_4_46 : List AQInterval := [⟨36, 293, 2, 5998393, 6317519, 0, 0, 0⟩, ⟨55, 180, 1, 6317520, 6950000, 7474536873, 7400764789, 0⟩]
private def mask_g12_4_46 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437184, 65891826, 24887412, 11704376574)
  | 55 => (125202, 12041260, 4744502, 1359334438)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_46 : checkProfileCanon true 46 12 4 ivs_g12_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_46) (mask := mask_g12_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_55.symm)
    (by intro i hi; unfold mask_g12_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_46_36.symm | inr hi => subst hi; exact hst_g12_4_46_55.symm)
    (by decide +kernel)

private theorem hst_g12_4_47_0 : statsWU 144 59 28 = (107184, 9226176, 4049502, 921587984) := groupStats_144_59_28
private def ivs_g12_4_47 : List AQInterval := [⟨0, 172, 1, 6129464, 6950000, 3261240652, 3199152352, 0⟩]
private def mask_g12_4_47 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107184, 9226176, 4049502, 921587984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_47 : checkProfileCanon true 47 12 4 ivs_g12_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_47) (mask := mask_g12_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_47_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_48_0 : statsWU 143 59 28 = (106256, 9092544, 4013194, 902344976) := groupStats_143_59_28
private def ivs_g12_4_48 : List AQInterval := [⟨0, 172, 1, 6260535, 6950000, 0, 0, 0⟩]
private def mask_g12_4_48 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (106256, 9092544, 4013194, 902344976)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_48 : checkProfileCanon true 48 12 4 ivs_g12_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_48) (mask := mask_g12_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_48_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_49_0 : statsWU 142 59 28 = (105328, 8959840, 3976886, 883368304) := groupStats_142_59_28
private def ivs_g12_4_49 : List AQInterval := [⟨0, 172, 1, 6391606, 6950000, 0, 0, 0⟩]
private def mask_g12_4_49 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (105328, 8959840, 3976886, 883368304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_49 : checkProfileCanon true 49 12 4 ivs_g12_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_49) (mask := mask_g12_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_49_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_50_0 : statsWU 141 59 28 = (104400, 8828064, 3940578, 864656112) := groupStats_141_59_28
private def ivs_g12_4_50 : List AQInterval := [⟨0, 173, 1, 6522677, 6950000, 0, 0, 0⟩]
private def mask_g12_4_50 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (104400, 8828064, 3940578, 864656112)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_50 : checkProfileCanon true 50 12 4 ivs_g12_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_50) (mask := mask_g12_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_50_0.symm)
    (by decide +kernel)

theorem groupHi_12_4_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g12_4_8, hpr_g12_4_8⟩
  | 9 => exact ⟨ivs_g12_4_9, hpr_g12_4_9⟩
  | 10 => exact ⟨ivs_g12_4_10, hpr_g12_4_10⟩
  | 11 => exact ⟨ivs_g12_4_11, hpr_g12_4_11⟩
  | 12 => exact ⟨ivs_g12_4_12, hpr_g12_4_12⟩
  | 13 => exact ⟨ivs_g12_4_13, hpr_g12_4_13⟩
  | 14 => exact ⟨ivs_g12_4_14, hpr_g12_4_14⟩
  | 15 => exact ⟨ivs_g12_4_15, hpr_g12_4_15⟩
  | 16 => exact ⟨ivs_g12_4_16, hpr_g12_4_16⟩
  | 17 => exact ⟨ivs_g12_4_17, hpr_g12_4_17⟩
  | 18 => exact ⟨ivs_g12_4_18, hpr_g12_4_18⟩
  | 19 => exact ⟨ivs_g12_4_19, hpr_g12_4_19⟩
  | 20 => exact ⟨ivs_g12_4_20, hpr_g12_4_20⟩
  | 21 => exact ⟨ivs_g12_4_21, hpr_g12_4_21⟩
  | 22 => exact ⟨ivs_g12_4_22, hpr_g12_4_22⟩
  | 23 => exact ⟨ivs_g12_4_23, hpr_g12_4_23⟩
  | 24 => exact ⟨ivs_g12_4_24, hpr_g12_4_24⟩
  | 25 => exact ⟨ivs_g12_4_25, hpr_g12_4_25⟩
  | 26 => exact ⟨ivs_g12_4_26, hpr_g12_4_26⟩
  | 27 => exact ⟨ivs_g12_4_27, hpr_g12_4_27⟩
  | 28 => exact ⟨ivs_g12_4_28, hpr_g12_4_28⟩
  | 29 => exact ⟨ivs_g12_4_29, hpr_g12_4_29⟩
  | 30 => exact ⟨ivs_g12_4_30, hpr_g12_4_30⟩
  | 31 => exact ⟨ivs_g12_4_31, hpr_g12_4_31⟩
  | 32 => exact ⟨ivs_g12_4_32, hpr_g12_4_32⟩
  | 33 => exact ⟨ivs_g12_4_33, hpr_g12_4_33⟩
  | 34 => exact ⟨ivs_g12_4_34, hpr_g12_4_34⟩
  | 35 => exact ⟨ivs_g12_4_35, hpr_g12_4_35⟩
  | 36 => exact ⟨ivs_g12_4_36, hpr_g12_4_36⟩
  | 37 => exact ⟨ivs_g12_4_37, hpr_g12_4_37⟩
  | 38 => exact ⟨ivs_g12_4_38, hpr_g12_4_38⟩
  | 39 => exact ⟨ivs_g12_4_39, hpr_g12_4_39⟩
  | 40 => exact ⟨ivs_g12_4_40, hpr_g12_4_40⟩
  | 41 => exact ⟨ivs_g12_4_41, hpr_g12_4_41⟩
  | 42 => exact ⟨ivs_g12_4_42, hpr_g12_4_42⟩
  | 43 => exact ⟨ivs_g12_4_43, hpr_g12_4_43⟩
  | 44 => exact ⟨ivs_g12_4_44, hpr_g12_4_44⟩
  | 45 => exact ⟨ivs_g12_4_45, hpr_g12_4_45⟩
  | 46 => exact ⟨ivs_g12_4_46, hpr_g12_4_46⟩
  | 47 => exact ⟨ivs_g12_4_47, hpr_g12_4_47⟩
  | 48 => exact ⟨ivs_g12_4_48, hpr_g12_4_48⟩
  | 49 => exact ⟨ivs_g12_4_49, hpr_g12_4_49⟩
  | 50 => exact ⟨ivs_g12_4_50, hpr_g12_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
