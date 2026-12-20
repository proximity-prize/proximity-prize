import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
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

private abbrev pB_g12_4_0 := baseRank_88_43
private abbrev pT_g12_4_0 := tailRank_88_43
private theorem hpT_g12_4_0 : buildWUTables 88 43 = (pB_g12_4_0, pT_g12_4_0) := rank_eq_88_43
private abbrev pB_g12_4_1 := baseRank_59_27
private abbrev pT_g12_4_1 := tailRank_59_27
private theorem hpT_g12_4_1 : buildWUTables 59 27 = (pB_g12_4_1, pT_g12_4_1) := rank_eq_59_27
private abbrev pB_g12_4_2 := baseRank_81_39
private abbrev pT_g12_4_2 := tailRank_81_39
private theorem hpT_g12_4_2 : buildWUTables 81 39 = (pB_g12_4_2, pT_g12_4_2) := rank_eq_81_39
private abbrev pB_g12_4_11 := baseRank_76_39
private abbrev pT_g12_4_11 := tailRank_76_39
private theorem hpT_g12_4_11 : buildWUTables 76 39 = (pB_g12_4_11, pT_g12_4_11) := rank_eq_76_39
private abbrev pB_g12_4_14 := baseRank_67_32
private abbrev pT_g12_4_14 := tailRank_67_32
private theorem hpT_g12_4_14 : buildWUTables 67 32 = (pB_g12_4_14, pT_g12_4_14) := rank_eq_67_32
private def pTbl_g12_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_4_0, pT_g12_4_0)
  | 1 => (pB_g12_4_1, pT_g12_4_1)
  | 2 => (pB_g12_4_2, pT_g12_4_2)
  | 11 => (pB_g12_4_11, pT_g12_4_11)
  | 14 => (pB_g12_4_14, pT_g12_4_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_4_8_2 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) := groupStats_292_81_39
private def ivs_g12_4_8 : List AQInterval := [⟨2, 255, 3, 1018658, 2881266, 63128347758, 62623375668, 0⟩, ⟨2, 253, 3, 2881267, 3163407, 0, 0, 0⟩, ⟨2, 215, 1, 3163408, 6560000, 423558064522, 423372332042, 0⟩]
private def mask_g12_4_8 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434300, 71955340, 22872280, 14291290800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_8 : checkProfileCanon true 8 12 4 ivs_g12_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_8) (mask := mask_g12_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_8_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_9_2 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) := groupStats_291_81_39
private def ivs_g12_4_9 : List AQInterval := [⟨2, 252, 3, 1149729, 3071445, 0, 0, 0⟩, ⟨2, 255, 3, 3071446, 3189297, 0, 0, 0⟩, ⟨2, 216, 1, 3189298, 6560000, 427385262278, 427198164118, 0⟩]
private def mask_g12_4_9 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432580, 71453100, 22779740, 14144636720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_9 : checkProfileCanon true 9 12 4 ivs_g12_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_9) (mask := mask_g12_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_9_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_10_2 : statsWU 290 81 39 = (430860, 70952580, 22687200, 13998985400) := groupStats_290_81_39
private def ivs_g12_4_10 : List AQInterval := [⟨2, 257, 3, 1280800, 3199253, 0, 0, 0⟩, ⟨2, 258, 3, 3199254, 3230918, 0, 0, 0⟩, ⟨2, 217, 1, 3230919, 6560000, 431212460034, 431023996194, 0⟩]
private def mask_g12_4_10 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430860, 70952580, 22687200, 13998985400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_10 : checkProfileCanon true 10 12 4 ivs_g12_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_10) (mask := mask_g12_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_10_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_11_2 : statsWU 289 81 39 = (429140, 70453780, 22594660, 13854333400) := groupStats_289_81_39
private def ivs_g12_4_11 : List AQInterval := [⟨2, 261, 3, 1411871, 3220489, 0, 0, 0⟩, ⟨2, 222, 1, 3220490, 6560000, 480018844326, 479818089366, 0⟩]
private def mask_g12_4_11 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429140, 70453780, 22594660, 13854333400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_11 : checkProfileCanon true 11 12 4 ivs_g12_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_11) (mask := mask_g12_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_11_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_12_2 : statsWU 288 81 39 = (427420, 69956700, 22502120, 13710677280) := groupStats_288_81_39
private def ivs_g12_4_12 : List AQInterval := [⟨2, 260, 3, 1542942, 3071915, 0, 0, 0⟩, ⟨2, 254, 2, 3071916, 5547360, 161848832718, 161524142298, 0⟩, ⟨2, 253, 2, 5547361, 6108951, 0, 0, 0⟩, ⟨2, 260, 2, 6108952, 6560000, 0, 0, 0⟩]
private def mask_g12_4_12 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427420, 69956700, 22502120, 13710677280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_12 : checkProfileCanon true 12 12 4 ivs_g12_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_12) (mask := mask_g12_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_12_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_13_2 : statsWU 287 81 39 = (425700, 69461340, 22409580, 13568013600) := groupStats_287_81_39
private def ivs_g12_4_13 : List AQInterval := [⟨2, 256, 3, 1674013, 2855569, 0, 0, 0⟩, ⟨2, 247, 2, 2855570, 4939268, 167170455021, 166853958681, 0⟩, ⟨2, 247, 2, 4939269, 5514320, 0, 0, 0⟩, ⟨2, 260, 2, 5514321, 6560000, 0, 0, 0⟩]
private def mask_g12_4_13 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (425700, 69461340, 22409580, 13568013600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_13 : checkProfileCanon true 13 12 4 ivs_g12_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_13) (mask := mask_g12_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_13_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_14_0 : statsWU 291 88 43 = (501952, 83735410, 28675636, 16625805438) := groupStats_291_88_43
private def ivs_g12_4_14 : List AQInterval := [⟨0, 267, 3, 1805084, 3336678, 52609781052, 52039931619, 0⟩, ⟨0, 266, 3, 3336679, 3596147, 0, 0, 0⟩, ⟨0, 264, 2, 3596148, 6208024, 188053511535, 187677460431, 0⟩, ⟨0, 261, 2, 6208025, 6560000, 0, 0, 0⟩]
private def mask_g12_4_14 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501952, 83735410, 28675636, 16625805438)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_14 : checkProfileCanon true 14 12 4 ivs_g12_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_14) (mask := mask_g12_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_14_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_15_0 : statsWU 290 88 43 = (499928, 83146426, 28557254, 16454411094) := groupStats_290_88_43
private def ivs_g12_4_15 : List AQInterval := [⟨0, 268, 3, 1936155, 3604039, 0, 0, 0⟩, ⟨0, 264, 2, 3604040, 6161268, 188053511535, 187677460431, 0⟩, ⟨0, 263, 2, 6161269, 6560000, 0, 0, 0⟩]
private def mask_g12_4_15 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499928, 83146426, 28557254, 16454411094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_15 : checkProfileCanon true 15 12 4 ivs_g12_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_15) (mask := mask_g12_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_15_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_16_0 : statsWU 289 88 43 = (497904, 82559466, 28438872, 16284192694) := groupStats_289_88_43
private def ivs_g12_4_16 : List AQInterval := [⟨0, 273, 3, 2067226, 3624913, 0, 0, 0⟩, ⟨0, 263, 2, 3624914, 6058278, 184904716623, 184531076103, 0⟩, ⟨0, 262, 2, 6058279, 6560000, 0, 0, 0⟩]
private def mask_g12_4_16 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497904, 82559466, 28438872, 16284192694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_16 : checkProfileCanon true 16 12 4 ivs_g12_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_16) (mask := mask_g12_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_16_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_17_0 : statsWU 288 88 43 = (495880, 81974530, 28320490, 16115146190) := groupStats_288_88_43
private def ivs_g12_4_17 : List AQInterval := [⟨0, 267, 3, 2198297, 3299555, 0, 0, 0⟩, ⟨0, 252, 2, 3299556, 5153625, 177320762829, 176966406981, 0⟩, ⟨0, 254, 2, 5153626, 5821558, 0, 0, 0⟩, ⟨0, 263, 2, 5821559, 6560000, 0, 0, 0⟩]
private def mask_g12_4_17 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495880, 81974530, 28320490, 16115146190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_17 : checkProfileCanon true 17 12 4 ivs_g12_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_17) (mask := mask_g12_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_17_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_18_0 : statsWU 287 88 43 = (493856, 81391618, 28202108, 15947267534) := groupStats_287_88_43
private theorem hst_g12_4_18_11 : statsWU 266 76 39 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_39
private def ivs_g12_4_18 : List AQInterval := [⟨0, 269, 3, 2329368, 2905696, 0, 0, 0⟩, ⟨11, 237, 2, 2905697, 4838390, 58395358437, 58129066320, 0⟩, ⟨11, 238, 2, 4838391, 5375114, 0, 0, 0⟩, ⟨11, 255, 2, 5375115, 6560000, 0, 0, 0⟩]
private def mask_g12_4_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493856, 81391618, 28202108, 15947267534)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_18 : checkProfileCanon true 18 12 4 ivs_g12_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_18) (mask := mask_g12_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_18_0.symm | inr hi => subst hi; exact hst_g12_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_19_14 : statsWU 255 67 32 = (264330, 38011644, 11516978, 6582886794) := groupStats_255_67_32
private def ivs_g12_4_19 : List AQInterval := [⟨14, 234, 2, 2460439, 5439091, 53589866109, 53371262823, 0⟩, ⟨14, 233, 2, 5439092, 5962194, 0, 0, 0⟩, ⟨14, 243, 2, 5962195, 6560000, 0, 0, 0⟩]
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
private def ivs_g12_4_20 : List AQInterval := [⟨14, 236, 2, 2591510, 5606075, 42185066109, 41967877731, 0⟩, ⟨14, 235, 2, 5606076, 6022386, 0, 0, 0⟩, ⟨14, 244, 2, 6022387, 6560000, 0, 0, 0⟩]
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
private def ivs_g12_4_21 : List AQInterval := [⟨14, 239, 2, 2722581, 5584290, 45465056462, 45243631300, 0⟩, ⟨14, 237, 2, 5584291, 6071661, 0, 0, 0⟩, ⟨14, 246, 2, 6071662, 6560000, 0, 0, 0⟩]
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
private def ivs_g12_4_22 : List AQInterval := [⟨14, 241, 2, 2853652, 5743066, 34060256462, 33840246208, 0⟩, ⟨14, 239, 2, 5743067, 6109412, 0, 0, 0⟩, ⟨14, 248, 2, 6109413, 6560000, 0, 0, 0⟩]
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
private def ivs_g12_4_23 : List AQInterval := [⟨14, 238, 2, 2984723, 5952394, 0, 0, 0⟩, ⟨14, 240, 2, 5952395, 6073789, 0, 0, 0⟩, ⟨14, 250, 2, 6073790, 6560000, 0, 0, 0⟩]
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
private def ivs_g12_4_24 : List AQInterval := [⟨14, 242, 2, 3115794, 6079209, 0, 0, 0⟩, ⟨14, 243, 2, 6079210, 6132949, 0, 0, 0⟩, ⟨14, 212, 1, 6132950, 6560000, 114822174522, 114718414602, 0⟩]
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

private theorem hst_g12_4_25_11 : statsWU 259 76 39 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_39
private theorem hst_g12_4_25_14 : statsWU 249 67 32 = (257202, 36211824, 11200046, 6128411454) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 67 32 = (39798, 1861992, 1533620, 94435902)) (by decide +kernel : tailPlate 67 32 = (1188, 52822)) (by decide +kernel)
private def ivs_g12_4_25 : List AQInterval := [⟨14, 245, 2, 3246865, 6098005, 0, 0, 0⟩, ⟨11, 266, 2, 6098006, 6560000, 0, 0, 0⟩]
private def mask_g12_4_25 (i : Nat) : Bool := (i == 11) || (((i == 14)))
private def pSt_g12_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | 14 => (257202, 36211824, 11200046, 6128411454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_25 : checkProfileCanon true 25 12 4 ivs_g12_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_25) (mask := mask_g12_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_11.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_25_11.symm | inr hi => subst hi; exact hst_g12_4_25_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_26_11 : statsWU 258 76 39 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_39
private def ivs_g12_4_26 : List AQInterval := [⟨11, 250, 2, 3377936, 5011896, 60997314563, 60713087971, 0⟩, ⟨11, 249, 2, 5011897, 5827582, 0, 0, 0⟩, ⟨11, 261, 2, 5827583, 6560000, 0, 0, 0⟩]
private def mask_g12_4_26 (i : Nat) : Bool := (i == 11)
private def pSt_g12_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_26 : checkProfileCanon true 26 12 4 ivs_g12_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_26) (mask := mask_g12_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_27_11 : statsWU 257 76 39 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_39
private def ivs_g12_4_27 : List AQInterval := [⟨11, 249, 2, 3509007, 5481221, 26213342366, 25947058189, 0⟩, ⟨11, 251, 2, 5481222, 5910298, 0, 0, 0⟩, ⟨11, 262, 2, 5910299, 6560000, 0, 0, 0⟩]
private def mask_g12_4_27 (i : Nat) : Bool := (i == 11)
private def pSt_g12_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_27 : checkProfileCanon true 27 12 4 ivs_g12_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_27) (mask := mask_g12_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_28_11 : statsWU 256 76 39 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_39
private def ivs_g12_4_28 : List AQInterval := [⟨11, 252, 2, 3640078, 5708489, 18183338366, 17917060144, 0⟩, ⟨11, 254, 2, 5708490, 6052010, 0, 0, 0⟩, ⟨11, 263, 2, 6052011, 6560000, 0, 0, 0⟩]
private def mask_g12_4_28 (i : Nat) : Bool := (i == 11)
private def pSt_g12_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_28 : checkProfileCanon true 28 12 4 ivs_g12_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_28) (mask := mask_g12_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_29_11 : statsWU 255 76 39 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_39
private def ivs_g12_4_29 : List AQInterval := [⟨11, 257, 2, 3771149, 5832339, 23585318503, 23310082373, 0⟩, ⟨11, 256, 2, 5832340, 6113668, 0, 0, 0⟩, ⟨11, 265, 2, 6113669, 6560000, 0, 0, 0⟩]
private def mask_g12_4_29 (i : Nat) : Bool := (i == 11)
private def pSt_g12_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_29 : checkProfileCanon true 29 12 4 ivs_g12_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_29) (mask := mask_g12_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_30_11 : statsWU 254 76 39 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_39
private def ivs_g12_4_30 : List AQInterval := [⟨11, 259, 2, 3902220, 5994559, 14459318503, 14185893884, 0⟩, ⟨11, 257, 2, 5994560, 6100598, 0, 0, 0⟩, ⟨11, 267, 2, 6100599, 6560000, 0, 0, 0⟩]
private def mask_g12_4_30 (i : Nat) : Bool := (i == 11)
private def pSt_g12_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_30 : checkProfileCanon true 30 12 4 ivs_g12_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_30) (mask := mask_g12_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_30_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_31_2 : statsWU 269 81 39 = (394740, 60838980, 20743860, 11165853000) := groupStats_269_81_39
private def ivs_g12_4_31 : List AQInterval := [⟨2, 266, 2, 4033291, 5645486, 104268015010, 103943438132, 0⟩, ⟨2, 266, 2, 5645487, 6316899, 0, 0, 0⟩, ⟨2, 270, 2, 6316900, 6560000, 0, 0, 0⟩]
private def mask_g12_4_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394740, 60838980, 20743860, 11165853000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_31 : checkProfileCanon true 31 12 4 ivs_g12_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_31) (mask := mask_g12_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_32_2 : statsWU 268 81 39 = (393020, 60376300, 20651320, 11041392080) := groupStats_268_81_39
private def ivs_g12_4_32 : List AQInterval := [⟨2, 269, 2, 4164362, 6059854, 69240819423, 68922340068, 0⟩, ⟨2, 270, 2, 6059855, 6556224, 0, 0, 0⟩, ⟨2, 271, 2, 6556225, 6560000, 0, 0, 0⟩]
private def mask_g12_4_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393020, 60376300, 20651320, 11041392080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_32 : checkProfileCanon true 32 12 4 ivs_g12_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_32) (mask := mask_g12_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_33_2 : statsWU 267 81 39 = (391300, 59915340, 20558780, 10917854800) := groupStats_267_81_39
private def ivs_g12_4_33 : List AQInterval := [⟨2, 272, 2, 4295433, 6282668, 54943215010, 54624757490, 0⟩, ⟨2, 272, 2, 6282669, 6560000, 0, 0, 0⟩]
private def mask_g12_4_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391300, 59915340, 20558780, 10917854800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_33 : checkProfileCanon true 33 12 4 ivs_g12_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_33) (mask := mask_g12_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_34_2 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) := groupStats_266_81_39
private def ivs_g12_4_34 : List AQInterval := [⟨2, 274, 2, 4426504, 6455167, 38431215010, 38114806010, 0⟩, ⟨2, 275, 2, 6455168, 6560000, 0, 0, 0⟩]
private def mask_g12_4_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389580, 59456100, 20466240, 10795237720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_34 : checkProfileCanon true 34 12 4 ivs_g12_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_34) (mask := mask_g12_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_35_2 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) := groupStats_265_81_39
private def ivs_g12_4_35 : List AQInterval := [⟨2, 275, 2, 4557575, 6560000, 19704819423, 19392485628, 0⟩]
private def mask_g12_4_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387860, 58998580, 20373700, 10673537400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_35 : checkProfileCanon true 35 12 4 ivs_g12_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_35) (mask := mask_g12_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_36_2 : statsWU 264 81 39 = (386140, 58542780, 20281160, 10552750400) := groupStats_264_81_39
private def ivs_g12_4_36 : List AQInterval := [⟨2, 274, 2, 4688646, 6560000, 0, 0, 0⟩]
private def mask_g12_4_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386140, 58542780, 20281160, 10552750400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_36 : checkProfileCanon true 36 12 4 ivs_g12_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_36) (mask := mask_g12_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_37_2 : statsWU 263 81 39 = (384420, 58088700, 20188620, 10432873280) := groupStats_263_81_39
private def ivs_g12_4_37 : List AQInterval := [⟨2, 275, 2, 4819717, 6560000, 0, 0, 0⟩]
private def mask_g12_4_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384420, 58088700, 20188620, 10432873280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_37 : checkProfileCanon true 37 12 4 ivs_g12_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_37) (mask := mask_g12_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_38_2 : statsWU 262 81 39 = (382700, 57636340, 20096080, 10313902600) := groupStats_262_81_39
private def ivs_g12_4_38 : List AQInterval := [⟨2, 277, 2, 4950788, 6560000, 0, 0, 0⟩]
private def mask_g12_4_38 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382700, 57636340, 20096080, 10313902600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_38 : checkProfileCanon true 38 12 4 ivs_g12_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_38) (mask := mask_g12_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_38_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_39_2 : statsWU 261 81 39 = (380980, 57185700, 20003540, 10195834920) := groupStats_261_81_39
private def ivs_g12_4_39 : List AQInterval := [⟨2, 279, 2, 5081859, 6560000, 0, 0, 0⟩]
private def mask_g12_4_39 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380980, 57185700, 20003540, 10195834920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_39 : checkProfileCanon true 39 12 4 ivs_g12_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_39) (mask := mask_g12_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_39_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_40_0 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) := groupStats_265_88_43
private def ivs_g12_4_40 : List AQInterval := [⟨0, 276, 2, 5212930, 6560000, 0, 0, 0⟩]
private def mask_g12_4_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449328, 69079626, 25597704, 12541209494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_40 : checkProfileCanon true 40 12 4 ivs_g12_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_40) (mask := mask_g12_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_41_0 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) := groupStats_264_88_43
private def ivs_g12_4_41 : List AQInterval := [⟨0, 277, 2, 5344001, 6560000, 0, 0, 0⟩]
private def mask_g12_4_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447304, 68543266, 25479322, 12399074094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_41 : checkProfileCanon true 41 12 4 ivs_g12_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_41) (mask := mask_g12_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_41_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_42_0 : statsWU 263 88 43 = (445280, 68008930, 25360940, 12258009390) := groupStats_263_88_43
private def ivs_g12_4_42 : List AQInterval := [⟨0, 278, 2, 5475072, 6560000, 0, 0, 0⟩]
private def mask_g12_4_42 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445280, 68008930, 25360940, 12258009390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_42 : checkProfileCanon true 42 12 4 ivs_g12_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_42) (mask := mask_g12_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_42_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_43_0 : statsWU 262 88 43 = (443256, 67476618, 25242558, 12118011334) := groupStats_262_88_43
private def ivs_g12_4_43 : List AQInterval := [⟨0, 280, 2, 5606143, 6560000, 0, 0, 0⟩]
private def mask_g12_4_43 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443256, 67476618, 25242558, 12118011334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_43 : checkProfileCanon true 43 12 4 ivs_g12_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_43) (mask := mask_g12_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_43_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_44_0 : statsWU 261 88 43 = (441232, 66946330, 25124176, 11979075878) := groupStats_261_88_43
private def ivs_g12_4_44 : List AQInterval := [⟨0, 282, 2, 5737214, 6560000, 0, 0, 0⟩]
private def mask_g12_4_44 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441232, 66946330, 25124176, 11979075878)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_44 : checkProfileCanon true 44 12 4 ivs_g12_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_44) (mask := mask_g12_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_44_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_45_0 : statsWU 260 88 43 = (439208, 66418066, 25005794, 11841198974) := groupStats_260_88_43
private def ivs_g12_4_45 : List AQInterval := [⟨0, 286, 2, 5868285, 6560000, 0, 0, 0⟩]
private def mask_g12_4_45 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439208, 66418066, 25005794, 11841198974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_45 : checkProfileCanon true 45 12 4 ivs_g12_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_45) (mask := mask_g12_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_45_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_46_0 : statsWU 259 88 43 = (437184, 65891826, 24887412, 11704376574) := groupStats_259_88_43
private theorem hst_g12_4_46_1 : statsWU 164 59 27 = (125202, 12041260, 4744502, 1359334438) := groupStats_164_59_27
private def ivs_g12_4_46 : List AQInterval := [⟨0, 293, 2, 5999356, 6498484, 0, 0, 0⟩, ⟨1, 179, 1, 6498485, 6560000, 4035058966, 3978567851, 0⟩]
private def mask_g12_4_46 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g12_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437184, 65891826, 24887412, 11704376574)
  | 1 => (125202, 12041260, 4744502, 1359334438)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_46 : checkProfileCanon true 46 12 4 ivs_g12_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_46) (mask := mask_g12_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_1.symm)
    (by intro i hi; unfold mask_g12_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_46_0.symm | inr hi => subst hi; exact hst_g12_4_46_1.symm)
    (by decide +kernel)

theorem groupHi_12_4_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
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
  | _ + 47 => omega

end Koala7000.Anchor25QCert
