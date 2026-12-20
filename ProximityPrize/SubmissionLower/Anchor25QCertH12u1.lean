import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g12_1_0 := baseRank_88_46
private abbrev pT_g12_1_0 := tailRank_88_46
private theorem hpT_g12_1_0 : buildWUTables 88 46 = (pB_g12_1_0, pT_g12_1_0) := rank_eq_88_46
private abbrev pB_g12_1_2 := baseRank_81_42
private abbrev pT_g12_1_2 := tailRank_81_42
private theorem hpT_g12_1_2 : buildWUTables 81 42 = (pB_g12_1_2, pT_g12_1_2) := rank_eq_81_42
private abbrev pB_g12_1_11 := baseRank_76_42
private abbrev pT_g12_1_11 := tailRank_76_42
private theorem hpT_g12_1_11 : buildWUTables 76 42 = (pB_g12_1_11, pT_g12_1_11) := rank_eq_76_42
private abbrev pB_g12_1_14 := baseRank_67_35
private abbrev pT_g12_1_14 := tailRank_67_35
private theorem hpT_g12_1_14 : buildWUTables 67 35 = (pB_g12_1_14, pT_g12_1_14) := rank_eq_67_35
private def pTbl_g12_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_1_0, pT_g12_1_0)
  | 2 => (pB_g12_1_2, pT_g12_1_2)
  | 11 => (pB_g12_1_11, pT_g12_1_11)
  | 14 => (pB_g12_1_14, pT_g12_1_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_1_11_2 : statsWU 289 81 42 = (429639, 70535990, 22634829, 13870466050) := groupStats_289_81_42
private def ivs_g12_1_11 : List AQInterval := [⟨2, 261, 3, 1411628, 3281749, 0, 0, 0⟩, ⟨2, 220, 1, 3281750, 6560000, 424115746881, 423882169054, 0⟩]
private def mask_g12_1_11 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429639, 70535990, 22634829, 13870466050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_11 : checkProfileCanon true 11 12 1 ivs_g12_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_11) (mask := mask_g12_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_11_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_12_2 : statsWU 288 81 42 = (427917, 70038332, 22542128, 13726642888) := groupStats_288_81_42
private def ivs_g12_1_12 : List AQInterval := [⟨2, 261, 3, 1542699, 3168623, 0, 0, 0⟩, ⟨2, 254, 2, 3168624, 5877318, 93230392263, 92709624282, 0⟩, ⟨2, 262, 2, 5877319, 6560000, 0, 0, 0⟩]
private def mask_g12_1_12 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427917, 70038332, 22542128, 13726642888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_12 : checkProfileCanon true 12 12 1 ivs_g12_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_12) (mask := mask_g12_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_12_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_13_2 : statsWU 287 81 42 = (426195, 69542396, 22449427, 13583813320) := groupStats_287_81_42
private def ivs_g12_1_13 : List AQInterval := [⟨2, 258, 3, 1673770, 2976658, 0, 0, 0⟩, ⟨2, 249, 2, 2976659, 5309553, 125052715641, 124402562991, 0⟩, ⟨2, 259, 2, 5309554, 6560000, 0, 0, 0⟩]
private def mask_g12_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426195, 69542396, 22449427, 13583813320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_13 : checkProfileCanon true 13 12 1 ivs_g12_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_13) (mask := mask_g12_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_14_0 : statsWU 291 88 46 = (502200, 83776950, 28697460, 16634034450) := groupStats_291_88_46
private def ivs_g12_1_14 : List AQInterval := [⟨0, 266, 3, 1804841, 3527102, 21580743247, 20771742154, 0⟩, ⟨0, 261, 2, 3527103, 6260713, 117421667478, 116819605628, 0⟩, ⟨0, 270, 2, 6260714, 6560000, 0, 0, 0⟩]
private def mask_g12_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502200, 83776950, 28697460, 16634034450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_14 : checkProfileCanon true 14 12 1 ivs_g12_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_14) (mask := mask_g12_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_15_0 : statsWU 290 88 46 = (500175, 83187675, 28578990, 16462555425) := groupStats_290_88_46
private def ivs_g12_1_15 : List AQInterval := [⟨0, 269, 3, 1935912, 3654657, 2414284761, 1610152753, 0⟩, ⟨0, 263, 2, 3654658, 6406722, 107495651409, 106898621692, 0⟩, ⟨0, 272, 2, 6406723, 6560000, 0, 0, 0⟩]
private def mask_g12_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500175, 83187675, 28578990, 16462555425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_15 : checkProfileCanon true 15 12 1 ivs_g12_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_15) (mask := mask_g12_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_16_0 : statsWU 289 88 46 = (498150, 82600425, 28460520, 16292252925) := groupStats_289_88_46
private def ivs_g12_1_16 : List AQInterval := [⟨0, 273, 3, 2066983, 3670788, 0, 0, 0⟩, ⟨0, 263, 2, 3670789, 6322995, 119691923612, 118978608048, 0⟩, ⟨0, 271, 2, 6322996, 6560000, 0, 0, 0⟩]
private def mask_g12_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498150, 82600425, 28460520, 16292252925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_16 : checkProfileCanon true 16 12 1 ivs_g12_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_16) (mask := mask_g12_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_17_0 : statsWU 288 88 46 = (496125, 82015200, 28342050, 16123122900) := groupStats_288_88_46
private def ivs_g12_1_17 : List AQInterval := [⟨0, 269, 3, 2198054, 3408674, 0, 0, 0⟩, ⟨0, 256, 2, 3408675, 5557212, 166011547775, 164943796550, 0⟩, ⟨0, 263, 2, 5557213, 6560000, 0, 0, 0⟩]
private def mask_g12_1_17 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 82015200, 28342050, 16123122900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_17 : checkProfileCanon true 17 12 1 ivs_g12_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_17) (mask := mask_g12_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_17_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_18_0 : statsWU 287 88 46 = (494100, 81432000, 28223580, 15955161300) := groupStats_287_88_46
private theorem hst_g12_1_18_11 : statsWU 266 76 42 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_42
private def ivs_g12_1_18 : List AQInterval := [⟨0, 269, 3, 2329125, 2974283, 0, 0, 0⟩, ⟨11, 239, 2, 2974284, 5091369, 48752977097, 48166623966, 0⟩, ⟨11, 255, 2, 5091370, 6560000, 0, 0, 0⟩]
private def mask_g12_1_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494100, 81432000, 28223580, 15955161300)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_18 : checkProfileCanon true 18 12 1 ivs_g12_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_18) (mask := mask_g12_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_18_0.symm | inr hi => subst hi; exact hst_g12_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_19_14 : statsWU 255 67 35 = (264775, 38075835, 11546570, 6593982185) := groupStats_255_67_35
private def ivs_g12_1_19 : List AQInterval := [⟨14, 233, 2, 2460196, 5489272, 49653837700, 49174595838, 0⟩, ⟨14, 242, 2, 5489273, 6560000, 0, 0, 0⟩]
private def mask_g12_1_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264775, 38075835, 11546570, 6593982185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_19 : checkProfileCanon true 19 12 1 ivs_g12_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_19) (mask := mask_g12_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_20_14 : statsWU 254 67 35 = (263585, 37772385, 11493615, 6516602435) := groupStats_254_67_35
private def ivs_g12_1_20 : List AQInterval := [⟨14, 235, 2, 2591267, 5652708, 38607253539, 38184028323, 0⟩, ⟨14, 244, 2, 5652709, 6560000, 0, 0, 0⟩]
private def mask_g12_1_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263585, 37772385, 11493615, 6516602435)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_20 : checkProfileCanon true 20 12 1 ivs_g12_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_20) (mask := mask_g12_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_21_14 : statsWU 253 67 35 = (262395, 37470125, 11440660, 6439828395) := groupStats_253_67_35
private def ivs_g12_1_21 : List AQInterval := [⟨14, 237, 2, 2722338, 5797435, 28782927657, 28405522214, 0⟩, ⟨14, 245, 2, 5797436, 6560000, 0, 0, 0⟩]
private def mask_g12_1_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262395, 37470125, 11440660, 6439828395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_21 : checkProfileCanon true 21 12 1 ivs_g12_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_21) (mask := mask_g12_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_22_14 : statsWU 252 67 35 = (261205, 37169055, 11387705, 6363657685) := groupStats_252_67_35
private def ivs_g12_1_22 : List AQInterval := [⟨14, 239, 2, 2853409, 5927895, 19856792473, 19517685217, 0⟩, ⟨14, 247, 2, 5927896, 6560000, 0, 0, 0⟩]
private def mask_g12_1_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261205, 37169055, 11387705, 6363657685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_22 : checkProfileCanon true 22 12 1 ivs_g12_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_22) (mask := mask_g12_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_23_14 : statsWU 251 67 35 = (260015, 36869175, 11334750, 6288087925) := groupStats_251_67_35
private def ivs_g12_1_23 : List AQInterval := [⟨14, 240, 2, 2984480, 6044958, 7243551067, 6937397995, 0⟩, ⟨14, 249, 2, 6044959, 6560000, 0, 0, 0⟩]
private def mask_g12_1_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260015, 36869175, 11334750, 6288087925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_23 : checkProfileCanon true 23 12 1 ivs_g12_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_23) (mask := mask_g12_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_24_14 : statsWU 250 67 35 = (258825, 36570485, 11281795, 6213116735) := groupStats_250_67_35
private def ivs_g12_1_24 : List AQInterval := [⟨14, 242, 2, 3115551, 6142282, 334040076, 29328150, 0⟩, ⟨14, 252, 2, 6142283, 6560000, 0, 0, 0⟩]
private def mask_g12_1_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258825, 36570485, 11281795, 6213116735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_24 : checkProfileCanon true 24 12 1 ivs_g12_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_24) (mask := mask_g12_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_25_11 : statsWU 259 76 42 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_42
private def ivs_g12_1_25 : List AQInterval := [⟨11, 246, 2, 3246622, 5013672, 56511912299, 55400388396, 0⟩, ⟨11, 260, 2, 5013673, 6560000, 0, 0, 0⟩]
private def mask_g12_1_25 (i : Nat) : Bool := (i == 11)
private def pSt_g12_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_25 : checkProfileCanon true 25 12 1 ivs_g12_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_25) (mask := mask_g12_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_26_11 : statsWU 258 76 42 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_42
private def ivs_g12_1_26 : List AQInterval := [⟨11, 249, 2, 3377693, 5358398, 41497017569, 40656350833, 0⟩, ⟨11, 261, 2, 5358399, 6560000, 0, 0, 0⟩]
private def mask_g12_1_26 (i : Nat) : Bool := (i == 11)
private def pSt_g12_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_26 : checkProfileCanon true 26 12 1 ivs_g12_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_26) (mask := mask_g12_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_27_11 : statsWU 257 76 42 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_42
private def ivs_g12_1_27 : List AQInterval := [⟨11, 251, 2, 3508764, 5590894, 28625997589, 28032855286, 0⟩, ⟨11, 262, 2, 5590895, 6560000, 0, 0, 0⟩]
private def mask_g12_1_27 (i : Nat) : Bool := (i == 11)
private def pSt_g12_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_27 : checkProfileCanon true 27 12 1 ivs_g12_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_27) (mask := mask_g12_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_28_11 : statsWU 256 76 42 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_42
private def ivs_g12_1_28 : List AQInterval := [⟨11, 254, 2, 3639835, 5778874, 22697261021, 22145219086, 0⟩, ⟨11, 263, 2, 5778875, 6560000, 0, 0, 0⟩]
private def mask_g12_1_28 (i : Nat) : Bool := (i == 11)
private def pSt_g12_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_28 : checkProfileCanon true 28 12 1 ivs_g12_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_28) (mask := mask_g12_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_29_11 : statsWU 255 76 42 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_42
private def ivs_g12_1_29 : List AQInterval := [⟨11, 256, 2, 3770906, 5938826, 14110663743, 13645264478, 0⟩, ⟨11, 265, 2, 5938827, 6560000, 0, 0, 0⟩]
private def mask_g12_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_g12_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_29 : checkProfileCanon true 29 12 1 ivs_g12_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_29) (mask := mask_g12_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_30_11 : statsWU 254 76 42 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_42
private def ivs_g12_1_30 : List AQInterval := [⟨11, 257, 2, 3901977, 6074123, 2832345702, 2377968665, 0⟩, ⟨11, 266, 2, 6074124, 6560000, 0, 0, 0⟩]
private def mask_g12_1_30 (i : Nat) : Bool := (i == 11)
private def pSt_g12_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_30 : checkProfileCanon true 30 12 1 ivs_g12_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_30) (mask := mask_g12_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_31_2 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g12_1_31 : List AQInterval := [⟨2, 266, 2, 4033048, 5720707, 100754889185, 98748785929, 0⟩, ⟨2, 269, 2, 5720708, 6560000, 0, 0, 0⟩]
private def mask_g12_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_31 : checkProfileCanon true 31 12 1 ivs_g12_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_31) (mask := mask_g12_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_32_2 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g12_1_32 : List AQInterval := [⟨2, 269, 2, 4164119, 6087754, 70530752030, 69806870094, 0⟩, ⟨2, 270, 2, 6087755, 6560000, 0, 0, 0⟩]
private def mask_g12_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_32 : checkProfileCanon true 32 12 1 ivs_g12_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_32) (mask := mask_g12_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_33_2 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g12_1_33 : List AQInterval := [⟨2, 272, 2, 4295190, 6314066, 55963658626, 55344361971, 0⟩, ⟨2, 271, 2, 6314067, 6560000, 0, 0, 0⟩]
private def mask_g12_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_33 : checkProfileCanon true 33 12 1 ivs_g12_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_33) (mask := mask_g12_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_34_2 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g12_1_34 : List AQInterval := [⟨2, 274, 2, 4426261, 6499286, 37731042146, 37194657883, 0⟩, ⟨2, 272, 2, 6499287, 6560000, 0, 0, 0⟩]
private def mask_g12_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_34 : checkProfileCanon true 34 12 1 ivs_g12_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_34) (mask := mask_g12_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_35_2 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private def ivs_g12_1_35 : List AQInterval := [⟨2, 273, 2, 4557332, 6560000, 5188511034, 4722631778, 0⟩]
private def mask_g12_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_35 : checkProfileCanon true 35 12 1 ivs_g12_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_35) (mask := mask_g12_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_36_2 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_42
private def ivs_g12_1_36 : List AQInterval := [⟨2, 274, 2, 4688403, 6560000, 0, 0, 0⟩]
private def mask_g12_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_36 : checkProfileCanon true 36 12 1 ivs_g12_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_36) (mask := mask_g12_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_37_2 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_42
private def ivs_g12_1_37 : List AQInterval := [⟨2, 275, 2, 4819474, 6560000, 0, 0, 0⟩]
private def mask_g12_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_37 : checkProfileCanon true 37 12 1 ivs_g12_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_37) (mask := mask_g12_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_38_2 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_42
private def ivs_g12_1_38 : List AQInterval := [⟨2, 276, 2, 4950545, 6560000, 0, 0, 0⟩]
private def mask_g12_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_38 : checkProfileCanon true 38 12 1 ivs_g12_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_38) (mask := mask_g12_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_39_2 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_42
private def ivs_g12_1_39 : List AQInterval := [⟨2, 278, 2, 5081616, 6560000, 0, 0, 0⟩]
private def mask_g12_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381423, 57252482, 20039201, 10207713502)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_39 : checkProfileCanon true 39 12 1 ivs_g12_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_39) (mask := mask_g12_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_40_2 : statsWU 260 81 42 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_42
private def ivs_g12_1_40 : List AQInterval := [⟨2, 281, 2, 5212687, 6560000, 0, 0, 0⟩]
private def mask_g12_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (379701, 56803040, 19946500, 10090409140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_40 : checkProfileCanon true 40 12 1 ivs_g12_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_40) (mask := mask_g12_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_41_0 : statsWU 264 88 46 = (447525, 68577300, 25498770, 12405214800) := groupStats_264_88_46
private def ivs_g12_1_41 : List AQInterval := [⟨0, 277, 2, 5343758, 6560000, 0, 0, 0⟩]
private def mask_g12_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447525, 68577300, 25498770, 12405214800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_41 : checkProfileCanon true 41 12 1 ivs_g12_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_41) (mask := mask_g12_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_41_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_42_0 : statsWU 263 88 46 = (445500, 68042700, 25380300, 12264080400) := groupStats_263_88_46
private def ivs_g12_1_42 : List AQInterval := [⟨0, 278, 2, 5474829, 6560000, 0, 0, 0⟩]
private def mask_g12_1_42 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445500, 68042700, 25380300, 12264080400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_42 : checkProfileCanon true 42 12 1 ivs_g12_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_42) (mask := mask_g12_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_42_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_43_0 : statsWU 262 88 46 = (443475, 67510125, 25261830, 12124013175) := groupStats_262_88_46
private def ivs_g12_1_43 : List AQInterval := [⟨0, 280, 2, 5605900, 6560000, 0, 0, 0⟩]
private def mask_g12_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443475, 67510125, 25261830, 12124013175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_43 : checkProfileCanon true 43 12 1 ivs_g12_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_43) (mask := mask_g12_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_44_0 : statsWU 261 88 46 = (441450, 66979575, 25143360, 11985009075) := groupStats_261_88_46
private def ivs_g12_1_44 : List AQInterval := [⟨0, 281, 2, 5736971, 6560000, 0, 0, 0⟩]
private def mask_g12_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441450, 66979575, 25143360, 11985009075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_44 : checkProfileCanon true 44 12 1 ivs_g12_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_44) (mask := mask_g12_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_45_0 : statsWU 260 88 46 = (439425, 66451050, 25024890, 11847064050) := groupStats_260_88_46
private def ivs_g12_1_45 : List AQInterval := [⟨0, 285, 2, 5868042, 6560000, 0, 0, 0⟩]
private def mask_g12_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439425, 66451050, 25024890, 11847064050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_45 : checkProfileCanon true 45 12 1 ivs_g12_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_45) (mask := mask_g12_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_46_0 : statsWU 259 88 46 = (437400, 65924550, 24906420, 11710174050) := groupStats_259_88_46
private def ivs_g12_1_46 : List AQInterval := [⟨0, 291, 2, 5999113, 6560000, 0, 0, 0⟩]
private def mask_g12_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437400, 65924550, 24906420, 11710174050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_46 : checkProfileCanon true 46 12 1 ivs_g12_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_46) (mask := mask_g12_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_46_0.symm)
    (by decide +kernel)

theorem groupHi_12_1_ok (d : Nat) (hd1 : 11 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 1 ivs = true := by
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
  | 9 => omega
  | 10 => omega
  | 11 => exact ⟨ivs_g12_1_11, hpr_g12_1_11⟩
  | 12 => exact ⟨ivs_g12_1_12, hpr_g12_1_12⟩
  | 13 => exact ⟨ivs_g12_1_13, hpr_g12_1_13⟩
  | 14 => exact ⟨ivs_g12_1_14, hpr_g12_1_14⟩
  | 15 => exact ⟨ivs_g12_1_15, hpr_g12_1_15⟩
  | 16 => exact ⟨ivs_g12_1_16, hpr_g12_1_16⟩
  | 17 => exact ⟨ivs_g12_1_17, hpr_g12_1_17⟩
  | 18 => exact ⟨ivs_g12_1_18, hpr_g12_1_18⟩
  | 19 => exact ⟨ivs_g12_1_19, hpr_g12_1_19⟩
  | 20 => exact ⟨ivs_g12_1_20, hpr_g12_1_20⟩
  | 21 => exact ⟨ivs_g12_1_21, hpr_g12_1_21⟩
  | 22 => exact ⟨ivs_g12_1_22, hpr_g12_1_22⟩
  | 23 => exact ⟨ivs_g12_1_23, hpr_g12_1_23⟩
  | 24 => exact ⟨ivs_g12_1_24, hpr_g12_1_24⟩
  | 25 => exact ⟨ivs_g12_1_25, hpr_g12_1_25⟩
  | 26 => exact ⟨ivs_g12_1_26, hpr_g12_1_26⟩
  | 27 => exact ⟨ivs_g12_1_27, hpr_g12_1_27⟩
  | 28 => exact ⟨ivs_g12_1_28, hpr_g12_1_28⟩
  | 29 => exact ⟨ivs_g12_1_29, hpr_g12_1_29⟩
  | 30 => exact ⟨ivs_g12_1_30, hpr_g12_1_30⟩
  | 31 => exact ⟨ivs_g12_1_31, hpr_g12_1_31⟩
  | 32 => exact ⟨ivs_g12_1_32, hpr_g12_1_32⟩
  | 33 => exact ⟨ivs_g12_1_33, hpr_g12_1_33⟩
  | 34 => exact ⟨ivs_g12_1_34, hpr_g12_1_34⟩
  | 35 => exact ⟨ivs_g12_1_35, hpr_g12_1_35⟩
  | 36 => exact ⟨ivs_g12_1_36, hpr_g12_1_36⟩
  | 37 => exact ⟨ivs_g12_1_37, hpr_g12_1_37⟩
  | 38 => exact ⟨ivs_g12_1_38, hpr_g12_1_38⟩
  | 39 => exact ⟨ivs_g12_1_39, hpr_g12_1_39⟩
  | 40 => exact ⟨ivs_g12_1_40, hpr_g12_1_40⟩
  | 41 => exact ⟨ivs_g12_1_41, hpr_g12_1_41⟩
  | 42 => exact ⟨ivs_g12_1_42, hpr_g12_1_42⟩
  | 43 => exact ⟨ivs_g12_1_43, hpr_g12_1_43⟩
  | 44 => exact ⟨ivs_g12_1_44, hpr_g12_1_44⟩
  | 45 => exact ⟨ivs_g12_1_45, hpr_g12_1_45⟩
  | 46 => exact ⟨ivs_g12_1_46, hpr_g12_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
