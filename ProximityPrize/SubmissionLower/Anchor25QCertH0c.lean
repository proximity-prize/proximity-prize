import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g2_1_c_2 := baseRank_69_30
private abbrev pT_g2_1_c_2 := tailRank_69_30
private theorem hpT_g2_1_c_2 : buildWUTables 69 30 = (pB_g2_1_c_2, pT_g2_1_c_2) := rank_eq_69_30
private abbrev pB_g2_1_c_8 := baseRank_86_42
private abbrev pT_g2_1_c_8 := tailRank_86_42
private theorem hpT_g2_1_c_8 : buildWUTables 86 42 = (pB_g2_1_c_8, pT_g2_1_c_8) := rank_eq_86_42
private abbrev pB_g2_1_c_9 := baseRank_102_48
private abbrev pT_g2_1_c_9 := tailRank_102_48
private theorem hpT_g2_1_c_9 : buildWUTables 102 48 = (pB_g2_1_c_9, pT_g2_1_c_9) := rank_eq_102_48
private abbrev pB_g2_1_c_10 := baseRank_106_48
private abbrev pT_g2_1_c_10 := tailRank_106_48
private theorem hpT_g2_1_c_10 : buildWUTables 106 48 = (pB_g2_1_c_10, pT_g2_1_c_10) := rank_eq_106_48
private abbrev pB_g2_1_c_12 := baseRank_98_46
private abbrev pT_g2_1_c_12 := tailRank_98_46
private theorem hpT_g2_1_c_12 : buildWUTables 98 46 = (pB_g2_1_c_12, pT_g2_1_c_12) := rank_eq_98_46
private abbrev pB_g2_1_c_26 := baseRank_146_67
private abbrev pT_g2_1_c_26 := tailRank_146_67
private theorem hpT_g2_1_c_26 : buildWUTables 146 67 = (pB_g2_1_c_26, pT_g2_1_c_26) := rank_eq_146_67
private abbrev pB_g2_1_c_34 := baseRank_184_83
private abbrev pT_g2_1_c_34 := tailRank_184_83
private theorem hpT_g2_1_c_34 : buildWUTables 184 83 = (pB_g2_1_c_34, pT_g2_1_c_34) := rank_eq_184_83
private def pTbl_g2_1_c (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g2_1_c_2, pT_g2_1_c_2)
  | 8 => (pB_g2_1_c_8, pT_g2_1_c_8)
  | 9 => (pB_g2_1_c_9, pT_g2_1_c_9)
  | 10 => (pB_g2_1_c_10, pT_g2_1_c_10)
  | 12 => (pB_g2_1_c_12, pT_g2_1_c_12)
  | 26 => (pB_g2_1_c_26, pT_g2_1_c_26)
  | 34 => (pB_g2_1_c_34, pT_g2_1_c_34)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_c_8_10 : statsWU 291 106 48 = (690949, 118134933, 47102083, 23655581481) := groupStats_291_106_48
private theorem hst_g2_1_c_8_26 : statsWU 384 146 67 = (1697280, 385330160, 159416752, 102024745200) := groupStats_384_146_67
private theorem hst_g2_1_c_8_34 : statsWU 484 184 83 = (3367224, 963528006, 398242782, 321488896554) := groupStats_484_184_83
private def ivs_g2_1_c_8 : List AQInterval := [⟨34, 506, 24, 1052292, 1108047, 854291306329, 816332794481, 0⟩, ⟨26, 403, 18, 1108048, 1454638, 94093061520, 81560507277, 0⟩, ⟨26, 394, 13, 1454639, 1982381, 1098916978177, 1086860803119, 0⟩, ⟨10, 217, 2, 1982382, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_8 (i : Nat) : Bool := (i == 10) || ((i == 26) || ((i == 34)))
private def pSt_g2_1_c_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (690949, 118134933, 47102083, 23655581481)
  | 26 => (1697280, 385330160, 159416752, 102024745200)
  | 34 => (3367224, 963528006, 398242782, 321488896554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_8 : checkProfileCanon true 8 2 1 ivs_g2_1_c_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_8) (mask := mask_g2_1_c_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_c_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_c_26.symm | inr hi => subst hi; exact hpT_g2_1_c_34.symm)
    (by intro i hi; unfold mask_g2_1_c_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_c_8_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_c_8_26.symm | inr hi => subst hi; exact hst_g2_1_c_8_34.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_9_9 : statsWU 293 102 48 = (654885, 112031150, 43135435, 22535072560) := groupStats_293_102_48
private def ivs_g2_1_c_9 : List AQInterval := [⟨9, 306, 13, 1183363, 1435313, 64197780278, 60499932602, 0⟩, ⟨9, 299, 10, 1435314, 1874306, 169682518635, 166959615757, 0⟩, ⟨9, 195, 0, 1874307, 4490000, 1297546293897, 1298462502488, 0⟩]
private def mask_g2_1_c_9 (i : Nat) : Bool := (i == 9)
private def pSt_g2_1_c_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (654885, 112031150, 43135435, 22535072560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_9 : checkProfileCanon true 9 2 1 ivs_g2_1_c_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_9) (mask := mask_g2_1_c_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_9.symm)
    (by intro i hi; unfold mask_g2_1_c_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_9_9.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_10_12 : statsWU 295 98 46 = (615277, 105307025, 38986594, 21279922993) := groupStats_295_98_46
private def ivs_g2_1_c_10 : List AQInterval := [⟨12, 307, 12, 1314434, 1561936, 12520218888, 9440143066, 0⟩, ⟨12, 308, 10, 1561937, 1994781, 37345730889, 34803052861, 0⟩, ⟨12, 199, 0, 1994782, 4490000, 1375975823117, 1376308450418, 0⟩]
private def mask_g2_1_c_10 (i : Nat) : Bool := (i == 12)
private def pSt_g2_1_c_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (615277, 105307025, 38986594, 21279922993)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_10 : checkProfileCanon true 10 2 1 ivs_g2_1_c_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_10) (mask := mask_g2_1_c_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_12.symm)
    (by intro i hi; unfold mask_g2_1_c_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_10_12.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_11_9 : statsWU 291 102 48 = (649495, 110454575, 42770385, 22073923025) := groupStats_291_102_48
private def ivs_g2_1_c_11 : List AQInterval := [⟨9, 311, 11, 1445505, 1836775, 44632996762, 41582666623, 0⟩, ⟨9, 302, 8, 1836776, 2448216, 288420969779, 284459038408, 0⟩, ⟨9, 187, 0, 2448217, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_11 (i : Nat) : Bool := (i == 9)
private def pSt_g2_1_c_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (649495, 110454575, 42770385, 22073923025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_11 : checkProfileCanon true 11 2 1 ivs_g2_1_c_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_11) (mask := mask_g2_1_c_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_9.symm)
    (by intro i hi; unfold mask_g2_1_c_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_11_9.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_12_2 : statsWU 198 69 30 = (203980, 23580460, 9016660, 3207570000) := groupStats_198_69_30
private def ivs_g2_1_c_12 : List AQInterval := [⟨2, 215, 7, 1576576, 1870636, 47216138101, 46551543431, 0⟩, ⟨2, 217, 6, 1870637, 2385311, 26541663082, 25695571682, 0⟩, ⟨2, 137, 0, 2385312, 4490000, 395690591806, 395820016734, 0⟩]
private def mask_g2_1_c_12 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_c_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203980, 23580460, 9016660, 3207570000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_12 : checkProfileCanon true 12 2 1 ivs_g2_1_c_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_12) (mask := mask_g2_1_c_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_2.symm)
    (by intro i hi; unfold mask_g2_1_c_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_12_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_13_2 : statsWU 197 69 30 = (202740, 23334940, 8960240, 3158957040) := groupStats_197_69_30
private def ivs_g2_1_c_13 : List AQInterval := [⟨2, 224, 7, 1707647, 2083152, 17551511945, 16894510652, 0⟩, ⟨2, 211, 5, 2083153, 2717950, 54891526304, 54350764874, 0⟩, ⟨2, 132, 0, 2717951, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_13 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_c_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202740, 23334940, 8960240, 3158957040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_13 : checkProfileCanon true 13 2 1 ivs_g2_1_c_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_13) (mask := mask_g2_1_c_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_2.symm)
    (by intro i hi; unfold mask_g2_1_c_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_13_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_14_2 : statsWU 196 69 30 = (201500, 23090660, 8903820, 3110833880) := groupStats_196_69_30
private def ivs_g2_1_c_14 : List AQInterval := [⟨2, 216, 6, 1838718, 2278893, 47942062550, 47391766960, 0⟩, ⟨2, 201, 4, 2278894, 2998788, 114038247716, 113525411061, 0⟩, ⟨2, 128, 0, 2998789, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_14 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_c_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201500, 23090660, 8903820, 3110833880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_14 : checkProfileCanon true 14 2 1 ivs_g2_1_c_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_14) (mask := mask_g2_1_c_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_2.symm)
    (by intro i hi; unfold mask_g2_1_c_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_14_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_15_2 : statsWU 195 69 30 = (200260, 22847620, 8847400, 3063198040) := groupStats_195_69_30
private def ivs_g2_1_c_15 : List AQInterval := [⟨2, 222, 6, 1969789, 2466359, 10322605689, 9775261542, 0⟩, ⟨2, 188, 3, 2466360, 3303692, 182187637604, 181005619925, 0⟩, ⟨2, 124, 0, 3303693, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_15 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_c_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200260, 22847620, 8847400, 3063198040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_15 : checkProfileCanon true 15 2 1 ivs_g2_1_c_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_15) (mask := mask_g2_1_c_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_2.symm)
    (by intro i hi; unfold mask_g2_1_c_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_15_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_16_8 : statsWU 268 86 42 = (437310, 67689525, 24370336, 12409030515) := groupStats_268_86_42
private def ivs_g2_1_c_16 : List AQInterval := [⟨8, 295, 8, 2100860, 2454392, 18634778852, 17094487187, 0⟩, ⟨8, 285, 6, 2454393, 3217281, 61031583538, 59645715809, 0⟩, ⟨8, 174, 0, 3217282, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_16 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (437310, 67689525, 24370336, 12409030515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_16 : checkProfileCanon true 16 2 1 ivs_g2_1_c_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_16) (mask := mask_g2_1_c_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_16_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_17_8 : statsWU 267 86 42 = (435375, 67170945, 24259740, 12270051075) := groupStats_267_86_42
private def ivs_g2_1_c_17 : List AQInterval := [⟨8, 285, 7, 2231931, 2608826, 47253548192, 46021959616, 0⟩, ⟨8, 292, 6, 2608827, 3428758, 37146731350, 36006115993, 0⟩, ⟨8, 174, 0, 3428759, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_17 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (435375, 67170945, 24259740, 12270051075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_17 : checkProfileCanon true 17 2 1 ivs_g2_1_c_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_17) (mask := mask_g2_1_c_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_17_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_18_8 : statsWU 266 86 42 = (433440, 66654300, 24149144, 12132106860) := groupStats_266_86_42
private def ivs_g2_1_c_18 : List AQInterval := [⟨8, 294, 7, 2363002, 2848478, 19619803072, 18311227806, 0⟩, ⟨8, 281, 5, 2848479, 3821059, 64624642045, 63215994431, 0⟩, ⟨8, 174, 0, 3821060, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_18 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (433440, 66654300, 24149144, 12132106860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_18 : checkProfileCanon true 18 2 1 ivs_g2_1_c_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_18) (mask := mask_g2_1_c_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_18_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_19_8 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) := groupStats_265_86_42
private def ivs_g2_1_c_19 : List AQInterval := [⟨8, 302, 7, 2494073, 3040099, 0, 0, 0⟩, ⟨8, 265, 4, 3040100, 4134793, 126473800674, 125550598295, 0⟩, ⟨8, 174, 0, 4134794, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_19 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_19 : checkProfileCanon true 19 2 1 ivs_g2_1_c_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_19) (mask := mask_g2_1_c_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_19_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_20_8 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) := groupStats_264_86_42
private def ivs_g2_1_c_20 : List AQInterval := [⟨8, 310, 7, 2625144, 3177907, 5845390771, 4372332882, 0⟩, ⟨8, 269, 4, 3177908, 4326923, 107274419561, 106367632026, 0⟩, ⟨8, 174, 0, 4326924, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_20 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_20 : checkProfileCanon true 20 2 1 ivs_g2_1_c_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_20) (mask := mask_g2_1_c_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_20_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_21_8 : statsWU 263 86 42 = (427635, 65115975, 23817356, 11724446865) := groupStats_263_86_42
private def ivs_g2_1_c_21 : List AQInterval := [⟨8, 296, 6, 2756215, 3390306, 51486769642, 49746858231, 0⟩, ⟨8, 245, 3, 3390307, 4490000, 124377124099, 123870787746, 0⟩]
private def mask_g2_1_c_21 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427635, 65115975, 23817356, 11724446865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_21 : checkProfileCanon true 21 2 1 ivs_g2_1_c_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_21) (mask := mask_g2_1_c_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_21_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_22_8 : statsWU 262 86 42 = (425700, 64607070, 23706760, 11590604850) := groupStats_262_86_42
private def ivs_g2_1_c_22 : List AQInterval := [⟨8, 302, 6, 2887286, 3581533, 20654971476, 19481327986, 0⟩, ⟨8, 228, 2, 3581534, 4490000, 277852796736, 277342967681, 0⟩]
private def mask_g2_1_c_22 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425700, 64607070, 23706760, 11590604850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_22 : checkProfileCanon true 22 2 1 ivs_g2_1_c_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_22) (mask := mask_g2_1_c_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_22_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_23_8 : statsWU 261 86 42 = (423765, 64100100, 23596164, 11457778710) := groupStats_261_86_42
private def ivs_g2_1_c_23 : List AQInterval := [⟨8, 309, 6, 3018357, 3753425, 12207573408, 8392877114, 0⟩, ⟨8, 226, 2, 3753426, 4490000, 241180152224, 240797193130, 0⟩]
private def mask_g2_1_c_23 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423765, 64100100, 23596164, 11457778710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_23 : checkProfileCanon true 23 2 1 ivs_g2_1_c_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_23) (mask := mask_g2_1_c_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_23_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_24_8 : statsWU 260 86 42 = (421830, 63595065, 23485568, 11325964575) := groupStats_260_86_42
private def ivs_g2_1_c_24 : List AQInterval := [⟨8, 315, 6, 3149428, 3875582, 7664366952, 6392442094, 0⟩, ⟨8, 227, 2, 3875583, 4490000, 252745731854, 252100783983, 0⟩]
private def mask_g2_1_c_24 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421830, 63595065, 23485568, 11325964575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_24 : checkProfileCanon true 24 2 1 ivs_g2_1_c_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_24) (mask := mask_g2_1_c_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_24_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_25_8 : statsWU 259 86 42 = (419895, 63091965, 23374972, 11195158575) := groupStats_259_86_42
private def ivs_g2_1_c_25 : List AQInterval := [⟨8, 295, 5, 3280499, 4096519, 58963179551, 57557642948, 0⟩, ⟨8, 226, 2, 4096520, 4490000, 211207964786, 210951858598, 0⟩]
private def mask_g2_1_c_25 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419895, 63091965, 23374972, 11195158575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_25 : checkProfileCanon true 25 2 1 ivs_g2_1_c_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_25) (mask := mask_g2_1_c_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_25_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_26_8 : statsWU 258 86 42 = (417960, 62590800, 23264376, 11065356840) := groupStats_258_86_42
private def ivs_g2_1_c_26 : List AQInterval := [⟨8, 301, 5, 3411570, 4305183, 41010772443, 39716673467, 0⟩, ⟨8, 209, 1, 4305184, 4490000, 336877660712, 336764533266, 0⟩]
private def mask_g2_1_c_26 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417960, 62590800, 23264376, 11065356840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_26 : checkProfileCanon true 26 2 1 ivs_g2_1_c_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_26) (mask := mask_g2_1_c_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_26_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_27_8 : statsWU 257 86 42 = (416025, 62091570, 23153780, 10936555500) := groupStats_257_86_42
private def ivs_g2_1_c_27 : List AQInterval := [⟨8, 306, 5, 3542641, 4485608, 18629540544, 17644708150, 0⟩, ⟨8, 208, 1, 4485609, 4490000, 307033800499, 306925539524, 0⟩]
private def mask_g2_1_c_27 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416025, 62091570, 23153780, 10936555500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_27 : checkProfileCanon true 27 2 1 ivs_g2_1_c_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_27) (mask := mask_g2_1_c_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_27_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_28_8 : statsWU 256 86 42 = (414090, 61594275, 23043184, 10808750685) := groupStats_256_86_42
private def ivs_g2_1_c_28 : List AQInterval := [⟨8, 307, 5, 3673712, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_28 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414090, 61594275, 23043184, 10808750685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_28 : checkProfileCanon true 28 2 1 ivs_g2_1_c_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_28) (mask := mask_g2_1_c_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_28_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_29_8 : statsWU 255 86 42 = (412155, 61098915, 22932588, 10681938525) := groupStats_255_86_42
private def ivs_g2_1_c_29 : List AQInterval := [⟨8, 277, 4, 3804783, 4490000, 17603789872, 16861205205, 0⟩]
private def mask_g2_1_c_29 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412155, 61098915, 22932588, 10681938525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_29 : checkProfileCanon true 29 2 1 ivs_g2_1_c_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_29) (mask := mask_g2_1_c_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_29_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_30_8 : statsWU 254 86 42 = (410220, 60605490, 22821992, 10556115150) := groupStats_254_86_42
private def ivs_g2_1_c_30 : List AQInterval := [⟨8, 277, 4, 3935854, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_30 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410220, 60605490, 22821992, 10556115150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_30 : checkProfileCanon true 30 2 1 ivs_g2_1_c_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_30) (mask := mask_g2_1_c_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_30_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_31_8 : statsWU 253 86 42 = (408285, 60114000, 22711396, 10431276690) := groupStats_253_86_42
private def ivs_g2_1_c_31 : List AQInterval := [⟨8, 278, 4, 4066925, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_31 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408285, 60114000, 22711396, 10431276690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_31 : checkProfileCanon true 31 2 1 ivs_g2_1_c_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_31) (mask := mask_g2_1_c_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_31_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_32_8 : statsWU 252 86 42 = (406350, 59624445, 22600800, 10307419275) := groupStats_252_86_42
private def ivs_g2_1_c_32 : List AQInterval := [⟨8, 279, 4, 4197996, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_32 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_c_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (406350, 59624445, 22600800, 10307419275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_32 : checkProfileCanon true 32 2 1 ivs_g2_1_c_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_32) (mask := mask_g2_1_c_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_8.symm)
    (by intro i hi; unfold mask_g2_1_c_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_32_8.symm)
    (by decide +kernel)

theorem groupHi_2_1_c_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_c_8, hpr_g2_1_c_8⟩
  | 9 => exact ⟨ivs_g2_1_c_9, hpr_g2_1_c_9⟩
  | 10 => exact ⟨ivs_g2_1_c_10, hpr_g2_1_c_10⟩
  | 11 => exact ⟨ivs_g2_1_c_11, hpr_g2_1_c_11⟩
  | 12 => exact ⟨ivs_g2_1_c_12, hpr_g2_1_c_12⟩
  | 13 => exact ⟨ivs_g2_1_c_13, hpr_g2_1_c_13⟩
  | 14 => exact ⟨ivs_g2_1_c_14, hpr_g2_1_c_14⟩
  | 15 => exact ⟨ivs_g2_1_c_15, hpr_g2_1_c_15⟩
  | 16 => exact ⟨ivs_g2_1_c_16, hpr_g2_1_c_16⟩
  | 17 => exact ⟨ivs_g2_1_c_17, hpr_g2_1_c_17⟩
  | 18 => exact ⟨ivs_g2_1_c_18, hpr_g2_1_c_18⟩
  | 19 => exact ⟨ivs_g2_1_c_19, hpr_g2_1_c_19⟩
  | 20 => exact ⟨ivs_g2_1_c_20, hpr_g2_1_c_20⟩
  | 21 => exact ⟨ivs_g2_1_c_21, hpr_g2_1_c_21⟩
  | 22 => exact ⟨ivs_g2_1_c_22, hpr_g2_1_c_22⟩
  | 23 => exact ⟨ivs_g2_1_c_23, hpr_g2_1_c_23⟩
  | 24 => exact ⟨ivs_g2_1_c_24, hpr_g2_1_c_24⟩
  | 25 => exact ⟨ivs_g2_1_c_25, hpr_g2_1_c_25⟩
  | 26 => exact ⟨ivs_g2_1_c_26, hpr_g2_1_c_26⟩
  | 27 => exact ⟨ivs_g2_1_c_27, hpr_g2_1_c_27⟩
  | 28 => exact ⟨ivs_g2_1_c_28, hpr_g2_1_c_28⟩
  | 29 => exact ⟨ivs_g2_1_c_29, hpr_g2_1_c_29⟩
  | 30 => exact ⟨ivs_g2_1_c_30, hpr_g2_1_c_30⟩
  | 31 => exact ⟨ivs_g2_1_c_31, hpr_g2_1_c_31⟩
  | 32 => exact ⟨ivs_g2_1_c_32, hpr_g2_1_c_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
