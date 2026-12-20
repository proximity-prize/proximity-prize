import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g16_7_5 := baseRank_72_36
private abbrev pT_g16_7_5 := tailRank_72_36
private theorem hpT_g16_7_5 : buildWUTables 72 36 = (pB_g16_7_5, pT_g16_7_5) := rank_eq_72_36
private abbrev pB_g16_7_15 := baseRank_49_22
private abbrev pT_g16_7_15 := tailRank_49_22
private theorem hpT_g16_7_15 : buildWUTables 49 22 = (pB_g16_7_15, pT_g16_7_15) := rank_eq_49_22
private abbrev pB_g16_7_17 := baseRank_53_24
private abbrev pT_g16_7_17 := tailRank_53_24
private theorem hpT_g16_7_17 : buildWUTables 53 24 = (pB_g16_7_17, pT_g16_7_17) := rank_eq_53_24
private abbrev pB_g16_7_36 := baseRank_84_40
private abbrev pT_g16_7_36 := tailRank_84_40
private theorem hpT_g16_7_36 : buildWUTables 84 40 = (pB_g16_7_36, pT_g16_7_36) := rank_eq_84_40
private abbrev pB_g16_7_39 := baseRank_47_21
private abbrev pT_g16_7_39 := tailRank_47_21
private theorem hpT_g16_7_39 : buildWUTables 47 21 = (pB_g16_7_39, pT_g16_7_39) := rank_eq_47_21
private abbrev pB_g16_7_51 := baseRank_77_36
private abbrev pT_g16_7_51 := tailRank_77_36
private theorem hpT_g16_7_51 : buildWUTables 77 36 = (pB_g16_7_51, pT_g16_7_51) := rank_eq_77_36
private abbrev pB_g16_7_55 := baseRank_55_24
private abbrev pT_g16_7_55 := tailRank_55_24
private theorem hpT_g16_7_55 : buildWUTables 55 24 = (pB_g16_7_55, pT_g16_7_55) := rank_eq_55_24
private abbrev pB_g16_7_56 := baseRank_42_18
private abbrev pT_g16_7_56 := tailRank_42_18
private theorem hpT_g16_7_56 : buildWUTables 42 18 = (pB_g16_7_56, pT_g16_7_56) := rank_eq_42_18
private abbrev pB_g16_7_70 := baseRank_106_49
private abbrev pT_g16_7_70 := tailRank_106_49
private theorem hpT_g16_7_70 : buildWUTables 106 49 = (pB_g16_7_70, pT_g16_7_70) := rank_eq_106_49
private abbrev pB_g16_7_85 := baseRank_59_27
private abbrev pT_g16_7_85 := tailRank_59_27
private theorem hpT_g16_7_85 : buildWUTables 59 27 = (pB_g16_7_85, pT_g16_7_85) := rank_eq_59_27
private def pTbl_g16_7 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g16_7_5, pT_g16_7_5)
  | 15 => (pB_g16_7_15, pT_g16_7_15)
  | 17 => (pB_g16_7_17, pT_g16_7_17)
  | 36 => (pB_g16_7_36, pT_g16_7_36)
  | 39 => (pB_g16_7_39, pT_g16_7_39)
  | 51 => (pB_g16_7_51, pT_g16_7_51)
  | 55 => (pB_g16_7_55, pT_g16_7_55)
  | 56 => (pB_g16_7_56, pT_g16_7_56)
  | 70 => (pB_g16_7_70, pT_g16_7_70)
  | 85 => (pB_g16_7_85, pT_g16_7_85)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g16_7_9_51 : statsWU 291 77 36 = (393939, 64698718, 19713563, 12786690658) := groupStats_291_77_36
private def ivs_g16_7_9 : List AQInterval := [⟨51, 245, 2, 1135046, 3865043, 52016051637, 51250178485, 0⟩, ⟨51, 218, 1, 3865044, 6950000, 117241612992, 117099358083, 0⟩]
private def mask_g16_7_9 (i : Nat) : Bool := (i == 51)
private def pSt_g16_7_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393939, 64698718, 19713563, 12786690658)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_9 : checkProfileCanon true 9 16 7 ivs_g16_7_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_9) (mask := mask_g16_7_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_51.symm)
    (by intro i hi; unfold mask_g16_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_9_51.symm)
    (by decide +kernel)

private theorem hst_g16_7_10_56 : statsWU 170 42 18 = (71250, 6784900, 1927550, 782607150) := groupStats_170_42_18
private def ivs_g16_7_10 : List AQInterval := [⟨56, 142, 1, 1266117, 2879561, 16431594295, 16215028707, 0⟩, ⟨56, 152, 1, 2879562, 4795530, 0, 0, 0⟩, ⟨56, 113, 0, 4795531, 6950000, 0, 0, 0⟩]
private def mask_g16_7_10 (i : Nat) : Bool := (i == 56)
private def pSt_g16_7_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (71250, 6784900, 1927550, 782607150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_10 : checkProfileCanon true 10 16 7 ivs_g16_7_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_10) (mask := mask_g16_7_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_56.symm)
    (by intro i hi; unfold mask_g16_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_10_56.symm)
    (by decide +kernel)

private theorem hst_g16_7_11_56 : statsWU 169 42 18 = (70775, 6704150, 1914440, 768879650) := groupStats_169_42_18
private def ivs_g16_7_11 : List AQInterval := [⟨56, 144, 1, 1397188, 3229787, 13432372033, 13319787831, 0⟩, ⟨56, 154, 1, 3229788, 4824266, 0, 0, 0⟩, ⟨56, 116, 0, 4824267, 6950000, 0, 0, 0⟩]
private def mask_g16_7_11 (i : Nat) : Bool := (i == 56)
private def pSt_g16_7_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70775, 6704150, 1914440, 768879650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_11 : checkProfileCanon true 11 16 7 ivs_g16_7_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_11) (mask := mask_g16_7_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_56.symm)
    (by intro i hi; unfold mask_g16_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_11_56.symm)
    (by decide +kernel)

private theorem hst_g16_7_12_56 : statsWU 168 42 18 = (70300, 6623875, 1901330, 755313175) := groupStats_168_42_18
private def ivs_g16_7_12 : List AQInterval := [⟨56, 145, 1, 1528259, 3432153, 10797337957, 10698325234, 0⟩, ⟨56, 155, 1, 3432154, 4772327, 0, 0, 0⟩, ⟨56, 118, 0, 4772328, 6950000, 62228632678, 62268372370, 0⟩]
private def mask_g16_7_12 (i : Nat) : Bool := (i == 56)
private def pSt_g16_7_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70300, 6623875, 1901330, 755313175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_12 : checkProfileCanon true 12 16 7 ivs_g16_7_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_12) (mask := mask_g16_7_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_56.symm)
    (by intro i hi; unfold mask_g16_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_12_56.symm)
    (by decide +kernel)

private theorem hst_g16_7_13_56 : statsWU 167 42 18 = (69825, 6544075, 1888220, 741906775) := groupStats_167_42_18
private def ivs_g16_7_13 : List AQInterval := [⟨56, 146, 1, 1659330, 3598128, 8508206852, 8420211367, 0⟩, ⟨56, 155, 1, 3598129, 4681174, 0, 0, 0⟩, ⟨56, 121, 0, 4681175, 6950000, 76054338231, 76054770567, 0⟩]
private def mask_g16_7_13 (i : Nat) : Bool := (i == 56)
private def pSt_g16_7_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (69825, 6544075, 1888220, 741906775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_13 : checkProfileCanon true 13 16 7 ivs_g16_7_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_13) (mask := mask_g16_7_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_56.symm)
    (by intro i hi; unfold mask_g16_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_13_56.symm)
    (by decide +kernel)

private theorem hst_g16_7_14_51 : statsWU 286 77 36 = (386169, 62453188, 19316738, 12137716948) := groupStats_286_77_36
private def ivs_g16_7_14 : List AQInterval := [⟨51, 253, 2, 1790401, 4515996, 946557290, 384008306, 0⟩, ⟨51, 222, 1, 4515997, 6950000, 108103067717, 107925790203, 0⟩]
private def mask_g16_7_14 (i : Nat) : Bool := (i == 51)
private def pSt_g16_7_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386169, 62453188, 19316738, 12137716948)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_14 : checkProfileCanon true 14 16 7 ivs_g16_7_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_14) (mask := mask_g16_7_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_51.symm)
    (by intro i hi; unfold mask_g16_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_14_51.symm)
    (by decide +kernel)

private theorem hst_g16_7_15_51 : statsWU 285 77 36 = (384615, 62008744, 19237373, 12010605964) := groupStats_285_77_36
private def ivs_g16_7_15 : List AQInterval := [⟨51, 256, 2, 1921472, 4593759, 30311501, 0, 0⟩, ⟨51, 222, 1, 4593760, 6950000, 123203997787, 123018905571, 0⟩]
private def mask_g16_7_15 (i : Nat) : Bool := (i == 51)
private def pSt_g16_7_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384615, 62008744, 19237373, 12010605964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_15 : checkProfileCanon true 15 16 7 ivs_g16_7_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_15) (mask := mask_g16_7_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_51.symm)
    (by intro i hi; unfold mask_g16_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_15_51.symm)
    (by decide +kernel)

private theorem hst_g16_7_16_51 : statsWU 284 77 36 = (383061, 61565854, 19158008, 11884382314) := groupStats_284_77_36
private def ivs_g16_7_16 : List AQInterval := [⟨51, 259, 2, 2052543, 4601208, 1806541812, 1258583698, 0⟩, ⟨51, 223, 1, 4601209, 6950000, 131662213236, 131453720786, 0⟩]
private def mask_g16_7_16 (i : Nat) : Bool := (i == 51)
private def pSt_g16_7_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383061, 61565854, 19158008, 11884382314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_16 : checkProfileCanon true 16 16 7 ivs_g16_7_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_16) (mask := mask_g16_7_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_51.symm)
    (by intro i hi; unfold mask_g16_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_16_51.symm)
    (by decide +kernel)

private theorem hst_g16_7_17_51 : statsWU 283 77 36 = (381507, 61124518, 19078643, 11759042890) := groupStats_283_77_36
private def ivs_g16_7_17 : List AQInterval := [⟨51, 261, 2, 2183614, 4537968, 0, 0, 0⟩, ⟨51, 225, 1, 4537969, 6950000, 142454096505, 142197206117, 0⟩]
private def mask_g16_7_17 (i : Nat) : Bool := (i == 51)
private def pSt_g16_7_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381507, 61124518, 19078643, 11759042890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_17 : checkProfileCanon true 17 16 7 ivs_g16_7_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_17) (mask := mask_g16_7_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_51.symm)
    (by intro i hi; unfold mask_g16_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_17_51.symm)
    (by decide +kernel)

private theorem hst_g16_7_18_51 : statsWU 282 77 36 = (379953, 60684736, 18999278, 11634584584) := groupStats_282_77_36
private def ivs_g16_7_18 : List AQInterval := [⟨51, 259, 2, 2314685, 4383896, 0, 0, 0⟩, ⟨51, 228, 1, 4383897, 6950000, 186283855175, 185706446922, 0⟩]
private def mask_g16_7_18 (i : Nat) : Bool := (i == 51)
private def pSt_g16_7_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (379953, 60684736, 18999278, 11634584584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_18 : checkProfileCanon true 18 16 7 ivs_g16_7_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_18) (mask := mask_g16_7_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_51.symm)
    (by intro i hi; unfold mask_g16_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_18_51.symm)
    (by decide +kernel)

private theorem hst_g16_7_19_36 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) := groupStats_286_84_40
private def ivs_g16_7_19 : List AQInterval := [⟨36, 261, 2, 2445756, 4750259, 39494258872, 38702232023, 0⟩, ⟨36, 231, 1, 4750260, 6950000, 222750887230, 222217859976, 0⟩]
private def mask_g16_7_19 (i : Nat) : Bool := (i == 36)
private def pSt_g16_7_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452025, 73847355, 24643460, 14395059615)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_19 : checkProfileCanon true 19 16 7 ivs_g16_7_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_19) (mask := mask_g16_7_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_19_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_20_36 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) := groupStats_285_84_40
private def ivs_g16_7_20 : List AQInterval := [⟨36, 263, 2, 2576827, 4904525, 27506499727, 26682122524, 0⟩, ⟨36, 231, 1, 4904526, 6950000, 223721953876, 222813848581, 0⟩]
private def mask_g16_7_20 (i : Nat) : Bool := (i == 36)
private def pSt_g16_7_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450180, 73319685, 24540550, 14244145995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_20 : checkProfileCanon true 20 16 7 ivs_g16_7_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_20) (mask := mask_g16_7_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_20_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_21_36 : statsWU 284 84 40 = (448335, 72793860, 24437640, 14094285870) := groupStats_284_84_40
private def ivs_g16_7_21 : List AQInterval := [⟨36, 264, 2, 2707898, 5040400, 11808776688, 11146801246, 0⟩, ⟨36, 232, 1, 5040401, 6950000, 194111803526, 193725480423, 0⟩]
private def mask_g16_7_21 (i : Nat) : Bool := (i == 36)
private def pSt_g16_7_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448335, 72793860, 24437640, 14094285870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_21 : checkProfileCanon true 21 16 7 ivs_g16_7_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_21) (mask := mask_g16_7_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_21_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_22_36 : statsWU 283 84 40 = (446490, 72269880, 24334730, 13945475550) := groupStats_283_84_40
private def ivs_g16_7_22 : List AQInterval := [⟨36, 266, 2, 2838969, 5167313, 1801636592, 1142128015, 0⟩, ⟨36, 232, 1, 5167314, 6950000, 202916650719, 202304680032, 0⟩]
private def mask_g16_7_22 (i : Nat) : Bool := (i == 36)
private def pSt_g16_7_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446490, 72269880, 24334730, 13945475550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_22 : checkProfileCanon true 22 16 7 ivs_g16_7_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_22) (mask := mask_g16_7_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_22_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_23_36 : statsWU 282 84 40 = (444645, 71747745, 24231820, 13797711345) := groupStats_282_84_40
private def ivs_g16_7_23 : List AQInterval := [⟨36, 269, 2, 2970040, 5226596, 0, 0, 0⟩, ⟨36, 234, 1, 5226597, 6950000, 185302202328, 184870379952, 0⟩]
private def mask_g16_7_23 (i : Nat) : Bool := (i == 36)
private def pSt_g16_7_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444645, 71747745, 24231820, 13797711345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_23 : checkProfileCanon true 23 16 7 ivs_g16_7_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_23) (mask := mask_g16_7_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_23_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_24_5 : statsWU 260 72 36 = (308025, 45431634, 14423118, 8035353714) := groupStats_260_72_36
private theorem hst_g16_7_24_36 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) := groupStats_281_84_40
private def ivs_g16_7_24 : List AQInterval := [⟨36, 272, 2, 3101111, 5152038, 0, 0, 0⟩, ⟨5, 215, 1, 5152039, 6950000, 79204412344, 78931019174, 0⟩]
private def mask_g16_7_24 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g16_7_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (308025, 45431634, 14423118, 8035353714)
  | 36 => (442800, 71227455, 24128910, 13650989565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_24 : checkProfileCanon true 24 16 7 ivs_g16_7_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_24) (mask := mask_g16_7_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_7_5.symm | inr hi => subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_7_24_5.symm | inr hi => subst hi; exact hst_g16_7_24_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_25_5 : statsWU 259 72 36 = (306656, 45075694, 14357628, 7942809314) := groupStats_259_72_36
private theorem hst_g16_7_25_36 : statsWU 280 84 40 = (440955, 70709010, 24026000, 13505306520) := groupStats_280_84_40
private def ivs_g16_7_25 : List AQInterval := [⟨36, 269, 2, 3232182, 4899055, 0, 0, 0⟩, ⟨5, 219, 1, 4899056, 6950000, 110785830562, 110184466076, 0⟩]
private def mask_g16_7_25 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g16_7_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (306656, 45075694, 14357628, 7942809314)
  | 36 => (440955, 70709010, 24026000, 13505306520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_25 : checkProfileCanon true 25 16 7 ivs_g16_7_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_25) (mask := mask_g16_7_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_7_5.symm | inr hi => subst hi; exact hpT_g16_7_36.symm)
    (by intro i hi; unfold mask_g16_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_7_25_5.symm | inr hi => subst hi; exact hst_g16_7_25_36.symm)
    (by decide +kernel)

private theorem hst_g16_7_26_5 : statsWU 258 72 36 = (305287, 44721123, 14292138, 7850975425) := groupStats_258_72_36
private theorem hst_g16_7_26_36 : statsWU 279 84 40 = (439110, 70192410, 23923090, 13360658520) := groupStats_279_84_40
private theorem hst_g16_7_26_55 : statsWU 184 55 24 = (126000, 13269600, 4457700, 1666556400) := groupStats_184_55_24
private def ivs_g16_7_26 : List AQInterval := [⟨36, 266, 2, 3363253, 4422281, 0, 0, 0⟩, ⟨55, 178, 1, 4422282, 6585079, 4488362308, 4369495069, 0⟩, ⟨5, 222, 1, 6585080, 6950000, 0, 0, 0⟩]
private def mask_g16_7_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g16_7_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (305287, 44721123, 14292138, 7850975425)
  | 36 => (439110, 70192410, 23923090, 13360658520)
  | 55 => (126000, 13269600, 4457700, 1666556400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_26 : checkProfileCanon true 26 16 7 ivs_g16_7_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_26) (mask := mask_g16_7_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g16_7_36.symm | inr hi => subst hi; exact hpT_g16_7_55.symm)
    (by intro i hi; unfold mask_g16_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_7_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g16_7_26_36.symm | inr hi => subst hi; exact hst_g16_7_26_55.symm)
    (by decide +kernel)

private theorem hst_g16_7_27_39 : statsWU 190 47 21 = (99495, 10591119, 3026243, 1365035859) := groupStats_190_47_21
private def ivs_g16_7_27 : List AQInterval := [⟨39, 175, 1, 3494324, 6950000, 2603859055, 2504579050, 0⟩]
private def mask_g16_7_27 (i : Nat) : Bool := (i == 39)
private def pSt_g16_7_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99495, 10591119, 3026243, 1365035859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_27 : checkProfileCanon true 27 16 7 ivs_g16_7_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_27) (mask := mask_g16_7_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_39.symm)
    (by intro i hi; unfold mask_g16_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_27_39.symm)
    (by decide +kernel)

private theorem hst_g16_7_28_39 : statsWU 189 47 21 = (98901, 10478259, 3007818, 1343592459) := groupStats_189_47_21
private def ivs_g16_7_28 : List AQInterval := [⟨39, 176, 1, 3625395, 6950000, 0, 0, 0⟩]
private def mask_g16_7_28 (i : Nat) : Bool := (i == 39)
private def pSt_g16_7_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98901, 10478259, 3007818, 1343592459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_28 : checkProfileCanon true 28 16 7 ivs_g16_7_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_28) (mask := mask_g16_7_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_39.symm)
    (by intro i hi; unfold mask_g16_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_28_39.symm)
    (by decide +kernel)

private theorem hst_g16_7_29_39 : statsWU 188 47 21 = (98307, 10365993, 2989393, 1322374185) := groupStats_188_47_21
private def ivs_g16_7_29 : List AQInterval := [⟨39, 177, 1, 3756466, 6950000, 0, 0, 0⟩]
private def mask_g16_7_29 (i : Nat) : Bool := (i == 39)
private def pSt_g16_7_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98307, 10365993, 2989393, 1322374185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_29 : checkProfileCanon true 29 16 7 ivs_g16_7_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_29) (mask := mask_g16_7_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_39.symm)
    (by intro i hi; unfold mask_g16_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_29_39.symm)
    (by decide +kernel)

private theorem hst_g16_7_30_39 : statsWU 187 47 21 = (97713, 10254321, 2970968, 1301379849) := groupStats_187_47_21
private def ivs_g16_7_30 : List AQInterval := [⟨39, 179, 1, 3887537, 6950000, 0, 0, 0⟩]
private def mask_g16_7_30 (i : Nat) : Bool := (i == 39)
private def pSt_g16_7_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (97713, 10254321, 2970968, 1301379849)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_30 : checkProfileCanon true 30 16 7 ivs_g16_7_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_30) (mask := mask_g16_7_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_39.symm)
    (by intro i hi; unfold mask_g16_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_30_39.symm)
    (by decide +kernel)

private theorem hst_g16_7_31_5 : statsWU 253 72 36 = (298442, 42968803, 13964688, 7402367815) := groupStats_253_72_36
private theorem hst_g16_7_31_39 : statsWU 186 47 21 = (97119, 10143243, 2952543, 1280608263) := groupStats_186_47_21
private def ivs_g16_7_31 : List AQInterval := [⟨39, 183, 1, 4018608, 6860602, 0, 0, 0⟩, ⟨5, 224, 1, 6860603, 6950000, 0, 0, 0⟩]
private def mask_g16_7_31 (i : Nat) : Bool := (i == 5) || ((i == 39))
private def pSt_g16_7_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (298442, 42968803, 13964688, 7402367815)
  | 39 => (97119, 10143243, 2952543, 1280608263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_31 : checkProfileCanon true 31 16 7 ivs_g16_7_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_31) (mask := mask_g16_7_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_7_5.symm | inr hi => subst hi; exact hpT_g16_7_39.symm)
    (by intro i hi; unfold mask_g16_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_7_31_5.symm | inr hi => subst hi; exact hst_g16_7_31_39.symm)
    (by decide +kernel)

private theorem hst_g16_7_32_15 : statsWU 191 49 22 = (107870, 11587814, 3420008, 1502882192) := groupStats_191_49_22
private def ivs_g16_7_32 : List AQInterval := [⟨15, 183, 1, 4149679, 6950000, 2793013084, 2698354541, 0⟩]
private def mask_g16_7_32 (i : Nat) : Bool := (i == 15)
private def pSt_g16_7_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (107870, 11587814, 3420008, 1502882192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_32 : checkProfileCanon true 32 16 7 ivs_g16_7_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_32) (mask := mask_g16_7_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_15.symm)
    (by intro i hi; unfold mask_g16_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_32_15.symm)
    (by decide +kernel)

private theorem hst_g16_7_33_15 : statsWU 190 49 22 = (107226, 11464810, 3399170, 1479388428) := groupStats_190_49_22
private def ivs_g16_7_33 : List AQInterval := [⟨15, 184, 1, 4280750, 6950000, 0, 0, 0⟩]
private def mask_g16_7_33 (i : Nat) : Bool := (i == 15)
private def pSt_g16_7_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (107226, 11464810, 3399170, 1479388428)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_33 : checkProfileCanon true 33 16 7 ivs_g16_7_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_33) (mask := mask_g16_7_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_15.symm)
    (by intro i hi; unfold mask_g16_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_33_15.symm)
    (by decide +kernel)

private theorem hst_g16_7_34_15 : statsWU 189 49 22 = (106582, 11342450, 3378332, 1456140028) := groupStats_189_49_22
private def ivs_g16_7_34 : List AQInterval := [⟨15, 185, 1, 4411821, 6950000, 0, 0, 0⟩]
private def mask_g16_7_34 (i : Nat) : Bool := (i == 15)
private def pSt_g16_7_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (106582, 11342450, 3378332, 1456140028)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_34 : checkProfileCanon true 34 16 7 ivs_g16_7_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_34) (mask := mask_g16_7_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_15.symm)
    (by intro i hi; unfold mask_g16_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_34_15.symm)
    (by decide +kernel)

private theorem hst_g16_7_35_5 : statsWU 249 72 36 = (292966, 41591589, 13702728, 7055991649) := groupStats_249_72_36
private theorem hst_g16_7_35_15 : statsWU 188 49 22 = (105938, 11220734, 3357494, 1433135704) := groupStats_188_49_22
private def ivs_g16_7_35 : List AQInterval := [⟨15, 189, 1, 4542892, 5958893, 0, 0, 0⟩, ⟨5, 222, 1, 5958894, 6950000, 55138682199, 54847893166, 0⟩]
private def mask_g16_7_35 (i : Nat) : Bool := (i == 5) || ((i == 15))
private def pSt_g16_7_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (292966, 41591589, 13702728, 7055991649)
  | 15 => (105938, 11220734, 3357494, 1433135704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_35 : checkProfileCanon true 35 16 7 ivs_g16_7_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_35) (mask := mask_g16_7_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_7_5.symm | inr hi => subst hi; exact hpT_g16_7_15.symm)
    (by intro i hi; unfold mask_g16_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_7_35_5.symm | inr hi => subst hi; exact hst_g16_7_35_15.symm)
    (by decide +kernel)

private theorem hst_g16_7_36_17 : statsWU 203 53 24 = (133125, 15228500, 4568625, 2099968250) := groupStats_203_53_24
private def ivs_g16_7_36 : List AQInterval := [⟨17, 201, 1, 4673963, 6950000, 17531318314, 17237548762, 0⟩]
private def mask_g16_7_36 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (133125, 15228500, 4568625, 2099968250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_36 : checkProfileCanon true 36 16 7 ivs_g16_7_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_36) (mask := mask_g16_7_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_36_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_37_17 : statsWU 202 53 24 = (132375, 15076250, 4542350, 2069061500) := groupStats_202_53_24
private def ivs_g16_7_37 : List AQInterval := [⟨17, 201, 1, 4805034, 6950000, 12860503573, 12640592056, 0⟩]
private def mask_g16_7_37 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (132375, 15076250, 4542350, 2069061500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_37 : checkProfileCanon true 37 16 7 ivs_g16_7_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_37) (mask := mask_g16_7_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_37_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_38_17 : statsWU 201 53 24 = (131625, 14924750, 4516075, 2038458500) := groupStats_201_53_24
private def ivs_g16_7_38 : List AQInterval := [⟨17, 201, 1, 4936105, 6950000, 9774205500, 9593764425, 0⟩]
private def mask_g16_7_38 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (131625, 14924750, 4516075, 2038458500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_38 : checkProfileCanon true 38 16 7 ivs_g16_7_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_38) (mask := mask_g16_7_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_38_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_39_17 : statsWU 200 53 24 = (130875, 14774000, 4489800, 2008157750) := groupStats_200_53_24
private def ivs_g16_7_39 : List AQInterval := [⟨17, 202, 1, 5067176, 6950000, 6067305945, 5924841557, 0⟩]
private def mask_g16_7_39 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (130875, 14774000, 4489800, 2008157750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_39 : checkProfileCanon true 39 16 7 ivs_g16_7_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_39) (mask := mask_g16_7_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_39_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_40_17 : statsWU 199 53 24 = (130125, 14624000, 4463525, 1978157750) := groupStats_199_53_24
private def ivs_g16_7_40 : List AQInterval := [⟨17, 202, 1, 5198247, 6950000, 5747510342, 5593087517, 0⟩]
private def mask_g16_7_40 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (130125, 14624000, 4463525, 1978157750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_40 : checkProfileCanon true 40 16 7 ivs_g16_7_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_40) (mask := mask_g16_7_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_40_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_41_17 : statsWU 198 53 24 = (129375, 14474750, 4437250, 1948457000) := groupStats_198_53_24
private def ivs_g16_7_41 : List AQInterval := [⟨17, 203, 1, 5329318, 6950000, 2530624194, 2414638537, 0⟩]
private def mask_g16_7_41 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (129375, 14474750, 4437250, 1948457000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_41 : checkProfileCanon true 41 16 7 ivs_g16_7_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_41) (mask := mask_g16_7_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_41_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_42_17 : statsWU 197 53 24 = (128625, 14326250, 4410975, 1919054000) := groupStats_197_53_24
private def ivs_g16_7_42 : List AQInterval := [⟨17, 204, 1, 5460389, 6950000, 1271602281, 1167251385, 0⟩]
private def mask_g16_7_42 (i : Nat) : Bool := (i == 17)
private def pSt_g16_7_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (128625, 14326250, 4410975, 1919054000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_42 : checkProfileCanon true 42 16 7 ivs_g16_7_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_42) (mask := mask_g16_7_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_17.symm)
    (by intro i hi; unfold mask_g16_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_42_17.symm)
    (by decide +kernel)

private theorem hst_g16_7_43_70 : statsWU 378 106 49 = (945400, 203025375, 65062900, 52202936975) := groupStats_378_106_49
private def ivs_g16_7_43 : List AQInterval := [⟨70, 361, 2, 5591460, 6950000, 83556075303, 81561751894, 0⟩]
private def mask_g16_7_43 (i : Nat) : Bool := (i == 70)
private def pSt_g16_7_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 70 => (945400, 203025375, 65062900, 52202936975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_43 : checkProfileCanon true 43 16 7 ivs_g16_7_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_43) (mask := mask_g16_7_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_70.symm)
    (by intro i hi; unfold mask_g16_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_43_70.symm)
    (by decide +kernel)

private theorem hst_g16_7_44_70 : statsWU 377 106 49 = (942500, 201929175, 64858975, 51788573375) := groupStats_377_106_49
private def ivs_g16_7_44 : List AQInterval := [⟨70, 362, 2, 5722531, 6950000, 62027719676, 60335112630, 0⟩]
private def mask_g16_7_44 (i : Nat) : Bool := (i == 70)
private def pSt_g16_7_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 70 => (942500, 201929175, 64858975, 51788573375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_44 : checkProfileCanon true 44 16 7 ivs_g16_7_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_44) (mask := mask_g16_7_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_70.symm)
    (by intro i hi; unfold mask_g16_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_44_70.symm)
    (by decide +kernel)

private theorem hst_g16_7_45_85 : statsWU 194 59 27 = (152922, 17017000, 5826842, 2254556458) := groupStats_194_59_27
private def ivs_g16_7_45 : List AQInterval := [⟨85, 207, 1, 5853602, 6950000, 13509546184, 12910403853, 0⟩]
private def mask_g16_7_45 (i : Nat) : Bool := (i == 85)
private def pSt_g16_7_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152922, 17017000, 5826842, 2254556458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_45 : checkProfileCanon true 45 16 7 ivs_g16_7_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_45) (mask := mask_g16_7_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_85.symm)
    (by intro i hi; unfold mask_g16_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_45_85.symm)
    (by decide +kernel)

private theorem hst_g16_7_46_85 : statsWU 193 59 27 = (151998, 16837744, 5790764, 2219780794) := groupStats_193_59_27
private def ivs_g16_7_46 : List AQInterval := [⟨85, 207, 1, 5984673, 6950000, 8228418475, 7926433347, 0⟩]
private def mask_g16_7_46 (i : Nat) : Bool := (i == 85)
private def pSt_g16_7_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (151998, 16837744, 5790764, 2219780794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_46 : checkProfileCanon true 46 16 7 ivs_g16_7_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_46) (mask := mask_g16_7_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_85.symm)
    (by intro i hi; unfold mask_g16_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_46_85.symm)
    (by decide +kernel)

private theorem hst_g16_7_47_85 : statsWU 192 59 27 = (151074, 16659412, 5754686, 2185362718) := groupStats_192_59_27
private def ivs_g16_7_47 : List AQInterval := [⟨85, 208, 1, 6115744, 6950000, 1221992678, 1024734212, 0⟩]
private def mask_g16_7_47 (i : Nat) : Bool := (i == 85)
private def pSt_g16_7_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (151074, 16659412, 5754686, 2185362718)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_47 : checkProfileCanon true 47 16 7 ivs_g16_7_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_47) (mask := mask_g16_7_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_85.symm)
    (by intro i hi; unfold mask_g16_7_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_47_85.symm)
    (by decide +kernel)

private theorem hst_g16_7_48_85 : statsWU 191 59 27 = (150150, 16482004, 5718608, 2151300382) := groupStats_191_59_27
private def ivs_g16_7_48 : List AQInterval := [⟨85, 208, 1, 6246815, 6950000, 0, 0, 0⟩]
private def mask_g16_7_48 (i : Nat) : Bool := (i == 85)
private def pSt_g16_7_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (150150, 16482004, 5718608, 2151300382)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_48 : checkProfileCanon true 48 16 7 ivs_g16_7_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_48) (mask := mask_g16_7_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_85.symm)
    (by intro i hi; unfold mask_g16_7_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_48_85.symm)
    (by decide +kernel)

private theorem hst_g16_7_49_85 : statsWU 190 59 27 = (149226, 16305520, 5682530, 2117591938) := groupStats_190_59_27
private def ivs_g16_7_49 : List AQInterval := [⟨85, 209, 1, 6377886, 6950000, 0, 0, 0⟩]
private def mask_g16_7_49 (i : Nat) : Bool := (i == 85)
private def pSt_g16_7_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (149226, 16305520, 5682530, 2117591938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_49 : checkProfileCanon true 49 16 7 ivs_g16_7_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_49) (mask := mask_g16_7_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_85.symm)
    (by intro i hi; unfold mask_g16_7_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_49_85.symm)
    (by decide +kernel)

private theorem hst_g16_7_50_85 : statsWU 189 59 27 = (148302, 16129960, 5646452, 2084235538) := groupStats_189_59_27
private def ivs_g16_7_50 : List AQInterval := [⟨85, 211, 1, 6508957, 6950000, 0, 0, 0⟩]
private def mask_g16_7_50 (i : Nat) : Bool := (i == 85)
private def pSt_g16_7_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (148302, 16129960, 5646452, 2084235538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_7_50 : checkProfileCanon true 50 16 7 ivs_g16_7_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_7) (ySt := yStLit) (pSt := pSt_g16_7_50) (mask := mask_g16_7_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_7_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_7_85.symm)
    (by intro i hi; unfold mask_g16_7_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_7_50_85.symm)
    (by decide +kernel)

theorem groupHi_16_7_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 16 7 ivs = true := by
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
  | 9 => exact ⟨ivs_g16_7_9, hpr_g16_7_9⟩
  | 10 => exact ⟨ivs_g16_7_10, hpr_g16_7_10⟩
  | 11 => exact ⟨ivs_g16_7_11, hpr_g16_7_11⟩
  | 12 => exact ⟨ivs_g16_7_12, hpr_g16_7_12⟩
  | 13 => exact ⟨ivs_g16_7_13, hpr_g16_7_13⟩
  | 14 => exact ⟨ivs_g16_7_14, hpr_g16_7_14⟩
  | 15 => exact ⟨ivs_g16_7_15, hpr_g16_7_15⟩
  | 16 => exact ⟨ivs_g16_7_16, hpr_g16_7_16⟩
  | 17 => exact ⟨ivs_g16_7_17, hpr_g16_7_17⟩
  | 18 => exact ⟨ivs_g16_7_18, hpr_g16_7_18⟩
  | 19 => exact ⟨ivs_g16_7_19, hpr_g16_7_19⟩
  | 20 => exact ⟨ivs_g16_7_20, hpr_g16_7_20⟩
  | 21 => exact ⟨ivs_g16_7_21, hpr_g16_7_21⟩
  | 22 => exact ⟨ivs_g16_7_22, hpr_g16_7_22⟩
  | 23 => exact ⟨ivs_g16_7_23, hpr_g16_7_23⟩
  | 24 => exact ⟨ivs_g16_7_24, hpr_g16_7_24⟩
  | 25 => exact ⟨ivs_g16_7_25, hpr_g16_7_25⟩
  | 26 => exact ⟨ivs_g16_7_26, hpr_g16_7_26⟩
  | 27 => exact ⟨ivs_g16_7_27, hpr_g16_7_27⟩
  | 28 => exact ⟨ivs_g16_7_28, hpr_g16_7_28⟩
  | 29 => exact ⟨ivs_g16_7_29, hpr_g16_7_29⟩
  | 30 => exact ⟨ivs_g16_7_30, hpr_g16_7_30⟩
  | 31 => exact ⟨ivs_g16_7_31, hpr_g16_7_31⟩
  | 32 => exact ⟨ivs_g16_7_32, hpr_g16_7_32⟩
  | 33 => exact ⟨ivs_g16_7_33, hpr_g16_7_33⟩
  | 34 => exact ⟨ivs_g16_7_34, hpr_g16_7_34⟩
  | 35 => exact ⟨ivs_g16_7_35, hpr_g16_7_35⟩
  | 36 => exact ⟨ivs_g16_7_36, hpr_g16_7_36⟩
  | 37 => exact ⟨ivs_g16_7_37, hpr_g16_7_37⟩
  | 38 => exact ⟨ivs_g16_7_38, hpr_g16_7_38⟩
  | 39 => exact ⟨ivs_g16_7_39, hpr_g16_7_39⟩
  | 40 => exact ⟨ivs_g16_7_40, hpr_g16_7_40⟩
  | 41 => exact ⟨ivs_g16_7_41, hpr_g16_7_41⟩
  | 42 => exact ⟨ivs_g16_7_42, hpr_g16_7_42⟩
  | 43 => exact ⟨ivs_g16_7_43, hpr_g16_7_43⟩
  | 44 => exact ⟨ivs_g16_7_44, hpr_g16_7_44⟩
  | 45 => exact ⟨ivs_g16_7_45, hpr_g16_7_45⟩
  | 46 => exact ⟨ivs_g16_7_46, hpr_g16_7_46⟩
  | 47 => exact ⟨ivs_g16_7_47, hpr_g16_7_47⟩
  | 48 => exact ⟨ivs_g16_7_48, hpr_g16_7_48⟩
  | 49 => exact ⟨ivs_g16_7_49, hpr_g16_7_49⟩
  | 50 => exact ⟨ivs_g16_7_50, hpr_g16_7_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
