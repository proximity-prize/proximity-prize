import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g5_2_0 := baseRank_95_45
private abbrev pT_g5_2_0 := tailRank_95_45
private theorem hpT_g5_2_0 : buildWUTables 95 45 = (pB_g5_2_0, pT_g5_2_0) := rank_eq_95_45
private abbrev pB_g5_2_1 := baseRank_66_29
private abbrev pT_g5_2_1 := tailRank_66_29
private theorem hpT_g5_2_1 : buildWUTables 66 29 = (pB_g5_2_1, pT_g5_2_1) := rank_eq_66_29
private abbrev pB_g5_2_2 := baseRank_88_41
private abbrev pT_g5_2_2 := tailRank_88_41
private theorem hpT_g5_2_2 : buildWUTables 88 41 = (pB_g5_2_2, pT_g5_2_2) := rank_eq_88_41
private abbrev pB_g5_2_5 := baseRank_65_32
private abbrev pT_g5_2_5 := tailRank_65_32
private theorem hpT_g5_2_5 : buildWUTables 65 32 = (pB_g5_2_5, pT_g5_2_5) := rank_eq_65_32
private abbrev pB_g5_2_7 := baseRank_78_36
private abbrev pT_g5_2_7 := tailRank_78_36
private theorem hpT_g5_2_7 : buildWUTables 78 36 = (pB_g5_2_7, pT_g5_2_7) := rank_eq_78_36
private abbrev pB_g5_2_11 := baseRank_83_41
private abbrev pT_g5_2_11 := tailRank_83_41
private theorem hpT_g5_2_11 : buildWUTables 83 41 = (pB_g5_2_11, pT_g5_2_11) := rank_eq_83_41
private abbrev pB_g5_2_18 := baseRank_86_41
private abbrev pT_g5_2_18 := tailRank_86_41
private theorem hpT_g5_2_18 : buildWUTables 86 41 = (pB_g5_2_18, pT_g5_2_18) := rank_eq_86_41
private abbrev pB_g5_2_35 := baseRank_80_38
private abbrev pT_g5_2_35 := tailRank_80_38
private theorem hpT_g5_2_35 : buildWUTables 80 38 = (pB_g5_2_35, pT_g5_2_35) := rank_eq_80_38
private abbrev pB_g5_2_38 := baseRank_84_38
private abbrev pT_g5_2_38 := tailRank_84_38
private theorem hpT_g5_2_38 : buildWUTables 84 38 = (pB_g5_2_38, pT_g5_2_38) := rank_eq_84_38
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_2_0, pT_g5_2_0)
  | 1 => (pB_g5_2_1, pT_g5_2_1)
  | 2 => (pB_g5_2_2, pT_g5_2_2)
  | 5 => (pB_g5_2_5, pT_g5_2_5)
  | 7 => (pB_g5_2_7, pT_g5_2_7)
  | 11 => (pB_g5_2_11, pT_g5_2_11)
  | 18 => (pB_g5_2_18, pT_g5_2_18)
  | 35 => (pB_g5_2_35, pT_g5_2_35)
  | 38 => (pB_g5_2_38, pT_g5_2_38)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_2 : statsWU 297 88 41 = (512064, 86965368, 29210426, 17609098248) := groupStats_297_88_41
private def ivs_g5_2_3 : List AQInterval := [⟨2, 245, 8, 386510, 946779, 114862118239, 112320735715, 0⟩, ⟨2, 257, 7, 946780, 1620206, 29285449404, 26994433279, 0⟩, ⟨2, 265, 3, 1620207, 6560000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (512064, 86965368, 29210426, 17609098248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon true 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_2 : statsWU 296 88 41 = (510048, 86366616, 29092735, 17431268904) := groupStats_296_88_41
private def ivs_g5_2_4 : List AQInterval := [⟨2, 255, 8, 517581, 1165676, 56563460132, 54716019793, 0⟩, ⟨2, 256, 6, 1165677, 1909640, 110341700520, 108740640819, 0⟩, ⟨2, 266, 3, 1909641, 6560000, 0, 0, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (510048, 86366616, 29092735, 17431268904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon true 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_2 : statsWU 295 88 41 = (508032, 85769880, 28975044, 17254635048) := groupStats_295_88_41
private def ivs_g5_2_5 : List AQInterval := [⟨2, 261, 8, 648652, 1293389, 0, 0, 0⟩, ⟨2, 262, 6, 1293390, 2065280, 101165852508, 98741584348, 0⟩, ⟨2, 268, 3, 2065281, 6560000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (508032, 85769880, 28975044, 17254635048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon true 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_5_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_2 : statsWU 294 88 41 = (506016, 85175160, 28857353, 17079192648) := groupStats_294_88_41
private def ivs_g5_2_6 : List AQInterval := [⟨2, 261, 8, 779723, 953049, 0, 0, 0⟩, ⟨2, 257, 7, 953050, 1486041, 77281152709, 74948002290, 0⟩, ⟨2, 270, 6, 1486042, 2312322, 45139384437, 43145720764, 0⟩, ⟨2, 270, 3, 2312323, 6560000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (506016, 85175160, 28857353, 17079192648)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon true 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_11 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_41
private def ivs_g5_2_7 : List AQInterval := [⟨11, 252, 7, 910794, 1563368, 1061901394, 0, 0⟩, ⟨11, 248, 5, 1563369, 2488732, 62377394601, 60985602786, 0⟩, ⟨11, 263, 3, 2488733, 6560000, 0, 0, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon true 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_2 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) := groupStats_292_88_41
private def ivs_g5_2_8 : List AQInterval := [⟨2, 266, 7, 1041865, 1646872, 34175437187, 29665827146, 0⟩, ⟨2, 276, 6, 1646873, 2445461, 20122293823, 18727332202, 0⟩, ⟨2, 225, 2, 2445462, 6560000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (501984, 83991768, 28621971, 16731866088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon true 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_2 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private def ivs_g5_2_9 : List AQInterval := [⟨2, 273, 7, 1172936, 1767643, 657715647, 0, 0⟩, ⟨2, 264, 5, 1767644, 2585184, 132628993257, 130936636950, 0⟩, ⟨2, 227, 2, 2585185, 6560000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499968, 83403096, 28504280, 16559973864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon true 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_5 : statsWU 249 65 32 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_32
private def ivs_g5_2_10 : List AQInterval := [⟨5, 228, 5, 1304007, 2352770, 18500600336, 17939358074, 0⟩, ⟨5, 180, 1, 2352771, 6560000, 184835223837, 184812871750, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (244035, 34243066, 10324457, 5789770954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon true 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_10_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_35 : statsWU 288 80 38 = (417573, 68246633, 21706009, 13369912127) := groupStats_288_80_38
private def ivs_g5_2_11 : List AQInterval := [⟨35, 272, 6, 1435078, 2444823, 16058614976, 14894314756, 0⟩, ⟨35, 210, 1, 2444824, 6560000, 517973508248, 517847427978, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 35)
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 35 => (417573, 68246633, 21706009, 13369912127)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon true 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_35.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_11_35.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_38 : statsWU 294 84 38 = (463749, 77625106, 25219597, 15538856684) := groupStats_294_84_38
private def ivs_g5_2_12 : List AQInterval := [⟨38, 277, 6, 1566149, 2409723, 50776948335, 47849805547, 0⟩, ⟨38, 250, 3, 2409724, 4517929, 331955757606, 331160097020, 0⟩, ⟨38, 324, 4, 4517930, 6560000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 38)
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 38 => (463749, 77625106, 25219597, 15538856684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon true 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_38.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_12_38.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_2 : statsWU 287 88 41 = (491904, 81068568, 28033516, 15884117928) := groupStats_287_88_41
private def ivs_g5_2_13 : List AQInterval := [⟨2, 280, 6, 1697220, 2278223, 47359642919, 45925143708, 0⟩, ⟨2, 283, 5, 2278224, 3226216, 36641878525, 35499945123, 0⟩, ⟨2, 233, 2, 3226217, 6560000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491904, 81068568, 28033516, 15884117928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon true 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_13_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_2 : statsWU 286 88 41 = (489888, 80489976, 27915825, 15718062024) := groupStats_286_88_41
private def ivs_g5_2_14 : List AQInterval := [⟨2, 286, 6, 1828291, 2438969, 4753058393, 3347023529, 0⟩, ⟨2, 288, 5, 2438970, 3399387, 0, 0, 0⟩, ⟨2, 234, 2, 3399388, 6560000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489888, 80489976, 27915825, 15718062024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon true 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_14_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_0 : statsWU 290 95 45 = (571251, 95937715, 35117435, 19046456515) := groupStats_290_95_45
private def ivs_g5_2_15 : List AQInterval := [⟨0, 291, 6, 1959362, 2595793, 7538162475, 5929719182, 0⟩, ⟨0, 297, 5, 2595794, 3620654, 10730081716, 9405540277, 0⟩, ⟨0, 286, 3, 3620655, 6560000, 0, 0, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571251, 95937715, 35117435, 19046456515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon true 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_15_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_0 : statsWU 289 95 45 = (568905, 95257375, 34969430, 18849157915) := groupStats_289_95_45
private def ivs_g5_2_16 : List AQInterval := [⟨0, 299, 6, 2090433, 2700219, 0, 0, 0⟩, ⟨0, 277, 4, 2700220, 3747983, 182040242757, 179724402682, 0⟩, ⟨0, 287, 3, 3747984, 6560000, 0, 0, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568905, 95257375, 34969430, 18849157915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon true 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_16_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_18 : statsWU 257 86 41 = (415380, 61994821, 23098957, 10919558545) := groupStats_257_86_41
private def ivs_g5_2_17 : List AQInterval := [⟨18, 265, 5, 2221504, 3064165, 33641263976, 32614622346, 0⟩, ⟨18, 216, 2, 3064166, 4930478, 358590230862, 357990143272, 0⟩, ⟨18, 269, 3, 4930479, 6560000, 0, 0, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 18)
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (415380, 61994821, 23098957, 10919558545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon true 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_18.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_17_18.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_18 : statsWU 256 86 41 = (413448, 61498297, 22988616, 10791951877) := groupStats_256_86_41
private def ivs_g5_2_18 : List AQInterval := [⟨18, 271, 5, 2352575, 3258087, 0, 0, 0⟩, ⟨18, 222, 2, 3258088, 5613979, 324603970600, 324115662161, 0⟩, ⟨18, 272, 3, 5613980, 6560000, 0, 0, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 18)
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (413448, 61498297, 22988616, 10791951877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon true 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_18.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_18_18.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_7 : statsWU 204 78 36 = (264106, 31875685, 13227278, 4488836263) := groupStats_204_78_36
private def ivs_g5_2_19 : List AQInterval := [⟨7, 222, 4, 2483646, 4002339, 0, 0, 0⟩, ⟨7, 234, 3, 4002340, 6560000, 0, 0, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 7)
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (264106, 31875685, 13227278, 4488836263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon true 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_7.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_19_7.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_2 : statsWU 280 88 41 = (477792, 77060760, 27209679, 14745844008) := groupStats_280_88_41
private def ivs_g5_2_20 : List AQInterval := [⟨2, 293, 5, 2614717, 3260109, 14829560642, 13610492661, 0⟩, ⟨2, 292, 4, 3260110, 4498942, 43229921961, 42320336038, 0⟩, ⟨2, 291, 3, 4498943, 6560000, 0, 0, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477792, 77060760, 27209679, 14745844008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon true 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_20_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_0 : statsWU 284 95 45 = (557175, 91890865, 34229405, 17882946085) := groupStats_284_95_45
private def ivs_g5_2_21 : List AQInterval := [⟨0, 305, 5, 2745788, 3638403, 18224935261, 16828802962, 0⟩, ⟨0, 277, 3, 3638404, 5247855, 217020126027, 216012743480, 0⟩, ⟨0, 294, 3, 5247856, 6560000, 0, 0, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557175, 91890865, 34229405, 17882946085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon true 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_0 : statsWU 283 95 45 = (554829, 91224601, 34081400, 17693727109) := groupStats_283_95_45
private def ivs_g5_2_22 : List AQInterval := [⟨0, 311, 5, 2876859, 3781968, 0, 0, 0⟩, ⟨0, 281, 3, 3781969, 5460345, 208863488206, 207604845686, 0⟩, ⟨0, 295, 3, 5460346, 6560000, 0, 0, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554829, 91224601, 34081400, 17693727109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon true 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_1 : statsWU 187 66 29 = (176700, 19325755, 7474035, 2484592475) := groupStats_187_66_29
private def ivs_g5_2_23 : List AQInterval := [⟨1, 204, 3, 3007930, 3790086, 13246305515, 12795709121, 0⟩, ⟨1, 193, 2, 3790087, 5413255, 50474883431, 50244414855, 0⟩, ⟨1, 205, 2, 5413256, 6560000, 0, 0, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176700, 19325755, 7474035, 2484592475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon true 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_1 : statsWU 186 66 29 = (175560, 19112575, 7424380, 2444727815) := groupStats_186_66_29
private def ivs_g5_2_24 : List AQInterval := [⟨1, 209, 3, 3139001, 4020502, 7580162391, 7122254949, 0⟩, ⟨1, 197, 2, 4020503, 5810454, 30938105800, 30747275621, 0⟩, ⟨1, 205, 2, 5810455, 6560000, 0, 0, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175560, 19112575, 7424380, 2444727815)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon true 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_1 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) := groupStats_185_66_29
private def ivs_g5_2_25 : List AQInterval := [⟨1, 213, 3, 3270072, 4167416, 3322457978, 3048188360, 0⟩, ⟨1, 199, 2, 4167417, 6006726, 17552264918, 17363296452, 0⟩, ⟨1, 206, 2, 6006727, 6560000, 0, 0, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (174420, 18900535, 7374725, 2405288375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon true 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_25_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_1 : statsWU 184 66 29 = (173280, 18689635, 7325070, 2366271875) := groupStats_184_66_29
private def ivs_g5_2_26 : List AQInterval := [⟨1, 216, 3, 3401143, 4227210, 0, 0, 0⟩, ⟨1, 200, 2, 4227211, 6045790, 18634785695, 18443038434, 0⟩, ⟨1, 206, 2, 6045791, 6560000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173280, 18689635, 7325070, 2366271875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon true 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_2 : statsWU 273 88 41 = (463680, 73151736, 26385842, 13662987912) := groupStats_273_88_41
private def ivs_g5_2_27 : List AQInterval := [⟨2, 297, 4, 3532214, 4442600, 25514893657, 23473484593, 0⟩, ⟨2, 292, 3, 4442601, 6254185, 53682155741, 52818972965, 0⟩, ⟨2, 301, 3, 6254186, 6560000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463680, 73151736, 26385842, 13662987912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon true 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_2 : statsWU 272 88 41 = (461664, 72601368, 26268151, 13512737448) := groupStats_272_88_41
private def ivs_g5_2_28 : List AQInterval := [⟨2, 302, 4, 3663285, 4620341, 9146395777, 8177041446, 0⟩, ⟨2, 257, 2, 4620342, 6550753, 292168583331, 291485941012, 0⟩, ⟨2, 306, 3, 6550754, 6560000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461664, 72601368, 26268151, 13512737448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon true 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_2 : statsWU 271 88 41 = (459648, 72053016, 26150460, 13363585704) := groupStats_271_88_41
private def ivs_g5_2_29 : List AQInterval := [⟨2, 307, 4, 3794356, 4763700, 0, 0, 0⟩, ⟨2, 297, 3, 4763701, 6560000, 0, 0, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459648, 72053016, 26150460, 13363585704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon true 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_2 : statsWU 270 88 41 = (457632, 71506680, 26032769, 13215528648) := groupStats_270_88_41
private def ivs_g5_2_30 : List AQInterval := [⟨2, 310, 4, 3925427, 4759237, 0, 0, 0⟩, ⟨2, 298, 3, 4759238, 6560000, 970566903, 257727101, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457632, 71506680, 26032769, 13215528648)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon true 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_0 : statsWU 274 95 45 = (533715, 85333795, 32749355, 16050051475) := groupStats_274_95_45
private def ivs_g5_2_31 : List AQInterval := [⟨0, 323, 4, 4056498, 5274072, 0, 0, 0⟩, ⟨0, 300, 3, 5274073, 6560000, 0, 0, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533715, 85333795, 32749355, 16050051475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon true 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_1 : statsWU 178 66 29 = (166440, 17448175, 7027140, 2140926935) := groupStats_178_66_29
private def ivs_g5_2_32 : List AQInterval := [⟨1, 197, 2, 4187569, 5387516, 50072709540, 49643851817, 0⟩, ⟨1, 209, 2, 5387517, 6560000, 0, 0, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166440, 17448175, 7027140, 2140926935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon true 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_33_1 : statsWU 177 66 29 = (165300, 17245255, 6977485, 2104807175) := groupStats_177_66_29
private def ivs_g5_2_33 : List AQInterval := [⟨1, 201, 2, 4318640, 5707570, 43425646386, 43058690573, 0⟩, ⟨1, 209, 2, 5707571, 6560000, 0, 0, 0⟩]
private def mask_g5_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165300, 17245255, 6977485, 2104807175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_33 : checkProfileCanon true 33 5 2 ivs_g5_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_33) (mask := mask_g5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_33_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_34_1 : statsWU 176 66 29 = (164160, 17043475, 6927830, 2069092115) := groupStats_176_66_29
private def ivs_g5_2_34 : List AQInterval := [⟨1, 204, 2, 4449711, 5976603, 32001467646, 31674042560, 0⟩, ⟨1, 210, 2, 5976604, 6560000, 0, 0, 0⟩]
private def mask_g5_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164160, 17043475, 6927830, 2069092115)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_34 : checkProfileCanon true 34 5 2 ivs_g5_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_34) (mask := mask_g5_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_34_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_35_2 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) := groupStats_265_88_41
private def ivs_g5_2_35 : List AQInterval := [⟨2, 289, 3, 4580782, 5687110, 88000338899, 85938074881, 0⟩, ⟨2, 301, 3, 5687111, 6560000, 0, 0, 0⟩]
private def mask_g5_2_35 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (447552, 68805240, 25444314, 12491522568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_35 : checkProfileCanon true 35 5 2 ivs_g5_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_35) (mask := mask_g5_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_35_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_36_2 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) := groupStats_264_88_41
private def ivs_g5_2_36 : List AQInterval := [⟨2, 295, 3, 4711853, 5978496, 86271697459, 84964989056, 0⟩, ⟨2, 302, 3, 5978497, 6560000, 0, 0, 0⟩]
private def mask_g5_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (445536, 68271000, 25326623, 12349948968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_36 : checkProfileCanon true 36 5 2 ivs_g5_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_36) (mask := mask_g5_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_37_2 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) := groupStats_263_88_41
private def ivs_g5_2_37 : List AQInterval := [⟨2, 299, 3, 4842924, 6218126, 60504144215, 59363788282, 0⟩, ⟨2, 303, 3, 6218127, 6560000, 0, 0, 0⟩]
private def mask_g5_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443520, 67738776, 25208932, 12209441832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_37 : checkProfileCanon true 37 5 2 ivs_g5_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_37) (mask := mask_g5_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_38_2 : statsWU 262 88 41 = (441504, 67208568, 25091241, 12069997128) := groupStats_262_88_41
private def ivs_g5_2_38 : List AQInterval := [⟨2, 303, 3, 4973995, 6415563, 46126325057, 45248379497, 0⟩, ⟨2, 304, 3, 6415564, 6560000, 0, 0, 0⟩]
private def mask_g5_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441504, 67208568, 25091241, 12069997128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_38 : checkProfileCanon true 38 5 2 ivs_g5_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_38) (mask := mask_g5_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_39_2 : statsWU 261 88 41 = (439488, 66680376, 24973550, 11931610824) := groupStats_261_88_41
private def ivs_g5_2_39 : List AQInterval := [⟨2, 305, 3, 5105066, 6560000, 5557286354, 4863005201, 0⟩]
private def mask_g5_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439488, 66680376, 24973550, 11931610824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_39 : checkProfileCanon true 39 5 2 ivs_g5_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_39) (mask := mask_g5_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_40_2 : statsWU 260 88 41 = (437472, 66154200, 24855859, 11794278888) := groupStats_260_88_41
private def ivs_g5_2_40 : List AQInterval := [⟨2, 306, 3, 5236137, 6560000, 0, 0, 0⟩]
private def mask_g5_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437472, 66154200, 24855859, 11794278888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_40 : checkProfileCanon true 40 5 2 ivs_g5_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_40) (mask := mask_g5_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_41_2 : statsWU 259 88 41 = (435456, 65630040, 24738168, 11657997288) := groupStats_259_88_41
private def ivs_g5_2_41 : List AQInterval := [⟨2, 307, 3, 5367208, 6560000, 0, 0, 0⟩]
private def mask_g5_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435456, 65630040, 24738168, 11657997288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_41 : checkProfileCanon true 41 5 2 ivs_g5_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_41) (mask := mask_g5_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_41_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_42_2 : statsWU 258 88 41 = (433440, 65107896, 24620477, 11522761992) := groupStats_258_88_41
private def ivs_g5_2_42 : List AQInterval := [⟨2, 308, 3, 5498279, 6560000, 0, 0, 0⟩]
private def mask_g5_2_42 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433440, 65107896, 24620477, 11522761992)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_42 : checkProfileCanon true 42 5 2 ivs_g5_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_42) (mask := mask_g5_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_42_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_43_2 : statsWU 257 88 41 = (431424, 64587768, 24502786, 11388568968) := groupStats_257_88_41
private def ivs_g5_2_43 : List AQInterval := [⟨2, 309, 3, 5629350, 6560000, 0, 0, 0⟩]
private def mask_g5_2_43 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431424, 64587768, 24502786, 11388568968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_43 : checkProfileCanon true 43 5 2 ivs_g5_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_43) (mask := mask_g5_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_43_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_44_2 : statsWU 256 88 41 = (429408, 64069656, 24385095, 11255414184) := groupStats_256_88_41
private def ivs_g5_2_44 : List AQInterval := [⟨2, 311, 3, 5760421, 6560000, 0, 0, 0⟩]
private def mask_g5_2_44 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429408, 64069656, 24385095, 11255414184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_44 : checkProfileCanon true 44 5 2 ivs_g5_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_44) (mask := mask_g5_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_44_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_45_2 : statsWU 255 88 41 = (427392, 63553560, 24267404, 11123293608) := groupStats_255_88_41
private def ivs_g5_2_45 : List AQInterval := [⟨2, 314, 3, 5891492, 6560000, 0, 0, 0⟩]
private def mask_g5_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427392, 63553560, 24267404, 11123293608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_45 : checkProfileCanon true 45 5 2 ivs_g5_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_45) (mask := mask_g5_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_46_2 : statsWU 254 88 41 = (425376, 63039480, 24149713, 10992203208) := groupStats_254_88_41
private def ivs_g5_2_46 : List AQInterval := [⟨2, 319, 3, 6022563, 6192736, 0, 0, 0⟩, ⟨2, 266, 2, 6192737, 6560000, 74713168151, 74346551305, 0⟩]
private def mask_g5_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (425376, 63039480, 24149713, 10992203208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_46 : checkProfileCanon true 46 5 2 ivs_g5_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_46) (mask := mask_g5_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g5_2_3, hpr_g5_2_3⟩
  | 4 => exact ⟨ivs_g5_2_4, hpr_g5_2_4⟩
  | 5 => exact ⟨ivs_g5_2_5, hpr_g5_2_5⟩
  | 6 => exact ⟨ivs_g5_2_6, hpr_g5_2_6⟩
  | 7 => exact ⟨ivs_g5_2_7, hpr_g5_2_7⟩
  | 8 => exact ⟨ivs_g5_2_8, hpr_g5_2_8⟩
  | 9 => exact ⟨ivs_g5_2_9, hpr_g5_2_9⟩
  | 10 => exact ⟨ivs_g5_2_10, hpr_g5_2_10⟩
  | 11 => exact ⟨ivs_g5_2_11, hpr_g5_2_11⟩
  | 12 => exact ⟨ivs_g5_2_12, hpr_g5_2_12⟩
  | 13 => exact ⟨ivs_g5_2_13, hpr_g5_2_13⟩
  | 14 => exact ⟨ivs_g5_2_14, hpr_g5_2_14⟩
  | 15 => exact ⟨ivs_g5_2_15, hpr_g5_2_15⟩
  | 16 => exact ⟨ivs_g5_2_16, hpr_g5_2_16⟩
  | 17 => exact ⟨ivs_g5_2_17, hpr_g5_2_17⟩
  | 18 => exact ⟨ivs_g5_2_18, hpr_g5_2_18⟩
  | 19 => exact ⟨ivs_g5_2_19, hpr_g5_2_19⟩
  | 20 => exact ⟨ivs_g5_2_20, hpr_g5_2_20⟩
  | 21 => exact ⟨ivs_g5_2_21, hpr_g5_2_21⟩
  | 22 => exact ⟨ivs_g5_2_22, hpr_g5_2_22⟩
  | 23 => exact ⟨ivs_g5_2_23, hpr_g5_2_23⟩
  | 24 => exact ⟨ivs_g5_2_24, hpr_g5_2_24⟩
  | 25 => exact ⟨ivs_g5_2_25, hpr_g5_2_25⟩
  | 26 => exact ⟨ivs_g5_2_26, hpr_g5_2_26⟩
  | 27 => exact ⟨ivs_g5_2_27, hpr_g5_2_27⟩
  | 28 => exact ⟨ivs_g5_2_28, hpr_g5_2_28⟩
  | 29 => exact ⟨ivs_g5_2_29, hpr_g5_2_29⟩
  | 30 => exact ⟨ivs_g5_2_30, hpr_g5_2_30⟩
  | 31 => exact ⟨ivs_g5_2_31, hpr_g5_2_31⟩
  | 32 => exact ⟨ivs_g5_2_32, hpr_g5_2_32⟩
  | 33 => exact ⟨ivs_g5_2_33, hpr_g5_2_33⟩
  | 34 => exact ⟨ivs_g5_2_34, hpr_g5_2_34⟩
  | 35 => exact ⟨ivs_g5_2_35, hpr_g5_2_35⟩
  | 36 => exact ⟨ivs_g5_2_36, hpr_g5_2_36⟩
  | 37 => exact ⟨ivs_g5_2_37, hpr_g5_2_37⟩
  | 38 => exact ⟨ivs_g5_2_38, hpr_g5_2_38⟩
  | 39 => exact ⟨ivs_g5_2_39, hpr_g5_2_39⟩
  | 40 => exact ⟨ivs_g5_2_40, hpr_g5_2_40⟩
  | 41 => exact ⟨ivs_g5_2_41, hpr_g5_2_41⟩
  | 42 => exact ⟨ivs_g5_2_42, hpr_g5_2_42⟩
  | 43 => exact ⟨ivs_g5_2_43, hpr_g5_2_43⟩
  | 44 => exact ⟨ivs_g5_2_44, hpr_g5_2_44⟩
  | 45 => exact ⟨ivs_g5_2_45, hpr_g5_2_45⟩
  | 46 => exact ⟨ivs_g5_2_46, hpr_g5_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
