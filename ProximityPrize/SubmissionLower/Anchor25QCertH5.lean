import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g5_2_0 := baseRank_53_23
private abbrev pT_g5_2_0 := tailRank_53_23
private theorem hpT_g5_2_0 : buildWUTables 53 23 = (pB_g5_2_0, pT_g5_2_0) := rank_eq_53_23
private abbrev pB_g5_2_2 := baseRank_66_29
private abbrev pT_g5_2_2 := tailRank_66_29
private theorem hpT_g5_2_2 : buildWUTables 66 29 = (pB_g5_2_2, pT_g5_2_2) := rank_eq_66_29
private abbrev pB_g5_2_8 := baseRank_83_41
private abbrev pT_g5_2_8 := tailRank_83_41
private theorem hpT_g5_2_8 : buildWUTables 83 41 = (pB_g5_2_8, pT_g5_2_8) := rank_eq_83_41
private abbrev pB_g5_2_13 := baseRank_88_41
private abbrev pT_g5_2_13 := tailRank_88_41
private theorem hpT_g5_2_13 : buildWUTables 88 41 = (pB_g5_2_13, pT_g5_2_13) := rank_eq_88_41
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_2_0, pT_g5_2_0)
  | 2 => (pB_g5_2_2, pT_g5_2_2)
  | 8 => (pB_g5_2_8, pT_g5_2_8)
  | 13 => (pB_g5_2_13, pT_g5_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_8 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) := groupStats_281_83_41
private def ivs_g5_2_3 : List AQInterval := [⟨8, 239, 8, 385756, 1109159, 3878783758, 2304393429, 0⟩, ⟨8, 213, 3, 1109160, 2438849, 277990058095, 277284530350, 0⟩, ⟨8, 174, 0, 2438850, 4490000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon true 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_8 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_41
private def ivs_g5_2_4 : List AQInterval := [⟨8, 237, 8, 516827, 815119, 0, 0, 0⟩, ⟨8, 242, 7, 815120, 1490553, 11756453700, 9371267111, 0⟩, ⟨8, 183, 0, 1490554, 4490000, 447066759067, 447458937073, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon true 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_8 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private def ivs_g5_2_5 : List AQInterval := [⟨8, 241, 7, 647898, 1313271, 54744374024, 51083353539, 0⟩, ⟨8, 240, 5, 1313272, 2220054, 95551036593, 93711677181, 0⟩, ⟨8, 174, 0, 2220055, 4490000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon true 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_5_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_8 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private def ivs_g5_2_6 : List AQInterval := [⟨8, 248, 7, 778969, 1510861, 21312057992, 19237502401, 0⟩, ⟨8, 233, 4, 1510862, 2567686, 154720864155, 153832549111, 0⟩, ⟨8, 174, 0, 2567687, 4490000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon true 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_6_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_8 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_41
private def ivs_g5_2_7 : List AQInterval := [⟨8, 255, 7, 910040, 1632677, 1741177867, 348555632, 0⟩, ⟨8, 236, 4, 1632678, 2662449, 151881216187, 150624362205, 0⟩, ⟨8, 174, 0, 2662450, 4490000, 0, 0, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon true 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_8 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_41
private def ivs_g5_2_8 : List AQInterval := [⟨8, 253, 7, 1041111, 1214196, 0, 0, 0⟩, ⟨8, 247, 6, 1214197, 1857931, 43263629000, 39922950362, 0⟩, ⟨8, 228, 3, 1857932, 3287595, 219483537642, 218421468289, 0⟩, ⟨8, 174, 0, 3287596, 4490000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon true 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_13 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private def ivs_g5_2_9 : List AQInterval := [⟨13, 277, 7, 1172182, 1855740, 3837879482, 2202533116, 0⟩, ⟨13, 269, 5, 1855741, 2801631, 136745176426, 135210376973, 0⟩, ⟨13, 186, 0, 2801632, 4490000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 13)
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (499968, 83403096, 28504280, 16559973864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon true 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_13.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_9_13.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_8 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_41
private def ivs_g5_2_10 : List AQInterval := [⟨8, 258, 6, 1303253, 2039171, 41550715987, 39815637790, 0⟩, ⟨8, 247, 4, 2039172, 3170032, 99807154567, 98776004280, 0⟩, ⟨8, 174, 0, 3170033, 4490000, 0, 0, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon true 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_8 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_41
private def ivs_g5_2_11 : List AQInterval := [⟨8, 264, 6, 1434324, 2217326, 15848055839, 14637816039, 0⟩, ⟨8, 253, 4, 2217327, 3444299, 82825193568, 81776885847, 0⟩, ⟨8, 174, 0, 3444300, 4490000, 0, 0, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon true 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_11_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_8 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_41
private def ivs_g5_2_12 : List AQInterval := [⟨8, 268, 6, 1565395, 2244517, 0, 0, 0⟩, ⟨8, 253, 4, 2244518, 3393499, 88416116679, 87195013682, 0⟩, ⟨8, 174, 0, 3393500, 4490000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon true 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_12_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_13 : statsWU 287 88 41 = (491904, 81068568, 28033516, 15884117928) := groupStats_287_88_41
private def ivs_g5_2_13 : List AQInterval := [⟨13, 283, 6, 1696466, 2453761, 22980407997, 20863546740, 0⟩, ⟨13, 269, 4, 2453762, 3572384, 214700336465, 213187851807, 0⟩, ⟨13, 186, 0, 3572385, 4490000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 13)
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (491904, 81068568, 28033516, 15884117928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon true 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_13.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_13_13.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_13 : statsWU 286 88 41 = (489888, 80489976, 27915825, 15718062024) := groupStats_286_88_41
private def ivs_g5_2_14 : List AQInterval := [⟨13, 289, 6, 1827537, 2548741, 0, 0, 0⟩, ⟨13, 272, 4, 2548742, 3678205, 210147778029, 207844225122, 0⟩, ⟨13, 186, 0, 3678206, 4490000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 13)
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (489888, 80489976, 27915825, 15718062024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon true 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_13.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_14_13.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_13 : statsWU 285 88 41 = (487872, 79913400, 27798134, 15553161288) := groupStats_285_88_41
private def ivs_g5_2_15 : List AQInterval := [⟨13, 286, 6, 1958608, 2120829, 0, 0, 0⟩, ⟨13, 274, 5, 2120830, 2798061, 106446464665, 100912035693, 0⟩, ⟨13, 280, 4, 2798062, 4085399, 129061361676, 127553004526, 0⟩, ⟨13, 186, 0, 4085400, 4490000, 0, 0, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 13)
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (487872, 79913400, 27798134, 15553161288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon true 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_13.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_15_13.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_8 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_41
private def ivs_g5_2_16 : List AQInterval := [⟨8, 268, 5, 2089679, 2884638, 30087061576, 28077326213, 0⟩, ⟨8, 246, 3, 2884639, 4303677, 122323652379, 121521297091, 0⟩, ⟨8, 174, 0, 4303678, 4490000, 0, 0, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon true 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_8 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_41
private def ivs_g5_2_17 : List AQInterval := [⟨8, 274, 5, 2220750, 3089866, 9382177769, 8335459602, 0⟩, ⟨8, 247, 3, 3089867, 4490000, 52639068403, 52085749241, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon true 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_17_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_8 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_41
private def ivs_g5_2_18 : List AQInterval := [⟨8, 280, 5, 2351821, 3217717, 3150928, 0, 0⟩, ⟨8, 247, 3, 3217718, 4490000, 21460758968, 20972789743, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon true 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_18_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_8 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_41
private def ivs_g5_2_19 : List AQInterval := [⟨8, 278, 5, 2482892, 2710031, 0, 0, 0⟩, ⟨8, 264, 4, 2710032, 3690344, 57789104938, 56475436602, 0⟩, ⟨8, 205, 1, 3690345, 4490000, 304469942375, 304375738573, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon true 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_13 : statsWU 280 88 41 = (477792, 77060760, 27209679, 14745844008) := groupStats_280_88_41
private def ivs_g5_2_20 : List AQInterval := [⟨13, 298, 5, 2613963, 3477596, 0, 0, 0⟩, ⟨13, 261, 3, 3477597, 4490000, 73179185524, 72575905953, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 13)
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (477792, 77060760, 27209679, 14745844008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon true 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_13.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_20_13.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_13 : statsWU 279 88 41 = (475776, 76496280, 27091988, 14587789608) := groupStats_279_88_41
private def ivs_g5_2_21 : List AQInterval := [⟨13, 302, 5, 2745034, 3460907, 0, 0, 0⟩, ⟨13, 262, 3, 3460908, 4490000, 127534017981, 126808949302, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 13)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475776, 76496280, 27091988, 14587789608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon true 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_13.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_13.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_2 : statsWU 188 66 29 = (177840, 19540075, 7523690, 2524884635) := groupStats_188_66_29
private def ivs_g5_2_22 : List AQInterval := [⟨2, 203, 3, 2876105, 3728197, 36177963540, 35807658762, 0⟩, ⟨2, 182, 2, 3728198, 4490000, 1498878777, 1362113099, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (177840, 19540075, 7523690, 2524884635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon true 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_8 : statsWU 261 83 41 = (398223, 59959501, 21425180, 10701133639) := groupStats_261_83_41
private def ivs_g5_2_23 : List AQInterval := [⟨8, 274, 4, 3007176, 4007037, 31922561531, 28742454981, 0⟩, ⟨8, 228, 2, 4007038, 4490000, 135694483859, 135296700295, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon true 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_8 : statsWU 260 83 41 = (396417, 59488135, 21325549, 10578107113) := groupStats_260_83_41
private def ivs_g5_2_24 : List AQInterval := [⟨8, 279, 4, 3138247, 4223193, 15112288222, 13742833367, 0⟩, ⟨8, 228, 2, 4223194, 4490000, 115403114981, 115105899195, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon true 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_8 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_41
private def ivs_g5_2_25 : List AQInterval := [⟨8, 284, 4, 3269318, 4394950, 6190587428, 5352868928, 0⟩, ⟨8, 229, 2, 4394951, 4490000, 96680167670, 96401261128, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon true 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_25_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_8 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) := groupStats_258_83_41
private def ivs_g5_2_26 : List AQInterval := [⟨8, 288, 4, 3400389, 4490000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon true 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_8 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) := groupStats_257_83_41
private def ivs_g5_2_27 : List AQInterval := [⟨8, 291, 4, 3531460, 4490000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon true 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_8 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) := groupStats_256_83_41
private def ivs_g5_2_28 : List AQInterval := [⟨8, 288, 4, 3662531, 4054616, 0, 0, 0⟩, ⟨8, 254, 3, 4054617, 4490000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon true 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_8.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_0 : statsWU 151 53 23 = (93372, 8239180, 3164316, 855520888) := groupStats_151_53_23
private def ivs_g5_2_29 : List AQInterval := [⟨0, 168, 2, 3793602, 4490000, 0, 0, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (93372, 8239180, 3164316, 855520888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon true 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_0 : statsWU 150 53 23 = (92628, 8126836, 3138344, 838556944) := groupStats_150_53_23
private def ivs_g5_2_30 : List AQInterval := [⟨0, 168, 2, 3924673, 4490000, 0, 0, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92628, 8126836, 3138344, 838556944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon true 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_2 : statsWU 179 66 29 = (167580, 17652235, 7076795, 2177453675) := groupStats_179_66_29
private def ivs_g5_2_31 : List AQInterval := [⟨2, 188, 2, 4055744, 4490000, 47933135062, 47729940584, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (167580, 17652235, 7076795, 2177453675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon true 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_8 : statsWU 252 83 41 = (381969, 55782223, 20528501, 9627464833) := groupStats_252_83_41
private def ivs_g5_2_32 : List AQInterval := [⟨8, 262, 3, 4186815, 4490000, 30232910406, 29624874487, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 8)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon true 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_8.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_8.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 32) :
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
  | _ + 33 => omega

private abbrev pB_g6_2_0 := baseRank_52_23
private abbrev pT_g6_2_0 := tailRank_52_23
private theorem hpT_g6_2_0 : buildWUTables 52 23 = (pB_g6_2_0, pT_g6_2_0) := rank_eq_52_23
private abbrev pB_g6_2_8 := baseRank_82_41
private abbrev pT_g6_2_8 := tailRank_82_41
private theorem hpT_g6_2_8 : buildWUTables 82 41 = (pB_g6_2_8, pT_g6_2_8) := rank_eq_82_41
private abbrev pB_g6_2_12 := baseRank_94_45
private abbrev pT_g6_2_12 := tailRank_94_45
private theorem hpT_g6_2_12 : buildWUTables 94 45 = (pB_g6_2_12, pT_g6_2_12) := rank_eq_94_45
private abbrev pB_g6_2_13 := baseRank_87_41
private abbrev pT_g6_2_13 := tailRank_87_41
private theorem hpT_g6_2_13 : buildWUTables 87 41 = (pB_g6_2_13, pT_g6_2_13) := rank_eq_87_41
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 8 => (pB_g6_2_8, pT_g6_2_8)
  | 12 => (pB_g6_2_12, pT_g6_2_12)
  | 13 => (pB_g6_2_13, pT_g6_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_8 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) := groupStats_280_82_41
private def ivs_g6_2_4 : List AQInterval := [⟨8, 236, 6, 513100, 1405657, 59160178376, 57313818771, 0⟩, ⟨8, 210, 2, 1405658, 3731131, 310764148374, 310313619295, 0⟩, ⟨8, 174, 0, 3731132, 4490000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423360, 67690119, 22556478, 12916960119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_8 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_41
private def ivs_g6_2_5 : List AQInterval := [⟨8, 242, 6, 644171, 1587743, 33238694810, 31779641057, 0⟩, ⟨8, 214, 2, 1587744, 4150958, 295430788948, 294950547770, 0⟩, ⟨8, 174, 0, 4150959, 4490000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_8 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_41
private def ivs_g6_2_6 : List AQInterval := [⟨8, 247, 6, 775242, 1733137, 9045437303, 7856411694, 0⟩, ⟨8, 215, 2, 1733138, 4233162, 282631093938, 282171871339, 0⟩, ⟨8, 174, 0, 4233163, 4490000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_8 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_41
private def ivs_g6_2_7 : List AQInterval := [⟨8, 251, 6, 906313, 1750274, 0, 0, 0⟩, ⟨8, 226, 3, 1750275, 3054752, 187822846526, 187011524132, 0⟩, ⟨8, 174, 0, 3054753, 4490000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_8 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_41
private def ivs_g6_2_8 : List AQInterval := [⟨8, 248, 6, 1037384, 1343301, 0, 0, 0⟩, ⟨8, 246, 5, 1343302, 2245699, 39823681244, 37593166405, 0⟩, ⟨8, 184, 0, 2245700, 4490000, 454391072570, 454504332756, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_8 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_41
private def ivs_g6_2_9 : List AQInterval := [⟨8, 252, 6, 1168455, 1287538, 0, 0, 0⟩, ⟨8, 242, 5, 1287539, 2018290, 54394452460, 52683791351, 0⟩, ⟨8, 231, 3, 2018291, 3341918, 163815453579, 162608057448, 0⟩, ⟨8, 174, 0, 3341919, 4490000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_8 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_41
private def ivs_g6_2_10 : List AQInterval := [⟨8, 249, 5, 1299526, 2153712, 61298882447, 59456236258, 0⟩, ⟨8, 256, 4, 2153713, 3505823, 44134048575, 43231015710, 0⟩, ⟨8, 174, 0, 3505824, 4490000, 0, 0, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_8 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_41
private def ivs_g6_2_11 : List AQInterval := [⟨8, 256, 5, 1430597, 2394422, 40175509296, 38855124791, 0⟩, ⟨8, 241, 3, 2394423, 4028234, 121413339485, 120629322823, 0⟩, ⟨8, 174, 0, 4028235, 4490000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_11_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_8 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_41
private def ivs_g6_2_12 : List AQInterval := [⟨8, 261, 5, 1561668, 2566353, 19449139803, 18444035243, 0⟩, ⟨8, 220, 2, 2566354, 4490000, 214842663635, 214401694260, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_12_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_8 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private def ivs_g6_2_13 : List AQInterval := [⟨8, 265, 5, 1692739, 2692036, 0, 0, 0⟩, ⟨8, 221, 2, 2692037, 4490000, 212348391238, 211922674503, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_13_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_8 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private def ivs_g6_2_14 : List AQInterval := [⟨8, 262, 5, 1823810, 2396507, 0, 0, 0⟩, ⟨8, 262, 4, 2396508, 3659853, 28304785133, 27366443536, 0⟩, ⟨8, 174, 0, 3659854, 4490000, 0, 0, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_14_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_13 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private def ivs_g6_2_15 : List AQInterval := [⟨13, 283, 5, 1954881, 2918153, 28074376013, 26885727327, 0⟩, ⟨13, 261, 3, 2918154, 4432017, 261177623725, 260159294981, 0⟩, ⟨13, 186, 0, 4432018, 4490000, 0, 0, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 13)
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (478695, 78299039, 26990558, 15231989689)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_13.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_15_13.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_13 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private def ivs_g6_2_16 : List AQInterval := [⟨13, 288, 5, 2085952, 3034303, 0, 0, 0⟩, ⟨13, 261, 3, 3034304, 4490000, 182495810005, 181730615067, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 13)
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (476721, 77736449, 26876563, 15071651539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_13.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_16_13.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_13 : statsWU 283 87 41 = (474747, 77175833, 26762568, 14912436595) := groupStats_283_87_41
private def ivs_g6_2_17 : List AQInterval := [⟨13, 284, 5, 2217023, 2684474, 0, 0, 0⟩, ⟨13, 279, 4, 2684475, 3843797, 81934930942, 80438119966, 0⟩, ⟨13, 192, 0, 3843798, 4490000, 974087394962, 974279566372, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 13)
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (474747, 77175833, 26762568, 14912436595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_13.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_17_13.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_12 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) := groupStats_287_94_45
private def ivs_g6_2_18 : List AQInterval := [⟨12, 300, 5, 2348094, 3325522, 9756401779, 8368363672, 0⟩, ⟨12, 264, 3, 3325523, 4490000, 61405685692, 60740134747, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 12)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (554300, 92125925, 33731685, 18100562425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_12.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_12.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_8 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_41
private def ivs_g6_2_19 : List AQInterval := [⟨8, 265, 4, 2479165, 3528565, 33226790341, 32206542202, 0⟩, ⟨8, 224, 2, 3528566, 4490000, 161291842879, 160839523086, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_8 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private def ivs_g6_2_20 : List AQInterval := [⟨8, 270, 4, 2610236, 3741584, 16582417731, 15774065699, 0⟩, ⟨8, 225, 2, 3741585, 4490000, 120359662726, 120023751182, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_20_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_8 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private def ivs_g6_2_21 : List AQInterval := [⟨8, 274, 4, 2741307, 3906781, 141719966, 0, 0⟩, ⟨8, 225, 2, 3906782, 4490000, 124934016520, 124575215210, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_21_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_8 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g6_2_22 : List AQInterval := [⟨8, 279, 4, 2872378, 3995230, 0, 0, 0⟩, ⟨8, 227, 2, 3995231, 4490000, 104479230543, 104158148065, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_22_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_8 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g6_2_23 : List AQInterval := [⟨8, 279, 4, 3003449, 3839049, 0, 0, 0⟩, ⟨8, 252, 3, 3839050, 4490000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_23_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_13 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) := groupStats_276_87_41
private def ivs_g6_2_24 : List AQInterval := [⟨13, 296, 4, 3134520, 4288530, 19677097675, 18088383126, 0⟩, ⟨13, 243, 2, 4288531, 4490000, 323331899118, 322681294131, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 13)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (460929, 73306793, 25964603, 13829050123)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_13.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_13.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_13 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) := groupStats_275_87_41
private def ivs_g6_2_25 : List AQInterval := [⟨13, 300, 4, 3265591, 4390562, 2999092872, 2024108225, 0⟩, ⟨13, 244, 2, 4390563, 4490000, 328841971395, 327692750120, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 13)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458955, 72761969, 25850608, 13678678699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_13.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_13.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_13 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) := groupStats_274_87_41
private def ivs_g6_2_26 : List AQInterval := [⟨13, 304, 4, 3396662, 4370010, 0, 0, 0⟩, ⟨13, 247, 2, 4370011, 4490000, 342533256208, 341138860219, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 13)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456981, 72219119, 25736613, 13529394949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_13.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_13.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_0 : statsWU 153 52 23 = (92160, 8204100, 3073160, 861790860) := groupStats_153_52_23
private def ivs_g6_2_27 : List AQInterval := [⟨0, 170, 2, 3527733, 4490000, 7800333165, 7588699633, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92160, 8204100, 3073160, 861790860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_0 : statsWU 152 52 23 = (91440, 8093940, 3048460, 844936380) := groupStats_152_52_23
private def ivs_g6_2_28 : List AQInterval := [⟨0, 170, 2, 3658804, 4490000, 0, 0, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91440, 8093940, 3048460, 844936380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_8 : statsWU 255 82 41 = (379260, 55871319, 20152853, 9747228519) := groupStats_255_82_41
private def ivs_g6_2_29 : List AQInterval := [⟨8, 264, 3, 3789875, 4490000, 44858044029, 43886016380, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_8 : statsWU 254 82 41 = (377496, 55421499, 20056708, 9632524419) := groupStats_254_82_41
private def ivs_g6_2_30 : List AQInterval := [⟨8, 262, 3, 3920946, 4490000, 22583457225, 21389821791, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_8 : statsWU 253 82 41 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_41
private def ivs_g6_2_31 : List AQInterval := [⟨8, 262, 3, 4052017, 4490000, 17160383004, 16378667645, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_31_8.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_8 : statsWU 252 82 41 = (373968, 54527151, 19864418, 9405806319) := groupStats_252_82_41
private def ivs_g6_2_32 : List AQInterval := [⟨8, 263, 3, 4183088, 4490000, 1889412658, 1504330998, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 8)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_8.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_8.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
