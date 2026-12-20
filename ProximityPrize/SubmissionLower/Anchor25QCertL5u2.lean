import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup25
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
private abbrev pB_g5_2_10 := baseRank_53_23
private abbrev pT_g5_2_10 := tailRank_53_23
private theorem hpT_g5_2_10 : buildWUTables 53 23 = (pB_g5_2_10, pT_g5_2_10) := rank_eq_53_23
private abbrev pB_g5_2_11 := baseRank_83_41
private abbrev pT_g5_2_11 := tailRank_83_41
private theorem hpT_g5_2_11 : buildWUTables 83 41 = (pB_g5_2_11, pT_g5_2_11) := rank_eq_83_41
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_2_0, pT_g5_2_0)
  | 1 => (pB_g5_2_1, pT_g5_2_1)
  | 2 => (pB_g5_2_2, pT_g5_2_2)
  | 10 => (pB_g5_2_10, pT_g5_2_10)
  | 11 => (pB_g5_2_11, pT_g5_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_2 : statsWU 297 88 41 = (512064, 86965368, 29210426, 17609098248) := groupStats_297_88_41
private theorem hst_g5_2_3_11 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) := groupStats_281_83_41
private def ivs_g5_2_3 : List AQInterval := [⟨11, 238, 8, 388008, 759060, 0, 0, 0⟩, ⟨11, 240, 8, 759061, 790053, 0, 0, 0⟩, ⟨11, 242, 7, 790054, 1011783, 38153635593, 37207392048, 0⟩, ⟨2, 262, 7, 1011784, 1225299, 89350814161, 88233750647, 0⟩, ⟨11, 251, 6, 1225300, 1463599, 69697955556, 68872475838, 0⟩, ⟨11, 251, 6, 1463600, 1521603, 0, 0, 0⟩, ⟨11, 221, 2, 1521604, 6000000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (512064, 86965368, 29210426, 17609098248)
  | 11 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon false 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_3_2.symm | inr hi => subst hi; exact hst_g5_2_3_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_2 : statsWU 296 88 41 = (510048, 86366616, 29092735, 17431268904) := groupStats_296_88_41
private theorem hst_g5_2_4_11 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_41
private def ivs_g5_2_4 : List AQInterval := [⟨2, 255, 8, 519079, 608597, 124335818649, 122977996470, 0⟩, ⟨2, 258, 8, 608598, 900653, 63001503507, 61684979253, 0⟩, ⟨2, 258, 8, 900654, 961313, 0, 0, 0⟩, ⟨11, 247, 7, 961314, 1147782, 0, 0, 0⟩, ⟨2, 267, 7, 1147783, 1372729, 0, 0, 0⟩, ⟨11, 255, 6, 1372730, 1631020, 0, 0, 0⟩, ⟨11, 256, 6, 1631021, 1660396, 0, 0, 0⟩, ⟨11, 223, 2, 1660397, 6000000, 0, 0, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (510048, 86366616, 29092735, 17431268904)
  | 11 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon false 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_4_2.symm | inr hi => subst hi; exact hst_g5_2_4_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_2 : statsWU 295 88 41 = (508032, 85769880, 28975044, 17254635048) := groupStats_295_88_41
private theorem hst_g5_2_5_11 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private def ivs_g5_2_5 : List AQInterval := [⟨2, 263, 8, 650150, 1030328, 0, 0, 0⟩, ⟨2, 262, 7, 1030329, 1205908, 88182814161, 87065895552, 0⟩, ⟨2, 263, 7, 1205909, 1264178, 0, 0, 0⟩, ⟨11, 252, 6, 1264179, 1511645, 37642015131, 36846549804, 0⟩, ⟨11, 261, 6, 1511646, 1789191, 0, 0, 0⟩, ⟨11, 224, 2, 1789192, 6000000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (508032, 85769880, 28975044, 17254635048)
  | 11 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon false 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_5_2.symm | inr hi => subst hi; exact hst_g5_2_5_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_2 : statsWU 294 88 41 = (506016, 85175160, 28857353, 17079192648) := groupStats_294_88_41
private theorem hst_g5_2_6_11 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private def ivs_g5_2_6 : List AQInterval := [⟨11, 247, 7, 781221, 1056254, 40913566779, 39939456216, 0⟩, ⟨11, 249, 7, 1056255, 1169005, 0, 0, 0⟩, ⟨2, 267, 7, 1169006, 1354297, 0, 0, 0⟩, ⟨11, 254, 6, 1354298, 1578952, 0, 0, 0⟩, ⟨11, 255, 6, 1578953, 1610259, 8740051192, 7964639129, 0⟩, ⟨2, 275, 6, 1610260, 1873327, 0, 0, 0⟩, ⟨2, 278, 6, 1873328, 1963129, 0, 0, 0⟩, ⟨11, 227, 2, 1963130, 6000000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (506016, 85175160, 28857353, 17079192648)
  | 11 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon false 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_6_2.symm | inr hi => subst hi; exact hst_g5_2_6_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_2 : statsWU 293 88 41 = (504000, 84582456, 28739662, 16904937672) := groupStats_293_88_41
private theorem hst_g5_2_7_11 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_41
private def ivs_g5_2_7 : List AQInterval := [⟨11, 254, 7, 912292, 1243553, 0, 0, 0⟩, ⟨11, 250, 6, 1243554, 1383697, 67321967409, 66501664968, 0⟩, ⟨11, 251, 6, 1383698, 1461566, 0, 0, 0⟩, ⟨11, 259, 6, 1461567, 1707352, 13512003158, 12716574355, 0⟩, ⟨2, 279, 6, 1707353, 1983407, 0, 0, 0⟩, ⟨2, 280, 6, 1983408, 2011695, 0, 0, 0⟩, ⟨11, 254, 4, 2011696, 2491555, 145800668757, 145243223589, 0⟩, ⟨11, 254, 4, 2491556, 2839845, 0, 0, 0⟩, ⟨11, 227, 2, 2839846, 6000000, 0, 0, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (504000, 84582456, 28739662, 16904937672)
  | 11 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon false 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_7_2.symm | inr hi => subst hi; exact hst_g5_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_2 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) := groupStats_292_88_41
private theorem hst_g5_2_8_11 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_41
private def ivs_g5_2_8 : List AQInterval := [⟨2, 267, 7, 1043363, 1170145, 93222738102, 92074998795, 0⟩, ⟨2, 272, 7, 1170146, 1406737, 39971568381, 38842456314, 0⟩, ⟨11, 257, 6, 1406738, 1597706, 43243955556, 42423726957, 0⟩, ⟨11, 256, 6, 1597707, 1616164, 0, 0, 0⟩, ⟨2, 275, 6, 1616165, 1844588, 42372084867, 41447719992, 0⟩, ⟨11, 260, 5, 1844589, 2107796, 62580340941, 61909271991, 0⟩, ⟨11, 261, 5, 2107797, 2177915, 0, 0, 0⟩, ⟨11, 258, 4, 2177916, 2661696, 127740668757, 127186808499, 0⟩, ⟨11, 256, 4, 2661697, 2827993, 0, 0, 0⟩, ⟨11, 229, 2, 2827994, 6000000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (501984, 83991768, 28621971, 16731866088)
  | 11 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon false 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_8_2.symm | inr hi => subst hi; exact hst_g5_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_2 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private theorem hst_g5_2_9_11 : statsWU 275 83 41 = (423507, 66748255, 22820014, 12524324953) := groupStats_275_83_41
private def ivs_g5_2_9 : List AQInterval := [⟨2, 275, 7, 1174434, 1479391, 0, 0, 0⟩, ⟨11, 260, 6, 1479392, 1708158, 14371991212, 13571649137, 0⟩, ⟨11, 260, 6, 1708159, 1718435, 0, 0, 0⟩, ⟨2, 279, 6, 1718436, 1964443, 0, 0, 0⟩, ⟨2, 280, 6, 1964444, 1993083, 0, 0, 0⟩, ⟨11, 264, 5, 1993084, 2292566, 9736401141, 9099721125, 0⟩, ⟨11, 260, 4, 2292567, 2677204, 131878652846, 131317654528, 0⟩, ⟨11, 259, 4, 2677205, 2885600, 0, 0, 0⟩, ⟨11, 230, 2, 2885601, 6000000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499968, 83403096, 28504280, 16559973864)
  | 11 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon false 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_9_2.symm | inr hi => subst hi; exact hst_g5_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_0 : statsWU 295 95 45 = (582981, 99374605, 35857460, 20053488745) := groupStats_295_95_45
private theorem hst_g5_2_10_2 : statsWU 290 88 41 = (497952, 82816440, 28386589, 16389256968) := groupStats_290_88_41
private theorem hst_g5_2_10_11 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_41
private def ivs_g5_2_10 : List AQInterval := [⟨11, 256, 6, 1305505, 1538841, 41233967409, 40418843436, 0⟩, ⟨11, 257, 6, 1538842, 1616106, 0, 0, 0⟩, ⟨11, 263, 6, 1616107, 1782619, 0, 0, 0⟩, ⟨2, 281, 6, 1782620, 2011206, 0, 0, 0⟩, ⟨2, 282, 6, 2011207, 2038812, 0, 0, 0⟩, ⟨11, 266, 5, 2038813, 2316672, 42468330974, 41797297357, 0⟩, ⟨11, 266, 5, 2316673, 2355040, 0, 0, 0⟩, ⟨0, 290, 5, 2355041, 2709679, 61793023494, 60921284145, 0⟩, ⟨0, 291, 5, 2709680, 2757649, 0, 0, 0⟩, ⟨0, 243, 2, 2757650, 6000000, 0, 0, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (582981, 99374605, 35857460, 20053488745)
  | 2 => (497952, 82816440, 28386589, 16389256968)
  | 11 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon false 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_10_2.symm | inr hi => subst hi; exact hst_g5_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_0 : statsWU 294 95 45 = (580635, 98682535, 35709455, 19849328095) := groupStats_294_95_45
private theorem hst_g5_2_11_2 : statsWU 289 88 41 = (495936, 82231800, 28268898, 16219711368) := groupStats_289_88_41
private theorem hst_g5_2_11_11 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_41
private def ivs_g5_2_11 : List AQInterval := [⟨11, 263, 6, 1436576, 1737707, 17029955556, 16214930436, 0⟩, ⟨11, 263, 6, 1737708, 1765135, 0, 0, 0⟩, ⟨2, 280, 6, 1765136, 1971240, 0, 0, 0⟩, ⟨0, 292, 6, 1971241, 2241513, 14525304237, 13453283946, 0⟩, ⟨11, 272, 5, 2241514, 2554320, 0, 0, 0⟩, ⟨11, 273, 5, 2554321, 2586914, 0, 0, 0⟩, ⟨11, 267, 4, 2586915, 2996729, 93662660792, 93112402912, 0⟩, ⟨11, 267, 4, 2996730, 3157192, 0, 0, 0⟩, ⟨11, 233, 2, 3157193, 6000000, 0, 0, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (580635, 98682535, 35709455, 19849328095)
  | 2 => (495936, 82231800, 28268898, 16219711368)
  | 11 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon false 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_11_2.symm | inr hi => subst hi; exact hst_g5_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_0 : statsWU 293 95 45 = (578289, 97992811, 35561450, 19646549239) := groupStats_293_95_45
private theorem hst_g5_2_12_2 : statsWU 288 88 41 = (493920, 81649176, 28151207, 16051333032) := groupStats_288_88_41
private theorem hst_g5_2_12_11 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_41
private def ivs_g5_2_12 : List AQInterval := [⟨11, 267, 6, 1567647, 1810188, 0, 0, 0⟩, ⟨2, 283, 6, 1810189, 2042118, 0, 0, 0⟩, ⟨0, 294, 6, 2042119, 2288324, 0, 0, 0⟩, ⟨0, 295, 6, 2288325, 2314088, 0, 0, 0⟩, ⟨11, 275, 5, 2314089, 2639185, 0, 0, 0⟩, ⟨0, 299, 5, 2639186, 3033184, 0, 0, 0⟩, ⟨0, 300, 5, 3033185, 3067478, 0, 0, 0⟩, ⟨0, 247, 2, 3067479, 6000000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (578289, 97992811, 35561450, 19646549239)
  | 2 => (493920, 81649176, 28151207, 16051333032)
  | 11 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon false 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_12_2.symm | inr hi => subst hi; exact hst_g5_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_0 : statsWU 292 95 45 = (575943, 97305433, 35413445, 19445147485) := groupStats_292_95_45
private theorem hst_g5_2_13_2 : statsWU 287 88 41 = (491904, 81068568, 28033516, 15884117928) := groupStats_287_88_41
private theorem hst_g5_2_13_11 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_41
private def ivs_g5_2_13 : List AQInterval := [⟨2, 283, 6, 1698718, 1938849, 57703179391, 56735038517, 0⟩, ⟨2, 283, 6, 1938850, 2027976, 592858308, 0, 0⟩, ⟨0, 293, 6, 2027977, 2250608, 0, 0, 0⟩, ⟨11, 272, 5, 2250609, 2530684, 0, 0, 0⟩, ⟨0, 295, 5, 2530685, 2881636, 0, 0, 0⟩, ⟨0, 296, 5, 2881637, 2918438, 0, 0, 0⟩, ⟨0, 289, 4, 2918439, 3407685, 178155043454, 177435592114, 0⟩, ⟨0, 290, 4, 3407686, 3593948, 0, 0, 0⟩, ⟨0, 293, 3, 3593949, 6000000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (575943, 97305433, 35413445, 19445147485)
  | 2 => (491904, 81068568, 28033516, 15884117928)
  | 11 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon false 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_13_2.symm | inr hi => subst hi; exact hst_g5_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_0 : statsWU 291 95 45 = (573597, 96620401, 35265440, 19245118141) := groupStats_291_95_45
private theorem hst_g5_2_14_1 : statsWU 196 66 29 = (186960, 21295675, 7920930, 2862885515) := groupStats_196_66_29
private theorem hst_g5_2_14_2 : statsWU 286 88 41 = (489888, 80489976, 27915825, 15718062024) := groupStats_286_88_41
private def ivs_g5_2_14 : List AQInterval := [⟨2, 287, 6, 1829789, 2093858, 0, 0, 0⟩, ⟨0, 297, 6, 2093859, 2321330, 26326828917, 25223442450, 0⟩, ⟨0, 297, 6, 2321331, 2339198, 0, 0, 0⟩, ⟨2, 286, 5, 2339199, 2609112, 59050865171, 58275411820, 0⟩, ⟨2, 286, 5, 2609113, 2634936, 5492520799, 4745796353, 0⟩, ⟨0, 299, 5, 2634937, 3016295, 0, 0, 0⟩, ⟨1, 206, 3, 3016296, 3519180, 0, 0, 0⟩, ⟨1, 207, 3, 3519181, 3574192, 0, 0, 0⟩, ⟨1, 201, 2, 3574193, 6000000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2)))
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (573597, 96620401, 35265440, 19245118141)
  | 1 => (186960, 21295675, 7920930, 2862885515)
  | 2 => (489888, 80489976, 27915825, 15718062024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon false 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_14_1.symm | inr hi => subst hi; exact hst_g5_2_14_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_0 : statsWU 290 95 45 = (571251, 95937715, 35117435, 19046456515) := groupStats_290_95_45
private theorem hst_g5_2_15_1 : statsWU 195 66 29 = (185820, 21072235, 7871275, 2819091275) := groupStats_195_66_29
private theorem hst_g5_2_15_11 : statsWU 269 83 41 = (412671, 63795445, 22222228, 11719652623) := groupStats_269_83_41
private def ivs_g5_2_15 : List AQInterval := [⟨0, 293, 6, 1960860, 2224339, 0, 0, 0⟩, ⟨0, 296, 6, 2224340, 2300605, 0, 0, 0⟩, ⟨11, 273, 5, 2300606, 2535856, 0, 0, 0⟩, ⟨0, 296, 5, 2535857, 2861747, 83965747199, 83060967922, 0⟩, ⟨0, 296, 5, 2861748, 2898950, 0, 0, 0⟩, ⟨1, 203, 3, 2898951, 3316549, 12793145756, 12611223682, 0⟩, ⟨1, 204, 3, 3316550, 3392378, 0, 0, 0⟩, ⟨1, 193, 2, 3392379, 4173062, 134815683195, 134673186000, 0⟩, ⟨1, 192, 2, 4173063, 5017914, 0, 0, 0⟩, ⟨1, 202, 2, 5017915, 6000000, 0, 0, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571251, 95937715, 35117435, 19046456515)
  | 1 => (185820, 21072235, 7871275, 2819091275)
  | 11 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon false 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_15_1.symm | inr hi => subst hi; exact hst_g5_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_0 : statsWU 289 95 45 = (568905, 95257375, 34969430, 18849157915) := groupStats_289_95_45
private theorem hst_g5_2_16_1 : statsWU 194 66 29 = (184680, 20849935, 7821620, 2775742775) := groupStats_194_66_29
private def ivs_g5_2_16 : List AQInterval := [⟨0, 301, 6, 2091931, 2377312, 0, 0, 0⟩, ⟨0, 289, 5, 2377313, 2572726, 119933772515, 119034581410, 0⟩, ⟨0, 291, 5, 2572727, 2682011, 64359410710, 63482277719, 0⟩, ⟨0, 300, 5, 2682012, 3032075, 0, 0, 0⟩, ⟨1, 206, 3, 3032076, 3501630, 0, 0, 0⟩, ⟨1, 207, 3, 3501631, 3557956, 0, 0, 0⟩, ⟨1, 196, 2, 3557957, 4407904, 126626880691, 126484405331, 0⟩, ⟨1, 195, 2, 4407905, 5206132, 0, 0, 0⟩, ⟨1, 204, 2, 5206133, 6000000, 0, 0, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568905, 95257375, 34969430, 18849157915)
  | 1 => (184680, 20849935, 7821620, 2775742775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon false 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_16_0.symm | inr hi => subst hi; exact hst_g5_2_16_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_0 : statsWU 288 95 45 = (566559, 94579381, 34821425, 18653217649) := groupStats_288_95_45
private theorem hst_g5_2_17_1 : statsWU 193 66 29 = (183540, 20628775, 7771965, 2732837735) := groupStats_193_66_29
private theorem hst_g5_2_17_11 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_41
private def ivs_g5_2_17 : List AQInterval := [⟨11, 273, 5, 2223002, 2452266, 22182311111, 21507418654, 0⟩, ⟨11, 274, 5, 2452267, 2532310, 0, 0, 0⟩, ⟨0, 294, 5, 2532311, 2776855, 74890572515, 73996969582, 0⟩, ⟨0, 294, 5, 2776856, 2800521, 11841036301, 10980578501, 0⟩, ⟨0, 304, 5, 2800522, 3156025, 0, 0, 0⟩, ⟨1, 209, 3, 3156026, 3648934, 0, 0, 0⟩, ⟨1, 210, 3, 3648935, 3697077, 0, 0, 0⟩, ⟨1, 197, 2, 3697078, 4520270, 112927683195, 112787901480, 0⟩, ⟨1, 196, 2, 4520271, 5177788, 0, 0, 0⟩, ⟨1, 205, 2, 5177789, 6000000, 0, 0, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (566559, 94579381, 34821425, 18653217649)
  | 1 => (183540, 20628775, 7771965, 2732837735)
  | 11 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon false 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_17_1.symm | inr hi => subst hi; exact hst_g5_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_0 : statsWU 287 95 45 = (564213, 93903733, 34673420, 18458631025) := groupStats_287_95_45
private theorem hst_g5_2_18_1 : statsWU 192 66 29 = (182400, 20408755, 7722310, 2690373875) := groupStats_192_66_29
private theorem hst_g5_2_18_11 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_41
private def ivs_g5_2_18 : List AQInterval := [⟨11, 277, 5, 2354073, 2598280, 0, 0, 0⟩, ⟨0, 298, 5, 2598281, 2886492, 88218522016, 87303217475, 0⟩, ⟨0, 299, 5, 2886493, 2976107, 0, 0, 0⟩, ⟨1, 204, 3, 2976108, 3361617, 0, 0, 0⟩, ⟨1, 205, 3, 3361618, 3423402, 0, 0, 0⟩, ⟨0, 302, 4, 3423403, 3980607, 69988633257, 69278553102, 0⟩, ⟨0, 302, 4, 3980608, 4016468, 0, 0, 0⟩, ⟨0, 266, 2, 4016469, 5401346, 568664711535, 568241440854, 0⟩, ⟨0, 263, 2, 5401347, 6000000, 0, 0, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564213, 93903733, 34673420, 18458631025)
  | 1 => (182400, 20408755, 7722310, 2690373875)
  | 11 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon false 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_18_1.symm | inr hi => subst hi; exact hst_g5_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_0 : statsWU 286 95 45 = (561867, 93230431, 34525415, 18265393351) := groupStats_286_95_45
private theorem hst_g5_2_19_1 : statsWU 191 66 29 = (181260, 20189875, 7672655, 2648348915) := groupStats_191_66_29
private def ivs_g5_2_19 : List AQInterval := [⟨0, 294, 5, 2485144, 2680945, 133514509479, 132588608214, 0⟩, ⟨0, 295, 5, 2680946, 2809217, 0, 0, 0⟩, ⟨0, 304, 5, 2809218, 3135010, 0, 0, 0⟩, ⟨1, 208, 3, 3135011, 3582077, 0, 0, 0⟩, ⟨0, 306, 4, 3582078, 4166355, 32452633257, 31747209912, 0⟩, ⟨0, 307, 4, 4166356, 4226529, 0, 0, 0⟩, ⟨0, 263, 2, 4226530, 6000000, 0, 0, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (561867, 93230431, 34525415, 18265393351)
  | 1 => (181260, 20189875, 7672655, 2648348915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon false 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_19_0.symm | inr hi => subst hi; exact hst_g5_2_19_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_0 : statsWU 285 95 45 = (559521, 92559475, 34377410, 18073499935) := groupStats_285_95_45
private theorem hst_g5_2_20_1 : statsWU 190 66 29 = (180120, 19972135, 7623000, 2606760575) := groupStats_190_66_29
private def ivs_g5_2_20 : List AQInterval := [⟨0, 302, 5, 2616215, 2954836, 97975272104, 97038942046, 0⟩, ⟨0, 302, 5, 2954837, 3056975, 0, 0, 0⟩, ⟨1, 205, 3, 3056976, 3401432, 0, 0, 0⟩, ⟨0, 300, 4, 3401433, 3882216, 60244653672, 59543887137, 0⟩, ⟨0, 301, 4, 3882217, 3951145, 0, 0, 0⟩, ⟨1, 198, 2, 3951146, 4731077, 66450895886, 66321918526, 0⟩, ⟨1, 198, 2, 4731078, 5021676, 0, 0, 0⟩, ⟨1, 209, 2, 5021677, 6000000, 0, 0, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (559521, 92559475, 34377410, 18073499935)
  | 1 => (180120, 19972135, 7623000, 2606760575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon false 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_20_0.symm | inr hi => subst hi; exact hst_g5_2_20_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_0 : statsWU 284 95 45 = (557175, 91890865, 34229405, 17882946085) := groupStats_284_95_45
private theorem hst_g5_2_21_1 : statsWU 189 66 29 = (178980, 19755535, 7573345, 2565606575) := groupStats_189_66_29
private def ivs_g5_2_21 : List AQInterval := [⟨0, 308, 5, 2747286, 3158500, 56039259730, 55103219879, 0⟩, ⟨0, 308, 5, 3158501, 3234309, 0, 0, 0⟩, ⟨1, 210, 3, 3234310, 3659744, 0, 0, 0⟩, ⟨0, 307, 4, 3659745, 4209668, 0, 0, 0⟩, ⟨0, 308, 4, 4209669, 4252107, 0, 0, 0⟩, ⟨1, 204, 2, 4252108, 5271554, 50057290778, 49928319373, 0⟩, ⟨1, 204, 2, 5271555, 5546611, 0, 0, 0⟩, ⟨1, 210, 2, 5546612, 6000000, 0, 0, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557175, 91890865, 34229405, 17882946085)
  | 1 => (178980, 19755535, 7573345, 2565606575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon false 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_21_0.symm | inr hi => subst hi; exact hst_g5_2_21_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_0 : statsWU 283 95 45 = (554829, 91224601, 34081400, 17693727109) := groupStats_283_95_45
private theorem hst_g5_2_22_1 : statsWU 188 66 29 = (177840, 19540075, 7523690, 2524884635) := groupStats_188_66_29
private theorem hst_g5_2_22_10 : statsWU 158 53 23 = (98580, 9046420, 3346120, 980663920) := groupStats_158_53_23
private def ivs_g5_2_22 : List AQInterval := [⟨0, 312, 5, 2878357, 3321213, 0, 0, 0⟩, ⟨0, 313, 5, 3321214, 3342209, 0, 0, 0⟩, ⟨0, 299, 4, 3342210, 3716400, 164234982628, 163493110316, 0⟩, ⟨0, 299, 4, 3716401, 3829978, 0, 0, 0⟩, ⟨10, 175, 2, 3829979, 4444220, 0, 0, 0⟩, ⟨1, 207, 2, 4444221, 5504841, 41865288239, 41736325171, 0⟩, ⟨1, 206, 2, 5504842, 5652600, 0, 0, 0⟩, ⟨1, 211, 2, 5652601, 6000000, 0, 0, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554829, 91224601, 34081400, 17693727109)
  | 1 => (177840, 19540075, 7523690, 2524884635)
  | 10 => (98580, 9046420, 3346120, 980663920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon false 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_22_1.symm | inr hi => subst hi; exact hst_g5_2_22_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_0 : statsWU 282 95 45 = (552483, 90560683, 33933395, 17505838315) := groupStats_282_95_45
private theorem hst_g5_2_23_1 : statsWU 187 66 29 = (176700, 19325755, 7474035, 2484592475) := groupStats_187_66_29
private theorem hst_g5_2_23_10 : statsWU 157 53 23 = (97836, 8928868, 3320148, 962090704) := groupStats_157_53_23
private def ivs_g5_2_23 : List AQInterval := [⟨1, 206, 3, 3009428, 3293778, 35833122916, 35639274962, 0⟩, ⟨1, 206, 3, 3293779, 3424888, 0, 0, 0⟩, ⟨0, 302, 4, 3424889, 3880531, 122417392702, 121684707764, 0⟩, ⟨0, 301, 4, 3880532, 3919048, 8740684436, 8058520924, 0⟩, ⟨10, 176, 2, 3919049, 4512477, 0, 0, 0⟩, ⟨1, 208, 2, 4512478, 5533015, 44514885711, 44384590311, 0⟩, ⟨1, 207, 2, 5533016, 5684298, 0, 0, 0⟩, ⟨1, 211, 2, 5684299, 5998172, 0, 0, 0⟩, ⟨1, 212, 2, 5998173, 6000000, 0, 0, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552483, 90560683, 33933395, 17505838315)
  | 1 => (176700, 19325755, 7474035, 2484592475)
  | 10 => (97836, 8928868, 3320148, 962090704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon false 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_23_1.symm | inr hi => subst hi; exact hst_g5_2_23_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_0 : statsWU 281 95 45 = (550137, 89899111, 33785390, 17319275011) := groupStats_281_95_45
private theorem hst_g5_2_24_1 : statsWU 186 66 29 = (175560, 19112575, 7424380, 2444727815) := groupStats_186_66_29
private def ivs_g5_2_24 : List AQInterval := [⟨1, 211, 3, 3140499, 3549866, 24540315444, 24344902119, 0⟩, ⟨1, 210, 3, 3549867, 3624803, 0, 0, 0⟩, ⟨0, 307, 4, 3624804, 4160894, 35060623082, 34350836707, 0⟩, ⟨0, 307, 4, 4160895, 4182275, 0, 0, 0⟩, ⟨1, 202, 2, 4182276, 4890312, 76566085711, 76431813959, 0⟩, ⟨1, 201, 2, 4890313, 5140649, 0, 0, 0⟩, ⟨1, 212, 2, 5140650, 6000000, 0, 0, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550137, 89899111, 33785390, 17319275011)
  | 1 => (175560, 19112575, 7424380, 2444727815)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon false 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_24_0.symm | inr hi => subst hi; exact hst_g5_2_24_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_0 : statsWU 280 95 45 = (547791, 89239885, 33637385, 17134032505) := groupStats_280_95_45
private theorem hst_g5_2_25_1 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) := groupStats_185_66_29
private def ivs_g5_2_25 : List AQInterval := [⟨1, 213, 3, 3271570, 3741618, 0, 0, 0⟩, ⟨1, 214, 3, 3741619, 3781487, 0, 0, 0⟩, ⟨0, 311, 4, 3781488, 4340522, 0, 0, 0⟩, ⟨1, 204, 2, 4340523, 5204595, 49641290778, 49512370983, 0⟩, ⟨1, 204, 2, 5204596, 5412155, 0, 0, 0⟩, ⟨1, 212, 2, 5412156, 6000000, 0, 0, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (547791, 89239885, 33637385, 17134032505)
  | 1 => (174420, 18900535, 7374725, 2405288375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon false 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_25_0.symm | inr hi => subst hi; exact hst_g5_2_25_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_0 : statsWU 279 95 45 = (545445, 88583005, 33489380, 16950106105) := groupStats_279_95_45
private def ivs_g5_2_26 : List AQInterval := [⟨0, 301, 4, 3402641, 3809136, 115063802803, 114336040268, 0⟩, ⟨0, 302, 4, 3809137, 3931175, 12315074164, 11628389219, 0⟩, ⟨0, 314, 4, 3931176, 4444426, 0, 0, 0⟩, ⟨0, 298, 3, 4444427, 5163468, 150091486416, 149551372680, 0⟩, ⟨0, 298, 3, 5163469, 5245930, 0, 0, 0⟩, ⟨0, 310, 3, 5245931, 5998704, 0, 0, 0⟩, ⟨0, 311, 3, 5998705, 6000000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545445, 88583005, 33489380, 16950106105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon false 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_0 : statsWU 278 95 45 = (543099, 87928471, 33341375, 16767491119) := groupStats_278_95_45
private def ivs_g5_2_27 : List AQInterval := [⟨0, 307, 4, 3533712, 3987885, 136436542633, 135682241045, 0⟩, ⟨0, 307, 4, 3987886, 4151183, 0, 0, 0⟩, ⟨0, 320, 4, 4151184, 4641103, 0, 0, 0⟩, ⟨0, 303, 3, 4641104, 5463525, 130699471120, 130155690692, 0⟩, ⟨0, 303, 3, 5463526, 5583413, 0, 0, 0⟩, ⟨0, 311, 3, 5583414, 6000000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543099, 87928471, 33341375, 16767491119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon false 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_0 : statsWU 277 95 45 = (540753, 87276283, 33193370, 16586182855) := groupStats_277_95_45
private def ivs_g5_2_28 : List AQInterval := [⟨0, 312, 4, 3664783, 4206177, 102532532716, 101778500294, 0⟩, ⟨0, 312, 4, 4206178, 4350216, 0, 0, 0⟩, ⟨0, 324, 4, 4350217, 4753545, 0, 0, 0⟩, ⟨0, 305, 3, 4753546, 5610772, 95349078760, 94812717071, 0⟩, ⟨0, 305, 3, 5610773, 5698783, 0, 0, 0⟩, ⟨0, 311, 3, 5698784, 6000000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (540753, 87276283, 33193370, 16586182855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon false 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_0 : statsWU 276 95 45 = (538407, 86626441, 33045365, 16406176621) := groupStats_276_95_45
private def ivs_g5_2_29 : List AQInterval := [⟨0, 314, 4, 3795854, 4413417, 0, 0, 0⟩, ⟨0, 315, 4, 4413418, 4448936, 0, 0, 0⟩, ⟨0, 296, 3, 4448937, 5016129, 138958701772, 138426065531, 0⟩, ⟨0, 298, 3, 5016130, 5210424, 12629155875, 12133671291, 0⟩, ⟨0, 311, 3, 5210425, 6000000, 0, 0, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538407, 86626441, 33045365, 16406176621)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon false 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_0 : statsWU 275 95 45 = (536061, 85978945, 32897360, 16227467725) := groupStats_275_95_45
private def ivs_g5_2_30 : List AQInterval := [⟨0, 319, 4, 3926925, 4571886, 0, 0, 0⟩, ⟨0, 320, 4, 4571887, 4603607, 0, 0, 0⟩, ⟨0, 301, 3, 4603608, 5336072, 119281886416, 118745594996, 0⟩, ⟨0, 301, 3, 5336073, 5415653, 0, 0, 0⟩, ⟨0, 311, 3, 5415654, 6000000, 0, 0, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536061, 85978945, 32897360, 16227467725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon false 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_0 : statsWU 274 95 45 = (533715, 85333795, 32749355, 16050051475) := groupStats_274_95_45
private def ivs_g5_2_31 : List AQInterval := [⟨0, 324, 4, 4057996, 4703081, 0, 0, 0⟩, ⟨0, 304, 3, 4703082, 5473451, 134219463497, 133672220038, 0⟩, ⟨0, 304, 3, 5473452, 5608162, 0, 0, 0⟩, ⟨0, 311, 3, 5608163, 6000000, 0, 0, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533715, 85333795, 32749355, 16050051475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon false 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_1 : statsWU 178 66 29 = (166440, 17448175, 7027140, 2140926935) := groupStats_178_66_29
private def ivs_g5_2_32 : List AQInterval := [⟨1, 198, 2, 4189067, 4509487, 63903695886, 63775034538, 0⟩, ⟨1, 199, 2, 4509488, 4795311, 19910108802, 19792033062, 0⟩, ⟨1, 208, 2, 4795312, 5673656, 0, 0, 0⟩, ⟨1, 213, 2, 5673657, 6000000, 0, 0, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166440, 17448175, 7027140, 2140926935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon false 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_33_1 : statsWU 177 66 29 = (165300, 17245255, 6977485, 2104807175) := groupStats_177_66_29
private def ivs_g5_2_33 : List AQInterval := [⟨1, 201, 2, 4320138, 4926602, 40108498454, 39983808694, 0⟩, ⟨1, 203, 2, 4926603, 5242427, 0, 0, 0⟩, ⟨1, 213, 2, 5242428, 6000000, 0, 0, 0⟩]
private def mask_g5_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165300, 17245255, 6977485, 2104807175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_33 : checkProfileCanon false 33 5 2 ivs_g5_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_33) (mask := mask_g5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_33_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_34_1 : statsWU 176 66 29 = (164160, 17043475, 6927830, 2069092115) := groupStats_176_66_29
private def ivs_g5_2_34 : List AQInterval := [⟨1, 204, 2, 4451209, 5212161, 31506895886, 31382253766, 0⟩, ⟨1, 205, 2, 5212162, 5413908, 0, 0, 0⟩, ⟨1, 213, 2, 5413909, 6000000, 0, 0, 0⟩]
private def mask_g5_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164160, 17043475, 6927830, 2069092115)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_34 : checkProfileCanon false 34 5 2 ivs_g5_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_34) (mask := mask_g5_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_34_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_35_1 : statsWU 175 66 29 = (163020, 16842835, 6878175, 2033779475) := groupStats_175_66_29
private def ivs_g5_2_35 : List AQInterval := [⟨1, 207, 2, 4582280, 5472584, 22882893327, 22758305199, 0⟩, ⟨1, 208, 2, 5472585, 5647178, 0, 0, 0⟩, ⟨1, 213, 2, 5647179, 5999830, 0, 0, 0⟩, ⟨1, 214, 2, 5999831, 6000000, 0, 0, 0⟩]
private def mask_g5_2_35 (i : Nat) : Bool := (i == 1)
private def pSt_g5_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163020, 16842835, 6878175, 2033779475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_35 : checkProfileCanon false 35 5 2 ivs_g5_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_35) (mask := mask_g5_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_1.symm)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_35_1.symm)
    (by decide +kernel)

private theorem hst_g5_2_36_2 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) := groupStats_264_88_41
private def ivs_g5_2_36 : List AQInterval := [⟨2, 296, 3, 4713351, 4996194, 105470852414, 105002175652, 0⟩, ⟨2, 297, 3, 4996195, 5141360, 0, 0, 0⟩, ⟨2, 297, 3, 5141361, 5155405, 34171685889, 33725144259, 0⟩, ⟨2, 306, 3, 5155406, 5742459, 0, 0, 0⟩, ⟨2, 312, 3, 5742460, 6000000, 0, 0, 0⟩]
private def mask_g5_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (445536, 68271000, 25326623, 12349948968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_36 : checkProfileCanon false 36 5 2 ivs_g5_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_36) (mask := mask_g5_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_37_2 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) := groupStats_263_88_41
private def ivs_g5_2_37 : List AQInterval := [⟨2, 301, 3, 4844422, 5314468, 87486839094, 87015105432, 0⟩, ⟨2, 301, 3, 5314469, 5428979, 0, 0, 0⟩, ⟨2, 312, 3, 5428980, 6000000, 0, 0, 0⟩]
private def mask_g5_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443520, 67738776, 25208932, 12209441832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_37 : checkProfileCanon false 37 5 2 ivs_g5_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_37) (mask := mask_g5_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_38_2 : statsWU 262 88 41 = (441504, 67208568, 25091241, 12069997128) := groupStats_262_88_41
private def ivs_g5_2_38 : List AQInterval := [⟨2, 305, 3, 4975493, 5455523, 101691612618, 101207605701, 0⟩, ⟨2, 305, 3, 5455524, 5659064, 0, 0, 0⟩, ⟨2, 312, 3, 5659065, 6000000, 0, 0, 0⟩]
private def mask_g5_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441504, 67208568, 25091241, 12069997128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_38 : checkProfileCanon false 38 5 2 ivs_g5_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_38) (mask := mask_g5_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_39_2 : statsWU 261 88 41 = (439488, 66680376, 24973550, 11931610824) := groupStats_261_88_41
private def ivs_g5_2_39 : List AQInterval := [⟨2, 308, 3, 5106564, 5650757, 75886812618, 75406007109, 0⟩, ⟨2, 308, 3, 5650758, 5811545, 0, 0, 0⟩, ⟨2, 312, 3, 5811546, 6000000, 0, 0, 0⟩]
private def mask_g5_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439488, 66680376, 24973550, 11931610824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_39 : checkProfileCanon false 39 5 2 ivs_g5_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_39) (mask := mask_g5_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_40_2 : statsWU 260 88 41 = (437472, 66154200, 24855859, 11794278888) := groupStats_260_88_41
private def ivs_g5_2_40 : List AQInterval := [⟨2, 310, 3, 5237635, 5881321, 10072439094, 9610309656, 0⟩, ⟨2, 311, 3, 5881322, 5943636, 0, 0, 0⟩, ⟨2, 313, 3, 5943637, 6000000, 0, 0, 0⟩]
private def mask_g5_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437472, 66154200, 24855859, 11794278888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_40 : checkProfileCanon false 40 5 2 ivs_g5_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_40) (mask := mask_g5_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g5_2_41_2 : statsWU 259 88 41 = (435456, 65630040, 24738168, 11657997288) := groupStats_259_88_41
private def ivs_g5_2_41 : List AQInterval := [⟨2, 313, 3, 5368706, 6000000, 0, 0, 0⟩]
private def mask_g5_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g5_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435456, 65630040, 24738168, 11657997288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_41 : checkProfileCanon false 41 5 2 ivs_g5_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_41) (mask := mask_g5_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_2.symm)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_41_2.symm)
    (by decide +kernel)

theorem groupLo_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 2 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
