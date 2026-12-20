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
private def ivs_g5_2_3 : List AQInterval := [⟨11, 240, 8, 388008, 782904, 6155631190, 4617478394, 0⟩, ⟨11, 241, 7, 782905, 1000634, 22704154638, 20647822130, 0⟩, ⟨2, 261, 7, 1000635, 1228936, 33224171688, 30356658198, 0⟩, ⟨11, 251, 6, 1228937, 1512674, 26154905187, 24979666743, 0⟩, ⟨11, 221, 2, 1512675, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_4 : List AQInterval := [⟨2, 258, 8, 519079, 908057, 60644082776, 58811882927, 0⟩, ⟨11, 247, 7, 908058, 1147488, 6827198264, 5449837969, 0⟩, ⟨2, 267, 7, 1147489, 1374775, 0, 0, 0⟩, ⟨11, 256, 6, 1374776, 1662514, 0, 0, 0⟩, ⟨11, 223, 2, 1662515, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_5 : List AQInterval := [⟨2, 264, 8, 650150, 1043230, 2125515670, 293219434, 0⟩, ⟨2, 263, 7, 1043231, 1258363, 38411183329, 33764912938, 0⟩, ⟨11, 251, 6, 1258364, 1492300, 20045916995, 18510499663, 0⟩, ⟨11, 261, 6, 1492301, 1784080, 9310099153, 8110203960, 0⟩, ⟨11, 224, 2, 1784081, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_6 : List AQInterval := [⟨11, 249, 7, 781221, 1127729, 26299009475, 24246118504, 0⟩, ⟨2, 267, 7, 1127730, 1350109, 22084189778, 20446931842, 0⟩, ⟨11, 255, 6, 1350110, 1600188, 20843727417, 18844989197, 0⟩, ⟨2, 275, 6, 1600189, 1874161, 8277298093, 6897007502, 0⟩, ⟨11, 227, 2, 1874162, 3396753, 353547612645, 353054530884, 0⟩, ⟨11, 271, 3, 3396754, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_7 : List AQInterval := [⟨11, 255, 7, 912292, 1256273, 2211923453, 843212353, 0⟩, ⟨11, 251, 6, 1256274, 1462338, 36101191014, 34566977814, 0⟩, ⟨11, 259, 6, 1462339, 1716632, 3198148448, 2012828826, 0⟩, ⟨2, 280, 6, 1716633, 2001933, 20993841191, 19544604426, 0⟩, ⟨11, 254, 4, 2001934, 2502273, 142240226947, 141410426292, 0⟩, ⟨11, 227, 2, 2502274, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_8 : List AQInterval := [⟨2, 270, 7, 1043363, 1384168, 32664176498, 31043307815, 0⟩, ⟨11, 256, 6, 1384169, 1604101, 21531551772, 18934485834, 0⟩, ⟨2, 275, 6, 1604102, 1849597, 30829211085, 29445731187, 0⟩, ⟨11, 261, 5, 1849598, 2142267, 64232637764, 62342961488, 0⟩, ⟨11, 256, 4, 2142268, 2597678, 110357015755, 109546326576, 0⟩, ⟨11, 229, 2, 2597679, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_9 : List AQInterval := [⟨2, 276, 7, 1174434, 1497771, 0, 0, 0⟩, ⟨11, 260, 6, 1497772, 1721643, 872211697, 0, 0⟩, ⟨2, 280, 6, 1721644, 1967680, 45462588945, 44004061011, 0⟩, ⟨11, 264, 5, 1967681, 2281822, 25460598962, 24181461029, 0⟩, ⟨11, 259, 4, 2281823, 2714145, 96281297316, 95480235514, 0⟩, ⟨11, 230, 2, 2714146, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_10 : List AQInterval := [⟨11, 257, 6, 1305505, 1568069, 40564059668, 38847085733, 0⟩, ⟨11, 263, 6, 1568070, 1785864, 373621227, 0, 0⟩, ⟨2, 282, 6, 1785865, 2041597, 0, 0, 0⟩, ⟨11, 266, 5, 2041598, 2356537, 10750446228, 9783306566, 0⟩, ⟨0, 291, 5, 2356538, 2742019, 77588326055, 75731122739, 0⟩, ⟨0, 243, 2, 2742020, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_11 : List AQInterval := [⟨11, 263, 6, 1436576, 1747115, 14857105314, 13667201726, 0⟩, ⟨2, 280, 6, 1747116, 1974410, 0, 0, 0⟩, ⟨0, 292, 6, 1974411, 2246763, 5251842055, 3633657382, 0⟩, ⟨11, 273, 5, 2246764, 2590057, 0, 0, 0⟩, ⟨11, 267, 4, 2590058, 3049485, 71858394998, 70574711596, 0⟩, ⟨11, 233, 2, 3049486, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_12 : List AQInterval := [⟨11, 267, 6, 1567647, 1824556, 0, 0, 0⟩, ⟨2, 283, 6, 1824557, 2045698, 0, 0, 0⟩, ⟨0, 295, 6, 2045699, 2309613, 16761664071, 15093016511, 0⟩, ⟨11, 275, 5, 2309614, 2631595, 6668064710, 5472209662, 0⟩, ⟨0, 300, 5, 2631596, 3063279, 16492652973, 15145857380, 0⟩, ⟨0, 247, 2, 3063280, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_13 : List AQInterval := [⟨2, 283, 6, 1698718, 1989402, 35385954183, 33427659204, 0⟩, ⟨0, 293, 6, 1989403, 2249771, 14196939207, 12567457024, 0⟩, ⟨11, 272, 5, 2249772, 2534220, 0, 0, 0⟩, ⟨0, 296, 5, 2534221, 2919156, 19108847255, 17790827875, 0⟩, ⟨0, 290, 4, 2919157, 3455994, 183968953750, 182359098329, 0⟩, ⟨0, 293, 3, 3455995, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_14 : List AQInterval := [⟨2, 288, 6, 1829789, 2116608, 0, 0, 0⟩, ⟨0, 297, 6, 2116609, 2343074, 0, 0, 0⟩, ⟨2, 286, 5, 2343075, 2619847, 43411608987, 41865916174, 0⟩, ⟨0, 299, 5, 2619848, 3012780, 18679781284, 17339489400, 0⟩, ⟨1, 207, 3, 3012781, 3552190, 9449594101, 9103702069, 0⟩, ⟨1, 201, 2, 3552191, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_15 : List AQInterval := [⟨0, 296, 6, 1960860, 2294136, 17574917209, 15943526032, 0⟩, ⟨11, 273, 5, 2294137, 2539956, 0, 0, 0⟩, ⟨0, 296, 5, 2539957, 2885585, 45962371035, 44093267894, 0⟩, ⟨1, 204, 3, 2885586, 3347519, 23497430066, 23126721990, 0⟩, ⟨1, 192, 2, 3347520, 4253683, 111616944229, 111422972939, 0⟩, ⟨1, 202, 2, 4253684, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_16 : List AQInterval := [⟨0, 302, 6, 2091931, 2396670, 0, 0, 0⟩, ⟨0, 291, 5, 2396671, 2649814, 123734154055, 121061908630, 0⟩, ⟨0, 300, 5, 2649815, 3022959, 30256949167, 28906119232, 0⟩, ⟨1, 207, 3, 3022960, 3526038, 12995881892, 12645965773, 0⟩, ⟨1, 195, 2, 3526039, 4493202, 104043043624, 103848538297, 0⟩, ⟨1, 204, 2, 4493203, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_17 : List AQInterval := [⟨11, 274, 5, 2223002, 2485117, 22138304469, 21123863372, 0⟩, ⟨0, 294, 5, 2485118, 2780975, 74629104416, 72921830805, 0⟩, ⟨0, 304, 5, 2780976, 3159433, 0, 0, 0⟩, ⟨1, 210, 3, 3159434, 3676071, 8962722229, 8444791881, 0⟩, ⟨1, 196, 2, 3676072, 4648764, 80757858048, 80567412792, 0⟩, ⟨1, 205, 2, 4648765, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_18 : List AQInterval := [⟨11, 278, 5, 2354073, 2633461, 0, 0, 0⟩, ⟨0, 299, 5, 2633462, 2972574, 23308881706, 21966800512, 0⟩, ⟨1, 205, 3, 2972575, 3406882, 10819952691, 10548797779, 0⟩, ⟨0, 302, 4, 3406883, 3979751, 74645563276, 72874024185, 0⟩, ⟨0, 263, 2, 3979752, 6000000, 292593251440, 292018304652, 0⟩]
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
private def ivs_g5_2_19 : List AQInterval := [⟨0, 295, 5, 2485144, 2755461, 103954064782, 95487656223, 0⟩, ⟨0, 304, 5, 2755462, 3123531, 20544407391, 19141296638, 0⟩, ⟨1, 208, 3, 3123532, 3586097, 0, 0, 0⟩, ⟨0, 307, 4, 3586098, 4197199, 47143112398, 45696173275, 0⟩, ⟨0, 263, 2, 4197200, 6000000, 138583483637, 138068369867, 0⟩]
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
private def ivs_g5_2_20 : List AQInterval := [⟨0, 302, 5, 2616215, 3002876, 66616959191, 64098743214, 0⟩, ⟨1, 205, 3, 3002877, 3391974, 7245382230, 6975280277, 0⟩, ⟨0, 301, 4, 3391975, 3910601, 83381301166, 81672333783, 0⟩, ⟨1, 198, 2, 3910602, 4647959, 81249436371, 80963833117, 0⟩, ⟨1, 209, 2, 4647960, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_21 : List AQInterval := [⟨0, 308, 5, 2747286, 3191297, 37553949138, 36167298693, 0⟩, ⟨1, 210, 3, 3191298, 3651774, 5051639921, 4778142396, 0⟩, ⟨0, 308, 4, 3651775, 4243157, 18105751020, 17027403075, 0⟩, ⟨1, 204, 2, 4243158, 5256997, 53119294135, 52886496767, 0⟩, ⟨1, 210, 2, 5256998, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_22 : List AQInterval := [⟨0, 313, 5, 2878357, 3340464, 6486343712, 5122333687, 0⟩, ⟨0, 299, 4, 3340465, 3788412, 103594197279, 102268569682, 0⟩, ⟨10, 175, 2, 3788413, 4418665, 5239033096, 5134773631, 0⟩, ⟨1, 206, 2, 4418666, 5484520, 32610346709, 32424995946, 0⟩, ⟨1, 211, 2, 5484521, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_23 : List AQInterval := [⟨1, 206, 3, 3009428, 3393740, 14973290940, 14700154699, 0⟩, ⟨0, 301, 4, 3393741, 3851309, 115912895123, 114193824998, 0⟩, ⟨10, 176, 2, 3851310, 4488174, 4111169593, 4006786950, 0⟩, ⟨1, 207, 2, 4488175, 5535467, 32387020802, 32171812517, 0⟩, ⟨1, 211, 2, 5535468, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_24 : List AQInterval := [⟨1, 210, 3, 3140499, 3617207, 4574621533, 4112866064, 0⟩, ⟨0, 307, 4, 3617208, 4159009, 40761684951, 39231313870, 0⟩, ⟨1, 201, 2, 4159010, 4939810, 58417383727, 57944463388, 0⟩, ⟨1, 212, 2, 4939811, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_25 : List AQInterval := [⟨1, 214, 3, 3271570, 3768205, 3911497268, 3638545808, 0⟩, ⟨0, 311, 4, 3768206, 4344055, 1378641804, 273022276, 0⟩, ⟨1, 204, 2, 4344056, 5257382, 40328659409, 40047892919, 0⟩, ⟨1, 212, 2, 5257383, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_26 : List AQInterval := [⟨0, 302, 4, 3402641, 3853734, 116408715355, 114648852293, 0⟩, ⟨0, 314, 4, 3853735, 4442271, 8320321957, 7234172720, 0⟩, ⟨0, 298, 3, 4442272, 5173483, 145387954412, 144255840235, 0⟩, ⟨0, 310, 3, 5173484, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_27 : List AQInterval := [⟨0, 307, 4, 3533712, 4082597, 82269996748, 80908292354, 0⟩, ⟨0, 320, 4, 4082598, 4645436, 0, 0, 0⟩, ⟨0, 303, 3, 4645437, 5491257, 111951935019, 110902035290, 0⟩, ⟨0, 311, 3, 5491258, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_28 : List AQInterval := [⟨0, 312, 4, 3664783, 4281609, 61465767824, 59693229557, 0⟩, ⟨0, 324, 4, 4281610, 4758358, 0, 0, 0⟩, ⟨0, 305, 3, 4758359, 5637028, 75266473891, 74263394801, 0⟩, ⟨0, 311, 3, 5637029, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_29 : List AQInterval := [⟨0, 315, 4, 3795854, 4446717, 7968636284, 6886489593, 0⟩, ⟨0, 298, 3, 4446718, 5082191, 184670158457, 183018207077, 0⟩, ⟨0, 311, 3, 5082192, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_30 : List AQInterval := [⟨0, 320, 4, 3926925, 4598434, 7416489260, 6322020438, 0⟩, ⟨0, 301, 3, 4598435, 5338733, 121024860374, 119651656777, 0⟩, ⟨0, 311, 3, 5338734, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_31 : List AQInterval := [⟨0, 324, 4, 4057996, 4709118, 0, 0, 0⟩, ⟨0, 304, 3, 4709119, 5496514, 120700829885, 119592422815, 0⟩, ⟨0, 311, 3, 5496515, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_32 : List AQInterval := [⟨1, 199, 2, 4189067, 4617880, 64727857673, 64189581012, 0⟩, ⟨1, 208, 2, 4617881, 5551145, 27931077553, 27651805130, 0⟩, ⟨1, 213, 2, 5551146, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_33 : List AQInterval := [⟨1, 203, 2, 4320138, 4984170, 59219188497, 58840039921, 0⟩, ⟨1, 213, 2, 4984171, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_34 : List AQInterval := [⟨1, 205, 2, 4451209, 5264617, 36746289362, 36414308231, 0⟩, ⟨1, 213, 2, 5264618, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_35 : List AQInterval := [⟨1, 208, 2, 4582280, 5502123, 30753768513, 30487265482, 0⟩, ⟨1, 213, 2, 5502124, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_36 : List AQInterval := [⟨2, 297, 3, 4713351, 5079967, 100138956709, 98796847956, 0⟩, ⟨2, 306, 3, 5079968, 5723800, 18150212984, 17452002695, 0⟩, ⟨2, 312, 3, 5723801, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_37 : List AQInterval := [⟨2, 301, 3, 4844422, 5337474, 79232500632, 78069878351, 0⟩, ⟨2, 312, 3, 5337475, 6000000, 2802003495, 2092079798, 0⟩]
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
private def ivs_g5_2_38 : List AQInterval := [⟨2, 305, 3, 4975493, 5563738, 64483771456, 63593979851, 0⟩, ⟨2, 312, 3, 5563739, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_39 : List AQInterval := [⟨2, 308, 3, 5106564, 5754925, 36482765385, 35632927105, 0⟩, ⟨2, 312, 3, 5754926, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_2_40 : List AQInterval := [⟨2, 311, 3, 5237635, 5924620, 15375871372, 14360299823, 0⟩, ⟨2, 313, 3, 5924621, 6000000, 0, 0, 0⟩]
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
