import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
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

private abbrev pB_g5_1_0 := baseRank_95_46
private abbrev pT_g5_1_0 := tailRank_95_46
private theorem hpT_g5_1_0 : buildWUTables 95 46 = (pB_g5_1_0, pT_g5_1_0) := rank_eq_95_46
private abbrev pB_g5_1_1 := baseRank_66_30
private abbrev pT_g5_1_1 := tailRank_66_30
private theorem hpT_g5_1_1 : buildWUTables 66 30 = (pB_g5_1_1, pT_g5_1_1) := rank_eq_66_30
private abbrev pB_g5_1_2 := baseRank_88_42
private abbrev pT_g5_1_2 := tailRank_88_42
private theorem hpT_g5_1_2 : buildWUTables 88 42 = (pB_g5_1_2, pT_g5_1_2) := rank_eq_88_42
private abbrev pB_g5_1_10 := baseRank_53_24
private abbrev pT_g5_1_10 := tailRank_53_24
private theorem hpT_g5_1_10 : buildWUTables 53 24 = (pB_g5_1_10, pT_g5_1_10) := rank_eq_53_24
private abbrev pB_g5_1_11 := baseRank_83_42
private abbrev pT_g5_1_11 := tailRank_83_42
private theorem hpT_g5_1_11 : buildWUTables 83 42 = (pB_g5_1_11, pT_g5_1_11) := rank_eq_83_42
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_1_0, pT_g5_1_0)
  | 1 => (pB_g5_1_1, pT_g5_1_1)
  | 2 => (pB_g5_1_2, pT_g5_1_2)
  | 10 => (pB_g5_1_10, pT_g5_1_10)
  | 11 => (pB_g5_1_11, pT_g5_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_2 : statsWU 296 88 42 = (511313, 86581661, 29201515, 17474574479) := groupStats_296_88_42
private theorem hst_g5_1_4_11 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_42
private def ivs_g5_1_4 : List AQInterval := [⟨2, 255, 8, 519079, 871632, 82442877747, 80072634026, 0⟩, ⟨11, 245, 7, 871633, 1102655, 3818143427, 2453659214, 0⟩, ⟨2, 265, 7, 1102656, 1326544, 30737812329, 29116271400, 0⟩, ⟨11, 255, 6, 1326545, 1609052, 32634043577, 30818183553, 0⟩, ⟨11, 223, 2, 1609053, 6000000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (511313, 86581661, 29201515, 17474574479)
  | 11 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon false 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_4_2.symm | inr hi => subst hi; exact hst_g5_1_4_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_2 : statsWU 295 88 42 = (509292, 85983445, 29083394, 17297502543) := groupStats_295_88_42
private theorem hst_g5_1_5_11 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_42
private def ivs_g5_1_5 : List AQInterval := [⟨2, 262, 8, 650150, 1027217, 24598094263, 22757237193, 0⟩, ⟨11, 252, 7, 1027218, 1233385, 11609091512, 10163935203, 0⟩, ⟨2, 271, 7, 1233386, 1462945, 22247172980, 20363680285, 0⟩, ⟨11, 260, 6, 1462946, 1755418, 13437161879, 12245946554, 0⟩, ⟨11, 212, 1, 1755419, 6000000, 396420016683, 396134308839, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (509292, 85983445, 29083394, 17297502543)
  | 11 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon false 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_5_2.symm | inr hi => subst hi; exact hst_g5_1_5_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_2 : statsWU 294 88 42 = (507271, 85387250, 28965273, 17121625018) := groupStats_294_88_42
private theorem hst_g5_1_6_11 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_42
private def ivs_g5_1_6 : List AQInterval := [⟨11, 249, 7, 781221, 1127729, 26299009475, 24246118504, 0⟩, ⟨2, 266, 7, 1127730, 1332458, 31062112785, 29428162966, 0⟩, ⟨11, 254, 6, 1332459, 1575671, 15827568440, 13984256075, 0⟩, ⟨2, 274, 6, 1575672, 1841828, 42263828524, 40887297361, 0⟩, ⟨11, 237, 3, 1841829, 2521103, 252985135005, 252333374227, 0⟩, ⟨11, 271, 3, 2521104, 6000000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (507271, 85387250, 28965273, 17121625018)
  | 11 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon false 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_6_2.symm | inr hi => subst hi; exact hst_g5_1_6_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_2 : statsWU 293 88 42 = (505250, 84793076, 28847152, 16946937862) := groupStats_293_88_42
private theorem hst_g5_1_7_11 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_42
private def ivs_g5_1_7 : List AQInterval := [⟨11, 255, 7, 912292, 1256273, 2211923453, 843212353, 0⟩, ⟨2, 272, 7, 1256274, 1481027, 0, 0, 0⟩, ⟨11, 260, 6, 1481028, 1739890, 7864645719, 6670855618, 0⟩, ⟨2, 280, 6, 1739891, 2022239, 0, 0, 0⟩, ⟨11, 241, 3, 2022240, 2780390, 235000093097, 234345619112, 0⟩, ⟨11, 273, 3, 2780391, 6000000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (505250, 84793076, 28847152, 16946937862)
  | 11 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon false 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_7_2.symm | inr hi => subst hi; exact hst_g5_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_2 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) := groupStats_292_88_42
private theorem hst_g5_1_8_11 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_42
private def ivs_g5_1_8 : List AQInterval := [⟨2, 268, 7, 1043363, 1348165, 54013386127, 52389675368, 0⟩, ⟨11, 255, 6, 1348166, 1560331, 36162861080, 34180297900, 0⟩, ⟨11, 263, 6, 1560332, 1792650, 16472866660, 15222056829, 0⟩, ⟨2, 282, 6, 1792651, 2068662, 0, 0, 0⟩, ⟨11, 268, 5, 2068663, 2445117, 12844980285, 11867794639, 0⟩, ⟨11, 229, 2, 2445118, 6000000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (503229, 84200923, 28729031, 16773437033)
  | 11 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon false 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_8_2.symm | inr hi => subst hi; exact hst_g5_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_2 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private theorem hst_g5_1_9_11 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) := groupStats_275_83_42
private def ivs_g5_1_9 : List AQInterval := [⟨2, 275, 7, 1174434, 1506464, 15930896388, 13157787531, 0⟩, ⟨11, 261, 6, 1506465, 1738703, 11108471714, 9903373917, 0⟩, ⟨2, 280, 6, 1738704, 1987221, 35534097762, 32583379394, 0⟩, ⟨11, 265, 5, 1987222, 2312278, 30164045946, 28840159138, 0⟩, ⟨11, 261, 4, 2312279, 2795183, 107141950362, 106328617329, 0⟩, ⟨11, 230, 2, 2795184, 6000000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (501208, 83610791, 28610910, 16601118489)
  | 11 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon false 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_9_2.symm | inr hi => subst hi; exact hst_g5_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_2 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) := groupStats_290_88_42
private theorem hst_g5_1_10_11 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_42
private def ivs_g5_1_10 : List AQInterval := [⟨11, 257, 6, 1305505, 1568069, 40564059668, 38847085733, 0⟩, ⟨11, 263, 6, 1568070, 1785864, 373621227, 0, 0⟩, ⟨2, 281, 6, 1785865, 2021435, 0, 0, 0⟩, ⟨11, 266, 5, 2021436, 2329395, 34177141833, 32751481427, 0⟩, ⟨11, 276, 5, 2329396, 2694110, 0, 0, 0⟩, ⟨11, 232, 2, 2694111, 6000000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499187, 83022680, 28492789, 16429978188)
  | 11 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon false 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_10_2.symm | inr hi => subst hi; exact hst_g5_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_0 : statsWU 294 95 46 = (581625, 98851575, 35802015, 19883245425) := groupStats_294_95_46
private theorem hst_g5_1_11_2 : statsWU 289 88 42 = (497166, 82436590, 28374668, 16260012088) := groupStats_289_88_42
private theorem hst_g5_1_11_11 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_42
private def ivs_g5_1_11 : List AQInterval := [⟨11, 263, 6, 1436576, 1747115, 14857105314, 13667201726, 0⟩, ⟨2, 280, 6, 1747116, 1960194, 41113258299, 37855066517, 0⟩, ⟨0, 291, 6, 1960195, 2222062, 14404615039, 12795163469, 0⟩, ⟨11, 272, 5, 2222063, 2557452, 0, 0, 0⟩, ⟨11, 266, 4, 2557453, 2981235, 81909255713, 80753972208, 0⟩, ⟨11, 233, 2, 2981236, 6000000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (581625, 98851575, 35802015, 19883245425)
  | 2 => (497166, 82436590, 28374668, 16260012088)
  | 11 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon false 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_11_2.symm | inr hi => subst hi; exact hst_g5_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_0 : statsWU 293 95 46 = (579275, 98160675, 35653636, 19680120825) := groupStats_293_95_46
private theorem hst_g5_1_12_2 : statsWU 288 88 42 = (495145, 81852521, 28256547, 16091216147) := groupStats_288_88_42
private theorem hst_g5_1_12_11 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_42
private def ivs_g5_1_12 : List AQInterval := [⟨11, 267, 6, 1567647, 1824556, 0, 0, 0⟩, ⟨2, 283, 6, 1824557, 2049931, 12156185207, 10757081806, 0⟩, ⟨0, 295, 6, 2049932, 2313024, 31072964922, 29398856153, 0⟩, ⟨11, 275, 5, 2313025, 2642351, 0, 0, 0⟩, ⟨0, 300, 5, 2642352, 3072410, 14362982387, 13015116957, 0⟩, ⟨0, 247, 2, 3072411, 6000000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (579275, 98160675, 35653636, 19680120825)
  | 2 => (495145, 81852521, 28256547, 16091216147)
  | 11 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon false 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_2.symm | inr hi => subst hi; exact hst_g5_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_0 : statsWU 292 95 46 = (576925, 97472125, 35505257, 19478375675) := groupStats_292_95_46
private theorem hst_g5_1_13_2 : statsWU 287 88 42 = (493124, 81270473, 28138426, 15923586323) := groupStats_287_88_42
private theorem hst_g5_1_13_11 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_42
private def ivs_g5_1_13 : List AQInterval := [⟨2, 282, 6, 1698718, 1947442, 68735993990, 66467252681, 0⟩, ⟨0, 290, 6, 1947443, 2171807, 14943723206, 13343879883, 0⟩, ⟨11, 270, 5, 2171808, 2453585, 13690698772, 12697962373, 0⟩, ⟨0, 293, 5, 2453586, 2795068, 64121851162, 62476278223, 0⟩, ⟨0, 305, 5, 2795069, 3238711, 0, 0, 0⟩, ⟨0, 249, 2, 3238712, 6000000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (576925, 97472125, 35505257, 19478375675)
  | 2 => (493124, 81270473, 28138426, 15923586323)
  | 11 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon false 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_13_2.symm | inr hi => subst hi; exact hst_g5_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_0 : statsWU 291 95 46 = (574575, 96785925, 35356878, 19278005275) := groupStats_291_95_46
private theorem hst_g5_1_14_1 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := groupStats_196_66_30
private theorem hst_g5_1_14_2 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) := groupStats_286_88_42
private theorem hst_g5_1_14_11 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) := groupStats_270_83_42
private def ivs_g5_1_14 : List AQInterval := [⟨2, 288, 6, 1829789, 2118141, 25845277720, 24439686507, 0⟩, ⟨0, 297, 6, 2118142, 2357760, 0, 0, 0⟩, ⟨11, 276, 5, 2357761, 2648804, 0, 0, 0⟩, ⟨0, 300, 5, 2648805, 3047661, 32564317394, 31213335324, 0⟩, ⟨1, 207, 3, 3047662, 3584112, 8170082355, 7899678917, 0⟩, ⟨1, 200, 2, 3584113, 6000000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (574575, 96785925, 35356878, 19278005275)
  | 1 => (188108, 21427107, 7993226, 2880508127)
  | 2 => (491103, 80690446, 28020305, 15757118574)
  | 11 => (414477, 64283065, 22321859, 11851310023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon false 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_2.symm | inr hi => subst hi; exact hst_g5_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_0 : statsWU 290 95 46 = (572225, 96102075, 35208499, 19079004925) := groupStats_290_95_46
private theorem hst_g5_1_15_1 : statsWU 195 66 30 = (186961, 21202295, 7943130, 2836444975) := groupStats_195_66_30
private theorem hst_g5_1_15_11 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) := groupStats_269_83_42
private def ivs_g5_1_15 : List AQInterval := [⟨0, 295, 6, 1960860, 2275508, 31244281487, 29612677730, 0⟩, ⟨11, 273, 5, 2275509, 2530615, 6555973762, 5501373172, 0⟩, ⟨0, 296, 5, 2530616, 2868497, 89448071264, 87606431682, 0⟩, ⟨1, 203, 3, 2868498, 3289898, 33984998384, 33541597954, 0⟩, ⟨0, 278, 3, 3289899, 3978380, 412372162260, 411075535902, 0⟩, ⟨0, 296, 3, 3978381, 6000000, 0, 0, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (572225, 96102075, 35208499, 19079004925)
  | 1 => (186961, 21202295, 7943130, 2836444975)
  | 11 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon false 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_15_1.symm | inr hi => subst hi; exact hst_g5_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_0 : statsWU 289 95 46 = (569875, 95420575, 35060120, 18881369925) := groupStats_289_95_46
private theorem hst_g5_1_16_1 : statsWU 194 66 30 = (185814, 20978630, 7893034, 2792830300) := groupStats_194_66_30
private def ivs_g5_1_16 : List AQInterval := [⟨0, 301, 6, 2091931, 2422330, 0, 0, 0⟩, ⟨0, 291, 5, 2422331, 2660146, 110667659114, 107563976096, 0⟩, ⟨0, 300, 5, 2660147, 3028475, 34793919037, 33441016057, 0⟩, ⟨1, 206, 3, 3028476, 3511500, 8526157413, 8177114501, 0⟩, ⟨1, 194, 2, 3511501, 4440759, 107145734370, 106952154358, 0⟩, ⟨1, 203, 2, 4440760, 6000000, 0, 0, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (569875, 95420575, 35060120, 18881369925)
  | 1 => (185814, 20978630, 7893034, 2792830300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon false 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_16_0.symm | inr hi => subst hi; exact hst_g5_1_16_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_0 : statsWU 288 95 46 = (567525, 94741425, 34911741, 18685095575) := groupStats_288_95_46
private theorem hst_g5_1_17_1 : statsWU 193 66 30 = (184667, 20756112, 7842938, 2749661808) := groupStats_193_66_30
private theorem hst_g5_1_17_11 : statsWU 267 83 42 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_42
private def ivs_g5_1_17 : List AQInterval := [⟨11, 274, 5, 2223002, 2485117, 22138304469, 21123863372, 0⟩, ⟨0, 293, 5, 2485118, 2745758, 77233664753, 75536148235, 0⟩, ⟨0, 303, 5, 2745759, 3121270, 27008664993, 25613870373, 0⟩, ⟨1, 208, 3, 3121271, 3620549, 3437038480, 3166320864, 0⟩, ⟨1, 195, 2, 3620550, 4454121, 106740186194, 106473772948, 0⟩, ⟨1, 204, 2, 4454122, 6000000, 0, 0, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (567525, 94741425, 34911741, 18685095575)
  | 1 => (184667, 20756112, 7842938, 2749661808)
  | 11 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon false 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_17_1.symm | inr hi => subst hi; exact hst_g5_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_0 : statsWU 287 95 46 = (565175, 94064625, 34763362, 18490177175) := groupStats_287_95_46
private theorem hst_g5_1_18_1 : statsWU 192 66 30 = (183520, 20534741, 7792842, 2706937205) := groupStats_192_66_30
private theorem hst_g5_1_18_11 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_42
private def ivs_g5_1_18 : List AQInterval := [⟨11, 278, 5, 2354073, 2633461, 0, 0, 0⟩, ⟨0, 299, 5, 2633462, 2972372, 41657727736, 40313369634, 0⟩, ⟨1, 205, 3, 2972373, 3380523, 30416474449, 29719523218, 0⟩, ⟨0, 301, 4, 3380524, 3929611, 92900061006, 91226706152, 0⟩, ⟨1, 173, 1, 3929612, 6000000, 205029737252, 204921989752, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (565175, 94064625, 34763362, 18490177175)
  | 1 => (183520, 20534741, 7792842, 2706937205)
  | 11 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon false 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_18_1.symm | inr hi => subst hi; exact hst_g5_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_0 : statsWU 286 95 46 = (562825, 93390175, 34614983, 18296610025) := groupStats_286_95_46
private theorem hst_g5_1_19_1 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) := groupStats_191_66_30
private def ivs_g5_1_19 : List AQInterval := [⟨0, 293, 5, 2485144, 2666101, 129122477936, 120744098111, 0⟩, ⟨0, 301, 5, 2666102, 3023534, 47690082088, 46329264257, 0⟩, ⟨1, 206, 3, 3023535, 3439013, 25715771077, 25366423282, 0⟩, ⟨0, 302, 4, 3439014, 3986859, 61144844827, 59895439000, 0⟩, ⟨1, 200, 2, 3986860, 4994939, 67690879508, 67501690554, 0⟩, ⟨1, 207, 2, 4994940, 6000000, 0, 0, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (562825, 93390175, 34614983, 18296610025)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon false 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_19_0.symm | inr hi => subst hi; exact hst_g5_1_19_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_0 : statsWU 285 95 46 = (560475, 92718075, 34466604, 18104389425) := groupStats_285_95_46
private theorem hst_g5_1_20_1 : statsWU 190 66 30 = (181226, 20095440, 7692650, 2622810490) := groupStats_190_66_30
private theorem hst_g5_1_20_10 : statsWU 160 53 24 = (100875, 9359000, 3438800, 1026752750) := groupStats_160_53_24
private def ivs_g5_1_20 : List AQInterval := [⟨0, 301, 5, 2616215, 2980053, 75009049603, 72488491420, 0⟩, ⟨0, 311, 5, 2980054, 3348814, 0, 0, 0⟩, ⟨1, 213, 3, 3348815, 3858682, 0, 0, 0⟩, ⟨10, 176, 2, 3858683, 4561987, 4491649487, 4364739423, 0⟩, ⟨10, 148, 1, 4561988, 6000000, 0, 0, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (560475, 92718075, 34466604, 18104389425)
  | 1 => (181226, 20095440, 7692650, 2622810490)
  | 10 => (100875, 9359000, 3438800, 1026752750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon false 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_20_1.symm | inr hi => subst hi; exact hst_g5_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_0 : statsWU 284 95 46 = (558125, 92048325, 34318225, 17913510675) := groupStats_284_95_46
private theorem hst_g5_1_21_1 : statsWU 189 66 30 = (180079, 19877510, 7642554, 2581403790) := groupStats_189_66_30
private def ivs_g5_1_21 : List AQInterval := [⟨0, 307, 5, 2747286, 3181861, 40509185623, 38480651841, 0⟩, ⟨1, 209, 3, 3181862, 3625660, 8285804678, 8013408045, 0⟩, ⟨0, 307, 4, 3625661, 4205892, 26927571112, 25854248850, 0⟩, ⟨1, 203, 2, 4205893, 5171159, 62969371514, 62742418308, 0⟩, ⟨1, 209, 2, 5171160, 6000000, 0, 0, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (558125, 92048325, 34318225, 17913510675)
  | 1 => (180079, 19877510, 7642554, 2581403790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon false 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_21_0.symm | inr hi => subst hi; exact hst_g5_1_21_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_0 : statsWU 283 95 46 = (555775, 91380925, 34169846, 17723969075) := groupStats_283_95_46
private theorem hst_g5_1_22_1 : statsWU 188 66 30 = (178932, 19660727, 7592458, 2540431803) := groupStats_188_66_30
private theorem hst_g5_1_22_10 : statsWU 158 53 24 = (99375, 9119750, 3386250, 988592000) := groupStats_158_53_24
private def ivs_g5_1_22 : List AQInterval := [⟨0, 312, 5, 2878357, 3340859, 7169449382, 5800726294, 0⟩, ⟨1, 212, 3, 3340860, 3791136, 0, 0, 0⟩, ⟨10, 175, 2, 3791137, 4408543, 12800174594, 12677275750, 0⟩, ⟨1, 206, 2, 4408544, 5460983, 46049970483, 45820451951, 0⟩, ⟨1, 210, 2, 5460984, 6000000, 0, 0, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555775, 91380925, 34169846, 17723969075)
  | 1 => (178932, 19660727, 7592458, 2540431803)
  | 10 => (99375, 9119750, 3386250, 988592000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon false 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_22_1.symm | inr hi => subst hi; exact hst_g5_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_0 : statsWU 282 95 46 = (553425, 90715875, 34021467, 17535759925) := groupStats_282_95_46
private theorem hst_g5_1_23_1 : statsWU 187 66 30 = (177785, 19445091, 7542362, 2499892235) := groupStats_187_66_30
private theorem hst_g5_1_23_10 : statsWU 157 53 24 = (98625, 9001250, 3359975, 969869000) := groupStats_157_53_24
private def ivs_g5_1_23 : List AQInterval := [⟨0, 317, 5, 3009428, 3423801, 0, 0, 0⟩, ⟨0, 301, 4, 3423802, 3875854, 97036382319, 95195326659, 0⟩, ⟨10, 176, 2, 3875855, 4501019, 8008684733, 7879946644, 0⟩, ⟨1, 207, 2, 4501020, 5542827, 39153910106, 38936769911, 0⟩, ⟨1, 211, 2, 5542828, 6000000, 0, 0, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553425, 90715875, 34021467, 17535759925)
  | 1 => (177785, 19445091, 7542362, 2499892235)
  | 10 => (98625, 9001250, 3359975, 969869000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon false 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_23_1.symm | inr hi => subst hi; exact hst_g5_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_0 : statsWU 281 95 46 = (551075, 90053175, 33873088, 17348878525) := groupStats_281_95_46
private theorem hst_g5_1_24_1 : statsWU 186 66 30 = (176638, 19230602, 7492266, 2459782792) := groupStats_186_66_30
private theorem hst_g5_1_24_10 : statsWU 156 53 24 = (97875, 8883500, 3333700, 951382250) := groupStats_156_53_24
private def ivs_g5_1_24 : List AQInterval := [⟨1, 209, 3, 3140499, 3554724, 18268634215, 17806071452, 0⟩, ⟨0, 305, 4, 3554725, 4059661, 70026052955, 68645242452, 0⟩, ⟨10, 179, 2, 4059662, 4745590, 2259270371, 2154734661, 0⟩, ⟨1, 210, 2, 4745591, 5874310, 11687637478, 11504776851, 0⟩, ⟨1, 211, 2, 5874311, 6000000, 0, 0, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (551075, 90053175, 33873088, 17348878525)
  | 1 => (176638, 19230602, 7492266, 2459782792)
  | 10 => (97875, 8883500, 3333700, 951382250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon false 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_24_1.symm | inr hi => subst hi; exact hst_g5_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_0 : statsWU 280 95 46 = (548725, 89392825, 33724709, 17163320175) := groupStats_280_95_46
private theorem hst_g5_1_25_1 : statsWU 185 66 30 = (175491, 19017260, 7442170, 2420101180) := groupStats_185_66_30
private def ivs_g5_1_25 : List AQInterval := [⟨1, 213, 3, 3271570, 3763140, 9372606675, 9097581368, 0⟩, ⟨0, 311, 4, 3763141, 4330386, 27594947318, 26154885971, 0⟩, ⟨1, 203, 2, 4330387, 5189685, 44842459257, 44567291500, 0⟩, ⟨1, 212, 2, 5189686, 6000000, 0, 0, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (548725, 89392825, 33724709, 17163320175)
  | 1 => (175491, 19017260, 7442170, 2420101180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon false 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_25_0.symm | inr hi => subst hi; exact hst_g5_1_25_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_0 : statsWU 279 95 46 = (546375, 88734825, 33576330, 16979080175) := groupStats_279_95_46
private def ivs_g5_1_26 : List AQInterval := [⟨0, 301, 4, 3402641, 3813795, 123454676172, 121702232207, 0⟩, ⟨0, 312, 4, 3813796, 4384327, 116448876, 0, 0⟩, ⟨0, 297, 3, 4384328, 5041295, 202560081688, 199359364134, 0⟩, ⟨0, 310, 3, 5041296, 6000000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (546375, 88734825, 33576330, 16979080175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon false 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_0 : statsWU 278 95 46 = (544025, 88079175, 33427951, 16796153825) := groupStats_278_95_46
private def ivs_g5_1_27 : List AQInterval := [⟨0, 306, 4, 3533712, 4053064, 85406641694, 84048421385, 0⟩, ⟨0, 319, 4, 4053065, 4631477, 0, 0, 0⟩, ⟨0, 303, 3, 4631478, 5462387, 142501165597, 141016189885, 0⟩, ⟨0, 310, 3, 5462388, 6000000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (544025, 88079175, 33427951, 16796153825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon false 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_0 : statsWU 277 95 46 = (541675, 87425875, 33279572, 16614536425) := groupStats_277_95_46
private def ivs_g5_1_28 : List AQInterval := [⟨0, 311, 4, 3664783, 4269661, 57117405001, 55810873950, 0⟩, ⟨0, 324, 4, 4269662, 4782454, 0, 0, 0⟩, ⟨0, 306, 3, 4782455, 5671066, 100724927465, 99701600596, 0⟩, ⟨0, 311, 3, 5671067, 6000000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541675, 87425875, 33279572, 16614536425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon false 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_0 : statsWU 276 95 46 = (539325, 86774925, 33131193, 16434223275) := groupStats_276_95_46
private def ivs_g5_1_29 : List AQInterval := [⟨0, 315, 4, 3795854, 4440357, 25798689172, 24265436374, 0⟩, ⟨0, 297, 3, 4440358, 5042735, 175925430525, 174310289845, 0⟩, ⟨0, 311, 3, 5042736, 6000000, 28775906013, 27975166795, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (539325, 86774925, 33131193, 16434223275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon false 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_0 : statsWU 275 95 46 = (536975, 86126325, 32982814, 16255209675) := groupStats_275_95_46
private def ivs_g5_1_30 : List AQInterval := [⟨0, 320, 4, 3926925, 4597575, 22294453534, 21198138363, 0⟩, ⟨0, 301, 3, 4597576, 5319879, 141010989503, 139637363880, 0⟩, ⟨0, 311, 3, 5319880, 6000000, 0, 0, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536975, 86126325, 32982814, 16255209675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon false 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_0 : statsWU 274 95 46 = (534625, 85480075, 32834435, 16077490925) := groupStats_274_95_46
private def ivs_g5_1_31 : List AQInterval := [⟨0, 324, 4, 4057996, 4741821, 0, 0, 0⟩, ⟨0, 304, 3, 4741822, 5540477, 96868388328, 95758748054, 0⟩, ⟨0, 311, 3, 5540478, 6000000, 0, 0, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534625, 85480075, 32834435, 16077490925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon false 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_0 : statsWU 273 95 46 = (532275, 84836175, 32686056, 15901062325) := groupStats_273_95_46
private def ivs_g5_1_32 : List AQInterval := [⟨0, 328, 4, 4189067, 4809087, 0, 0, 0⟩, ⟨0, 306, 3, 4809088, 5624786, 108461779375, 106985837578, 0⟩, ⟨0, 311, 3, 5624787, 6000000, 0, 0, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532275, 84836175, 32686056, 15901062325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon false 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_33_1 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) := groupStats_177_66_30
private def ivs_g5_1_33 : List AQInterval := [⟨1, 201, 2, 4320138, 4876351, 55350454764, 54980297855, 0⟩, ⟨1, 211, 2, 4876352, 5896839, 6849723178, 6668288951, 0⟩, ⟨1, 213, 2, 5896840, 6000000, 0, 0, 0⟩]
private def mask_g5_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166315, 17351816, 7041402, 2117774920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_33 : checkProfileCanon false 33 5 1 ivs_g5_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_33) (mask := mask_g5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_34_1 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) := groupStats_176_66_30
private def ivs_g5_1_34 : List AQInterval := [⟨1, 205, 2, 4451209, 5192208, 54751527013, 54417311902, 0⟩, ⟨1, 213, 2, 5192209, 6000000, 0, 0, 0⟩]
private def mask_g5_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165168, 17148797, 6991306, 2081840557)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_34 : checkProfileCanon false 34 5 1 ivs_g5_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_34) (mask := mask_g5_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_34_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_35_1 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) := groupStats_175_66_30
private def ivs_g5_1_35 : List AQInterval := [⟨1, 208, 2, 4582280, 5455962, 45328263745, 45020872851, 0⟩, ⟨1, 213, 2, 5455963, 6000000, 0, 0, 0⟩]
private def mask_g5_1_35 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164021, 16946925, 6941210, 2046311085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_35 : checkProfileCanon false 35 5 1 ivs_g5_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_35) (mask := mask_g5_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_35_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_36_2 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) := groupStats_264_88_42
private def ivs_g5_1_36 : List AQInterval := [⟨2, 296, 3, 4713351, 5014708, 105487801095, 104002182123, 0⟩, ⟨2, 305, 3, 5014709, 5619577, 60903467643, 59889597370, 0⟩, ⟨2, 311, 3, 5619578, 6000000, 0, 0, 0⟩]
private def mask_g5_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (446641, 68441165, 25421643, 12380652063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_36 : checkProfileCanon false 36 5 1 ivs_g5_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_36) (mask := mask_g5_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_37_2 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) := groupStats_263_88_42
private def ivs_g5_1_37 : List AQInterval := [⟨2, 300, 3, 4844422, 5289935, 82627576241, 81471793861, 0⟩, ⟨2, 311, 3, 5289936, 5976620, 21020616456, 20315034272, 0⟩, ⟨2, 311, 3, 5976621, 6000000, 0, 0, 0⟩]
private def mask_g5_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444620, 67907621, 25303522, 12239796447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_37 : checkProfileCanon false 37 5 1 ivs_g5_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_37) (mask := mask_g5_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_38_2 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) := groupStats_262_88_42
private def ivs_g5_1_38 : List AQInterval := [⟨2, 304, 3, 4975493, 5531969, 65026578608, 64140291940, 0⟩, ⟨2, 312, 3, 5531970, 6000000, 0, 0, 0⟩]
private def mask_g5_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442599, 67376098, 25185401, 12100005898)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_38 : checkProfileCanon false 38 5 1 ivs_g5_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_38) (mask := mask_g5_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_39_2 : statsWU 261 88 42 = (440578, 66846596, 25067280, 11961276374) := groupStats_261_88_42
private def ivs_g5_1_39 : List AQInterval := [⟨2, 307, 3, 5106564, 5723909, 37321230176, 36474213826, 0⟩, ⟨2, 312, 3, 5723910, 6000000, 0, 0, 0⟩]
private def mask_g5_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440578, 66846596, 25067280, 11961276374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_39 : checkProfileCanon false 39 5 1 ivs_g5_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_39) (mask := mask_g5_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_40_2 : statsWU 260 88 42 = (438557, 66319115, 24949159, 11823603833) := groupStats_260_88_42
private def ivs_g5_1_40 : List AQInterval := [⟨2, 311, 3, 5237635, 5902833, 36271631624, 35253466812, 0⟩, ⟨2, 312, 3, 5902834, 6000000, 0, 0, 0⟩]
private def mask_g5_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438557, 66319115, 24949159, 11823603833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_40 : checkProfileCanon false 40 5 1 ivs_g5_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_40) (mask := mask_g5_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_41_2 : statsWU 259 88 42 = (436536, 65793655, 24831038, 11686984233) := groupStats_259_88_42
private def ivs_g5_1_41 : List AQInterval := [⟨2, 312, 3, 5368706, 6000000, 0, 0, 0⟩]
private def mask_g5_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436536, 65793655, 24831038, 11686984233)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_41 : checkProfileCanon false 41 5 1 ivs_g5_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_41) (mask := mask_g5_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_41_2.symm)
    (by decide +kernel)

theorem groupLo_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | 29 => exact ⟨ivs_g5_1_29, hpr_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, hpr_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, hpr_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, hpr_g5_1_32⟩
  | 33 => exact ⟨ivs_g5_1_33, hpr_g5_1_33⟩
  | 34 => exact ⟨ivs_g5_1_34, hpr_g5_1_34⟩
  | 35 => exact ⟨ivs_g5_1_35, hpr_g5_1_35⟩
  | 36 => exact ⟨ivs_g5_1_36, hpr_g5_1_36⟩
  | 37 => exact ⟨ivs_g5_1_37, hpr_g5_1_37⟩
  | 38 => exact ⟨ivs_g5_1_38, hpr_g5_1_38⟩
  | 39 => exact ⟨ivs_g5_1_39, hpr_g5_1_39⟩
  | 40 => exact ⟨ivs_g5_1_40, hpr_g5_1_40⟩
  | 41 => exact ⟨ivs_g5_1_41, hpr_g5_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
