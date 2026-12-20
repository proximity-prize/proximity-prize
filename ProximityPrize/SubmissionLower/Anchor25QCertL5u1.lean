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
private def ivs_g5_1_4 : List AQInterval := [⟨2, 252, 8, 519079, 608075, 147913469349, 146572849974, 0⟩, ⟨2, 255, 8, 608076, 866944, 85263955227, 83965201884, 0⟩, ⟨2, 255, 8, 866945, 910828, 0, 0, 0⟩, ⟨11, 245, 7, 910829, 1101009, 0, 0, 0⟩, ⟨2, 265, 7, 1101010, 1320502, 51501275778, 50413369929, 0⟩, ⟨2, 265, 7, 1320503, 1330917, 0, 0, 0⟩, ⟨11, 255, 6, 1330918, 1598696, 41637979295, 40827493870, 0⟩, ⟨11, 255, 6, 1598697, 1631020, 0, 0, 0⟩, ⟨11, 223, 2, 1631021, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_5 : List AQInterval := [⟨2, 259, 8, 650150, 827992, 88505486394, 87179004189, 0⟩, ⟨2, 262, 8, 827993, 1037032, 0, 0, 0⟩, ⟨11, 252, 7, 1037033, 1230638, 11637594174, 10680170712, 0⟩, ⟨11, 252, 7, 1230639, 1242489, 0, 0, 0⟩, ⟨2, 271, 7, 1242490, 1473642, 0, 0, 0⟩, ⟨11, 260, 6, 1473643, 1751758, 15009991212, 14209522494, 0⟩, ⟨11, 260, 6, 1751759, 1762688, 0, 0, 0⟩, ⟨11, 215, 1, 1762689, 5797638, 464087672184, 463865407764, 0⟩, ⟨11, 212, 1, 5797639, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_6 : List AQInterval := [⟨11, 247, 7, 781221, 1056254, 40913566779, 39939456216, 0⟩, ⟨11, 249, 7, 1056255, 1169005, 0, 0, 0⟩, ⟨2, 266, 7, 1169006, 1338437, 0, 0, 0⟩, ⟨11, 255, 6, 1338438, 1577988, 41323979295, 40513556199, 0⟩, ⟨2, 274, 6, 1577989, 1796288, 119693618692, 118733389631, 0⟩, ⟨2, 274, 6, 1796289, 1846328, 0, 0, 0⟩, ⟨11, 238, 3, 1846329, 2570646, 260531010550, 260086483298, 0⟩, ⟨11, 237, 3, 2570647, 3582956, 0, 0, 0⟩, ⟨11, 271, 3, 3582957, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_7 : List AQInterval := [⟨11, 254, 7, 912292, 1243553, 0, 0, 0⟩, ⟨2, 271, 7, 1243554, 1455268, 0, 0, 0⟩, ⟨2, 272, 7, 1455269, 1478778, 0, 0, 0⟩, ⟨11, 260, 6, 1478779, 1731812, 14765991212, 13965570928, 0⟩, ⟨11, 260, 6, 1731813, 1742686, 0, 0, 0⟩, ⟨2, 280, 6, 1742687, 2019610, 0, 0, 0⟩, ⟨11, 241, 3, 2019611, 2734619, 246083010550, 245641351226, 0⟩, ⟨11, 241, 3, 2734620, 3767485, 0, 0, 0⟩, ⟨11, 273, 3, 3767486, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_8 : List AQInterval := [⟨2, 265, 7, 1043363, 1168283, 112899568381, 111761408684, 0⟩, ⟨2, 268, 7, 1168284, 1344398, 55414829508, 54308068938, 0⟩, ⟨2, 268, 7, 1344399, 1369070, 0, 0, 0⟩, ⟨11, 255, 6, 1369071, 1552391, 40841979295, 40031651876, 0⟩, ⟨11, 255, 6, 1552392, 1586422, 8682051192, 7906650642, 0⟩, ⟨11, 263, 6, 1586423, 1809288, 0, 0, 0⟩, ⟨2, 282, 6, 1809289, 2066014, 0, 0, 0⟩, ⟨11, 267, 5, 2066015, 2414680, 0, 0, 0⟩, ⟨11, 268, 5, 2414681, 2449994, 0, 0, 0⟩, ⟨11, 229, 2, 2449995, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_9 : List AQInterval := [⟨2, 273, 7, 1174434, 1478483, 0, 0, 0⟩, ⟨11, 260, 6, 1478484, 1708158, 14371991212, 13571649137, 0⟩, ⟨2, 279, 6, 1708159, 1936625, 70884031865, 69935087926, 0⟩, ⟨2, 287, 6, 1936626, 2186632, 0, 0, 0⟩, ⟨11, 272, 5, 2186633, 2547013, 22682321030, 22011267166, 0⟩, ⟨11, 230, 2, 2547014, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_10 : List AQInterval := [⟨11, 256, 6, 1305505, 1538841, 41233967409, 40418843436, 0⟩, ⟨11, 257, 6, 1538842, 1616106, 0, 0, 0⟩, ⟨11, 263, 6, 1616107, 1782619, 0, 0, 0⟩, ⟨2, 280, 6, 1782620, 1989984, 0, 0, 0⟩, ⟨2, 281, 6, 1989985, 2018437, 0, 0, 0⟩, ⟨11, 266, 5, 2018438, 2316672, 42468330974, 41797297357, 0⟩, ⟨11, 266, 5, 2316673, 2355040, 0, 0, 0⟩, ⟨11, 276, 5, 2355041, 2691247, 0, 0, 0⟩, ⟨11, 232, 2, 2691248, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_11 : List AQInterval := [⟨11, 263, 6, 1436576, 1737707, 17029955556, 16214930436, 0⟩, ⟨11, 263, 6, 1737708, 1765135, 0, 0, 0⟩, ⟨2, 279, 6, 1765136, 1948150, 0, 0, 0⟩, ⟨2, 280, 6, 1948151, 1978022, 0, 0, 0⟩, ⟨0, 291, 6, 1978023, 2221828, 0, 0, 0⟩, ⟨11, 272, 5, 2221829, 2554320, 0, 0, 0⟩, ⟨11, 265, 4, 2554321, 2965486, 63440708826, 62915519511, 0⟩, ⟨11, 266, 4, 2965487, 3095303, 0, 0, 0⟩, ⟨11, 233, 2, 3095304, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_12 : List AQInterval := [⟨11, 267, 6, 1567647, 1810188, 0, 0, 0⟩, ⟨2, 282, 6, 1810189, 2019184, 17293671574, 16367140667, 0⟩, ⟨2, 283, 6, 2019185, 2050087, 0, 0, 0⟩, ⟨0, 294, 6, 2050088, 2296878, 0, 0, 0⟩, ⟨0, 295, 6, 2296879, 2324244, 0, 0, 0⟩, ⟨11, 275, 5, 2324245, 2639185, 0, 0, 0⟩, ⟨0, 299, 5, 2639186, 3040432, 0, 0, 0⟩, ⟨0, 300, 5, 3040433, 3075632, 0, 0, 0⟩, ⟨0, 247, 2, 3075633, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_13 : List AQInterval := [⟨2, 281, 6, 1698718, 1916720, 72704805554, 71745190255, 0⟩, ⟨2, 282, 6, 1916721, 2007876, 0, 0, 0⟩, ⟨0, 290, 6, 2007877, 2169451, 0, 0, 0⟩, ⟨11, 270, 5, 2169452, 2445086, 18926340941, 18263937310, 0⟩, ⟨11, 270, 5, 2445087, 2462567, 0, 0, 0⟩, ⟨0, 294, 5, 2462568, 2764108, 154426509479, 153498013819, 0⟩, ⟨0, 293, 5, 2764109, 2805997, 20449049130, 19592616513, 0⟩, ⟨0, 305, 5, 2805998, 3235769, 0, 0, 0⟩, ⟨0, 249, 2, 3235770, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_14 : List AQInterval := [⟨2, 287, 6, 1829789, 2093010, 27434405554, 26480406614, 0⟩, ⟨2, 288, 6, 2093011, 2142590, 0, 0, 0⟩, ⟨0, 297, 6, 2142591, 2354255, 0, 0, 0⟩, ⟨11, 275, 5, 2354256, 2614520, 0, 0, 0⟩, ⟨11, 276, 5, 2614521, 2645215, 0, 0, 0⟩, ⟨0, 299, 5, 2645216, 3023077, 0, 0, 0⟩, ⟨0, 300, 5, 3023078, 3058839, 0, 0, 0⟩, ⟨1, 207, 3, 3058840, 3578248, 9548341911, 9365295930, 0⟩, ⟨1, 207, 3, 3578249, 3593089, 0, 0, 0⟩, ⟨1, 200, 2, 3593090, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_15 : List AQInterval := [⟨0, 292, 6, 1960860, 2107353, 92806813992, 91689254625, 0⟩, ⟨0, 295, 6, 2107354, 2287269, 0, 0, 0⟩, ⟨11, 273, 5, 2287270, 2535856, 0, 0, 0⟩, ⟨0, 296, 5, 2535857, 2861623, 96407347199, 95501024386, 0⟩, ⟨0, 296, 5, 2861624, 2901075, 0, 0, 0⟩, ⟨1, 203, 3, 2901076, 3319024, 21797945756, 21614906524, 0⟩, ⟨1, 203, 3, 3319025, 3344525, 338757365, 162989188, 0⟩, ⟨0, 280, 3, 3344526, 4077049, 431691440740, 431098257632, 0⟩, ⟨0, 278, 3, 4077050, 4699607, 0, 0, 0⟩, ⟨0, 296, 3, 4699608, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_16 : List AQInterval := [⟨0, 300, 6, 2091931, 2395237, 0, 0, 0⟩, ⟨0, 290, 5, 2395238, 2603969, 136036159841, 135129939454, 0⟩, ⟨0, 291, 5, 2603970, 2678180, 76417010710, 75538381823, 0⟩, ⟨0, 299, 5, 2678181, 3004040, 0, 0, 0⟩, ⟨0, 300, 5, 3004041, 3040480, 0, 0, 0⟩, ⟨1, 206, 3, 3040481, 3511145, 7116345756, 6935127960, 0⟩, ⟨1, 194, 2, 3511146, 4292227, 128044485711, 127903827420, 0⟩, ⟨1, 194, 2, 4292228, 5161158, 0, 0, 0⟩, ⟨1, 203, 2, 5161159, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_17 : List AQInterval := [⟨11, 273, 5, 2223002, 2452266, 22182311111, 21507418654, 0⟩, ⟨11, 274, 5, 2452267, 2532310, 0, 0, 0⟩, ⟨0, 295, 5, 2532311, 2808413, 90916159841, 90015537154, 0⟩, ⟨0, 303, 5, 2808414, 3136223, 0, 0, 0⟩, ⟨1, 208, 3, 3136224, 3622801, 0, 0, 0⟩, ⟨1, 194, 2, 3622802, 4430670, 94889295886, 94756790387, 0⟩, ⟨1, 195, 2, 4430671, 5128621, 0, 0, 0⟩, ⟨1, 204, 2, 5128622, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_18 : List AQInterval := [⟨11, 277, 5, 2354073, 2598280, 0, 0, 0⟩, ⟨0, 298, 5, 2598281, 2886642, 100813722016, 99896854883, 0⟩, ⟨0, 299, 5, 2886643, 2982515, 0, 0, 0⟩, ⟨1, 205, 3, 2982516, 3317085, 46793126681, 46599413707, 0⟩, ⟨1, 205, 3, 3317086, 3438911, 0, 0, 0⟩, ⟨0, 301, 4, 3438912, 3941788, 74974243454, 74267592982, 0⟩, ⟨0, 301, 4, 3941789, 3972070, 0, 0, 0⟩, ⟨1, 173, 1, 3972071, 6000000, 216502248584, 216415276603, 0⟩]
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
private def ivs_g5_1_19 : List AQInterval := [⟨0, 291, 5, 2485144, 2572502, 136279347199, 135368077766, 0⟩, ⟨0, 297, 5, 2572503, 2844659, 95930534590, 95019265157, 0⟩, ⟨0, 306, 5, 2844660, 3213455, 0, 0, 0⟩, ⟨1, 209, 3, 3213456, 3659668, 0, 0, 0⟩, ⟨0, 307, 4, 3659669, 4236132, 0, 0, 0⟩, ⟨1, 173, 1, 4236133, 6000000, 205945449870, 205860298134, 0⟩]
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
private def ivs_g5_1_20 : List AQInterval := [⟨0, 301, 5, 2616215, 2935150, 107661684521, 106729082293, 0⟩, ⟨0, 301, 5, 2935151, 3032782, 0, 0, 0⟩, ⟨0, 311, 5, 3032783, 3344724, 0, 0, 0⟩, ⟨1, 212, 3, 3344725, 3806647, 0, 0, 0⟩, ⟨1, 213, 3, 3806648, 3854622, 0, 0, 0⟩, ⟨10, 175, 2, 3854623, 4501192, 0, 0, 0⟩, ⟨10, 176, 2, 4501193, 4578895, 0, 0, 0⟩, ⟨10, 148, 1, 4578896, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_21 : List AQInterval := [⟨0, 307, 5, 2747286, 3145882, 65757672104, 64825339042, 0⟩, ⟨0, 307, 5, 3145883, 3220842, 0, 0, 0⟩, ⟨1, 209, 3, 3220843, 3639698, 0, 0, 0⟩, ⟨0, 306, 4, 3639699, 4175142, 0, 0, 0⟩, ⟨0, 307, 4, 4175143, 4219569, 0, 0, 0⟩, ⟨1, 202, 2, 4219570, 5154140, 50844495886, 50717454695, 0⟩, ⟨1, 203, 2, 5154141, 5504064, 0, 0, 0⟩, ⟨1, 209, 2, 5504065, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_22 : List AQInterval := [⟨0, 312, 5, 2878357, 3319001, 20637672104, 19710936742, 0⟩, ⟨0, 312, 5, 3319002, 3342776, 0, 0, 0⟩, ⟨1, 212, 3, 3342777, 3786836, 0, 0, 0⟩, ⟨10, 174, 2, 3786837, 4336850, 11209422382, 11137517345, 0⟩, ⟨10, 175, 2, 4336851, 4476677, 0, 0, 0⟩, ⟨1, 206, 2, 4476678, 5460098, 45430090778, 45301693435, 0⟩, ⟨1, 206, 2, 5460099, 5703167, 0, 0, 0⟩, ⟨1, 210, 2, 5703168, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_23 : List AQInterval := [⟨0, 316, 5, 3009428, 3402813, 0, 0, 0⟩, ⟨0, 300, 4, 3402814, 3805767, 123761412930, 123036591768, 0⟩, ⟨0, 301, 4, 3805768, 3919195, 18116684436, 17433357714, 0⟩, ⟨10, 176, 2, 3919196, 4526406, 4009422382, 3938410595, 0⟩, ⟨10, 176, 2, 4526407, 4544440, 0, 0, 0⟩, ⟨1, 207, 2, 4544441, 5579464, 31612493327, 31486822183, 0⟩, ⟨1, 207, 2, 5579465, 5727902, 0, 0, 0⟩, ⟨1, 211, 2, 5727903, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_24 : List AQInterval := [⟨1, 209, 3, 3140499, 3494629, 30783522916, 30590301428, 0⟩, ⟨1, 209, 3, 3494630, 3604678, 0, 0, 0⟩, ⟨0, 305, 4, 3604679, 4085500, 35863843454, 35162045116, 0⟩, ⟨0, 305, 4, 4085501, 4101142, 0, 0, 0⟩, ⟨10, 179, 2, 4101143, 4757378, 0, 0, 0⟩, ⟨1, 211, 2, 4757379, 5868549, 26226888239, 26099865310, 0⟩, ⟨1, 210, 2, 5868550, 5927154, 0, 0, 0⟩, ⟨1, 211, 2, 5927155, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_25 : List AQInterval := [⟨1, 213, 3, 3271570, 3718898, 17855519170, 17662414400, 0⟩, ⟨1, 213, 3, 3718899, 3798805, 0, 0, 0⟩, ⟨0, 311, 4, 3798806, 4350774, 0, 0, 0⟩, ⟨1, 204, 2, 4350775, 5203476, 56025290778, 55895578968, 0⟩, ⟨1, 203, 2, 5203477, 5340213, 0, 0, 0⟩, ⟨1, 212, 2, 5340214, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_26 : List AQInterval := [⟨0, 300, 4, 3402641, 3767751, 121009412930, 120284933188, 0⟩, ⟨0, 301, 4, 3767752, 3881161, 17380684436, 16697449024, 0⟩, ⟨0, 312, 4, 3881162, 4380321, 0, 0, 0⟩, ⟨0, 297, 3, 4380322, 4960177, 243534648306, 242967812103, 0⟩, ⟨0, 297, 3, 4960178, 5171396, 14193963636, 13701366036, 0⟩, ⟨0, 310, 3, 5171397, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_27 : List AQInterval := [⟨0, 307, 4, 3533712, 3988081, 146836542633, 146080950795, 0⟩, ⟨0, 306, 4, 3988082, 4114676, 0, 0, 0⟩, ⟨0, 319, 4, 4114677, 4627381, 0, 0, 0⟩, ⟨0, 302, 3, 4627382, 5416355, 132801878760, 132260870583, 0⟩, ⟨0, 303, 3, 5416356, 5590466, 0, 0, 0⟩, ⟨0, 310, 3, 5590467, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_28 : List AQInterval := [⟨0, 312, 4, 3664783, 4207406, 112932532716, 112177210044, 0⟩, ⟨0, 311, 4, 4207407, 4321612, 0, 0, 0⟩, ⟨0, 324, 4, 4321613, 4777920, 0, 0, 0⟩, ⟨0, 305, 3, 4777921, 5611669, 102721878760, 102184602383, 0⟩, ⟨0, 306, 3, 5611670, 5763406, 0, 0, 0⟩, ⟨0, 311, 3, 5763407, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_29 : List AQInterval := [⟨0, 314, 4, 3795854, 4412175, 16321392702, 15601870299, 0⟩, ⟨0, 315, 4, 4412176, 4462710, 0, 0, 0⟩, ⟨0, 296, 3, 4462711, 5012683, 146280301772, 145746757195, 0⟩, ⟨0, 297, 3, 5012684, 5121468, 14193963636, 13701366036, 0⟩, ⟨0, 297, 3, 5121469, 5134712, 60037140372, 59529619542, 0⟩, ⟨0, 311, 3, 5134713, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_30 : List AQInterval := [⟨0, 318, 4, 3926925, 4558191, 0, 0, 0⟩, ⟨0, 320, 4, 4558192, 4625932, 0, 0, 0⟩, ⟨0, 301, 3, 4625933, 5336185, 126654686416, 126117480308, 0⟩, ⟨0, 301, 3, 5336186, 5418219, 0, 0, 0⟩, ⟨0, 311, 3, 5418220, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_31 : List AQInterval := [⟨0, 323, 4, 4057996, 4706617, 0, 0, 0⟩, ⟨0, 303, 3, 4706618, 5427085, 136606671120, 136062157830, 0⟩, ⟨0, 304, 3, 5427086, 5612451, 0, 0, 0⟩, ⟨0, 311, 3, 5612452, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_32 : List AQInterval := [⟨0, 327, 4, 4189067, 4784907, 0, 0, 0⟩, ⟨0, 305, 3, 4784908, 5575476, 101374678760, 100837569520, 0⟩, ⟨0, 306, 3, 5575477, 5725855, 0, 0, 0⟩, ⟨0, 311, 3, 5725856, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_33 : List AQInterval := [⟨1, 201, 2, 4320138, 4833689, 61609293327, 61479900705, 0⟩, ⟨1, 201, 2, 4833690, 5028196, 0, 0, 0⟩, ⟨1, 211, 2, 5028197, 5920246, 0, 0, 0⟩, ⟨1, 213, 2, 5920247, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_34 : List AQInterval := [⟨1, 203, 2, 4451209, 5139889, 35279698454, 35155607767, 0⟩, ⟨1, 205, 2, 5139890, 5434224, 0, 0, 0⟩, ⟨1, 213, 2, 5434225, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_35 : List AQInterval := [⟨1, 205, 2, 4582280, 5345170, 24268498454, 24145773844, 0⟩, ⟨1, 208, 2, 5345171, 5682407, 0, 0, 0⟩, ⟨1, 213, 2, 5682408, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_36 : List AQInterval := [⟨2, 295, 3, 4713351, 4917690, 110824459091, 110357768917, 0⟩, ⟨2, 296, 3, 4917691, 5049956, 77131672474, 76674475364, 0⟩, ⟨2, 296, 3, 5049957, 5065682, 38862892606, 38418435623, 0⟩, ⟨2, 305, 3, 5065683, 5654931, 38501252414, 38040884068, 0⟩, ⟨2, 305, 3, 5654932, 5703947, 0, 0, 0⟩, ⟨2, 311, 3, 5703948, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_37 : List AQInterval := [⟨2, 300, 3, 4844422, 5264419, 92968445748, 92498673663, 0⟩, ⟨2, 300, 3, 5264420, 5361875, 17230885889, 16786445977, 0⟩, ⟨2, 311, 3, 5361876, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_38 : List AQInterval := [⟨2, 304, 3, 4975493, 5420516, 107659619214, 107177490504, 0⟩, ⟨2, 304, 3, 5420517, 5615172, 0, 0, 0⟩, ⟨2, 312, 3, 5615173, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_39 : List AQInterval := [⟨2, 308, 3, 5106564, 5651729, 85518812618, 85036812139, 0⟩, ⟨2, 307, 3, 5651730, 5773310, 0, 0, 0⟩, ⟨2, 312, 3, 5773311, 6000000, 0, 0, 0⟩]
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
private def ivs_g5_1_40 : List AQInterval := [⟨2, 310, 3, 5237635, 5886957, 19320439094, 18857162326, 0⟩, ⟨2, 311, 3, 5886958, 5966087, 0, 0, 0⟩, ⟨2, 312, 3, 5966088, 6000000, 0, 0, 0⟩]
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
