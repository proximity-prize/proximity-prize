import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g5_1_0 := baseRank_53_24
private abbrev pT_g5_1_0 := tailRank_53_24
private theorem hpT_g5_1_0 : buildWUTables 53 24 = (pB_g5_1_0, pT_g5_1_0) := rank_eq_53_24
private abbrev pB_g5_1_2 := baseRank_66_30
private abbrev pT_g5_1_2 := tailRank_66_30
private theorem hpT_g5_1_2 : buildWUTables 66 30 = (pB_g5_1_2, pT_g5_1_2) := rank_eq_66_30
private abbrev pB_g5_1_8 := baseRank_83_42
private abbrev pT_g5_1_8 := tailRank_83_42
private theorem hpT_g5_1_8 : buildWUTables 83 42 = (pB_g5_1_8, pT_g5_1_8) := rank_eq_83_42
private abbrev pB_g5_1_13 := baseRank_88_42
private abbrev pT_g5_1_13 := tailRank_88_42
private theorem hpT_g5_1_13 : buildWUTables 88 42 = (pB_g5_1_13, pT_g5_1_13) := rank_eq_88_42
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_1_0, pT_g5_1_0)
  | 2 => (pB_g5_1_2, pT_g5_1_2)
  | 8 => (pB_g5_1_8, pT_g5_1_8)
  | 13 => (pB_g5_1_13, pT_g5_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_8 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_42
private def ivs_g5_1_4 : List AQInterval := [⟨8, 237, 8, 516827, 815119, 0, 0, 0⟩, ⟨8, 242, 7, 815120, 1490553, 11756453700, 9371267111, 0⟩, ⟨8, 183, 0, 1490554, 4490000, 447066759067, 447458937073, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon true 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_8 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_42
private def ivs_g5_1_5 : List AQInterval := [⟨8, 241, 7, 647898, 1313271, 54744374024, 51083353539, 0⟩, ⟨8, 240, 5, 1313272, 2220054, 95551036593, 93711677181, 0⟩, ⟨8, 174, 0, 2220055, 4490000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon true 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_8 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_42
private def ivs_g5_1_6 : List AQInterval := [⟨8, 248, 7, 778969, 1510861, 21312057992, 19237502401, 0⟩, ⟨8, 233, 4, 1510862, 2567686, 154720864155, 153832549111, 0⟩, ⟨8, 174, 0, 2567687, 4490000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon true 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_8 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_42
private def ivs_g5_1_7 : List AQInterval := [⟨8, 255, 7, 910040, 1632677, 1741177867, 348555632, 0⟩, ⟨8, 236, 4, 1632678, 2662449, 151881216187, 150624362205, 0⟩, ⟨8, 174, 0, 2662450, 4490000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon true 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_8 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_42
private def ivs_g5_1_8 : List AQInterval := [⟨8, 253, 7, 1041111, 1214196, 0, 0, 0⟩, ⟨8, 247, 6, 1214197, 1857931, 43263629000, 39922950362, 0⟩, ⟨8, 228, 3, 1857932, 3287595, 219483537642, 218421468289, 0⟩, ⟨8, 174, 0, 3287596, 4490000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon true 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_13 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private def ivs_g5_1_9 : List AQInterval := [⟨13, 275, 7, 1172182, 1885482, 12356389236, 9567044018, 0⟩, ⟨13, 270, 5, 1885483, 2836664, 160482248744, 158889480621, 0⟩, ⟨13, 186, 0, 2836665, 4490000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (501208, 83610791, 28610910, 16601118489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon true 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_8 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_42
private def ivs_g5_1_10 : List AQInterval := [⟨8, 258, 6, 1303253, 2039171, 41550715987, 39815637790, 0⟩, ⟨8, 247, 4, 2039172, 3170032, 99807154567, 98776004280, 0⟩, ⟨8, 174, 0, 3170033, 4490000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon true 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_8 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_42
private def ivs_g5_1_11 : List AQInterval := [⟨8, 264, 6, 1434324, 2217326, 15848055839, 14637816039, 0⟩, ⟨8, 253, 4, 2217327, 3444299, 82825193568, 81776885847, 0⟩, ⟨8, 174, 0, 3444300, 4490000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon true 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_8 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_42
private def ivs_g5_1_12 : List AQInterval := [⟨8, 268, 6, 1565395, 2244517, 0, 0, 0⟩, ⟨8, 253, 4, 2244518, 3393499, 88416116679, 87195013682, 0⟩, ⟨8, 174, 0, 3393500, 4490000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon true 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_13 : statsWU 287 88 42 = (493124, 81270473, 28138426, 15923586323) := groupStats_287_88_42
private def ivs_g5_1_13 : List AQInterval := [⟨13, 282, 6, 1696466, 2408062, 65941484060, 63654838355, 0⟩, ⟨13, 288, 5, 2408063, 3447939, 22210707050, 21055017240, 0⟩, ⟨13, 186, 0, 3447940, 4490000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (493124, 81270473, 28138426, 15923586323)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon true 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_13_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_13 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) := groupStats_286_88_42
private def ivs_g5_1_14 : List AQInterval := [⟨13, 288, 6, 1827537, 2569244, 16315350980, 14878238423, 0⟩, ⟨13, 272, 4, 2569245, 3702733, 207696143442, 206321471488, 0⟩, ⟨13, 186, 0, 3702734, 4490000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (491103, 80690446, 28020305, 15757118574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon true 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_14_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_13 : statsWU 285 88 42 = (489082, 80112440, 27902184, 15591808858) := groupStats_285_88_42
private def ivs_g5_1_15 : List AQInterval := [⟨13, 287, 6, 1958608, 2456673, 0, 0, 0⟩, ⟨13, 289, 5, 2456674, 3425961, 17519450308, 16353522057, 0⟩, ⟨13, 191, 0, 3425962, 4490000, 886779436612, 887242358821, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (489082, 80112440, 27902184, 15591808858)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon true 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_15_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_8 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_42
private def ivs_g5_1_16 : List AQInterval := [⟨8, 268, 5, 2089679, 2884638, 30087061576, 28077326213, 0⟩, ⟨8, 246, 3, 2884639, 4303677, 122323652379, 121521297091, 0⟩, ⟨8, 174, 0, 4303678, 4490000, 0, 0, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon true 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_8 : statsWU 267 83 42 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_42
private def ivs_g5_1_17 : List AQInterval := [⟨8, 274, 5, 2220750, 3089866, 9382177769, 8335459602, 0⟩, ⟨8, 247, 3, 3089867, 4490000, 52639068403, 52085749241, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon true 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_8 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_42
private def ivs_g5_1_18 : List AQInterval := [⟨8, 280, 5, 2351821, 3217717, 3150928, 0, 0⟩, ⟨8, 247, 3, 3217718, 4490000, 21460758968, 20972789743, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon true 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_8 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_42
private def ivs_g5_1_19 : List AQInterval := [⟨8, 278, 5, 2482892, 2710031, 0, 0, 0⟩, ⟨8, 264, 4, 2710032, 3690344, 57789104938, 56475436602, 0⟩, ⟨8, 205, 1, 3690345, 4490000, 304469942375, 304375738573, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon true 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_13 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) := groupStats_280_88_42
private def ivs_g5_1_20 : List AQInterval := [⟨13, 297, 5, 2613963, 3501687, 0, 0, 0⟩, ⟨13, 260, 3, 3501688, 4490000, 69658554235, 69067640249, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (478977, 77252725, 27311579, 14782489303)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon true 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_20_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_13 : statsWU 279 88 42 = (476956, 76686845, 27193458, 14624042903) := groupStats_279_88_42
private def ivs_g5_1_21 : List AQInterval := [⟨13, 303, 5, 2745034, 3588336, 3591851747, 2374033390, 0⟩, ⟨13, 261, 3, 3588337, 4490000, 51359933180, 50778615503, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (476956, 76686845, 27193458, 14624042903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon true 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_13 : statsWU 278 88 42 = (474935, 76122986, 27075337, 14466726242) := groupStats_278_88_42
private def ivs_g5_1_22 : List AQInterval := [⟨13, 299, 5, 2876105, 3238833, 0, 0, 0⟩, ⟨13, 290, 4, 3238834, 4387722, 60577844944, 59526866337, 0⟩, ⟨13, 195, 0, 4387723, 4490000, 979399642068, 979439115829, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (474935, 76122986, 27075337, 14466726242)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon true 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_8 : statsWU 261 83 42 = (398223, 59959501, 21425180, 10701133639) := groupStats_261_83_42
private def ivs_g5_1_23 : List AQInterval := [⟨8, 274, 4, 3007176, 4007037, 31922561531, 28742454981, 0⟩, ⟨8, 228, 2, 4007038, 4490000, 135694483859, 135296700295, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon true 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_8 : statsWU 260 83 42 = (396417, 59488135, 21325549, 10578107113) := groupStats_260_83_42
private def ivs_g5_1_24 : List AQInterval := [⟨8, 279, 4, 3138247, 4223193, 15112288222, 13742833367, 0⟩, ⟨8, 228, 2, 4223194, 4490000, 115403114981, 115105899195, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon true 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_8 : statsWU 259 83 42 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_42
private def ivs_g5_1_25 : List AQInterval := [⟨8, 284, 4, 3269318, 4394950, 6190587428, 5352868928, 0⟩, ⟨8, 229, 2, 4394951, 4490000, 96680167670, 96401261128, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon true 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_8 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) := groupStats_258_83_42
private def ivs_g5_1_26 : List AQInterval := [⟨8, 288, 4, 3400389, 4490000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon true 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_8 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) := groupStats_257_83_42
private def ivs_g5_1_27 : List AQInterval := [⟨8, 291, 4, 3531460, 4490000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon true 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_8 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) := groupStats_256_83_42
private def ivs_g5_1_28 : List AQInterval := [⟨8, 288, 4, 3662531, 4054616, 0, 0, 0⟩, ⟨8, 254, 3, 4054617, 4490000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon true 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_2 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) := groupStats_181_66_30
private def ivs_g5_1_29 : List AQInterval := [⟨2, 217, 3, 3793602, 3989110, 0, 0, 0⟩, ⟨2, 186, 2, 3989111, 4490000, 41456976463, 41272899750, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (170903, 18175362, 7241786, 2265607162)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon true 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_0 : statsWU 150 53 24 = (93375, 8192750, 3176050, 845339000) := groupStats_150_53_24
private def ivs_g5_1_30 : List AQInterval := [⟨0, 168, 2, 3924673, 4490000, 0, 0, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (93375, 8192750, 3176050, 845339000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon true 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_2 : statsWU 179 66 30 = (168609, 17761295, 7141594, 2190867495) := groupStats_179_66_30
private def ivs_g5_1_31 : List AQInterval := [⟨2, 188, 2, 4055744, 4490000, 75829537224, 75380482097, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (168609, 17761295, 7141594, 2190867495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon true 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_8 : statsWU 252 83 42 = (381969, 55782223, 20528501, 9627464833) := groupStats_252_83_42
private def ivs_g5_1_32 : List AQInterval := [⟨8, 262, 3, 4186815, 4490000, 30232910406, 29624874487, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon true 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_8.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 1 ivs = true := by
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
  | _ + 33 => omega

private abbrev pB_g6_1_0 := baseRank_52_24
private abbrev pT_g6_1_0 := tailRank_52_24
private theorem hpT_g6_1_0 : buildWUTables 52 24 = (pB_g6_1_0, pT_g6_1_0) := rank_eq_52_24
private abbrev pB_g6_1_2 := baseRank_65_30
private abbrev pT_g6_1_2 := tailRank_65_30
private theorem hpT_g6_1_2 : buildWUTables 65 30 = (pB_g6_1_2, pT_g6_1_2) := rank_eq_65_30
private abbrev pB_g6_1_8 := baseRank_82_42
private abbrev pT_g6_1_8 := tailRank_82_42
private theorem hpT_g6_1_8 : buildWUTables 82 42 = (pB_g6_1_8, pT_g6_1_8) := rank_eq_82_42
private abbrev pB_g6_1_13 := baseRank_87_42
private abbrev pT_g6_1_13 := tailRank_87_42
private theorem hpT_g6_1_13 : buildWUTables 87 42 = (pB_g6_1_13, pT_g6_1_13) := rank_eq_87_42
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 2 => (pB_g6_1_2, pT_g6_1_2)
  | 8 => (pB_g6_1_8, pT_g6_1_8)
  | 13 => (pB_g6_1_13, pT_g6_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_8 : statsWU 279 82 42 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_42
private def ivs_g6_1_5 : List AQInterval := [⟨8, 242, 6, 644171, 1587743, 33238694810, 31779641057, 0⟩, ⟨8, 214, 2, 1587744, 4150958, 295430788948, 294950547770, 0⟩, ⟨8, 174, 0, 4150959, 4490000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon true 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_8 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_42
private def ivs_g6_1_6 : List AQInterval := [⟨8, 247, 6, 775242, 1733137, 9045437303, 7856411694, 0⟩, ⟨8, 215, 2, 1733138, 4233162, 282631093938, 282171871339, 0⟩, ⟨8, 174, 0, 4233163, 4490000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon true 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_8 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_42
private def ivs_g6_1_7 : List AQInterval := [⟨8, 251, 6, 906313, 1750274, 0, 0, 0⟩, ⟨8, 226, 3, 1750275, 3054752, 187822846526, 187011524132, 0⟩, ⟨8, 174, 0, 3054753, 4490000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon true 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_8 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_42
private def ivs_g6_1_8 : List AQInterval := [⟨8, 248, 6, 1037384, 1343301, 0, 0, 0⟩, ⟨8, 246, 5, 1343302, 2245699, 39823681244, 37593166405, 0⟩, ⟨8, 184, 0, 2245700, 4490000, 454391072570, 454504332756, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon true 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_8 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_42
private def ivs_g6_1_9 : List AQInterval := [⟨8, 252, 6, 1168455, 1287538, 0, 0, 0⟩, ⟨8, 242, 5, 1287539, 2018290, 54394452460, 52683791351, 0⟩, ⟨8, 231, 3, 2018291, 3341918, 163815453579, 162608057448, 0⟩, ⟨8, 174, 0, 3341919, 4490000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon true 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_8 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_42
private def ivs_g6_1_10 : List AQInterval := [⟨8, 249, 5, 1299526, 2153712, 61298882447, 59456236258, 0⟩, ⟨8, 256, 4, 2153713, 3505823, 44134048575, 43231015710, 0⟩, ⟨8, 174, 0, 3505824, 4490000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon true 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_8 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_42
private def ivs_g6_1_11 : List AQInterval := [⟨8, 256, 5, 1430597, 2394422, 40175509296, 38855124791, 0⟩, ⟨8, 241, 3, 2394423, 4028234, 121413339485, 120629322823, 0⟩, ⟨8, 174, 0, 4028235, 4490000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon true 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_8 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_42
private def ivs_g6_1_12 : List AQInterval := [⟨8, 261, 5, 1561668, 2566353, 19449139803, 18444035243, 0⟩, ⟨8, 220, 2, 2566354, 4490000, 214842663635, 214401694260, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon true 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_8 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private def ivs_g6_1_13 : List AQInterval := [⟨8, 265, 5, 1692739, 2692036, 0, 0, 0⟩, ⟨8, 221, 2, 2692037, 4490000, 212348391238, 211922674503, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon true 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_8 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private def ivs_g6_1_14 : List AQInterval := [⟨8, 262, 5, 1823810, 2396507, 0, 0, 0⟩, ⟨8, 262, 4, 2396508, 3659853, 28304785133, 27366443536, 0⟩, ⟨8, 174, 0, 3659854, 4490000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon true 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_13 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private def ivs_g6_1_15 : List AQInterval := [⟨13, 283, 5, 1954881, 2911536, 53635095033, 52113282836, 0⟩, ⟨13, 261, 3, 2911537, 4398895, 293376470843, 292361540545, 0⟩, ⟨13, 186, 0, 4398896, 4490000, 0, 0, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (479665, 78458359, 27073488, 15262911619)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon true 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_15_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_13 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private def ivs_g6_1_16 : List AQInterval := [⟨13, 287, 5, 2085952, 3053188, 6415838975, 5237323105, 0⟩, ⟨13, 261, 3, 3053189, 4490000, 177041089796, 176274051827, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon true 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_16_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_13 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) := groupStats_283_87_42
private def ivs_g6_1_17 : List AQInterval := [⟨13, 290, 5, 2217023, 3013963, 0, 0, 0⟩, ⟨13, 289, 4, 3013964, 4340235, 23316457092, 22122025681, 0⟩, ⟨13, 186, 0, 4340236, 4490000, 0, 0, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475709, 77332877, 26844814, 14942711001)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon true 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_17_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_13 : statsWU 282 87 42 = (473731, 76773103, 26730477, 14784294959) := groupStats_282_87_42
private def ivs_g6_1_18 : List AQInterval := [⟨13, 287, 5, 2348094, 2573980, 0, 0, 0⟩, ⟨13, 273, 4, 2573981, 3461838, 157321311840, 155228360536, 0⟩, ⟨13, 238, 2, 3461839, 4490000, 448553787415, 448024284753, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (473731, 76773103, 26730477, 14784294959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon true 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_18_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_8 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_42
private def ivs_g6_1_19 : List AQInterval := [⟨8, 265, 4, 2479165, 3528565, 33226790341, 32206542202, 0⟩, ⟨8, 224, 2, 3528566, 4490000, 161291842879, 160839523086, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon true 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_8 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private def ivs_g6_1_20 : List AQInterval := [⟨8, 270, 4, 2610236, 3741584, 16582417731, 15774065699, 0⟩, ⟨8, 225, 2, 3741585, 4490000, 120359662726, 120023751182, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon true 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_8 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private def ivs_g6_1_21 : List AQInterval := [⟨8, 274, 4, 2741307, 3906781, 141719966, 0, 0⟩, ⟨8, 225, 2, 3906782, 4490000, 124934016520, 124575215210, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon true 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_8 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private def ivs_g6_1_22 : List AQInterval := [⟨8, 279, 4, 2872378, 3995230, 0, 0, 0⟩, ⟨8, 227, 2, 3995231, 4490000, 104479230543, 104158148065, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon true 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_8 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private def ivs_g6_1_23 : List AQInterval := [⟨8, 279, 4, 3003449, 3839049, 0, 0, 0⟩, ⟨8, 252, 3, 3839050, 4490000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_2 : statsWU 186 65 30 = (172422, 18732246, 7214010, 2394207996) := groupStats_186_65_30
private def ivs_g6_1_24 : List AQInterval := [⟨2, 211, 3, 3134520, 3784697, 0, 0, 0⟩, ⟨2, 184, 2, 3784698, 4490000, 0, 0, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (172422, 18732246, 7214010, 2394207996)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon true 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_13 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) := groupStats_275_87_42
private def ivs_g6_1_25 : List AQInterval := [⟨13, 299, 4, 3265591, 4414945, 1266429527, 285837821, 0⟩, ⟨13, 244, 2, 4414946, 4490000, 310694289134, 310110136364, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon true 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_13 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) := groupStats_274_87_42
private def ivs_g6_1_26 : List AQInterval := [⟨13, 304, 4, 3396662, 4489201, 83620063, 0, 0⟩, ⟨13, 246, 2, 4489202, 4490000, 272590856505, 272040586863, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457907, 72366119, 25815781, 13556866839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon true 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_26_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_13 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) := groupStats_273_87_42
private def ivs_g6_1_27 : List AQInterval := [⟨13, 300, 4, 3527733, 4217256, 0, 0, 0⟩, ⟨13, 267, 3, 4217257, 4490000, 0, 0, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455929, 71824147, 25701444, 13408366511)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon true 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_0 : statsWU 152 52 24 = (92075, 8150450, 3080200, 850819400) := groupStats_152_52_24
private def ivs_g6_1_28 : List AQInterval := [⟨0, 169, 2, 3658804, 4490000, 1016944598, 921363638, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92075, 8150450, 3080200, 850819400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon true 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_8 : statsWU 255 82 42 = (379260, 55871319, 20152853, 9747228519) := groupStats_255_82_42
private def ivs_g6_1_29 : List AQInterval := [⟨8, 264, 3, 3789875, 4490000, 44858044029, 43886016380, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon true 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_8 : statsWU 254 82 42 = (377496, 55421499, 20056708, 9632524419) := groupStats_254_82_42
private def ivs_g6_1_30 : List AQInterval := [⟨8, 262, 3, 3920946, 4490000, 22583457225, 21389821791, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon true 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_8 : statsWU 253 82 42 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_42
private def ivs_g6_1_31 : List AQInterval := [⟨8, 262, 3, 4052017, 4490000, 17160383004, 16378667645, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon true 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_31_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_8 : statsWU 252 82 42 = (373968, 54527151, 19864418, 9405806319) := groupStats_252_82_42
private def ivs_g6_1_32 : List AQInterval := [⟨8, 263, 3, 4183088, 4490000, 1889412658, 1504330998, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon true 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_8.symm)
    (by decide +kernel)

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
