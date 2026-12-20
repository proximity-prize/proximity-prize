import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g10_5_0 := baseRank_90_42
private abbrev pT_g10_5_0 := tailRank_90_42
private theorem hpT_g10_5_0 : buildWUTables 90 42 = (pB_g10_5_0, pT_g10_5_0) := rank_eq_90_42
private abbrev pB_g10_5_2 := baseRank_83_38
private abbrev pT_g10_5_2 := tailRank_83_38
private theorem hpT_g10_5_2 : buildWUTables 83 38 = (pB_g10_5_2, pT_g10_5_2) := rank_eq_83_38
private abbrev pB_g10_5_11 := baseRank_78_38
private abbrev pT_g10_5_11 := tailRank_78_38
private theorem hpT_g10_5_11 : buildWUTables 78 38 = (pB_g10_5_11, pT_g10_5_11) := rank_eq_78_38
private abbrev pB_g10_5_14 := baseRank_69_31
private abbrev pT_g10_5_14 := tailRank_69_31
private theorem hpT_g10_5_14 : buildWUTables 69 31 = (pB_g10_5_14, pT_g10_5_14) := rank_eq_69_31
private abbrev pB_g10_5_16 := baseRank_74_33
private abbrev pT_g10_5_16 := tailRank_74_33
private theorem hpT_g10_5_16 : buildWUTables 74 33 = (pB_g10_5_16, pT_g10_5_16) := rank_eq_74_33
private abbrev pB_g10_5_20 := baseRank_64_29
private abbrev pT_g10_5_20 := tailRank_64_29
private theorem hpT_g10_5_20 : buildWUTables 64 29 = (pB_g10_5_20, pT_g10_5_20) := rank_eq_64_29
private abbrev pB_g10_5_22 := baseRank_64_31
private abbrev pT_g10_5_22 := tailRank_64_31
private theorem hpT_g10_5_22 : buildWUTables 64 31 = (pB_g10_5_22, pT_g10_5_22) := rank_eq_64_31
private abbrev pB_g10_5_18 := baseRank_81_38
private abbrev pT_g10_5_18 := tailRank_81_38
private theorem hpT_g10_5_18 : buildWUTables 81 38 = (pB_g10_5_18, pT_g10_5_18) := rank_eq_81_38
private abbrev pB_g10_5_30 := baseRank_112_54
private abbrev pT_g10_5_30 := tailRank_112_54
private theorem hpT_g10_5_30 : buildWUTables 112 54 = (pB_g10_5_30, pT_g10_5_30) := rank_eq_112_54
private def pTbl_g10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 18 => (pB_g10_5_18, pT_g10_5_18)
  | 30 => (pB_g10_5_30, pT_g10_5_30)
  | 0 => (pB_g10_5_0, pT_g10_5_0)
  | 2 => (pB_g10_5_2, pT_g10_5_2)
  | 11 => (pB_g10_5_11, pT_g10_5_11)
  | 14 => (pB_g10_5_14, pT_g10_5_14)
  | 16 => (pB_g10_5_16, pT_g10_5_16)
  | 20 => (pB_g10_5_20, pT_g10_5_20)
  | 22 => (pB_g10_5_22, pT_g10_5_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_5_5_2 : statsWU 295 83 38 = (456573, 76546691, 24564774, 15366740519) := groupStats_295_83_38
private def ivs_g10_5_5 : List AQInterval := [⟨2, 252, 4, 632091, 1997123, 0, 0, 0⟩, ⟨2, 236, 2, 1997124, 4399102, 342917659497, 342581136492, 0⟩, ⟨2, 236, 2, 4399103, 5876845, 0, 0, 0⟩, ⟨2, 247, 2, 5876846, 6560000, 0, 0, 0⟩]
private def mask_g10_5_5 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456573, 76546691, 24564774, 15366740519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_5 : checkProfileCanon true 5 10 5 ivs_g10_5_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_5) (mask := mask_g10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_5_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_6_2 : statsWU 294 83 38 = (454779, 76017461, 24466117, 15210617669) := groupStats_294_83_38
private def ivs_g10_5_6 : List AQInterval := [⟨2, 248, 4, 763162, 1812077, 0, 0, 0⟩, ⟨2, 252, 3, 1812078, 3505467, 95320445748, 94850381868, 0⟩, ⟨2, 252, 3, 3505468, 3723054, 0, 0, 0⟩, ⟨2, 244, 2, 3723055, 6560000, 0, 0, 0⟩]
private def mask_g10_5_6 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454779, 76017461, 24466117, 15210617669)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_6 : checkProfileCanon true 6 10 5 ivs_g10_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_6) (mask := mask_g10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_6_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_7_2 : statsWU 293 83 38 = (452985, 75490025, 24367460, 15055551485) := groupStats_293_83_38
private def ivs_g10_5_7 : List AQInterval := [⟨2, 246, 4, 894233, 1539443, 0, 0, 0⟩, ⟨2, 241, 3, 1539444, 2834952, 106034099328, 105583977552, 0⟩, ⟨2, 244, 3, 2834953, 3214028, 0, 0, 0⟩, ⟨2, 246, 2, 3214029, 6560000, 0, 0, 0⟩]
private def mask_g10_5_7 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (452985, 75490025, 24367460, 15055551485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_7 : checkProfileCanon true 7 10 5 ivs_g10_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_7) (mask := mask_g10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_7_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_8_0 : statsWU 297 90 42 = (533071, 90782202, 31086076, 18397738254) := groupStats_297_90_42
private def ivs_g10_5_8 : List AQInterval := [⟨0, 261, 4, 1025304, 2339212, 22282922834, 21534923224, 0⟩, ⟨0, 261, 4, 2339213, 2421124, 0, 0, 0⟩, ⟨0, 239, 2, 2421125, 4432582, 364328778345, 363957381669, 0⟩, ⟨0, 239, 2, 4432583, 5643722, 0, 0, 0⟩, ⟨0, 250, 2, 5643723, 6560000, 0, 0, 0⟩]
private def mask_g10_5_8 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533071, 90782202, 31086076, 18397738254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_8 : checkProfileCanon true 8 10 5 ivs_g10_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_8) (mask := mask_g10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_8_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_9_0 : statsWU 296 90 42 = (530964, 90156423, 30960258, 18211881891) := groupStats_296_90_42
private def ivs_g10_5_9 : List AQInterval := [⟨0, 265, 4, 1156375, 2397033, 0, 0, 0⟩, ⟨0, 265, 3, 2397034, 4165891, 71211486416, 70681158730, 0⟩, ⟨0, 265, 3, 4165892, 4299279, 0, 0, 0⟩, ⟨0, 249, 2, 4299280, 6560000, 0, 0, 0⟩]
private def mask_g10_5_9 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530964, 90156423, 30960258, 18211881891)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_9 : checkProfileCanon true 9 10 5 ivs_g10_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_9) (mask := mask_g10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_9_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_10_0 : statsWU 295 90 42 = (528857, 89532751, 30834440, 18027274979) := groupStats_295_90_42
private def ivs_g10_5_10 : List AQInterval := [⟨0, 259, 4, 1287446, 1957909, 0, 0, 0⟩, ⟨0, 248, 3, 1957910, 2851956, 201246701772, 200706337926, 0⟩, ⟨0, 251, 3, 2851957, 3402823, 0, 0, 0⟩, ⟨0, 250, 2, 3402824, 6560000, 0, 0, 0⟩]
private def mask_g10_5_10 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528857, 89532751, 30834440, 18027274979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_10 : checkProfileCanon true 10 10 5 ivs_g10_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_10) (mask := mask_g10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_10_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_11_11 : statsWU 273 78 38 = (375765, 58406140, 19046170, 10857471170) := groupStats_273_78_38
private def ivs_g10_5_11 : List AQInterval := [⟨11, 237, 3, 1418517, 2545672, 80388963018, 79961323749, 0⟩, ⟨11, 239, 3, 2545673, 3360704, 0, 0, 0⟩, ⟨11, 238, 2, 3360705, 6355056, 0, 0, 0⟩, ⟨11, 241, 2, 6355057, 6560000, 0, 0, 0⟩]
private def mask_g10_5_11 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375765, 58406140, 19046170, 10857471170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_11 : checkProfileCanon true 11 10 5 ivs_g10_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_11) (mask := mask_g10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_12_11 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) := groupStats_272_78_38
private def ivs_g10_5_12 : List AQInterval := [⟨11, 239, 3, 1549588, 3093027, 36601004556, 36198547791, 0⟩, ⟨11, 242, 3, 3093028, 3469671, 0, 0, 0⟩, ⟨11, 206, 1, 3469672, 6560000, 243021710568, 242858566197, 0⟩]
private def mask_g10_5_12 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374166, 57969613, 18963308, 10738299299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_12 : checkProfileCanon true 12 10 5 ivs_g10_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_12) (mask := mask_g10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_13_11 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) := groupStats_271_78_38
private def ivs_g10_5_13 : List AQInterval := [⟨11, 243, 3, 1680659, 3310995, 24604998575, 24202548559, 0⟩, ⟨11, 245, 3, 3310996, 3568049, 0, 0, 0⟩, ⟨11, 206, 1, 3568050, 6560000, 243021710568, 242858566197, 0⟩]
private def mask_g10_5_13 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372567, 57534685, 18880446, 10619998883)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_13 : checkProfileCanon true 13 10 5 ivs_g10_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_13) (mask := mask_g10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_14_2 : statsWU 286 83 38 = (440427, 71848205, 23676861, 13999373453) := groupStats_286_83_38
private def ivs_g10_5_14 : List AQInterval := [⟨2, 255, 3, 1811730, 3122195, 127906006039, 127416135035, 0⟩, ⟨2, 256, 3, 3122196, 3643063, 0, 0, 0⟩, ⟨2, 249, 2, 3643064, 6185729, 0, 0, 0⟩, ⟨2, 258, 2, 6185730, 6560000, 0, 0, 0⟩]
private def mask_g10_5_14 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440427, 71848205, 23676861, 13999373453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_14 : checkProfileCanon true 14 10 5 ivs_g10_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_14) (mask := mask_g10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_14_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_15_2 : statsWU 285 83 38 = (438633, 71335121, 23578204, 13852631429) := groupStats_285_83_38
private def ivs_g10_5_15 : List AQInterval := [⟨2, 258, 3, 1942801, 3079070, 132427586414, 131929363324, 0⟩, ⟨2, 259, 3, 3079071, 3761104, 0, 0, 0⟩, ⟨2, 254, 2, 3761105, 6560000, 0, 0, 0⟩]
private def mask_g10_5_15 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438633, 71335121, 23578204, 13852631429)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_15 : checkProfileCanon true 15 10 5 ivs_g10_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_15) (mask := mask_g10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_15_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_16_2 : statsWU 284 83 38 = (436839, 70823831, 23479547, 13706913779) := groupStats_284_83_38
private def ivs_g10_5_16 : List AQInterval := [⟨2, 260, 3, 2073872, 3589469, 52578032453, 52107993187, 0⟩, ⟨2, 262, 3, 3589470, 3869538, 0, 0, 0⟩, ⟨2, 256, 2, 3869539, 6560000, 0, 0, 0⟩]
private def mask_g10_5_16 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436839, 70823831, 23479547, 13706913779)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_16 : checkProfileCanon true 16 10 5 ivs_g10_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_16) (mask := mask_g10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_16_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_17_2 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) := groupStats_283_83_38
private def ivs_g10_5_17 : List AQInterval := [⟨2, 267, 3, 2204943, 3754863, 64017986414, 63528250390, 0⟩, ⟨2, 265, 3, 3754864, 3964024, 0, 0, 0⟩, ⟨2, 257, 2, 3964025, 6560000, 0, 0, 0⟩]
private def mask_g10_5_17 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435045, 70314335, 23380890, 13562216915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_17 : checkProfileCanon true 17 10 5 ivs_g10_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_17) (mask := mask_g10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_17_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_18_2 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) := groupStats_282_83_38
private def ivs_g10_5_18 : List AQInterval := [⟨2, 269, 3, 2336014, 3895687, 39381192936, 38897102649, 0⟩, ⟨2, 268, 3, 3895688, 4043917, 0, 0, 0⟩, ⟨2, 257, 2, 4043918, 6560000, 0, 0, 0⟩]
private def mask_g10_5_18 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433251, 69806633, 23282233, 13418537249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_18 : checkProfileCanon true 18 10 5 ivs_g10_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_18) (mask := mask_g10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_18_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_19_2 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) := groupStats_281_83_38
private def ivs_g10_5_19 : List AQInterval := [⟨2, 272, 3, 2467085, 4055331, 16417992936, 15936751521, 0⟩, ⟨2, 271, 3, 4055332, 4104176, 0, 0, 0⟩, ⟨2, 257, 2, 4104177, 6560000, 0, 0, 0⟩]
private def mask_g10_5_19 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431457, 69300725, 23183576, 13275871193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_19 : checkProfileCanon true 19 10 5 ivs_g10_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_19) (mask := mask_g10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_19_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_20_2 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) := groupStats_280_83_38
private def ivs_g10_5_20 : List AQInterval := [⟨2, 274, 3, 2598156, 4127632, 0, 0, 0⟩, ⟨2, 275, 3, 4127633, 4156579, 0, 0, 0⟩, ⟨2, 258, 2, 4156580, 6560000, 0, 0, 0⟩]
private def mask_g10_5_20 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429663, 68796611, 23084919, 13134215159)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_20 : checkProfileCanon true 20 10 5 ivs_g10_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_20) (mask := mask_g10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_20_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_21_2 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) := groupStats_279_83_38
private def ivs_g10_5_21 : List AQInterval := [⟨2, 275, 3, 2729227, 3991832, 0, 0, 0⟩, ⟨2, 262, 2, 3991833, 6317652, 165157641621, 164836075194, 0⟩, ⟨2, 261, 2, 6317653, 6560000, 0, 0, 0⟩]
private def mask_g10_5_21 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427869, 68294291, 22986262, 12993565559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_21 : checkProfileCanon true 21 10 5 ivs_g10_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_21) (mask := mask_g10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_21_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_22_0 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) := groupStats_283_90_42
private def ivs_g10_5_22 : List AQInterval := [⟨0, 279, 3, 2860298, 4358498, 34827425672, 34277496508, 0⟩, ⟨0, 280, 3, 4358499, 4536085, 0, 0, 0⟩, ⟨0, 260, 2, 4536086, 6560000, 0, 0, 0⟩]
private def mask_g10_5_22 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503573, 82213033, 29324624, 15907915317)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_22 : checkProfileCanon true 22 10 5 ivs_g10_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_22) (mask := mask_g10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_22_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_23_0 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) := groupStats_282_90_42
private def ivs_g10_5_23 : List AQInterval := [⟨0, 281, 3, 2991369, 4494605, 5579433195, 5036119242, 0⟩, ⟨0, 282, 3, 4494606, 4556685, 0, 0, 0⟩, ⟨0, 261, 2, 4556686, 6560000, 0, 0, 0⟩]
private def mask_g10_5_23 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501466, 81616752, 29198806, 15739167794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_23 : checkProfileCanon true 23 10 5 ivs_g10_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_23) (mask := mask_g10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_23_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_24_0 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) := groupStats_281_90_42
private def ivs_g10_5_24 : List AQInterval := [⟨0, 285, 3, 3122440, 4589529, 0, 0, 0⟩, ⟨0, 261, 2, 4589530, 6560000, 0, 0, 0⟩]
private def mask_g10_5_24 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499359, 81022578, 29072988, 15571610726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_24 : checkProfileCanon true 24 10 5 ivs_g10_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_24) (mask := mask_g10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_24_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_25_0 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) := groupStats_280_90_42
private def ivs_g10_5_25 : List AQInterval := [⟨0, 287, 3, 3253511, 4476091, 0, 0, 0⟩, ⟨0, 261, 2, 4476092, 6543169, 0, 0, 0⟩, ⟨0, 262, 2, 6543170, 6560000, 0, 0, 0⟩]
private def mask_g10_5_25 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497252, 80430511, 28947170, 15405239899)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_25 : checkProfileCanon true 25 10 5 ivs_g10_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_25) (mask := mask_g10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_25_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_26_0 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) := groupStats_279_90_42
private theorem hst_g10_5_26_11 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) := groupStats_258_78_38
private def ivs_g10_5_26 : List AQInterval := [⟨0, 283, 3, 3384582, 3911400, 0, 0, 0⟩, ⟨11, 245, 2, 3911401, 5538754, 79219358437, 78948932756, 0⟩, ⟨11, 246, 2, 5538755, 6243490, 0, 0, 0⟩, ⟨11, 251, 2, 6243491, 6560000, 0, 0, 0⟩]
private def mask_g10_5_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495145, 79840551, 28821352, 15240051099)
  | 11 => (351780, 52026130, 17803240, 9159940790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_26 : checkProfileCanon true 26 10 5 ivs_g10_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_26) (mask := mask_g10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_26_0.symm | inr hi => subst hi; exact hst_g10_5_26_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_27_20 : statsWU 228 64 29 = (212760, 27560070, 8810365, 4277489850) := groupStats_228_64_29
private def ivs_g10_5_27 : List AQInterval := [⟨20, 227, 2, 3515653, 5566390, 29138765261, 28962558796, 0⟩, ⟨20, 228, 2, 5566391, 6237937, 0, 0, 0⟩, ⟨20, 234, 2, 6237938, 6560000, 0, 0, 0⟩]
private def mask_g10_5_27 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212760, 27560070, 8810365, 4277489850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_27 : checkProfileCanon true 27 10 5 ivs_g10_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_27) (mask := mask_g10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_27_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_28_20 : statsWU 227 64 29 = (211680, 27313830, 8764640, 4221347130) := groupStats_227_64_29
private def ivs_g10_5_28 : List AQInterval := [⟨20, 229, 2, 3646724, 5733127, 18770765261, 18595845076, 0⟩, ⟨20, 229, 2, 5733128, 6173600, 0, 0, 0⟩, ⟨20, 237, 2, 6173601, 6560000, 0, 0, 0⟩]
private def mask_g10_5_28 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211680, 27313830, 8764640, 4221347130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_28 : checkProfileCanon true 28 10 5 ivs_g10_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_28) (mask := mask_g10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_29_20 : statsWU 226 64 29 = (210600, 27068670, 8718915, 4165695810) := groupStats_226_64_29
private def ivs_g10_5_29 : List AQInterval := [⟨20, 230, 2, 3777795, 6071059, 0, 0, 0⟩, ⟨20, 198, 1, 6071060, 6560000, 99967816320, 99882493080, 0⟩]
private def mask_g10_5_29 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (210600, 27068670, 8718915, 4165695810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_29 : checkProfileCanon true 29 10 5 ivs_g10_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_29) (mask := mask_g10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_30_20 : statsWU 225 64 29 = (209520, 26824590, 8673190, 4110533730) := groupStats_225_64_29
private def ivs_g10_5_30 : List AQInterval := [⟨20, 232, 2, 3908866, 5835866, 0, 0, 0⟩, ⟨20, 196, 1, 5835867, 6560000, 104559817755, 104474494515, 0⟩]
private def mask_g10_5_30 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (209520, 26824590, 8673190, 4110533730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_30 : checkProfileCanon true 30 10 5 ivs_g10_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_30) (mask := mask_g10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_31_14 : statsWU 243 69 31 = (261456, 36144784, 11665296, 5980703456) := groupStats_243_69_31
private theorem hst_g10_5_31_30 : statsWU 329 112 54 = (889130, 170278130, 64443720, 38412830280) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 112 54 = (181720, 14294225, 11771650, 1216858775)) (by decide +kernel : tailPlate 112 54 = (3245, 241615)) (by decide +kernel)
private def ivs_g10_5_31 : List AQInterval := [⟨30, 336, 3, 4039937, 5836943, 310269209296, 309290056436, 0⟩, ⟨14, 253, 2, 5836944, 6560000, 0, 0, 0⟩]
private def mask_g10_5_31 (i : Nat) : Bool := (i == 14) || (((i == 30)))
private def pSt_g10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261456, 36144784, 11665296, 5980703456)
  | 30 => (889130, 170278130, 64443720, 38412830280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_31 : checkProfileCanon true 31 10 5 ivs_g10_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_31) (mask := mask_g10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_14.symm | inr hi => subst hi; exact hpT_g10_5_30.symm)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_31_14.symm | inr hi => subst hi; exact hst_g10_5_31_30.symm)
    (by decide +kernel)

private theorem hst_g10_5_32_16 : statsWU 235 74 33 = (284172, 38473771, 13553505, 6181138579) := groupStats_235_74_33
private def ivs_g10_5_32 : List AQInterval := [⟨16, 241, 2, 4171008, 6560000, 47951441149, 47723628257, 0⟩]
private def mask_g10_5_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (284172, 38473771, 13553505, 6181138579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_32 : checkProfileCanon true 32 10 5 ivs_g10_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_32) (mask := mask_g10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_32_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_33_16 : statsWU 234 74 33 = (282744, 38138191, 13483652, 6102277279) := groupStats_234_74_33
private def ivs_g10_5_33 : List AQInterval := [⟨16, 240, 2, 4302079, 6560000, 28357852026, 28136788134, 0⟩]
private def mask_g10_5_33 (i : Nat) : Bool := (i == 16)
private def pSt_g10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (282744, 38138191, 13483652, 6102277279)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_33 : checkProfileCanon true 33 10 5 ivs_g10_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_33) (mask := mask_g10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_34_16 : statsWU 233 74 33 = (281316, 37804039, 13413799, 6024085711) := groupStats_233_74_33
private def ivs_g10_5_34 : List AQInterval := [⟨16, 243, 2, 4433150, 6560000, 34031441149, 33805355207, 0⟩]
private def mask_g10_5_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (281316, 37804039, 13413799, 6024085711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_34 : checkProfileCanon true 34 10 5 ivs_g10_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_34) (mask := mask_g10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g10_5_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_35_18 : statsWU 239 81 38 = (342342, 47595262, 17904224, 7801610960) := groupStats_239_81_38
private def ivs_g10_5_35 : List AQInterval := [⟨18, 254, 2, 4564221, 6560000, 83560919803, 83280514733, 0⟩]
private def mask_g10_5_35 (i : Nat) : Bool := (i == 18)
private def pSt_g10_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (342342, 47595262, 17904224, 7801610960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_35 : checkProfileCanon true 35 10 5 ivs_g10_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_35) (mask := mask_g10_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g10_5_18.symm)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g10_5_35_18.symm)
    (by decide +kernel)

private theorem hst_g10_5_36_11 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) := groupStats_248_78_38
private def ivs_g10_5_36 : List AQInterval := [⟨11, 260, 2, 4695292, 6399504, 38507338366, 38237025830, 0⟩, ⟨11, 261, 2, 6399505, 6560000, 0, 0, 0⟩]
private def mask_g10_5_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335790, 47972665, 16974620, 8132255495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_36 : checkProfileCanon true 36 10 5 ivs_g10_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_36) (mask := mask_g10_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_37_11 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) := groupStats_247_78_38
private def ivs_g10_5_37 : List AQInterval := [⟨11, 262, 2, 4826363, 6377730, 41197330391, 40923317815, 0⟩, ⟨11, 259, 2, 6377731, 6560000, 0, 0, 0⟩]
private def mask_g10_5_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 47576113, 16891758, 8033910599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_37 : checkProfileCanon true 37 10 5 ivs_g10_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_37) (mask := mask_g10_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_38_11 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) := groupStats_246_78_38
private def ivs_g10_5_38 : List AQInterval := [⟨11, 261, 2, 4957434, 6560000, 2399358437, 2144181526, 0⟩]
private def mask_g10_5_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332592, 47181160, 16808896, 7936357208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_38 : checkProfileCanon true 38 10 5 ivs_g10_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_38) (mask := mask_g10_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_39_2 : statsWU 261 83 38 = (395577, 59559305, 21210436, 10629882653) := groupStats_261_83_38
private def ivs_g10_5_39 : List AQInterval := [⟨2, 273, 2, 5088505, 6560000, 81308037166, 80995104695, 0⟩]
private def mask_g10_5_39 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395577, 59559305, 21210436, 10629882653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_39 : checkProfileCanon true 39 10 5 ivs_g10_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_39) (mask := mask_g10_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_40_2 : statsWU 260 83 38 = (393783, 59091071, 21111779, 10507673579) := groupStats_260_83_38
private def ivs_g10_5_40 : List AQInterval := [⟨2, 272, 2, 5219576, 6560000, 55679250549, 55374810702, 0⟩]
private def mask_g10_5_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393783, 59091071, 21111779, 10507673579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_40 : checkProfileCanon true 40 10 5 ivs_g10_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_40) (mask := mask_g10_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_41_2 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) := groupStats_259_83_38
private def ivs_g10_5_41 : List AQInterval := [⟨2, 273, 2, 5350647, 6560000, 58348046082, 58041501738, 0⟩]
private def mask_g10_5_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391989, 58624631, 21013122, 10386399179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_41 : checkProfileCanon true 41 10 5 ivs_g10_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_41) (mask := mask_g10_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_41_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_42_2 : statsWU 258 83 38 = (390195, 58159985, 20914465, 10266055865) := groupStats_258_83_38
private def ivs_g10_5_42 : List AQInterval := [⟨2, 273, 2, 5481718, 6560000, 35544855021, 35244688482, 0⟩]
private def mask_g10_5_42 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390195, 58159985, 20914465, 10266055865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_42 : checkProfileCanon true 42 10 5 ivs_g10_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_42) (mask := mask_g10_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_42_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_43_2 : statsWU 257 83 38 = (388401, 57697133, 20815808, 10146640049) := groupStats_257_83_38
private def ivs_g10_5_43 : List AQInterval := [⟨2, 272, 2, 5612789, 6560000, 9864868460, 9573223129, 0⟩]
private def mask_g10_5_43 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388401, 57697133, 20815808, 10146640049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_43 : checkProfileCanon true 43 10 5 ivs_g10_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_43) (mask := mask_g10_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_43_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_44_2 : statsWU 256 83 38 = (386607, 57236075, 20717151, 10028148143) := groupStats_256_83_38
private def ivs_g10_5_44 : List AQInterval := [⟨2, 273, 2, 5743860, 6560000, 0, 0, 0⟩]
private def mask_g10_5_44 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386607, 57236075, 20717151, 10028148143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_44 : checkProfileCanon true 44 10 5 ivs_g10_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_44) (mask := mask_g10_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_44_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_45_2 : statsWU 255 83 38 = (384813, 56776811, 20618494, 9910576559) := groupStats_255_83_38
private def ivs_g10_5_45 : List AQInterval := [⟨2, 275, 2, 5874931, 6560000, 0, 0, 0⟩]
private def mask_g10_5_45 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384813, 56776811, 20618494, 9910576559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_45 : checkProfileCanon true 45 10 5 ivs_g10_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_45) (mask := mask_g10_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_45_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_46_2 : statsWU 254 83 38 = (383019, 56319341, 20519837, 9793921709) := groupStats_254_83_38
private def ivs_g10_5_46 : List AQInterval := [⟨2, 277, 2, 6006002, 6560000, 0, 0, 0⟩]
private def mask_g10_5_46 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383019, 56319341, 20519837, 9793921709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_46 : checkProfileCanon true 46 10 5 ivs_g10_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_46) (mask := mask_g10_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_46_2.symm)
    (by decide +kernel)

theorem groupHi_10_5_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g10_5_5, hpr_g10_5_5⟩
  | 6 => exact ⟨ivs_g10_5_6, hpr_g10_5_6⟩
  | 7 => exact ⟨ivs_g10_5_7, hpr_g10_5_7⟩
  | 8 => exact ⟨ivs_g10_5_8, hpr_g10_5_8⟩
  | 9 => exact ⟨ivs_g10_5_9, hpr_g10_5_9⟩
  | 10 => exact ⟨ivs_g10_5_10, hpr_g10_5_10⟩
  | 11 => exact ⟨ivs_g10_5_11, hpr_g10_5_11⟩
  | 12 => exact ⟨ivs_g10_5_12, hpr_g10_5_12⟩
  | 13 => exact ⟨ivs_g10_5_13, hpr_g10_5_13⟩
  | 14 => exact ⟨ivs_g10_5_14, hpr_g10_5_14⟩
  | 15 => exact ⟨ivs_g10_5_15, hpr_g10_5_15⟩
  | 16 => exact ⟨ivs_g10_5_16, hpr_g10_5_16⟩
  | 17 => exact ⟨ivs_g10_5_17, hpr_g10_5_17⟩
  | 18 => exact ⟨ivs_g10_5_18, hpr_g10_5_18⟩
  | 19 => exact ⟨ivs_g10_5_19, hpr_g10_5_19⟩
  | 20 => exact ⟨ivs_g10_5_20, hpr_g10_5_20⟩
  | 21 => exact ⟨ivs_g10_5_21, hpr_g10_5_21⟩
  | 22 => exact ⟨ivs_g10_5_22, hpr_g10_5_22⟩
  | 23 => exact ⟨ivs_g10_5_23, hpr_g10_5_23⟩
  | 24 => exact ⟨ivs_g10_5_24, hpr_g10_5_24⟩
  | 25 => exact ⟨ivs_g10_5_25, hpr_g10_5_25⟩
  | 26 => exact ⟨ivs_g10_5_26, hpr_g10_5_26⟩
  | 27 => exact ⟨ivs_g10_5_27, hpr_g10_5_27⟩
  | 28 => exact ⟨ivs_g10_5_28, hpr_g10_5_28⟩
  | 29 => exact ⟨ivs_g10_5_29, hpr_g10_5_29⟩
  | 30 => exact ⟨ivs_g10_5_30, hpr_g10_5_30⟩
  | 31 => exact ⟨ivs_g10_5_31, hpr_g10_5_31⟩
  | 32 => exact ⟨ivs_g10_5_32, hpr_g10_5_32⟩
  | 33 => exact ⟨ivs_g10_5_33, hpr_g10_5_33⟩
  | 34 => exact ⟨ivs_g10_5_34, hpr_g10_5_34⟩
  | 35 => exact ⟨ivs_g10_5_35, hpr_g10_5_35⟩
  | 36 => exact ⟨ivs_g10_5_36, hpr_g10_5_36⟩
  | 37 => exact ⟨ivs_g10_5_37, hpr_g10_5_37⟩
  | 38 => exact ⟨ivs_g10_5_38, hpr_g10_5_38⟩
  | 39 => exact ⟨ivs_g10_5_39, hpr_g10_5_39⟩
  | 40 => exact ⟨ivs_g10_5_40, hpr_g10_5_40⟩
  | 41 => exact ⟨ivs_g10_5_41, hpr_g10_5_41⟩
  | 42 => exact ⟨ivs_g10_5_42, hpr_g10_5_42⟩
  | 43 => exact ⟨ivs_g10_5_43, hpr_g10_5_43⟩
  | 44 => exact ⟨ivs_g10_5_44, hpr_g10_5_44⟩
  | 45 => exact ⟨ivs_g10_5_45, hpr_g10_5_45⟩
  | 46 => exact ⟨ivs_g10_5_46, hpr_g10_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
