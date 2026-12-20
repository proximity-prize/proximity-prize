import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g6_3_0 := baseRank_94_44
private abbrev pT_g6_3_0 := tailRank_94_44
private theorem hpT_g6_3_0 : buildWUTables 94 44 = (pB_g6_3_0, pT_g6_3_0) := rank_eq_94_44
private abbrev pB_g6_3_1 := baseRank_65_28
private abbrev pT_g6_3_1 := tailRank_65_28
private theorem hpT_g6_3_1 : buildWUTables 65 28 = (pB_g6_3_1, pT_g6_3_1) := rank_eq_65_28
private abbrev pB_g6_3_2 := baseRank_87_40
private abbrev pT_g6_3_2 := tailRank_87_40
private theorem hpT_g6_3_2 : buildWUTables 87 40 = (pB_g6_3_2, pT_g6_3_2) := rank_eq_87_40
private abbrev pB_g6_3_11 := baseRank_82_40
private abbrev pT_g6_3_11 := tailRank_82_40
private theorem hpT_g6_3_11 : buildWUTables 82 40 = (pB_g6_3_11, pT_g6_3_11) := rank_eq_82_40
private abbrev pB_g6_3_18 := baseRank_85_40
private abbrev pT_g6_3_18 := tailRank_85_40
private theorem hpT_g6_3_18 : buildWUTables 85 40 = (pB_g6_3_18, pT_g6_3_18) := rank_eq_85_40
private abbrev pB_g6_3_31 := baseRank_94_45
private abbrev pT_g6_3_31 := tailRank_94_45
private theorem hpT_g6_3_31 : buildWUTables 94 45 = (pB_g6_3_31, pT_g6_3_31) := rank_eq_94_45
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 31 => (pB_g6_3_31, pT_g6_3_31)
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 1 => (pB_g6_3_1, pT_g6_3_1)
  | 2 => (pB_g6_3_2, pT_g6_3_2)
  | 11 => (pB_g6_3_11, pT_g6_3_11)
  | 18 => (pB_g6_3_18, pT_g6_3_18)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_2 : statsWU 297 87 40 = (500856, 84944128, 28229484, 17192593304) := groupStats_297_87_40
private def ivs_g6_3_3 : List AQInterval := [⟨2, 249, 7, 383241, 1215135, 0, 0, 0⟩, ⟨2, 250, 7, 1215136, 1234108, 0, 0, 0⟩, ⟨2, 227, 3, 1234109, 2475078, 428715753174, 428246975574, 0⟩, ⟨2, 229, 3, 2475079, 3593125, 0, 0, 0⟩, ⟨2, 272, 3, 3593126, 6560000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (500856, 84944128, 28229484, 17192593304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon true 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_3_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_2 : statsWU 296 87 40 = (498888, 84359632, 28115996, 17018997992) := groupStats_296_87_40
private def ivs_g6_3_4 : List AQInterval := [⟨2, 250, 7, 514312, 1137750, 0, 0, 0⟩, ⟨2, 261, 6, 1137751, 1951784, 0, 0, 0⟩, ⟨2, 224, 2, 1951785, 6560000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (498888, 84359632, 28115996, 17018997992)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon true 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_4_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_2 : statsWU 295 87 40 = (496920, 83777104, 28002508, 16846569704) := groupStats_295_87_40
private def ivs_g6_3_5 : List AQInterval := [⟨2, 252, 7, 645383, 870872, 0, 0, 0⟩, ⟨2, 252, 6, 870873, 1522954, 117043992453, 116073675225, 0⟩, ⟨2, 252, 6, 1522955, 1673475, 0, 0, 0⟩, ⟨2, 229, 2, 1673476, 4268123, 620341663977, 619972501617, 0⟩, ⟨2, 226, 2, 4268124, 6560000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (496920, 83777104, 28002508, 16846569704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon true 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_5_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_2 : statsWU 294 87 40 = (494952, 83196544, 27889020, 16675304504) := groupStats_294_87_40
private def ivs_g6_3_6 : List AQInterval := [⟨2, 255, 6, 776454, 1482102, 120410353392, 119424111303, 0⟩, ⟨2, 254, 6, 1482103, 1694702, 0, 0, 0⟩, ⟨2, 263, 5, 1694703, 2586543, 0, 0, 0⟩, ⟨2, 277, 3, 2586544, 6560000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (494952, 83196544, 27889020, 16675304504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon true 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_2 : statsWU 293 87 40 = (492984, 82617952, 27775532, 16505198456) := groupStats_293_87_40
private def ivs_g6_3_7 : List AQInterval := [⟨2, 261, 6, 907525, 1671404, 76327153392, 75346380375, 0⟩, ⟨2, 260, 6, 1671405, 1819228, 0, 0, 0⟩, ⟨2, 252, 4, 1819229, 2803628, 174718563840, 174126732120, 0⟩, ⟨2, 252, 4, 2803629, 2975020, 0, 0, 0⟩, ⟨2, 279, 3, 2975021, 6560000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (492984, 82617952, 27775532, 16505198456)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon true 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_2 : statsWU 292 87 40 = (491016, 82041328, 27662044, 16336247624) := groupStats_292_87_40
private def ivs_g6_3_8 : List AQInterval := [⟨2, 263, 6, 1038596, 1199905, 77571927573, 76580749980, 0⟩, ⟨2, 266, 6, 1199906, 1914390, 0, 0, 0⟩, ⟨2, 257, 4, 1914391, 3032569, 145998554865, 145406723145, 0⟩, ⟨2, 257, 4, 3032570, 3179308, 0, 0, 0⟩, ⟨2, 280, 3, 3179309, 6560000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491016, 82041328, 27662044, 16336247624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon true 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_8_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_2 : statsWU 291 87 40 = (489048, 81466672, 27548556, 16168448072) := groupStats_291_87_40
private def ivs_g6_3_9 : List AQInterval := [⟨2, 265, 6, 1169667, 1781670, 0, 0, 0⟩, ⟨2, 270, 5, 1781671, 2739804, 0, 0, 0⟩, ⟨2, 271, 5, 2739805, 2772845, 0, 0, 0⟩, ⟨2, 231, 2, 2772846, 6560000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489048, 81466672, 27548556, 16168448072)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon true 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_9_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_0 : statsWU 295 94 44 = (571455, 97276635, 34766235, 19621311345) := groupStats_295_94_44
private def ivs_g6_3_10 : List AQInterval := [⟨0, 271, 6, 1300738, 1470517, 61942858912, 60846961850, 0⟩, ⟨0, 273, 6, 1470518, 2054555, 0, 0, 0⟩, ⟨0, 277, 5, 2054556, 2908664, 0, 0, 0⟩, ⟨0, 235, 2, 2908665, 6560000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571455, 97276635, 34766235, 19621311345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon true 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_10_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_0 : statsWU 294 94 44 = (569160, 96599610, 34623060, 19421588970) := groupStats_294_94_44
private def ivs_g6_3_11 : List AQInterval := [⟨0, 276, 6, 1431809, 2049442, 0, 0, 0⟩, ⟨0, 279, 6, 2049443, 2117032, 0, 0, 0⟩, ⟨0, 283, 5, 2117033, 3080596, 0, 0, 0⟩, ⟨0, 284, 5, 3080597, 3113103, 0, 0, 0⟩, ⟨0, 236, 2, 3113104, 6560000, 0, 0, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (569160, 96599610, 34623060, 19421588970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon true 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_11_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_11 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private def ivs_g6_3_12 : List AQInterval := [⟨11, 254, 5, 1562880, 1753571, 38198301219, 37516302462, 0⟩, ⟨11, 257, 5, 1753572, 2496271, 0, 0, 0⟩, ⟨11, 240, 3, 2496272, 3891897, 117699089200, 117314138150, 0⟩, ⟨11, 240, 3, 3891898, 4242489, 0, 0, 0⟩, ⟨11, 278, 3, 4242490, 6560000, 0, 0, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 11)
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon true 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_2 : statsWU 287 87 40 = (481176, 79187728, 27094604, 15508683944) := groupStats_287_87_40
private def ivs_g6_3_13 : List AQInterval := [⟨2, 269, 5, 1693951, 2374866, 85588432041, 84796533759, 0⟩, ⟨2, 271, 5, 2374867, 2624805, 0, 0, 0⟩, ⟨2, 272, 4, 2624806, 3712633, 0, 0, 0⟩, ⟨2, 288, 3, 3712634, 6560000, 0, 0, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481176, 79187728, 27094604, 15508683944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon true 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_13_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_2 : statsWU 286 87 40 = (479208, 78622912, 26981116, 15346581752) := groupStats_286_87_40
private def ivs_g6_3_14 : List AQInterval := [⟨2, 277, 5, 1825022, 2620230, 53725999151, 52924996468, 0⟩, ⟨2, 276, 5, 2620231, 2737989, 0, 0, 0⟩, ⟨2, 279, 4, 2737990, 3984652, 0, 0, 0⟩, ⟨2, 290, 3, 3984653, 6560000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479208, 78622912, 26981116, 15346581752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon true 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_14_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_2 : statsWU 285 87 40 = (477240, 78060064, 26867628, 15185607224) := groupStats_285_87_40
private def ivs_g6_3_15 : List AQInterval := [⟨2, 279, 5, 1956093, 2760372, 0, 0, 0⟩, ⟨2, 281, 5, 2760373, 2815306, 0, 0, 0⟩, ⟨2, 283, 4, 2815307, 4111736, 5448101103, 4852362903, 0⟩, ⟨2, 291, 3, 4111737, 6560000, 0, 0, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477240, 78060064, 26867628, 15185607224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon true 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_15_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_2 : statsWU 284 87 40 = (475272, 77499184, 26754140, 15025756424) := groupStats_284_87_40
private def ivs_g6_3_16 : List AQInterval := [⟨2, 279, 5, 2087164, 2400014, 0, 0, 0⟩, ⟨2, 266, 4, 2400015, 3151078, 128497710046, 127890256376, 0⟩, ⟨2, 267, 3, 3151079, 4756238, 177170106054, 176713829190, 0⟩, ⟨2, 220, 1, 4756239, 6560000, 0, 0, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475272, 77499184, 26754140, 15025756424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon true 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_16_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_0 : statsWU 288 94 44 = (555390, 92585655, 33764010, 18251480925) := groupStats_288_94_44
private def ivs_g6_3_17 : List AQInterval := [⟨0, 291, 5, 2218235, 2953378, 45325684521, 44400815853, 0⟩, ⟨0, 291, 5, 2953379, 3090523, 0, 0, 0⟩, ⟨0, 293, 4, 3090524, 4425072, 0, 0, 0⟩, ⟨0, 295, 3, 4425073, 6560000, 0, 0, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555390, 92585655, 33764010, 18251480925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon true 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_17_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_0 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) := groupStats_287_94_44
private def ivs_g6_3_18 : List AQInterval := [⟨0, 297, 5, 2349306, 3139009, 0, 0, 0⟩, ⟨0, 294, 4, 3139010, 4436011, 0, 0, 0⟩, ⟨0, 296, 4, 4436012, 4515579, 0, 0, 0⟩, ⟨0, 296, 3, 4515580, 6560000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553095, 91924695, 33620835, 18061124445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon true 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_18_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_0 : statsWU 286 94 44 = (550800, 91266030, 33477660, 17872087590) := groupStats_286_94_44
private theorem hst_g6_3_19_11 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := groupStats_265_82_40
private def ivs_g6_3_19 : List AQInterval := [⟨0, 296, 5, 2480377, 2611304, 0, 0, 0⟩, ⟨11, 265, 4, 2611305, 3489705, 32480676740, 31948894843, 0⟩, ⟨11, 265, 4, 3489706, 3627578, 0, 0, 0⟩, ⟨11, 239, 2, 3627579, 5994692, 182811382680, 182530018458, 0⟩, ⟨11, 237, 2, 5994693, 6560000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550800, 91266030, 33477660, 17872087590)
  | 11 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon true 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_19_0.symm | inr hi => subst hi; exact hst_g6_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_18 : statsWU 254 85 40 = (400775, 59116670, 22012490, 10291298480) := groupStats_254_85_40
private def ivs_g6_3_20 : List AQInterval := [⟨18, 261, 4, 2611448, 3607665, 59278639620, 58731214335, 0⟩, ⟨18, 261, 4, 3607666, 3812212, 0, 0, 0⟩, ⟨18, 234, 2, 3812213, 6447277, 267320979117, 267041323980, 0⟩, ⟨18, 231, 2, 6447278, 6560000, 0, 0, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 18)
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (400775, 59116670, 22012490, 10291298480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon true 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_18.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_20_18.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_11 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g6_3_21 : List AQInterval := [⟨11, 270, 4, 2742519, 3614675, 16030668757, 15498982934, 0⟩, ⟨11, 272, 4, 3614676, 3785892, 0, 0, 0⟩, ⟨11, 268, 3, 3785893, 5574050, 0, 0, 0⟩, ⟨11, 289, 3, 5574051, 6560000, 0, 0, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 11)
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon true 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_11 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g6_3_22 : List AQInterval := [⟨11, 274, 4, 2873590, 3771796, 0, 0, 0⟩, ⟨11, 275, 4, 3771797, 3807948, 0, 0, 0⟩, ⟨11, 269, 3, 3807949, 5594407, 0, 0, 0⟩, ⟨11, 271, 3, 5594408, 5701102, 0, 0, 0⟩, ⟨11, 289, 3, 5701103, 6558523, 0, 0, 0⟩, ⟨11, 290, 3, 6558524, 6560000, 0, 0, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 11)
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon true 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_2 : statsWU 277 87 40 = (461496, 73628128, 25959724, 13937934584) := groupStats_277_87_40
private def ivs_g6_3_23 : List AQInterval := [⟨2, 288, 4, 3004661, 3795589, 60305621225, 59671365688, 0⟩, ⟨2, 287, 4, 3795590, 3957641, 0, 0, 0⟩, ⟨2, 285, 3, 3957642, 5660497, 98654865778, 98192340134, 0⟩, ⟨2, 283, 3, 5660498, 5755938, 0, 0, 0⟩, ⟨2, 299, 3, 5755939, 6560000, 0, 0, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461496, 73628128, 25959724, 13937934584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon true 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_23_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_2 : statsWU 276 87 40 = (459528, 73082992, 25846236, 13786931912) := groupStats_276_87_40
private def ivs_g6_3_24 : List AQInterval := [⟨2, 290, 4, 3135732, 4008598, 0, 0, 0⟩, ⟨2, 292, 4, 4008599, 4084898, 0, 0, 0⟩, ⟨2, 288, 3, 4084899, 5840573, 73464465778, 73005065318, 0⟩, ⟨2, 287, 3, 5840574, 5944377, 0, 0, 0⟩, ⟨2, 300, 3, 5944378, 6560000, 0, 0, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459528, 73082992, 25846236, 13786931912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon true 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_24_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_2 : statsWU 275 87 40 = (457560, 72539824, 25732748, 13637017544) := groupStats_275_87_40
private def ivs_g6_3_25 : List AQInterval := [⟨2, 296, 4, 3266803, 4126198, 0, 0, 0⟩, ⟨2, 288, 3, 4126199, 5806659, 73445265778, 72985867700, 0⟩, ⟨2, 289, 3, 5806660, 6018853, 0, 0, 0⟩, ⟨2, 300, 3, 6018854, 6560000, 0, 0, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457560, 72539824, 25732748, 13637017544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon true 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_25_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_0 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) := groupStats_279_94_44
private def ivs_g6_3_26 : List AQInterval := [⟨0, 305, 4, 3397874, 4537014, 0, 0, 0⟩, ⟨0, 306, 4, 4537015, 4571302, 0, 0, 0⟩, ⟨0, 301, 3, 4571303, 6560000, 0, 0, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534735, 86719635, 32475435, 16585393545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon true 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_0 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) := groupStats_278_94_44
private def ivs_g6_3_27 : List AQInterval := [⟨0, 310, 4, 3528945, 4625554, 0, 0, 0⟩, ⟨0, 302, 3, 4625555, 6560000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532440, 86079330, 32332260, 16406748450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon true 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_0 : statsWU 277 94 44 = (530145, 85441320, 32189085, 16229381670) := groupStats_277_94_44
private def ivs_g6_3_28 : List AQInterval := [⟨0, 310, 4, 3660016, 4471044, 0, 0, 0⟩, ⟨0, 300, 3, 4471045, 6295823, 79147471120, 78610086362, 0⟩, ⟨0, 300, 3, 6295824, 6451381, 0, 0, 0⟩, ⟨0, 303, 3, 6451382, 6560000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530145, 85441320, 32189085, 16229381670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon true 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_0 : statsWU 276 94 44 = (527850, 84805605, 32045910, 16053288615) := groupStats_276_94_44
private def ivs_g6_3_29 : List AQInterval := [⟨0, 309, 4, 3791087, 3987912, 0, 0, 0⟩, ⟨0, 284, 3, 3987913, 5181840, 176872301772, 176334961875, 0⟩, ⟨0, 285, 3, 5181841, 5570179, 0, 0, 0⟩, ⟨0, 303, 3, 5570180, 6560000, 0, 0, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527850, 84805605, 32045910, 16053288615)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon true 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_1 : statsWU 180 65 28 = (163647, 17282666, 6797020, 2141430644) := groupStats_180_65_28
private theorem hst_g6_3_30_31 : statsWU 259 94 45 = (489900, 74512525, 29709905, 13279095425) := groupStats_259_94_45
private def ivs_g6_3_30 : List AQInterval := [⟨31, 277, 3, 3922158, 5947454, 183809932667, 183283997389, 0⟩, ⟨1, 218, 2, 5947455, 6560000, 0, 0, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 1) || (((i == 31)))
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | 31 => (489900, 74512525, 29709905, 13279095425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon true 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => subst hi; exact hpT_g6_3_31.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_30_1.symm | inr hi => subst hi; exact hst_g6_3_30_31.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_1 : statsWU 179 65 28 = (162545, 17084306, 6749837, 2105725844) := groupStats_179_65_28
private def ivs_g6_3_31 : List AQInterval := [⟨1, 198, 2, 4053229, 5136610, 49439690778, 49310795994, 0⟩, ⟨1, 198, 2, 5136611, 5530527, 0, 0, 0⟩, ⟨1, 214, 2, 5530528, 6560000, 0, 0, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162545, 17084306, 6749837, 2105725844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon true 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_1 : statsWU 178 65 28 = (161443, 16887048, 6702654, 2070416662) := groupStats_178_65_28
private def ivs_g6_3_32 : List AQInterval := [⟨1, 202, 2, 4184300, 5433927, 42649285711, 42519221762, 0⟩, ⟨1, 202, 2, 5433928, 5802095, 0, 0, 0⟩, ⟨1, 214, 2, 5802096, 6560000, 0, 0, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161443, 16887048, 6702654, 2070416662)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon true 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_33_2 : statsWU 267 87 40 = (441816, 68265328, 24824844, 12476409224) := groupStats_267_87_40
private def ivs_g6_3_33 : List AQInterval := [⟨2, 288, 3, 4315371, 5453016, 72389265778, 71929998710, 0⟩, ⟨2, 289, 3, 5453017, 5709532, 0, 0, 0⟩, ⟨2, 306, 3, 5709533, 6557613, 0, 0, 0⟩, ⟨2, 307, 3, 6557614, 6560000, 0, 0, 0⟩]
private def mask_g6_3_33 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441816, 68265328, 24824844, 12476409224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_33 : checkProfileCanon true 33 6 3 ivs_g6_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_33) (mask := mask_g6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_33_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_34_2 : statsWU 266 87 40 = (439848, 67739872, 24711356, 12336112472) := groupStats_266_87_40
private def ivs_g6_3_34 : List AQInterval := [⟨2, 293, 3, 4446442, 5582424, 88968432453, 88493878503, 0⟩, ⟨2, 293, 3, 5582425, 5880883, 0, 0, 0⟩, ⟨2, 307, 3, 5880884, 6556946, 0, 0, 0⟩, ⟨2, 308, 3, 6556947, 6560000, 0, 0, 0⟩]
private def mask_g6_3_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439848, 67739872, 24711356, 12336112472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_34 : checkProfileCanon true 34 6 3 ivs_g6_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_34) (mask := mask_g6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_35_2 : statsWU 265 87 40 = (437880, 67216384, 24597868, 12196864664) := groupStats_265_87_40
private def ivs_g6_3_35 : List AQInterval := [⟨2, 298, 3, 4577513, 5833271, 70331619214, 69854121509, 0⟩, ⟨2, 297, 3, 5833272, 6042056, 0, 0, 0⟩, ⟨2, 309, 3, 6042057, 6560000, 0, 0, 0⟩]
private def mask_g6_3_35 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437880, 67216384, 24597868, 12196864664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_35 : checkProfileCanon true 35 6 3 ivs_g6_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_35) (mask := mask_g6_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_36_2 : statsWU 264 87 40 = (435912, 66694864, 24484380, 12058661864) := groupStats_264_87_40
private def ivs_g6_3_36 : List AQInterval := [⟨2, 299, 3, 4708584, 6088769, 0, 0, 0⟩, ⟨2, 300, 3, 6088770, 6136964, 0, 0, 0⟩, ⟨2, 310, 3, 6136965, 6560000, 0, 0, 0⟩]
private def mask_g6_3_36 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435912, 66694864, 24484380, 12058661864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_36 : checkProfileCanon true 36 6 3 ivs_g6_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_36) (mask := mask_g6_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_36_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_37_2 : statsWU 263 87 40 = (433944, 66175312, 24370892, 11921500136) := groupStats_263_87_40
private def ivs_g6_3_37 : List AQInterval := [⟨2, 303, 3, 4839655, 6218669, 0, 0, 0⟩, ⟨2, 304, 3, 6218670, 6264186, 0, 0, 0⟩, ⟨2, 312, 3, 6264187, 6560000, 0, 0, 0⟩]
private def mask_g6_3_37 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433944, 66175312, 24370892, 11921500136)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_37 : checkProfileCanon true 37 6 3 ivs_g6_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_37) (mask := mask_g6_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_37_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_38_2 : statsWU 262 87 40 = (431976, 65657728, 24257404, 11785375544) := groupStats_262_87_40
private def ivs_g6_3_38 : List AQInterval := [⟨2, 307, 3, 4970726, 6326079, 0, 0, 0⟩, ⟨2, 314, 3, 6326080, 6560000, 0, 0, 0⟩]
private def mask_g6_3_38 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431976, 65657728, 24257404, 11785375544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_38 : checkProfileCanon true 38 6 3 ivs_g6_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_38) (mask := mask_g6_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_38_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_39_2 : statsWU 261 87 40 = (430008, 65142112, 24143916, 11650284152) := groupStats_261_87_40
private def ivs_g6_3_39 : List AQInterval := [⟨2, 310, 3, 5101797, 6350374, 0, 0, 0⟩, ⟨2, 268, 2, 6350375, 6560000, 70194522312, 69916771584, 0⟩]
private def mask_g6_3_39 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430008, 65142112, 24143916, 11650284152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_39 : checkProfileCanon true 39 6 3 ivs_g6_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_39) (mask := mask_g6_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_39_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_40_2 : statsWU 260 87 40 = (428040, 64628464, 24030428, 11516222024) := groupStats_260_87_40
private def ivs_g6_3_40 : List AQInterval := [⟨2, 310, 3, 5232868, 6175130, 0, 0, 0⟩, ⟨2, 266, 2, 6175131, 6560000, 89087322312, 88807227696, 0⟩]
private def mask_g6_3_40 (i : Nat) : Bool := (i == 2)
private def pSt_g6_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428040, 64628464, 24030428, 11516222024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_40 : checkProfileCanon true 40 6 3 ivs_g6_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_40) (mask := mask_g6_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_40_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_41_0 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) := groupStats_264_94_44
private def ivs_g6_3_41 : List AQInterval := [⟨0, 314, 3, 5363939, 6560000, 3131433195, 2588422947, 0⟩]
private def mask_g6_3_41 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500310, 77356035, 30327810, 14037851745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_41 : checkProfileCanon true 41 6 3 ivs_g6_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_41) (mask := mask_g6_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_41_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_42_0 : statsWU 263 94 44 = (498015, 76750155, 30184635, 13877899425) := groupStats_263_94_44
private def ivs_g6_3_42 : List AQInterval := [⟨0, 315, 3, 5495010, 6557269, 0, 0, 0⟩, ⟨0, 316, 3, 6557270, 6560000, 0, 0, 0⟩]
private def mask_g6_3_42 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498015, 76750155, 30184635, 13877899425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_42 : checkProfileCanon true 42 6 3 ivs_g6_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_42) (mask := mask_g6_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_42_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_43_0 : statsWU 262 94 44 = (495720, 76146570, 30041460, 13719156570) := groupStats_262_94_44
private def ivs_g6_3_43 : List AQInterval := [⟨0, 318, 3, 5626081, 6558191, 0, 0, 0⟩, ⟨0, 319, 3, 6558192, 6560000, 0, 0, 0⟩]
private def mask_g6_3_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495720, 76146570, 30041460, 13719156570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_43 : checkProfileCanon true 43 6 3 ivs_g6_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_43) (mask := mask_g6_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_44_0 : statsWU 261 94 44 = (493425, 75545280, 29898285, 13561618590) := groupStats_261_94_44
private def ivs_g6_3_44 : List AQInterval := [⟨0, 318, 3, 5757152, 6230588, 0, 0, 0⟩, ⟨0, 270, 2, 6230589, 6560000, 130636014624, 130308013224, 0⟩]
private def mask_g6_3_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493425, 75545280, 29898285, 13561618590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_44 : checkProfileCanon true 44 6 3 ivs_g6_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_44) (mask := mask_g6_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_45_0 : statsWU 260 94 44 = (491130, 74946285, 29755110, 13405280895) := groupStats_260_94_44
private def ivs_g6_3_45 : List AQInterval := [⟨0, 270, 2, 5888223, 6560000, 196203993888, 195859625766, 0⟩]
private def mask_g6_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491130, 74946285, 29755110, 13405280895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_45 : checkProfileCanon true 45 6 3 ivs_g6_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_45) (mask := mask_g6_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_46_0 : statsWU 259 94 44 = (488835, 74349585, 29611935, 13250138895) := groupStats_259_94_44
private def ivs_g6_3_46 : List AQInterval := [⟨0, 270, 2, 6019294, 6560000, 163442404256, 163106216716, 0⟩]
private def mask_g6_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (488835, 74349585, 29611935, 13250138895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_46 : checkProfileCanon true 46 6 3 ivs_g6_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_46) (mask := mask_g6_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_46_0.symm)
    (by decide +kernel)

theorem groupHi_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, hpr_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, hpr_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, hpr_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, hpr_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, hpr_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, hpr_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, hpr_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, hpr_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, hpr_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, hpr_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, hpr_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, hpr_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, hpr_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, hpr_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, hpr_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, hpr_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, hpr_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, hpr_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, hpr_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, hpr_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, hpr_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, hpr_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, hpr_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, hpr_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, hpr_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, hpr_g6_3_28⟩
  | 29 => exact ⟨ivs_g6_3_29, hpr_g6_3_29⟩
  | 30 => exact ⟨ivs_g6_3_30, hpr_g6_3_30⟩
  | 31 => exact ⟨ivs_g6_3_31, hpr_g6_3_31⟩
  | 32 => exact ⟨ivs_g6_3_32, hpr_g6_3_32⟩
  | 33 => exact ⟨ivs_g6_3_33, hpr_g6_3_33⟩
  | 34 => exact ⟨ivs_g6_3_34, hpr_g6_3_34⟩
  | 35 => exact ⟨ivs_g6_3_35, hpr_g6_3_35⟩
  | 36 => exact ⟨ivs_g6_3_36, hpr_g6_3_36⟩
  | 37 => exact ⟨ivs_g6_3_37, hpr_g6_3_37⟩
  | 38 => exact ⟨ivs_g6_3_38, hpr_g6_3_38⟩
  | 39 => exact ⟨ivs_g6_3_39, hpr_g6_3_39⟩
  | 40 => exact ⟨ivs_g6_3_40, hpr_g6_3_40⟩
  | 41 => exact ⟨ivs_g6_3_41, hpr_g6_3_41⟩
  | 42 => exact ⟨ivs_g6_3_42, hpr_g6_3_42⟩
  | 43 => exact ⟨ivs_g6_3_43, hpr_g6_3_43⟩
  | 44 => exact ⟨ivs_g6_3_44, hpr_g6_3_44⟩
  | 45 => exact ⟨ivs_g6_3_45, hpr_g6_3_45⟩
  | 46 => exact ⟨ivs_g6_3_46, hpr_g6_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
