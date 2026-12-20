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
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 1 => (pB_g6_3_1, pT_g6_3_1)
  | 2 => (pB_g6_3_2, pT_g6_3_2)
  | 11 => (pB_g6_3_11, pT_g6_3_11)
  | 18 => (pB_g6_3_18, pT_g6_3_18)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_2 : statsWU 297 87 40 = (500856, 84944128, 28229484, 17192593304) := groupStats_297_87_40
private def ivs_g6_3_3 : List AQInterval := [⟨2, 250, 7, 383160, 1235642, 755797413, 0, 0⟩, ⟨2, 229, 3, 1235643, 2580266, 453676660175, 452861032933, 0⟩, ⟨2, 272, 3, 2580267, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_4 : List AQInterval := [⟨2, 250, 7, 514231, 1144100, 0, 0, 0⟩, ⟨2, 261, 6, 1144101, 1952976, 0, 0, 0⟩, ⟨2, 224, 2, 1952977, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_5 : List AQInterval := [⟨2, 252, 7, 645302, 877294, 0, 0, 0⟩, ⟨2, 252, 6, 877295, 1611181, 64020506733, 62252467882, 0⟩, ⟨2, 226, 2, 1611182, 4108714, 586877388910, 586309357149, 0⟩, ⟨2, 332, 4, 4108715, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_6 : List AQInterval := [⟨2, 254, 6, 776373, 1524431, 107035085286, 104339786498, 0⟩, ⟨2, 263, 5, 1524432, 2518465, 72899307860, 71524678117, 0⟩, ⟨2, 277, 3, 2518466, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_7 : List AQInterval := [⟨2, 260, 6, 907444, 1725542, 55103678983, 53244396225, 0⟩, ⟨2, 252, 4, 1725543, 2773503, 198114581427, 196841010149, 0⟩, ⟨2, 279, 3, 2773504, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_8 : List AQInterval := [⟨2, 266, 6, 1038515, 1871484, 19678071664, 18294514820, 0⟩, ⟨2, 257, 4, 1871485, 2975800, 188628284166, 187385069772, 0⟩, ⟨2, 280, 3, 2975801, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_9 : List AQInterval := [⟨2, 266, 6, 1169586, 1802621, 0, 0, 0⟩, ⟨2, 271, 5, 1802622, 2774360, 0, 0, 0⟩, ⟨2, 231, 2, 2774361, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_10 : List AQInterval := [⟨0, 273, 6, 1300657, 1913834, 59349791058, 57021718875, 0⟩, ⟨0, 277, 5, 1913835, 2855618, 61232069196, 59600133405, 0⟩, ⟨0, 235, 2, 2855619, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_11 : List AQInterval := [⟨0, 279, 6, 1431728, 2110866, 4790764273, 3158712473, 0⟩, ⟨0, 284, 5, 2110867, 3097709, 18431016647, 17088068167, 0⟩, ⟨0, 236, 2, 3097710, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_12 : List AQInterval := [⟨11, 257, 5, 1562799, 2440682, 15098157292, 14108044256, 0⟩, ⟨11, 240, 3, 2440683, 3845875, 129826038268, 128915108855, 0⟩, ⟨11, 278, 3, 3845876, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_13 : List AQInterval := [⟨2, 271, 5, 1693870, 2433593, 87355384104, 85486663361, 0⟩, ⟨2, 272, 4, 2433594, 3629228, 70302127802, 69009710300, 0⟩, ⟨2, 288, 3, 3629229, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_14 : List AQInterval := [⟨2, 276, 5, 1824941, 2651510, 38252294064, 36629832619, 0⟩, ⟨2, 279, 4, 2651511, 3930648, 41168666947, 40008208203, 0⟩, ⟨2, 290, 3, 3930649, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_15 : List AQInterval := [⟨2, 281, 5, 1956012, 2798059, 8028033282, 6861043763, 0⟩, ⟨2, 283, 4, 2798060, 4090932, 19968650236, 18843663822, 0⟩, ⟨2, 291, 3, 4090933, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_16 : List AQInterval := [⟨2, 279, 5, 2087083, 2454280, 0, 0, 0⟩, ⟨2, 270, 4, 2454281, 3394379, 96286897193, 94980552515, 0⟩, ⟨2, 219, 1, 3394380, 6560000, 601059070429, 600862082777, 0⟩]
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
private def ivs_g6_3_17 : List AQInterval := [⟨0, 291, 5, 2218154, 3058210, 16198714835, 14798382916, 0⟩, ⟨0, 293, 4, 3058211, 4405007, 18586864547, 17526105117, 0⟩, ⟨0, 295, 3, 4405008, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_18 : List AQInterval := [⟨0, 297, 5, 2349225, 3149938, 0, 0, 0⟩, ⟨0, 296, 4, 3149939, 4483646, 25166203370, 24083864084, 0⟩, ⟨0, 296, 3, 4483647, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_19 : List AQInterval := [⟨0, 296, 5, 2480296, 2632905, 0, 0, 0⟩, ⟨11, 265, 4, 2632906, 3605573, 7888334406, 7116235165, 0⟩, ⟨11, 237, 2, 3605574, 5997415, 157102508660, 156659873110, 0⟩, ⟨11, 287, 3, 5997416, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_20 : List AQInterval := [⟨18, 261, 4, 2611367, 3666537, 46865597544, 45425094151, 0⟩, ⟨18, 231, 2, 3666538, 6307599, 239284540532, 238792500009, 0⟩, ⟨18, 283, 3, 6307600, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_21 : List AQInterval := [⟨11, 272, 4, 2742438, 3671694, 18807983369, 17993473550, 0⟩, ⟨11, 268, 3, 3671695, 5486999, 24761375986, 24116237547, 0⟩, ⟨11, 289, 3, 5487000, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_22 : List AQInterval := [⟨11, 275, 4, 2873509, 3812688, 0, 0, 0⟩, ⟨11, 271, 3, 3812689, 5653976, 13407775190, 12833173406, 0⟩, ⟨11, 289, 3, 5653977, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_23 : List AQInterval := [⟨2, 287, 4, 3004580, 3927320, 15389638789, 14464416431, 0⟩, ⟨2, 283, 3, 3927321, 5667012, 49725409796, 48992480664, 0⟩, ⟨2, 299, 3, 5667013, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_24 : List AQInterval := [⟨2, 292, 4, 3135651, 4088043, 1184333473, 204461642, 0⟩, ⟨2, 287, 3, 4088044, 5875404, 36421715719, 35645215165, 0⟩, ⟨2, 300, 3, 5875405, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_25 : List AQInterval := [⟨2, 297, 4, 3266722, 4164173, 0, 0, 0⟩, ⟨2, 289, 3, 4164174, 5930855, 43451253125, 42523604198, 0⟩, ⟨2, 300, 3, 5930856, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_26 : List AQInterval := [⟨0, 306, 4, 3397793, 4574970, 0, 0, 0⟩, ⟨0, 301, 3, 4574971, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_27 : List AQInterval := [⟨0, 311, 4, 3528864, 4659204, 0, 0, 0⟩, ⟨0, 302, 3, 4659205, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_28 : List AQInterval := [⟨0, 310, 4, 3659935, 4491401, 0, 0, 0⟩, ⟨0, 300, 3, 4491402, 6381118, 39523908644, 38588387396, 0⟩, ⟨0, 307, 3, 6381119, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_29 : List AQInterval := [⟨0, 309, 4, 3791006, 4012517, 0, 0, 0⟩, ⟨0, 285, 3, 4012518, 5335481, 137851526513, 136644650179, 0⟩, ⟨0, 303, 3, 5335482, 6560000, 0, 0, 0⟩]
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

private theorem hst_g6_3_30_0 : statsWU 275 94 44 = (525555, 84172185, 31902735, 15878464695) := groupStats_275_94_44
private theorem hst_g6_3_30_1 : statsWU 180 65 28 = (163647, 17282666, 6797020, 2141430644) := groupStats_180_65_28
private def ivs_g6_3_30 : List AQInterval := [⟨0, 313, 4, 3922077, 3951818, 0, 0, 0⟩, ⟨1, 194, 2, 3951819, 4957361, 41514007664, 41230772643, 0⟩, ⟨1, 213, 2, 4957362, 6560000, 0, 0, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525555, 84172185, 31902735, 15878464695)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon true 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_30_0.symm | inr hi => subst hi; exact hst_g6_3_30_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_1 : statsWU 179 65 28 = (162545, 17084306, 6749837, 2105725844) := groupStats_179_65_28
private def ivs_g6_3_31 : List AQInterval := [⟨1, 198, 2, 4053148, 5242250, 39230371863, 38598897159, 0⟩, ⟨1, 214, 2, 5242251, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_32 : List AQInterval := [⟨1, 202, 2, 4184219, 5552275, 31459847291, 31088312054, 0⟩, ⟨1, 214, 2, 5552276, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_33 : List AQInterval := [⟨2, 289, 3, 4315290, 5505103, 74348839194, 73190462093, 0⟩, ⟨2, 306, 3, 5505104, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_34 : List AQInterval := [⟨2, 293, 3, 4446361, 5745827, 47907865297, 47026857796, 0⟩, ⟨2, 307, 3, 5745828, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_35 : List AQInterval := [⟨2, 297, 3, 4577432, 5958065, 28438532183, 27736949879, 0⟩, ⟨2, 309, 3, 5958066, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_36 : List AQInterval := [⟨2, 300, 3, 4708503, 6128200, 4850194350, 4154351283, 0⟩, ⟨2, 310, 3, 6128201, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_37 : List AQInterval := [⟨2, 304, 3, 4839574, 6256096, 3884907047, 3167720882, 0⟩, ⟨2, 312, 3, 6256097, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_38 : List AQInterval := [⟨2, 307, 3, 4970645, 6331876, 0, 0, 0⟩, ⟨2, 314, 3, 6331877, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_39 : List AQInterval := [⟨2, 310, 3, 5101716, 6358361, 0, 0, 0⟩, ⟨2, 268, 2, 6358362, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_40 : List AQInterval := [⟨2, 310, 3, 5232787, 6199735, 0, 0, 0⟩, ⟨2, 266, 2, 6199736, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_41 : List AQInterval := [⟨0, 314, 3, 5363858, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_42 : List AQInterval := [⟨0, 315, 3, 5494929, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_43 : List AQInterval := [⟨0, 318, 3, 5626000, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_44 : List AQInterval := [⟨0, 318, 3, 5757071, 6259677, 0, 0, 0⟩, ⟨0, 270, 2, 6259678, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_3_45 : List AQInterval := [⟨0, 269, 2, 5888142, 6560000, 178868794416, 174755083620, 0⟩]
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
private def ivs_g6_3_46 : List AQInterval := [⟨0, 269, 2, 6019213, 6560000, 139022710834, 137953539401, 0⟩]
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
