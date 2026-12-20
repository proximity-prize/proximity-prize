import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g7_1_0 := baseRank_93_46
private abbrev pT_g7_1_0 := tailRank_93_46
private theorem hpT_g7_1_0 : buildWUTables 93 46 = (pB_g7_1_0, pT_g7_1_0) := rank_eq_93_46
private abbrev pB_g7_1_1 := baseRank_64_30
private abbrev pT_g7_1_1 := tailRank_64_30
private theorem hpT_g7_1_1 : buildWUTables 64 30 = (pB_g7_1_1, pT_g7_1_1) := rank_eq_64_30
private abbrev pB_g7_1_2 := baseRank_86_42
private abbrev pT_g7_1_2 := tailRank_86_42
private theorem hpT_g7_1_2 : buildWUTables 86 42 = (pB_g7_1_2, pT_g7_1_2) := rank_eq_86_42
private abbrev pB_g7_1_9 := baseRank_64_31
private abbrev pT_g7_1_9 := tailRank_64_31
private theorem hpT_g7_1_9 : buildWUTables 64 31 = (pB_g7_1_9, pT_g7_1_9) := rank_eq_64_31
private abbrev pB_g7_1_11 := baseRank_81_42
private abbrev pT_g7_1_11 := tailRank_81_42
private theorem hpT_g7_1_11 : buildWUTables 81 42 = (pB_g7_1_11, pT_g7_1_11) := rank_eq_81_42
private abbrev pB_g7_1_16 := baseRank_77_37
private abbrev pT_g7_1_16 := tailRank_77_37
private theorem hpT_g7_1_16 : buildWUTables 77 37 = (pB_g7_1_16, pT_g7_1_16) := rank_eq_77_37
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_1_0, pT_g7_1_0)
  | 1 => (pB_g7_1_1, pT_g7_1_1)
  | 2 => (pB_g7_1_2, pT_g7_1_2)
  | 9 => (pB_g7_1_9, pT_g7_1_9)
  | 11 => (pB_g7_1_11, pT_g7_1_11)
  | 16 => (pB_g7_1_16, pT_g7_1_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_2 : statsWU 294 86 42 = (487620, 81851790, 27245832, 16398538050) := groupStats_294_86_42
private def ivs_g7_1_6 : List AQInterval := [⟨2, 252, 6, 773023, 1252802, 0, 0, 0⟩, ⟨2, 257, 5, 1252803, 2194986, 52088160749, 50570988193, 0⟩, ⟨2, 230, 2, 2194987, 6560000, 0, 0, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487620, 81851790, 27245832, 16398538050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon true 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_6_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_2 : statsWU 293 86 42 = (485685, 81282900, 27135236, 16231284390) := groupStats_293_86_42
private def ivs_g7_1_7 : List AQInterval := [⟨2, 256, 6, 904094, 1122808, 0, 0, 0⟩, ⟨2, 253, 5, 1122809, 1943893, 103274037744, 101135694090, 0⟩, ⟨2, 245, 3, 1943894, 3465029, 297099654342, 296332734042, 0⟩, ⟨2, 284, 3, 3465030, 6560000, 0, 0, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (485685, 81282900, 27135236, 16231284390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon true 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_7_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_2 : statsWU 292 86 42 = (483750, 80715945, 27024640, 16065166575) := groupStats_292_86_42
private def ivs_g7_1_8 : List AQInterval := [⟨2, 261, 6, 1035165, 1122963, 0, 0, 0⟩, ⟨2, 256, 5, 1122964, 1963575, 112167748157, 110008036738, 0⟩, ⟨2, 263, 4, 1963576, 3229336, 93108819076, 91936307493, 0⟩, ⟨2, 286, 3, 3229337, 6560000, 0, 0, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483750, 80715945, 27024640, 16065166575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon true 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_2 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) := groupStats_291_86_42
private def ivs_g7_1_9 : List AQInterval := [⟨2, 260, 5, 1166236, 2116999, 75155952192, 73230292970, 0⟩, ⟨2, 267, 4, 2117000, 3418263, 56312825395, 55282341208, 0⟩, ⟨2, 288, 3, 3418264, 6560000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481815, 80150925, 26914044, 15900180735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon true 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_2 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) := groupStats_290_86_42
private def ivs_g7_1_10 : List AQInterval := [⟨2, 265, 5, 1297307, 2296356, 36873001295, 35714513359, 0⟩, ⟨2, 250, 3, 2296357, 3695590, 247494666664, 246333066974, 0⟩, ⟨2, 289, 3, 3695591, 6560000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479880, 79587840, 26803448, 15736323000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon true 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_10_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_2 : statsWU 289 86 42 = (477945, 79026690, 26692852, 15573589500) := groupStats_289_86_42
private def ivs_g7_1_11 : List AQInterval := [⟨2, 270, 5, 1428378, 2435241, 10737117415, 9548156246, 0⟩, ⟨2, 253, 3, 2435242, 3864799, 230099303885, 229012104768, 0⟩, ⟨2, 291, 3, 3864800, 6560000, 0, 0, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477945, 79026690, 26692852, 15573589500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon true 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_11_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_2 : statsWU 288 86 42 = (476010, 78467475, 26582256, 15411976365) := groupStats_288_86_42
private def ivs_g7_1_12 : List AQInterval := [⟨2, 275, 5, 1559449, 2478162, 0, 0, 0⟩, ⟨2, 277, 4, 2478163, 3794034, 12760640046, 11585345164, 0⟩, ⟨2, 292, 3, 3794035, 6560000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476010, 78467475, 26582256, 15411976365)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon true 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_12_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_2 : statsWU 287 86 42 = (474075, 77910195, 26471660, 15251479725) := groupStats_287_86_42
private def ivs_g7_1_13 : List AQInterval := [⟨2, 271, 5, 1690520, 2048142, 0, 0, 0⟩, ⟨2, 261, 4, 2048143, 2923944, 114381758738, 112030361862, 0⟩, ⟨2, 242, 2, 2923945, 5357787, 385906628772, 385404753419, 0⟩, ⟨2, 294, 3, 5357788, 6560000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474075, 77910195, 26471660, 15251479725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon true 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_0 : statsWU 291 93 46 = (553848, 93037816, 33398200, 18514343024) := groupStats_291_93_46
private def ivs_g7_1_14 : List AQInterval := [⟨0, 283, 5, 1821591, 2694140, 5662065812, 4292708534, 0⟩, ⟨0, 285, 4, 2694141, 4007686, 18332742312, 17272092859, 0⟩, ⟨0, 296, 3, 4007687, 6560000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553848, 93037816, 33398200, 18514343024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon true 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_11 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g7_1_15 : List AQInterval := [⟨11, 256, 4, 1952662, 2998229, 33609346580, 32584175979, 0⟩, ⟨11, 256, 3, 2998230, 4799713, 30014399545, 29394610030, 0⟩, ⟨11, 291, 3, 4799714, 6560000, 0, 0, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon true 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_11 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g7_1_16 : List AQInterval := [⟨11, 260, 4, 2083733, 3180684, 15308174976, 14512365214, 0⟩, ⟨11, 231, 2, 3180685, 5258806, 165593568654, 165094970287, 0⟩, ⟨11, 292, 3, 5258807, 6560000, 0, 0, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon true 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_11 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g7_1_17 : List AQInterval := [⟨11, 264, 4, 2214804, 3320273, 2172578688, 1371579476, 0⟩, ⟨11, 233, 2, 3320274, 5444040, 155439281866, 154949736695, 0⟩, ⟨11, 294, 3, 5444041, 6560000, 0, 0, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon true 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_11 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g7_1_18 : List AQInterval := [⟨11, 266, 4, 2345875, 3230579, 0, 0, 0⟩, ⟨11, 261, 3, 3230580, 4981690, 24633152376, 23873502760, 0⟩, ⟨11, 295, 3, 4981691, 6560000, 0, 0, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon true 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_2 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) := groupStats_281_86_42
private def ivs_g7_1_19 : List AQInterval := [⟨2, 278, 4, 2476946, 3466855, 46721434504, 45539432932, 0⟩, ⟨2, 276, 3, 3466856, 5176125, 87498278376, 86666478758, 0⟩, ⟨2, 301, 3, 5176126, 6560000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462465, 74607150, 25808084, 14311729560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon true 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_19_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_2 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private def ivs_g7_1_20 : List AQInterval := [⟨2, 283, 4, 2608017, 3644494, 25588465455, 23945760057, 0⟩, ⟨2, 280, 3, 3644495, 5413517, 60813645005, 60055245306, 0⟩, ⟨2, 302, 3, 5413518, 6560000, 0, 0, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon true 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_20_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_2 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private def ivs_g7_1_21 : List AQInterval := [⟨2, 287, 4, 2739088, 3764378, 6474936440, 5525328276, 0⟩, ⟨2, 282, 3, 3764379, 5546122, 32966421864, 32223832684, 0⟩, ⟨2, 302, 3, 5546123, 6560000, 0, 0, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon true 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_21_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_2 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) := groupStats_278_86_42
private def ivs_g7_1_22 : List AQInterval := [⟨2, 289, 4, 2870159, 3693043, 0, 0, 0⟩, ⟨2, 280, 3, 3693044, 5353375, 57397091206, 56631050783, 0⟩, ⟨2, 303, 3, 5353376, 6560000, 0, 0, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456660, 72981750, 25476296, 13856613690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon true 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_22_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_0 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) := groupStats_282_93_46
private def ivs_g7_1_23 : List AQInterval := [⟨0, 298, 4, 3001230, 4140424, 4404989582, 3310636249, 0⟩, ⟨0, 258, 2, 4140425, 6252187, 335733961771, 334855963589, 0⟩, ⟨0, 305, 3, 6252188, 6560000, 0, 0, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533544, 87210568, 32142736, 16841787488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon true 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_0 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private def ivs_g7_1_24 : List AQInterval := [⟨0, 302, 4, 3132301, 4165961, 0, 0, 0⟩, ⟨0, 294, 3, 4165962, 6064502, 12270533950, 11479766755, 0⟩, ⟨0, 304, 3, 6064503, 6560000, 0, 0, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon true 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_0 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) := groupStats_280_93_46
private def ivs_g7_1_25 : List AQInterval := [⟨0, 298, 4, 3263372, 3651646, 0, 0, 0⟩, ⟨0, 279, 3, 3651647, 4966705, 137492848873, 136289832414, 0⟩, ⟨0, 305, 3, 4966706, 6560000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529032, 85940440, 31863744, 16484245328)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon true 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_0 : statsWU 279 93 46 = (526776, 85308760, 31724248, 16307374928) := groupStats_279_93_46
private theorem hst_g7_1_26_11 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private def ivs_g7_1_26 : List AQInterval := [⟨0, 302, 4, 3394443, 3501728, 0, 0, 0⟩, ⟨11, 264, 3, 3501729, 4661566, 42195114134, 40779173069, 0⟩, ⟨11, 242, 2, 4661567, 6560000, 0, 0, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526776, 85308760, 31724248, 16307374928)
  | 11 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon true 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_26_0.symm | inr hi => subst hi; exact hst_g7_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_16 : statsWU 240 77 37 = (315495, 43729944, 15727098, 7180296954) := groupStats_240_77_37
private def ivs_g7_1_27 : List AQInterval := [⟨16, 254, 3, 3525514, 5374100, 15398512849, 14625665016, 0⟩, ⟨16, 233, 2, 5374101, 6560000, 0, 0, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 16)
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (315495, 43729944, 15727098, 7180296954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon true 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_16.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_27_16.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_11 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private def ivs_g7_1_28 : List AQInterval := [⟨11, 270, 3, 3656585, 4868041, 34537036916, 33595043270, 0⟩, ⟨11, 243, 2, 4868042, 6560000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon true 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_29_11 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_42
private def ivs_g7_1_29 : List AQInterval := [⟨11, 273, 3, 3787656, 5093031, 15277111943, 14451017175, 0⟩, ⟨11, 244, 2, 5093032, 6560000, 0, 0, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_29 : checkProfileCanon true 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_30_11 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_42
private def ivs_g7_1_30 : List AQInterval := [⟨11, 276, 3, 3918727, 5255332, 2714987304, 2112057626, 0⟩, ⟨11, 244, 2, 5255333, 6560000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon true 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_2 : statsWU 269 86 42 = (439245, 68210040, 24480932, 12549049050) := groupStats_269_86_42
private def ivs_g7_1_31 : List AQInterval := [⟨2, 286, 3, 4049798, 5168078, 81183891586, 79327334285, 0⟩, ⟨2, 257, 2, 5168079, 6560000, 7759341418, 7413766658, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439245, 68210040, 24480932, 12549049050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_31 : checkProfileCanon true 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_32_2 : statsWU 268 86 42 = (437310, 67689525, 24370336, 12409030515) := groupStats_268_86_42
private def ivs_g7_1_32 : List AQInterval := [⟨2, 290, 3, 4180869, 5458728, 42643474975, 41582323535, 0⟩, ⟨2, 257, 2, 5458729, 6560000, 0, 0, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437310, 67689525, 24370336, 12409030515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_32 : checkProfileCanon true 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_33_2 : statsWU 267 86 42 = (435375, 67170945, 24259740, 12270051075) := groupStats_267_86_42
private def ivs_g7_1_33 : List AQInterval := [⟨2, 293, 3, 4311940, 5650184, 14258306556, 13310236664, 0⟩, ⟨2, 260, 2, 5650185, 6560000, 0, 0, 0⟩]
private def mask_g7_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435375, 67170945, 24259740, 12270051075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_33 : checkProfileCanon true 33 7 1 ivs_g7_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_33) (mask := mask_g7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_34_2 : statsWU 266 86 42 = (433440, 66654300, 24149144, 12132106860) := groupStats_266_86_42
private def ivs_g7_1_34 : List AQInterval := [⟨2, 297, 3, 4443011, 5807885, 5548790926, 4838447153, 0⟩, ⟨2, 261, 2, 5807886, 6560000, 0, 0, 0⟩]
private def mask_g7_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433440, 66654300, 24149144, 12132106860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_34 : checkProfileCanon true 34 7 1 ivs_g7_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_34) (mask := mask_g7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_35_2 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) := groupStats_265_86_42
private def ivs_g7_1_35 : List AQInterval := [⟨2, 301, 3, 4574082, 5904512, 5731926607, 4986401514, 0⟩, ⟨2, 262, 2, 5904513, 6560000, 0, 0, 0⟩]
private def mask_g7_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_35 : checkProfileCanon true 35 7 1 ivs_g7_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_35) (mask := mask_g7_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_36_2 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) := groupStats_264_86_42
private def ivs_g7_1_36 : List AQInterval := [⟨2, 304, 3, 4705153, 5945792, 0, 0, 0⟩, ⟨2, 263, 2, 5945793, 6560000, 0, 0, 0⟩]
private def mask_g7_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_36 : checkProfileCanon true 36 7 1 ivs_g7_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_36) (mask := mask_g7_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_37_2 : statsWU 263 86 42 = (427635, 65115975, 23817356, 11724446865) := groupStats_263_86_42
private def ivs_g7_1_37 : List AQInterval := [⟨2, 301, 3, 4836224, 5644163, 0, 0, 0⟩, ⟨2, 260, 2, 5644164, 6560000, 0, 0, 0⟩]
private def mask_g7_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g7_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427635, 65115975, 23817356, 11724446865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_37 : checkProfileCanon true 37 7 1 ivs_g7_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_37) (mask := mask_g7_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_2.symm)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g7_1_38_1 : statsWU 172 64 30 = (152985, 15505735, 6293465, 1838880785) := groupStats_172_64_30
private def ivs_g7_1_38 : List AQInterval := [⟨1, 213, 2, 4967295, 5848590, 0, 0, 0⟩, ⟨1, 171, 1, 5848591, 6560000, 60128702375, 60027473585, 0⟩]
private def mask_g7_1_38 (i : Nat) : Bool := (i == 1)
private def pSt_g7_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (152985, 15505735, 6293465, 1838880785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_38 : checkProfileCanon true 38 7 1 ivs_g7_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_38) (mask := mask_g7_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_1.symm)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_38_1.symm)
    (by decide +kernel)

private theorem hst_g7_1_39_0 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) := groupStats_266_93_46
private def ivs_g7_1_39 : List AQInterval := [⟨0, 318, 3, 5098366, 6395963, 0, 0, 0⟩, ⟨0, 272, 2, 6395964, 6560000, 0, 0, 0⟩]
private def mask_g7_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497448, 77302216, 29910800, 14121177824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_39 : checkProfileCanon true 39 7 1 ivs_g7_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_39) (mask := mask_g7_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_40_0 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) := groupStats_265_93_46
private def ivs_g7_1_40 : List AQInterval := [⟨0, 312, 3, 5229437, 6058697, 0, 0, 0⟩, ⟨0, 268, 2, 6058698, 6560000, 0, 0, 0⟩]
private def mask_g7_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495192, 76702120, 29771304, 13961552288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_40 : checkProfileCanon true 40 7 1 ivs_g7_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_40) (mask := mask_g7_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_41_0 : statsWU 264 93 46 = (492936, 76104280, 29631808, 13803124688) := groupStats_264_93_46
private def ivs_g7_1_41 : List AQInterval := [⟨0, 313, 3, 5360508, 5680133, 0, 0, 0⟩, ⟨0, 266, 2, 5680134, 6560000, 70416707823, 69966654857, 0⟩]
private def mask_g7_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492936, 76104280, 29631808, 13803124688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_41 : checkProfileCanon true 41 7 1 ivs_g7_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_41) (mask := mask_g7_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_41_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_42_0 : statsWU 263 93 46 = (490680, 75508696, 29492312, 13645890512) := groupStats_263_93_46
private theorem hst_g7_1_42_11 : statsWU 242 81 42 = (348705, 49007546, 18277882, 8129008090) := groupStats_242_81_42
private def ivs_g7_1_42 : List AQInterval := [⟨0, 317, 3, 5491579, 5587703, 0, 0, 0⟩, ⟨11, 253, 2, 5587704, 6560000, 30731533718, 30308615851, 0⟩]
private def mask_g7_1_42 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490680, 75508696, 29492312, 13645890512)
  | 11 => (348705, 49007546, 18277882, 8129008090)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_42 : checkProfileCanon true 42 7 1 ivs_g7_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_42) (mask := mask_g7_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_42_0.symm | inr hi => subst hi; exact hst_g7_1_42_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_43_9 : statsWU 148 64 31 = (127296, 11357904, 5210736, 1170079536) := groupStats_148_64_31
private def ivs_g7_1_43 : List AQInterval := [⟨9, 158, 1, 5622650, 6560000, 46636238988, 46517648964, 0⟩]
private def mask_g7_1_43 (i : Nat) : Bool := (i == 9)
private def pSt_g7_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (127296, 11357904, 5210736, 1170079536)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_43 : checkProfileCanon true 43 7 1 ivs_g7_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_43) (mask := mask_g7_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_9.symm)
    (by intro i hi; unfold mask_g7_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_43_9.symm)
    (by decide +kernel)

private theorem hst_g7_1_44_11 : statsWU 240 81 42 = (345261, 48175820, 18092480, 7928145400) := groupStats_240_81_42
private def ivs_g7_1_44 : List AQInterval := [⟨11, 258, 2, 5753721, 6560000, 31359044179, 30861626252, 0⟩]
private def mask_g7_1_44 (i : Nat) : Bool := (i == 11)
private def pSt_g7_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345261, 48175820, 18092480, 7928145400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_44 : checkProfileCanon true 44 7 1 ivs_g7_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_44) (mask := mask_g7_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_44_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_45_0 : statsWU 260 93 46 = (483912, 73735480, 29073824, 13181303408) := groupStats_260_93_46
private def ivs_g7_1_45 : List AQInterval := [⟨0, 271, 2, 5884792, 6560000, 118233334248, 117447910649, 0⟩]
private def mask_g7_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (483912, 73735480, 29073824, 13181303408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_45 : checkProfileCanon true 45 7 1 ivs_g7_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_45) (mask := mask_g7_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_46_0 : statsWU 259 93 46 = (481656, 73148920, 28934328, 13028797808) := groupStats_259_93_46
private def ivs_g7_1_46 : List AQInterval := [⟨0, 270, 2, 6015863, 6560000, 125394109516, 124256088567, 0⟩]
private def mask_g7_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (481656, 73148920, 28934328, 13028797808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_46 : checkProfileCanon true 46 7 1 ivs_g7_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_46) (mask := mask_g7_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_46_0.symm)
    (by decide +kernel)

theorem groupHi_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, hpr_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, hpr_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, hpr_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, hpr_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, hpr_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, hpr_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, hpr_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, hpr_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, hpr_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, hpr_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, hpr_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, hpr_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, hpr_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, hpr_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, hpr_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, hpr_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, hpr_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, hpr_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, hpr_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, hpr_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, hpr_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, hpr_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, hpr_g7_1_28⟩
  | 29 => exact ⟨ivs_g7_1_29, hpr_g7_1_29⟩
  | 30 => exact ⟨ivs_g7_1_30, hpr_g7_1_30⟩
  | 31 => exact ⟨ivs_g7_1_31, hpr_g7_1_31⟩
  | 32 => exact ⟨ivs_g7_1_32, hpr_g7_1_32⟩
  | 33 => exact ⟨ivs_g7_1_33, hpr_g7_1_33⟩
  | 34 => exact ⟨ivs_g7_1_34, hpr_g7_1_34⟩
  | 35 => exact ⟨ivs_g7_1_35, hpr_g7_1_35⟩
  | 36 => exact ⟨ivs_g7_1_36, hpr_g7_1_36⟩
  | 37 => exact ⟨ivs_g7_1_37, hpr_g7_1_37⟩
  | 38 => exact ⟨ivs_g7_1_38, hpr_g7_1_38⟩
  | 39 => exact ⟨ivs_g7_1_39, hpr_g7_1_39⟩
  | 40 => exact ⟨ivs_g7_1_40, hpr_g7_1_40⟩
  | 41 => exact ⟨ivs_g7_1_41, hpr_g7_1_41⟩
  | 42 => exact ⟨ivs_g7_1_42, hpr_g7_1_42⟩
  | 43 => exact ⟨ivs_g7_1_43, hpr_g7_1_43⟩
  | 44 => exact ⟨ivs_g7_1_44, hpr_g7_1_44⟩
  | 45 => exact ⟨ivs_g7_1_45, hpr_g7_1_45⟩
  | 46 => exact ⟨ivs_g7_1_46, hpr_g7_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
