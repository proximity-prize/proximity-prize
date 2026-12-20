import ProximityPrize.SubmissionLower.RouteStats7039AG11
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g4_1_0 := baseRank_96_46
private abbrev pT_g4_1_0 := tailRank_96_46
private theorem hpT_g4_1_0 : buildWUTables 96 46 = (pB_g4_1_0, pT_g4_1_0) := rank_eq_96_46
private abbrev pB_g4_1_1 := baseRank_67_30
private abbrev pT_g4_1_1 := tailRank_67_30
private theorem hpT_g4_1_1 : buildWUTables 67 30 = (pB_g4_1_1, pT_g4_1_1) := rank_eq_67_30
private abbrev pB_g4_1_2 := baseRank_89_42
private abbrev pT_g4_1_2 := tailRank_89_42
private theorem hpT_g4_1_2 : buildWUTables 89 42 = (pB_g4_1_2, pT_g4_1_2) := rank_eq_89_42
private abbrev pB_g4_1_3 := baseRank_69_35
private abbrev pT_g4_1_3 := tailRank_69_35
private theorem hpT_g4_1_3 : buildWUTables 69 35 = (pB_g4_1_3, pT_g4_1_3) := rank_eq_69_35
private abbrev pB_g4_1_4 := baseRank_51_24
private abbrev pT_g4_1_4 := tailRank_51_24
private theorem hpT_g4_1_4 : buildWUTables 51 24 = (pB_g4_1_4, pT_g4_1_4) := rank_eq_51_24
private abbrev pB_g4_1_5 := baseRank_66_33
private abbrev pT_g4_1_5 := tailRank_66_33
private theorem hpT_g4_1_5 : buildWUTables 66 33 = (pB_g4_1_5, pT_g4_1_5) := rank_eq_66_33
private abbrev pB_g4_1_6 := baseRank_56_26
private abbrev pT_g4_1_6 := tailRank_56_26
private theorem hpT_g4_1_6 : buildWUTables 56 26 = (pB_g4_1_6, pT_g4_1_6) := rank_eq_56_26
private abbrev pB_g4_1_9 := baseRank_67_31
private abbrev pT_g4_1_9 := tailRank_67_31
private theorem hpT_g4_1_9 : buildWUTables 67 31 = (pB_g4_1_9, pT_g4_1_9) := rank_eq_67_31
private abbrev pB_g4_1_15 := baseRank_62_29
private abbrev pT_g4_1_15 := tailRank_62_29
private theorem hpT_g4_1_15 : buildWUTables 62 29 = (pB_g4_1_15, pT_g4_1_15) := rank_eq_62_29
private abbrev pB_g4_1_25 := baseRank_80_40
private abbrev pT_g4_1_25 := tailRank_80_40
private theorem hpT_g4_1_25 : buildWUTables 80 40 = (pB_g4_1_25, pT_g4_1_25) := rank_eq_80_40
private abbrev pB_g4_1_26 := baseRank_108_53
private abbrev pT_g4_1_26 := tailRank_108_53
private theorem hpT_g4_1_26 : buildWUTables 108 53 = (pB_g4_1_26, pT_g4_1_26) := rank_eq_108_53
private abbrev pB_g4_1_27 := baseRank_100_49
private abbrev pT_g4_1_27 := tailRank_100_49
private theorem hpT_g4_1_27 : buildWUTables 100 49 = (pB_g4_1_27, pT_g4_1_27) := rank_eq_100_49
private abbrev pB_g4_1_28 := baseRank_118_58
private abbrev pT_g4_1_28 := tailRank_118_58
private theorem hpT_g4_1_28 : buildWUTables 118 58 = (pB_g4_1_28, pT_g4_1_28) := rank_eq_118_58
private abbrev pB_g4_1_29 := baseRank_124_61
private abbrev pT_g4_1_29 := tailRank_124_61
private theorem hpT_g4_1_29 : buildWUTables 124 61 = (pB_g4_1_29, pT_g4_1_29) := rank_eq_124_61
private abbrev pB_g4_1_30 := baseRank_118_58
private abbrev pT_g4_1_30 := tailRank_118_58
private theorem hpT_g4_1_30 : buildWUTables 118 58 = (pB_g4_1_30, pT_g4_1_30) := rank_eq_118_58
private abbrev pB_g4_1_31 := baseRank_96_47
private abbrev pT_g4_1_31 := tailRank_96_47
private theorem hpT_g4_1_31 : buildWUTables 96 47 = (pB_g4_1_31, pT_g4_1_31) := rank_eq_96_47
private abbrev pB_g4_1_20 := baseRank_70_33
private abbrev pT_g4_1_20 := tailRank_70_33
private theorem hpT_g4_1_20 : buildWUTables 70 33 = (pB_g4_1_20, pT_g4_1_20) := rank_eq_70_33
private abbrev pB_g4_1_34 := baseRank_76_35
private abbrev pT_g4_1_34 := tailRank_76_35
private theorem hpT_g4_1_34 : buildWUTables 76 35 = (pB_g4_1_34, pT_g4_1_34) := rank_eq_76_35
private abbrev pB_g4_1_35 := baseRank_81_39
private abbrev pT_g4_1_35 := tailRank_81_39
private theorem hpT_g4_1_35 : buildWUTables 81 39 = (pB_g4_1_35, pT_g4_1_35) := rank_eq_81_39
private abbrev pB_g4_1_37 := baseRank_95_46
private abbrev pT_g4_1_37 := tailRank_95_46
private theorem hpT_g4_1_37 : buildWUTables 95 46 = (pB_g4_1_37, pT_g4_1_37) := rank_eq_95_46
private abbrev pB_g4_1_41 := baseRank_117_58
private abbrev pT_g4_1_41 := tailRank_117_58
private theorem hpT_g4_1_41 : buildWUTables 117 58 = (pB_g4_1_41, pT_g4_1_41) := rank_eq_117_58
private abbrev pB_g4_1_42 := baseRank_124_61
private abbrev pT_g4_1_42 := tailRank_124_61
private theorem hpT_g4_1_42 : buildWUTables 124 61 = (pB_g4_1_42, pT_g4_1_42) := rank_eq_124_61
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 20 => (pB_g4_1_20, pT_g4_1_20)
  | 34 => (pB_g4_1_34, pT_g4_1_34)
  | 35 => (pB_g4_1_35, pT_g4_1_35)
  | 37 => (pB_g4_1_37, pT_g4_1_37)
  | 41 => (pB_g4_1_41, pT_g4_1_41)
  | 42 => (pB_g4_1_42, pT_g4_1_42)
  | 0 => (pB_g4_1_0, pT_g4_1_0)
  | 1 => (pB_g4_1_1, pT_g4_1_1)
  | 2 => (pB_g4_1_2, pT_g4_1_2)
  | 3 => (pB_g4_1_3, pT_g4_1_3)
  | 4 => (pB_g4_1_4, pT_g4_1_4)
  | 5 => (pB_g4_1_5, pT_g4_1_5)
  | 6 => (pB_g4_1_6, pT_g4_1_6)
  | 9 => (pB_g4_1_9, pT_g4_1_9)
  | 15 => (pB_g4_1_15, pT_g4_1_15)
  | 25 => (pB_g4_1_25, pT_g4_1_25)
  | 26 => (pB_g4_1_26, pT_g4_1_26)
  | 27 => (pB_g4_1_27, pT_g4_1_27)
  | 28 => (pB_g4_1_28, pT_g4_1_28)
  | 29 => (pB_g4_1_29, pT_g4_1_29)
  | 30 => (pB_g4_1_30, pT_g4_1_30)
  | 31 => (pB_g4_1_31, pT_g4_1_31)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_2 : statsWU 297 89 42 = (523224, 88983512, 30199846, 18025394288) := groupStats_297_89_42
private def ivs_g4_1_3 : List AQInterval := [⟨2, 249, 11, 389887, 610436, 0, 0, 0⟩, ⟨2, 254, 10, 610437, 987449, 40162519410, 38616942036, 0⟩, ⟨2, 256, 10, 987450, 1039610, 0, 0, 0⟩, ⟨2, 224, 3, 1039611, 2389205, 695138112783, 694620246927, 0⟩, ⟨2, 221, 3, 2389206, 3752927, 0, 0, 0⟩, ⟨2, 258, 3, 3752928, 6560000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (523224, 88983512, 30199846, 18025394288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon true 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_3_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_4 : statsWU 187 51 24 = (113750, 12044900, 3761050, 1532378750) := groupStats_187_51_24
private def ivs_g4_1_4 : List AQInterval := [⟨4, 162, 6, 520958, 1464235, 0, 0, 0⟩, ⟨4, 149, 2, 1464236, 6560000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 4)
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (113750, 12044900, 3761050, 1532378750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon true 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_4.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_4_4.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_5 : statsWU 254 66 33 = (256632, 36715427, 11027764, 6331364315) := groupStats_254_66_33
private def ivs_g4_1_5 : List AQInterval := [⟨5, 216, 7, 652029, 1021486, 47640176834, 47069269396, 0⟩, ⟨5, 219, 7, 1021487, 1604376, 0, 0, 0⟩, ⟨5, 184, 2, 1604377, 6560000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 5)
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (256632, 36715427, 11027764, 6331364315)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon true 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_5.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_5_5.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_5 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) := groupStats_253_66_33
private def ivs_g4_1_6 : List AQInterval := [⟨5, 222, 7, 783100, 1241470, 17422585881, 16859018973, 0⟩, ⟨5, 225, 7, 1241471, 1661759, 0, 0, 0⟩, ⟨5, 185, 2, 1661760, 6560000, 0, 0, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 5)
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (255476, 36421803, 10977087, 6256783819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon true 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_5.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_6_5.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_3 : statsWU 262 69 35 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_35
private def ivs_g4_1_7 : List AQInterval := [⟨3, 236, 7, 914171, 1726668, 10155210538, 9522934046, 0⟩, ⟨3, 236, 7, 1726669, 1764964, 0, 0, 0⟩, ⟨3, 184, 1, 1764965, 6560000, 433244605269, 433113547629, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 3)
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (287910, 42550410, 12931380, 7571389560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon true 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_3.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_7_3.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_26 : statsWU 369 108 53 = (955584, 201343716, 67109652, 50615509644) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 108 53 = (163296, 12383028, 10204038, 1016300124)) (by decide +kernel : tailPlate 108 53 = (3024, 217197)) (by decide +kernel)
private theorem hst_g4_1_8_35 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) := groupStats_291_81_39
private theorem hst_g4_1_8_37 : statsWU 298 95 46 = (591025, 101638675, 36395531, 20709632325) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 95 46 = (111625, 7436575, 6126215, 536400425)) (by decide +kernel : tailPlate 95 46 = (2350, 148379)) (by decide +kernel)
private def ivs_g4_1_8 : List AQInterval := [⟨26, 343, 11, 1045242, 1114325, 0, 0, 0⟩, ⟨35, 270, 8, 1114326, 1829808, 0, 0, 0⟩, ⟨37, 200, 1, 1829809, 6560000, 841497242568, 841250943768, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 26) || ((i == 35) || (((i == 37))))
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 26 => (955584, 201343716, 67109652, 50615509644)
  | 35 => (432580, 71453100, 22779740, 14144636720)
  | 37 => (591025, 101638675, 36395531, 20709632325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon true 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_26.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_35.symm | inr hi => subst hi; exact hpT_g4_1_37.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_8_26.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_35.symm | inr hi => subst hi; exact hst_g4_1_8_37.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_6 : statsWU 182 56 26 = (129735, 13563306, 4693617, 1686820050) := groupStats_182_56_26
private theorem hst_g4_1_9_26 : statsWU 368 108 53 = (952560, 200227860, 66892455, 50203758780) := groupStats_368_108_53
private def ivs_g4_1_9 : List AQInterval := [⟨26, 344, 10, 1176313, 1433273, 133607649681, 130716335205, 0⟩, ⟨26, 347, 10, 1433274, 1764507, 0, 0, 0⟩, ⟨6, 157, 3, 1764508, 3660742, 44639734392, 44528749866, 0⟩, ⟨6, 157, 3, 3660743, 3893681, 0, 0, 0⟩, ⟨6, 206, 3, 3893682, 6560000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 6) || ((i == 26))
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (129735, 13563306, 4693617, 1686820050)
  | 26 => (952560, 200227860, 66892455, 50203758780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon true 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_6.symm | inr hi => subst hi; exact hpT_g4_1_26.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_9_6.symm | inr hi => subst hi; exact hst_g4_1_9_26.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_20 : statsWU 245 70 33 = (272612, 38025821, 12378805, 6344935449) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 70 33 = (45220, 2211581, 1820037, 117237049)) (by decide +kernel : tailPlate 70 33 = (1292, 59993)) (by decide +kernel)
private theorem hst_g4_1_10_26 : statsWU 367 108 53 = (949536, 199115028, 66675258, 49794236604) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 108 53 = (163296, 12383028, 10204038, 1016300124)) (by decide +kernel : tailPlate 108 53 = (3024, 217197)) (by decide +kernel)
private theorem hst_g4_1_10_37 : statsWU 296 95 46 = (586325, 100240425, 36098773, 20293651775) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 95 46 = (111625, 7436575, 6126215, 536400425)) (by decide +kernel : tailPlate 95 46 = (2350, 148379)) (by decide +kernel)
private def ivs_g4_1_10 : List AQInterval := [⟨26, 352, 10, 1307384, 1492542, 0, 0, 0⟩, ⟨20, 232, 6, 1492543, 2370552, 12577955859, 12082471275, 0⟩, ⟨37, 195, 1, 2370553, 6560000, 741183662920, 740957889020, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 20) || ((i == 26) || (((i == 37))))
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (272612, 38025821, 12378805, 6344935449)
  | 26 => (949536, 199115028, 66675258, 49794236604)
  | 37 => (586325, 100240425, 36098773, 20293651775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon true 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_26.symm | inr hi => subst hi; exact hpT_g4_1_37.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_10_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_26.symm | inr hi => subst hi; exact hst_g4_1_10_37.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_37 : statsWU 295 95 46 = (583975, 99544825, 35950394, 20087754175) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 95 46 = (111625, 7436575, 6126215, 536400425)) (by decide +kernel : tailPlate 95 46 = (2350, 148379)) (by decide +kernel)
private theorem hst_g4_1_11_41 : statsWU 373 117 58 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100)) (by decide +kernel : tailPlate 117 58 = (3540, 275530)) (by decide +kernel)
private def ivs_g4_1_11 : List AQInterval := [⟨41, 365, 10, 1438455, 1582216, 0, 0, 0⟩, ⟨37, 293, 8, 1582217, 2248240, 0, 0, 0⟩, ⟨37, 204, 1, 2248241, 6560000, 825215637480, 824969338680, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 37) || (((i == 41)))
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 37 => (583975, 99544825, 35950394, 20087754175)
  | 41 => (1116870, 239920550, 84841410, 61131379720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon true 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_37.symm | inr hi => subst hi; exact hpT_g4_1_41.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_11_37.symm | inr hi => subst hi; exact hst_g4_1_11_41.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_34 : statsWU 243 76 35 = (311472, 43569162, 15300768, 7235528958) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 35 = (57456, 3053610, 2508240, 175873950)) (by decide +kernel : tailPlate 76 35 = (1512, 76146)) (by decide +kernel)
private theorem hst_g4_1_12_37 : statsWU 294 95 46 = (581625, 98851575, 35802015, 19883245425) := groupStats_294_95_46
private theorem hst_g4_1_12_42 : statsWU 372 124 61 = (1234048, 266476000, 99174487, 67895085984) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 124 61 = (246016, 21444064, 17669566, 2022333856)) (by decide +kernel : tailPlate 124 61 = (3968, 327329)) (by decide +kernel)
private def ivs_g4_1_12 : List AQInterval := [⟨42, 370, 10, 1569526, 1622713, 142542866616, 138824038591, 0⟩, ⟨42, 373, 10, 1622714, 1720306, 0, 0, 0⟩, ⟨34, 240, 6, 1720307, 2576525, 18993766739, 18422405530, 0⟩, ⟨37, 198, 1, 2576526, 6560000, 739942057832, 739714418032, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 34) || ((i == 37) || (((i == 42))))
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (311472, 43569162, 15300768, 7235528958)
  | 37 => (581625, 98851575, 35802015, 19883245425)
  | 42 => (1234048, 266476000, 99174487, 67895085984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon true 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_34.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_37.symm | inr hi => subst hi; exact hpT_g4_1_42.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_12_34.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_37.symm | inr hi => subst hi; exact hst_g4_1_12_42.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_9 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) := groupStats_178_67_31
private theorem hst_g4_1_13_30 : statsWU 347 118 58 = (1040111, 210062833, 79480788, 49974781859) := groupStats_347_118_58
private def ivs_g4_1_13 : List AQInterval := [⟨30, 355, 9, 1700597, 2296685, 113685795209, 110814484372, 0⟩, ⟨30, 355, 9, 2296686, 2367304, 0, 0, 0⟩, ⟨9, 155, 2, 2367305, 5515887, 123634959805, 123524263898, 0⟩, ⟨9, 152, 2, 5515888, 6114343, 0, 0, 0⟩, ⟨9, 209, 3, 6114344, 6560000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 9) || ((i == 30))
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (172272, 18099808, 7411568, 2222649200)
  | 30 => (1040111, 210062833, 79480788, 49974781859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon true 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => subst hi; exact hpT_g4_1_30.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_13_9.symm | inr hi => subst hi; exact hst_g4_1_13_30.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_31 : statsWU 275 96 47 = (547200, 87892600, 33963728, 16597013000) := groupStats_275_96_47
private def ivs_g4_1_14 : List AQInterval := [⟨31, 285, 7, 1831668, 2684314, 5632260462, 4464564759, 0⟩, ⟨31, 287, 7, 2684315, 2736565, 0, 0, 0⟩, ⟨31, 223, 2, 2736566, 6179972, 567820070244, 567459911844, 0⟩, ⟨31, 220, 2, 6179973, 6560000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 31)
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 31 => (547200, 87892600, 33963728, 16597013000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon true 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_31.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_14_31.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_0 : statsWU 290 96 46 = (582471, 97957400, 36192115, 19456480960) := groupStats_290_96_46
private theorem hst_g4_1_15_29 : statsWU 362 124 61 = (1194368, 251893600, 95901197, 62535726624) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 124 61 = (246016, 21444064, 17669566, 2022333856)) (by decide +kernel : tailPlate 124 61 = (3968, 327329)) (by decide +kernel)
private def ivs_g4_1_15 : List AQInterval := [⟨29, 384, 9, 1962739, 2653836, 0, 0, 0⟩, ⟨0, 295, 5, 2653837, 3672846, 74993087730, 74145212448, 0⟩, ⟨0, 235, 2, 3672847, 6560000, 0, 0, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 0) || (((i == 29)))
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (582471, 97957400, 36192115, 19456480960)
  | 29 => (1194368, 251893600, 95901197, 62535726624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon true 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_29.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_15_0.symm | inr hi => subst hi; exact hst_g4_1_15_29.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_0 : statsWU 289 96 46 = (580074, 97262270, 36039224, 19254893260) := groupStats_289_96_46
private def ivs_g4_1_16 : List AQInterval := [⟨0, 308, 7, 2093810, 2211077, 985575828, 0, 0⟩, ⟨0, 294, 6, 2211078, 2794668, 101446965207, 100388366295, 0⟩, ⟨0, 297, 6, 2794669, 2962616, 0, 0, 0⟩, ⟨0, 260, 3, 2962617, 4360002, 392504394720, 391977203334, 0⟩, ⟨0, 260, 3, 4360003, 4949342, 0, 0, 0⟩, ⟨0, 333, 4, 4949343, 6560000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (580074, 97262270, 36039224, 19254893260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon true 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_9 : statsWU 174 67 31 = (167536, 17263904, 7201328, 2075106224) := groupStats_174_67_31
private def ivs_g4_1_17 : List AQInterval := [⟨9, 191, 4, 2224881, 3628399, 15410642855, 15187544338, 0⟩, ⟨9, 192, 4, 3628400, 3765274, 0, 0, 0⟩, ⟨9, 161, 2, 3765275, 6560000, 0, 0, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 9)
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (167536, 17263904, 7201328, 2075106224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon true 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_9.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_17_9.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_0 : statsWU 287 96 46 = (575280, 95879201, 35733442, 18855876655) := groupStats_287_96_46
private def ivs_g4_1_18 : List AQInterval := [⟨0, 303, 6, 2355952, 3012366, 57952519426, 56881141481, 0⟩, ⟨0, 304, 6, 3012367, 3098643, 0, 0, 0⟩, ⟨0, 288, 4, 3098644, 4311256, 218999894723, 218295729868, 0⟩, ⟨0, 285, 4, 4311257, 4358800, 0, 0, 0⟩, ⟨0, 285, 3, 4358801, 6560000, 0, 0, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (575280, 95879201, 35733442, 18855876655)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon true 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_1 : statsWU 191 67 30 = (186713, 20840587, 8033526, 2735682947) := groupStats_191_67_30
private def ivs_g4_1_19 : List AQInterval := [⟨1, 209, 4, 2487023, 2939600, 27448971434, 27196025266, 0⟩, ⟨1, 209, 4, 2939601, 3061831, 0, 0, 0⟩, ⟨1, 204, 3, 3061832, 4126180, 33449153484, 33267736791, 0⟩, ⟨1, 203, 3, 4126181, 4169627, 0, 0, 0⟩, ⟨1, 197, 2, 4169628, 6560000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186713, 20840587, 8033526, 2735682947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon true 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_19_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_1 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) := groupStats_190_67_30
private def ivs_g4_1_20 : List AQInterval := [⟨1, 214, 4, 2618094, 3203069, 0, 0, 0⟩, ⟨1, 215, 4, 3203070, 3239335, 0, 0, 0⟩, ⟨1, 209, 3, 3239336, 4397040, 23487545756, 23304296908, 0⟩, ⟨1, 208, 3, 4397041, 4422749, 0, 0, 0⟩, ⟨1, 198, 2, 4422750, 6560000, 0, 0, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185535, 20615589, 7981353, 2692708329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon true 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_20_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_1 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) := groupStats_189_67_30
private def ivs_g4_1_21 : List AQInterval := [⟨1, 218, 4, 2749165, 3247718, 0, 0, 0⟩, ⟨1, 207, 3, 3247719, 4339525, 0, 0, 0⟩, ⟨1, 209, 3, 4339526, 4449291, 0, 0, 0⟩, ⟨1, 199, 2, 4449292, 6560000, 0, 0, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184357, 20391769, 7929180, 2650182529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon true 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_21_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_0 : statsWU 283 96 46 = (565692, 93141827, 35121878, 18074344393) := groupStats_283_96_46
private def ivs_g4_1_22 : List AQInterval := [⟨0, 302, 5, 2880236, 3661256, 104100197951, 103213069294, 0⟩, ⟨0, 302, 5, 3661257, 3767312, 0, 0, 0⟩, ⟨0, 275, 3, 3767313, 5175613, 287205171402, 286681786452, 0⟩, ⟨0, 275, 3, 5175614, 5532688, 0, 0, 0⟩, ⟨0, 343, 4, 5532689, 6560000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (565692, 93141827, 35121878, 18074344393)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon true 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_2 : statsWU 277 89 42 = (481944, 77115512, 27760886, 14611971728) := groupStats_277_89_42
private def ivs_g4_1_23 : List AQInterval := [⟨2, 298, 5, 3011307, 3538304, 55489298496, 54727517031, 0⟩, ⟨2, 299, 5, 3538305, 3665062, 0, 0, 0⟩, ⟨2, 298, 4, 3665063, 4898832, 19748945892, 19169214732, 0⟩, ⟨2, 298, 4, 4898833, 4920256, 0, 0, 0⟩, ⟨2, 289, 3, 4920257, 6560000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481944, 77115512, 27760886, 14611971728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon true 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_23_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_2 : statsWU 276 89 42 = (479880, 76543784, 27638938, 14453603072) := groupStats_276_89_42
private def ivs_g4_1_24 : List AQInterval := [⟨2, 306, 5, 3142378, 3801846, 26199665171, 25428287422, 0⟩, ⟨2, 306, 5, 3801847, 3849349, 0, 0, 0⟩, ⟨2, 272, 3, 3849350, 5142514, 190328553174, 189889350486, 0⟩, ⟨2, 272, 3, 5142515, 5375280, 0, 0, 0⟩, ⟨2, 290, 3, 5375281, 6560000, 0, 0, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479880, 76543784, 27638938, 14453603072)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon true 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_2 : statsWU 275 89 42 = (477816, 75974120, 27516990, 14296375808) := groupStats_275_89_42
private def ivs_g4_1_25 : List AQInterval := [⟨2, 309, 5, 3273449, 3877386, 0, 0, 0⟩, ⟨2, 310, 5, 3877387, 3909300, 0, 0, 0⟩, ⟨2, 274, 3, 3909301, 5212938, 200082139710, 199636381758, 0⟩, ⟨2, 274, 3, 5212939, 5482208, 0, 0, 0⟩, ⟨2, 291, 3, 5482209, 6560000, 0, 0, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477816, 75974120, 27516990, 14296375808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon true 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_1 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) := groupStats_184_67_30
private def ivs_g4_1_26 : List AQInterval := [⟨1, 214, 3, 3404520, 4394422, 32316326681, 32124409735, 0⟩, ⟨1, 213, 3, 4394423, 4499563, 0, 0, 0⟩, ⟨1, 202, 2, 4499564, 6539898, 0, 0, 0⟩, ⟨1, 203, 2, 6539899, 6560000, 0, 0, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178467, 19290339, 7668315, 2444203339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon true 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_1 : statsWU 183 67 30 = (177289, 19073587, 7616142, 2404320971) := groupStats_183_67_30
private def ivs_g4_1_27 : List AQInterval := [⟨1, 215, 3, 3535591, 4563951, 0, 0, 0⟩, ⟨1, 217, 3, 4563952, 4662831, 0, 0, 0⟩, ⟨1, 203, 2, 4662832, 6560000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177289, 19073587, 7616142, 2404320971)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon true 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_2 : statsWU 272 89 42 = (471624, 74277512, 27151146, 13831501088) := groupStats_272_89_42
private def ivs_g4_1_28 : List AQInterval := [⟨2, 291, 4, 3666662, 4280492, 89793736922, 89201754739, 0⟩, ⟨2, 293, 4, 4280493, 4511389, 0, 0, 0⟩, ⟨2, 290, 3, 4511390, 6134910, 155013292606, 154554425714, 0⟩, ⟨2, 287, 3, 6134911, 6231090, 0, 0, 0⟩, ⟨2, 297, 3, 6231091, 6560000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (471624, 74277512, 27151146, 13831501088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon true 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_29_2 : statsWU 271 89 42 = (469560, 73716104, 27029198, 13678798112) := groupStats_271_89_42
private def ivs_g4_1_29 : List AQInterval := [⟨2, 299, 4, 3797733, 4632254, 73355301103, 72751138166, 0⟩, ⟨2, 300, 4, 4632255, 4796637, 0, 0, 0⟩, ⟨2, 295, 3, 4796638, 6560000, 0, 0, 0⟩]
private def mask_g4_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (469560, 73716104, 27029198, 13678798112)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_29 : checkProfileCanon true 29 4 1 ivs_g4_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_29) (mask := mask_g4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_30_2 : statsWU 270 89 42 = (467496, 73156760, 26907250, 13527215888) := groupStats_270_89_42
private def ivs_g4_1_30 : List AQInterval := [⟨2, 305, 4, 3928804, 4772493, 96593647701, 95965401156, 0⟩, ⟨2, 306, 4, 4772494, 5017852, 0, 0, 0⟩, ⟨2, 294, 3, 5017853, 6560000, 0, 0, 0⟩]
private def mask_g4_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467496, 73156760, 26907250, 13527215888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_30 : checkProfileCanon true 30 4 1 ivs_g4_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_30) (mask := mask_g4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_31_2 : statsWU 269 89 42 = (465432, 72599480, 26785302, 13376750288) := groupStats_269_89_42
private def ivs_g4_1_31 : List AQInterval := [⟨2, 307, 4, 4059875, 5013861, 0, 0, 0⟩, ⟨2, 310, 4, 5013862, 5135709, 0, 0, 0⟩, ⟨2, 295, 3, 5135710, 6560000, 0, 0, 0⟩]
private def mask_g4_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465432, 72599480, 26785302, 13376750288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_31 : checkProfileCanon true 31 4 1 ivs_g4_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_31) (mask := mask_g4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_32_2 : statsWU 268 89 42 = (463368, 72044264, 26663354, 13227397184) := groupStats_268_89_42
private def ivs_g4_1_32 : List AQInterval := [⟨2, 313, 4, 4190946, 5206511, 0, 0, 0⟩, ⟨2, 314, 4, 5206512, 5245411, 0, 0, 0⟩, ⟨2, 295, 3, 5245412, 6560000, 0, 0, 0⟩]
private def mask_g4_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463368, 72044264, 26663354, 13227397184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_32 : checkProfileCanon true 32 4 1 ivs_g4_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_32) (mask := mask_g4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_33_2 : statsWU 267 89 42 = (461304, 71491112, 26541406, 13079152448) := groupStats_267_89_42
private def ivs_g4_1_33 : List AQInterval := [⟨2, 318, 4, 4322017, 5342334, 0, 0, 0⟩, ⟨2, 319, 4, 5342335, 5376519, 0, 0, 0⟩, ⟨2, 296, 3, 5376520, 6560000, 20024532978, 19598440818, 0⟩]
private def mask_g4_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461304, 71491112, 26541406, 13079152448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_33 : checkProfileCanon true 33 4 1 ivs_g4_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_33) (mask := mask_g4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_34_2 : statsWU 266 89 42 = (459240, 70940024, 26419458, 12932011952) := groupStats_266_89_42
private def ivs_g4_1_34 : List AQInterval := [⟨2, 322, 4, 4453088, 5406125, 0, 0, 0⟩, ⟨2, 296, 3, 5406126, 6560000, 0, 0, 0⟩]
private def mask_g4_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459240, 70940024, 26419458, 12932011952)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_34 : checkProfileCanon true 34 4 1 ivs_g4_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_34) (mask := mask_g4_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_35_2 : statsWU 265 89 42 = (457176, 70391000, 26297510, 12785971568) := groupStats_265_89_42
private def ivs_g4_1_35 : List AQInterval := [⟨2, 324, 4, 4584159, 5339496, 0, 0, 0⟩, ⟨2, 297, 3, 5339497, 6560000, 0, 0, 0⟩]
private def mask_g4_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457176, 70391000, 26297510, 12785971568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_35 : checkProfileCanon true 35 4 1 ivs_g4_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_35) (mask := mask_g4_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_36_2 : statsWU 264 89 42 = (455112, 69844040, 26175562, 12641027168) := groupStats_264_89_42
private def ivs_g4_1_36 : List AQInterval := [⟨2, 287, 3, 4715230, 5651542, 140030912783, 139581914914, 0⟩, ⟨2, 288, 3, 5651543, 5987057, 0, 0, 0⟩, ⟨2, 298, 3, 5987058, 6560000, 0, 0, 0⟩]
private def mask_g4_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455112, 69844040, 26175562, 12641027168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_36 : checkProfileCanon true 36 4 1 ivs_g4_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_36) (mask := mask_g4_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_37_2 : statsWU 263 89 42 = (453048, 69299144, 26053614, 12497174624) := groupStats_263_89_42
private def ivs_g4_1_37 : List AQInterval := [⟨2, 293, 3, 4846301, 6002894, 127778092606, 127322604581, 0⟩, ⟨2, 293, 3, 6002895, 6270568, 0, 0, 0⟩, ⟨2, 298, 3, 6270569, 6560000, 0, 0, 0⟩]
private def mask_g4_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (453048, 69299144, 26053614, 12497174624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_37 : checkProfileCanon true 37 4 1 ivs_g4_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_37) (mask := mask_g4_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_38_2 : statsWU 262 89 42 = (450984, 68756312, 25931666, 12354409808) := groupStats_262_89_42
private def ivs_g4_1_38 : List AQInterval := [⟨2, 298, 3, 4977372, 6166539, 150251659091, 149780077480, 0⟩, ⟨2, 298, 3, 6166540, 6531880, 0, 0, 0⟩, ⟨2, 299, 3, 6531881, 6560000, 0, 0, 0⟩]
private def mask_g4_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (450984, 68756312, 25931666, 12354409808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_38 : checkProfileCanon true 38 4 1 ivs_g4_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_38) (mask := mask_g4_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_39_2 : statsWU 261 89 42 = (448920, 68215544, 25809718, 12212728592) := groupStats_261_89_42
private def ivs_g4_1_39 : List AQInterval := [⟨2, 303, 3, 5108443, 6435295, 132664445748, 132189748878, 0⟩, ⟨2, 302, 3, 6435296, 6560000, 0, 0, 0⟩]
private def mask_g4_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (448920, 68215544, 25809718, 12212728592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_39 : checkProfileCanon true 39 4 1 ivs_g4_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_39) (mask := mask_g4_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_40_2 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) := groupStats_260_89_42
private def ivs_g4_1_40 : List AQInterval := [⟨2, 300, 3, 5239514, 6560000, 0, 0, 0⟩]
private def mask_g4_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (446856, 67676840, 25687770, 12072126848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_40 : checkProfileCanon true 40 4 1 ivs_g4_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_40) (mask := mask_g4_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_41_2 : statsWU 259 89 42 = (444792, 67140200, 25565822, 11932600448) := groupStats_259_89_42
private def ivs_g4_1_41 : List AQInterval := [⟨2, 301, 3, 5370585, 6560000, 0, 0, 0⟩]
private def mask_g4_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444792, 67140200, 25565822, 11932600448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_41 : checkProfileCanon true 41 4 1 ivs_g4_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_41) (mask := mask_g4_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_41_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_42_2 : statsWU 258 89 42 = (442728, 66605624, 25443874, 11794145264) := groupStats_258_89_42
private def ivs_g4_1_42 : List AQInterval := [⟨2, 302, 3, 5501656, 6560000, 0, 0, 0⟩]
private def mask_g4_1_42 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442728, 66605624, 25443874, 11794145264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_42 : checkProfileCanon true 42 4 1 ivs_g4_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_42) (mask := mask_g4_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_42_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_43_2 : statsWU 257 89 42 = (440664, 66073112, 25321926, 11656757168) := groupStats_257_89_42
private def ivs_g4_1_43 : List AQInterval := [⟨2, 303, 3, 5632727, 6560000, 12296506054, 11860683821, 0⟩]
private def mask_g4_1_43 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440664, 66073112, 25321926, 11656757168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_43 : checkProfileCanon true 43 4 1 ivs_g4_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_43) (mask := mask_g4_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_43_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_44_2 : statsWU 256 89 42 = (438600, 65542664, 25199978, 11520432032) := groupStats_256_89_42
private def ivs_g4_1_44 : List AQInterval := [⟨2, 304, 3, 5763798, 6560000, 0, 0, 0⟩]
private def mask_g4_1_44 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438600, 65542664, 25199978, 11520432032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_44 : checkProfileCanon true 44 4 1 ivs_g4_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_44) (mask := mask_g4_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_44_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_45_2 : statsWU 255 89 42 = (436536, 65014280, 25078030, 11385165728) := groupStats_255_89_42
private def ivs_g4_1_45 : List AQInterval := [⟨2, 305, 3, 5894869, 6560000, 0, 0, 0⟩]
private def mask_g4_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436536, 65014280, 25078030, 11385165728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_45 : checkProfileCanon true 45 4 1 ivs_g4_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_45) (mask := mask_g4_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_46_2 : statsWU 254 89 42 = (434472, 64487960, 24956082, 11250954128) := groupStats_254_89_42
private def ivs_g4_1_46 : List AQInterval := [⟨2, 306, 3, 6025940, 6560000, 0, 0, 0⟩]
private def mask_g4_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434472, 64487960, 24956082, 11250954128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_46 : checkProfileCanon true 46 4 1 ivs_g4_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_46) (mask := mask_g4_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g4_1_3, hpr_g4_1_3⟩
  | 4 => exact ⟨ivs_g4_1_4, hpr_g4_1_4⟩
  | 5 => exact ⟨ivs_g4_1_5, hpr_g4_1_5⟩
  | 6 => exact ⟨ivs_g4_1_6, hpr_g4_1_6⟩
  | 7 => exact ⟨ivs_g4_1_7, hpr_g4_1_7⟩
  | 8 => exact ⟨ivs_g4_1_8, hpr_g4_1_8⟩
  | 9 => exact ⟨ivs_g4_1_9, hpr_g4_1_9⟩
  | 10 => exact ⟨ivs_g4_1_10, hpr_g4_1_10⟩
  | 11 => exact ⟨ivs_g4_1_11, hpr_g4_1_11⟩
  | 12 => exact ⟨ivs_g4_1_12, hpr_g4_1_12⟩
  | 13 => exact ⟨ivs_g4_1_13, hpr_g4_1_13⟩
  | 14 => exact ⟨ivs_g4_1_14, hpr_g4_1_14⟩
  | 15 => exact ⟨ivs_g4_1_15, hpr_g4_1_15⟩
  | 16 => exact ⟨ivs_g4_1_16, hpr_g4_1_16⟩
  | 17 => exact ⟨ivs_g4_1_17, hpr_g4_1_17⟩
  | 18 => exact ⟨ivs_g4_1_18, hpr_g4_1_18⟩
  | 19 => exact ⟨ivs_g4_1_19, hpr_g4_1_19⟩
  | 20 => exact ⟨ivs_g4_1_20, hpr_g4_1_20⟩
  | 21 => exact ⟨ivs_g4_1_21, hpr_g4_1_21⟩
  | 22 => exact ⟨ivs_g4_1_22, hpr_g4_1_22⟩
  | 23 => exact ⟨ivs_g4_1_23, hpr_g4_1_23⟩
  | 24 => exact ⟨ivs_g4_1_24, hpr_g4_1_24⟩
  | 25 => exact ⟨ivs_g4_1_25, hpr_g4_1_25⟩
  | 26 => exact ⟨ivs_g4_1_26, hpr_g4_1_26⟩
  | 27 => exact ⟨ivs_g4_1_27, hpr_g4_1_27⟩
  | 28 => exact ⟨ivs_g4_1_28, hpr_g4_1_28⟩
  | 29 => exact ⟨ivs_g4_1_29, hpr_g4_1_29⟩
  | 30 => exact ⟨ivs_g4_1_30, hpr_g4_1_30⟩
  | 31 => exact ⟨ivs_g4_1_31, hpr_g4_1_31⟩
  | 32 => exact ⟨ivs_g4_1_32, hpr_g4_1_32⟩
  | 33 => exact ⟨ivs_g4_1_33, hpr_g4_1_33⟩
  | 34 => exact ⟨ivs_g4_1_34, hpr_g4_1_34⟩
  | 35 => exact ⟨ivs_g4_1_35, hpr_g4_1_35⟩
  | 36 => exact ⟨ivs_g4_1_36, hpr_g4_1_36⟩
  | 37 => exact ⟨ivs_g4_1_37, hpr_g4_1_37⟩
  | 38 => exact ⟨ivs_g4_1_38, hpr_g4_1_38⟩
  | 39 => exact ⟨ivs_g4_1_39, hpr_g4_1_39⟩
  | 40 => exact ⟨ivs_g4_1_40, hpr_g4_1_40⟩
  | 41 => exact ⟨ivs_g4_1_41, hpr_g4_1_41⟩
  | 42 => exact ⟨ivs_g4_1_42, hpr_g4_1_42⟩
  | 43 => exact ⟨ivs_g4_1_43, hpr_g4_1_43⟩
  | 44 => exact ⟨ivs_g4_1_44, hpr_g4_1_44⟩
  | 45 => exact ⟨ivs_g4_1_45, hpr_g4_1_45⟩
  | 46 => exact ⟨ivs_g4_1_46, hpr_g4_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
