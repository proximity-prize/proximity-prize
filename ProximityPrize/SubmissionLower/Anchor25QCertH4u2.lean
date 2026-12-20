import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g4_2_0 := baseRank_96_45
private abbrev pT_g4_2_0 := tailRank_96_45
private theorem hpT_g4_2_0 : buildWUTables 96 45 = (pB_g4_2_0, pT_g4_2_0) := rank_eq_96_45
private abbrev pB_g4_2_1 := baseRank_67_29
private abbrev pT_g4_2_1 := tailRank_67_29
private theorem hpT_g4_2_1 : buildWUTables 67 29 = (pB_g4_2_1, pT_g4_2_1) := rank_eq_67_29
private abbrev pB_g4_2_2 := baseRank_89_41
private abbrev pT_g4_2_2 := tailRank_89_41
private theorem hpT_g4_2_2 : buildWUTables 89 41 = (pB_g4_2_2, pT_g4_2_2) := rank_eq_89_41
private abbrev pB_g4_2_3 := baseRank_69_34
private abbrev pT_g4_2_3 := tailRank_69_34
private theorem hpT_g4_2_3 : buildWUTables 69 34 = (pB_g4_2_3, pT_g4_2_3) := rank_eq_69_34
private abbrev pB_g4_2_5 := baseRank_66_32
private abbrev pT_g4_2_5 := tailRank_66_32
private theorem hpT_g4_2_5 : buildWUTables 66 32 = (pB_g4_2_5, pT_g4_2_5) := rank_eq_66_32
private abbrev pB_g4_2_6 := baseRank_56_25
private abbrev pT_g4_2_6 := tailRank_56_25
private theorem hpT_g4_2_6 : buildWUTables 56 25 = (pB_g4_2_6, pT_g4_2_6) := rank_eq_56_25
private abbrev pB_g4_2_7 := baseRank_79_36
private abbrev pT_g4_2_7 := tailRank_79_36
private theorem hpT_g4_2_7 : buildWUTables 79 36 = (pB_g4_2_7, pT_g4_2_7) := rank_eq_79_36
private abbrev pB_g4_2_9 := baseRank_67_30
private abbrev pT_g4_2_9 := tailRank_67_30
private theorem hpT_g4_2_9 : buildWUTables 67 30 = (pB_g4_2_9, pT_g4_2_9) := rank_eq_67_30
private abbrev pB_g4_2_15 := baseRank_62_28
private abbrev pT_g4_2_15 := tailRank_62_28
private theorem hpT_g4_2_15 : buildWUTables 62 28 = (pB_g4_2_15, pT_g4_2_15) := rank_eq_62_28
private abbrev pB_g4_2_26 := baseRank_108_52
private abbrev pT_g4_2_26 := tailRank_108_52
private theorem hpT_g4_2_26 : buildWUTables 108 52 = (pB_g4_2_26, pT_g4_2_26) := rank_eq_108_52
private abbrev pB_g4_2_27 := baseRank_100_48
private abbrev pT_g4_2_27 := tailRank_100_48
private theorem hpT_g4_2_27 : buildWUTables 100 48 = (pB_g4_2_27, pT_g4_2_27) := rank_eq_100_48
private abbrev pB_g4_2_29 := baseRank_124_60
private abbrev pT_g4_2_29 := tailRank_124_60
private theorem hpT_g4_2_29 : buildWUTables 124 60 = (pB_g4_2_29, pT_g4_2_29) := rank_eq_124_60
private abbrev pB_g4_2_30 := baseRank_118_57
private abbrev pT_g4_2_30 := tailRank_118_57
private theorem hpT_g4_2_30 : buildWUTables 118 57 = (pB_g4_2_30, pT_g4_2_30) := rank_eq_118_57
private abbrev pB_g4_2_31 := baseRank_96_46
private abbrev pT_g4_2_31 := tailRank_96_46
private theorem hpT_g4_2_31 : buildWUTables 96 46 = (pB_g4_2_31, pT_g4_2_31) := rank_eq_96_46
private abbrev pB_g4_2_32 := baseRank_95_45
private abbrev pT_g4_2_32 := tailRank_95_45
private theorem hpT_g4_2_32 : buildWUTables 95 45 = (pB_g4_2_32, pT_g4_2_32) := rank_eq_95_45
private abbrev pB_g4_2_33 := baseRank_119_55
private abbrev pT_g4_2_33 := tailRank_119_55
private theorem hpT_g4_2_33 : buildWUTables 119 55 = (pB_g4_2_33, pT_g4_2_33) := rank_eq_119_55
private abbrev pB_g4_2_34 := baseRank_76_34
private abbrev pT_g4_2_34 := tailRank_76_34
private theorem hpT_g4_2_34 : buildWUTables 76 34 = (pB_g4_2_34, pT_g4_2_34) := rank_eq_76_34
private abbrev pB_g4_2_16 := baseRank_80_36
private abbrev pT_g4_2_16 := tailRank_80_36
private theorem hpT_g4_2_16 : buildWUTables 80 36 = (pB_g4_2_16, pT_g4_2_16) := rank_eq_80_36
private abbrev pB_g4_2_37 := baseRank_95_45
private abbrev pT_g4_2_37 := tailRank_95_45
private theorem hpT_g4_2_37 : buildWUTables 95 45 = (pB_g4_2_37, pT_g4_2_37) := rank_eq_95_45
private abbrev pB_g4_2_42 := baseRank_124_60
private abbrev pT_g4_2_42 := tailRank_124_60
private theorem hpT_g4_2_42 : buildWUTables 124 60 = (pB_g4_2_42, pT_g4_2_42) := rank_eq_124_60
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 16 => (pB_g4_2_16, pT_g4_2_16)
  | 37 => (pB_g4_2_37, pT_g4_2_37)
  | 42 => (pB_g4_2_42, pT_g4_2_42)
  | 0 => (pB_g4_2_0, pT_g4_2_0)
  | 1 => (pB_g4_2_1, pT_g4_2_1)
  | 2 => (pB_g4_2_2, pT_g4_2_2)
  | 3 => (pB_g4_2_3, pT_g4_2_3)
  | 5 => (pB_g4_2_5, pT_g4_2_5)
  | 6 => (pB_g4_2_6, pT_g4_2_6)
  | 7 => (pB_g4_2_7, pT_g4_2_7)
  | 9 => (pB_g4_2_9, pT_g4_2_9)
  | 15 => (pB_g4_2_15, pT_g4_2_15)
  | 26 => (pB_g4_2_26, pT_g4_2_26)
  | 27 => (pB_g4_2_27, pT_g4_2_27)
  | 29 => (pB_g4_2_29, pT_g4_2_29)
  | 30 => (pB_g4_2_30, pT_g4_2_30)
  | 31 => (pB_g4_2_31, pT_g4_2_31)
  | 32 => (pB_g4_2_32, pT_g4_2_32)
  | 33 => (pB_g4_2_33, pT_g4_2_33)
  | 34 => (pB_g4_2_34, pT_g4_2_34)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_2 : statsWU 298 89 41 = (523761, 89337094, 30189726, 18155662966) := groupStats_298_89_41
private def ivs_g4_2_2 : List AQInterval := [⟨2, 244, 11, 258816, 670047, 0, 0, 0⟩, ⟨2, 246, 11, 670048, 697693, 0, 0, 0⟩, ⟨2, 252, 9, 697694, 1150093, 0, 0, 0⟩, ⟨2, 254, 9, 1150094, 1191007, 0, 0, 0⟩, ⟨2, 213, 2, 1191008, 6560000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (523761, 89337094, 30189726, 18155662966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon true 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_2_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_2 : statsWU 297 89 41 = (521703, 88723810, 30068297, 17972904334) := groupStats_297_89_41
private theorem hst_g4_2_3_5 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) := groupStats_256_66_32
private def ivs_g4_2_3 : List AQInterval := [⟨5, 213, 8, 389887, 1108223, 0, 0, 0⟩, ⟨2, 207, 1, 1108224, 6560000, 866246053302, 866000945502, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 2) || (((i == 5)))
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (521703, 88723810, 30068297, 17972904334)
  | 5 => (258720, 37273775, 11114334, 6476679055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon true 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_3_2.symm | inr hi => subst hi; exact hst_g4_2_3_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_2 : statsWU 296 89 41 = (519645, 88112584, 29946868, 17791370212) := groupStats_296_89_41
private def ivs_g4_2_4 : List AQInterval := [⟨2, 255, 10, 520958, 947524, 0, 0, 0⟩, ⟨2, 258, 10, 947525, 993102, 0, 0, 0⟩, ⟨2, 263, 8, 993103, 1509927, 110809695474, 109563450939, 0⟩, ⟨2, 263, 8, 1509928, 1564687, 0, 0, 0⟩, ⟨2, 216, 2, 1564688, 6560000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (519645, 88112584, 29946868, 17791370212)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon true 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_4_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_5 : statsWU 254 66 32 = (256410, 36683570, 11013112, 6325881100) := groupStats_254_66_32
private def ivs_g4_2_5 : List AQInterval := [⟨5, 217, 7, 652029, 955558, 44270567796, 43696490313, 0⟩, ⟨5, 220, 7, 955559, 1614748, 0, 0, 0⟩, ⟨5, 184, 2, 1614749, 6560000, 0, 0, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (256410, 36683570, 11013112, 6325881100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon true 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_5_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_5 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) := groupStats_253_66_32
private def ivs_g4_2_6 : List AQInterval := [⟨5, 224, 7, 783100, 1613498, 0, 0, 0⟩, ⟨5, 225, 7, 1613499, 1634034, 0, 0, 0⟩, ⟨5, 185, 2, 1634035, 6560000, 0, 0, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (255255, 36390200, 10962501, 6251365120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon true 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_6_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_3 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_34
private def ivs_g4_2_7 : List AQInterval := [⟨3, 236, 7, 914171, 1726668, 10155210538, 9522934046, 0⟩, ⟨3, 236, 7, 1726669, 1764964, 0, 0, 0⟩, ⟨3, 184, 1, 1764965, 6560000, 433244605269, 433113547629, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 3)
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (287910, 42550410, 12931380, 7571389560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon true 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_3.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_7_3.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_6 : statsWU 183 56 25 = (129792, 13634192, 4682548, 1704587248) := groupStats_183_56_25
private theorem hst_g4_2_8_32 : statsWU 326 95 45 = (655707, 121992391, 40445615, 27093438271) := groupStats_326_95_45
private def ivs_g4_2_8 : List AQInterval := [⟨32, 298, 9, 1045242, 1078630, 125836734063, 124011871953, 0⟩, ⟨32, 300, 9, 1078631, 1636979, 12972092844, 11221195407, 0⟩, ⟨6, 156, 3, 1636980, 3556961, 52966128680, 52851843496, 0⟩, ⟨6, 156, 3, 3556962, 3848764, 0, 0, 0⟩, ⟨6, 206, 3, 3848765, 6560000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 6) || ((i == 32))
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (129792, 13634192, 4682548, 1704587248)
  | 32 => (655707, 121992391, 40445615, 27093438271)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon true 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_6.symm | inr hi => subst hi; exact hpT_g4_2_32.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_8_6.symm | inr hi => subst hi; exact hst_g4_2_8_32.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_6 : statsWU 182 56 25 = (128960, 13481936, 4651777, 1676724400) := groupStats_182_56_25
private theorem hst_g4_2_9_26 : statsWU 368 108 52 = (951615, 200028466, 66791342, 50153872652) := groupStats_368_108_52
private def ivs_g4_2_9 : List AQInterval := [⟨26, 344, 10, 1176313, 1349683, 103976949681, 101088504324, 0⟩, ⟨26, 347, 10, 1349684, 1741762, 0, 0, 0⟩, ⟨6, 158, 3, 1741763, 3689355, 40806131536, 40694488784, 0⟩, ⟨6, 158, 3, 3689356, 3907519, 0, 0, 0⟩, ⟨6, 208, 3, 3907520, 6560000, 0, 0, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 6) || ((i == 26))
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (128960, 13481936, 4651777, 1676724400)
  | 26 => (951615, 200028466, 66791342, 50153872652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon true 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_6.symm | inr hi => subst hi; exact hpT_g4_2_26.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_9_6.symm | inr hi => subst hi; exact hst_g4_2_9_26.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_15 : statsWU 181 62 28 = (153265, 16158800, 6109285, 2007964350) := groupStats_181_62_28
private theorem hst_g4_2_10_27 : statsWU 336 100 48 = (745339, 143286878, 48402788, 32823347956) := groupStats_336_100_48
private def ivs_g4_2_10 : List AQInterval := [⟨27, 323, 9, 1307384, 1836051, 21929851835, 19883906380, 0⟩, ⟨27, 323, 9, 1836052, 1865879, 0, 0, 0⟩, ⟨15, 160, 3, 1865880, 3879538, 41855690310, 41727550620, 0⟩, ⟨15, 162, 3, 3879539, 4181293, 0, 0, 0⟩, ⟨15, 207, 3, 4181294, 6560000, 0, 0, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 15) || ((i == 27))
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (153265, 16158800, 6109285, 2007964350)
  | 27 => (745339, 143286878, 48402788, 32823347956)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon true 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_15.symm | inr hi => subst hi; exact hpT_g4_2_27.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_10_15.symm | inr hi => subst hi; exact hst_g4_2_10_27.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_33 : statsWU 373 119 55 = (1144780, 246442560, 88161360, 62838639500) := groupStats_373_119_55
private theorem hst_g4_2_11_34 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) := groupStats_244_76_34
private def ivs_g4_2_11 : List AQInterval := [⟨33, 366, 10, 1438455, 1576471, 0, 0, 0⟩, ⟨33, 367, 10, 1576472, 1593925, 4670218540, 1262936662, 0⟩, ⟨34, 235, 6, 1593926, 2394168, 33169756851, 32592711396, 0⟩, ⟨34, 235, 6, 2394169, 2471198, 0, 0, 0⟩, ⟨34, 191, 2, 2471199, 6560000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 33) || ((i == 34))
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 33 => (1144780, 246442560, 88161360, 62838639500)
  | 34 => (311535, 43733795, 15271165, 7291566975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon true 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_33.symm | inr hi => subst hi; exact hpT_g4_2_34.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_11_33.symm | inr hi => subst hi; exact hst_g4_2_11_34.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_16 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) := groupStats_255_80_36
private theorem hst_g4_2_12_37 : statsWU 294 95 45 = (580635, 98682535, 35709455, 19849328095) := groupStats_294_95_45
private theorem hst_g4_2_12_42 : statsWU 372 124 60 = (1233115, 266273540, 99059730, 67843632090) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 124 60 = (245830, 21426860, 17646690, 2020682950)) (by decide +kernel : tailPlate 124 60 = (3965, 326960)) (by decide +kernel)
private def ivs_g4_2_12 : List AQInterval := [⟨42, 370, 10, 1569526, 1619530, 112743866616, 109027855306, 0⟩, ⟨42, 373, 10, 1619531, 1709341, 0, 0, 0⟩, ⟨16, 248, 6, 1709342, 2576371, 34833556103, 34176607252, 0⟩, ⟨37, 198, 1, 2576372, 6560000, 736818857832, 736591605504, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 16) || ((i == 37) || (((i == 42))))
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (359640, 52811580, 18566304, 9204077820)
  | 37 => (580635, 98682535, 35709455, 19849328095)
  | 42 => (1233115, 266273540, 99059730, 67843632090)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon true 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_37.symm | inr hi => subst hi; exact hpT_g4_2_42.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_12_16.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_37.symm | inr hi => subst hi; exact hst_g4_2_12_42.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_9 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) := groupStats_178_67_30
private theorem hst_g4_2_13_30 : statsWU 347 118 57 = (1039244, 209886833, 79379351, 49933019453) := groupStats_347_118_57
private def ivs_g4_2_13 : List AQInterval := [⟨30, 355, 9, 1700597, 2284616, 88901295209, 86032384237, 0⟩, ⟨30, 355, 9, 2284617, 2349157, 0, 0, 0⟩, ⟨9, 155, 2, 2349158, 5494417, 119113359805, 119003224859, 0⟩, ⟨9, 152, 2, 5494418, 6064602, 0, 0, 0⟩, ⟨9, 210, 3, 6064603, 6560000, 0, 0, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 9) || ((i == 30))
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (171399, 18007497, 7355277, 2211346901)
  | 30 => (1039244, 209886833, 79379351, 49933019453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon true 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_9.symm | inr hi => subst hi; exact hpT_g4_2_30.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_13_9.symm | inr hi => subst hi; exact hst_g4_2_13_30.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_31 : statsWU 275 96 46 = (546516, 87782135, 33898750, 16576209805) := groupStats_275_96_46
private def ivs_g4_2_14 : List AQInterval := [⟨31, 287, 7, 1831668, 2705871, 0, 0, 0⟩, ⟨31, 288, 7, 2705872, 2728097, 0, 0, 0⟩, ⟨31, 222, 2, 2728098, 6099161, 557797675437, 557440822062, 0⟩, ⟨31, 219, 2, 6099162, 6560000, 0, 0, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 31)
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 31 => (546516, 87782135, 33898750, 16576209805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon true 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_31.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_14_31.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_0 : statsWU 290 96 45 = (581256, 97752070, 36077915, 19415801210) := groupStats_290_96_45
private theorem hst_g4_2_15_29 : statsWU 362 124 60 = (1193465, 251702165, 95790130, 62488324665) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 124 60 = (245830, 21426860, 17646690, 2020682950)) (by decide +kernel : tailPlate 124 60 = (3965, 326960)) (by decide +kernel)
private def ivs_g4_2_15 : List AQInterval := [⟨29, 384, 9, 1962739, 2620992, 0, 0, 0⟩, ⟨0, 293, 5, 2620993, 3603430, 51533913541, 50699195633, 0⟩, ⟨0, 234, 2, 3603431, 6560000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 0) || (((i == 29)))
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (581256, 97752070, 36077915, 19415801210)
  | 29 => (1193465, 251702165, 95790130, 62488324665)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon true 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_29.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_15_0.symm | inr hi => subst hi; exact hst_g4_2_15_29.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_7 : statsWU 207 79 36 = (274318, 33585640, 13903712, 4798587794) := groupStats_207_79_36
private def ivs_g4_2_16 : List AQInterval := [⟨7, 223, 5, 2093810, 3236432, 0, 0, 0⟩, ⟨7, 225, 5, 3236433, 3299356, 0, 0, 0⟩, ⟨7, 177, 2, 3299357, 6560000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 7)
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (274318, 33585640, 13903712, 4798587794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon true 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_7.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_16_7.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_0 : statsWU 288 96 45 = (576472, 96367102, 35773073, 19014851778) := groupStats_288_96_45
private theorem hst_g4_2_17_9 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) := groupStats_174_67_30
private def ivs_g4_2_17 : List AQInterval := [⟨9, 191, 4, 2224881, 3640924, 0, 0, 0⟩, ⟨0, 284, 3, 3640925, 6560000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 0) || (((i == 9)))
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (576472, 96367102, 35773073, 19014851778)
  | 9 => (166687, 17175829, 7146585, 2064551609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon true 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_9.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_17_0.symm | inr hi => subst hi; exact hst_g4_2_17_9.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_1 : statsWU 192 67 29 = (186615, 20922915, 8004715, 2760183855) := groupStats_192_67_29
private theorem hst_g4_2_18_9 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) := groupStats_173_67_30
private def ivs_g4_2_18 : List AQInterval := [⟨9, 197, 4, 2355952, 3701104, 0, 0, 0⟩, ⟨1, 168, 1, 3701105, 6560000, 231711852454, 231624529922, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 1) || (((i == 9)))
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186615, 20922915, 8004715, 2760183855)
  | 9 => (165509, 16970857, 7094412, 2028886481)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon true 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => subst hi; exact hpT_g4_2_9.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_18_1.symm | inr hi => subst hi; exact hst_g4_2_18_9.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_1 : statsWU 191 67 29 = (185445, 20698275, 7953050, 2717052975) := groupStats_191_67_29
private def ivs_g4_2_19 : List AQInterval := [⟨1, 210, 4, 2487023, 3022334, 0, 0, 0⟩, ⟨1, 211, 4, 3022335, 3060990, 0, 0, 0⟩, ⟨1, 205, 3, 3060991, 4158048, 25970749614, 25788724320, 0⟩, ⟨1, 205, 3, 4158049, 4241869, 0, 0, 0⟩, ⟨1, 198, 2, 4241870, 6560000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185445, 20698275, 7953050, 2717052975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon true 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_19_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_1 : statsWU 190 67 29 = (184275, 20474805, 7901385, 2674370205) := groupStats_190_67_29
private def ivs_g4_2_20 : List AQInterval := [⟨1, 216, 4, 2618094, 3129548, 0, 0, 0⟩, ⟨1, 205, 3, 3129549, 4204151, 3641161256, 3466528102, 0⟩, ⟨1, 206, 3, 4204152, 4267779, 0, 0, 0⟩, ⟨1, 199, 2, 4267780, 6560000, 0, 0, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184275, 20474805, 7901385, 2674370205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon true 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_20_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_0 : statsWU 284 96 45 = (566904, 93625870, 35163389, 18229476850) := groupStats_284_96_45
private def ivs_g4_2_21 : List AQInterval := [⟨0, 315, 6, 2749165, 2842594, 0, 0, 0⟩, ⟨0, 302, 5, 2842595, 3602492, 155511334590, 154592673414, 0⟩, ⟨0, 275, 3, 3602493, 5137096, 326360348120, 325822862524, 0⟩, ⟨0, 300, 3, 5137097, 6560000, 0, 0, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (566904, 93625870, 35163389, 18229476850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon true 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_21_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_0 : statsWU 283 96 45 = (564512, 92946542, 35010968, 18036547698) := groupStats_283_96_45
private def ivs_g4_2_22 : List AQInterval := [⟨0, 304, 5, 2880236, 3711492, 97424972515, 96528573908, 0⟩, ⟨0, 304, 5, 3711493, 3819911, 0, 0, 0⟩, ⟨0, 277, 3, 3819912, 5355719, 242033979172, 241519282964, 0⟩, ⟨0, 277, 3, 5355720, 5662876, 0, 0, 0⟩, ⟨0, 344, 4, 5662877, 6560000, 0, 0, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564512, 92946542, 35010968, 18036547698)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon true 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_22_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_2 : statsWU 277 89 41 = (480543, 76890310, 27639717, 14569404514) := groupStats_277_89_41
private def ivs_g4_2_23 : List AQInterval := [⟨2, 301, 5, 3011307, 3604203, 47626865171, 46852829110, 0⟩, ⟨2, 301, 5, 3604204, 3695668, 0, 0, 0⟩, ⟨2, 300, 4, 3695669, 4979222, 0, 0, 0⟩, ⟨2, 290, 3, 4979223, 6560000, 0, 0, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (480543, 76890310, 27639717, 14569404514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon true 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_2 : statsWU 276 89 41 = (478485, 76320244, 27518288, 14411496232) := groupStats_276_89_41
private def ivs_g4_2_24 : List AQInterval := [⟨2, 307, 5, 3142378, 3808275, 11386854104, 10612920469, 0⟩, ⟨2, 307, 5, 3808276, 3831127, 0, 0, 0⟩, ⟨2, 272, 3, 3831128, 5136847, 180037353174, 179599427238, 0⟩, ⟨2, 273, 3, 5136848, 5432108, 0, 0, 0⟩, ⟨2, 291, 3, 5432109, 6560000, 0, 0, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478485, 76320244, 27518288, 14411496232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon true 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_2 : statsWU 275 89 41 = (476427, 75752236, 27396859, 14254726024) := groupStats_275_89_41
private def ivs_g4_2_25 : List AQInterval := [⟨2, 306, 5, 3273449, 3696082, 0, 0, 0⟩, ⟨2, 301, 4, 3696083, 4766572, 117540847701, 116910002394, 0⟩, ⟨2, 304, 4, 4766573, 5082602, 0, 0, 0⟩, ⟨2, 292, 3, 5082603, 6560000, 0, 0, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476427, 75752236, 27396859, 14254726024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon true 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_1 : statsWU 184 67 29 = (177255, 19158555, 7591395, 2427552855) := groupStats_184_67_29
private def ivs_g4_2_26 : List AQInterval := [⟨1, 215, 3, 3404520, 4409834, 23756322916, 23563973240, 0⟩, ⟨1, 214, 3, 4409835, 4490221, 0, 0, 0⟩, ⟨1, 165, 1, 4490222, 6560000, 167795062896, 167719815516, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177255, 19158555, 7591395, 2427552855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon true 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_1 : statsWU 183 67 29 = (176085, 18943275, 7539730, 2387941335) := groupStats_183_67_29
private def ivs_g4_2_27 : List AQInterval := [⟨1, 217, 3, 3535591, 4589024, 0, 0, 0⟩, ⟨1, 218, 3, 4589025, 4633766, 0, 0, 0⟩, ⟨1, 204, 2, 4633767, 6560000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176085, 18943275, 7539730, 2387941335)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon true 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_2 : statsWU 272 89 41 = (470253, 74060560, 27032572, 13791202684) := groupStats_272_89_41
private def ivs_g4_2_28 : List AQInterval := [⟨2, 295, 4, 3666662, 4431718, 92123301103, 91516809761, 0⟩, ⟨2, 296, 4, 4431719, 4629984, 0, 0, 0⟩, ⟨2, 290, 3, 4629985, 6386187, 0, 0, 0⟩, ⟨2, 301, 3, 6386188, 6560000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (470253, 74060560, 27032572, 13791202684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon true 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_29_2 : statsWU 271 89 41 = (468195, 73500784, 26911143, 13638943612) := groupStats_271_89_41
private def ivs_g4_2_29 : List AQInterval := [⟨2, 301, 4, 3797733, 4691631, 67140883248, 66530402850, 0⟩, ⟨2, 302, 4, 4691632, 4853619, 0, 0, 0⟩, ⟨2, 294, 3, 4853620, 6560000, 0, 0, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (468195, 73500784, 26911143, 13638943612)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_29 : checkProfileCanon true 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_30_2 : statsWU 270 89 41 = (466137, 72943066, 26789714, 13487802034) := groupStats_270_89_41
private def ivs_g4_2_30 : List AQInterval := [⟨2, 306, 4, 3928804, 4787536, 85566438856, 84936048908, 0⟩, ⟨2, 307, 4, 4787537, 5022173, 0, 0, 0⟩, ⟨2, 295, 3, 5022174, 6560000, 0, 0, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (466137, 72943066, 26789714, 13487802034)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_30 : checkProfileCanon true 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_31_2 : statsWU 269 89 41 = (464079, 72387406, 26668285, 13337773834) := groupStats_269_89_41
private def ivs_g4_2_31 : List AQInterval := [⟨2, 309, 4, 4059875, 5057887, 0, 0, 0⟩, ⟨2, 311, 4, 5057888, 5135212, 0, 0, 0⟩, ⟨2, 295, 3, 5135213, 6560000, 0, 0, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464079, 72387406, 26668285, 13337773834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_31 : checkProfileCanon true 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_32_2 : statsWU 268 89 41 = (462021, 71833804, 26546856, 13188854896) := groupStats_268_89_41
private def ivs_g4_2_32 : List AQInterval := [⟨2, 314, 4, 4190946, 5196058, 0, 0, 0⟩, ⟨2, 315, 4, 5196059, 5232896, 0, 0, 0⟩, ⟨2, 296, 3, 5232897, 6560000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462021, 71833804, 26546856, 13188854896)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_32 : checkProfileCanon true 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_32_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_33_2 : statsWU 267 89 41 = (459963, 71282260, 26425427, 13041041104) := groupStats_267_89_41
private def ivs_g4_2_33 : List AQInterval := [⟨2, 319, 4, 4322017, 5312746, 0, 0, 0⟩, ⟨2, 296, 3, 5312747, 6560000, 0, 0, 0⟩]
private def mask_g4_2_33 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459963, 71282260, 26425427, 13041041104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_33 : checkProfileCanon true 33 4 2 ivs_g4_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_33) (mask := mask_g4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_33_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_34_2 : statsWU 266 89 41 = (457905, 70732774, 26303998, 12894328342) := groupStats_266_89_41
private def ivs_g4_2_34 : List AQInterval := [⟨2, 322, 4, 4453088, 5319141, 0, 0, 0⟩, ⟨2, 297, 3, 5319142, 6560000, 0, 0, 0⟩]
private def mask_g4_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457905, 70732774, 26303998, 12894328342)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_34 : checkProfileCanon true 34 4 2 ivs_g4_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_34) (mask := mask_g4_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_35_2 : statsWU 265 89 41 = (455847, 70185346, 26182569, 12748712494) := groupStats_265_89_41
private def ivs_g4_2_35 : List AQInterval := [⟨2, 280, 3, 4584159, 5185253, 136920539710, 136482617744, 0⟩, ⟨2, 281, 3, 5185254, 5496506, 0, 0, 0⟩, ⟨2, 297, 3, 5496507, 6559112, 0, 0, 0⟩, ⟨2, 298, 3, 6559113, 6560000, 0, 0, 0⟩]
private def mask_g4_2_35 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455847, 70185346, 26182569, 12748712494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_35 : checkProfileCanon true 35 4 2 ivs_g4_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_35) (mask := mask_g4_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_35_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_36_2 : statsWU 264 89 41 = (453789, 69639976, 26061140, 12604189444) := groupStats_264_89_41
private def ivs_g4_2_36 : List AQInterval := [⟨2, 289, 3, 4715230, 5746691, 138827699328, 138373509096, 0⟩, ⟨2, 289, 3, 5746692, 6029221, 0, 0, 0⟩, ⟨2, 298, 3, 6029222, 6560000, 0, 0, 0⟩]
private def mask_g4_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (453789, 69639976, 26061140, 12604189444)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_36 : checkProfileCanon true 36 4 2 ivs_g4_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_36) (mask := mask_g4_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_37_2 : statsWU 263 89 41 = (451731, 69096664, 25939711, 12460755076) := groupStats_263_89_41
private def ivs_g4_2_37 : List AQInterval := [⟨2, 294, 3, 4846301, 6040455, 121691685889, 121234286309, 0⟩, ⟨2, 295, 3, 6040456, 6365862, 0, 0, 0⟩, ⟨2, 299, 3, 6365863, 6560000, 0, 0, 0⟩]
private def mask_g4_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (451731, 69096664, 25939711, 12460755076)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_37 : checkProfileCanon true 37 4 2 ivs_g4_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_37) (mask := mask_g4_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_38_2 : statsWU 262 89 41 = (449673, 68555410, 25818282, 12318405274) := groupStats_262_89_41
private def ivs_g4_2_38 : List AQInterval := [⟨2, 299, 3, 4977372, 6196610, 143550852414, 143077451352, 0⟩, ⟨2, 299, 3, 6196611, 6559085, 0, 0, 0⟩, ⟨2, 300, 3, 6559086, 6560000, 0, 0, 0⟩]
private def mask_g4_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (449673, 68555410, 25818282, 12318405274)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_38 : checkProfileCanon true 38 4 2 ivs_g4_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_38) (mask := mask_g4_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_39_2 : statsWU 261 89 41 = (447615, 68016214, 25696853, 12177135922) := groupStats_261_89_41
private def ivs_g4_2_39 : List AQInterval := [⟨2, 304, 3, 5108443, 6461787, 125806839094, 125330351357, 0⟩, ⟨2, 303, 3, 6461788, 6560000, 0, 0, 0⟩]
private def mask_g4_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (447615, 68016214, 25696853, 12177135922)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_39 : checkProfileCanon true 39 4 2 ivs_g4_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_39) (mask := mask_g4_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_40_2 : statsWU 260 89 41 = (445557, 67479076, 25575424, 12036942904) := groupStats_260_89_41
private def ivs_g4_2_40 : List AQInterval := [⟨2, 301, 3, 5239514, 6560000, 0, 0, 0⟩]
private def mask_g4_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (445557, 67479076, 25575424, 12036942904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_40 : checkProfileCanon true 40 4 2 ivs_g4_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_40) (mask := mask_g4_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_41_2 : statsWU 259 89 41 = (443499, 66943996, 25453995, 11897822104) := groupStats_259_89_41
private def ivs_g4_2_41 : List AQInterval := [⟨2, 302, 3, 5370585, 6560000, 0, 0, 0⟩]
private def mask_g4_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443499, 66943996, 25453995, 11897822104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_41 : checkProfileCanon true 41 4 2 ivs_g4_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_41) (mask := mask_g4_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_41_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_42_2 : statsWU 258 89 41 = (441441, 66410974, 25332566, 11759769406) := groupStats_258_89_41
private def ivs_g4_2_42 : List AQInterval := [⟨2, 303, 3, 5501656, 6560000, 0, 0, 0⟩]
private def mask_g4_2_42 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441441, 66410974, 25332566, 11759769406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_42 : checkProfileCanon true 42 4 2 ivs_g4_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_42) (mask := mask_g4_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_42_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_43_2 : statsWU 257 89 41 = (439383, 65880010, 25211137, 11622780694) := groupStats_257_89_41
private def ivs_g4_2_43 : List AQInterval := [⟨2, 303, 3, 5632727, 6560000, 0, 0, 0⟩]
private def mask_g4_2_43 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439383, 65880010, 25211137, 11622780694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_43 : checkProfileCanon true 43 4 2 ivs_g4_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_43) (mask := mask_g4_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_43_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_44_2 : statsWU 256 89 41 = (437325, 65351104, 25089708, 11486851852) := groupStats_256_89_41
private def ivs_g4_2_44 : List AQInterval := [⟨2, 304, 3, 5763798, 6560000, 0, 0, 0⟩]
private def mask_g4_2_44 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437325, 65351104, 25089708, 11486851852)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_44 : checkProfileCanon true 44 4 2 ivs_g4_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_44) (mask := mask_g4_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_44_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_45_2 : statsWU 255 89 41 = (435267, 64824256, 24968279, 11351978764) := groupStats_255_89_41
private def ivs_g4_2_45 : List AQInterval := [⟨2, 305, 3, 5894869, 6555901, 0, 0, 0⟩, ⟨2, 306, 3, 6555902, 6560000, 0, 0, 0⟩]
private def mask_g4_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435267, 64824256, 24968279, 11351978764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_45 : checkProfileCanon true 45 4 2 ivs_g4_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_45) (mask := mask_g4_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_46_2 : statsWU 254 89 41 = (433209, 64299466, 24846850, 11218157314) := groupStats_254_89_41
private def ivs_g4_2_46 : List AQInterval := [⟨2, 307, 3, 6025940, 6560000, 0, 0, 0⟩]
private def mask_g4_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433209, 64299466, 24846850, 11218157314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_46 : checkProfileCanon true 46 4 2 ivs_g4_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_46) (mask := mask_g4_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g4_2_2, hpr_g4_2_2⟩
  | 3 => exact ⟨ivs_g4_2_3, hpr_g4_2_3⟩
  | 4 => exact ⟨ivs_g4_2_4, hpr_g4_2_4⟩
  | 5 => exact ⟨ivs_g4_2_5, hpr_g4_2_5⟩
  | 6 => exact ⟨ivs_g4_2_6, hpr_g4_2_6⟩
  | 7 => exact ⟨ivs_g4_2_7, hpr_g4_2_7⟩
  | 8 => exact ⟨ivs_g4_2_8, hpr_g4_2_8⟩
  | 9 => exact ⟨ivs_g4_2_9, hpr_g4_2_9⟩
  | 10 => exact ⟨ivs_g4_2_10, hpr_g4_2_10⟩
  | 11 => exact ⟨ivs_g4_2_11, hpr_g4_2_11⟩
  | 12 => exact ⟨ivs_g4_2_12, hpr_g4_2_12⟩
  | 13 => exact ⟨ivs_g4_2_13, hpr_g4_2_13⟩
  | 14 => exact ⟨ivs_g4_2_14, hpr_g4_2_14⟩
  | 15 => exact ⟨ivs_g4_2_15, hpr_g4_2_15⟩
  | 16 => exact ⟨ivs_g4_2_16, hpr_g4_2_16⟩
  | 17 => exact ⟨ivs_g4_2_17, hpr_g4_2_17⟩
  | 18 => exact ⟨ivs_g4_2_18, hpr_g4_2_18⟩
  | 19 => exact ⟨ivs_g4_2_19, hpr_g4_2_19⟩
  | 20 => exact ⟨ivs_g4_2_20, hpr_g4_2_20⟩
  | 21 => exact ⟨ivs_g4_2_21, hpr_g4_2_21⟩
  | 22 => exact ⟨ivs_g4_2_22, hpr_g4_2_22⟩
  | 23 => exact ⟨ivs_g4_2_23, hpr_g4_2_23⟩
  | 24 => exact ⟨ivs_g4_2_24, hpr_g4_2_24⟩
  | 25 => exact ⟨ivs_g4_2_25, hpr_g4_2_25⟩
  | 26 => exact ⟨ivs_g4_2_26, hpr_g4_2_26⟩
  | 27 => exact ⟨ivs_g4_2_27, hpr_g4_2_27⟩
  | 28 => exact ⟨ivs_g4_2_28, hpr_g4_2_28⟩
  | 29 => exact ⟨ivs_g4_2_29, hpr_g4_2_29⟩
  | 30 => exact ⟨ivs_g4_2_30, hpr_g4_2_30⟩
  | 31 => exact ⟨ivs_g4_2_31, hpr_g4_2_31⟩
  | 32 => exact ⟨ivs_g4_2_32, hpr_g4_2_32⟩
  | 33 => exact ⟨ivs_g4_2_33, hpr_g4_2_33⟩
  | 34 => exact ⟨ivs_g4_2_34, hpr_g4_2_34⟩
  | 35 => exact ⟨ivs_g4_2_35, hpr_g4_2_35⟩
  | 36 => exact ⟨ivs_g4_2_36, hpr_g4_2_36⟩
  | 37 => exact ⟨ivs_g4_2_37, hpr_g4_2_37⟩
  | 38 => exact ⟨ivs_g4_2_38, hpr_g4_2_38⟩
  | 39 => exact ⟨ivs_g4_2_39, hpr_g4_2_39⟩
  | 40 => exact ⟨ivs_g4_2_40, hpr_g4_2_40⟩
  | 41 => exact ⟨ivs_g4_2_41, hpr_g4_2_41⟩
  | 42 => exact ⟨ivs_g4_2_42, hpr_g4_2_42⟩
  | 43 => exact ⟨ivs_g4_2_43, hpr_g4_2_43⟩
  | 44 => exact ⟨ivs_g4_2_44, hpr_g4_2_44⟩
  | 45 => exact ⟨ivs_g4_2_45, hpr_g4_2_45⟩
  | 46 => exact ⟨ivs_g4_2_46, hpr_g4_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
