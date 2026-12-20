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
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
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
private def ivs_g4_2_2 : List AQInterval := [⟨2, 246, 11, 258789, 695711, 4301142124, 1761635685, 0⟩, ⟨2, 254, 9, 695712, 1181438, 33180146549, 31172537354, 0⟩, ⟨2, 213, 2, 1181439, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_3 : List AQInterval := [⟨2, 249, 10, 389860, 824785, 81066990928, 78746990889, 0⟩, ⟨2, 262, 9, 824786, 1314821, 21255435737, 19135585522, 0⟩, ⟨2, 215, 2, 1314822, 6560000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (521703, 88723810, 30068297, 17972904334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon true 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_3_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_2 : statsWU 296 89 41 = (519645, 88112584, 29946868, 17791370212) := groupStats_296_89_41
private def ivs_g4_2_4 : List AQInterval := [⟨2, 258, 10, 520931, 990322, 5897925287, 3599406437, 0⟩, ⟨2, 263, 8, 990323, 1533701, 70669136110, 67641150106, 0⟩, ⟨2, 216, 2, 1533702, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_5 : List AQInterval := [⟨5, 220, 7, 652002, 1555492, 20889549344, 19414415313, 0⟩, ⟨5, 184, 2, 1555493, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_6 : List AQInterval := [⟨5, 225, 7, 783073, 1633958, 1118365586, 332658892, 0⟩, ⟨5, 185, 2, 1633959, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_7 : List AQInterval := [⟨3, 236, 7, 914144, 1738584, 8164940575, 7267545547, 0⟩, ⟨3, 184, 1, 1738585, 6560000, 278573997804, 278579672730, 0⟩]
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
private def ivs_g4_2_8 : List AQInterval := [⟨32, 300, 9, 1045215, 1587850, 63182834921, 55333635496, 0⟩, ⟨6, 156, 3, 1587851, 3480445, 64868374735, 64640573994, 0⟩, ⟨6, 206, 3, 3480446, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_9 : List AQInterval := [⟨26, 347, 10, 1176286, 1706344, 56110345961, 51741500745, 0⟩, ⟨6, 158, 3, 1706345, 3615997, 52665523638, 52453764773, 0⟩, ⟨6, 208, 3, 3615998, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_10 : List AQInterval := [⟨27, 323, 9, 1307357, 1857329, 12204779273, 9158348028, 0⟩, ⟨15, 162, 3, 1857330, 3898966, 61339865670, 61093713243, 0⟩, ⟨15, 207, 3, 3898967, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_11 : List AQInterval := [⟨33, 367, 10, 1438428, 1596591, 4637862306, 0, 0⟩, ⟨34, 235, 6, 1596592, 2462155, 5547231850, 4762469072, 0⟩, ⟨34, 191, 2, 2462156, 6560000, 0, 0, 0⟩]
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

private theorem hst_g4_2_12_9 : statsWU 179 67 30 = (172577, 18218359, 7407450, 2249091199) := groupStats_179_67_30
private theorem hst_g4_2_12_29 : statsWU 365 124 60 = (1205360, 256031945, 96771010, 64064372515) := groupStats_365_124_60
private def ivs_g4_2_12 : List AQInterval := [⟨29, 366, 10, 1569499, 2022642, 18061013409, 12100433449, 0⟩, ⟨9, 164, 3, 2022643, 4017903, 59049648839, 58793668897, 0⟩, ⟨9, 208, 3, 4017904, 6560000, 0, 0, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 9) || ((i == 29))
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (172577, 18218359, 7407450, 2249091199)
  | 29 => (1205360, 256031945, 96771010, 64064372515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon true 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_9.symm | inr hi => subst hi; exact hpT_g4_2_29.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_12_9.symm | inr hi => subst hi; exact hst_g4_2_12_29.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_9 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) := groupStats_178_67_30
private theorem hst_g4_2_13_30 : statsWU 347 118 57 = (1039244, 209886833, 79379351, 49933019453) := groupStats_347_118_57
private def ivs_g4_2_13 : List AQInterval := [⟨30, 355, 9, 1700570, 2314667, 61041755692, 56655317314, 0⟩, ⟨9, 152, 2, 2314668, 5340946, 106125550365, 105987984088, 0⟩, ⟨9, 210, 3, 5340947, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_14 : List AQInterval := [⟨31, 288, 7, 1831641, 2729719, 1814343401, 44288105, 0⟩, ⟨31, 219, 2, 2729720, 6560000, 324777159582, 324484394970, 0⟩]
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
private def ivs_g4_2_15 : List AQInterval := [⟨0, 301, 7, 1962712, 2426652, 0, 0, 0⟩, ⟨0, 286, 5, 2426653, 3281173, 143215663016, 141423202687, 0⟩, ⟨0, 237, 2, 3281174, 6560000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (581256, 97752070, 36077915, 19415801210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon true 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_15_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_7 : statsWU 207 79 36 = (274318, 33585640, 13903712, 4798587794) := groupStats_207_79_36
private def ivs_g4_2_16 : List AQInterval := [⟨7, 225, 5, 2093783, 3283858, 4584010413, 3969994048, 0⟩, ⟨7, 177, 2, 3283859, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_17 : List AQInterval := [⟨0, 295, 6, 2224854, 2770684, 85653961759, 83227185576, 0⟩, ⟨0, 300, 5, 2770685, 3785631, 62484212048, 60915034898, 0⟩, ⟨0, 284, 3, 3785632, 6560000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (576472, 96367102, 35773073, 19014851778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon true 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_17_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_1 : statsWU 192 67 29 = (186615, 20922915, 8004715, 2760183855) := groupStats_192_67_29
private def ivs_g4_2_18 : List AQInterval := [⟨1, 205, 4, 2355925, 2853450, 7068513613, 6718308143, 0⟩, ⟨1, 200, 3, 2853451, 3853257, 43732157599, 43314218934, 0⟩, ⟨1, 197, 2, 3853258, 6560000, 0, 0, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186615, 20922915, 8004715, 2760183855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon true 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_18_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_1 : statsWU 191 67 29 = (185445, 20698275, 7953050, 2717052975) := groupStats_191_67_29
private def ivs_g4_2_19 : List AQInterval := [⟨1, 211, 4, 2486996, 3063766, 0, 0, 0⟩, ⟨1, 205, 3, 3063767, 4179310, 20131195351, 19821568100, 0⟩, ⟨1, 198, 2, 4179311, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_20 : List AQInterval := [⟨1, 216, 4, 2618067, 3137348, 0, 0, 0⟩, ⟨1, 206, 3, 3137349, 4246335, 7856496208, 7535449944, 0⟩, ⟨1, 199, 2, 4246336, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_21 : List AQInterval := [⟨0, 295, 5, 2749138, 3406935, 124944415900, 123035312205, 0⟩, ⟨0, 297, 4, 3406936, 4719599, 113469740777, 112117278893, 0⟩, ⟨0, 290, 3, 4719600, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_22 : List AQInterval := [⟨0, 304, 5, 2880209, 3721683, 91426576283, 89631303046, 0⟩, ⟨0, 277, 3, 3721684, 5320819, 264559622020, 263506416776, 0⟩, ⟨0, 344, 4, 5320820, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_23 : List AQInterval := [⟨2, 301, 5, 3011280, 3655492, 24426737643, 23149355760, 0⟩, ⟨2, 300, 4, 3655493, 4932156, 37447683738, 36368098229, 0⟩, ⟨2, 290, 3, 4932157, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_24 : List AQInterval := [⟨2, 307, 5, 3142351, 3834273, 56474047, 0, 0⟩, ⟨2, 273, 3, 3834274, 5198810, 182887228980, 181974474775, 0⟩, ⟨2, 291, 3, 5198811, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_25 : List AQInterval := [⟨2, 309, 5, 3273422, 3794789, 0, 0, 0⟩, ⟨2, 304, 4, 3794790, 5037537, 33437799449, 32150764096, 0⟩, ⟨2, 292, 3, 5037538, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_26 : List AQInterval := [⟨1, 214, 3, 3404493, 4456189, 7547487229, 7186532799, 0⟩, ⟨1, 165, 1, 4456190, 6560000, 167296617212, 167182859912, 0⟩]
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
private def ivs_g4_2_27 : List AQInterval := [⟨1, 218, 3, 3535564, 4619297, 3404533614, 3129868326, 0⟩, ⟨1, 204, 2, 4619298, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_28 : List AQInterval := [⟨2, 296, 4, 3666635, 4475110, 94420007364, 92992015776, 0⟩, ⟨2, 290, 3, 4475111, 6221736, 99656641529, 98864446756, 0⟩, ⟨2, 301, 3, 6221737, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_29 : List AQInterval := [⟨2, 302, 4, 3797706, 4731450, 69464541318, 68185502081, 0⟩, ⟨2, 294, 3, 4731451, 6560000, 5548746569, 4849506176, 0⟩]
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
private def ivs_g4_2_30 : List AQInterval := [⟨2, 307, 4, 3928777, 4944851, 41459220210, 40528268924, 0⟩, ⟨2, 295, 3, 4944852, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_31 : List AQInterval := [⟨2, 311, 4, 4059848, 5110020, 14148873420, 12268316433, 0⟩, ⟨2, 295, 3, 5110021, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_32 : List AQInterval := [⟨2, 315, 4, 4190919, 5236239, 0, 0, 0⟩, ⟨2, 296, 3, 5236240, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_33 : List AQInterval := [⟨2, 319, 4, 4321990, 5316815, 0, 0, 0⟩, ⟨2, 296, 3, 5316816, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_34 : List AQInterval := [⟨2, 322, 4, 4453061, 5325589, 0, 0, 0⟩, ⟨2, 297, 3, 5325590, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_35 : List AQInterval := [⟨2, 281, 3, 4584132, 5284988, 130191659266, 128448345760, 0⟩, ⟨2, 297, 3, 5284989, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_36 : List AQInterval := [⟨2, 289, 3, 4715203, 5777006, 128366236852, 126875798254, 0⟩, ⟨2, 298, 3, 5777007, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_37 : List AQInterval := [⟨2, 295, 3, 4846274, 6093135, 124484450431, 123166992538, 0⟩, ⟨2, 299, 3, 6093136, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_38 : List AQInterval := [⟨2, 299, 3, 4977345, 6339938, 97610415877, 96586097165, 0⟩, ⟨2, 303, 3, 6339939, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_39 : List AQInterval := [⟨2, 303, 3, 5108416, 6560000, 76487522575, 75518125118, 0⟩]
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
private def ivs_g4_2_40 : List AQInterval := [⟨2, 301, 3, 5239487, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_41 : List AQInterval := [⟨2, 302, 3, 5370558, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_42 : List AQInterval := [⟨2, 303, 3, 5501629, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_43 : List AQInterval := [⟨2, 303, 3, 5632700, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_44 : List AQInterval := [⟨2, 304, 3, 5763771, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_45 : List AQInterval := [⟨2, 305, 3, 5894842, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_2_46 : List AQInterval := [⟨2, 307, 3, 6025913, 6560000, 0, 0, 0⟩]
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
