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
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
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
private def ivs_g4_1_3 : List AQInterval := [⟨2, 250, 11, 389860, 628961, 0, 0, 0⟩, ⟨2, 256, 10, 628962, 1023591, 35911950528, 33587300859, 0⟩, ⟨2, 221, 3, 1023592, 2197814, 670295459457, 669379577032, 0⟩, ⟨2, 258, 3, 2197815, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_4 : List AQInterval := [⟨4, 162, 6, 520931, 1465594, 0, 0, 0⟩, ⟨4, 149, 2, 1465595, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_5 : List AQInterval := [⟨5, 219, 7, 652002, 1538658, 24765412986, 23287507529, 0⟩, ⟨5, 184, 2, 1538659, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_6 : List AQInterval := [⟨5, 225, 7, 783073, 1636426, 6361540172, 5575182546, 0⟩, ⟨5, 185, 2, 1636427, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_7 : List AQInterval := [⟨3, 236, 7, 914144, 1738584, 8164940575, 7267545547, 0⟩, ⟨3, 184, 1, 1738585, 6560000, 278573997804, 278579672730, 0⟩]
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

private theorem hst_g4_1_8_9 : statsWU 183 67 31 = (178192, 19171328, 7674368, 2416606160) := groupStats_183_67_31
private theorem hst_g4_1_8_25 : statsWU 301 80 40 = (440422, 74856611, 22946880, 15303909731) := groupStats_301_80_40
private def ivs_g4_1_8 : List AQInterval := [⟨25, 275, 8, 1045215, 1721491, 1183510804, 0, 0⟩, ⟨9, 127, 1, 1721492, 6560000, 190266360108, 190282486271, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 9) || ((i == 25))
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (178192, 19171328, 7674368, 2416606160)
  | 25 => (440422, 74856611, 22946880, 15303909731)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon true 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => subst hi; exact hpT_g4_1_25.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_8_9.symm | inr hi => subst hi; exact hst_g4_1_8_25.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_6 : statsWU 182 56 26 = (129735, 13563306, 4693617, 1686820050) := groupStats_182_56_26
private theorem hst_g4_1_9_26 : statsWU 368 108 53 = (952560, 200227860, 66892455, 50203758780) := groupStats_368_108_53
private def ivs_g4_1_9 : List AQInterval := [⟨26, 347, 10, 1176286, 1706112, 98939194871, 94566199842, 0⟩, ⟨6, 157, 3, 1706113, 3585889, 56993920214, 56788243206, 0⟩, ⟨6, 206, 3, 3585890, 6560000, 0, 0, 0⟩]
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

private theorem hst_g4_1_10_15 : statsWU 181 62 29 = (154020, 16238825, 6154575, 2017881725) := groupStats_181_62_29
private theorem hst_g4_1_10_27 : statsWU 336 100 49 = (746200, 143453050, 48488025, 32861329150) := groupStats_336_100_49
private def ivs_g4_1_10 : List AQInterval := [⟨27, 322, 9, 1307357, 1849458, 40314106353, 37270835578, 0⟩, ⟨15, 161, 3, 1849459, 3857644, 66910403154, 66671104068, 0⟩, ⟨15, 205, 3, 3857645, 6560000, 0, 0, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 15) || ((i == 27))
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (154020, 16238825, 6154575, 2017881725)
  | 27 => (746200, 143453050, 48488025, 32861329150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon true 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_15.symm | inr hi => subst hi; exact hpT_g4_1_27.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_10_15.symm | inr hi => subst hi; exact hst_g4_1_10_27.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_9 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) := groupStats_180_67_31
private theorem hst_g4_1_11_28 : statsWU 366 118 58 = (1108492, 234474850, 84848136, 58691923358) := groupStats_366_118_58
private def ivs_g4_1_11 : List AQInterval := [⟨28, 360, 10, 1438428, 1979814, 0, 0, 0⟩, ⟨9, 164, 3, 1979815, 4077911, 67524239977, 67267529380, 0⟩, ⟨9, 205, 3, 4077912, 6560000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 9) || ((i == 28))
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (174640, 18524864, 7516688, 2298947344)
  | 28 => (1108492, 234474850, 84848136, 58691923358)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon true 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => subst hi; exact hpT_g4_1_28.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_11_9.symm | inr hi => subst hi; exact hst_g4_1_11_28.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_9 : statsWU 179 67 31 = (173456, 18311744, 7464128, 2260585744) := groupStats_179_67_31
private theorem hst_g4_1_12_29 : statsWU 365 124 61 = (1206272, 256226656, 96883184, 64112966944) := groupStats_365_124_61
private def ivs_g4_1_12 : List AQInterval := [⟨29, 366, 10, 1569499, 2023727, 58769011095, 52804484594, 0⟩, ⟨9, 164, 3, 2023728, 4004553, 71907128521, 71413127623, 0⟩, ⟨9, 207, 3, 4004554, 6560000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 9) || ((i == 29))
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (173456, 18311744, 7464128, 2260585744)
  | 29 => (1206272, 256226656, 96883184, 64112966944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon true 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => subst hi; exact hpT_g4_1_29.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_12_9.symm | inr hi => subst hi; exact hst_g4_1_12_29.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_9 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) := groupStats_178_67_31
private theorem hst_g4_1_13_30 : statsWU 347 118 58 = (1040111, 210062833, 79480788, 49974781859) := groupStats_347_118_58
private def ivs_g4_1_13 : List AQInterval := [⟨30, 355, 9, 1700570, 2314735, 96478850809, 92088979066, 0⟩, ⟨9, 152, 2, 2314736, 5350246, 112288018595, 112149694674, 0⟩, ⟨9, 209, 3, 5350247, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_14 : List AQInterval := [⟨31, 287, 7, 1831641, 2722383, 11402095473, 9637102242, 0⟩, ⟨31, 220, 2, 2722384, 6560000, 362795655740, 362478463999, 0⟩]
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
private def ivs_g4_1_15 : List AQInterval := [⟨0, 300, 7, 1962712, 2413099, 27313611798, 24191903102, 0⟩, ⟨0, 285, 5, 2413100, 3237055, 171204906103, 167735993825, 0⟩, ⟨0, 237, 2, 3237056, 6560000, 0, 0, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (582471, 97957400, 36192115, 19456480960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon true 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_0 : statsWU 289 96 46 = (580074, 97262270, 36039224, 19254893260) := groupStats_289_96_46
private def ivs_g4_1_16 : List AQInterval := [⟨0, 308, 7, 2093783, 2254374, 0, 0, 0⟩, ⟨0, 297, 6, 2254375, 2912932, 69009002457, 66187142737, 0⟩, ⟨0, 260, 3, 2912933, 4287269, 436606847561, 435626461012, 0⟩, ⟨0, 333, 4, 4287270, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_17 : List AQInterval := [⟨9, 192, 4, 2224854, 3658181, 16757042178, 16448872984, 0⟩, ⟨9, 161, 2, 3658182, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_18 : List AQInterval := [⟨0, 304, 6, 2355925, 3039490, 60478675510, 58847959487, 0⟩, ⟨0, 285, 4, 3039491, 4208699, 192328938804, 190880349891, 0⟩, ⟨0, 285, 3, 4208700, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_19 : List AQInterval := [⟨1, 209, 4, 2486996, 3029080, 9327143692, 7963886941, 0⟩, ⟨1, 203, 3, 3029081, 4094677, 26897191128, 26596265051, 0⟩, ⟨1, 197, 2, 4094678, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_20 : List AQInterval := [⟨1, 215, 4, 2618067, 3214018, 5849668239, 5483255082, 0⟩, ⟨1, 208, 3, 3214019, 4363648, 18781952555, 18514486645, 0⟩, ⟨1, 198, 2, 4363649, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_21 : List AQInterval := [⟨1, 219, 4, 2749138, 3277873, 0, 0, 0⟩, ⟨1, 209, 3, 3277874, 4411226, 11707581883, 11391881189, 0⟩, ⟨1, 199, 2, 4411227, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_22 : List AQInterval := [⟨0, 302, 5, 2880209, 3671852, 96992056844, 95222432502, 0⟩, ⟨0, 275, 3, 3671853, 5175170, 288975884630, 287646718112, 0⟩, ⟨0, 343, 4, 5175171, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_23 : List AQInterval := [⟨2, 299, 5, 3011280, 3606637, 38626117505, 35545588595, 0⟩, ⟨2, 298, 4, 3606638, 4846853, 60104532920, 59061004955, 0⟩, ⟨2, 289, 3, 4846854, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_24 : List AQInterval := [⟨2, 306, 5, 3142351, 3826028, 15544226849, 14351603089, 0⟩, ⟨2, 272, 3, 3826029, 5146272, 189863900543, 188965415754, 0⟩, ⟨2, 290, 3, 5146273, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_25 : List AQInterval := [⟨2, 310, 5, 3273422, 3913200, 0, 0, 0⟩, ⟨2, 274, 3, 3913201, 5239353, 187074801093, 186104957648, 0⟩, ⟨2, 291, 3, 5239354, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_26 : List AQInterval := [⟨1, 213, 3, 3404493, 4411735, 20383503764, 20022868077, 0⟩, ⟨1, 202, 2, 4411736, 6425306, 23596280476, 23388329216, 0⟩, ⟨1, 203, 2, 6425307, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_27 : List AQInterval := [⟨1, 217, 3, 3535564, 4606760, 11875585952, 11600223555, 0⟩, ⟨1, 203, 2, 4606761, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_28 : List AQInterval := [⟨2, 293, 4, 3666635, 4373747, 94562924074, 93214297158, 0⟩, ⟨2, 287, 3, 4373748, 6004938, 138887492529, 138000154660, 0⟩, ⟨2, 297, 3, 6004939, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_29 : List AQInterval := [⟨2, 300, 4, 3797706, 4681078, 71993931974, 70741337751, 0⟩, ⟨2, 295, 3, 4681079, 6513103, 88792176980, 87982634353, 0⟩, ⟨2, 306, 3, 6513104, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_30 : List AQInterval := [⟨2, 306, 4, 3928777, 4913177, 57228878050, 51572776630, 0⟩, ⟨2, 294, 3, 4913178, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_31 : List AQInterval := [⟨2, 310, 4, 4059848, 5098517, 22013394274, 20142425372, 0⟩, ⟨2, 295, 3, 5098518, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_32 : List AQInterval := [⟨2, 314, 4, 4190919, 5248450, 0, 0, 0⟩, ⟨2, 295, 3, 5248451, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_33 : List AQInterval := [⟨2, 319, 4, 4321990, 5380064, 0, 0, 0⟩, ⟨2, 296, 3, 5380065, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_34 : List AQInterval := [⟨2, 322, 4, 4453061, 5410826, 0, 0, 0⟩, ⟨2, 296, 3, 5410827, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_35 : List AQInterval := [⟨2, 324, 4, 4584132, 5351318, 0, 0, 0⟩, ⟨2, 297, 3, 5351319, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_36 : List AQInterval := [⟨2, 288, 3, 4715203, 5708524, 144605407994, 143142661454, 0⟩, ⟨2, 298, 3, 5708525, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_37 : List AQInterval := [⟨2, 293, 3, 4846274, 6035320, 116250937222, 114969912487, 0⟩, ⟨2, 298, 3, 6035321, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_38 : List AQInterval := [⟨2, 298, 3, 4977345, 6303631, 105131403237, 104117257003, 0⟩, ⟨2, 302, 3, 6303632, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_39 : List AQInterval := [⟨2, 302, 3, 5108416, 6534958, 83041400417, 82079387192, 0⟩, ⟨2, 306, 3, 6534959, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_40 : List AQInterval := [⟨2, 300, 3, 5239487, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_41 : List AQInterval := [⟨2, 301, 3, 5370558, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_42 : List AQInterval := [⟨2, 302, 3, 5501629, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_43 : List AQInterval := [⟨2, 303, 3, 5632700, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_44 : List AQInterval := [⟨2, 304, 3, 5763771, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_45 : List AQInterval := [⟨2, 305, 3, 5894842, 6560000, 0, 0, 0⟩]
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
private def ivs_g4_1_46 : List AQInterval := [⟨2, 306, 3, 6025913, 6560000, 0, 0, 0⟩]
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
