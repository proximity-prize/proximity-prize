import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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
private abbrev pB_g4_2_4 := baseRank_51_23
private abbrev pT_g4_2_4 := tailRank_51_23
private theorem hpT_g4_2_4 : buildWUTables 51 23 = (pB_g4_2_4, pT_g4_2_4) := rank_eq_51_23
private abbrev pB_g4_2_5 := baseRank_66_32
private abbrev pT_g4_2_5 := tailRank_66_32
private theorem hpT_g4_2_5 : buildWUTables 66 32 = (pB_g4_2_5, pT_g4_2_5) := rank_eq_66_32
private abbrev pB_g4_2_6 := baseRank_56_25
private abbrev pT_g4_2_6 := tailRank_56_25
private theorem hpT_g4_2_6 : buildWUTables 56 25 = (pB_g4_2_6, pT_g4_2_6) := rank_eq_56_25
private abbrev pB_g4_2_8 := baseRank_76_34
private abbrev pT_g4_2_8 := tailRank_76_34
private theorem hpT_g4_2_8 : buildWUTables 76 34 = (pB_g4_2_8, pT_g4_2_8) := rank_eq_76_34
private abbrev pB_g4_2_9 := baseRank_67_30
private abbrev pT_g4_2_9 := tailRank_67_30
private theorem hpT_g4_2_9 : buildWUTables 67 30 = (pB_g4_2_9, pT_g4_2_9) := rank_eq_67_30
private abbrev pB_g4_2_10 := baseRank_54_23
private abbrev pT_g4_2_10 := tailRank_54_23
private theorem hpT_g4_2_10 : buildWUTables 54 23 = (pB_g4_2_10, pT_g4_2_10) := rank_eq_54_23
private abbrev pB_g4_2_11 := baseRank_84_41
private abbrev pT_g4_2_11 := tailRank_84_41
private theorem hpT_g4_2_11 : buildWUTables 84 41 = (pB_g4_2_11, pT_g4_2_11) := rank_eq_84_41
private abbrev pB_g4_2_12 := baseRank_73_36
private abbrev pT_g4_2_12 := tailRank_73_36
private theorem hpT_g4_2_12 : buildWUTables 73 36 = (pB_g4_2_12, pT_g4_2_12) := rank_eq_73_36
private abbrev pB_g4_2_13 := baseRank_59_26
private abbrev pT_g4_2_13 := tailRank_59_26
private theorem hpT_g4_2_13 : buildWUTables 59 26 = (pB_g4_2_13, pT_g4_2_13) := rank_eq_59_26
private abbrev pB_g4_2_14 := baseRank_75_34
private abbrev pT_g4_2_14 := tailRank_75_34
private theorem hpT_g4_2_14 : buildWUTables 75 34 = (pB_g4_2_14, pT_g4_2_14) := rank_eq_75_34
private abbrev pB_g4_2_15 := baseRank_62_28
private abbrev pT_g4_2_15 := tailRank_62_28
private theorem hpT_g4_2_15 : buildWUTables 62 28 = (pB_g4_2_15, pT_g4_2_15) := rank_eq_62_28
private abbrev pB_g4_2_16 := baseRank_80_36
private abbrev pT_g4_2_16 := tailRank_80_36
private theorem hpT_g4_2_16 : buildWUTables 80 36 = (pB_g4_2_16, pT_g4_2_16) := rank_eq_80_36
private abbrev pB_g4_2_17 := baseRank_64_29
private abbrev pT_g4_2_17 := tailRank_64_29
private theorem hpT_g4_2_17 : buildWUTables 64 29 = (pB_g4_2_17, pT_g4_2_17) := rank_eq_64_29
private abbrev pB_g4_2_19 := baseRank_65_29
private abbrev pT_g4_2_19 := tailRank_65_29
private theorem hpT_g4_2_19 : buildWUTables 65 29 = (pB_g4_2_19, pT_g4_2_19) := rank_eq_65_29
private abbrev pB_g4_2_20 := baseRank_70_32
private abbrev pT_g4_2_20 := tailRank_70_32
private theorem hpT_g4_2_20 : buildWUTables 70 32 = (pB_g4_2_20, pT_g4_2_20) := rank_eq_70_32
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g4_2_0, pT_g4_2_0)
  | 1 => (pB_g4_2_1, pT_g4_2_1)
  | 2 => (pB_g4_2_2, pT_g4_2_2)
  | 3 => (pB_g4_2_3, pT_g4_2_3)
  | 4 => (pB_g4_2_4, pT_g4_2_4)
  | 5 => (pB_g4_2_5, pT_g4_2_5)
  | 6 => (pB_g4_2_6, pT_g4_2_6)
  | 8 => (pB_g4_2_8, pT_g4_2_8)
  | 9 => (pB_g4_2_9, pT_g4_2_9)
  | 10 => (pB_g4_2_10, pT_g4_2_10)
  | 11 => (pB_g4_2_11, pT_g4_2_11)
  | 12 => (pB_g4_2_12, pT_g4_2_12)
  | 13 => (pB_g4_2_13, pT_g4_2_13)
  | 14 => (pB_g4_2_14, pT_g4_2_14)
  | 15 => (pB_g4_2_15, pT_g4_2_15)
  | 16 => (pB_g4_2_16, pT_g4_2_16)
  | 17 => (pB_g4_2_17, pT_g4_2_17)
  | 19 => (pB_g4_2_19, pT_g4_2_19)
  | 20 => (pB_g4_2_20, pT_g4_2_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_2 : statsWU 298 89 41 = (523761, 89337094, 30189726, 18155662966) := groupStats_298_89_41
private theorem hst_g4_2_2_11 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) := groupStats_282_84_41
private def ivs_g4_2_2 : List AQInterval := [⟨2, 250, 11, 259538, 536010, 0, 0, 0⟩, ⟨2, 252, 10, 536011, 677822, 2084481735, 0, 0⟩, ⟨11, 244, 9, 677823, 831704, 6074637316, 4214574915, 0⟩, ⟨2, 264, 9, 831705, 994054, 41492682232, 39348083536, 0⟩, ⟨11, 235, 5, 994055, 1333991, 225304869018, 224249497388, 0⟩, ⟨11, 216, 2, 1333992, 6000000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (523761, 89337094, 30189726, 18155662966)
  | 11 => (445368, 71864870, 24291827, 13820184994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon false 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => subst hi; exact hpT_g4_2_11.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_2_2.symm | inr hi => subst hi; exact hst_g4_2_2_11.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_2 : statsWU 297 89 41 = (521703, 88723810, 30068297, 17972904334) := groupStats_297_89_41
private theorem hst_g4_2_3_11 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) := groupStats_281_84_41
private def ivs_g4_2_3 : List AQInterval := [⟨2, 254, 10, 390609, 658124, 81278410905, 78097281563, 0⟩, ⟨11, 243, 9, 658125, 796625, 17443210564, 15622675941, 0⟩, ⟨2, 262, 9, 796626, 949020, 47454742803, 45353504185, 0⟩, ⟨11, 252, 8, 949021, 1126400, 21560273714, 19985757370, 0⟩, ⟨11, 253, 7, 1126401, 1339042, 52750468553, 51363689502, 0⟩, ⟨11, 217, 2, 1339043, 6000000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (521703, 88723810, 30068297, 17972904334)
  | 11 => (443520, 71343734, 24188668, 13673224642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon false 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => subst hi; exact hpT_g4_2_11.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_3_2.symm | inr hi => subst hi; exact hst_g4_2_3_11.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_2 : statsWU 296 89 41 = (519645, 88112584, 29946868, 17791370212) := groupStats_296_89_41
private theorem hst_g4_2_4_11 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) := groupStats_280_84_41
private def ivs_g4_2_4 : List AQInterval := [⟨2, 262, 10, 521680, 803075, 7761042494, 5462574259, 0⟩, ⟨11, 251, 9, 803076, 942099, 0, 0, 0⟩, ⟨11, 251, 8, 942100, 1094852, 18896753649, 17331256632, 0⟩, ⟨11, 259, 8, 1094853, 1277191, 0, 0, 0⟩, ⟨11, 259, 7, 1277192, 1491291, 21623805440, 20253277515, 0⟩, ⟨11, 219, 2, 1491292, 6000000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (519645, 88112584, 29946868, 17791370212)
  | 11 => (441672, 70824446, 24085509, 13527304714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon false 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => subst hi; exact hpT_g4_2_11.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_4_2.symm | inr hi => subst hi; exact hst_g4_2_4_11.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_2 : statsWU 295 89 41 = (517587, 87503416, 29825439, 17611056484) := groupStats_295_89_41
private theorem hst_g4_2_5_11 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) := groupStats_279_84_41
private def ivs_g4_2_5 : List AQInterval := [⟨11, 250, 9, 652751, 894960, 10698153111, 8937893767, 0⟩, ⟨2, 267, 9, 894961, 1034711, 0, 0, 0⟩, ⟨11, 256, 8, 1034712, 1185808, 25763431344, 24096767859, 0⟩, ⟨2, 274, 8, 1185809, 1354703, 0, 0, 0⟩, ⟨11, 262, 7, 1354704, 1570192, 4138052471, 2886763196, 0⟩, ⟨11, 213, 1, 1570193, 6000000, 443906164164, 443560671663, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (517587, 87503416, 29825439, 17611056484)
  | 11 => (439824, 70307006, 23982350, 13382421514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon false 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => subst hi; exact hpT_g4_2_11.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_5_2.symm | inr hi => subst hi; exact hst_g4_2_5_11.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_4 : statsWU 185 51 23 = (111708, 11716232, 3681976, 1475193460) := groupStats_185_51_23
private theorem hst_g4_2_6_5 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) := groupStats_253_66_32
private theorem hst_g4_2_6_14 : statsWU 268 75 34 = (340305, 51798635, 16527805, 9446429965) := groupStats_268_75_34
private theorem hst_g4_2_6_15 : statsWU 185 62 28 = (157325, 16903810, 6275745, 2144678760) := groupStats_185_62_28
private def ivs_g4_2_6 : List AQInterval := [⟨5, 228, 7, 783822, 1096166, 1820008235, 1046358020, 0⟩, ⟨14, 245, 7, 1096167, 1335474, 16929370803, 15866494050, 0⟩, ⟨4, 168, 4, 1335475, 1650490, 14423121205, 14182672701, 0⟩, ⟨15, 156, 2, 1650491, 2888269, 166542444715, 166392865833, 0⟩, ⟨15, 173, 2, 2888270, 6000000, 0, 0, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 15))))
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (111708, 11716232, 3681976, 1475193460)
  | 5 => (255255, 36390200, 10962501, 6251365120)
  | 14 => (340305, 51798635, 16527805, 9446429965)
  | 15 => (157325, 16903810, 6275745, 2144678760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon false 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_14.symm | inr hi => subst hi; exact hpT_g4_2_15.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_6_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_14.symm | inr hi => subst hi; exact hst_g4_2_6_15.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_3 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_34
private theorem hst_g4_2_7_13 : statsWU 210 59 26 = (166617, 19880361, 6342579, 2842501779) := groupStats_210_59_26
private theorem hst_g4_2_7_15 : statsWU 184 62 28 = (156310, 16716035, 6234130, 2109940385) := groupStats_184_62_28
private theorem hst_g4_2_7_19 : statsWU 232 65 29 = (222555, 29328050, 9349140, 4631335880) := groupStats_232_65_29
private def ivs_g4_2_7 : List AQInterval := [⟨3, 240, 7, 914893, 1208961, 12058564332, 11162599449, 0⟩, ⟨19, 216, 6, 1208962, 1422949, 4133498241, 3533887769, 0⟩, ⟨13, 199, 5, 1422950, 1727665, 0, 0, 0⟩, ⟨15, 167, 3, 1727666, 2317492, 95439977381, 95051760750, 0⟩, ⟨15, 174, 2, 2317493, 6000000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 3) || ((i == 13) || ((i == 15) || ((i == 19))))
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (287910, 42550410, 12931380, 7571389560)
  | 13 => (166617, 19880361, 6342579, 2842501779)
  | 15 => (156310, 16716035, 6234130, 2109940385)
  | 19 => (222555, 29328050, 9349140, 4631335880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon false 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_15.symm | inr hi => subst hi; exact hpT_g4_2_19.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_15.symm | inr hi => subst hi; exact hst_g4_2_7_19.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_12 : statsWU 261 73 36 = (317053, 46996956, 15047715, 8346928494) := groupStats_261_73_36
private theorem hst_g4_2_8_15 : statsWU 183 62 28 = (155295, 16529275, 6192515, 2075576545) := groupStats_183_62_28
private theorem hst_g4_2_8_16 : statsWU 259 80 36 = (366300, 54526530, 18918840, 9645685770) := groupStats_259_80_36
private theorem hst_g4_2_8_17 : statsWU 209 64 29 = (192240, 23066190, 7941590, 3292714530) := groupStats_209_64_29
private def ivs_g4_2_8 : List AQInterval := [⟨12, 242, 7, 1045964, 1297430, 9218264751, 6244515602, 0⟩, ⟨16, 247, 7, 1297431, 1502709, 553133683, 0, 0⟩, ⟨17, 201, 5, 1502710, 1795320, 18807693783, 18365198556, 0⟩, ⟨15, 180, 4, 1795321, 2270063, 4802554922, 4473299647, 0⟩, ⟨15, 138, 1, 2270064, 6000000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 12) || ((i == 15) || ((i == 16) || ((i == 17))))
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (317053, 46996956, 15047715, 8346928494)
  | 15 => (155295, 16529275, 6192515, 2075576545)
  | 16 => (366300, 54526530, 18918840, 9645685770)
  | 17 => (192240, 23066190, 7941590, 3292714530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon false 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => subst hi; exact hpT_g4_2_17.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_8_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_16.symm | inr hi => subst hi; exact hst_g4_2_8_17.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_14 : statsWU 265 75 34 = (335895, 50621165, 16308880, 9132042535) := groupStats_265_75_34
private theorem hst_g4_2_9_15 : statsWU 182 62 28 = (154280, 16343530, 6150900, 2041585210) := groupStats_182_62_28
private theorem hst_g4_2_9_16 : statsWU 258 80 36 = (364635, 54095295, 18830706, 9533995905) := groupStats_258_80_36
private theorem hst_g4_2_9_17 : statsWU 208 64 29 = (191160, 22840470, 7895865, 3245539050) := groupStats_208_64_29
private def ivs_g4_2_9 : List AQInterval := [⟨14, 250, 7, 1177035, 1368568, 8279455469, 7207480639, 0⟩, ⟨16, 250, 7, 1368569, 1546541, 3265683199, 2070368200, 0⟩, ⟨17, 202, 5, 1546542, 1807506, 18278623132, 17833589164, 0⟩, ⟨15, 181, 4, 1807507, 2245026, 29016948443, 28638412859, 0⟩, ⟨15, 145, 1, 2245027, 6000000, 128559185661, 128539070809, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 14) || ((i == 15) || ((i == 16) || ((i == 17))))
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (335895, 50621165, 16308880, 9132042535)
  | 15 => (154280, 16343530, 6150900, 2041585210)
  | 16 => (364635, 54095295, 18830706, 9533995905)
  | 17 => (191160, 22840470, 7895865, 3245539050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon false 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => subst hi; exact hpT_g4_2_17.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_9_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_16.symm | inr hi => subst hi; exact hst_g4_2_9_17.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_6 : statsWU 181 56 25 = (128128, 13330512, 4621006, 1649165232) := groupStats_181_56_25
private theorem hst_g4_2_10_9 : statsWU 181 67 30 = (174933, 18643617, 7511796, 2325850857) := groupStats_181_67_30
private theorem hst_g4_2_10_16 : statsWU 257 80 36 = (362970, 53665725, 18742572, 9423166845) := groupStats_257_80_36
private theorem hst_g4_2_10_20 : statsWU 245 70 32 = (271557, 37878126, 12307075, 6320343744) := groupStats_245_70_32
private def ivs_g4_2_10 : List AQInterval := [⟨16, 250, 7, 1308106, 1505895, 7887194679, 6712548642, 0⟩, ⟨20, 237, 6, 1505896, 1685051, 3118447192, 2375625389, 0⟩, ⟨6, 176, 4, 1685052, 1964788, 15281397586, 14921881828, 0⟩, ⟨9, 185, 4, 1964789, 2466532, 17954448097, 17644806575, 0⟩, ⟨9, 144, 1, 2466533, 6000000, 9940096678, 10154912761, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 6) || ((i == 9) || ((i == 16) || ((i == 20))))
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (128128, 13330512, 4621006, 1649165232)
  | 9 => (174933, 18643617, 7511796, 2325850857)
  | 16 => (362970, 53665725, 18742572, 9423166845)
  | 20 => (271557, 37878126, 12307075, 6320343744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon false 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_9.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => subst hi; exact hpT_g4_2_20.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_10_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_9.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_16.symm | inr hi => subst hi; exact hst_g4_2_10_20.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_0 : statsWU 294 96 45 = (590824, 100550710, 36687599, 20234415370) := groupStats_294_96_45
private theorem hst_g4_2_11_9 : statsWU 180 67 30 = (173755, 18430399, 7459623, 2287258399) := groupStats_180_67_30
private theorem hst_g4_2_11_16 : statsWU 256 80 36 = (361305, 53237820, 18654438, 9313195260) := groupStats_256_80_36
private def ivs_g4_2_11 : List AQInterval := [⟨0, 294, 8, 1439177, 1663416, 448104306, 0, 0⟩, ⟨16, 251, 6, 1663417, 1880413, 41338561517, 40340076879, 0⟩, ⟨9, 181, 4, 1880414, 2261907, 20825093452, 20342218378, 0⟩, ⟨9, 177, 3, 2261908, 2952427, 59054244956, 58770793736, 0⟩, ⟨9, 179, 2, 2952428, 6000000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 0) || ((i == 9) || ((i == 16)))
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (590824, 100550710, 36687599, 20234415370)
  | 9 => (173755, 18430399, 7459623, 2287258399)
  | 16 => (361305, 53237820, 18654438, 9313195260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon false 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_9.symm | inr hi => subst hi; exact hpT_g4_2_16.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_11_9.symm | inr hi => subst hi; exact hst_g4_2_11_16.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_0 : statsWU 293 96 45 = (588432, 99847462, 36535178, 20027660458) := groupStats_293_96_45
private theorem hst_g4_2_12_2 : statsWU 288 89 41 = (503181, 83296864, 28975436, 16382685676) := groupStats_288_89_41
private theorem hst_g4_2_12_9 : statsWU 179 67 30 = (172577, 18218359, 7407450, 2249091199) := groupStats_179_67_30
private theorem hst_g4_2_12_16 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) := groupStats_255_80_36
private def ivs_g4_2_12 : List AQInterval := [⟨0, 296, 8, 1570248, 1648935, 0, 0, 0⟩, ⟨2, 285, 7, 1648936, 1787280, 22622890686, 19949112582, 0⟩, ⟨16, 255, 6, 1787281, 2009882, 0, 0, 0⟩, ⟨9, 186, 4, 2009883, 2456458, 24624714869, 24189905196, 0⟩, ⟨9, 182, 3, 2456459, 3251275, 48490420220, 48197815818, 0⟩, ⟨9, 181, 2, 3251276, 6000000, 0, 0, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 9) || ((i == 16))))
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (588432, 99847462, 36535178, 20027660458)
  | 2 => (503181, 83296864, 28975436, 16382685676)
  | 9 => (172577, 18218359, 7407450, 2249091199)
  | 16 => (359640, 52811580, 18566304, 9204077820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon false 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_9.symm | inr hi => subst hi; exact hpT_g4_2_16.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_9.symm | inr hi => subst hi; exact hst_g4_2_12_16.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_2 : statsWU 287 89 41 = (501123, 82704160, 28854007, 16211986924) := groupStats_287_89_41
private theorem hst_g4_2_13_8 : statsWU 204 76 34 = (251335, 30218895, 12245765, 4249450275) := groupStats_204_76_34
private theorem hst_g4_2_13_9 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) := groupStats_178_67_30
private def ivs_g4_2_13 : List AQInterval := [⟨2, 290, 7, 1701319, 1863038, 30992226877, 29329841849, 0⟩, ⟨8, 211, 5, 1863039, 2125015, 19224688249, 18673088766, 0⟩, ⟨9, 189, 4, 2125016, 2607039, 3896104090, 3586294068, 0⟩, ⟨9, 166, 2, 2607040, 3608235, 135163792374, 134822678296, 0⟩, ⟨9, 182, 2, 3608236, 6000000, 0, 0, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 2) || ((i == 8) || ((i == 9)))
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (501123, 82704160, 28854007, 16211986924)
  | 8 => (251335, 30218895, 12245765, 4249450275)
  | 9 => (171399, 18007497, 7355277, 2211346901)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon false 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_8.symm | inr hi => subst hi; exact hpT_g4_2_9.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_13_8.symm | inr hi => subst hi; exact hst_g4_2_13_9.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_0 : statsWU 291 96 45 = (583648, 98448142, 36230336, 19618358162) := groupStats_291_96_45
private theorem hst_g4_2_14_1 : statsWU 196 67 29 = (191295, 21833175, 8211375, 2937235275) := groupStats_196_67_29
private theorem hst_g4_2_14_11 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) := groupStats_270_84_41
private def ivs_g4_2_14 : List AQInterval := [⟨0, 301, 7, 1832390, 2088836, 42906976430, 40991076806, 0⟩, ⟨11, 278, 6, 2088837, 2248354, 0, 0, 0⟩, ⟨0, 300, 6, 2248355, 2505328, 57483003496, 54696378626, 0⟩, ⟨1, 212, 4, 2505329, 2818946, 0, 0, 0⟩, ⟨0, 304, 5, 2818947, 3240510, 70011445291, 68345836191, 0⟩, ⟨0, 249, 2, 3240511, 6000000, 0, 0, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (583648, 98448142, 36230336, 19618358162)
  | 1 => (191295, 21833175, 8211375, 2937235275)
  | 11 => (423192, 65733206, 23053919, 12124515634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon false 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => subst hi; exact hpT_g4_2_11.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_14_1.symm | inr hi => subst hi; exact hst_g4_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_0 : statsWU 290 96 45 = (581256, 97752070, 36077915, 19415801210) := groupStats_290_96_45
private theorem hst_g4_2_15_1 : statsWU 195 67 29 = (190125, 21603855, 8159710, 2892288555) := groupStats_195_67_29
private def ivs_g4_2_15 : List AQInterval := [⟨0, 307, 7, 1963461, 2216556, 0, 0, 0⟩, ⟨0, 299, 6, 2216557, 2447772, 96836319439, 94399368840, 0⟩, ⟨0, 308, 6, 2447773, 2749782, 0, 0, 0⟩, ⟨0, 301, 5, 2749783, 3120729, 80428607294, 78864933716, 0⟩, ⟨1, 209, 3, 3120730, 3713395, 39910891453, 39481571125, 0⟩, ⟨1, 198, 2, 3713396, 6000000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (581256, 97752070, 36077915, 19415801210)
  | 1 => (190125, 21603855, 8159710, 2892288555)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon false 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_15_0.symm | inr hi => subst hi; exact hst_g4_2_15_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_0 : statsWU 289 96 45 = (578864, 97058390, 35925494, 19214634010) := groupStats_289_96_45
private theorem hst_g4_2_16_1 : statsWU 194 67 29 = (188955, 21375705, 8108045, 2847799305) := groupStats_194_67_29
private theorem hst_g4_2_16_11 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) := groupStats_268_84_41
private def ivs_g4_2_16 : List AQInterval := [⟨11, 278, 6, 2094532, 2186379, 12673540661, 11436162986, 0⟩, ⟨0, 297, 6, 2186380, 2378725, 89934872200, 87703162418, 0⟩, ⟨0, 306, 6, 2378726, 2663074, 45610764130, 43959617170, 0⟩, ⟨0, 298, 5, 2663075, 2970986, 140321696168, 138277480506, 0⟩, ⟨1, 204, 3, 2970987, 3426298, 37333222622, 36945850225, 0⟩, ⟨1, 171, 1, 3426299, 6000000, 240464385497, 240350290459, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (578864, 97058390, 35925494, 19214634010)
  | 1 => (188955, 21375705, 8108045, 2847799305)
  | 11 => (419496, 64737134, 22847601, 11856073306)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon false 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => subst hi; exact hpT_g4_2_11.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_16_1.symm | inr hi => subst hi; exact hst_g4_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_0 : statsWU 288 96 45 = (576472, 96367102, 35773073, 19014851778) := groupStats_288_96_45
private theorem hst_g4_2_17_1 : statsWU 193 67 29 = (187785, 21148725, 8056380, 2803765185) := groupStats_193_67_29
private def ivs_g4_2_17 : List AQInterval := [⟨0, 300, 6, 2225603, 2450219, 93510027591, 90985914371, 0⟩, ⟨0, 309, 6, 2450220, 2739742, 28678812874, 26933035155, 0⟩, ⟨0, 301, 5, 2739743, 3058053, 155328572616, 152795681570, 0⟩, ⟨1, 206, 3, 3058054, 3559390, 27965599370, 27652617644, 0⟩, ⟨0, 261, 2, 3559391, 5123487, 651964465723, 651331313214, 0⟩, ⟨0, 343, 4, 5123488, 6000000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (576472, 96367102, 35773073, 19014851778)
  | 1 => (187785, 21148725, 8056380, 2803765185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon false 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_17_0.symm | inr hi => subst hi; exact hst_g4_2_17_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_0 : statsWU 287 96 45 = (574080, 95678206, 35620652, 18816449730) := groupStats_287_96_45
private theorem hst_g4_2_18_1 : statsWU 192 67 29 = (186615, 20922915, 8004715, 2760183855) := groupStats_192_67_29
private def ivs_g4_2_18 : List AQInterval := [⟨0, 308, 6, 2356674, 2687594, 51186564916, 49538799847, 0⟩, ⟨0, 298, 5, 2687595, 2947138, 139506515365, 137364300095, 0⟩, ⟨0, 308, 5, 2947139, 3345667, 70765208095, 68593812936, 0⟩, ⟨1, 213, 3, 3345668, 3958156, 14319094734, 13980150637, 0⟩, ⟨1, 202, 2, 3958157, 6000000, 0, 0, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (574080, 95678206, 35620652, 18816449730)
  | 1 => (186615, 20922915, 8004715, 2760183855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon false 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_18_0.symm | inr hi => subst hi; exact hst_g4_2_18_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_0 : statsWU 286 96 45 = (571688, 94991702, 35468231, 18619423082) := groupStats_286_96_45
private theorem hst_g4_2_19_1 : statsWU 191 67 29 = (185445, 20698275, 7953050, 2717052975) := groupStats_191_67_29
private def ivs_g4_2_19 : List AQInterval := [⟨0, 314, 6, 2487745, 2863900, 1693884499, 66995006, 0⟩, ⟨0, 305, 5, 2863901, 3216039, 101072914552, 99308908662, 0⟩, ⟨1, 210, 3, 3216040, 3757755, 28306933784, 27949538672, 0⟩, ⟨1, 196, 2, 3757756, 4685945, 100769088884, 100521991665, 0⟩, ⟨1, 203, 2, 4685946, 6000000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571688, 94991702, 35468231, 18619423082)
  | 1 => (185445, 20698275, 7953050, 2717052975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon false 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_19_0.symm | inr hi => subst hi; exact hst_g4_2_19_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_0 : statsWU 285 96 45 = (569296, 94307590, 35315810, 18423767050) := groupStats_285_96_45
private theorem hst_g4_2_20_1 : statsWU 190 67 29 = (184275, 20474805, 7901385, 2674370205) := groupStats_190_67_29
private def ivs_g4_2_20 : List AQInterval := [⟨0, 319, 6, 2618816, 2941440, 0, 0, 0⟩, ⟨0, 307, 5, 2941441, 3308661, 46459405195, 44666368669, 0⟩, ⟨1, 212, 3, 3308662, 3879385, 20252830052, 19978398223, 0⟩, ⟨1, 198, 2, 3879386, 4786924, 102876105587, 102641188212, 0⟩, ⟨1, 205, 2, 4786925, 6000000, 0, 0, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (569296, 94307590, 35315810, 18423767050)
  | 1 => (184275, 20474805, 7901385, 2674370205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon false 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_20_0.symm | inr hi => subst hi; exact hst_g4_2_20_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_0 : statsWU 284 96 45 = (566904, 93625870, 35163389, 18229476850) := groupStats_284_96_45
private theorem hst_g4_2_21_1 : statsWU 189 67 29 = (183105, 20252505, 7849720, 2632133205) := groupStats_189_67_29
private theorem hst_g4_2_21_10 : statsWU 159 54 23 = (102144, 9448256, 3524372, 1031293504) := groupStats_159_54_23
private def ivs_g4_2_21 : List AQInterval := [⟨0, 299, 5, 2749887, 2939527, 137097106150, 134496654386, 0⟩, ⟨0, 308, 5, 2939528, 3298609, 93653686613, 91541049868, 0⟩, ⟨1, 211, 3, 3298610, 3840811, 10950360907, 10678688081, 0⟩, ⟨10, 176, 2, 3840812, 4546044, 24388823721, 24240020006, 0⟩, ⟨10, 148, 1, 4546045, 6000000, 0, 0, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (566904, 93625870, 35163389, 18229476850)
  | 1 => (183105, 20252505, 7849720, 2632133205)
  | 10 => (102144, 9448256, 3524372, 1031293504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon false 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => subst hi; exact hpT_g4_2_10.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_21_1.symm | inr hi => subst hi; exact hst_g4_2_21_10.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_0 : statsWU 283 96 45 = (564512, 92946542, 35010968, 18036547698) := groupStats_283_96_45
private theorem hst_g4_2_22_1 : statsWU 188 67 29 = (181935, 20031375, 7798055, 2590339635) := groupStats_188_67_29
private def ivs_g4_2_22 : List AQInterval := [⟨0, 306, 5, 2880958, 3219330, 94512770388, 92695007968, 0⟩, ⟨1, 209, 3, 3219331, 3701006, 19660459086, 19305278964, 0⟩, ⟨1, 220, 3, 3701007, 4295713, 0, 0, 0⟩, ⟨1, 204, 2, 4295714, 5428317, 58984910308, 58796523647, 0⟩, ⟨1, 207, 2, 5428318, 6000000, 0, 0, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564512, 92946542, 35010968, 18036547698)
  | 1 => (181935, 20031375, 7798055, 2590339635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon false 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_22_0.symm | inr hi => subst hi; exact hst_g4_2_22_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_0 : statsWU 282 96 45 = (562120, 92269606, 34858547, 17844974810) := groupStats_282_96_45
private theorem hst_g4_2_23_1 : statsWU 187 67 29 = (180765, 19811415, 7746390, 2548987155) := groupStats_187_67_29
private theorem hst_g4_2_23_10 : statsWU 157 54 23 = (100608, 9204800, 3469836, 992705344) := groupStats_157_54_23
private def ivs_g4_2_23 : List AQInterval := [⟨0, 313, 5, 3012029, 3457969, 71713639206, 66551339847, 0⟩, ⟨1, 215, 3, 3457970, 4025292, 11022632132, 10622341090, 0⟩, ⟨10, 178, 2, 4025293, 4792807, 8096709910, 7970252504, 0⟩, ⟨10, 151, 1, 4792808, 6000000, 0, 0, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (562120, 92269606, 34858547, 17844974810)
  | 1 => (180765, 19811415, 7746390, 2548987155)
  | 10 => (100608, 9204800, 3469836, 992705344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon false 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => subst hi; exact hpT_g4_2_10.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_23_1.symm | inr hi => subst hi; exact hst_g4_2_23_10.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_1 : statsWU 186 67 29 = (179595, 19592625, 7694725, 2508073425) := groupStats_186_67_29
private def ivs_g4_2_24 : List AQInterval := [⟨1, 208, 3, 3143100, 3553476, 42213039367, 41558279462, 0⟩, ⟨1, 217, 3, 3553477, 4134987, 2921541694, 2647313265, 0⟩, ⟨1, 199, 2, 4134988, 4799973, 83602460175, 83177490436, 0⟩, ⟨1, 209, 2, 4799974, 6000000, 0, 0, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (179595, 19592625, 7694725, 2508073425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon false 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_1 : statsWU 185 67 29 = (178425, 19375005, 7643060, 2467596105) := groupStats_185_67_29
private def ivs_g4_2_25 : List AQInterval := [⟨1, 212, 3, 3274171, 3802215, 27727096205, 27329351857, 0⟩, ⟨1, 222, 3, 3802216, 4351319, 0, 0, 0⟩, ⟨1, 203, 2, 4351320, 5263727, 57589479515, 57306758965, 0⟩, ⟨1, 209, 2, 5263728, 6000000, 0, 0, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178425, 19375005, 7643060, 2467596105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon false 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_1 : statsWU 184 67 29 = (177255, 19158555, 7591395, 2427552855) := groupStats_184_67_29
private def ivs_g4_2_26 : List AQInterval := [⟨1, 216, 3, 3405242, 4000953, 21227603101, 20862993463, 0⟩, ⟨1, 225, 3, 4000954, 4445042, 0, 0, 0⟩, ⟨1, 205, 2, 4445043, 5415339, 56698833457, 56436541138, 0⟩, ⟨1, 210, 2, 5415340, 6000000, 0, 0, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177255, 19158555, 7591395, 2427552855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon false 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_1 : statsWU 183 67 29 = (176085, 18943275, 7539730, 2387941335) := groupStats_183_67_29
private def ivs_g4_2_27 : List AQInterval := [⟨1, 219, 3, 3536313, 4176865, 6785110082, 6510250753, 0⟩, ⟨1, 199, 2, 4176866, 4748168, 84735915342, 84153502344, 0⟩, ⟨1, 209, 2, 4748169, 5884384, 18893358793, 18666322267, 0⟩, ⟨1, 210, 2, 5884385, 6000000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176085, 18943275, 7539730, 2387941335)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon false 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_1 : statsWU 182 67 29 = (174915, 18729165, 7488065, 2348759205) := groupStats_182_67_29
private def ivs_g4_2_28 : List AQInterval := [⟨1, 222, 3, 3667384, 4310545, 0, 0, 0⟩, ⟨1, 202, 2, 4310546, 5087970, 69897128755, 69473821641, 0⟩, ⟨1, 210, 2, 5087971, 6000000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (174915, 18729165, 7488065, 2348759205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon false 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_29_1 : statsWU 181 67 29 = (173745, 18516225, 7436400, 2310004125) := groupStats_181_67_29
private def ivs_g4_2_29 : List AQInterval := [⟨1, 225, 3, 3798455, 4394356, 0, 0, 0⟩, ⟨1, 203, 2, 4394357, 5243481, 54492255680, 54158524510, 0⟩, ⟨1, 210, 2, 5243482, 6000000, 0, 0, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173745, 18516225, 7436400, 2310004125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_29 : checkProfileCanon false 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_29_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_30_1 : statsWU 180 67 29 = (172575, 18304455, 7384735, 2271673755) := groupStats_180_67_29
private def ivs_g4_2_30 : List AQInterval := [⟨1, 227, 3, 3929526, 4394064, 0, 0, 0⟩, ⟨1, 203, 2, 4394065, 5212555, 58509585543, 58175517306, 0⟩, ⟨1, 210, 2, 5212556, 6000000, 0, 0, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (172575, 18304455, 7384735, 2271673755)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_30 : checkProfileCanon false 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_30_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_31_2 : statsWU 269 89 41 = (464079, 72387406, 26668285, 13337773834) := groupStats_269_89_41
private def ivs_g4_2_31 : List AQInterval := [⟨2, 312, 4, 4060597, 4463386, 9080026506, 8152538265, 0⟩, ⟨2, 322, 4, 4463387, 4824182, 0, 0, 0⟩, ⟨2, 300, 3, 4824183, 5379797, 147811255023, 146506653770, 0⟩, ⟨2, 308, 3, 5379798, 6000000, 0, 0, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464079, 72387406, 26668285, 13337773834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_31 : checkProfileCanon false 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_32_2 : statsWU 268 89 41 = (462021, 71833804, 26546856, 13188854896) := groupStats_268_89_41
private def ivs_g4_2_32 : List AQInterval := [⟨2, 317, 4, 4191668, 4613373, 19297769395, 18329516292, 0⟩, ⟨2, 324, 4, 4613374, 4857218, 0, 0, 0⟩, ⟨2, 300, 3, 4857219, 5407894, 123197022055, 121767505290, 0⟩, ⟨2, 308, 3, 5407895, 6000000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462021, 71833804, 26546856, 13188854896)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_32 : checkProfileCanon false 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_32_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_33_2 : statsWU 267 89 41 = (459963, 71282260, 26425427, 13041041104) := groupStats_267_89_41
private def ivs_g4_2_33 : List AQInterval := [⟨2, 320, 4, 4322739, 4727838, 0, 0, 0⟩, ⟨2, 326, 4, 4727839, 4860310, 0, 0, 0⟩, ⟨2, 300, 3, 4860311, 5365962, 138646878447, 137200648915, 0⟩, ⟨2, 308, 3, 5365963, 6000000, 0, 0, 0⟩]
private def mask_g4_2_33 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459963, 71282260, 26425427, 13041041104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_33 : checkProfileCanon false 33 4 2 ivs_g4_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_33) (mask := mask_g4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_33_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_34_2 : statsWU 266 89 41 = (457905, 70732774, 26303998, 12894328342) := groupStats_266_89_41
private def ivs_g4_2_34 : List AQInterval := [⟨2, 324, 4, 4453810, 4802728, 1455138365, 351698965, 0⟩, ⟨2, 297, 3, 4802729, 5156690, 138189769239, 135425406699, 0⟩, ⟨2, 307, 3, 5156691, 5858293, 73788598916, 72727380443, 0⟩, ⟨2, 308, 3, 5858294, 6000000, 0, 0, 0⟩]
private def mask_g4_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457905, 70732774, 26303998, 12894328342)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_34 : checkProfileCanon false 34 4 2 ivs_g4_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_34) (mask := mask_g4_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_35_1 : statsWU 175 67 29 = (166725, 17263155, 7126410, 2086310655) := groupStats_175_67_29
private def ivs_g4_2_35 : List AQInterval := [⟨1, 207, 2, 4584881, 5486417, 54860147286, 54552198291, 0⟩, ⟨1, 211, 2, 5486418, 6000000, 0, 0, 0⟩]
private def mask_g4_2_35 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166725, 17263155, 7126410, 2086310655)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_35 : checkProfileCanon false 35 4 2 ivs_g4_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_35) (mask := mask_g4_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_35_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_36_1 : statsWU 174 67 29 = (165555, 17058405, 7074745, 2050479405) := groupStats_174_67_29
private def ivs_g4_2_36 : List AQInterval := [⟨1, 210, 2, 4715952, 5727015, 48185679437, 47896066719, 0⟩, ⟨1, 211, 2, 5727016, 6000000, 0, 0, 0⟩]
private def mask_g4_2_36 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165555, 17058405, 7074745, 2050479405)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_36 : checkProfileCanon false 36 4 2 ivs_g4_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_36) (mask := mask_g4_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_36_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_37_1 : statsWU 173 67 29 = (164385, 16854825, 7023080, 2015056485) := groupStats_173_67_29
private def ivs_g4_2_37 : List AQInterval := [⟨1, 212, 2, 4847023, 5940906, 33049814547, 32804597815, 0⟩, ⟨1, 211, 2, 5940907, 6000000, 0, 0, 0⟩]
private def mask_g4_2_37 (i : Nat) : Bool := (i == 1)
private def pSt_g4_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164385, 16854825, 7023080, 2015056485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_37 : checkProfileCanon false 37 4 2 ivs_g4_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_37) (mask := mask_g4_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_1.symm)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_37_1.symm)
    (by decide +kernel)

private theorem hst_g4_2_38_2 : statsWU 262 89 41 = (449673, 68555410, 25818282, 12318405274) := groupStats_262_89_41
private def ivs_g4_2_38 : List AQInterval := [⟨2, 300, 3, 4978094, 5339640, 101713234331, 100677156644, 0⟩, ⟨2, 309, 3, 5339641, 6000000, 13741191300, 13057124163, 0⟩]
private def mask_g4_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (449673, 68555410, 25818282, 12318405274)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_38 : checkProfileCanon false 38 4 2 ivs_g4_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_38) (mask := mask_g4_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_39_2 : statsWU 261 89 41 = (447615, 68016214, 25696853, 12177135922) := groupStats_261_89_41
private def ivs_g4_2_39 : List AQInterval := [⟨2, 304, 3, 5109165, 5613883, 80937006142, 79958897756, 0⟩, ⟨2, 309, 3, 5613884, 6000000, 0, 0, 0⟩]
private def mask_g4_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (447615, 68016214, 25696853, 12177135922)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_39 : checkProfileCanon false 39 4 2 ivs_g4_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_39) (mask := mask_g4_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_40_2 : statsWU 260 89 41 = (445557, 67479076, 25575424, 12036942904) := groupStats_260_89_41
private def ivs_g4_2_40 : List AQInterval := [⟨2, 308, 3, 5240236, 5846948, 69507183435, 68202782660, 0⟩, ⟨2, 310, 3, 5846949, 6000000, 0, 0, 0⟩]
private def mask_g4_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (445557, 67479076, 25575424, 12036942904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_40 : checkProfileCanon false 40 4 2 ivs_g4_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_40) (mask := mask_g4_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_41_2 : statsWU 259 89 41 = (443499, 66943996, 25453995, 11897822104) := groupStats_259_89_41
private def ivs_g4_2_41 : List AQInterval := [⟨2, 310, 3, 5371307, 6000000, 24693862234, 24004111292, 0⟩]
private def mask_g4_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443499, 66943996, 25453995, 11897822104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_41 : checkProfileCanon false 41 4 2 ivs_g4_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_41) (mask := mask_g4_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_41_2.symm)
    (by decide +kernel)

theorem groupLo_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 2 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
