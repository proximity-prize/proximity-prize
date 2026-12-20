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
private abbrev pB_g4_2_7 := baseRank_79_36
private abbrev pT_g4_2_7 := tailRank_79_36
private theorem hpT_g4_2_7 : buildWUTables 79 36 = (pB_g4_2_7, pT_g4_2_7) := rank_eq_79_36
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g4_2_7, pT_g4_2_7)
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
private def ivs_g4_2_2 : List AQInterval := [⟨2, 249, 11, 259538, 523116, 0, 0, 0⟩, ⟨2, 250, 11, 523117, 533277, 0, 0, 0⟩, ⟨2, 252, 10, 533278, 676230, 0, 0, 0⟩, ⟨11, 243, 9, 676231, 812819, 0, 0, 0⟩, ⟨11, 244, 9, 812820, 832747, 0, 0, 0⟩, ⟨2, 264, 9, 832748, 987970, 60140418279, 58711013427, 0⟩, ⟨2, 264, 9, 987971, 1002921, 0, 0, 0⟩, ⟨11, 236, 5, 1002922, 1352735, 243162330974, 242451459598, 0⟩, ⟨11, 235, 5, 1352736, 1727282, 0, 0, 0⟩, ⟨11, 216, 2, 1727283, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_3 : List AQInterval := [⟨2, 254, 10, 390609, 650226, 87003900974, 85365793222, 0⟩, ⟨2, 254, 10, 650227, 701619, 3941719410, 2400635679, 0⟩, ⟨11, 243, 9, 701620, 802543, 0, 0, 0⟩, ⟨2, 262, 9, 802544, 945991, 55535657786, 54122508496, 0⟩, ⟨11, 252, 8, 945992, 1122686, 30211337586, 29148361749, 0⟩, ⟨11, 253, 7, 1122687, 1329466, 70579677348, 69643573977, 0⟩, ⟨11, 253, 7, 1329467, 1363901, 0, 0, 0⟩, ⟨11, 217, 2, 1363902, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_4 : List AQInterval := [⟨2, 260, 10, 521680, 780258, 0, 0, 0⟩, ⟨2, 262, 10, 780259, 803201, 0, 0, 0⟩, ⟨11, 251, 9, 803202, 940409, 0, 0, 0⟩, ⟨11, 251, 8, 940410, 1091958, 28869353547, 27812980614, 0⟩, ⟨11, 258, 8, 1091959, 1254586, 0, 0, 0⟩, ⟨11, 259, 8, 1254587, 1275442, 0, 0, 0⟩, ⟨11, 259, 7, 1275443, 1484408, 39485691330, 38561310972, 0⟩, ⟨11, 259, 7, 1484409, 1495912, 0, 0, 0⟩, ⟨11, 219, 2, 1495913, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_5 : List AQInterval := [⟨11, 247, 9, 652751, 761528, 37508871657, 36259473354, 0⟩, ⟨11, 250, 9, 761529, 909188, 0, 0, 0⟩, ⟨2, 267, 9, 909189, 1032713, 0, 0, 0⟩, ⟨11, 255, 8, 1032714, 1179039, 0, 0, 0⟩, ⟨11, 256, 8, 1179040, 1201623, 0, 0, 0⟩, ⟨2, 274, 8, 1201624, 1352883, 0, 0, 0⟩, ⟨11, 262, 7, 1352884, 1542228, 43973649477, 43031762610, 0⟩, ⟨11, 262, 7, 1542229, 1568212, 4139747515, 3244688783, 0⟩, ⟨11, 216, 1, 1568213, 6000000, 500573668184, 500342573293, 0⟩]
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
private def ivs_g4_2_6 : List AQInterval := [⟨5, 227, 7, 783822, 1080250, 0, 0, 0⟩, ⟨5, 228, 7, 1080251, 1095201, 0, 0, 0⟩, ⟨14, 244, 7, 1095202, 1310428, 16638182404, 15914532392, 0⟩, ⟨14, 245, 7, 1310429, 1339457, 0, 0, 0⟩, ⟨4, 169, 4, 1339458, 1643304, 30569238933, 30422102793, 0⟩, ⟨4, 168, 4, 1643305, 1657121, 857267928, 725328948, 0⟩, ⟨15, 157, 2, 1657122, 2873135, 181350158318, 181231711780, 0⟩, ⟨15, 156, 2, 2873136, 4304544, 0, 0, 0⟩, ⟨15, 173, 2, 4304545, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_7 : List AQInterval := [⟨3, 239, 7, 914893, 1191655, 12596781096, 11952513219, 0⟩, ⟨3, 240, 7, 1191656, 1224988, 0, 0, 0⟩, ⟨19, 216, 6, 1224989, 1425687, 0, 0, 0⟩, ⟨13, 199, 5, 1425688, 1725644, 0, 0, 0⟩, ⟨15, 167, 3, 1725645, 2233284, 113874835814, 113716126330, 0⟩, ⟨15, 167, 3, 2233285, 2675569, 0, 0, 0⟩, ⟨15, 174, 2, 2675570, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_8 : List AQInterval := [⟨12, 239, 7, 1045964, 1128587, 44910225924, 44200345857, 0⟩, ⟨12, 242, 7, 1128588, 1304232, 0, 0, 0⟩, ⟨16, 247, 7, 1304233, 1500575, 0, 0, 0⟩, ⟨17, 201, 5, 1500576, 1783434, 26095240379, 25790433307, 0⟩, ⟨17, 201, 5, 1783435, 1819640, 0, 0, 0⟩, ⟨15, 180, 4, 1819641, 2272172, 0, 0, 0⟩, ⟨15, 138, 1, 2272173, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_9 : List AQInterval := [⟨14, 247, 7, 1177035, 1290731, 20151748377, 19414153740, 0⟩, ⟨14, 250, 7, 1290732, 1376923, 0, 0, 0⟩, ⟨16, 250, 7, 1376924, 1538226, 11207600013, 10412214483, 0⟩, ⟨17, 201, 5, 1538227, 1760289, 25932040379, 25627253554, 0⟩, ⟨17, 202, 5, 1760290, 1836423, 0, 0, 0⟩, ⟨15, 181, 4, 1836424, 2241819, 29669912208, 29472577800, 0⟩, ⟨15, 181, 4, 2241820, 2298969, 0, 0, 0⟩, ⟨15, 145, 1, 2298970, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_10 : List AQInterval := [⟨16, 249, 7, 1308106, 1480795, 8734012560, 7943915070, 0⟩, ⟨16, 250, 7, 1480796, 1506708, 0, 0, 0⟩, ⟨20, 236, 6, 1506709, 1657343, 0, 0, 0⟩, ⟨20, 237, 6, 1657344, 1683149, 0, 0, 0⟩, ⟨6, 176, 4, 1683150, 1944346, 22690786970, 22523998933, 0⟩, ⟨6, 176, 4, 1944347, 1991096, 0, 0, 0⟩, ⟨9, 185, 4, 1991097, 2497470, 0, 0, 0⟩, ⟨9, 144, 1, 2497471, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_11 : List AQInterval := [⟨0, 292, 8, 1439177, 1618051, 0, 0, 0⟩, ⟨0, 294, 8, 1618052, 1659316, 0, 0, 0⟩, ⟨16, 250, 6, 1659317, 1849098, 39476734332, 38810566347, 0⟩, ⟨16, 251, 6, 1849099, 1898513, 0, 0, 0⟩, ⟨9, 182, 4, 1898514, 2249955, 46597847812, 46372848062, 0⟩, ⟨9, 181, 4, 2249956, 2282674, 0, 0, 0⟩, ⟨9, 177, 3, 2282675, 2975736, 50038010500, 49877171111, 0⟩, ⟨9, 177, 3, 2975737, 3083026, 0, 0, 0⟩, ⟨9, 179, 2, 3083027, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_12 : List AQInterval := [⟨0, 296, 8, 1570248, 1632056, 0, 0, 0⟩, ⟨2, 282, 7, 1632057, 1702143, 15245337918, 14186599659, 0⟩, ⟨2, 285, 7, 1702144, 1783423, 22682091270, 21603911127, 0⟩, ⟨16, 255, 6, 1783424, 2007068, 0, 0, 0⟩, ⟨9, 184, 4, 2007069, 2411972, 0, 0, 0⟩, ⟨9, 186, 4, 2411973, 2505327, 0, 0, 0⟩, ⟨9, 182, 3, 2505328, 3275014, 40281202836, 40118531292, 0⟩, ⟨9, 182, 3, 3275015, 3373191, 0, 0, 0⟩, ⟨9, 181, 2, 3373192, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_13 : List AQInterval := [⟨2, 289, 7, 1701319, 1839304, 31466029508, 30362240086, 0⟩, ⟨2, 290, 7, 1839305, 1882134, 0, 0, 0⟩, ⟨8, 212, 5, 1882135, 2149756, 25167004860, 24768811875, 0⟩, ⟨9, 189, 4, 2149757, 2611188, 0, 0, 0⟩, ⟨9, 166, 2, 2611189, 3489572, 151513331419, 151387907606, 0⟩, ⟨9, 166, 2, 3489573, 4413876, 0, 0, 0⟩, ⟨9, 182, 2, 4413877, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_14 : List AQInterval := [⟨0, 300, 7, 1832390, 2066398, 40156793324, 38878760602, 0⟩, ⟨0, 301, 7, 2066399, 2107492, 0, 0, 0⟩, ⟨11, 278, 6, 2107493, 2244465, 0, 0, 0⟩, ⟨0, 300, 6, 2244466, 2478441, 108810073978, 107714343656, 0⟩, ⟨0, 300, 6, 2478442, 2516289, 0, 0, 0⟩, ⟨1, 212, 4, 2516290, 2815721, 0, 0, 0⟩, ⟨0, 302, 5, 2815722, 3180134, 24260261979, 23408457588, 0⟩, ⟨0, 304, 5, 3180135, 3257000, 0, 0, 0⟩, ⟨0, 249, 2, 3257001, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_15 : List AQInterval := [⟨0, 306, 7, 1963461, 2193567, 0, 0, 0⟩, ⟨0, 297, 6, 2193568, 2387424, 95946119426, 94870027900, 0⟩, ⟨0, 299, 6, 2387425, 2474254, 27600580532, 26557227214, 0⟩, ⟨0, 308, 6, 2474255, 2747108, 0, 0, 0⟩, ⟨0, 302, 5, 2747109, 3103537, 162906534590, 161986955947, 0⟩, ⟨0, 301, 5, 3103538, 3130588, 19508274846, 18662168199, 0⟩, ⟨1, 209, 3, 3130589, 3640811, 59391522916, 59194752248, 0⟩, ⟨1, 209, 3, 3640812, 3818026, 0, 0, 0⟩, ⟨1, 198, 2, 3818027, 6000000, 0, 0, 0⟩]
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
private theorem hst_g4_2_16_7 : statsWU 207 79 36 = (274318, 33585640, 13903712, 4798587794) := groupStats_207_79_36
private def ivs_g4_2_16 : List AQInterval := [⟨0, 307, 7, 2094532, 2139336, 0, 0, 0⟩, ⟨7, 228, 5, 2139337, 2533302, 0, 0, 0⟩, ⟨0, 311, 6, 2533303, 2820381, 0, 0, 0⟩, ⟨0, 304, 5, 2820382, 3150124, 171268109479, 170337524408, 0⟩, ⟨1, 207, 3, 3150125, 3657004, 8812353484, 8633993294, 0⟩, ⟨1, 199, 2, 3657005, 6000000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || (((i == 7))))
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (578864, 97058390, 35925494, 19214634010)
  | 1 => (188955, 21375705, 8108045, 2847799305)
  | 7 => (274318, 33585640, 13903712, 4798587794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon false 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => subst hi; exact hpT_g4_2_7.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_16_1.symm | inr hi => subst hi; exact hst_g4_2_16_7.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_0 : statsWU 288 96 45 = (576472, 96367102, 35773073, 19014851778) := groupStats_288_96_45
private theorem hst_g4_2_17_1 : statsWU 193 67 29 = (187785, 21148725, 8056380, 2803765185) := groupStats_193_67_29
private def ivs_g4_2_17 : List AQInterval := [⟨0, 300, 6, 2225603, 2441157, 104061273978, 102966132804, 0⟩, ⟨0, 300, 6, 2441158, 2481208, 30058165207, 29008422968, 0⟩, ⟨0, 309, 6, 2481209, 2755149, 0, 0, 0⟩, ⟨0, 301, 5, 2755150, 3054047, 156397747199, 155483981827, 0⟩, ⟨0, 301, 5, 3054048, 3108759, 19364274846, 18518186064, 0⟩, ⟨1, 208, 3, 3108760, 3578447, 56101926681, 55907058834, 0⟩, ⟨1, 206, 3, 3578448, 3589951, 0, 0, 0⟩, ⟨0, 264, 2, 3589952, 5333357, 682843901395, 682402439777, 0⟩, ⟨0, 261, 2, 5333358, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_18 : List AQInterval := [⟨0, 308, 6, 2356674, 2679769, 57389243891, 56287948423, 0⟩, ⟨0, 308, 6, 2679770, 2715612, 0, 0, 0⟩, ⟨0, 298, 5, 2715613, 2942415, 142039385219, 141142495126, 0⟩, ⟨0, 298, 5, 2942416, 2965965, 74090649130, 73227561602, 0⟩, ⟨0, 309, 5, 2965966, 3335048, 124055309479, 123130581746, 0⟩, ⟨0, 308, 5, 3335049, 3374280, 0, 0, 0⟩, ⟨1, 213, 3, 3374281, 3992819, 0, 0, 0⟩, ⟨1, 202, 2, 3992820, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_19 : List AQInterval := [⟨0, 313, 6, 2487745, 2837530, 0, 0, 0⟩, ⟨0, 314, 6, 2837531, 2860483, 0, 0, 0⟩, ⟨0, 302, 5, 2860484, 3128085, 23620261979, 22768536988, 0⟩, ⟨0, 305, 5, 3128086, 3247986, 0, 0, 0⟩, ⟨1, 210, 3, 3247987, 3790318, 16124341911, 15940480095, 0⟩, ⟨1, 210, 3, 3790319, 3818744, 0, 0, 0⟩, ⟨1, 198, 2, 3818745, 4721170, 122386885711, 122246929316, 0⟩, ⟨1, 196, 2, 4721171, 5283830, 0, 0, 0⟩, ⟨1, 203, 2, 5283831, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_20 : List AQInterval := [⟨0, 319, 6, 2618816, 2934546, 0, 0, 0⟩, ⟨0, 307, 5, 2934547, 3260697, 112557734590, 111644402345, 0⟩, ⟨0, 307, 5, 3260698, 3316948, 0, 0, 0⟩, ⟨1, 211, 3, 3316949, 3868579, 0, 0, 0⟩, ⟨1, 212, 3, 3868580, 3925167, 0, 0, 0⟩, ⟨1, 198, 2, 3925168, 4869424, 88146895886, 88015226866, 0⟩, ⟨1, 198, 2, 4869425, 5374310, 0, 0, 0⟩, ⟨1, 205, 2, 5374311, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_21 : List AQInterval := [⟨0, 298, 5, 2749887, 2891146, 139239385219, 138342842501, 0⟩, ⟨0, 299, 5, 2891147, 2961172, 77229836301, 76361266203, 0⟩, ⟨0, 309, 5, 2961173, 3305992, 119383309479, 118459161366, 0⟩, ⟨0, 308, 5, 3305993, 3345081, 0, 0, 0⟩, ⟨1, 211, 3, 3345082, 3860205, 0, 0, 0⟩, ⟨10, 175, 2, 3860206, 4554220, 12291024129, 12219678465, 0⟩, ⟨10, 176, 2, 4554221, 4694980, 0, 0, 0⟩, ⟨10, 148, 1, 4694981, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_22 : List AQInterval := [⟨0, 306, 5, 2880958, 3208774, 105562547199, 104655088569, 0⟩, ⟨0, 306, 5, 3208775, 3253392, 0, 0, 0⟩, ⟨1, 209, 3, 3253393, 3715828, 12978745756, 12796800656, 0⟩, ⟨1, 209, 3, 3715829, 3732649, 0, 0, 0⟩, ⟨1, 220, 3, 3732650, 4292195, 0, 0, 0⟩, ⟨1, 204, 2, 4292196, 5358802, 71644490778, 71512841211, 0⟩, ⟨1, 204, 2, 5358803, 5772084, 0, 0, 0⟩, ⟨1, 207, 2, 5772085, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_23 : List AQInterval := [⟨0, 313, 5, 3012029, 3375637, 130314459730, 129369205112, 0⟩, ⟨0, 313, 5, 3375638, 3507193, 0, 0, 0⟩, ⟨1, 215, 3, 3507194, 4053691, 0, 0, 0⟩, ⟨10, 178, 2, 4053692, 4799069, 6687822382, 6616478306, 0⟩, ⟨10, 178, 2, 4799070, 4834225, 0, 0, 0⟩, ⟨10, 151, 1, 4834226, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_24 : List AQInterval := [⟨1, 208, 3, 3143100, 3512412, 51721126681, 51526802327, 0⟩, ⟨1, 208, 3, 3512413, 3648184, 0, 0, 0⟩, ⟨1, 217, 3, 3648185, 4139317, 0, 0, 0⟩, ⟨1, 199, 2, 4139318, 4753241, 90598093327, 90465104282, 0⟩, ⟨1, 199, 2, 4753242, 5025746, 0, 0, 0⟩, ⟨1, 209, 2, 5025747, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_25 : List AQInterval := [⟨1, 212, 3, 3274171, 3755753, 38732322916, 38538115280, 0⟩, ⟨1, 212, 3, 3755754, 3880775, 0, 0, 0⟩, ⟨1, 222, 3, 3880776, 4347400, 0, 0, 0⟩, ⟨1, 203, 2, 4347401, 5204621, 68310093327, 68179869387, 0⟩, ⟨1, 203, 2, 5204622, 5453823, 0, 0, 0⟩, ⟨1, 209, 2, 5453824, 5996419, 0, 0, 0⟩, ⟨1, 210, 2, 5996420, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_26 : List AQInterval := [⟨1, 216, 3, 3405242, 3977990, 25711519170, 25517439765, 0⟩, ⟨1, 216, 3, 3977991, 4073859, 0, 0, 0⟩, ⟨1, 225, 3, 4073860, 4440591, 0, 0, 0⟩, ⟨1, 204, 2, 4440592, 5348019, 54178895886, 54051441021, 0⟩, ⟨1, 205, 2, 5348020, 5625315, 0, 0, 0⟩, ⟨1, 210, 2, 5625316, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_27 : List AQInterval := [⟨1, 218, 3, 3536313, 4154461, 0, 0, 0⟩, ⟨1, 219, 3, 4154462, 4197978, 0, 0, 0⟩, ⟨1, 199, 2, 4197979, 4710411, 89846093327, 89713197577, 0⟩, ⟨1, 199, 2, 4710412, 4977507, 22710114013, 22593759665, 0⟩, ⟨1, 209, 2, 4977508, 5951221, 0, 0, 0⟩, ⟨1, 210, 2, 5951222, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_28 : List AQInterval := [⟨1, 222, 3, 3667384, 4306154, 0, 0, 0⟩, ⟨1, 201, 2, 4306155, 5042906, 62076498454, 61949083289, 0⟩, ⟨1, 202, 2, 5042907, 5319426, 0, 0, 0⟩, ⟨1, 210, 2, 5319427, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_29 : List AQInterval := [⟨1, 225, 3, 3798455, 4388386, 0, 0, 0⟩, ⟨1, 202, 2, 4388387, 5185342, 48031701030, 47907050970, 0⟩, ⟨1, 203, 2, 5185343, 5415299, 0, 0, 0⟩, ⟨1, 210, 2, 5415300, 6000000, 3519701030, 3400573240, 0⟩]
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
private def ivs_g4_2_30 : List AQInterval := [⟨1, 226, 3, 3929526, 4380864, 21904396, 0, 0⟩, ⟨1, 201, 2, 4380865, 5096582, 45068503614, 44945247024, 0⟩, ⟨1, 203, 2, 5096583, 5405244, 0, 0, 0⟩, ⟨1, 210, 2, 5405245, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_31 : List AQInterval := [⟨2, 313, 4, 4060597, 4407365, 63521612442, 62883471069, 0⟩, ⟨2, 312, 4, 4407366, 4463787, 0, 0, 0⟩, ⟨2, 322, 4, 4463788, 4818063, 0, 0, 0⟩, ⟨2, 297, 3, 4818064, 5257170, 96370085889, 95915827770, 0⟩, ⟨2, 300, 3, 5257171, 5501110, 0, 0, 0⟩, ⟨2, 308, 3, 5501111, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_32 : List AQInterval := [⟨2, 317, 4, 4191668, 4587572, 30593612442, 29959556199, 0⟩, ⟨2, 317, 4, 4587573, 4637084, 0, 0, 0⟩, ⟨2, 325, 4, 4637085, 4869285, 0, 0, 0⟩, ⟨2, 299, 3, 4869286, 5367171, 105890072474, 105429307525, 0⟩, ⟨2, 300, 3, 5367172, 5482774, 0, 0, 0⟩, ⟨2, 300, 3, 5482775, 5493041, 29253306054, 28815380118, 0⟩, ⟨2, 308, 3, 5493042, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_33 : List AQInterval := [⟨2, 320, 4, 4322739, 4720772, 0, 0, 0⟩, ⟨2, 325, 4, 4720773, 4839696, 0, 0, 0⟩, ⟨2, 299, 3, 4839697, 5286778, 145976452414, 145502750426, 0⟩, ⟨2, 300, 3, 5286779, 5461954, 0, 0, 0⟩, ⟨2, 300, 3, 5461955, 5476557, 29250106054, 28812180515, 0⟩, ⟨2, 308, 3, 5476558, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_34 : List AQInterval := [⟨2, 323, 4, 4453810, 4777330, 0, 0, 0⟩, ⟨2, 324, 4, 4777331, 4790142, 0, 0, 0⟩, ⟨2, 296, 3, 4790143, 4994575, 171538052414, 171061179190, 0⟩, ⟨2, 297, 3, 4994576, 5200604, 55563706054, 55122515984, 0⟩, ⟨2, 307, 3, 5200605, 5871934, 62754059091, 62293332651, 0⟩, ⟨2, 307, 3, 5871935, 5937544, 0, 0, 0⟩, ⟨2, 309, 3, 5937545, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_35 : List AQInterval := [⟨1, 205, 2, 4584881, 5422022, 38140498454, 38016052849, 0⟩, ⟨1, 207, 2, 5422023, 5724533, 0, 0, 0⟩, ⟨1, 211, 2, 5724534, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_36 : List AQInterval := [⟨1, 208, 2, 4715952, 5687588, 29487695886, 29363304273, 0⟩, ⟨1, 210, 2, 5687589, 5960664, 0, 0, 0⟩, ⟨1, 211, 2, 5960665, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_37 : List AQInterval := [⟨1, 212, 2, 4847023, 5902909, 38799685711, 38670099353, 0⟩, ⟨1, 212, 2, 5902910, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_38 : List AQInterval := [⟨2, 300, 3, 4978094, 5239265, 147870845748, 147394262334, 0⟩, ⟨2, 300, 3, 5239266, 5366686, 69266085889, 68815190360, 0⟩, ⟨2, 309, 3, 5366687, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_39 : List AQInterval := [⟨2, 305, 3, 5109165, 5565543, 130043632453, 129563982611, 0⟩, ⟨2, 304, 3, 5565544, 5674189, 7426099328, 6988211107, 0⟩, ⟨2, 309, 3, 5674190, 5998708, 0, 0, 0⟩, ⟨2, 310, 3, 5998709, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_40 : List AQInterval := [⟨2, 307, 3, 5240236, 5800274, 60712459091, 60251985937, 0⟩, ⟨2, 308, 3, 5800275, 5924084, 0, 0, 0⟩, ⟨2, 310, 3, 5924085, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_2_41 : List AQInterval := [⟨2, 310, 3, 5371307, 5993738, 34370059091, 33912854041, 0⟩, ⟨2, 310, 3, 5993739, 6000000, 0, 0, 0⟩]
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
