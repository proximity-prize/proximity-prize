import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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
private abbrev pB_g4_1_5 := baseRank_66_33
private abbrev pT_g4_1_5 := tailRank_66_33
private theorem hpT_g4_1_5 : buildWUTables 66 33 = (pB_g4_1_5, pT_g4_1_5) := rank_eq_66_33
private abbrev pB_g4_1_6 := baseRank_56_26
private abbrev pT_g4_1_6 := tailRank_56_26
private theorem hpT_g4_1_6 : buildWUTables 56 26 = (pB_g4_1_6, pT_g4_1_6) := rank_eq_56_26
private abbrev pB_g4_1_7 := baseRank_79_37
private abbrev pT_g4_1_7 := tailRank_79_37
private theorem hpT_g4_1_7 : buildWUTables 79 37 = (pB_g4_1_7, pT_g4_1_7) := rank_eq_79_37
private abbrev pB_g4_1_8 := baseRank_76_35
private abbrev pT_g4_1_8 := tailRank_76_35
private theorem hpT_g4_1_8 : buildWUTables 76 35 = (pB_g4_1_8, pT_g4_1_8) := rank_eq_76_35
private abbrev pB_g4_1_9 := baseRank_67_31
private abbrev pT_g4_1_9 := tailRank_67_31
private theorem hpT_g4_1_9 : buildWUTables 67 31 = (pB_g4_1_9, pT_g4_1_9) := rank_eq_67_31
private abbrev pB_g4_1_10 := baseRank_54_24
private abbrev pT_g4_1_10 := tailRank_54_24
private theorem hpT_g4_1_10 : buildWUTables 54 24 = (pB_g4_1_10, pT_g4_1_10) := rank_eq_54_24
private abbrev pB_g4_1_11 := baseRank_84_42
private abbrev pT_g4_1_11 := tailRank_84_42
private theorem hpT_g4_1_11 : buildWUTables 84 42 = (pB_g4_1_11, pT_g4_1_11) := rank_eq_84_42
private abbrev pB_g4_1_12 := baseRank_73_37
private abbrev pT_g4_1_12 := tailRank_73_37
private theorem hpT_g4_1_12 : buildWUTables 73 37 = (pB_g4_1_12, pT_g4_1_12) := rank_eq_73_37
private abbrev pB_g4_1_13 := baseRank_59_27
private abbrev pT_g4_1_13 := tailRank_59_27
private theorem hpT_g4_1_13 : buildWUTables 59 27 = (pB_g4_1_13, pT_g4_1_13) := rank_eq_59_27
private abbrev pB_g4_1_14 := baseRank_75_35
private abbrev pT_g4_1_14 := tailRank_75_35
private theorem hpT_g4_1_14 : buildWUTables 75 35 = (pB_g4_1_14, pT_g4_1_14) := rank_eq_75_35
private abbrev pB_g4_1_15 := baseRank_62_29
private abbrev pT_g4_1_15 := tailRank_62_29
private theorem hpT_g4_1_15 : buildWUTables 62 29 = (pB_g4_1_15, pT_g4_1_15) := rank_eq_62_29
private abbrev pB_g4_1_16 := baseRank_80_37
private abbrev pT_g4_1_16 := tailRank_80_37
private theorem hpT_g4_1_16 : buildWUTables 80 37 = (pB_g4_1_16, pT_g4_1_16) := rank_eq_80_37
private abbrev pB_g4_1_17 := baseRank_64_30
private abbrev pT_g4_1_17 := tailRank_64_30
private theorem hpT_g4_1_17 : buildWUTables 64 30 = (pB_g4_1_17, pT_g4_1_17) := rank_eq_64_30
private abbrev pB_g4_1_18 := baseRank_87_42
private abbrev pT_g4_1_18 := tailRank_87_42
private theorem hpT_g4_1_18 : buildWUTables 87 42 = (pB_g4_1_18, pT_g4_1_18) := rank_eq_87_42
private abbrev pB_g4_1_21 := baseRank_87_41
private abbrev pT_g4_1_21 := tailRank_87_41
private theorem hpT_g4_1_21 : buildWUTables 87 41 = (pB_g4_1_21, pT_g4_1_21) := rank_eq_87_41
private abbrev pB_g4_1_34 := baseRank_76_35
private abbrev pT_g4_1_34 := tailRank_76_35
private theorem hpT_g4_1_34 : buildWUTables 76 35 = (pB_g4_1_34, pT_g4_1_34) := rank_eq_76_35
private abbrev pB_g4_1_37 := baseRank_95_46
private abbrev pT_g4_1_37 := tailRank_95_46
private theorem hpT_g4_1_37 : buildWUTables 95 46 = (pB_g4_1_37, pT_g4_1_37) := rank_eq_95_46
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 34 => (pB_g4_1_34, pT_g4_1_34)
  | 37 => (pB_g4_1_37, pT_g4_1_37)
  | 21 => (pB_g4_1_21, pT_g4_1_21)
  | 0 => (pB_g4_1_0, pT_g4_1_0)
  | 1 => (pB_g4_1_1, pT_g4_1_1)
  | 2 => (pB_g4_1_2, pT_g4_1_2)
  | 3 => (pB_g4_1_3, pT_g4_1_3)
  | 5 => (pB_g4_1_5, pT_g4_1_5)
  | 6 => (pB_g4_1_6, pT_g4_1_6)
  | 7 => (pB_g4_1_7, pT_g4_1_7)
  | 8 => (pB_g4_1_8, pT_g4_1_8)
  | 9 => (pB_g4_1_9, pT_g4_1_9)
  | 10 => (pB_g4_1_10, pT_g4_1_10)
  | 11 => (pB_g4_1_11, pT_g4_1_11)
  | 12 => (pB_g4_1_12, pT_g4_1_12)
  | 13 => (pB_g4_1_13, pT_g4_1_13)
  | 14 => (pB_g4_1_14, pT_g4_1_14)
  | 15 => (pB_g4_1_15, pT_g4_1_15)
  | 16 => (pB_g4_1_16, pT_g4_1_16)
  | 17 => (pB_g4_1_17, pT_g4_1_17)
  | 18 => (pB_g4_1_18, pT_g4_1_18)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_11 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_42
private def ivs_g4_1_3 : List AQInterval := [⟨11, 240, 10, 390609, 630256, 0, 0, 0⟩, ⟨11, 242, 10, 630257, 653186, 0, 0, 0⟩, ⟨11, 243, 9, 653187, 786626, 39320942313, 38099234760, 0⟩, ⟨11, 243, 9, 786627, 805136, 0, 0, 0⟩, ⟨11, 250, 9, 805137, 940235, 962977959, 0, 0⟩, ⟨11, 251, 8, 940236, 1102348, 31893353547, 30836380350, 0⟩, ⟨11, 259, 8, 1102349, 1288248, 0, 0, 0⟩, ⟨11, 260, 8, 1288249, 1309053, 0, 0, 0⟩, ⟨11, 217, 2, 1309054, 6000000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 11)
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon false 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_11.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_3_11.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_2 : statsWU 296 89 42 = (521160, 88370504, 30077898, 17843330912) := groupStats_296_89_42
private theorem hst_g4_1_4_11 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) := groupStats_280_84_42
private def ivs_g4_1_4 : List AQInterval := [⟨2, 256, 10, 521680, 561528, 125413458120, 123753572139, 0⟩, ⟨2, 259, 10, 561529, 767951, 45970409421, 44380445859, 0⟩, ⟨2, 259, 10, 767952, 778243, 0, 0, 0⟩, ⟨11, 250, 9, 778244, 929617, 604977959, 0, 0⟩, ⟨2, 268, 9, 929618, 1072908, 16745317399, 15360646904, 0⟩, ⟨11, 257, 8, 1072909, 1237038, 0, 0, 0⟩, ⟨11, 258, 8, 1237039, 1258519, 0, 0, 0⟩, ⟨11, 258, 7, 1258520, 1460058, 40495705340, 39576686467, 0⟩, ⟨11, 219, 2, 1460059, 6000000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (521160, 88370504, 30077898, 17843330912)
  | 11 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon false 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => subst hi; exact hpT_g4_1_11.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_4_2.symm | inr hi => subst hi; exact hst_g4_1_4_11.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_2 : statsWU 295 89 42 = (519096, 87759560, 29955950, 17662491488) := groupStats_295_89_42
private theorem hst_g4_1_5_11 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_42
private def ivs_g4_1_5 : List AQInterval := [⟨11, 247, 9, 652751, 765600, 40918871657, 39668796469, 0⟩, ⟨11, 250, 9, 765601, 916543, 176977959, 0, 0⟩, ⟨2, 266, 9, 916544, 1025344, 12764557341, 11396237688, 0⟩, ⟨11, 255, 8, 1025345, 1160455, 36173289930, 35090211204, 0⟩, ⟨11, 255, 8, 1160456, 1182090, 0, 0, 0⟩, ⟨11, 263, 8, 1182091, 1347672, 0, 0, 0⟩, ⟨11, 262, 7, 1347673, 1541931, 46541649477, 45599252862, 0⟩, ⟨11, 262, 7, 1541932, 1568146, 6579747515, 5684204443, 0⟩, ⟨11, 216, 1, 1568147, 6000000, 501203668184, 500972448238, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (519096, 87759560, 29955950, 17662491488)
  | 11 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon false 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => subst hi; exact hpT_g4_1_11.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_5_2.symm | inr hi => subst hi; exact hst_g4_1_5_11.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_5 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) := groupStats_253_66_33
private theorem hst_g4_1_6_6 : statsWU 185 56 26 = (132246, 14025330, 4786740, 1771834140) := groupStats_185_56_26
private theorem hst_g4_1_6_12 : statsWU 263 73 37 = (319865, 47735106, 15184097, 8540693572) := groupStats_263_73_37
private theorem hst_g4_1_6_13 : statsWU 211 59 27 = (168630, 20205724, 6440168, 2902244422) := groupStats_211_59_27
private def ivs_g4_1_6 : List AQInterval := [⟨5, 226, 7, 783822, 1073207, 0, 0, 0⟩, ⟨5, 228, 7, 1073208, 1110020, 0, 0, 0⟩, ⟨12, 241, 7, 1110021, 1323264, 0, 0, 0⟩, ⟨13, 195, 5, 1323265, 1579147, 33704939709, 33438622581, 0⟩, ⟨13, 195, 5, 1579148, 1612677, 0, 0, 0⟩, ⟨6, 166, 3, 1612678, 2245144, 89951691636, 89818111458, 0⟩, ⟨6, 166, 3, 2245145, 2705767, 0, 0, 0⟩, ⟨6, 173, 2, 2705768, 6000000, 0, 0, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (255476, 36421803, 10977087, 6256783819)
  | 6 => (132246, 14025330, 4786740, 1771834140)
  | 12 => (319865, 47735106, 15184097, 8540693572)
  | 13 => (168630, 20205724, 6440168, 2902244422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon false 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => subst hi; exact hpT_g4_1_13.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_12.symm | inr hi => subst hi; exact hst_g4_1_6_13.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_3 : statsWU 262 69 35 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_35
private theorem hst_g4_1_7_13 : statsWU 210 59 27 = (167706, 20010760, 6404090, 2861107018) := groupStats_210_59_27
private theorem hst_g4_1_7_14 : statsWU 267 75 35 = (340218, 51615228, 16555080, 9379029210) := groupStats_267_75_35
private theorem hst_g4_1_7_15 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) := groupStats_184_62_29
private def ivs_g4_1_7 : List AQInterval := [⟨3, 239, 7, 914893, 1191655, 12596781096, 11952513219, 0⟩, ⟨3, 240, 7, 1191656, 1224988, 0, 0, 0⟩, ⟨14, 248, 7, 1224989, 1416742, 0, 0, 0⟩, ⟨13, 198, 5, 1416743, 1644420, 37100124159, 36827212464, 0⟩, ⟨13, 198, 5, 1644421, 1708708, 0, 0, 0⟩, ⟨15, 178, 4, 1708709, 2109934, 56015507791, 55813151333, 0⟩, ⟨15, 178, 4, 2109935, 2219370, 0, 0, 0⟩, ⟨15, 174, 2, 2219371, 6000000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 3) || ((i == 13) || ((i == 14) || ((i == 15))))
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (287910, 42550410, 12931380, 7571389560)
  | 13 => (167706, 20010760, 6404090, 2861107018)
  | 14 => (340218, 51615228, 16555080, 9379029210)
  | 15 => (157080, 16798805, 6280320, 2120360105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon false 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_14.symm | inr hi => subst hi; exact hpT_g4_1_15.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_14.symm | inr hi => subst hi; exact hst_g4_1_7_15.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_6 : statsWU 183 56 26 = (130572, 13716477, 4724658, 1714850343) := groupStats_183_56_26
private theorem hst_g4_1_8_12 : statsWU 261 73 37 = (317053, 46996956, 15047715, 8346928494) := groupStats_261_73_37
private theorem hst_g4_1_8_14 : statsWU 266 75 35 = (338742, 51221136, 16481670, 9273806646) := groupStats_266_75_35
private theorem hst_g4_1_8_15 : statsWU 183 62 29 = (156060, 16611125, 6238405, 2085826985) := groupStats_183_62_29
private def ivs_g4_1_8 : List AQInterval := [⟨12, 239, 7, 1045964, 1128587, 44910225924, 44200345857, 0⟩, ⟨12, 242, 7, 1128588, 1304232, 0, 0, 0⟩, ⟨14, 252, 7, 1304233, 1495401, 0, 0, 0⟩, ⟨15, 182, 5, 1495402, 1765518, 6517787506, 6273818699, 0⟩, ⟨6, 178, 4, 1765519, 2153871, 0, 0, 0⟩, ⟨6, 180, 4, 2153872, 2246864, 0, 0, 0⟩, ⟨6, 139, 1, 2246865, 6000000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 6) || ((i == 12) || ((i == 14) || ((i == 15))))
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (130572, 13716477, 4724658, 1714850343)
  | 12 => (317053, 46996956, 15047715, 8346928494)
  | 14 => (338742, 51221136, 16481670, 9273806646)
  | 15 => (156060, 16611125, 6238405, 2085826985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon false 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_14.symm | inr hi => subst hi; exact hpT_g4_1_15.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_8_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_14.symm | inr hi => subst hi; exact hst_g4_1_8_15.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_7 : statsWU 214 79 37 = (286767, 36123655, 14580467, 5325613683) := groupStats_214_79_37
private theorem hst_g4_1_9_14 : statsWU 265 75 35 = (337266, 50828520, 16408260, 9169370790) := groupStats_265_75_35
private theorem hst_g4_1_9_15 : statsWU 182 62 29 = (155040, 16424465, 6196490, 2051668205) := groupStats_182_62_29
private def ivs_g4_1_9 : List AQInterval := [⟨14, 248, 7, 1177035, 1314381, 45793337069, 45048071995, 0⟩, ⟨14, 249, 7, 1314382, 1400081, 0, 0, 0⟩, ⟨14, 254, 7, 1400082, 1515323, 0, 0, 0⟩, ⟨15, 181, 5, 1515324, 1714507, 0, 0, 0⟩, ⟨15, 182, 5, 1714508, 1748461, 0, 0, 0⟩, ⟨15, 178, 4, 1748462, 2060222, 55362707791, 55160432321, 0⟩, ⟨15, 178, 4, 2060223, 2160883, 0, 0, 0⟩, ⟨7, 187, 2, 2160884, 3705369, 346492367288, 346277593861, 0⟩, ⟨7, 185, 2, 3705370, 5308760, 0, 0, 0⟩, ⟨7, 236, 3, 5308761, 6000000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 7) || ((i == 14) || ((i == 15)))
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (286767, 36123655, 14580467, 5325613683)
  | 14 => (337266, 50828520, 16408260, 9169370790)
  | 15 => (155040, 16424465, 6196490, 2051668205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon false 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_14.symm | inr hi => subst hi; exact hpT_g4_1_15.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_9_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_14.symm | inr hi => subst hi; exact hst_g4_1_9_15.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_2 : statsWU 290 89 42 = (508776, 84735800, 29346210, 16776509168) := groupStats_290_89_42
private theorem hst_g4_1_10_9 : statsWU 181 67 31 = (175824, 18739168, 7569248, 2337736368) := groupStats_181_67_31
private theorem hst_g4_1_10_16 : statsWU 257 80 37 = (364496, 53892322, 18860046, 9462860814) := groupStats_257_80_37
private theorem hst_g4_1_10_17 : statsWU 207 64 30 = (190960, 22720985, 7904690, 3213651735) := groupStats_207_64_30
private def ivs_g4_1_10 : List AQInterval := [⟨2, 283, 8, 1308106, 1476734, 27443224977, 26179335777, 0⟩, ⟨2, 284, 8, 1476735, 1507336, 0, 0, 0⟩, ⟨16, 254, 7, 1507337, 1644193, 0, 0, 0⟩, ⟨17, 204, 5, 1644194, 1884256, 13468052370, 13169572287, 0⟩, ⟨17, 204, 5, 1884257, 1896434, 0, 0, 0⟩, ⟨9, 182, 4, 1896435, 2274631, 56681047812, 56454797115, 0⟩, ⟨9, 182, 4, 2274632, 2372220, 0, 0, 0⟩, ⟨9, 135, 0, 2372221, 6000000, 335184000000, 335142416235, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 16) || ((i == 17))))
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (508776, 84735800, 29346210, 16776509168)
  | 9 => (175824, 18739168, 7569248, 2337736368)
  | 16 => (364496, 53892322, 18860046, 9462860814)
  | 17 => (190960, 22720985, 7904690, 3213651735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon false 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_16.symm | inr hi => subst hi; exact hpT_g4_1_17.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_9.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_16.symm | inr hi => subst hi; exact hst_g4_1_10_17.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_8 : statsWU 206 76 35 = (255528, 30981762, 12483366, 4396986342) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 35 = (57456, 3053610, 2508240, 175873950)) (by decide +kernel : tailPlate 76 35 = (1512, 76146)) (by decide +kernel)
private theorem hst_g4_1_11_15 : statsWU 180 62 29 = (153000, 16054205, 6112660, 1984465505) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 62 29 = (31620, 1367225, 1124775, 64112525)) (by decide +kernel : tailPlate 62 29 = (1020, 41915)) (by decide +kernel)
private theorem hst_g4_1_11_34 : statsWU 244 76 35 = (312984, 43938090, 15376914, 7325547390) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 35 = (57456, 3053610, 2508240, 175873950)) (by decide +kernel : tailPlate 76 35 = (1512, 76146)) (by decide +kernel)
private theorem hst_g4_1_11_37 : statsWU 295 95 46 = (583975, 99544825, 35950394, 20087754175) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 95 46 = (111625, 7436575, 6126215, 536400425)) (by decide +kernel : tailPlate 95 46 = (2350, 148379)) (by decide +kernel)
private def ivs_g4_1_11 : List AQInterval := [⟨37, 291, 8, 1439177, 1638380, 5353261233, 3947706156, 0⟩, ⟨34, 240, 6, 1638381, 1804425, 19214566739, 18643178137, 0⟩, ⟨8, 209, 5, 1804426, 2103011, 35381428565, 34991379241, 0⟩, ⟨15, 188, 4, 2103012, 2586547, 0, 0, 0⟩, ⟨37, 230, 1, 2586548, 6000000, 960885976478, 960598628275, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 8) || ((i == 15) || ((i == 34) || (((i == 37)))))
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (255528, 30981762, 12483366, 4396986342)
  | 15 => (153000, 16054205, 6112660, 1984465505)
  | 34 => (312984, 43938090, 15376914, 7325547390)
  | 37 => (583975, 99544825, 35950394, 20087754175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon false 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_34.symm | inr hi => subst hi; exact hpT_g4_1_37.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_11_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_34.symm | inr hi => subst hi; exact hst_g4_1_11_37.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_0 : statsWU 293 96 46 = (589662, 100057172, 36650788, 20069619178) := groupStats_293_96_46
private theorem hst_g4_1_12_7 : statsWU 211 79 37 = (281865, 35079529, 14323568, 5103211577) := groupStats_211_79_37
private theorem hst_g4_1_12_8 : statsWU 205 76 35 = (254016, 30670290, 12407220, 4332823110) := groupStats_205_76_35
private theorem hst_g4_1_12_9 : statsWU 179 67 31 = (173456, 18311744, 7464128, 2260585744) := groupStats_179_67_31
private theorem hst_g4_1_12_18 : statsWU 262 87 42 = (434171, 65993003, 24443737, 11845402339) := groupStats_262_87_42
private def ivs_g4_1_12 : List AQInterval := [⟨0, 296, 8, 1570248, 1676723, 0, 0, 0⟩, ⟨18, 267, 7, 1676724, 1793710, 0, 0, 0⟩, ⟨18, 268, 7, 1793711, 1816466, 0, 0, 0⟩, ⟨8, 208, 5, 1816467, 2043666, 31867836539, 31481388799, 0⟩, ⟨8, 209, 5, 2043667, 2106889, 0, 0, 0⟩, ⟨9, 187, 4, 2106890, 2566231, 0, 0, 0⟩, ⟨7, 190, 2, 2566232, 3857242, 310351570700, 310142635555, 0⟩, ⟨7, 189, 2, 3857243, 5294083, 0, 0, 0⟩, ⟨7, 241, 3, 5294084, 6000000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 0) || ((i == 7) || ((i == 8) || ((i == 9) || ((i == 18)))))
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (589662, 100057172, 36650788, 20069619178)
  | 7 => (281865, 35079529, 14323568, 5103211577)
  | 8 => (254016, 30670290, 12407220, 4332823110)
  | 9 => (173456, 18311744, 7464128, 2260585744)
  | 18 => (434171, 65993003, 24443737, 11845402339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon false 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => subst hi; exact hpT_g4_1_18.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_9.symm | inr hi => subst hi; exact hst_g4_1_12_18.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_0 : statsWU 292 96 46 = (587265, 99354851, 36497897, 19863839125) := groupStats_292_96_46
private theorem hst_g4_1_13_2 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private theorem hst_g4_1_13_8 : statsWU 204 76 35 = (252504, 30360330, 12331074, 4269281310) := groupStats_204_76_35
private theorem hst_g4_1_13_21 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) := groupStats_261_87_41
private def ivs_g4_1_13 : List AQInterval := [⟨21, 270, 7, 1701319, 1768107, 0, 0, 0⟩, ⟨2, 288, 7, 1768108, 1824322, 54934844895, 53834252514, 0⟩, ⟨0, 295, 7, 1824323, 1970381, 47193681563, 45949806721, 0⟩, ⟨8, 215, 5, 1970382, 2309725, 7771820626, 7382044835, 0⟩, ⟨8, 210, 4, 2309726, 2823294, 23589651751, 23289670214, 0⟩, ⟨8, 172, 1, 2823295, 5946475, 378735805706, 378611684053, 0⟩, ⟨8, 178, 1, 5946476, 6000000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 8) || (((i == 21)))))
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (587265, 99354851, 36497897, 19863839125)
  | 2 => (502584, 82946312, 28980366, 16259343008)
  | 8 => (252504, 30360330, 12331074, 4269281310)
  | 21 => (431319, 65341703, 24254678, 11685888193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon false 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_8.symm | inr hi => subst hi; exact hpT_g4_1_21.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_8.symm | inr hi => subst hi; exact hst_g4_1_13_21.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_0 : statsWU 291 96 46 = (584868, 98654927, 36345006, 19659461317) := groupStats_291_96_46
private theorem hst_g4_1_14_1 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) := groupStats_196_67_30
private def ivs_g4_1_14 : List AQInterval := [⟨0, 298, 7, 1832390, 2027913, 55465628475, 54199651452, 0⟩, ⟨0, 299, 7, 2027914, 2070752, 0, 0, 0⟩, ⟨0, 307, 7, 2070753, 2265259, 0, 0, 0⟩, ⟨0, 300, 6, 2265260, 2477156, 127290073978, 126192050981, 0⟩, ⟨0, 300, 6, 2477157, 2516978, 0, 0, 0⟩, ⟨1, 212, 4, 2516979, 2844520, 0, 0, 0⟩, ⟨0, 303, 5, 2844521, 3218219, 43460249130, 42600961686, 0⟩, ⟨0, 305, 5, 3218220, 3299370, 0, 0, 0⟩, ⟨0, 247, 2, 3299371, 6000000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (584868, 98654927, 36345006, 19659461317)
  | 1 => (192603, 21983247, 8294391, 2957370767)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon false 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_14_0.symm | inr hi => subst hi; exact hst_g4_1_14_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_0 : statsWU 290 96 46 = (582471, 97957400, 36192115, 19456480960) := groupStats_290_96_46
private theorem hst_g4_1_15_1 : statsWU 195 67 30 = (191425, 21752359, 8242218, 2912116719) := groupStats_195_67_30
private theorem hst_g4_1_15_10 : statsWU 165 54 24 = (107725, 10290450, 3737575, 1163519900) := groupStats_165_54_24
private def ivs_g4_1_15 : List AQInterval := [⟨0, 306, 7, 1963461, 2228831, 0, 0, 0⟩, ⟨0, 307, 7, 2228832, 2250983, 0, 0, 0⟩, ⟨0, 299, 6, 2250984, 2439610, 121946089087, 120854727353, 0⟩, ⟨0, 299, 6, 2439611, 2473352, 45184580532, 44139045699, 0⟩, ⟨0, 308, 6, 2473353, 2760411, 0, 0, 0⟩, ⟨10, 178, 3, 2760412, 3071426, 0, 0, 0⟩, ⟨10, 179, 3, 3071427, 3126923, 0, 0, 0⟩, ⟨1, 209, 3, 3126924, 3646358, 70245922916, 70047805624, 0⟩, ⟨1, 208, 3, 3646359, 3792918, 0, 0, 0⟩, ⟨1, 197, 2, 3792919, 6000000, 0, 0, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (582471, 97957400, 36192115, 19456480960)
  | 1 => (191425, 21752359, 8242218, 2912116719)
  | 10 => (107725, 10290450, 3737575, 1163519900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon false 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_1.symm | inr hi => subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_15_1.symm | inr hi => subst hi; exact hst_g4_1_15_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_0 : statsWU 289 96 46 = (580074, 97262270, 36039224, 19254893260) := groupStats_289_96_46
private theorem hst_g4_1_16_1 : statsWU 194 67 30 = (190247, 21522649, 8190045, 2867323269) := groupStats_194_67_30
private def ivs_g4_1_16 : List AQInterval := [⟨0, 310, 7, 2094532, 2278723, 0, 0, 0⟩, ⟨0, 301, 6, 2278724, 2477772, 128022858912, 126918763800, 0⟩, ⟨0, 301, 6, 2477773, 2527514, 0, 0, 0⟩, ⟨0, 311, 6, 2527515, 2826046, 15850089087, 14771889888, 0⟩, ⟨0, 304, 5, 2826047, 3148197, 186964109479, 186031577123, 0⟩, ⟨0, 304, 5, 3148198, 3239678, 0, 0, 0⟩, ⟨1, 210, 3, 3239679, 3818113, 26677941911, 26492770789, 0⟩, ⟨1, 210, 3, 3818114, 3870345, 0, 0, 0⟩, ⟨1, 199, 2, 3870346, 6000000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (580074, 97262270, 36039224, 19254893260)
  | 1 => (190247, 21522649, 8190045, 2867323269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon false 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_16_0.symm | inr hi => subst hi; exact hst_g4_1_16_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_0 : statsWU 288 96 46 = (577677, 96569537, 35886333, 19054693423) := groupStats_288_96_46
private theorem hst_g4_1_17_1 : statsWU 193 67 30 = (189069, 21294117, 8137872, 2822988061) := groupStats_193_67_30
private def ivs_g4_1_17 : List AQInterval := [⟨0, 297, 6, 2225603, 2349995, 111645319426, 110567280218, 0⟩, ⟨0, 298, 6, 2349996, 2408979, 40029395886, 38990596158, 0⟩, ⟨0, 307, 6, 2408980, 2673049, 74330058912, 73232625063, 0⟩, ⟨0, 316, 6, 2673050, 2946869, 0, 0, 0⟩, ⟨0, 308, 5, 2946870, 3317474, 136199322016, 135278064857, 0⟩, ⟨0, 308, 5, 3317475, 3391396, 0, 0, 0⟩, ⟨1, 213, 3, 3391397, 4003409, 11599541911, 11416241453, 0⟩, ⟨1, 213, 3, 4003410, 4023624, 0, 0, 0⟩, ⟨1, 200, 2, 4023625, 6000000, 0, 0, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (577677, 96569537, 35886333, 19054693423)
  | 1 => (189069, 21294117, 8137872, 2822988061)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon false 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_17_0.symm | inr hi => subst hi; exact hst_g4_1_17_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_0 : statsWU 287 96 46 = (575280, 95879201, 35733442, 18855876655) := groupStats_287_96_46
private theorem hst_g4_1_18_1 : statsWU 192 67 30 = (187891, 21066763, 8085699, 2779108739) := groupStats_192_67_30
private def ivs_g4_1_18 : List AQInterval := [⟨0, 307, 6, 2356674, 2661361, 72429258912, 71332060881, 0⟩, ⟨0, 307, 6, 2661362, 2701772, 0, 0, 0⟩, ⟨1, 216, 4, 2701773, 2955420, 0, 0, 0⟩, ⟨0, 308, 5, 2955421, 3308949, 135037722016, 134116608968, 0⟩, ⟨0, 308, 5, 3308950, 3382384, 0, 0, 0⟩, ⟨1, 212, 3, 3382385, 3961474, 0, 0, 0⟩, ⟨1, 201, 2, 3961475, 6000000, 0, 0, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (575280, 95879201, 35733442, 18855876655)
  | 1 => (187891, 21066763, 8085699, 2779108739)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon false 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_18_0.symm | inr hi => subst hi; exact hst_g4_1_18_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_0 : statsWU 286 96 46 = (572883, 95191262, 35580551, 18658438162) := groupStats_286_96_46
private theorem hst_g4_1_19_1 : statsWU 191 67 30 = (186713, 20840587, 8033526, 2735682947) := groupStats_191_67_30
private def ivs_g4_1_19 : List AQInterval := [⟨0, 311, 6, 2487745, 2800585, 0, 0, 0⟩, ⟨0, 313, 6, 2800586, 2851246, 0, 0, 0⟩, ⟨0, 304, 5, 2851247, 3115496, 182704909479, 181772905530, 0⟩, ⟨0, 303, 5, 3115497, 3168177, 42612249130, 41753066891, 0⟩, ⟨1, 206, 3, 3168178, 3567691, 15893957365, 15716259371, 0⟩, ⟨1, 208, 3, 3567692, 3714134, 0, 0, 0⟩, ⟨1, 219, 3, 3714135, 4314430, 0, 0, 0⟩, ⟨1, 203, 2, 4314431, 6000000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (572883, 95191262, 35580551, 18658438162)
  | 1 => (186713, 20840587, 8033526, 2735682947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon false 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_19_0.symm | inr hi => subst hi; exact hst_g4_1_19_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_0 : statsWU 285 96 46 = (570486, 94505720, 35427660, 18462373150) := groupStats_285_96_46
private theorem hst_g4_1_20_1 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) := groupStats_190_67_30
private def ivs_g4_1_20 : List AQInterval := [⟨0, 318, 6, 2618816, 2951983, 0, 0, 0⟩, ⟨0, 319, 6, 2951984, 2972204, 0, 0, 0⟩, ⟨0, 308, 5, 2972205, 3289900, 132333722016, 131412944433, 0⟩, ⟨0, 308, 5, 3289901, 3363307, 0, 0, 0⟩, ⟨1, 211, 3, 3363308, 3889337, 0, 0, 0⟩, ⟨1, 212, 3, 3889338, 3946259, 0, 0, 0⟩, ⟨1, 198, 2, 3946260, 4882378, 95404495886, 95271926470, 0⟩, ⟨1, 198, 2, 4882379, 5438619, 0, 0, 0⟩, ⟨1, 204, 2, 5438620, 6000000, 0, 0, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (570486, 94505720, 35427660, 18462373150)
  | 1 => (185535, 20615589, 7981353, 2692708329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon false 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_20_0.symm | inr hi => subst hi; exact hst_g4_1_20_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_0 : statsWU 284 96 46 = (568089, 93822575, 35274769, 18267676825) := groupStats_284_96_46
private theorem hst_g4_1_21_1 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) := groupStats_189_67_30
private def ivs_g4_1_21 : List AQInterval := [⟨1, 220, 4, 2749887, 3012139, 0, 0, 0⟩, ⟨0, 310, 5, 3012140, 3332249, 139159296980, 138227733304, 0⟩, ⟨0, 310, 5, 3332250, 3428815, 0, 0, 0⟩, ⟨1, 213, 3, 3428816, 3975198, 10969141911, 10785919662, 0⟩, ⟨1, 213, 3, 3975199, 3994163, 0, 0, 0⟩, ⟨1, 198, 2, 3994164, 4817863, 95337295886, 95204734807, 0⟩, ⟨1, 198, 2, 4817864, 5299307, 0, 0, 0⟩, ⟨1, 205, 2, 5299308, 6000000, 0, 0, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568089, 93822575, 35274769, 18267676825)
  | 1 => (184357, 20391769, 7929180, 2650182529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon false 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_21_0.symm | inr hi => subst hi; exact hst_g4_1_21_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_0 : statsWU 283 96 46 = (565692, 93141827, 35121878, 18074344393) := groupStats_283_96_46
private theorem hst_g4_1_22_1 : statsWU 188 67 30 = (183179, 20169127, 7877007, 2608103191) := groupStats_188_67_30
private def ivs_g4_1_22 : List AQInterval := [⟨0, 305, 5, 2880958, 3175873, 116724159841, 115820335349, 0⟩, ⟨0, 305, 5, 3175874, 3212054, 50253823494, 49383515727, 0⟩, ⟨0, 315, 5, 3212055, 3590372, 0, 0, 0⟩, ⟨0, 316, 5, 3590373, 3623229, 0, 0, 0⟩, ⟨1, 217, 3, 3623230, 4198694, 0, 0, 0⟩, ⟨1, 218, 3, 4198695, 4248155, 0, 0, 0⟩, ⟨1, 202, 2, 4248156, 5241404, 72786895886, 72657132466, 0⟩, ⟨1, 202, 2, 5241405, 5629479, 0, 0, 0⟩, ⟨1, 206, 2, 5629480, 6000000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (565692, 93141827, 35121878, 18074344393)
  | 1 => (183179, 20169127, 7877007, 2608103191)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon false 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_22_0.symm | inr hi => subst hi; exact hst_g4_1_22_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_0 : statsWU 282 96 46 = (563295, 92463476, 34968987, 17882371060) := groupStats_282_96_46
private theorem hst_g4_1_23_1 : statsWU 187 67 30 = (182001, 19947663, 7824834, 2566467959) := groupStats_187_67_30
private theorem hst_g4_1_23_10 : statsWU 157 54 24 = (101525, 9289150, 3516575, 1001777400) := groupStats_157_54_24
private def ivs_g4_1_23 : List AQInterval := [⟨0, 312, 5, 3012029, 3353803, 142570472104, 141628609454, 0⟩, ⟨0, 312, 5, 3353804, 3478941, 0, 0, 0⟩, ⟨1, 213, 3, 3478942, 3977531, 0, 0, 0⟩, ⟨10, 177, 2, 3977532, 4667768, 21187020641, 21113186581, 0⟩, ⟨10, 177, 2, 4667769, 4791319, 0, 0, 0⟩, ⟨10, 152, 1, 4791320, 6000000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (563295, 92463476, 34968987, 17882371060)
  | 1 => (182001, 19947663, 7824834, 2566467959)
  | 10 => (101525, 9289150, 3516575, 1001777400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon false 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_1.symm | inr hi => subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_23_1.symm | inr hi => subst hi; exact hst_g4_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_0 : statsWU 281 96 46 = (560898, 91787522, 34816096, 17691752032) := groupStats_281_96_46
private def ivs_g4_1_24 : List AQInterval := [⟨0, 318, 5, 3143100, 3564655, 100276059730, 99334531751, 0⟩, ⟨0, 317, 5, 3564656, 3636068, 0, 0, 0⟩, ⟨0, 304, 4, 3636069, 4067743, 124209453672, 123500751504, 0⟩, ⟨0, 304, 4, 4067744, 4094228, 65323094723, 64637995396, 0⟩, ⟨0, 317, 4, 4094229, 4718009, 0, 0, 0⟩, ⟨0, 274, 2, 4718010, 6000000, 538853511535, 538433939306, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (560898, 91787522, 34816096, 17691752032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon false 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_1 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) := groupStats_185_67_30
private def ivs_g4_1_25 : List AQInterval := [⟨1, 211, 3, 3274171, 3714615, 47394726681, 47200939071, 0⟩, ⟨1, 211, 3, 3714616, 3844572, 0, 0, 0⟩, ⟨1, 220, 3, 3844573, 4314207, 0, 0, 0⟩, ⟨1, 201, 2, 4314208, 5066447, 69538898454, 69410557485, 0⟩, ⟨1, 202, 2, 5066448, 5369039, 0, 0, 0⟩, ⟨1, 209, 2, 5369040, 6000000, 0, 0, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (179645, 19508269, 7720488, 2484520389)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon false 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_1 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) := groupStats_184_67_30
private def ivs_g4_1_26 : List AQInterval := [⟨1, 214, 3, 3405242, 3911740, 32316326681, 32124409735, 0⟩, ⟨1, 215, 3, 3911741, 4059632, 0, 0, 0⟩, ⟨1, 225, 3, 4059633, 4510459, 0, 0, 0⟩, ⟨1, 205, 2, 4510460, 5408150, 64182093327, 64052381517, 0⟩, ⟨1, 205, 2, 5408151, 5647035, 0, 0, 0⟩, ⟨1, 209, 2, 5647036, 5998496, 0, 0, 0⟩, ⟨1, 210, 2, 5998497, 6000000, 0, 0, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178467, 19290339, 7668315, 2444203339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon false 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_1 : statsWU 183 67 30 = (177289, 19073587, 7616142, 2404320971) := groupStats_183_67_30
private def ivs_g4_1_27 : List AQInterval := [⟨1, 216, 3, 3536313, 4102389, 0, 0, 0⟩, ⟨1, 218, 3, 4102390, 4203882, 0, 0, 0⟩, ⟨1, 228, 3, 4203883, 4604936, 0, 0, 0⟩, ⟨1, 207, 2, 4604937, 5610719, 52873293327, 52744984515, 0⟩, ⟨1, 207, 2, 5610720, 5817676, 0, 0, 0⟩, ⟨1, 210, 2, 5817677, 6000000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177289, 19073587, 7616142, 2404320971)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon false 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_1 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) := groupStats_182_67_30
private def ivs_g4_1_28 : List AQInterval := [⟨1, 220, 3, 3667384, 4285176, 0, 0, 0⟩, ⟨1, 221, 3, 4285177, 4327346, 0, 0, 0⟩, ⟨1, 200, 2, 4327347, 4956862, 66214101030, 66087195216, 0⟩, ⟨1, 201, 2, 4956863, 5206566, 620519241, 508980900, 0⟩, ⟨1, 210, 2, 5206567, 6000000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176111, 18858013, 7563969, 2364870929)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon false 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_29_1 : statsWU 181 67 30 = (174933, 18643617, 7511796, 2325850857) := groupStats_181_67_30
private def ivs_g4_1_29 : List AQInterval := [⟨1, 224, 3, 3798455, 4432268, 0, 0, 0⟩, ⟨1, 225, 3, 4432269, 4468745, 0, 0, 0⟩, ⟨1, 204, 2, 4468746, 5322213, 60674895886, 60546635111, 0⟩, ⟨1, 203, 2, 5322214, 5421221, 0, 0, 0⟩, ⟨1, 210, 2, 5421222, 6000000, 10086101030, 9966158596, 0⟩]
private def mask_g4_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (174933, 18643617, 7511796, 2325850857)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_29 : checkProfileCanon false 29 4 1 ivs_g4_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_29) (mask := mask_g4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_29_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_30_1 : statsWU 180 67 30 = (173755, 18430399, 7459623, 2287258399) := groupStats_180_67_30
private def ivs_g4_1_30 : List AQInterval := [⟨1, 227, 3, 3929526, 4512188, 0, 0, 0⟩, ⟨1, 205, 2, 4512189, 5377781, 63254093327, 63124496647, 0⟩, ⟨1, 205, 2, 5377782, 5611730, 0, 0, 0⟩, ⟨1, 210, 2, 5611731, 6000000, 0, 0, 0⟩]
private def mask_g4_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173755, 18430399, 7459623, 2287258399)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_30 : checkProfileCanon false 30 4 1 ivs_g4_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_30) (mask := mask_g4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_30_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_31_2 : statsWU 269 89 42 = (465432, 72599480, 26785302, 13376750288) := groupStats_269_89_42
private def ivs_g4_1_31 : List AQInterval := [⟨2, 312, 4, 4060597, 4382644, 74862421225, 74226359735, 0⟩, ⟨2, 312, 4, 4382645, 4480130, 0, 0, 0⟩, ⟨2, 322, 4, 4480131, 4851275, 0, 0, 0⟩, ⟨2, 300, 3, 4851276, 5362554, 162507645748, 162029246456, 0⟩, ⟨2, 299, 3, 5362555, 5418543, 75755692606, 75306658610, 0⟩, ⟨2, 299, 3, 5418544, 5430098, 34658112783, 34222187727, 0⟩, ⟨2, 308, 3, 5430099, 6000000, 0, 0, 0⟩]
private def mask_g4_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465432, 72599480, 26785302, 13376750288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_31 : checkProfileCanon false 31 4 1 ivs_g4_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_31) (mask := mask_g4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_32_2 : statsWU 268 89 42 = (463368, 72044264, 26663354, 13227397184) := groupStats_268_89_42
private def ivs_g4_1_32 : List AQInterval := [⟨2, 316, 4, 4191668, 4570682, 41838421225, 41206456775, 0⟩, ⟨2, 316, 4, 4570683, 4630981, 0, 0, 0⟩, ⟨2, 325, 4, 4630982, 4922748, 0, 0, 0⟩, ⟨2, 301, 3, 4922749, 5394860, 166965239094, 166483645143, 0⟩, ⟨2, 301, 3, 5394861, 5565297, 3358919514, 2929549722, 0⟩, ⟨2, 308, 3, 5565298, 6000000, 0, 0, 0⟩]
private def mask_g4_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463368, 72044264, 26663354, 13227397184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_32 : checkProfileCanon false 32 4 1 ivs_g4_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_32) (mask := mask_g4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_33_2 : statsWU 267 89 42 = (461304, 71491112, 26541406, 13079152448) := groupStats_267_89_42
private def ivs_g4_1_33 : List AQInterval := [⟨2, 320, 4, 4322739, 4746246, 8814421225, 8186553815, 0⟩, ⟨2, 327, 4, 4746247, 4946771, 0, 0, 0⟩, ⟨2, 302, 3, 4946772, 5423602, 171234032453, 170749272427, 0⟩, ⟨2, 302, 3, 5423603, 5626119, 8238912783, 7806265359, 0⟩, ⟨2, 308, 3, 5626120, 6000000, 0, 0, 0⟩]
private def mask_g4_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461304, 71491112, 26541406, 13079152448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_33 : checkProfileCanon false 33 4 1 ivs_g4_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_33) (mask := mask_g4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_34_2 : statsWU 266 89 42 = (459240, 70940024, 26419458, 12932011952) := groupStats_266_89_42
private def ivs_g4_1_34 : List AQInterval := [⟨2, 323, 4, 4453810, 4826809, 0, 0, 0⟩, ⟨2, 326, 4, 4826810, 4895788, 0, 0, 0⟩, ⟨2, 300, 3, 4895789, 5314681, 161419645748, 160941381436, 0⟩, ⟨2, 306, 3, 5314682, 5885946, 0, 0, 0⟩, ⟨2, 308, 3, 5885947, 6000000, 0, 0, 0⟩]
private def mask_g4_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459240, 70940024, 26419458, 12932011952)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_34 : checkProfileCanon false 34 4 1 ivs_g4_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_34) (mask := mask_g4_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_35_2 : statsWU 265 89 42 = (457176, 70391000, 26297510, 12785971568) := groupStats_265_89_42
private theorem hst_g4_1_35_7 : statsWU 188 79 37 = (244283, 27563129, 12354009, 3598277969) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 79 37 = (64543, 3567839, 2934379, 213683899)) (by decide +kernel : tailPlate 79 37 = (1634, 85633)) (by decide +kernel)
private def ivs_g4_1_35 : List AQInterval := [⟨2, 325, 4, 4584881, 4840009, 0, 0, 0⟩, ⟨7, 212, 2, 4840010, 6000000, 0, 0, 0⟩]
private def mask_g4_1_35 (i : Nat) : Bool := (i == 2) || (((i == 7)))
private def pSt_g4_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457176, 70391000, 26297510, 12785971568)
  | 7 => (244283, 27563129, 12354009, 3598277969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_35 : checkProfileCanon false 35 4 1 ivs_g4_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_35) (mask := mask_g4_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => subst hi; exact hpT_g4_1_7.symm)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_35_2.symm | inr hi => subst hi; exact hst_g4_1_35_7.symm)
    (by decide +kernel)

private theorem hst_g4_1_36_1 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) := groupStats_174_67_30
private def ivs_g4_1_36 : List AQInterval := [⟨1, 207, 2, 4715952, 5627487, 33705298454, 33581403091, 0⟩, ⟨1, 209, 2, 5627488, 5910911, 0, 0, 0⟩, ⟨1, 211, 2, 5910912, 6000000, 0, 0, 0⟩]
private def mask_g4_1_36 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166687, 17175829, 7146585, 2064551609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_36 : checkProfileCanon false 36 4 1 ivs_g4_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_36) (mask := mask_g4_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_36_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_37_1 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) := groupStats_173_67_30
private def ivs_g4_1_37 : List AQInterval := [⟨1, 211, 2, 4847023, 5857319, 43500488239, 43371322304, 0⟩, ⟨1, 211, 2, 5857320, 6000000, 0, 0, 0⟩]
private def mask_g4_1_37 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165509, 16970857, 7094412, 2028886481)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_37 : checkProfileCanon false 37 4 1 ivs_g4_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_37) (mask := mask_g4_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_37_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_38_1 : statsWU 172 67 30 = (164331, 16767063, 7042239, 1993630119) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 67 30 = (39463, 1845337, 1511901, 93576197)) (by decide +kernel : tailPlate 67 30 = (1178, 52173)) (by decide +kernel)
private def ivs_g4_1_38 : List AQInterval := [⟨1, 213, 2, 4978094, 6000000, 32191688239, 32063925302, 0⟩]
private def mask_g4_1_38 (i : Nat) : Bool := (i == 1)
private def pSt_g4_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164331, 16767063, 7042239, 1993630119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_38 : checkProfileCanon false 38 4 1 ivs_g4_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_38) (mask := mask_g4_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g4_1_1.symm)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g4_1_38_1.symm)
    (by decide +kernel)

private theorem hst_g4_1_39_2 : statsWU 261 89 42 = (448920, 68215544, 25809718, 12212728592) := groupStats_261_89_42
private def ivs_g4_1_39 : List AQInterval := [⟨2, 304, 3, 5109165, 5513959, 137019639094, 136541760269, 0⟩, ⟨2, 304, 3, 5513960, 5666358, 0, 0, 0⟩, ⟨2, 309, 3, 5666359, 6000000, 0, 0, 0⟩]
private def mask_g4_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (448920, 68215544, 25809718, 12212728592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_39 : checkProfileCanon false 39 4 1 ivs_g4_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_39) (mask := mask_g4_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_40_2 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) := groupStats_260_89_42
private def ivs_g4_1_40 : List AQInterval := [⟨2, 308, 3, 5240236, 5771291, 114914032453, 114436259627, 0⟩, ⟨2, 307, 3, 5771292, 5870566, 0, 0, 0⟩, ⟨2, 309, 3, 5870567, 6000000, 821285889, 378881793, 0⟩]
private def mask_g4_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (446856, 67676840, 25687770, 12072126848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_40 : checkProfileCanon false 40 4 1 ivs_g4_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_40) (mask := mask_g4_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_41_2 : statsWU 259 89 42 = (444792, 67140200, 25565822, 11932600448) := groupStats_259_89_42
private def ivs_g4_1_41 : List AQInterval := [⟨2, 309, 3, 5371307, 5947604, 40581265778, 40125944890, 0⟩, ⟨2, 310, 3, 5947605, 6000000, 0, 0, 0⟩]
private def mask_g4_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444792, 67140200, 25565822, 11932600448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_41 : checkProfileCanon false 41 4 1 ivs_g4_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_41) (mask := mask_g4_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_41_2.symm)
    (by decide +kernel)

theorem groupLo_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 1 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
