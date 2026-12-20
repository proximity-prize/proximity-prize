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
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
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
private def ivs_g4_1_3 : List AQInterval := [⟨11, 242, 10, 390609, 653534, 3672739326, 1715339235, 0⟩, ⟨11, 243, 9, 653535, 794106, 27253756228, 25436706259, 0⟩, ⟨11, 250, 9, 794107, 941689, 0, 0, 0⟩, ⟨11, 251, 8, 941690, 1106814, 13430989314, 11866610158, 0⟩, ⟨11, 260, 8, 1106815, 1310637, 0, 0, 0⟩, ⟨11, 217, 2, 1310638, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_4 : List AQInterval := [⟨2, 259, 10, 521680, 769916, 45773249197, 43467982277, 0⟩, ⟨11, 250, 9, 769917, 931341, 0, 0, 0⟩, ⟨2, 268, 9, 931342, 1074454, 0, 0, 0⟩, ⟨11, 258, 8, 1074455, 1260090, 0, 0, 0⟩, ⟨11, 258, 7, 1260091, 1464725, 24559087081, 23195916113, 0⟩, ⟨11, 219, 2, 1464726, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_5 : List AQInterval := [⟨11, 250, 9, 652751, 895662, 15257575308, 13264856380, 0⟩, ⟨2, 266, 9, 895663, 1027161, 12762163942, 10738002645, 0⟩, ⟨11, 255, 8, 1027162, 1181279, 5642947538, 4001268354, 0⟩, ⟨11, 263, 8, 1181280, 1349509, 0, 0, 0⟩, ⟨11, 262, 7, 1349510, 1563063, 16436933719, 14134908355, 0⟩, ⟨11, 214, 1, 1563064, 6000000, 470136894627, 469779731790, 0⟩]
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
private def ivs_g4_1_6 : List AQInterval := [⟨5, 228, 7, 783822, 1098039, 6978248141, 6203957630, 0⟩, ⟨12, 241, 7, 1098040, 1325106, 0, 0, 0⟩, ⟨13, 195, 5, 1325107, 1610079, 13693048168, 13122664079, 0⟩, ⟨6, 166, 3, 1610080, 2249415, 89526943619, 89338955861, 0⟩, ⟨6, 173, 2, 2249416, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_7 : List AQInterval := [⟨3, 240, 7, 914893, 1208961, 12058564332, 11162599449, 0⟩, ⟨14, 248, 7, 1208962, 1418785, 0, 0, 0⟩, ⟨13, 198, 5, 1418786, 1703162, 9584616482, 9208926911, 0⟩, ⟨15, 178, 4, 1703163, 2174234, 30239012844, 29959541206, 0⟩, ⟨15, 174, 2, 2174235, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_8 : List AQInterval := [⟨12, 242, 7, 1045964, 1297430, 9218264751, 6244515602, 0⟩, ⟨14, 252, 7, 1297431, 1497842, 0, 0, 0⟩, ⟨15, 182, 5, 1497843, 1771120, 3602465275, 3254642633, 0⟩, ⟨6, 180, 4, 1771121, 2216456, 14266514792, 14026021946, 0⟩, ⟨6, 139, 1, 2216457, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_9 : List AQInterval := [⟨14, 249, 7, 1177035, 1350655, 41842811654, 40765275703, 0⟩, ⟨14, 254, 7, 1350656, 1518345, 0, 0, 0⟩, ⟨15, 182, 5, 1518346, 1744263, 5009914468, 4665139499, 0⟩, ⟨15, 178, 4, 1744264, 2124558, 32799548248, 31869573736, 0⟩, ⟨7, 185, 2, 2124559, 3548755, 337065213354, 336795662743, 0⟩, ⟨7, 236, 3, 3548756, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_10 : List AQInterval := [⟨2, 284, 8, 1308106, 1496437, 26174214160, 24305850034, 0⟩, ⟨16, 254, 7, 1496438, 1647085, 0, 0, 0⟩, ⟨17, 204, 5, 1647086, 1892847, 6709746453, 6275205620, 0⟩, ⟨9, 182, 4, 1892848, 2338352, 28460112651, 28088052229, 0⟩, ⟨9, 135, 0, 2338353, 6000000, 334837431493, 334828400788, 0⟩]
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

private theorem hst_g4_1_11_0 : statsWU 294 96 46 = (592059, 100761890, 36803679, 20276806270) := groupStats_294_96_46
private theorem hst_g4_1_11_2 : statsWU 289 89 42 = (506712, 84137240, 29224262, 16602926768) := groupStats_289_89_42
private theorem hst_g4_1_11_7 : statsWU 212 79 37 = (283499, 35425937, 14409201, 5176650073) := groupStats_212_79_37
private theorem hst_g4_1_11_9 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) := groupStats_180_67_31
private theorem hst_g4_1_11_17 : statsWU 206 64 30 = (189875, 22496390, 7858655, 3167160570) := groupStats_206_64_30
private theorem hst_g4_1_11_18 : statsWU 263 87 42 = (436149, 66513217, 24558074, 11982218621) := groupStats_263_87_42
private def ivs_g4_1_11 : List AQInterval := [⟨2, 286, 8, 1439177, 1455206, 0, 0, 0⟩, ⟨0, 291, 8, 1455207, 1609198, 16996546344, 12775969559, 0⟩, ⟨18, 264, 7, 1609199, 1748728, 0, 0, 0⟩, ⟨17, 207, 5, 1748729, 1981449, 0, 0, 0⟩, ⟨9, 185, 4, 1981450, 2439389, 33953725143, 33540234896, 0⟩, ⟨7, 189, 2, 2439390, 3930425, 297761241148, 297490911194, 0⟩, ⟨7, 239, 3, 3930426, 6000000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 7) || ((i == 9) || ((i == 17) || ((i == 18))))))
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (592059, 100761890, 36803679, 20276806270)
  | 2 => (506712, 84137240, 29224262, 16602926768)
  | 7 => (283499, 35425937, 14409201, 5176650073)
  | 9 => (174640, 18524864, 7516688, 2298947344)
  | 17 => (189875, 22496390, 7858655, 3167160570)
  | 18 => (436149, 66513217, 24558074, 11982218621)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon false 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_9.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_17.symm | inr hi => subst hi; exact hpT_g4_1_18.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_9.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_17.symm | inr hi => subst hi; exact hst_g4_1_11_18.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_0 : statsWU 293 96 46 = (589662, 100057172, 36650788, 20069619178) := groupStats_293_96_46
private theorem hst_g4_1_12_7 : statsWU 211 79 37 = (281865, 35079529, 14323568, 5103211577) := groupStats_211_79_37
private theorem hst_g4_1_12_8 : statsWU 205 76 35 = (254016, 30670290, 12407220, 4332823110) := groupStats_205_76_35
private theorem hst_g4_1_12_9 : statsWU 179 67 31 = (173456, 18311744, 7464128, 2260585744) := groupStats_179_67_31
private theorem hst_g4_1_12_18 : statsWU 262 87 42 = (434171, 65993003, 24443737, 11845402339) := groupStats_262_87_42
private def ivs_g4_1_12 : List AQInterval := [⟨0, 298, 8, 1570248, 1700777, 0, 0, 0⟩, ⟨18, 268, 7, 1700778, 1821147, 0, 0, 0⟩, ⟨8, 209, 5, 1821148, 2083369, 34064839019, 33515143777, 0⟩, ⟨9, 187, 4, 2083370, 2560739, 5707146842, 5400803096, 0⟩, ⟨7, 189, 2, 2560740, 3898272, 281734258117, 281470557852, 0⟩, ⟨7, 241, 3, 3898273, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_13 : List AQInterval := [⟨2, 287, 7, 1701319, 1811265, 51454889551, 49800893182, 0⟩, ⟨0, 295, 7, 1811266, 1973955, 43869136320, 41997552891, 0⟩, ⟨8, 215, 5, 1973956, 2316943, 1660564925, 1101705374, 0⟩, ⟨8, 212, 4, 2316944, 2867650, 58829259524, 58241055645, 0⟩, ⟨8, 167, 1, 2867651, 6000000, 277344582635, 277264871716, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 8)))
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (587265, 99354851, 36497897, 19863839125)
  | 2 => (502584, 82946312, 28980366, 16259343008)
  | 8 => (252504, 30360330, 12331074, 4269281310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon false 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_2.symm | inr hi => subst hi; exact hst_g4_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_0 : statsWU 291 96 46 = (584868, 98654927, 36345006, 19659461317) := groupStats_291_96_46
private theorem hst_g4_1_14_1 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) := groupStats_196_67_30
private def ivs_g4_1_14 : List AQInterval := [⟨0, 299, 7, 1832390, 2054025, 56045533500, 54133981736, 0⟩, ⟨0, 307, 7, 2054026, 2268171, 0, 0, 0⟩, ⟨0, 300, 6, 2268172, 2518667, 42428751074, 40844984291, 0⟩, ⟨1, 212, 4, 2518668, 2847758, 0, 0, 0⟩, ⟨0, 305, 5, 2847759, 3274268, 89290573611, 87563735760, 0⟩, ⟨0, 247, 2, 3274269, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_15 : List AQInterval := [⟨0, 307, 7, 1963461, 2238250, 16168173292, 8617499931, 0⟩, ⟨0, 299, 6, 2238251, 2453234, 97538703252, 94897065920, 0⟩, ⟨0, 308, 6, 2453235, 2762876, 1937649051, 341766971, 0⟩, ⟨10, 179, 3, 2762877, 3130424, 598205529, 442972143, 0⟩, ⟨1, 208, 3, 3130425, 3712694, 32750591708, 32476368670, 0⟩, ⟨1, 197, 2, 3712695, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_16 : List AQInterval := [⟨0, 311, 7, 2094532, 2292357, 0, 0, 0⟩, ⟨0, 301, 6, 2292358, 2527491, 51971692140, 50377033280, 0⟩, ⟨0, 311, 6, 2527492, 2834176, 0, 0, 0⟩, ⟨0, 304, 5, 2834177, 3216290, 101479597897, 99785429468, 0⟩, ⟨1, 210, 3, 3216291, 3798955, 34317745210, 33959494788, 0⟩, ⟨1, 199, 2, 3798956, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_17 : List AQInterval := [⟨0, 298, 6, 2225603, 2387608, 111408876762, 108910805626, 0⟩, ⟨0, 306, 6, 2387609, 2662062, 49095868725, 47439457156, 0⟩, ⟨0, 316, 6, 2662063, 2949763, 0, 0, 0⟩, ⟨0, 308, 5, 2949764, 3364981, 73963058646, 71767713320, 0⟩, ⟨1, 213, 3, 3364982, 3985621, 18861185532, 18516055615, 0⟩, ⟨1, 200, 2, 3985622, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_18 : List AQInterval := [⟨0, 307, 6, 2356674, 2668518, 65917044126, 64269306985, 0⟩, ⟨1, 216, 4, 2668519, 2954837, 1894487817, 1531351588, 0⟩, ⟨0, 308, 5, 2954838, 3351766, 80276408951, 78030843985, 0⟩, ⟨1, 212, 3, 3351767, 3951869, 9131033687, 8793111333, 0⟩, ⟨1, 201, 2, 3951870, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_19 : List AQInterval := [⟨0, 313, 6, 2487745, 2847266, 16012735545, 14385475708, 0⟩, ⟨0, 303, 5, 2847267, 3155008, 88718798341, 87012263452, 0⟩, ⟨1, 208, 3, 3155009, 3643333, 42839396551, 42504216342, 0⟩, ⟨1, 219, 3, 3643334, 4308589, 4004809923, 3731048290, 0⟩, ⟨1, 203, 2, 4308590, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_20 : List AQInterval := [⟨0, 319, 6, 2618816, 2975275, 2810858134, 1131455314, 0⟩, ⟨0, 308, 5, 2975276, 3346911, 57354769791, 56016374167, 0⟩, ⟨1, 212, 3, 3346912, 3906722, 20448540309, 20110511050, 0⟩, ⟨1, 198, 2, 3906723, 4837926, 103475427548, 103235355673, 0⟩, ⟨1, 204, 2, 4837927, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_21 : List AQInterval := [⟨1, 220, 4, 2749887, 3021680, 0, 0, 0⟩, ⟨0, 310, 5, 3021681, 3404063, 59560270749, 57847309982, 0⟩, ⟨1, 213, 3, 3404064, 3976360, 11795914930, 11436538445, 0⟩, ⟨1, 198, 2, 3976361, 4781311, 101820666169, 101489586916, 0⟩, ⟨1, 205, 2, 4781312, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_22 : List AQInterval := [⟨0, 305, 5, 2880958, 3183102, 110361478729, 108550898502, 0⟩, ⟨0, 316, 5, 3183103, 3612427, 28213297112, 26858375251, 0⟩, ⟨1, 218, 3, 3612428, 4213094, 11953591130, 11573934025, 0⟩, ⟨1, 202, 2, 4213095, 5243089, 73276824460, 73049224803, 0⟩, ⟨1, 206, 2, 5243090, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_23 : List AQInterval := [⟨0, 312, 5, 3012029, 3419698, 93106783450, 86909425784, 0⟩, ⟨1, 213, 3, 3419699, 3963216, 10717175199, 10349832898, 0⟩, ⟨10, 177, 2, 3963217, 4663413, 22177412017, 21996185138, 0⟩, ⟨10, 152, 1, 4663414, 6000000, 66039542936, 65995422528, 0⟩]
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
private def ivs_g4_1_24 : List AQInterval := [⟨0, 317, 5, 3143100, 3611083, 41251918571, 38890396852, 0⟩, ⟨0, 304, 4, 3611084, 4057732, 139909076043, 137663745784, 0⟩, ⟨0, 317, 4, 4057733, 4715091, 13819466539, 12760134002, 0⟩, ⟨0, 271, 2, 4715092, 6000000, 415221925714, 414653271889, 0⟩]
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
private def ivs_g4_1_25 : List AQInterval := [⟨1, 211, 3, 3274171, 3728905, 44572847796, 44058530273, 0⟩, ⟨1, 220, 3, 3728906, 4317706, 0, 0, 0⟩, ⟨1, 202, 2, 4317707, 5139924, 72902321853, 72468185792, 0⟩, ⟨1, 209, 2, 5139925, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_26 : List AQInterval := [⟨1, 215, 3, 3405242, 3959218, 32842335228, 32476703063, 0⟩, ⟨1, 225, 3, 3959219, 4514409, 0, 0, 0⟩, ⟨1, 205, 2, 4514410, 5492174, 48266587449, 47989649560, 0⟩, ⟨1, 209, 2, 5492175, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_27 : List AQInterval := [⟨1, 218, 3, 3536313, 4157041, 14686922340, 14410851770, 0⟩, ⟨1, 228, 3, 4157042, 4609421, 0, 0, 0⟩, ⟨1, 207, 2, 4609422, 5638005, 47987943359, 47729362386, 0⟩, ⟨1, 210, 2, 5638006, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_28 : List AQInterval := [⟨1, 221, 3, 3667384, 4327951, 1305599484, 1031191778, 0⟩, ⟨1, 201, 2, 4327952, 5045055, 68388902948, 68088891592, 0⟩, ⟨1, 210, 2, 5045056, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_29 : List AQInterval := [⟨1, 225, 3, 3798455, 4442758, 5954543566, 5686561484, 0⟩, ⟨1, 203, 2, 4442759, 5269172, 55409527120, 55152582763, 0⟩, ⟨1, 210, 2, 5269173, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_30 : List AQInterval := [⟨1, 227, 3, 3929526, 4518177, 0, 0, 0⟩, ⟨1, 205, 2, 4518178, 5401184, 59393947469, 59114580981, 0⟩, ⟨1, 210, 2, 5401185, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_31 : List AQInterval := [⟨2, 312, 4, 4060597, 4436823, 44898453538, 42994670042, 0⟩, ⟨2, 321, 4, 4436824, 4825634, 0, 0, 0⟩, ⟨2, 299, 3, 4825635, 5341001, 143353005888, 142053228208, 0⟩, ⟨2, 308, 3, 5341002, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_32 : List AQInterval := [⟨2, 316, 4, 4191668, 4613598, 16683871078, 15714662734, 0⟩, ⟨2, 325, 4, 4613599, 4929512, 0, 0, 0⟩, ⟨2, 301, 3, 4929513, 5505969, 107175958783, 106059837134, 0⟩, ⟨2, 308, 3, 5505970, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_33 : List AQInterval := [⟨2, 320, 4, 4322739, 4764284, 0, 0, 0⟩, ⟨2, 327, 4, 4764285, 4956746, 0, 0, 0⟩, ⟨2, 302, 3, 4956747, 5529817, 122393686816, 121218787284, 0⟩, ⟨2, 308, 3, 5529818, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_34 : List AQInterval := [⟨2, 323, 4, 4453810, 4834777, 0, 0, 0⟩, ⟨2, 297, 3, 4834778, 5147948, 144989248377, 143681235548, 0⟩, ⟨2, 306, 3, 5147949, 5830710, 68604923554, 67822906804, 0⟩, ⟨2, 308, 3, 5830711, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_35 : List AQInterval := [⟨2, 326, 4, 4584881, 4865365, 0, 0, 0⟩, ⟨2, 297, 3, 4865366, 5124449, 142231779848, 140798338377, 0⟩, ⟨2, 306, 3, 5124450, 5756675, 107796552060, 106784558569, 0⟩, ⟨2, 308, 3, 5756676, 6000000, 0, 0, 0⟩]
private def mask_g4_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457176, 70391000, 26297510, 12785971568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_35 : checkProfileCanon false 35 4 1 ivs_g4_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_35) (mask := mask_g4_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_36_1 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) := groupStats_174_67_30
private def ivs_g4_1_36 : List AQInterval := [⟨1, 209, 2, 4715952, 5669102, 54104144920, 53815361100, 0⟩, ⟨1, 211, 2, 5669103, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_37 : List AQInterval := [⟨1, 211, 2, 4847023, 5893732, 37678316528, 37433625214, 0⟩, ⟨1, 211, 2, 5893733, 6000000, 0, 0, 0⟩]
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

private theorem hst_g4_1_38_2 : statsWU 262 89 42 = (450984, 68756312, 25931666, 12354409808) := groupStats_262_89_42
private def ivs_g4_1_38 : List AQInterval := [⟨2, 299, 3, 4978094, 5219297, 130273956404, 126397568072, 0⟩, ⟨2, 307, 3, 5219298, 5827052, 76102999065, 74888832757, 0⟩, ⟨2, 309, 3, 5827053, 6000000, 0, 0, 0⟩]
private def mask_g4_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (450984, 68756312, 25931666, 12354409808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_38 : checkProfileCanon false 38 4 1 ivs_g4_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_38) (mask := mask_g4_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_39_2 : statsWU 261 89 42 = (448920, 68215544, 25809718, 12212728592) := groupStats_261_89_42
private def ivs_g4_1_39 : List AQInterval := [⟨2, 304, 3, 5109165, 5559077, 119017621516, 116931125851, 0⟩, ⟨2, 309, 3, 5559078, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_40 : List AQInterval := [⟨2, 307, 3, 5240236, 5808686, 70961730671, 70146214938, 0⟩, ⟨2, 309, 3, 5808687, 6000000, 0, 0, 0⟩]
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
private def ivs_g4_1_41 : List AQInterval := [⟨2, 310, 3, 5371307, 6000000, 42669077381, 41874005494, 0⟩]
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
