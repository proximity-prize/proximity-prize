import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g8_2_0 := baseRank_63_30
private abbrev pT_g8_2_0 := tailRank_63_30
private theorem hpT_g8_2_0 : buildWUTables 63 30 = (pB_g8_2_0, pT_g8_2_0) := rank_eq_63_30
private abbrev pB_g8_2_2 := baseRank_62_32
private abbrev pT_g8_2_2 := tailRank_62_32
private theorem hpT_g8_2_2 : buildWUTables 62 32 = (pB_g8_2_2, pT_g8_2_2) := rank_eq_62_32
private abbrev pB_g8_2_4 := baseRank_66_34
private abbrev pT_g8_2_4 := tailRank_66_34
private theorem hpT_g8_2_4 : buildWUTables 66 34 = (pB_g8_2_4, pT_g8_2_4) := rank_eq_66_34
private abbrev pB_g8_2_5 := baseRank_80_41
private abbrev pT_g8_2_5 := tailRank_80_41
private theorem hpT_g8_2_5 : buildWUTables 80 41 = (pB_g8_2_5, pT_g8_2_5) := rank_eq_80_41
private abbrev pB_g8_2_6 := baseRank_69_36
private abbrev pT_g8_2_6 := tailRank_69_36
private theorem hpT_g8_2_6 : buildWUTables 69 36 = (pB_g8_2_6, pT_g8_2_6) := rank_eq_69_36
private abbrev pB_g8_2_13 := baseRank_72_34
private abbrev pT_g8_2_13 := tailRank_72_34
private theorem hpT_g8_2_13 : buildWUTables 72 34 = (pB_g8_2_13, pT_g8_2_13) := rank_eq_72_34
private abbrev pB_g8_2_14 := baseRank_71_34
private abbrev pT_g8_2_14 := tailRank_71_34
private theorem hpT_g8_2_14 : buildWUTables 71 34 = (pB_g8_2_14, pT_g8_2_14) := rank_eq_71_34
private abbrev pB_g8_2_16 := baseRank_52_25
private abbrev pT_g8_2_16 := tailRank_52_25
private theorem hpT_g8_2_16 : buildWUTables 52 25 = (pB_g8_2_16, pT_g8_2_16) := rank_eq_52_25
private abbrev pB_g8_2_18 := baseRank_58_28
private abbrev pT_g8_2_18 := tailRank_58_28
private theorem hpT_g8_2_18 : buildWUTables 58 28 = (pB_g8_2_18, pT_g8_2_18) := rank_eq_58_28
private abbrev pB_g8_2_19 := baseRank_76_36
private abbrev pT_g8_2_19 := tailRank_76_36
private theorem hpT_g8_2_19 : buildWUTables 76 36 = (pB_g8_2_19, pT_g8_2_19) := rank_eq_76_36
private abbrev pB_g8_2_20 := baseRank_75_36
private abbrev pT_g8_2_20 := tailRank_75_36
private theorem hpT_g8_2_20 : buildWUTables 75 36 = (pB_g8_2_20, pT_g8_2_20) := rank_eq_75_36
private abbrev pB_g8_2_36 := baseRank_92_45
private abbrev pT_g8_2_36 := tailRank_92_45
private theorem hpT_g8_2_36 : buildWUTables 92 45 = (pB_g8_2_36, pT_g8_2_36) := rank_eq_92_45
private abbrev pB_g8_2_51 := baseRank_85_41
private abbrev pT_g8_2_51 := tailRank_85_41
private theorem hpT_g8_2_51 : buildWUTables 85 41 = (pB_g8_2_51, pT_g8_2_51) := rank_eq_85_41
private abbrev pB_g8_2_54 := baseRank_83_41
private abbrev pT_g8_2_54 := tailRank_83_41
private theorem hpT_g8_2_54 : buildWUTables 83 41 = (pB_g8_2_54, pT_g8_2_54) := rank_eq_83_41
private abbrev pB_g8_2_58 := baseRank_83_40
private abbrev pT_g8_2_58 := tailRank_83_40
private theorem hpT_g8_2_58 : buildWUTables 83 40 = (pB_g8_2_58, pT_g8_2_58) := rank_eq_83_40
private def pTbl_g8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_2_0, pT_g8_2_0)
  | 2 => (pB_g8_2_2, pT_g8_2_2)
  | 4 => (pB_g8_2_4, pT_g8_2_4)
  | 5 => (pB_g8_2_5, pT_g8_2_5)
  | 6 => (pB_g8_2_6, pT_g8_2_6)
  | 13 => (pB_g8_2_13, pT_g8_2_13)
  | 14 => (pB_g8_2_14, pT_g8_2_14)
  | 16 => (pB_g8_2_16, pT_g8_2_16)
  | 18 => (pB_g8_2_18, pT_g8_2_18)
  | 19 => (pB_g8_2_19, pT_g8_2_19)
  | 20 => (pB_g8_2_20, pT_g8_2_20)
  | 36 => (pB_g8_2_36, pT_g8_2_36)
  | 51 => (pB_g8_2_51, pT_g8_2_51)
  | 54 => (pB_g8_2_54, pT_g8_2_54)
  | 58 => (pB_g8_2_58, pT_g8_2_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_2_6_5 : statsWU 278 80 41 = (401759, 63644341, 20891140, 12050650259) := groupStats_278_80_41
private theorem hst_g8_2_6_51 : statsWU 294 85 41 = (477225, 79994880, 26352620, 16019730720) := groupStats_294_85_41
private def ivs_g8_2_6 : List AQInterval := [⟨51, 258, 5, 773418, 1409257, 5770041026, 4387378234, 0⟩, ⟨5, 243, 4, 1409258, 1763712, 22938942546, 21702481505, 0⟩, ⟨5, 252, 4, 1763713, 2117398, 0, 0, 0⟩, ⟨51, 271, 4, 2117399, 2496059, 0, 0, 0⟩, ⟨5, 218, 1, 2496060, 6000000, 0, 0, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (401759, 63644341, 20891140, 12050650259)
  | 51 => (477225, 79994880, 26352620, 16019730720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_6 : checkProfileCanon false 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_6_5.symm | inr hi => subst hi; exact hst_g8_2_6_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_7_5 : statsWU 277 80 41 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_41
private theorem hst_g8_2_7_51 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) := groupStats_293_85_41
private def ivs_g8_2_7 : List AQInterval := [⟨51, 260, 5, 904489, 1436910, 0, 0, 0⟩, ⟨5, 244, 4, 1436911, 1794255, 24558999291, 23275326562, 0⟩, ⟨51, 263, 4, 1794256, 2137844, 40960517018, 39451092291, 0⟩, ⟨51, 272, 4, 2137845, 2518561, 7144927443, 6000808997, 0⟩, ⟨51, 264, 3, 2518562, 3047549, 149113127311, 148215870182, 0⟩, ⟨5, 243, 2, 3047550, 6000000, 0, 0, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (400078, 63177023, 20801760, 11920735855)
  | 51 => (475335, 79439220, 26245891, 15856366680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_7 : checkProfileCanon false 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_7_5.symm | inr hi => subst hi; exact hst_g8_2_7_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_8_5 : statsWU 276 80 41 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_41
private theorem hst_g8_2_8_36 : statsWU 297 92 45 = (556416, 95018888, 33215404, 19272966104) := groupStats_297_92_45
private theorem hst_g8_2_8_51 : statsWU 292 85 41 = (473445, 78885450, 26139162, 15694112070) := groupStats_292_85_41
private def ivs_g8_2_8 : List AQInterval := [⟨36, 264, 5, 1035560, 1462763, 43796141966, 41715922066, 0⟩, ⟨5, 245, 4, 1462764, 1827324, 23311681385, 21970149922, 0⟩, ⟨51, 264, 4, 1827325, 2165879, 45272833502, 43669729039, 0⟩, ⟨51, 272, 4, 2165880, 2520908, 0, 0, 0⟩, ⟨36, 284, 4, 2520909, 2892195, 2340628859, 995454869, 0⟩, ⟨5, 244, 2, 2892196, 6000000, 0, 0, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398397, 62711386, 20712380, 11791754406)
  | 36 => (556416, 95018888, 33215404, 19272966104)
  | 51 => (473445, 78885450, 26139162, 15694112070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_8 : checkProfileCanon false 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_8_36.symm | inr hi => subst hi; exact hst_g8_2_8_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_9_5 : statsWU 275 80 41 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_41
private theorem hst_g8_2_9_36 : statsWU 296 92 45 = (554208, 94363112, 33080371, 19078200632) := groupStats_296_92_45
private theorem hst_g8_2_9_51 : statsWU 291 85 41 = (471555, 78333570, 26032433, 15532963110) := groupStats_291_85_41
private def ivs_g8_2_9 : List AQInterval := [⟨5, 242, 4, 1166631, 1650805, 53891477161, 52513502189, 0⟩, ⟨5, 250, 4, 1650806, 2009655, 14627897178, 13652021404, 0⟩, ⟨51, 268, 4, 2009656, 2370161, 3049953544, 1923680931, 0⟩, ⟨36, 280, 4, 2370162, 2712309, 24165449947, 22271810516, 0⟩, ⟨5, 255, 3, 2712310, 3108958, 60011960427, 59001656577, 0⟩, ⟨5, 246, 2, 3108959, 6000000, 0, 0, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396716, 62247430, 20623000, 11663702550)
  | 36 => (554208, 94363112, 33080371, 19078200632)
  | 51 => (471555, 78333570, 26032433, 15532963110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_9 : checkProfileCanon false 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_9_36.symm | inr hi => subst hi; exact hst_g8_2_9_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_10_5 : statsWU 274 80 41 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_41
private theorem hst_g8_2_10_36 : statsWU 295 92 45 = (552000, 93709544, 32945338, 18884744504) := groupStats_295_92_45
private theorem hst_g8_2_10_51 : statsWU 290 85 41 = (469665, 77783580, 25925704, 15372916020) := groupStats_290_85_41
private def ivs_g8_2_10 : List AQInterval := [⟨5, 247, 4, 1297702, 1838000, 40416055531, 38655513275, 0⟩, ⟨51, 264, 4, 1838001, 2159133, 42031811558, 40390586355, 0⟩, ⟨51, 272, 4, 2159134, 2510204, 1677979241, 531772828, 0⟩, ⟨36, 283, 4, 2510205, 2847567, 0, 0, 0⟩, ⟨5, 258, 3, 2847568, 3260491, 55531680129, 54585438343, 0⟩, ⟨5, 247, 2, 3260492, 6000000, 0, 0, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395035, 61785155, 20533620, 11536576925)
  | 36 => (552000, 93709544, 32945338, 18884744504)
  | 51 => (469665, 77783580, 25925704, 15372916020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_10 : checkProfileCanon false 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_10_36.symm | inr hi => subst hi; exact hst_g8_2_10_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_11_5 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private theorem hst_g8_2_11_36 : statsWU 294 92 45 = (549792, 93058184, 32810305, 18692593304) := groupStats_294_92_45
private theorem hst_g8_2_11_51 : statsWU 289 85 41 = (467775, 77235480, 25818975, 15213967020) := groupStats_289_85_41
private def ivs_g8_2_11 : List AQInterval := [⟨5, 250, 4, 1428773, 1987145, 17889758864, 16635252157, 0⟩, ⟨51, 268, 4, 1987146, 2327829, 26555337863, 25012956432, 0⟩, ⟨36, 278, 4, 2327830, 2632500, 13632742841, 12294415368, 0⟩, ⟨36, 286, 4, 2632501, 2944380, 0, 0, 0⟩, ⟨5, 259, 3, 2944381, 3348531, 32786552002, 31915582660, 0⟩, ⟨5, 224, 1, 3348532, 6000000, 358691876561, 358344822542, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393354, 61324561, 20444240, 11410374169)
  | 36 => (549792, 93058184, 32810305, 18692593304)
  | 51 => (467775, 77235480, 25818975, 15213967020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_11 : checkProfileCanon false 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_11_36.symm | inr hi => subst hi; exact hst_g8_2_11_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_12_2 : statsWU 247 62 32 = (222208, 30799616, 8974128, 5159899904) := groupStats_247_62_32
private theorem hst_g8_2_12_4 : statsWU 247 66 34 = (248540, 34684335, 10673025, 5821527855) := groupStats_247_66_34
private theorem hst_g8_2_12_5 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_41
private theorem hst_g8_2_12_6 : statsWU 257 69 36 = (281610, 40912410, 12642630, 7145496960) := groupStats_257_69_36
private theorem hst_g8_2_12_16 : statsWU 179 52 25 = (112112, 11447254, 3777410, 1397182514) := groupStats_179_52_25
private def ivs_g8_2_12 : List AQInterval := [⟨2, 222, 3, 1559844, 2137508, 20589893424, 19970659975, 0⟩, ⟨4, 228, 3, 2137509, 2563970, 7868569153, 7264763632, 0⟩, ⟨6, 243, 3, 2563971, 3009760, 2937246616, 2423654881, 0⟩, ⟨16, 176, 2, 3009761, 3572966, 3535111028, 3388091978, 0⟩, ⟨5, 250, 2, 3572967, 6000000, 0, 0, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 16)))))
private def pSt_g8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222208, 30799616, 8974128, 5159899904)
  | 4 => (248540, 34684335, 10673025, 5821527855)
  | 5 => (391673, 60865648, 20354860, 11285090920)
  | 6 => (281610, 40912410, 12642630, 7145496960)
  | 16 => (112112, 11447254, 3777410, 1397182514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_12 : checkProfileCanon false 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_6.symm | inr hi => subst hi; exact hpT_g8_2_16.symm)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_12_6.symm | inr hi => subst hi; exact hst_g8_2_12_16.symm)
    (by decide +kernel)

private theorem hst_g8_2_13_2 : statsWU 246 62 32 = (221184, 30546688, 8931968, 5097426688) := groupStats_246_62_32
private theorem hst_g8_2_13_4 : statsWU 246 66 34 = (247384, 34398803, 10622348, 5751001451) := groupStats_246_66_34
private theorem hst_g8_2_13_14 : statsWU 261 71 34 = (301245, 44511775, 13902560, 7898289455) := groupStats_261_71_34
private theorem hst_g8_2_13_18 : statsWU 178 58 28 = (134850, 13889550, 5054700, 1693536200) := groupStats_178_58_28
private theorem hst_g8_2_13_36 : statsWU 292 92 45 = (545376, 91762088, 32540239, 18312188024) := groupStats_292_92_45
private def ivs_g8_2_13 : List AQInterval := [⟨2, 225, 3, 1690915, 2261610, 15497795742, 14998789646, 0⟩, ⟨4, 230, 3, 2261611, 2668044, 0, 0, 0⟩, ⟨14, 247, 3, 2668045, 3094871, 7536864142, 6818905153, 0⟩, ⟨18, 176, 2, 3094872, 3675227, 9717887573, 9512617325, 0⟩, ⟨36, 242, 1, 3675228, 6000000, 557107815287, 556599278463, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 14) || ((i == 18) || ((i == 36)))))
private def pSt_g8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221184, 30546688, 8931968, 5097426688)
  | 4 => (247384, 34398803, 10622348, 5751001451)
  | 14 => (301245, 44511775, 13902560, 7898289455)
  | 18 => (134850, 13889550, 5054700, 1693536200)
  | 36 => (545376, 91762088, 32540239, 18312188024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_13 : checkProfileCanon false 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_18.symm | inr hi => subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_13_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_13_18.symm | inr hi => subst hi; exact hst_g8_2_13_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_14_0 : statsWU 177 63 30 = (154411, 16004463, 6267704, 1948544029) := groupStats_177_63_30
private theorem hst_g8_2_14_2 : statsWU 245 62 32 = (220160, 30294784, 8889808, 5035458304) := groupStats_245_62_32
private theorem hst_g8_2_14_5 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_41
private theorem hst_g8_2_14_6 : statsWU 255 69 36 = (279090, 40266030, 12527130, 6979699860) := groupStats_255_69_36
private theorem hst_g8_2_14_14 : statsWU 260 71 34 = (299915, 44164645, 13839875, 7807688525) := groupStats_260_71_34
private theorem hst_g8_2_14_18 : statsWU 177 58 28 = (133951, 13729528, 5020103, 1665052284) := groupStats_177_58_28
private def ivs_g8_2_14 : List AQInterval := [⟨2, 227, 3, 1821986, 2358195, 7772696181, 7223223077, 0⟩, ⟨6, 238, 3, 2358196, 2743113, 7539058395, 7015737397, 0⟩, ⟨14, 249, 3, 2743114, 3149517, 16893107988, 16075075426, 0⟩, ⟨18, 177, 2, 3149518, 3721744, 11057704143, 10837255856, 0⟩, ⟨0, 160, 1, 3721745, 5410980, 110217033179, 110050669714, 0⟩, ⟨5, 253, 2, 5410981, 6000000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 18))))))
private def pSt_g8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154411, 16004463, 6267704, 1948544029)
  | 2 => (220160, 30294784, 8889808, 5035458304)
  | 5 => (388311, 59952865, 20176100, 11037269495)
  | 6 => (279090, 40266030, 12527130, 6979699860)
  | 14 => (299915, 44164645, 13839875, 7807688525)
  | 18 => (133951, 13729528, 5020103, 1665052284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_14 : checkProfileCanon false 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_14.symm | inr hi => subst hi; exact hpT_g8_2_18.symm)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_14_14.symm | inr hi => subst hi; exact hst_g8_2_14_18.symm)
    (by decide +kernel)

private theorem hst_g8_2_15_5 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_41
private theorem hst_g8_2_15_6 : statsWU 254 69 36 = (277830, 39944730, 12469380, 6897768360) := groupStats_254_69_36
private theorem hst_g8_2_15_18 : statsWU 176 58 28 = (133052, 13570405, 4985506, 1636887513) := groupStats_176_58_28
private theorem hst_g8_2_15_19 : statsWU 252 76 36 = (326155, 47099816, 16065622, 8099308510) := groupStats_252_76_36
private theorem hst_g8_2_15_20 : statsWU 208 75 36 = (253820, 30973440, 12274306, 4433006260) := groupStats_208_75_36
private theorem hst_g8_2_15_51 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) := groupStats_285_85_41
private def ivs_g8_2_15 : List AQInterval := [⟨51, 273, 4, 1953057, 2452974, 25535503026, 24076577861, 0⟩, ⟨6, 240, 3, 2452975, 2828791, 6966395357, 6442884986, 0⟩, ⟨19, 245, 3, 2828792, 3247226, 28450019306, 27672012099, 0⟩, ⟨18, 178, 2, 3247227, 3843277, 3791265855, 3557127364, 0⟩, ⟨20, 209, 2, 3843278, 4885869, 36296284781, 35985864398, 0⟩, ⟨5, 254, 2, 4885870, 6000000, 0, 0, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 18) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386630, 59498995, 20086720, 10914724595)
  | 6 => (277830, 39944730, 12469380, 6897768360)
  | 18 => (133052, 13570405, 4985506, 1636887513)
  | 19 => (326155, 47099816, 16065622, 8099308510)
  | 20 => (253820, 30973440, 12274306, 4433006260)
  | 51 => (460215, 75061980, 25392059, 14589076320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_15 : checkProfileCanon false 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_20.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_15_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_15_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_15_20.symm | inr hi => subst hi; exact hst_g8_2_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_16_5 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_41
private theorem hst_g8_2_16_6 : statsWU 253 69 36 = (276570, 39624690, 12411630, 6816478200) := groupStats_253_69_36
private theorem hst_g8_2_16_18 : statsWU 175 58 28 = (132153, 13412181, 4950909, 1609040089) := groupStats_175_58_28
private theorem hst_g8_2_16_19 : statsWU 251 76 36 = (324638, 46717532, 15989106, 8002972942) := groupStats_251_76_36
private theorem hst_g8_2_16_20 : statsWU 207 75 36 = (252340, 30665600, 12200602, 4368975540) := groupStats_207_75_36
private theorem hst_g8_2_16_51 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) := groupStats_284_85_41
private def ivs_g8_2_16 : List AQInterval := [⟨51, 276, 4, 2084128, 2582009, 4294845265, 3166929079, 0⟩, ⟨6, 242, 3, 2582010, 2925395, 0, 0, 0⟩, ⟨19, 246, 3, 2925396, 3338838, 6804946957, 6195335632, 0⟩, ⟨18, 179, 2, 3338839, 3926974, 0, 0, 0⟩, ⟨20, 210, 2, 3926975, 4918924, 36578253286, 36265512775, 0⟩, ⟨5, 256, 2, 4918925, 6000000, 0, 0, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 18) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384949, 59046806, 19997340, 10793085754)
  | 6 => (276570, 39624690, 12411630, 6816478200)
  | 18 => (132153, 13412181, 4950909, 1609040089)
  | 19 => (324638, 46717532, 15989106, 8002972942)
  | 20 => (252340, 30665600, 12200602, 4368975540)
  | 51 => (458325, 74523330, 25285330, 14435561070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_16 : checkProfileCanon false 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_20.symm | inr hi => subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_16_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_16_20.symm | inr hi => subst hi; exact hst_g8_2_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_17_0 : statsWU 174 63 30 = (151249, 15447951, 6135551, 1850595809) := groupStats_174_63_30
private theorem hst_g8_2_17_4 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_34
private theorem hst_g8_2_17_5 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_41
private theorem hst_g8_2_17_6 : statsWU 252 69 36 = (275310, 39305910, 12353880, 6735826860) := groupStats_252_69_36
private theorem hst_g8_2_17_19 : statsWU 250 76 36 = (323121, 46336765, 15912590, 7907400425) := groupStats_250_76_36
private theorem hst_g8_2_17_20 : statsWU 206 75 36 = (250860, 30359240, 12126898, 4305559020) := groupStats_206_75_36
private def ivs_g8_2_17 : List AQInterval := [⟨4, 232, 3, 2215199, 2674286, 4111238435, 3645315164, 0⟩, ⟨6, 244, 3, 2674287, 2995413, 0, 0, 0⟩, ⟨19, 248, 3, 2995414, 3418200, 13352238238, 12735163966, 0⟩, ⟨0, 180, 2, 3418201, 4014674, 11074053827, 10822547667, 0⟩, ⟨20, 211, 2, 4014675, 5002668, 30384244758, 30072052635, 0⟩, ⟨5, 257, 2, 5002669, 6000000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 20))))))
private def pSt_g8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151249, 15447951, 6135551, 1850595809)
  | 4 => (242760, 33268235, 10419640, 5474571795)
  | 5 => (383268, 58596298, 19907960, 10672349610)
  | 6 => (275310, 39305910, 12353880, 6735826860)
  | 19 => (323121, 46336765, 15912590, 7907400425)
  | 20 => (250860, 30359240, 12126898, 4305559020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_17 : checkProfileCanon false 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => subst hi; exact hpT_g8_2_20.symm)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_17_19.symm | inr hi => subst hi; exact hst_g8_2_17_20.symm)
    (by decide +kernel)

private theorem hst_g8_2_18_0 : statsWU 173 63 30 = (150195, 15264555, 6091500, 1818684905) := groupStats_173_63_30
private theorem hst_g8_2_18_5 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_41
private theorem hst_g8_2_18_13 : statsWU 199 72 34 = (223860, 26147485, 10381490, 3581312735) := groupStats_199_72_34
private theorem hst_g8_2_18_14 : statsWU 256 71 34 = (294595, 42789425, 13589135, 7452187505) := groupStats_256_71_34
private theorem hst_g8_2_18_19 : statsWU 249 76 36 = (321604, 45957515, 15836074, 7812587925) := groupStats_249_76_36
private theorem hst_g8_2_18_36 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) := groupStats_287_92_45
private def ivs_g8_2_18 : List AQInterval := [⟨36, 284, 4, 2346270, 2759900, 30936459951, 29131444213, 0⟩, ⟨14, 248, 3, 2759901, 3054353, 14748512666, 13890927151, 0⟩, ⟨19, 249, 3, 3054354, 3458283, 11313630301, 10692722472, 0⟩, ⟨0, 180, 2, 3458284, 4047167, 4891934835, 4704081612, 0⟩, ⟨13, 207, 2, 4047168, 4995056, 13400137543, 13082933667, 0⟩, ⟨5, 259, 2, 4995057, 6000000, 0, 0, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 36))))))
private def pSt_g8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150195, 15264555, 6091500, 1818684905)
  | 5 => (381587, 58147471, 19818580, 10552512801)
  | 13 => (223860, 26147485, 10381490, 3581312735)
  | 14 => (294595, 42789425, 13589135, 7452187505)
  | 19 => (321604, 45957515, 15836074, 7812587925)
  | 36 => (534336, 88560488, 31865074, 17383701944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_18 : checkProfileCanon false 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_18_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_18_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_18_19.symm | inr hi => subst hi; exact hst_g8_2_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_19_0 : statsWU 172 63 30 = (149141, 15082213, 6047449, 1787139739) := groupStats_172_63_30
private theorem hst_g8_2_19_5 : statsWU 265 80 41 = (379906, 57700325, 19729200, 10433571965) := groupStats_265_80_41
private theorem hst_g8_2_19_13 : statsWU 198 72 34 = (222495, 25875850, 10316285, 3527257370) := groupStats_198_72_34
private theorem hst_g8_2_19_19 : statsWU 248 76 36 = (320087, 45579782, 15759558, 7718532408) := groupStats_248_76_36
private theorem hst_g8_2_19_36 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) := groupStats_286_92_45
private def ivs_g8_2_19 : List AQInterval := [⟨36, 287, 4, 2477341, 2910699, 1339427649, 8904683, 0⟩, ⟨19, 245, 3, 2910700, 3220527, 16263131377, 15386066344, 0⟩, ⟨19, 252, 3, 3220528, 3619607, 0, 0, 0⟩, ⟨0, 183, 2, 3619608, 4292442, 864016483, 655997465, 0⟩, ⟨13, 211, 2, 4292443, 5346185, 256766619, 0, 0⟩, ⟨5, 260, 2, 5346186, 6000000, 0, 0, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149141, 15082213, 6047449, 1787139739)
  | 5 => (379906, 57700325, 19729200, 10433571965)
  | 13 => (222495, 25875850, 10316285, 3527257370)
  | 19 => (320087, 45579782, 15759558, 7718532408)
  | 36 => (532128, 87926792, 31730041, 17201831192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_19 : checkProfileCanon false 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_19_19.symm | inr hi => subst hi; exact hst_g8_2_19_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_20_0 : statsWU 171 63 30 = (148087, 14900925, 6003398, 1755958203) := groupStats_171_63_30
private theorem hst_g8_2_20_5 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_41
private theorem hst_g8_2_20_6 : statsWU 249 69 36 = (271530, 38357130, 12180630, 6497680560) := groupStats_249_69_36
private theorem hst_g8_2_20_13 : statsWU 197 72 34 = (221130, 25605580, 10251080, 3473743910) := groupStats_197_72_34
private theorem hst_g8_2_20_19 : statsWU 247 76 36 = (318570, 45203566, 15683042, 7625230840) := groupStats_247_76_36
private def ivs_g8_2_20 : List AQInterval := [⟨6, 244, 3, 2608412, 2937017, 0, 0, 0⟩, ⟨19, 246, 3, 2937018, 3225108, 27954366735, 27003780557, 0⟩, ⟨19, 252, 3, 3225109, 3606347, 0, 0, 0⟩, ⟨0, 182, 2, 3606348, 4207815, 0, 0, 0⟩, ⟨13, 210, 2, 4207816, 5193104, 13254948200, 12914500848, 0⟩, ⟨5, 261, 2, 5193105, 6000000, 0, 0, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 19)))))
private def pSt_g8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148087, 14900925, 6003398, 1755958203)
  | 5 => (378225, 57254860, 19639820, 10315523740)
  | 6 => (271530, 38357130, 12180630, 6497680560)
  | 13 => (221130, 25605580, 10251080, 3473743910)
  | 19 => (318570, 45203566, 15683042, 7625230840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_20 : checkProfileCanon false 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_19.symm)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_20_13.symm | inr hi => subst hi; exact hst_g8_2_20_19.symm)
    (by decide +kernel)

private theorem hst_g8_2_21_0 : statsWU 170 63 30 = (147033, 14720691, 5959347, 1725138189) := groupStats_170_63_30
private theorem hst_g8_2_21_13 : statsWU 196 72 34 = (219765, 25336675, 10185875, 3420769625) := groupStats_196_72_34
private theorem hst_g8_2_21_14 : statsWU 253 71 34 = (290605, 41771975, 13401080, 7192735095) := groupStats_253_71_34
private theorem hst_g8_2_21_19 : statsWU 246 76 36 = (317053, 44828867, 15606526, 7532680187) := groupStats_246_76_36
private theorem hst_g8_2_21_36 : statsWU 284 92 45 = (527712, 86666024, 31459975, 16841880824) := groupStats_284_92_45
private theorem hst_g8_2_21_54 : statsWU 253 83 41 = (383775, 56239141, 20628132, 9743065087) := groupStats_253_83_41
private def ivs_g8_2_21 : List AQInterval := [⟨14, 248, 3, 2739483, 2961459, 21656195372, 20845017411, 0⟩, ⟨19, 246, 3, 2961460, 3224288, 22105883513, 21055722645, 0⟩, ⟨54, 256, 3, 3224289, 3561025, 21471494220, 20502012004, 0⟩, ⟨0, 181, 2, 3561026, 4094829, 2259785186, 2077202807, 0⟩, ⟨13, 208, 2, 4094830, 4995638, 21182347946, 20745830718, 0⟩, ⟨36, 277, 2, 4995639, 6000000, 107653504587, 106967915420, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 36) || ((i == 54))))))
private def pSt_g8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147033, 14720691, 5959347, 1725138189)
  | 13 => (219765, 25336675, 10185875, 3420769625)
  | 14 => (290605, 41771975, 13401080, 7192735095)
  | 19 => (317053, 44828867, 15606526, 7532680187)
  | 36 => (527712, 86666024, 31459975, 16841880824)
  | 54 => (383775, 56239141, 20628132, 9743065087)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_21 : checkProfileCanon false 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_21_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_21_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_21_36.symm | inr hi => subst hi; exact hst_g8_2_21_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_22_0 : statsWU 169 63 30 = (145979, 14541511, 5915296, 1694677589) := groupStats_169_63_30
private theorem hst_g8_2_22_5 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_41
private theorem hst_g8_2_22_13 : statsWU 195 72 34 = (218400, 25069135, 10120670, 3368331785) := groupStats_195_72_34
private theorem hst_g8_2_22_14 : statsWU 252 71 34 = (289275, 41435485, 13338395, 7107603125) := groupStats_252_71_34
private theorem hst_g8_2_22_19 : statsWU 245 76 36 = (315536, 44455685, 15530010, 7440877415) := groupStats_245_76_36
private theorem hst_g8_2_22_54 : statsWU 252 83 41 = (381969, 55782223, 20528501, 9627464833) := groupStats_252_83_41
private def ivs_g8_2_22 : List AQInterval := [⟨14, 250, 3, 2870554, 3086477, 8470912720, 7914132410, 0⟩, ⟨19, 249, 3, 3086478, 3397293, 11742249876, 11118712575, 0⟩, ⟨54, 260, 3, 3397294, 3797806, 8035074134, 7291717562, 0⟩, ⟨0, 185, 2, 3797807, 4382902, 0, 0, 0⟩, ⟨13, 212, 2, 4382903, 5387650, 0, 0, 0⟩, ⟨5, 264, 2, 5387651, 6000000, 0, 0, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 54))))))
private def pSt_g8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145979, 14541511, 5915296, 1694677589)
  | 5 => (374863, 56368973, 19461060, 10082091675)
  | 13 => (218400, 25069135, 10120670, 3368331785)
  | 14 => (289275, 41435485, 13338395, 7107603125)
  | 19 => (315536, 44455685, 15530010, 7440877415)
  | 54 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_22 : checkProfileCanon false 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_22_19.symm | inr hi => subst hi; exact hst_g8_2_22_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_23_0 : statsWU 168 63 30 = (144925, 14363385, 5871245, 1664574295) := groupStats_168_63_30
private theorem hst_g8_2_23_19 : statsWU 244 76 36 = (314019, 44084020, 15453494, 7349819490) := groupStats_244_76_36
private theorem hst_g8_2_23_20 : statsWU 200 75 36 = (241980, 28552160, 11684674, 3937792340) := groupStats_200_75_36
private theorem hst_g8_2_23_54 : statsWU 251 83 41 = (380163, 55327111, 20428870, 9512776609) := groupStats_251_83_41
private def ivs_g8_2_23 : List AQInterval := [⟨19, 248, 3, 3001625, 3302458, 17696013402, 16213988511, 0⟩, ⟨54, 258, 3, 3302459, 3642931, 24097231220, 22922178233, 0⟩, ⟨0, 182, 2, 3642932, 4146442, 1104776527, 932461479, 0⟩, ⟨20, 212, 2, 4146443, 5027556, 25827037278, 25413106454, 0⟩, ⟨0, 163, 1, 5027557, 6000000, 54657975433, 54559926787, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 0) || ((i == 19) || ((i == 20) || ((i == 54))))
private def pSt_g8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144925, 14363385, 5871245, 1664574295)
  | 19 => (314019, 44084020, 15453494, 7349819490)
  | 20 => (241980, 28552160, 11684674, 3937792340)
  | 54 => (380163, 55327111, 20428870, 9512776609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_23 : checkProfileCanon false 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_20.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_23_20.symm | inr hi => subst hi; exact hst_g8_2_23_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_24_5 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_41
private theorem hst_g8_2_24_13 : statsWU 193 72 34 = (215670, 24538150, 9990260, 3265054520) := groupStats_193_72_34
private theorem hst_g8_2_24_19 : statsWU 243 76 36 = (312502, 43713872, 15376978, 7259503378) := groupStats_243_76_36
private theorem hst_g8_2_24_54 : statsWU 250 83 41 = (378357, 54873805, 20329239, 9398996803) := groupStats_250_83_41
private def ivs_g8_2_24 : List AQInterval := [⟨19, 252, 3, 3132696, 3489455, 9426094997, 8413747939, 0⟩, ⟨54, 262, 3, 3489456, 3897341, 350793172, 0, 0⟩, ⟨13, 203, 2, 3897342, 4498574, 31909168767, 31494518428, 0⟩, ⟨13, 214, 2, 4498575, 5497213, 323377621, 43396276, 0⟩, ⟨5, 266, 2, 5497214, 6000000, 0, 0, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 54))))
private def pSt_g8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371501, 55489810, 19282300, 9852189710)
  | 13 => (215670, 24538150, 9990260, 3265054520)
  | 19 => (312502, 43713872, 15376978, 7259503378)
  | 54 => (378357, 54873805, 20329239, 9398996803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_24 : checkProfileCanon false 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_19.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_24_19.symm | inr hi => subst hi; exact hst_g8_2_24_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_25_5 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_41
private theorem hst_g8_2_25_13 : statsWU 192 72 34 = (214305, 24274705, 9925055, 3214209635) := groupStats_192_72_34
private theorem hst_g8_2_25_54 : statsWU 249 83 41 = (376551, 54422305, 20229608, 9286121803) := groupStats_249_83_41
private def ivs_g8_2_25 : List AQInterval := [⟨54, 259, 3, 3263767, 3648043, 29898391601, 28844465947, 0⟩, ⟨54, 265, 3, 3648044, 4021201, 0, 0, 0⟩, ⟨13, 205, 2, 4021202, 4730281, 19063643928, 18675360260, 0⟩, ⟨13, 217, 2, 4730282, 5669912, 0, 0, 0⟩, ⟨5, 267, 2, 5669913, 6000000, 0, 0, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55052750, 19192920, 9738554110)
  | 13 => (214305, 24274705, 9925055, 3214209635)
  | 54 => (376551, 54422305, 20229608, 9286121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_25 : checkProfileCanon false 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_25_13.symm | inr hi => subst hi; exact hst_g8_2_25_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_26_0 : statsWU 165 63 30 = (141763, 13835331, 5739092, 1576387169) := groupStats_165_63_30
private theorem hst_g8_2_26_13 : statsWU 191 72 34 = (212940, 24012625, 9859850, 3163890275) := groupStats_191_72_34
private theorem hst_g8_2_26_36 : statsWU 279 92 45 = (516672, 83552744, 30784810, 15963913784) := groupStats_279_92_45
private theorem hst_g8_2_26_54 : statsWU 248 83 41 = (374745, 53972611, 20129977, 9174147997) := groupStats_248_83_41
private def ivs_g8_2_26 : List AQInterval := [⟨54, 263, 3, 3394838, 3871692, 14593288013, 13846891174, 0⟩, ⟨36, 290, 3, 3871693, 4301766, 38122956619, 36899601384, 0⟩, ⟨13, 210, 2, 4301767, 5186000, 3638184074, 3360020736, 0⟩, ⟨0, 167, 1, 5186001, 6000000, 63959297238, 63757852928, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 36) || ((i == 54))))
private def pSt_g8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141763, 13835331, 5739092, 1576387169)
  | 13 => (212940, 24012625, 9859850, 3163890275)
  | 36 => (516672, 83552744, 30784810, 15963913784)
  | 54 => (374745, 53972611, 20129977, 9174147997)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_26 : checkProfileCanon false 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_26_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_26_36.symm | inr hi => subst hi; exact hst_g8_2_26_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_27_5 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_41
private theorem hst_g8_2_27_13 : statsWU 190 72 34 = (211575, 23751910, 9794645, 3114093710) := groupStats_190_72_34
private theorem hst_g8_2_27_54 : statsWU 247 83 41 = (372939, 53524723, 20030346, 9063071773) := groupStats_247_83_41
private def ivs_g8_2_27 : List AQInterval := [⟨54, 266, 3, 3525909, 4032418, 0, 0, 0⟩, ⟨13, 205, 2, 4032419, 4674353, 23868718977, 23534062563, 0⟩, ⟨13, 216, 2, 4674354, 5587868, 0, 0, 0⟩, ⟨5, 268, 2, 5587869, 6000000, 13693517315, 13173263260, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366458, 54183673, 19014160, 9513896865)
  | 13 => (211575, 23751910, 9794645, 3114093710)
  | 54 => (372939, 53524723, 20030346, 9063071773)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_27 : checkProfileCanon false 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_27_13.symm | inr hi => subst hi; exact hst_g8_2_27_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_28_5 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_41
private theorem hst_g8_2_28_13 : statsWU 189 72 34 = (210210, 23492560, 9729440, 3064817210) := groupStats_189_72_34
private theorem hst_g8_2_28_58 : statsWU 246 83 40 = (370722, 53019560, 19896808, 8942950258) := groupStats_246_83_40
private def ivs_g8_2_28 : List AQInterval := [⟨58, 269, 3, 3656980, 4092420, 0, 0, 0⟩, ⟨13, 206, 2, 4092421, 4747820, 22315398541, 21888078344, 0⟩, ⟨13, 217, 2, 4747821, 5634467, 0, 0, 0⟩, ⟨5, 268, 2, 5634468, 6000000, 9263251996, 8739760266, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 58)))
private def pSt_g8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364777, 53751656, 18924780, 9402868496)
  | 13 => (210210, 23492560, 9729440, 3064817210)
  | 58 => (370722, 53019560, 19896808, 8942950258)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_28 : checkProfileCanon false 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_28_13.symm | inr hi => subst hi; exact hst_g8_2_28_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_29_5 : statsWU 255 80 41 = (363096, 53321320, 18835400, 9292702480) := groupStats_255_80_41
private theorem hst_g8_2_29_13 : statsWU 188 72 34 = (208845, 23234575, 9664235, 3016058045) := groupStats_188_72_34
private theorem hst_g8_2_29_36 : statsWU 276 92 45 = (510048, 81711272, 30379711, 15451980152) := groupStats_276_92_45
private def ivs_g8_2_29 : List AQInterval := [⟨36, 289, 3, 3788051, 4164447, 65600673238, 63847437084, 0⟩, ⟨13, 207, 2, 4164448, 4860688, 14682873924, 14356154355, 0⟩, ⟨13, 219, 2, 4860689, 5732124, 0, 0, 0⟩, ⟨5, 268, 2, 5732125, 6000000, 223157202, 0, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363096, 53321320, 18835400, 9292702480)
  | 13 => (208845, 23234575, 9664235, 3016058045)
  | 36 => (510048, 81711272, 30379711, 15451980152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_29 : checkProfileCanon false 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_29_13.symm | inr hi => subst hi; exact hst_g8_2_29_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_30_13 : statsWU 187 72 34 = (207480, 22977955, 9599030, 2967813485) := groupStats_187_72_34
private theorem hst_g8_2_30_36 : statsWU 275 92 45 = (507840, 81101864, 30244678, 15283783544) := groupStats_275_92_45
private theorem hst_g8_2_30_58 : statsWU 244 83 40 = (367114, 52133796, 19697876, 8725494294) := groupStats_244_83_40
private def ivs_g8_2_30 : List AQInterval := [⟨36, 294, 3, 3919122, 4448568, 50880106242, 49580044325, 0⟩, ⟨13, 212, 2, 4448569, 5300073, 0, 0, 0⟩, ⟨58, 261, 2, 5300074, 6000000, 54186008277, 53365769334, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 13) || ((i == 36) || ((i == 58)))
private def pSt_g8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (207480, 22977955, 9599030, 2967813485)
  | 36 => (507840, 81101864, 30244678, 15283783544)
  | 58 => (367114, 52133796, 19697876, 8725494294)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_30 : checkProfileCanon false 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_36.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_30_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_30_36.symm | inr hi => subst hi; exact hst_g8_2_30_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_31_5 : statsWU 253 80 41 = (359734, 52465691, 18656640, 9074944059) := groupStats_253_80_41
private theorem hst_g8_2_31_13 : statsWU 186 72 34 = (206115, 22722700, 9533825, 2920080800) := groupStats_186_72_34
private theorem hst_g8_2_31_36 : statsWU 274 92 45 = (505632, 80494664, 30109645, 15116803544) := groupStats_274_92_45
private def ivs_g8_2_31 : List AQInterval := [⟨36, 297, 3, 4050193, 4639962, 27157445221, 25923895110, 0⟩, ⟨13, 215, 2, 4639963, 5476899, 0, 0, 0⟩, ⟨5, 269, 2, 5476900, 6000000, 50609403197, 49803611093, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359734, 52465691, 18656640, 9074944059)
  | 13 => (206115, 22722700, 9533825, 2920080800)
  | 36 => (505632, 80494664, 30109645, 15116803544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_31 : checkProfileCanon false 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_31_13.symm | inr hi => subst hi; exact hst_g8_2_31_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_32_5 : statsWU 252 80 41 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_41
private theorem hst_g8_2_32_13 : statsWU 185 72 34 = (204750, 22468810, 9468620, 2872857260) := groupStats_185_72_34
private def ivs_g8_2_32 : List AQInterval := [⟨13, 209, 2, 4181264, 4879099, 24303573989, 23755322747, 0⟩, ⟨13, 219, 2, 4879100, 5681503, 0, 0, 0⟩, ⟨5, 268, 2, 5681504, 6000000, 11428869923, 10716586016, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358053, 52040398, 18567260, 8967344930)
  | 13 => (204750, 22468810, 9468620, 2872857260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_32 : checkProfileCanon false 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_32_5.symm | inr hi => subst hi; exact hst_g8_2_32_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_33_5 : statsWU 251 80 41 = (356372, 51616786, 18477880, 8860594706) := groupStats_251_80_41
private theorem hst_g8_2_33_13 : statsWU 184 72 34 = (203385, 22216285, 9403415, 2826140135) := groupStats_184_72_34
private theorem hst_g8_2_33_58 : statsWU 241 83 40 = (361702, 50818680, 19399478, 8405917498) := groupStats_241_83_40
private def ivs_g8_2_33 : List AQInterval := [⟨13, 212, 2, 4312335, 5159585, 12750327286, 12376202067, 0⟩, ⟨58, 258, 2, 5159586, 5652152, 77384243561, 76385260594, 0⟩, ⟨5, 269, 2, 5652153, 6000000, 16036789473, 15505176437, 0⟩]
private def mask_g8_2_33 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 58)))
private def pSt_g8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356372, 51616786, 18477880, 8860594706)
  | 13 => (203385, 22216285, 9403415, 2826140135)
  | 58 => (361702, 50818680, 19399478, 8405917498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_33 : checkProfileCanon false 33 8 2 ivs_g8_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_33) (mask := mask_g8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_33_13.symm | inr hi => subst hi; exact hst_g8_2_33_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_34_13 : statsWU 183 72 34 = (202020, 21965125, 9338210, 2779926695) := groupStats_183_72_34
private theorem hst_g8_2_34_58 : statsWU 240 83 40 = (359898, 50383916, 19300012, 8301139374) := groupStats_240_83_40
private def ivs_g8_2_34 : List AQInterval := [⟨13, 214, 2, 4443406, 5369873, 0, 0, 0⟩, ⟨58, 261, 2, 5369874, 6000000, 38791554431, 38154406253, 0⟩]
private def mask_g8_2_34 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (202020, 21965125, 9338210, 2779926695)
  | 58 => (359898, 50383916, 19300012, 8301139374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_34 : checkProfileCanon false 34 8 2 ivs_g8_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_34) (mask := mask_g8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_13.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_34_13.symm | inr hi => subst hi; exact hst_g8_2_34_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_35_5 : statsWU 249 80 41 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_41
private theorem hst_g8_2_35_13 : statsWU 182 72 34 = (200655, 21715330, 9273005, 2734214210) := groupStats_182_72_34
private def ivs_g8_2_35 : List AQInterval := [⟨13, 218, 2, 4574477, 5525795, 4361792691, 4084986925, 0⟩, ⟨5, 269, 2, 5525796, 5991748, 48827339215, 47945116101, 0⟩, ⟨5, 269, 2, 5991749, 6000000, 0, 0, 0⟩]
private def mask_g8_2_35 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353010, 50774605, 18299120, 8649627525)
  | 13 => (200655, 21715330, 9273005, 2734214210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_35 : checkProfileCanon false 35 8 2 ivs_g8_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_35) (mask := mask_g8_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_35_5.symm | inr hi => subst hi; exact hst_g8_2_35_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_36_5 : statsWU 248 80 41 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_41
private theorem hst_g8_2_36_13 : statsWU 181 72 34 = (199290, 21466900, 9207800, 2688999950) := groupStats_181_72_34
private def ivs_g8_2_36 : List AQInterval := [⟨13, 220, 2, 4705548, 5626901, 0, 0, 0⟩, ⟨5, 269, 2, 5626902, 6000000, 26424894476, 25758795374, 0⟩]
private def mask_g8_2_36 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351329, 50356036, 18209740, 8545403844)
  | 13 => (199290, 21466900, 9207800, 2688999950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_36 : checkProfileCanon false 36 8 2 ivs_g8_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_36) (mask := mask_g8_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_36_5.symm | inr hi => subst hi; exact hst_g8_2_36_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_37_5 : statsWU 247 80 41 = (349648, 49939148, 18120360, 8442015620) := groupStats_247_80_41
private theorem hst_g8_2_37_13 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) := groupStats_180_72_34
private def ivs_g8_2_37 : List AQInterval := [⟨13, 222, 2, 4836619, 5634577, 0, 0, 0⟩, ⟨5, 269, 2, 5634578, 6000000, 27547123925, 26875628582, 0⟩]
private def mask_g8_2_37 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (349648, 49939148, 18120360, 8442015620)
  | 13 => (197925, 21219835, 9142595, 2644281185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_37 : checkProfileCanon false 37 8 2 ivs_g8_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_37) (mask := mask_g8_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_37_5.symm | inr hi => subst hi; exact hst_g8_2_37_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_38_5 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_41
private theorem hst_g8_2_38_13 : statsWU 179 72 34 = (196560, 20974135, 9077390, 2600055185) := groupStats_179_72_34
private def ivs_g8_2_38 : List AQInterval := [⟨13, 221, 2, 4967690, 5556767, 0, 0, 0⟩, ⟨5, 269, 2, 5556768, 5943082, 51217286551, 50263274776, 0⟩, ⟨5, 269, 2, 5943083, 6000000, 3231313040, 2782619920, 0⟩]
private def mask_g8_2_38 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347967, 49523941, 18030980, 8339459491)
  | 13 => (196560, 20974135, 9077390, 2600055185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_38 : checkProfileCanon false 38 8 2 ivs_g8_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_38) (mask := mask_g8_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_38_5.symm | inr hi => subst hi; exact hst_g8_2_38_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_39_5 : statsWU 245 80 41 = (346286, 49110415, 17941600, 8237732095) := groupStats_245_80_41
private theorem hst_g8_2_39_20 : statsWU 184 75 36 = (218300, 23993760, 10505410, 3059797140) := groupStats_184_75_36
private def ivs_g8_2_39 : List AQInterval := [⟨20, 230, 2, 5098761, 5948769, 0, 0, 0⟩, ⟨5, 269, 2, 5948770, 6000000, 9178819794, 8442388915, 0⟩]
private def mask_g8_2_39 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346286, 49110415, 17941600, 8237732095)
  | 20 => (218300, 23993760, 10505410, 3059797140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_39 : checkProfileCanon false 39 8 2 ivs_g8_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_39) (mask := mask_g8_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_20.symm)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_39_5.symm | inr hi => subst hi; exact hst_g8_2_39_20.symm)
    (by decide +kernel)

private theorem hst_g8_2_40_5 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) := groupStats_244_80_41
private theorem hst_g8_2_40_58 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) := groupStats_234_83_40
private def ivs_g8_2_40 : List AQInterval := [⟨58, 258, 2, 5229832, 5622152, 71484578014, 70236695708, 0⟩, ⟨5, 270, 2, 5622153, 6000000, 48323141162, 47071653901, 0⟩]
private def mask_g8_2_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344605, 48698570, 17852220, 8136830070)
  | 58 => (349074, 47813216, 18703216, 7690566554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_40 : checkProfileCanon false 40 8 2 ivs_g8_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_40) (mask := mask_g8_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_40_5.symm | inr hi => subst hi; exact hst_g8_2_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_41_58 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) := groupStats_233_83_40
private def ivs_g8_2_41 : List AQInterval := [⟨58, 262, 2, 5360903, 6000000, 61141308251, 60208082552, 0⟩]
private def mask_g8_2_41 (i : Nat) : Bool := (i == 58)
private def pSt_g8_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (347270, 47391080, 18603750, 7591786730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_41 : checkProfileCanon false 41 8 2 ivs_g8_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_41) (mask := mask_g8_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_41_58.symm)
    (by decide +kernel)

theorem groupLo_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g8_2_6, hpr_g8_2_6⟩
  | 7 => exact ⟨ivs_g8_2_7, hpr_g8_2_7⟩
  | 8 => exact ⟨ivs_g8_2_8, hpr_g8_2_8⟩
  | 9 => exact ⟨ivs_g8_2_9, hpr_g8_2_9⟩
  | 10 => exact ⟨ivs_g8_2_10, hpr_g8_2_10⟩
  | 11 => exact ⟨ivs_g8_2_11, hpr_g8_2_11⟩
  | 12 => exact ⟨ivs_g8_2_12, hpr_g8_2_12⟩
  | 13 => exact ⟨ivs_g8_2_13, hpr_g8_2_13⟩
  | 14 => exact ⟨ivs_g8_2_14, hpr_g8_2_14⟩
  | 15 => exact ⟨ivs_g8_2_15, hpr_g8_2_15⟩
  | 16 => exact ⟨ivs_g8_2_16, hpr_g8_2_16⟩
  | 17 => exact ⟨ivs_g8_2_17, hpr_g8_2_17⟩
  | 18 => exact ⟨ivs_g8_2_18, hpr_g8_2_18⟩
  | 19 => exact ⟨ivs_g8_2_19, hpr_g8_2_19⟩
  | 20 => exact ⟨ivs_g8_2_20, hpr_g8_2_20⟩
  | 21 => exact ⟨ivs_g8_2_21, hpr_g8_2_21⟩
  | 22 => exact ⟨ivs_g8_2_22, hpr_g8_2_22⟩
  | 23 => exact ⟨ivs_g8_2_23, hpr_g8_2_23⟩
  | 24 => exact ⟨ivs_g8_2_24, hpr_g8_2_24⟩
  | 25 => exact ⟨ivs_g8_2_25, hpr_g8_2_25⟩
  | 26 => exact ⟨ivs_g8_2_26, hpr_g8_2_26⟩
  | 27 => exact ⟨ivs_g8_2_27, hpr_g8_2_27⟩
  | 28 => exact ⟨ivs_g8_2_28, hpr_g8_2_28⟩
  | 29 => exact ⟨ivs_g8_2_29, hpr_g8_2_29⟩
  | 30 => exact ⟨ivs_g8_2_30, hpr_g8_2_30⟩
  | 31 => exact ⟨ivs_g8_2_31, hpr_g8_2_31⟩
  | 32 => exact ⟨ivs_g8_2_32, hpr_g8_2_32⟩
  | 33 => exact ⟨ivs_g8_2_33, hpr_g8_2_33⟩
  | 34 => exact ⟨ivs_g8_2_34, hpr_g8_2_34⟩
  | 35 => exact ⟨ivs_g8_2_35, hpr_g8_2_35⟩
  | 36 => exact ⟨ivs_g8_2_36, hpr_g8_2_36⟩
  | 37 => exact ⟨ivs_g8_2_37, hpr_g8_2_37⟩
  | 38 => exact ⟨ivs_g8_2_38, hpr_g8_2_38⟩
  | 39 => exact ⟨ivs_g8_2_39, hpr_g8_2_39⟩
  | 40 => exact ⟨ivs_g8_2_40, hpr_g8_2_40⟩
  | 41 => exact ⟨ivs_g8_2_41, hpr_g8_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
