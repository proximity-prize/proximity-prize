import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g5_2_0 := baseRank_66_30
private abbrev pT_g5_2_0 := tailRank_66_30
private theorem hpT_g5_2_0 : buildWUTables 66 30 = (pB_g5_2_0, pT_g5_2_0) := rank_eq_66_30
private abbrev pB_g5_2_1 := baseRank_68_34
private abbrev pT_g5_2_1 := tailRank_68_34
private theorem hpT_g5_2_1 : buildWUTables 68 34 = (pB_g5_2_1, pT_g5_2_1) := rank_eq_68_34
private abbrev pB_g5_2_2 := baseRank_65_32
private abbrev pT_g5_2_2 := tailRank_65_32
private theorem hpT_g5_2_2 : buildWUTables 65 32 = (pB_g5_2_2, pT_g5_2_2) := rank_eq_65_32
private abbrev pB_g5_2_4 := baseRank_69_34
private abbrev pT_g5_2_4 := tailRank_69_34
private theorem hpT_g5_2_4 : buildWUTables 69 34 = (pB_g5_2_4, pT_g5_2_4) := rank_eq_69_34
private abbrev pB_g5_2_5 := baseRank_83_41
private abbrev pT_g5_2_5 := tailRank_83_41
private theorem hpT_g5_2_5 : buildWUTables 83 41 = (pB_g5_2_5, pT_g5_2_5) := rank_eq_83_41
private abbrev pB_g5_2_6 := baseRank_72_36
private abbrev pT_g5_2_6 := tailRank_72_36
private theorem hpT_g5_2_6 : buildWUTables 72 36 = (pB_g5_2_6, pT_g5_2_6) := rank_eq_72_36
private abbrev pB_g5_2_7 := baseRank_63_29
private abbrev pT_g5_2_7 := tailRank_63_29
private theorem hpT_g5_2_7 : buildWUTables 63 29 = (pB_g5_2_7, pT_g5_2_7) := rank_eq_63_29
private abbrev pB_g5_2_10 := baseRank_87_41
private abbrev pT_g5_2_10 := tailRank_87_41
private theorem hpT_g5_2_10 : buildWUTables 87 41 = (pB_g5_2_10, pT_g5_2_10) := rank_eq_87_41
private abbrev pB_g5_2_12 := baseRank_113_55
private abbrev pT_g5_2_12 := tailRank_113_55
private theorem hpT_g5_2_12 : buildWUTables 113 55 = (pB_g5_2_12, pT_g5_2_12) := rank_eq_113_55
private abbrev pB_g5_2_13 := baseRank_75_34
private abbrev pT_g5_2_13 := tailRank_75_34
private theorem hpT_g5_2_13 : buildWUTables 75 34 = (pB_g5_2_13, pT_g5_2_13) := rank_eq_75_34
private abbrev pB_g5_2_14 := baseRank_74_34
private abbrev pT_g5_2_14 := tailRank_74_34
private theorem hpT_g5_2_14 : buildWUTables 74 34 = (pB_g5_2_14, pT_g5_2_14) := rank_eq_74_34
private abbrev pB_g5_2_17 := baseRank_64_29
private abbrev pT_g5_2_17 := tailRank_64_29
private theorem hpT_g5_2_17 : buildWUTables 64 29 = (pB_g5_2_17, pT_g5_2_17) := rank_eq_64_29
private abbrev pB_g5_2_19 := baseRank_79_36
private abbrev pT_g5_2_19 := tailRank_79_36
private theorem hpT_g5_2_19 : buildWUTables 79 36 = (pB_g5_2_19, pT_g5_2_19) := rank_eq_79_36
private abbrev pB_g5_2_20 := baseRank_78_36
private abbrev pT_g5_2_20 := tailRank_78_36
private theorem hpT_g5_2_20 : buildWUTables 78 36 = (pB_g5_2_20, pT_g5_2_20) := rank_eq_78_36
private abbrev pB_g5_2_22 := baseRank_107_52
private abbrev pT_g5_2_22 := tailRank_107_52
private theorem hpT_g5_2_22 : buildWUTables 107 52 = (pB_g5_2_22, pT_g5_2_22) := rank_eq_107_52
private abbrev pB_g5_2_36 := baseRank_95_45
private abbrev pT_g5_2_36 := tailRank_95_45
private theorem hpT_g5_2_36 : buildWUTables 95 45 = (pB_g5_2_36, pT_g5_2_36) := rank_eq_95_45
private abbrev pB_g5_2_39 := baseRank_58_26
private abbrev pT_g5_2_39 := tailRank_58_26
private theorem hpT_g5_2_39 : buildWUTables 58 26 = (pB_g5_2_39, pT_g5_2_39) := rank_eq_58_26
private abbrev pB_g5_2_40 := baseRank_69_32
private abbrev pT_g5_2_40 := tailRank_69_32
private theorem hpT_g5_2_40 : buildWUTables 69 32 = (pB_g5_2_40, pT_g5_2_40) := rank_eq_69_32
private abbrev pB_g5_2_44 := baseRank_107_49
private abbrev pT_g5_2_44 := tailRank_107_49
private theorem hpT_g5_2_44 : buildWUTables 107 49 = (pB_g5_2_44, pT_g5_2_44) := rank_eq_107_49
private abbrev pB_g5_2_51 := baseRank_88_41
private abbrev pT_g5_2_51 := tailRank_88_41
private theorem hpT_g5_2_51 : buildWUTables 88 41 = (pB_g5_2_51, pT_g5_2_51) := rank_eq_88_41
private abbrev pB_g5_2_54 := baseRank_86_41
private abbrev pT_g5_2_54 := tailRank_86_41
private theorem hpT_g5_2_54 : buildWUTables 86 41 = (pB_g5_2_54, pT_g5_2_54) := rank_eq_86_41
private abbrev pB_g5_2_55 := baseRank_66_29
private abbrev pT_g5_2_55 := tailRank_66_29
private theorem hpT_g5_2_55 : buildWUTables 66 29 = (pB_g5_2_55, pT_g5_2_55) := rank_eq_66_29
private abbrev pB_g5_2_57 := baseRank_85_42
private abbrev pT_g5_2_57 := tailRank_85_42
private theorem hpT_g5_2_57 : buildWUTables 85 42 = (pB_g5_2_57, pT_g5_2_57) := rank_eq_85_42
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_2_0, pT_g5_2_0)
  | 1 => (pB_g5_2_1, pT_g5_2_1)
  | 2 => (pB_g5_2_2, pT_g5_2_2)
  | 4 => (pB_g5_2_4, pT_g5_2_4)
  | 5 => (pB_g5_2_5, pT_g5_2_5)
  | 6 => (pB_g5_2_6, pT_g5_2_6)
  | 7 => (pB_g5_2_7, pT_g5_2_7)
  | 10 => (pB_g5_2_10, pT_g5_2_10)
  | 12 => (pB_g5_2_12, pT_g5_2_12)
  | 13 => (pB_g5_2_13, pT_g5_2_13)
  | 14 => (pB_g5_2_14, pT_g5_2_14)
  | 17 => (pB_g5_2_17, pT_g5_2_17)
  | 19 => (pB_g5_2_19, pT_g5_2_19)
  | 20 => (pB_g5_2_20, pT_g5_2_20)
  | 22 => (pB_g5_2_22, pT_g5_2_22)
  | 36 => (pB_g5_2_36, pT_g5_2_36)
  | 39 => (pB_g5_2_39, pT_g5_2_39)
  | 40 => (pB_g5_2_40, pT_g5_2_40)
  | 44 => (pB_g5_2_44, pT_g5_2_44)
  | 51 => (pB_g5_2_51, pT_g5_2_51)
  | 54 => (pB_g5_2_54, pT_g5_2_54)
  | 55 => (pB_g5_2_55, pT_g5_2_55)
  | 57 => (pB_g5_2_57, pT_g5_2_57)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_14 : statsWU 271 74 34 = (337225, 51759015, 16184980, 9536862195) := groupStats_271_74_34
private def ivs_g5_2_3 : List AQInterval := [⟨14, 229, 7, 388008, 812625, 14578939568, 12803580981, 0⟩, ⟨14, 230, 6, 812626, 999389, 59014725499, 56398652213, 0⟩, ⟨14, 237, 6, 999390, 1221011, 28943013750, 26984484966, 0⟩, ⟨14, 244, 6, 1221012, 1424962, 0, 0, 0⟩, ⟨14, 218, 2, 1424963, 6000000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (337225, 51759015, 16184980, 9536862195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon false 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_14 : statsWU 270 74 34 = (335790, 51370130, 16114630, 9431474360) := groupStats_270_74_34
private def ivs_g5_2_4 : List AQInterval := [⟨14, 235, 7, 519079, 918171, 0, 0, 0⟩, ⟨14, 234, 6, 918172, 1131803, 34755077542, 33235456724, 0⟩, ⟨14, 241, 6, 1131804, 1344254, 0, 0, 0⟩, ⟨14, 248, 6, 1344255, 1501938, 0, 0, 0⟩, ⟨14, 234, 4, 1501939, 1808878, 145156831511, 144390771567, 0⟩, ⟨14, 220, 2, 1808879, 6000000, 0, 0, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 14)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (335790, 51370130, 16114630, 9431474360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon false 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_14.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_14.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_1 : statsWU 264 68 34 = (282975, 42038325, 12532485, 7532251825) := groupStats_264_68_34
private theorem hst_g5_2_5_5 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private theorem hst_g5_2_5_7 : statsWU 212 63 29 = (190575, 23109625, 7764845, 3342294725) := groupStats_212_63_29
private theorem hst_g5_2_5_14 : statsWU 269 74 34 = (334355, 50982680, 16044280, 9326862860) := groupStats_269_74_34
private theorem hst_g5_2_5_17 : statsWU 234 64 29 = (219240, 29060190, 9084715, 4624786530) := groupStats_234_64_29
private theorem hst_g5_2_5_40 : statsWU 250 69 32 = (271491, 38487350, 12150270, 6545071588) := groupStats_250_69_32
private def ivs_g5_2_5 : List AQInterval := [⟨1, 230, 6, 650150, 1072119, 13575275705, 12635154950, 0⟩, ⟨14, 239, 6, 1072120, 1281887, 6067942974, 4952964349, 0⟩, ⟨17, 213, 5, 1281888, 1501333, 2976959738, 2361618889, 0⟩, ⟨40, 231, 5, 1501334, 1734741, 17038472921, 16278600600, 0⟩, ⟨7, 178, 2, 1734742, 2753278, 156022140258, 155783299120, 0⟩, ⟨5, 271, 3, 2753279, 6000000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 7) || ((i == 14) || ((i == 17) || ((i == 40))))))
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (282975, 42038325, 12532485, 7532251825)
  | 5 => (430731, 68752915, 23218538, 13080627133)
  | 7 => (190575, 23109625, 7764845, 3342294725)
  | 14 => (334355, 50982680, 16044280, 9326862860)
  | 17 => (219240, 29060190, 9084715, 4624786530)
  | 40 => (271491, 38487350, 12150270, 6545071588)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon false 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_17.symm | inr hi => subst hi; exact hpT_g5_2_40.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_5_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_5_17.symm | inr hi => subst hi; exact hst_g5_2_5_40.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_1 : statsWU 263 68 34 = (281750, 41714925, 12477150, 7446874225) := groupStats_263_68_34
private theorem hst_g5_2_6_2 : statsWU 253 65 32 = (248523, 35371798, 10518189, 6073652662) := groupStats_253_65_32
private theorem hst_g5_2_6_5 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private theorem hst_g5_2_6_14 : statsWU 268 74 34 = (332920, 50596665, 15973930, 9223024825) := groupStats_268_74_34
private theorem hst_g5_2_6_39 : statsWU 211 58 26 = (163053, 19498941, 6113880, 2799146889) := groupStats_211_58_26
private theorem hst_g5_2_6_40 : statsWU 249 69 32 = (270237, 38173850, 12092927, 6466696588) := groupStats_249_69_32
private def ivs_g5_2_6 : List AQInterval := [⟨1, 234, 6, 781221, 1155046, 0, 0, 0⟩, ⟨14, 242, 6, 1155047, 1351708, 2639903438, 1526655548, 0⟩, ⟨2, 229, 5, 1351709, 1550130, 4933868461, 4275727102, 0⟩, ⟨40, 232, 5, 1550131, 1766805, 8514359011, 7767240062, 0⟩, ⟨39, 200, 4, 1766806, 2021243, 0, 0, 0⟩, ⟨5, 228, 2, 2021244, 6000000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 5) || ((i == 14) || ((i == 39) || ((i == 40))))))
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (281750, 41714925, 12477150, 7446874225)
  | 2 => (248523, 35371798, 10518189, 6073652662)
  | 5 => (428925, 68249041, 23118907, 12940046287)
  | 14 => (332920, 50596665, 15973930, 9223024825)
  | 39 => (163053, 19498941, 6113880, 2799146889)
  | 40 => (270237, 38173850, 12092927, 6466696588)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon false 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_39.symm | inr hi => subst hi; exact hpT_g5_2_40.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_6_39.symm | inr hi => subst hi; exact hst_g5_2_6_40.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_4 : statsWU 252 69 34 = (275310, 39305910, 12353880, 6735826860) := groupStats_252_69_34
private theorem hst_g5_2_7_5 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_41
private theorem hst_g5_2_7_6 : statsWU 262 72 36 = (310763, 46147621, 14554098, 8222584999) := groupStats_262_72_36
private theorem hst_g5_2_7_7 : statsWU 210 63 29 = (188475, 22665475, 7677235, 3248356475) := groupStats_210_63_29
private theorem hst_g5_2_7_13 : statsWU 210 75 34 = (255045, 31378865, 12295255, 4532000935) := groupStats_210_75_34
private theorem hst_g5_2_7_17 : statsWU 232 64 29 = (217080, 28555830, 8993265, 4507017930) := groupStats_232_64_29
private theorem hst_g5_2_7_40 : statsWU 248 69 32 = (268983, 37861604, 12035584, 6388947334) := groupStats_248_69_32
private def ivs_g5_2_7 : List AQInterval := [⟨6, 237, 6, 912292, 1245661, 14433878282, 13396386097, 0⟩, ⟨17, 211, 5, 1245662, 1420508, 2602939007, 2199844170, 0⟩, ⟨4, 230, 5, 1420509, 1594741, 15874629855, 15280794835, 0⟩, ⟨40, 233, 5, 1594742, 1802745, 0, 0, 0⟩, ⟨7, 200, 4, 1802746, 2040980, 9237581262, 8806261255, 0⟩, ⟨13, 193, 3, 2040981, 2488826, 119798393004, 119387262906, 0⟩, ⟨5, 229, 2, 2488827, 6000000, 0, 0, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 13) || ((i == 17) || ((i == 40)))))))
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (275310, 39305910, 12353880, 6735826860)
  | 5 => (427119, 67746973, 23019276, 12800471383)
  | 6 => (310763, 46147621, 14554098, 8222584999)
  | 7 => (188475, 22665475, 7677235, 3248356475)
  | 13 => (255045, 31378865, 12295255, 4532000935)
  | 17 => (217080, 28555830, 8993265, 4507017930)
  | 40 => (268983, 37861604, 12035584, 6388947334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon false 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_17.symm | inr hi => subst hi; exact hpT_g5_2_40.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_7_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_7_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_7_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_7_17.symm | inr hi => subst hi; exact hst_g5_2_7_40.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_4 : statsWU 251 69 34 = (274050, 38988390, 12296130, 6655811820) := groupStats_251_69_34
private theorem hst_g5_2_8_5 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_41
private theorem hst_g5_2_8_6 : statsWU 261 72 36 = (309394, 45788943, 14488608, 8128611363) := groupStats_261_72_36
private theorem hst_g5_2_8_7 : statsWU 209 63 29 = (187425, 22444975, 7633430, 3202051475) := groupStats_209_63_29
private theorem hst_g5_2_8_13 : statsWU 209 75 34 = (253575, 31070165, 12222280, 4467173935) := groupStats_209_75_34
private theorem hst_g5_2_8_14 : statsWU 266 74 34 = (330050, 49828940, 15833230, 9017657670) := groupStats_266_74_34
private theorem hst_g5_2_8_17 : statsWU 231 64 29 = (216000, 28305270, 8947540, 4448888010) := groupStats_231_64_29
private def ivs_g5_2_8 : List AQInterval := [⟨14, 243, 6, 1043363, 1344902, 11401551169, 10280671078, 0⟩, ⟨17, 214, 5, 1344903, 1491195, 2450732904, 1842902665, 0⟩, ⟨4, 232, 5, 1491196, 1651214, 8532451868, 7762100218, 0⟩, ⟨6, 244, 5, 1651215, 1829314, 12315859089, 11445430519, 0⟩, ⟨7, 201, 4, 1829315, 2060308, 15210701572, 14776720325, 0⟩, ⟨13, 206, 4, 2060309, 2342817, 25359809386, 24466353170, 0⟩, ⟨5, 231, 2, 2342818, 6000000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 13) || ((i == 14) || ((i == 17)))))))
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (274050, 38988390, 12296130, 6655811820)
  | 5 => (425313, 67246711, 22919645, 12661898809)
  | 6 => (309394, 45788943, 14488608, 8128611363)
  | 7 => (187425, 22444975, 7633430, 3202051475)
  | 13 => (253575, 31070165, 12222280, 4467173935)
  | 14 => (330050, 49828940, 15833230, 9017657670)
  | 17 => (216000, 28305270, 8947540, 4448888010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon false 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_14.symm | inr hi => subst hi; exact hpT_g5_2_17.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_8_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_8_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_8_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_8_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_8_14.symm | inr hi => subst hi; exact hst_g5_2_8_17.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_2 : statsWU 250 65 32 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_32
private theorem hst_g5_2_9_5 : statsWU 275 83 41 = (423507, 66748255, 22820014, 12524324953) := groupStats_275_83_41
private theorem hst_g5_2_9_6 : statsWU 260 72 36 = (308025, 45431634, 14423118, 8035353714) := groupStats_260_72_36
private theorem hst_g5_2_9_7 : statsWU 208 63 29 = (186375, 22225525, 7589625, 3156186425) := groupStats_208_63_29
private theorem hst_g5_2_9_13 : statsWU 208 75 34 = (252105, 30762935, 12149305, 4402962865) := groupStats_208_75_34
private theorem hst_g5_2_9_14 : statsWU 265 74 34 = (328615, 49447230, 15762880, 8916122810) := groupStats_265_74_34
private theorem hst_g5_2_9_19 : statsWU 258 79 36 = (357346, 52931164, 18247586, 9324084286) := groupStats_258_79_36
private theorem hst_g5_2_9_40 : statsWU 246 69 32 = (266475, 37240874, 11920898, 6235316032) := groupStats_246_69_32
private def ivs_g5_2_9 : List AQInterval := [⟨14, 247, 6, 1174434, 1409318, 0, 0, 0⟩, ⟨2, 229, 5, 1409319, 1515166, 0, 0, 0⟩, ⟨40, 230, 5, 1515167, 1657590, 17987371000, 17230135883, 0⟩, ⟨6, 244, 5, 1657591, 1813752, 16330921286, 15460390909, 0⟩, ⟨19, 247, 5, 1813753, 1998862, 32853576139, 31478012595, 0⟩, ⟨7, 205, 4, 1998863, 2241851, 0, 0, 0⟩, ⟨13, 211, 4, 2241852, 2599177, 0, 0, 0⟩, ⟨5, 233, 2, 2599178, 6000000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 40))))))))
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (245157, 34523566, 10372890, 5859895954)
  | 5 => (423507, 66748255, 22820014, 12524324953)
  | 6 => (308025, 45431634, 14423118, 8035353714)
  | 7 => (186375, 22225525, 7589625, 3156186425)
  | 13 => (252105, 30762935, 12149305, 4402962865)
  | 14 => (328615, 49447230, 15762880, 8916122810)
  | 19 => (357346, 52931164, 18247586, 9324084286)
  | 40 => (266475, 37240874, 11920898, 6235316032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon false 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_19.symm | inr hi => subst hi; exact hpT_g5_2_40.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_9_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_9_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_9_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_9_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_9_19.symm | inr hi => subst hi; exact hst_g5_2_9_40.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_0 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) := groupStats_181_66_30
private theorem hst_g5_2_10_2 : statsWU 249 65 32 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_32
private theorem hst_g5_2_10_5 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_41
private theorem hst_g5_2_10_13 : statsWU 207 75 34 = (250635, 30457175, 12076330, 4339364785) := groupStats_207_75_34
private theorem hst_g5_2_10_14 : statsWU 264 74 34 = (327180, 49066955, 15692530, 8815349935) := groupStats_264_74_34
private theorem hst_g5_2_10_19 : statsWU 257 79 36 = (355718, 52511140, 18162412, 9215718094) := groupStats_257_79_36
private theorem hst_g5_2_10_40 : statsWU 245 69 32 = (265221, 36932390, 11863555, 6159428968) := groupStats_245_69_32
private def ivs_g5_2_10 : List AQInterval := [⟨2, 229, 5, 1305505, 1460191, 15624033881, 14943504103, 0⟩, ⟨5, 258, 6, 1460192, 1563405, 13935657111, 12483614178, 0⟩, ⟨5, 262, 6, 1563406, 1661251, 15715371335, 14216949152, 0⟩, ⟨40, 234, 5, 1661252, 1794115, 0, 0, 0⟩, ⟨14, 251, 5, 1794116, 1934782, 14389637971, 13528354263, 0⟩, ⟨19, 250, 5, 1934783, 2117713, 8177814593, 7233186090, 0⟩, ⟨13, 207, 4, 2117714, 2379468, 17977988447, 17430287370, 0⟩, ⟨0, 181, 3, 2379469, 2795317, 32849446495, 32440789943, 0⟩, ⟨5, 234, 2, 2795318, 6000000, 0, 0, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 40)))))))
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170903, 18175362, 7241786, 2265607162)
  | 2 => (244035, 34243066, 10324457, 5789770954)
  | 5 => (421701, 66251605, 22720383, 12387746203)
  | 13 => (250635, 30457175, 12076330, 4339364785)
  | 14 => (327180, 49066955, 15692530, 8815349935)
  | 19 => (355718, 52511140, 18162412, 9215718094)
  | 40 => (265221, 36932390, 11863555, 6159428968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon false 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_19.symm | inr hi => subst hi; exact hpT_g5_2_40.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_10_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_10_19.symm | inr hi => subst hi; exact hst_g5_2_10_40.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_5 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_41
private theorem hst_g5_2_11_10 : statsWU 289 87 41 = (486591, 80569139, 27446538, 15884653309) := groupStats_289_87_41
private theorem hst_g5_2_11_12 : statsWU 264 113 55 = (688884, 109482996, 49944216, 20084143744) := groupStats_264_113_55
private theorem hst_g5_2_11_13 : statsWU 206 75 34 = (249165, 30152885, 12003355, 4276376755) := groupStats_206_75_34
private theorem hst_g5_2_11_22 : statsWU 366 107 52 = (930468, 194430712, 64726250, 48478722852) := groupStats_366_107_52
private theorem hst_g5_2_11_44 : statsWU 344 107 49 = (859925, 170175175, 59533825, 39979554925) := groupStats_344_107_49
private theorem hst_g5_2_11_57 : statsWU 248 85 42 = (390698, 56450658, 21477984, 9606045372) := groupStats_248_85_42
private def ivs_g5_2_11 : List AQInterval := [⟨22, 352, 8, 1436576, 1726445, 27047969059, 22899303424, 0⟩, ⟨10, 279, 6, 1726446, 1882619, 25384591463, 23667870117, 0⟩, ⟨44, 336, 7, 1882620, 2057541, 57106041992, 53593149678, 0⟩, ⟨57, 249, 5, 2057542, 2278851, 25259490352, 24140477089, 0⟩, ⟨13, 212, 4, 2278852, 2619806, 3668782844, 3115790587, 0⟩, ⟨12, 264, 4, 2619807, 3208803, 249813014334, 247691941969, 0⟩, ⟨5, 236, 2, 3208804, 6000000, 0, 0, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 5) || ((i == 10) || ((i == 12) || ((i == 13) || ((i == 22) || ((i == 44) || ((i == 57)))))))
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (419895, 65756761, 22620752, 12252158947)
  | 10 => (486591, 80569139, 27446538, 15884653309)
  | 12 => (688884, 109482996, 49944216, 20084143744)
  | 13 => (249165, 30152885, 12003355, 4276376755)
  | 22 => (930468, 194430712, 64726250, 48478722852)
  | 44 => (859925, 170175175, 59533825, 39979554925)
  | 57 => (390698, 56450658, 21477984, 9606045372)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon false 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_22.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_44.symm | inr hi => subst hi; exact hpT_g5_2_57.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_11_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_11_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_11_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_11_22.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_11_44.symm | inr hi => subst hi; exact hst_g5_2_11_57.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_5 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_41
private theorem hst_g5_2_12_13 : statsWU 205 75 34 = (247695, 29850065, 11930380, 4213995835) := groupStats_205_75_34
private theorem hst_g5_2_12_20 : statsWU 211 78 36 = (275243, 34192181, 13803035, 4970711979) := groupStats_211_78_36
private theorem hst_g5_2_12_36 : statsWU 293 95 45 = (578289, 97992811, 35561450, 19646549239) := groupStats_293_95_45
private theorem hst_g5_2_12_51 : statsWU 288 88 41 = (493920, 81649176, 28151207, 16051333032) := groupStats_288_88_41
private def ivs_g5_2_12 : List AQInterval := [⟨5, 263, 6, 1567647, 1661464, 0, 0, 0⟩, ⟨51, 275, 6, 1661465, 1706513, 30366623772, 28666960905, 0⟩, ⟨51, 278, 6, 1706514, 1799032, 31668571150, 29934325436, 0⟩, ⟨51, 281, 6, 1799033, 1905330, 0, 0, 0⟩, ⟨36, 288, 6, 1905331, 2016120, 21606415382, 18383673974, 0⟩, ⟨36, 293, 6, 2016121, 2173721, 8260085571, 6268091811, 0⟩, ⟨13, 208, 4, 2173722, 2402710, 15525472379, 14983246125, 0⟩, ⟨20, 219, 4, 2402711, 2765181, 0, 0, 0⟩, ⟨20, 212, 3, 2765182, 3360574, 84306349294, 83582774815, 0⟩, ⟨5, 237, 2, 3360575, 6000000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418089, 65263723, 22521121, 12117559573)
  | 13 => (247695, 29850065, 11930380, 4213995835)
  | 20 => (275243, 34192181, 13803035, 4970711979)
  | 36 => (578289, 97992811, 35561450, 19646549239)
  | 51 => (493920, 81649176, 28151207, 16051333032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon false 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_36.symm | inr hi => subst hi; exact hpT_g5_2_51.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_12_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_12_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_12_36.symm | inr hi => subst hi; exact hst_g5_2_12_51.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_0 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) := groupStats_178_66_30
private theorem hst_g5_2_13_5 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_41
private theorem hst_g5_2_13_13 : statsWU 204 75 34 = (246225, 29548715, 11857405, 4152219085) := groupStats_204_75_34
private theorem hst_g5_2_13_20 : statsWU 210 78 36 = (273652, 33856480, 13720784, 4899879068) := groupStats_210_78_36
private theorem hst_g5_2_13_36 : statsWU 292 95 45 = (575943, 97305433, 35413445, 19445147485) := groupStats_292_95_45
private theorem hst_g5_2_13_51 : statsWU 287 88 41 = (491904, 81068568, 28033516, 15884117928) := groupStats_287_88_41
private def ivs_g5_2_13 : List AQInterval := [⟨51, 280, 6, 1698718, 1831410, 34471897716, 32736158995, 0⟩, ⟨51, 283, 6, 1831411, 1953165, 0, 0, 0⟩, ⟨36, 290, 6, 1953166, 2068235, 23470697201, 14246145644, 0⟩, ⟨36, 295, 6, 2068236, 2214759, 14284826991, 12242894072, 0⟩, ⟨13, 209, 4, 2214760, 2438770, 13666011623, 13129815147, 0⟩, ⟨20, 220, 4, 2438771, 2799387, 0, 0, 0⟩, ⟨0, 190, 3, 2799388, 3372768, 1416478699, 1129305015, 0⟩, ⟨5, 239, 2, 3372769, 6000000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167462, 17555982, 7091498, 2154116468)
  | 5 => (416283, 64772491, 22421490, 11983944469)
  | 13 => (246225, 29548715, 11857405, 4152219085)
  | 20 => (273652, 33856480, 13720784, 4899879068)
  | 36 => (575943, 97305433, 35413445, 19445147485)
  | 51 => (491904, 81068568, 28033516, 15884117928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon false 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_36.symm | inr hi => subst hi; exact hpT_g5_2_51.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_13_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_13_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_13_36.symm | inr hi => subst hi; exact hst_g5_2_13_51.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_0 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) := groupStats_177_66_30
private theorem hst_g5_2_14_13 : statsWU 203 75 34 = (244755, 29248835, 11784430, 4091043565) := groupStats_203_75_34
private theorem hst_g5_2_14_20 : statsWU 209 78 36 = (272061, 33522370, 13638533, 4829715968) := groupStats_209_78_36
private theorem hst_g5_2_14_36 : statsWU 291 95 45 = (573597, 96620401, 35265440, 19245118141) := groupStats_291_95_45
private theorem hst_g5_2_14_51 : statsWU 286 88 41 = (489888, 80489976, 27915825, 15718062024) := groupStats_286_88_41
private def ivs_g5_2_14 : List AQInterval := [⟨51, 286, 6, 1829789, 1994531, 4146728408, 2435528766, 0⟩, ⟨36, 292, 6, 1994532, 2133550, 8657827289, 6405589670, 0⟩, ⟨36, 297, 6, 2133551, 2251033, 11422921166, 8946353426, 0⟩, ⟨13, 210, 4, 2251034, 2461147, 17882707228, 16943380523, 0⟩, ⟨20, 221, 4, 2461148, 2795881, 15054287152, 13706516190, 0⟩, ⟨0, 190, 3, 2795882, 3346110, 6319065001, 6030643631, 0⟩, ⟨36, 239, 1, 3346111, 6000000, 622828930163, 622294509172, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166315, 17351816, 7041402, 2117774920)
  | 13 => (244755, 29248835, 11784430, 4091043565)
  | 20 => (272061, 33522370, 13638533, 4829715968)
  | 36 => (573597, 96620401, 35265440, 19245118141)
  | 51 => (489888, 80489976, 27915825, 15718062024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon false 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_36.symm | inr hi => subst hi; exact hpT_g5_2_51.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_14_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_14_36.symm | inr hi => subst hi; exact hst_g5_2_14_51.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_0 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) := groupStats_176_66_30
private theorem hst_g5_2_15_5 : statsWU 269 83 41 = (412671, 63795445, 22222228, 11719652623) := groupStats_269_83_41
private theorem hst_g5_2_15_20 : statsWU 208 78 36 = (270470, 33189851, 13556282, 4760219497) := groupStats_208_78_36
private theorem hst_g5_2_15_36 : statsWU 290 95 45 = (571251, 95937715, 35117435, 19046456515) := groupStats_290_95_45
private theorem hst_g5_2_15_54 : statsWU 259 86 41 = (419244, 62993665, 23319639, 11177760685) := groupStats_259_86_41
private def ivs_g5_2_15 : List AQInterval := [⟨36, 291, 6, 1960860, 2096449, 5760221053, 3758042878, 0⟩, ⟨36, 296, 6, 2096450, 2226637, 914003246, 0, 0⟩, ⟨54, 264, 5, 2226638, 2379890, 22235611265, 20998824798, 0⟩, ⟨20, 218, 4, 2379891, 2654548, 17763097282, 17163043888, 0⟩, ⟨0, 186, 3, 2654549, 3107219, 9947127122, 9586050083, 0⟩, ⟨20, 218, 3, 3107220, 3770372, 35337309349, 34784113699, 0⟩, ⟨5, 242, 2, 3770373, 6000000, 0, 0, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165168, 17148797, 6991306, 2081840557)
  | 5 => (412671, 63795445, 22222228, 11719652623)
  | 20 => (270470, 33189851, 13556282, 4760219497)
  | 36 => (571251, 95937715, 35117435, 19046456515)
  | 54 => (419244, 62993665, 23319639, 11177760685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon false 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_36.symm | inr hi => subst hi; exact hpT_g5_2_54.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_15_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_15_36.symm | inr hi => subst hi; exact hst_g5_2_15_54.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_0 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) := groupStats_175_66_30
private theorem hst_g5_2_16_5 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_41
private theorem hst_g5_2_16_13 : statsWU 201 75 34 = (241815, 28653485, 11638480, 3970484455) := groupStats_201_75_34
private theorem hst_g5_2_16_20 : statsWU 207 78 36 = (268879, 32858923, 13474031, 4691386473) := groupStats_207_78_36
private theorem hst_g5_2_16_36 : statsWU 289 95 45 = (568905, 95257375, 34969430, 18849157915) := groupStats_289_95_45
private theorem hst_g5_2_16_54 : statsWU 258 86 41 = (417312, 62493277, 23209298, 11048160193) := groupStats_258_86_41
private def ivs_g5_2_16 : List AQInterval := [⟨36, 298, 6, 2091931, 2252423, 0, 0, 0⟩, ⟨54, 265, 5, 2252424, 2398246, 25244881640, 23991000675, 0⟩, ⟨20, 218, 4, 2398247, 2644824, 13936442184, 13344684566, 0⟩, ⟨0, 185, 3, 2644825, 3042968, 7386804413, 7106645698, 0⟩, ⟨13, 212, 3, 3042969, 3649125, 22323397033, 21840374168, 0⟩, ⟨36, 264, 2, 3649126, 5107630, 433129239385, 432329271956, 0⟩, ⟨5, 292, 3, 5107631, 6000000, 0, 0, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54))))))
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164021, 16946925, 6941210, 2046311085)
  | 5 => (410865, 63309631, 22122597, 11588968657)
  | 13 => (241815, 28653485, 11638480, 3970484455)
  | 20 => (268879, 32858923, 13474031, 4691386473)
  | 36 => (568905, 95257375, 34969430, 18849157915)
  | 54 => (417312, 62493277, 23209298, 11048160193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon false 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_36.symm | inr hi => subst hi; exact hpT_g5_2_54.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_16_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_16_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_16_36.symm | inr hi => subst hi; exact hst_g5_2_16_54.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_0 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) := groupStats_174_66_30
private theorem hst_g5_2_17_5 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_41
private theorem hst_g5_2_17_13 : statsWU 200 75 34 = (240345, 28358015, 11565505, 3911094985) := groupStats_200_75_34
private theorem hst_g5_2_17_20 : statsWU 206 78 36 = (267288, 32529586, 13391780, 4623213714) := groupStats_206_78_36
private theorem hst_g5_2_17_54 : statsWU 257 86 41 = (415380, 61994821, 23098957, 10919558545) := groupStats_257_86_41
private def ivs_g5_2_17 : List AQInterval := [⟨54, 265, 5, 2223002, 2381226, 26865891065, 25622652511, 0⟩, ⟨13, 213, 4, 2381227, 2578528, 2822846917, 2284273609, 0⟩, ⟨20, 224, 4, 2578529, 2904431, 2517706486, 1915669976, 0⟩, ⟨0, 192, 3, 2904432, 3397948, 8604936571, 8322948896, 0⟩, ⟨0, 178, 2, 3397949, 4216405, 46885431355, 46661453216, 0⟩, ⟨5, 245, 2, 4216406, 6000000, 0, 0, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 54)))))
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162874, 16746200, 6891114, 2011184210)
  | 5 => (409059, 62825623, 22022966, 11459254513)
  | 13 => (240345, 28358015, 11565505, 3911094985)
  | 20 => (267288, 32529586, 13391780, 4623213714)
  | 54 => (415380, 61994821, 23098957, 10919558545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon false 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => subst hi; exact hpT_g5_2_54.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_17_20.symm | inr hi => subst hi; exact hst_g5_2_17_54.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_0 : statsWU 173 66 30 = (161727, 16546622, 6841018, 1976457638) := groupStats_173_66_30
private theorem hst_g5_2_18_5 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_41
private theorem hst_g5_2_18_20 : statsWU 205 78 36 = (265697, 32201840, 13309529, 4555698038) := groupStats_205_78_36
private theorem hst_g5_2_18_54 : statsWU 256 86 41 = (413448, 61498297, 22988616, 10791951877) := groupStats_256_86_41
private def ivs_g5_2_18 : List AQInterval := [⟨54, 271, 5, 2354073, 2595949, 0, 0, 0⟩, ⟨20, 224, 4, 2595950, 2893610, 0, 0, 0⟩, ⟨0, 191, 3, 2893611, 3373303, 0, 0, 0⟩, ⟨20, 224, 3, 3373304, 4104315, 20929256710, 20336624884, 0⟩, ⟨5, 249, 2, 4104316, 6000000, 0, 0, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 54))))
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161727, 16546622, 6841018, 1976457638)
  | 5 => (407253, 62343421, 21923335, 11330506579)
  | 20 => (265697, 32201840, 13309529, 4555698038)
  | 54 => (413448, 61498297, 22988616, 10791951877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon false 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_20.symm | inr hi => subst hi; exact hpT_g5_2_54.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_18_20.symm | inr hi => subst hi; exact hst_g5_2_18_54.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_0 : statsWU 172 66 30 = (160580, 16348191, 6790922, 1942129075) := groupStats_172_66_30
private theorem hst_g5_2_19_5 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_41
private theorem hst_g5_2_19_20 : statsWU 204 78 36 = (264106, 31875685, 13227278, 4488836263) := groupStats_204_78_36
private def ivs_g5_2_19 : List AQInterval := [⟨20, 222, 4, 2485144, 2796276, 1125050284, 655632832, 0⟩, ⟨0, 188, 3, 2796277, 3202499, 0, 0, 0⟩, ⟨20, 219, 3, 3202500, 3830361, 20209755332, 19682580347, 0⟩, ⟨0, 186, 2, 3830362, 4942018, 28027666145, 27793156535, 0⟩, ⟨5, 297, 3, 4942019, 6000000, 0, 0, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20)))
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160580, 16348191, 6790922, 1942129075)
  | 5 => (405447, 61863025, 21823704, 11202721243)
  | 20 => (264106, 31875685, 13227278, 4488836263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon false 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => subst hi; exact hpT_g5_2_20.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_19_5.symm | inr hi => subst hi; exact hst_g5_2_19_20.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_0 : statsWU 171 66 30 = (159433, 16150907, 6740826, 1908196227) := groupStats_171_66_30
private theorem hst_g5_2_20_20 : statsWU 203 78 36 = (262515, 31551121, 13145027, 4422625207) := groupStats_203_78_36
private def ivs_g5_2_20 : List AQInterval := [⟨20, 228, 4, 2616215, 2972670, 0, 0, 0⟩, ⟨0, 193, 3, 2972671, 3442527, 0, 0, 0⟩, ⟨20, 225, 3, 3442528, 4169949, 10060278073, 9595453285, 0⟩, ⟨0, 158, 1, 4169950, 6000000, 96804426856, 96716471672, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 0) || ((i == 20))
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159433, 16150907, 6740826, 1908196227)
  | 20 => (262515, 31551121, 13145027, 4422625207)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon false 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_0.symm | inr hi => subst hi; exact hpT_g5_2_20.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_20_0.symm | inr hi => subst hi; exact hst_g5_2_20_20.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_0 : statsWU 170 66 30 = (158286, 15954770, 6690730, 1874656800) := groupStats_170_66_30
private def ivs_g5_2_21 : List AQInterval := [⟨0, 188, 3, 2747286, 3108676, 12582985280, 12165008272, 0⟩, ⟨0, 196, 3, 3108677, 3557544, 0, 0, 0⟩, ⟨0, 180, 2, 3557545, 4297866, 46598196423, 46198771458, 0⟩, ⟨0, 159, 1, 4297867, 6000000, 93491652706, 93399627820, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158286, 15954770, 6690730, 1874656800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon false 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_0 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) := groupStats_169_66_30
private def ivs_g5_2_22 : List AQInterval := [⟨0, 193, 3, 2878357, 3370386, 6124338974, 5838362535, 0⟩, ⟨0, 200, 3, 3370387, 3668706, 0, 0, 0⟩, ⟨0, 182, 2, 3668707, 4516520, 38107050235, 37794833264, 0⟩, ⟨0, 159, 1, 4516521, 6000000, 75103517384, 75023945659, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157139, 15759780, 6640634, 1841508500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon false 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_0 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) := groupStats_168_66_30
private def ivs_g5_2_23 : List AQInterval := [⟨0, 196, 3, 3009428, 3507473, 0, 0, 0⟩, ⟨0, 177, 2, 3507474, 3942288, 50988127636, 50271680151, 0⟩, ⟨0, 186, 2, 3942289, 4986295, 13545150283, 13332040455, 0⟩, ⟨0, 200, 2, 4986296, 6000000, 0, 0, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155992, 15565937, 6590538, 1808749033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon false 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_0 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) := groupStats_167_66_30
private def ivs_g5_2_24 : List AQInterval := [⟨0, 199, 3, 3140499, 3536669, 0, 0, 0⟩, ⟨0, 178, 2, 3536670, 3976857, 56097628610, 55014715443, 0⟩, ⟨0, 187, 2, 3976858, 5025830, 17730294329, 17468564426, 0⟩, ⟨0, 201, 2, 5025831, 6000000, 0, 0, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154845, 15373241, 6540442, 1776376105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon false 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_5 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_41
private theorem hst_g5_2_25_36 : statsWU 280 95 45 = (547791, 89239885, 33637385, 17134032505) := groupStats_280_95_45
private theorem hst_g5_2_25_55 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) := groupStats_185_66_29
private def ivs_g5_2_25 : List AQInterval := [⟨55, 213, 3, 3271570, 3631314, 5770980544, 5439109666, 0⟩, ⟨36, 307, 4, 3631315, 4010518, 42456331713, 40527441337, 0⟩, ⟨36, 317, 4, 4010519, 4441302, 0, 0, 0⟩, ⟨55, 205, 2, 4441303, 5175052, 28578417233, 28180255759, 0⟩, ⟨5, 264, 2, 5175053, 6000000, 157748287664, 157234071062, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (394611, 59018575, 21225918, 10456021513)
  | 36 => (547791, 89239885, 33637385, 17134032505)
  | 55 => (174420, 18900535, 7374725, 2405288375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon false 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_2_36.symm | inr hi => subst hi; exact hpT_g5_2_55.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_2_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_2_25_36.symm | inr hi => subst hi; exact hst_g5_2_25_55.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_36 : statsWU 279 95 45 = (545445, 88583005, 33489380, 16950106105) := groupStats_279_95_45
private def ivs_g5_2_26 : List AQInterval := [⟨36, 299, 4, 3402641, 3610017, 74585178756, 72858623977, 0⟩, ⟨36, 307, 4, 3610018, 3984842, 58195405744, 56352044682, 0⟩, ⟨36, 317, 4, 3984843, 4415370, 16236636311, 14877362741, 0⟩, ⟨36, 326, 4, 4415371, 4706976, 0, 0, 0⟩, ⟨36, 304, 3, 4706977, 5336751, 92313948205, 90960131490, 0⟩, ⟨36, 314, 3, 5336752, 6000000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 36)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (545445, 88583005, 33489380, 16950106105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon false 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_36.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_36.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_36 : statsWU 278 95 45 = (543099, 87928471, 33341375, 16767491119) := groupStats_278_95_45
private def ivs_g5_2_27 : List AQInterval := [⟨36, 305, 4, 3533712, 3894792, 60368053842, 55990306149, 0⟩, ⟨36, 314, 4, 3894793, 4325367, 0, 0, 0⟩, ⟨36, 324, 4, 4325368, 4649617, 0, 0, 0⟩, ⟨36, 302, 3, 4649618, 5217884, 91310868778, 90027717574, 0⟩, ⟨36, 314, 3, 5217885, 6000000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 36)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (543099, 87928471, 33341375, 16767491119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon false 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_36.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_36.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_0 : statsWU 163 66 30 = (150257, 14613927, 6340058, 1650703903) := groupStats_163_66_30
private def ivs_g5_2_28 : List AQInterval := [⟨0, 179, 2, 3664783, 4137573, 40354661212, 39756210000, 0⟩, ⟨0, 189, 2, 4137574, 5196421, 8245637462, 8020946684, 0⟩, ⟨0, 201, 2, 5196422, 6000000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150257, 14613927, 6340058, 1650703903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon false 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_0 : statsWU 162 66 30 = (149110, 14426966, 6289962, 1620229260) := groupStats_162_66_30
private def ivs_g5_2_29 : List AQInterval := [⟨0, 183, 2, 3795854, 4556756, 31704278856, 31295527362, 0⟩, ⟨0, 196, 2, 4556757, 5711565, 0, 0, 0⟩, ⟨0, 201, 2, 5711566, 6000000, 0, 0, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149110, 14426966, 6289962, 1620229260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon false 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_0 : statsWU 161 66 30 = (147963, 14241152, 6239866, 1590127392) := groupStats_161_66_30
private def ivs_g5_2_30 : List AQInterval := [⟨0, 187, 2, 3926925, 4854455, 30355993669, 29990630395, 0⟩, ⟨0, 201, 2, 4854456, 5989222, 0, 0, 0⟩, ⟨0, 202, 2, 5989223, 6000000, 0, 0, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147963, 14241152, 6239866, 1590127392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon false 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_0 : statsWU 160 66 30 = (146816, 14056485, 6189770, 1560396005) := groupStats_160_66_30
private def ivs_g5_2_31 : List AQInterval := [⟨0, 190, 2, 4057996, 5104410, 23865904790, 23577401844, 0⟩, ⟨0, 202, 2, 5104411, 6000000, 0, 0, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146816, 14056485, 6189770, 1560396005)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon false 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_0 : statsWU 159 66 30 = (145669, 13872965, 6139674, 1531032805) := groupStats_159_66_30
private def ivs_g5_2_32 : List AQInterval := [⟨0, 192, 2, 4189067, 5328233, 12068985403, 11796590110, 0⟩, ⟨0, 202, 2, 5328234, 6000000, 0, 0, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145669, 13872965, 6139674, 1531032805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon false 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_33_0 : statsWU 158 66 30 = (144522, 13690592, 6089578, 1502035498) := groupStats_158_66_30
private def ivs_g5_2_33 : List AQInterval := [⟨0, 195, 2, 4320138, 5520277, 9618965706, 9389828769, 0⟩, ⟨0, 203, 2, 5520278, 6000000, 0, 0, 0⟩]
private def mask_g5_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144522, 13690592, 6089578, 1502035498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_33 : checkProfileCanon false 33 5 2 ivs_g5_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_33) (mask := mask_g5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_34_0 : statsWU 157 66 30 = (143375, 13509366, 6039482, 1473401790) := groupStats_157_66_30
private def ivs_g5_2_34 : List AQInterval := [⟨0, 197, 2, 4451209, 5702113, 1118599521, 924283173, 0⟩, ⟨0, 203, 2, 5702114, 6000000, 0, 0, 0⟩]
private def mask_g5_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143375, 13509366, 6039482, 1473401790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_34 : checkProfileCanon false 34 5 2 ivs_g5_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_34) (mask := mask_g5_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_35_0 : statsWU 156 66 30 = (142228, 13329287, 5989386, 1445129387) := groupStats_156_66_30
private def ivs_g5_2_35 : List AQInterval := [⟨0, 200, 2, 4582280, 5864761, 0, 0, 0⟩, ⟨0, 203, 2, 5864762, 6000000, 0, 0, 0⟩]
private def mask_g5_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142228, 13329287, 5989386, 1445129387)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_35 : checkProfileCanon false 35 5 2 ivs_g5_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_35) (mask := mask_g5_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_36_0 : statsWU 155 66 30 = (141081, 13150355, 5939290, 1417215995) := groupStats_155_66_30
private def ivs_g5_2_36 : List AQInterval := [⟨0, 203, 2, 4713351, 5967245, 1886186970, 1699236595, 0⟩, ⟨0, 204, 2, 5967246, 6000000, 0, 0, 0⟩]
private def mask_g5_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141081, 13150355, 5939290, 1417215995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_36 : checkProfileCanon false 36 5 2 ivs_g5_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_36) (mask := mask_g5_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_37_0 : statsWU 154 66 30 = (139934, 12972570, 5889194, 1389659320) := groupStats_154_66_30
private def ivs_g5_2_37 : List AQInterval := [⟨0, 204, 2, 4844422, 6000000, 0, 0, 0⟩]
private def mask_g5_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139934, 12972570, 5889194, 1389659320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_37 : checkProfileCanon false 37 5 2 ivs_g5_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_37) (mask := mask_g5_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_38_0 : statsWU 153 66 30 = (138787, 12795932, 5839098, 1362457068) := groupStats_153_66_30
private def ivs_g5_2_38 : List AQInterval := [⟨0, 205, 2, 4975493, 6000000, 0, 0, 0⟩]
private def mask_g5_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138787, 12795932, 5839098, 1362457068)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_38 : checkProfileCanon false 38 5 2 ivs_g5_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_38) (mask := mask_g5_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_39_0 : statsWU 152 66 30 = (137640, 12620441, 5789002, 1335606945) := groupStats_152_66_30
private def ivs_g5_2_39 : List AQInterval := [⟨0, 207, 2, 5106564, 5994923, 0, 0, 0⟩, ⟨0, 163, 1, 5994924, 6000000, 40387042650, 40243810236, 0⟩]
private def mask_g5_2_39 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137640, 12620441, 5789002, 1335606945)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_39 : checkProfileCanon false 39 5 2 ivs_g5_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_39) (mask := mask_g5_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_39_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_40_0 : statsWU 151 66 30 = (136493, 12446097, 5738906, 1309106657) := groupStats_151_66_30
private def ivs_g5_2_40 : List AQInterval := [⟨0, 206, 2, 5237635, 5919365, 0, 0, 0⟩, ⟨0, 164, 1, 5919366, 6000000, 37242185411, 37124944494, 0⟩]
private def mask_g5_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136493, 12446097, 5738906, 1309106657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_40 : checkProfileCanon false 40 5 2 ivs_g5_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_40) (mask := mask_g5_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g5_2_41_0 : statsWU 150 66 30 = (135346, 12272900, 5688810, 1282953910) := groupStats_150_66_30
private def ivs_g5_2_41 : List AQInterval := [⟨0, 205, 2, 5368706, 5820993, 0, 0, 0⟩, ⟨0, 164, 1, 5820994, 6000000, 50412925703, 50230187438, 0⟩]
private def mask_g5_2_41 (i : Nat) : Bool := (i == 0)
private def pSt_g5_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135346, 12272900, 5688810, 1282953910)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_41 : checkProfileCanon false 41 5 2 ivs_g5_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_41) (mask := mask_g5_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_0.symm)
    (by intro i hi; unfold mask_g5_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_41_0.symm)
    (by decide +kernel)

theorem groupLo_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g5_2_3, hpr_g5_2_3⟩
  | 4 => exact ⟨ivs_g5_2_4, hpr_g5_2_4⟩
  | 5 => exact ⟨ivs_g5_2_5, hpr_g5_2_5⟩
  | 6 => exact ⟨ivs_g5_2_6, hpr_g5_2_6⟩
  | 7 => exact ⟨ivs_g5_2_7, hpr_g5_2_7⟩
  | 8 => exact ⟨ivs_g5_2_8, hpr_g5_2_8⟩
  | 9 => exact ⟨ivs_g5_2_9, hpr_g5_2_9⟩
  | 10 => exact ⟨ivs_g5_2_10, hpr_g5_2_10⟩
  | 11 => exact ⟨ivs_g5_2_11, hpr_g5_2_11⟩
  | 12 => exact ⟨ivs_g5_2_12, hpr_g5_2_12⟩
  | 13 => exact ⟨ivs_g5_2_13, hpr_g5_2_13⟩
  | 14 => exact ⟨ivs_g5_2_14, hpr_g5_2_14⟩
  | 15 => exact ⟨ivs_g5_2_15, hpr_g5_2_15⟩
  | 16 => exact ⟨ivs_g5_2_16, hpr_g5_2_16⟩
  | 17 => exact ⟨ivs_g5_2_17, hpr_g5_2_17⟩
  | 18 => exact ⟨ivs_g5_2_18, hpr_g5_2_18⟩
  | 19 => exact ⟨ivs_g5_2_19, hpr_g5_2_19⟩
  | 20 => exact ⟨ivs_g5_2_20, hpr_g5_2_20⟩
  | 21 => exact ⟨ivs_g5_2_21, hpr_g5_2_21⟩
  | 22 => exact ⟨ivs_g5_2_22, hpr_g5_2_22⟩
  | 23 => exact ⟨ivs_g5_2_23, hpr_g5_2_23⟩
  | 24 => exact ⟨ivs_g5_2_24, hpr_g5_2_24⟩
  | 25 => exact ⟨ivs_g5_2_25, hpr_g5_2_25⟩
  | 26 => exact ⟨ivs_g5_2_26, hpr_g5_2_26⟩
  | 27 => exact ⟨ivs_g5_2_27, hpr_g5_2_27⟩
  | 28 => exact ⟨ivs_g5_2_28, hpr_g5_2_28⟩
  | 29 => exact ⟨ivs_g5_2_29, hpr_g5_2_29⟩
  | 30 => exact ⟨ivs_g5_2_30, hpr_g5_2_30⟩
  | 31 => exact ⟨ivs_g5_2_31, hpr_g5_2_31⟩
  | 32 => exact ⟨ivs_g5_2_32, hpr_g5_2_32⟩
  | 33 => exact ⟨ivs_g5_2_33, hpr_g5_2_33⟩
  | 34 => exact ⟨ivs_g5_2_34, hpr_g5_2_34⟩
  | 35 => exact ⟨ivs_g5_2_35, hpr_g5_2_35⟩
  | 36 => exact ⟨ivs_g5_2_36, hpr_g5_2_36⟩
  | 37 => exact ⟨ivs_g5_2_37, hpr_g5_2_37⟩
  | 38 => exact ⟨ivs_g5_2_38, hpr_g5_2_38⟩
  | 39 => exact ⟨ivs_g5_2_39, hpr_g5_2_39⟩
  | 40 => exact ⟨ivs_g5_2_40, hpr_g5_2_40⟩
  | 41 => exact ⟨ivs_g5_2_41, hpr_g5_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
