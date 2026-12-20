import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g5_1_0 := baseRank_66_31
private abbrev pT_g5_1_0 := tailRank_66_31
private theorem hpT_g5_1_0 : buildWUTables 66 31 = (pB_g5_1_0, pT_g5_1_0) := rank_eq_66_31
private abbrev pB_g5_1_1 := baseRank_68_35
private abbrev pT_g5_1_1 := tailRank_68_35
private theorem hpT_g5_1_1 : buildWUTables 68 35 = (pB_g5_1_1, pT_g5_1_1) := rank_eq_68_35
private abbrev pB_g5_1_2 := baseRank_65_33
private abbrev pT_g5_1_2 := tailRank_65_33
private theorem hpT_g5_1_2 : buildWUTables 65 33 = (pB_g5_1_2, pT_g5_1_2) := rank_eq_65_33
private abbrev pB_g5_1_4 := baseRank_69_35
private abbrev pT_g5_1_4 := tailRank_69_35
private theorem hpT_g5_1_4 : buildWUTables 69 35 = (pB_g5_1_4, pT_g5_1_4) := rank_eq_69_35
private abbrev pB_g5_1_5 := baseRank_83_42
private abbrev pT_g5_1_5 := tailRank_83_42
private theorem hpT_g5_1_5 : buildWUTables 83 42 = (pB_g5_1_5, pT_g5_1_5) := rank_eq_83_42
private abbrev pB_g5_1_6 := baseRank_72_37
private abbrev pT_g5_1_6 := tailRank_72_37
private theorem hpT_g5_1_6 : buildWUTables 72 37 = (pB_g5_1_6, pT_g5_1_6) := rank_eq_72_37
private abbrev pB_g5_1_7 := baseRank_63_30
private abbrev pT_g5_1_7 := tailRank_63_30
private theorem hpT_g5_1_7 : buildWUTables 63 30 = (pB_g5_1_7, pT_g5_1_7) := rank_eq_63_30
private abbrev pB_g5_1_10 := baseRank_87_42
private abbrev pT_g5_1_10 := tailRank_87_42
private theorem hpT_g5_1_10 : buildWUTables 87 42 = (pB_g5_1_10, pT_g5_1_10) := rank_eq_87_42
private abbrev pB_g5_1_12 := baseRank_113_56
private abbrev pT_g5_1_12 := tailRank_113_56
private theorem hpT_g5_1_12 : buildWUTables 113 56 = (pB_g5_1_12, pT_g5_1_12) := rank_eq_113_56
private abbrev pB_g5_1_13 := baseRank_75_35
private abbrev pT_g5_1_13 := tailRank_75_35
private theorem hpT_g5_1_13 : buildWUTables 75 35 = (pB_g5_1_13, pT_g5_1_13) := rank_eq_75_35
private abbrev pB_g5_1_14 := baseRank_74_35
private abbrev pT_g5_1_14 := tailRank_74_35
private theorem hpT_g5_1_14 : buildWUTables 74 35 = (pB_g5_1_14, pT_g5_1_14) := rank_eq_74_35
private abbrev pB_g5_1_18 := baseRank_61_29
private abbrev pT_g5_1_18 := tailRank_61_29
private theorem hpT_g5_1_18 : buildWUTables 61 29 = (pB_g5_1_18, pT_g5_1_18) := rank_eq_61_29
private abbrev pB_g5_1_19 := baseRank_79_37
private abbrev pT_g5_1_19 := tailRank_79_37
private theorem hpT_g5_1_19 : buildWUTables 79 37 = (pB_g5_1_19, pT_g5_1_19) := rank_eq_79_37
private abbrev pB_g5_1_20 := baseRank_78_37
private abbrev pT_g5_1_20 := tailRank_78_37
private theorem hpT_g5_1_20 : buildWUTables 78 37 = (pB_g5_1_20, pT_g5_1_20) := rank_eq_78_37
private abbrev pB_g5_1_26 := baseRank_91_46
private abbrev pT_g5_1_26 := tailRank_91_46
private theorem hpT_g5_1_26 : buildWUTables 91 46 = (pB_g5_1_26, pT_g5_1_26) := rank_eq_91_46
private abbrev pB_g5_1_31 := baseRank_115_57
private abbrev pT_g5_1_31 := tailRank_115_57
private theorem hpT_g5_1_31 : buildWUTables 115 57 = (pB_g5_1_31, pT_g5_1_31) := rank_eq_115_57
private abbrev pB_g5_1_33 := baseRank_113_56
private abbrev pT_g5_1_33 := tailRank_113_56
private theorem hpT_g5_1_33 : buildWUTables 113 56 = (pB_g5_1_33, pT_g5_1_33) := rank_eq_113_56
private abbrev pB_g5_1_34 := baseRank_96_47
private abbrev pT_g5_1_34 := tailRank_96_47
private theorem hpT_g5_1_34 : buildWUTables 96 47 = (pB_g5_1_34, pT_g5_1_34) := rank_eq_96_47
private abbrev pB_g5_1_36 := baseRank_95_46
private abbrev pT_g5_1_36 := tailRank_95_46
private theorem hpT_g5_1_36 : buildWUTables 95 46 = (pB_g5_1_36, pT_g5_1_36) := rank_eq_95_46
private abbrev pB_g5_1_39 := baseRank_58_27
private abbrev pT_g5_1_39 := tailRank_58_27
private theorem hpT_g5_1_39 : buildWUTables 58 27 = (pB_g5_1_39, pT_g5_1_39) := rank_eq_58_27
private abbrev pB_g5_1_40 := baseRank_69_33
private abbrev pT_g5_1_40 := tailRank_69_33
private theorem hpT_g5_1_40 : buildWUTables 69 33 = (pB_g5_1_40, pT_g5_1_40) := rank_eq_69_33
private abbrev pB_g5_1_47 := baseRank_107_53
private abbrev pT_g5_1_47 := tailRank_107_53
private theorem hpT_g5_1_47 : buildWUTables 107 53 = (pB_g5_1_47, pT_g5_1_47) := rank_eq_107_53
private abbrev pB_g5_1_48 := baseRank_117_54
private abbrev pT_g5_1_48 := tailRank_117_54
private theorem hpT_g5_1_48 : buildWUTables 117 54 = (pB_g5_1_48, pT_g5_1_48) := rank_eq_117_54
private abbrev pB_g5_1_51 := baseRank_88_42
private abbrev pT_g5_1_51 := tailRank_88_42
private theorem hpT_g5_1_51 : buildWUTables 88 42 = (pB_g5_1_51, pT_g5_1_51) := rank_eq_88_42
private abbrev pB_g5_1_52 := baseRank_111_57
private abbrev pT_g5_1_52 := tailRank_111_57
private theorem hpT_g5_1_52 : buildWUTables 111 57 = (pB_g5_1_52, pT_g5_1_52) := rank_eq_111_57
private abbrev pB_g5_1_53 := baseRank_113_56
private abbrev pT_g5_1_53 := tailRank_113_56
private theorem hpT_g5_1_53 : buildWUTables 113 56 = (pB_g5_1_53, pT_g5_1_53) := rank_eq_113_56
private abbrev pB_g5_1_54 := baseRank_86_42
private abbrev pT_g5_1_54 := tailRank_86_42
private theorem hpT_g5_1_54 : buildWUTables 86 42 = (pB_g5_1_54, pT_g5_1_54) := rank_eq_86_42
private abbrev pB_g5_1_55 := baseRank_66_30
private abbrev pT_g5_1_55 := tailRank_66_30
private theorem hpT_g5_1_55 : buildWUTables 66 30 = (pB_g5_1_55, pT_g5_1_55) := rank_eq_66_30
private abbrev pB_g5_1_56 := baseRank_53_24
private abbrev pT_g5_1_56 := tailRank_53_24
private theorem hpT_g5_1_56 : buildWUTables 53 24 = (pB_g5_1_56, pT_g5_1_56) := rank_eq_53_24
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_1_0, pT_g5_1_0)
  | 1 => (pB_g5_1_1, pT_g5_1_1)
  | 2 => (pB_g5_1_2, pT_g5_1_2)
  | 4 => (pB_g5_1_4, pT_g5_1_4)
  | 5 => (pB_g5_1_5, pT_g5_1_5)
  | 6 => (pB_g5_1_6, pT_g5_1_6)
  | 7 => (pB_g5_1_7, pT_g5_1_7)
  | 10 => (pB_g5_1_10, pT_g5_1_10)
  | 12 => (pB_g5_1_12, pT_g5_1_12)
  | 13 => (pB_g5_1_13, pT_g5_1_13)
  | 14 => (pB_g5_1_14, pT_g5_1_14)
  | 18 => (pB_g5_1_18, pT_g5_1_18)
  | 19 => (pB_g5_1_19, pT_g5_1_19)
  | 20 => (pB_g5_1_20, pT_g5_1_20)
  | 26 => (pB_g5_1_26, pT_g5_1_26)
  | 31 => (pB_g5_1_31, pT_g5_1_31)
  | 33 => (pB_g5_1_33, pT_g5_1_33)
  | 34 => (pB_g5_1_34, pT_g5_1_34)
  | 36 => (pB_g5_1_36, pT_g5_1_36)
  | 39 => (pB_g5_1_39, pT_g5_1_39)
  | 40 => (pB_g5_1_40, pT_g5_1_40)
  | 47 => (pB_g5_1_47, pT_g5_1_47)
  | 48 => (pB_g5_1_48, pT_g5_1_48)
  | 51 => (pB_g5_1_51, pT_g5_1_51)
  | 52 => (pB_g5_1_52, pT_g5_1_52)
  | 53 => (pB_g5_1_53, pT_g5_1_53)
  | 54 => (pB_g5_1_54, pT_g5_1_54)
  | 55 => (pB_g5_1_55, pT_g5_1_55)
  | 56 => (pB_g5_1_56, pT_g5_1_56)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_14 : statsWU 270 74 35 = (336960, 51549720, 16198860, 9464380440) := groupStats_270_74_35
private def ivs_g5_1_4 : List AQInterval := [⟨14, 235, 7, 519079, 923852, 21212547437, 19928869648, 0⟩, ⟨14, 233, 6, 923853, 1098395, 44599978938, 43069515174, 0⟩, ⟨14, 240, 6, 1098396, 1316829, 22086093371, 20966541810, 0⟩, ⟨14, 247, 6, 1316830, 1516355, 0, 0, 0⟩, ⟨14, 235, 4, 1516356, 1866951, 157865629439, 157096153084, 0⟩, ⟨14, 219, 2, 1866952, 6000000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 14)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (336960, 51549720, 16198860, 9464380440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon false 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_14 : statsWU 269 74 35 = (335520, 51160920, 16128150, 9359404440) := groupStats_269_74_35
private def ivs_g5_1_5 : List AQInterval := [⟨14, 239, 7, 650150, 1010432, 0, 0, 0⟩, ⟨14, 236, 6, 1010433, 1187862, 28903797882, 26805694527, 0⟩, ⟨14, 243, 6, 1187863, 1391742, 14343674284, 13236252635, 0⟩, ⟨14, 250, 6, 1391743, 1572068, 0, 0, 0⟩, ⟨14, 245, 5, 1572069, 1771518, 44155963955, 43403688671, 0⟩, ⟨14, 207, 1, 1771519, 6000000, 354094532427, 353942001993, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 14)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (335520, 51160920, 16128150, 9359404440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon false 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_1 : statsWU 263 68 35 = (281750, 41714925, 12477150, 7446874225) := groupStats_263_68_35
private theorem hst_g5_1_6_2 : statsWU 253 65 33 = (248523, 35371798, 10518189, 6073652662) := groupStats_253_65_33
private theorem hst_g5_1_6_4 : statsWU 253 69 35 = (276570, 39624690, 12411630, 6816478200) := groupStats_253_69_35
private theorem hst_g5_1_6_5 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_42
private theorem hst_g5_1_6_7 : statsWU 211 63 30 = (190247, 22974565, 7765438, 3307678083) := groupStats_211_63_30
private theorem hst_g5_1_6_14 : statsWU 268 74 35 = (334080, 50773560, 16057440, 9255204600) := groupStats_268_74_35
private def ivs_g5_1_6 : List AQInterval := [⟨1, 234, 6, 781221, 1155046, 0, 0, 0⟩, ⟨14, 242, 6, 1155047, 1350700, 22109588470, 20992285472, 0⟩, ⟨2, 229, 5, 1350701, 1548501, 5869980941, 5210959917, 0⟩, ⟨4, 235, 5, 1548502, 1759393, 14383639795, 13626178992, 0⟩, ⟨7, 199, 4, 1759394, 2008260, 18247064370, 17814890293, 0⟩, ⟨5, 228, 2, 2008261, 6000000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 4) || ((i == 5) || ((i == 7) || ((i == 14))))))
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (281750, 41714925, 12477150, 7446874225)
  | 2 => (248523, 35371798, 10518189, 6073652662)
  | 4 => (276570, 39624690, 12411630, 6816478200)
  | 5 => (428925, 68249041, 23118907, 12940046287)
  | 7 => (190247, 22974565, 7765438, 3307678083)
  | 14 => (334080, 50773560, 16057440, 9255204600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon false 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_7.symm | inr hi => subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_6_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_6_7.symm | inr hi => subst hi; exact hst_g5_1_6_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_4 : statsWU 252 69 35 = (275310, 39305910, 12353880, 6735826860) := groupStats_252_69_35
private theorem hst_g5_1_7_5 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_42
private theorem hst_g5_1_7_6 : statsWU 262 72 37 = (310763, 46147621, 14554098, 8222584999) := groupStats_262_72_37
private theorem hst_g5_1_7_14 : statsWU 267 74 35 = (332640, 50387640, 15986730, 9151778040) := groupStats_267_74_35
private theorem hst_g5_1_7_18 : statsWU 184 61 29 = (152955, 16322460, 6024570, 2058700050) := groupStats_184_61_29
private theorem hst_g5_1_7_39 : statsWU 210 58 27 = (163072, 19419680, 6130684, 2774985248) := groupStats_210_58_27
private def ivs_g5_1_7 : List AQInterval := [⟨6, 237, 6, 912292, 1245661, 14433878282, 13396386097, 0⟩, ⟨14, 244, 6, 1245662, 1417057, 0, 0, 0⟩, ⟨4, 230, 5, 1417058, 1594741, 15874629855, 15280794835, 0⟩, ⟨4, 236, 5, 1594742, 1792356, 6220504668, 5575417671, 0⟩, ⟨39, 200, 4, 1792357, 2015846, 5708180849, 5337552630, 0⟩, ⟨18, 174, 3, 2015847, 2385123, 43872701830, 43611947801, 0⟩, ⟨5, 229, 2, 2385124, 6000000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 18) || ((i == 39))))))
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (275310, 39305910, 12353880, 6735826860)
  | 5 => (427119, 67746973, 23019276, 12800471383)
  | 6 => (310763, 46147621, 14554098, 8222584999)
  | 14 => (332640, 50387640, 15986730, 9151778040)
  | 18 => (152955, 16322460, 6024570, 2058700050)
  | 39 => (163072, 19419680, 6130684, 2774985248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon false 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_18.symm | inr hi => subst hi; exact hpT_g5_1_39.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_7_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_7_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_7_18.symm | inr hi => subst hi; exact hst_g5_1_7_39.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_4 : statsWU 251 69 35 = (274050, 38988390, 12296130, 6655811820) := groupStats_251_69_35
private theorem hst_g5_1_8_5 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_42
private theorem hst_g5_1_8_6 : statsWU 261 72 37 = (309394, 45788943, 14488608, 8128611363) := groupStats_261_72_37
private theorem hst_g5_1_8_7 : statsWU 209 63 30 = (188139, 22530831, 7677336, 3214271549) := groupStats_209_63_30
private theorem hst_g5_1_8_14 : statsWU 266 74 35 = (331200, 50003160, 15916020, 9049121880) := groupStats_266_74_35
private theorem hst_g5_1_8_18 : statsWU 183 61 29 = (151965, 16140300, 5984515, 2025182610) := groupStats_183_61_29
private theorem hst_g5_1_8_40 : statsWU 247 69 33 = (268583, 37670810, 12035881, 6331983234) := groupStats_247_69_33
private def ivs_g5_1_8 : List AQInterval := [⟨6, 240, 6, 1043363, 1310819, 0, 0, 0⟩, ⟨14, 247, 6, 1310820, 1481568, 0, 0, 0⟩, ⟨4, 232, 5, 1481569, 1648211, 14004039032, 13231196285, 0⟩, ⟨40, 234, 5, 1648212, 1829806, 3476675303, 2719644509, 0⟩, ⟨18, 182, 4, 1829807, 2034212, 0, 0, 0⟩, ⟨7, 206, 4, 2034213, 2306615, 1328833742, 896974468, 0⟩, ⟨5, 219, 1, 2306616, 6000000, 468110626727, 467654383183, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 18) || ((i == 40)))))))
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (274050, 38988390, 12296130, 6655811820)
  | 5 => (425313, 67246711, 22919645, 12661898809)
  | 6 => (309394, 45788943, 14488608, 8128611363)
  | 7 => (188139, 22530831, 7677336, 3214271549)
  | 14 => (331200, 50003160, 15916020, 9049121880)
  | 18 => (151965, 16140300, 5984515, 2025182610)
  | 40 => (268583, 37670810, 12035881, 6331983234)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon false 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_18.symm | inr hi => subst hi; exact hpT_g5_1_40.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_8_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_8_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_8_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_8_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_8_18.symm | inr hi => subst hi; exact hst_g5_1_8_40.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_0 : statsWU 182 66 31 = (172800, 18464736, 7339872, 2313673440) := groupStats_182_66_31
private theorem hst_g5_1_9_2 : statsWU 250 65 33 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_33
private theorem hst_g5_1_9_4 : statsWU 250 69 35 = (272790, 38672130, 12238380, 6576430560) := groupStats_250_69_35
private theorem hst_g5_1_9_5 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) := groupStats_275_83_42
private theorem hst_g5_1_9_6 : statsWU 260 72 37 = (308025, 45431634, 14423118, 8035353714) := groupStats_260_72_37
private theorem hst_g5_1_9_13 : statsWU 208 75 35 = (253134, 30889236, 12223890, 4420988754) := groupStats_208_75_35
private theorem hst_g5_1_9_14 : statsWU 265 74 35 = (329760, 49620120, 15845310, 8947233240) := groupStats_265_74_35
private def ivs_g5_1_9 : List AQInterval := [⟨14, 246, 6, 1174434, 1434817, 6694996814, 4962810431, 0⟩, ⟨2, 230, 5, 1434818, 1546860, 0, 0, 0⟩, ⟨4, 233, 5, 1546861, 1678956, 0, 0, 0⟩, ⟨6, 244, 5, 1678957, 1818307, 4856948319, 3991853277, 0⟩, ⟨6, 249, 5, 1818308, 1993121, 0, 0, 0⟩, ⟨0, 186, 4, 1993122, 2228182, 0, 0, 0⟩, ⟨13, 211, 4, 2228183, 2574297, 23253689763, 22386404142, 0⟩, ⟨5, 233, 2, 2574298, 6000000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 14)))))))
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (172800, 18464736, 7339872, 2313673440)
  | 2 => (245157, 34523566, 10372890, 5859895954)
  | 4 => (272790, 38672130, 12238380, 6576430560)
  | 5 => (423507, 66748255, 22820014, 12524324953)
  | 6 => (308025, 45431634, 14423118, 8035353714)
  | 13 => (253134, 30889236, 12223890, 4420988754)
  | 14 => (329760, 49620120, 15845310, 8947233240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon false 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_13.symm | inr hi => subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_9_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_9_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_9_13.symm | inr hi => subst hi; exact hst_g5_1_9_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_4 : statsWU 249 69 35 = (271530, 38357130, 12180630, 6497680560) := groupStats_249_69_35
private theorem hst_g5_1_10_5 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_42
private theorem hst_g5_1_10_6 : statsWU 259 72 37 = (306656, 45075694, 14357628, 7942809314) := groupStats_259_72_37
private theorem hst_g5_1_10_13 : statsWU 207 75 35 = (251658, 30582228, 12150480, 4357131090) := groupStats_207_75_35
private theorem hst_g5_1_10_14 : statsWU 264 74 35 = (328320, 49238520, 15774600, 8846109240) := groupStats_264_74_35
private theorem hst_g5_1_10_19 : statsWU 257 79 37 = (357029, 52705487, 18262686, 9249746383) := groupStats_257_79_37
private theorem hst_g5_1_10_20 : statsWU 213 78 37 = (279300, 34978601, 14034027, 5130524077) := groupStats_213_78_37
private def ivs_g5_1_10 : List AQInterval := [⟨14, 250, 6, 1305505, 1491511, 0, 0, 0⟩, ⟨5, 259, 6, 1491512, 1591113, 15248389095, 13724418558, 0⟩, ⟨4, 234, 5, 1591114, 1698056, 0, 0, 0⟩, ⟨6, 245, 5, 1698057, 1827838, 18589981196, 17722511983, 0⟩, ⟨6, 249, 5, 1827839, 1979900, 0, 0, 0⟩, ⟨19, 252, 5, 1979901, 2184708, 22380199452, 21361763224, 0⟩, ⟨13, 209, 4, 2184709, 2475761, 22838147985, 22071174391, 0⟩, ⟨20, 205, 3, 2475762, 2981884, 101278358391, 100814449387, 0⟩, ⟨5, 234, 2, 2981885, 6000000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 20)))))))
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (271530, 38357130, 12180630, 6497680560)
  | 5 => (421701, 66251605, 22720383, 12387746203)
  | 6 => (306656, 45075694, 14357628, 7942809314)
  | 13 => (251658, 30582228, 12150480, 4357131090)
  | 14 => (328320, 49238520, 15774600, 8846109240)
  | 19 => (357029, 52705487, 18262686, 9249746383)
  | 20 => (279300, 34978601, 14034027, 5130524077)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon false 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_19.symm | inr hi => subst hi; exact hpT_g5_1_20.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_10_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_10_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_10_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_10_19.symm | inr hi => subst hi; exact hst_g5_1_10_20.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_0 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) := groupStats_180_66_31
private theorem hst_g5_1_11_4 : statsWU 248 69 35 = (270270, 38043390, 12122880, 6419559300) := groupStats_248_69_35
private theorem hst_g5_1_11_5 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_42
private theorem hst_g5_1_11_13 : statsWU 206 75 35 = (250182, 30276696, 12077070, 4293885966) := groupStats_206_75_35
private theorem hst_g5_1_11_19 : statsWU 256 79 37 = (355395, 52285549, 18177053, 9141822317) := groupStats_256_79_37
private theorem hst_g5_1_11_51 : statsWU 289 88 42 = (497166, 82436590, 28374668, 16260012088) := groupStats_289_88_42
private def ivs_g5_1_11 : List AQInterval := [⟨51, 279, 7, 1436576, 1466807, 0, 0, 0⟩, ⟨5, 260, 6, 1466808, 1605519, 16193181325, 14316461642, 0⟩, ⟨5, 263, 6, 1605520, 1660260, 19391524876, 17425846404, 0⟩, ⟨4, 236, 5, 1660261, 1745447, 0, 0, 0⟩, ⟨51, 279, 6, 1745448, 1831260, 39726163417, 35853174454, 0⟩, ⟨51, 282, 6, 1831261, 1943963, 12953688537, 11167055380, 0⟩, ⟨19, 250, 5, 1943964, 2074453, 36769383018, 33440342505, 0⟩, ⟨19, 255, 5, 2074454, 2269836, 22266709585, 21224349191, 0⟩, ⟨13, 211, 4, 2269837, 2584113, 6180839316, 5631528353, 0⟩, ⟨0, 185, 3, 2584114, 3099449, 14471301528, 14184364131, 0⟩, ⟨5, 236, 2, 3099450, 6000000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 51))))))
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170496, 18046560, 7239040, 2237773920)
  | 4 => (270270, 38043390, 12122880, 6419559300)
  | 5 => (419895, 65756761, 22620752, 12252158947)
  | 13 => (250182, 30276696, 12077070, 4293885966)
  | 19 => (355395, 52285549, 18177053, 9141822317)
  | 51 => (497166, 82436590, 28374668, 16260012088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon false 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_19.symm | inr hi => subst hi; exact hpT_g5_1_51.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_11_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_11_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_11_19.symm | inr hi => subst hi; exact hst_g5_1_11_51.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_5 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_42
private theorem hst_g5_1_12_10 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) := groupStats_288_87_42
private theorem hst_g5_1_12_12 : statsWU 263 113 56 = (685995, 108677036, 49742627, 19865947952) := groupStats_263_113_56
private theorem hst_g5_1_12_20 : statsWU 211 78 37 = (276108, 34300301, 13868765, 4986384529) := groupStats_211_78_37
private theorem hst_g5_1_12_26 : statsWU 247 91 46 = (437805, 63639551, 25708342, 10825215075) := groupStats_247_91_46
private theorem hst_g5_1_12_52 : statsWU 371 111 57 = (1010268, 214590712, 72893576, 54282439652) := groupStats_371_111_57
private theorem hst_g5_1_12_53 : statsWU 322 113 56 = (881049, 165827858, 64404186, 36667704458) := groupStats_322_113_56
private def ivs_g5_1_12 : List AQInterval := [⟨52, 361, 8, 1567647, 1846403, 6724964636, 2231415253, 0⟩, ⟨10, 283, 6, 1846404, 2012125, 2905085591, 1232230899, 0⟩, ⟨53, 326, 7, 2012126, 2192595, 2838315317, 0, 0⟩, ⟨26, 253, 5, 2192596, 2448813, 18470604153, 17271868091, 0⟩, ⟨20, 221, 4, 2448814, 2836586, 15268061852, 14071700079, 0⟩, ⟨12, 234, 2, 2836587, 4441705, 581007126548, 580408783288, 0⟩, ⟨5, 284, 3, 4441706, 6000000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 5) || ((i == 10) || ((i == 12) || ((i == 20) || ((i == 26) || ((i == 52) || ((i == 53)))))))
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418089, 65263723, 22521121, 12117559573)
  | 10 => (485599, 80161417, 27416499, 15751693221)
  | 12 => (685995, 108677036, 49742627, 19865947952)
  | 20 => (276108, 34300301, 13868765, 4986384529)
  | 26 => (437805, 63639551, 25708342, 10825215075)
  | 52 => (1010268, 214590712, 72893576, 54282439652)
  | 53 => (881049, 165827858, 64404186, 36667704458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon false 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_26.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_52.symm | inr hi => subst hi; exact hpT_g5_1_53.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_26.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_52.symm | inr hi => subst hi; exact hst_g5_1_12_53.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_5 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_42
private theorem hst_g5_1_13_12 : statsWU 262 113 56 = (682689, 107807558, 49494126, 19637275238) := groupStats_262_113_56
private theorem hst_g5_1_13_13 : statsWU 204 75 35 = (247230, 29670060, 11930250, 4169221530) := groupStats_204_75_35
private theorem hst_g5_1_13_31 : statsWU 370 115 57 = (1072797, 228334661, 80117575, 57690178819) := groupStats_370_115_57
private theorem hst_g5_1_13_33 : statsWU 347 113 56 = (963699, 193515608, 70616711, 45947398508) := groupStats_347_113_56
private theorem hst_g5_1_13_47 : statsWU 333 107 53 = (833085, 160258725, 57817980, 36496331685) := groupStats_333_107_53
private def ivs_g5_1_13 : List AQInterval := [⟨31, 366, 8, 1698718, 1944262, 32747313416, 27818591819, 0⟩, ⟨47, 332, 7, 1944263, 2098911, 14480147003, 10579603894, 0⟩, ⟨33, 348, 7, 2098912, 2282781, 0, 0, 0⟩, ⟨13, 211, 4, 2282782, 2554867, 11670119275, 10457302083, 0⟩, ⟨12, 277, 5, 2554868, 2986590, 34935732669, 32639534054, 0⟩, ⟨12, 237, 2, 2986591, 4641615, 583211522646, 582473360828, 0⟩, ⟨5, 286, 3, 4641616, 6000000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 5) || ((i == 12) || ((i == 13) || ((i == 31) || ((i == 33) || ((i == 47))))))
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (416283, 64772491, 22421490, 11983944469)
  | 12 => (682689, 107807558, 49494126, 19637275238)
  | 13 => (247230, 29670060, 11930250, 4169221530)
  | 31 => (1072797, 228334661, 80117575, 57690178819)
  | 33 => (963699, 193515608, 70616711, 45947398508)
  | 47 => (833085, 160258725, 57817980, 36496331685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon false 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_31.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_33.symm | inr hi => subst hi; exact hpT_g5_1_47.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_13_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_13_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_13_31.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_13_33.symm | inr hi => subst hi; exact hst_g5_1_13_47.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_0 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) := groupStats_177_66_31
private theorem hst_g5_1_14_5 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) := groupStats_270_83_42
private theorem hst_g5_1_14_20 : statsWU 209 78 37 = (272916, 33628385, 13703503, 4844945413) := groupStats_209_78_37
private theorem hst_g5_1_14_36 : statsWU 291 95 46 = (574575, 96785925, 35356878, 19278005275) := groupStats_291_95_46
private theorem hst_g5_1_14_51 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) := groupStats_286_88_42
private theorem hst_g5_1_14_54 : statsWU 260 86 42 = (421830, 63595065, 23485568, 11325964575) := groupStats_260_86_42
private def ivs_g5_1_14 : List AQInterval := [⟨51, 283, 6, 1829789, 1941390, 13650870066, 11839758929, 0⟩, ⟨51, 285, 6, 1941391, 1989209, 0, 0, 0⟩, ⟨36, 291, 6, 1989210, 2103364, 17272489090, 15259530887, 0⟩, ⟨36, 296, 6, 2103365, 2232327, 23180628098, 21057275544, 0⟩, ⟨54, 264, 5, 2232328, 2400421, 15720178371, 14483395388, 0⟩, ⟨20, 218, 4, 2400422, 2708625, 1446294203, 844282752, 0⟩, ⟨0, 187, 3, 2708626, 3211278, 4984578884, 4699342519, 0⟩, ⟨0, 158, 1, 3211279, 5678845, 152722987794, 152610953698, 0⟩, ⟨5, 288, 3, 5678846, 6000000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51) || ((i == 54))))))
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167040, 17427936, 7087792, 2127037920)
  | 5 => (414477, 64283065, 22321859, 11851310023)
  | 20 => (272916, 33628385, 13703503, 4844945413)
  | 36 => (574575, 96785925, 35356878, 19278005275)
  | 51 => (491103, 80690446, 28020305, 15757118574)
  | 54 => (421830, 63595065, 23485568, 11325964575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon false 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_51.symm | inr hi => subst hi; exact hpT_g5_1_54.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_51.symm | inr hi => subst hi; exact hst_g5_1_14_54.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_5 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) := groupStats_269_83_42
private theorem hst_g5_1_15_12 : statsWU 260 113 56 = (676077, 106078520, 48997124, 19185130148) := groupStats_260_113_56
private theorem hst_g5_1_15_34 : statsWU 244 96 47 = (472800, 68548600, 29215272, 11561621000) := groupStats_244_96_47
private theorem hst_g5_1_15_47 : statsWU 331 107 53 = (827145, 158283675, 57395250, 35839626075) := groupStats_331_107_53
private theorem hst_g5_1_15_48 : statsWU 340 117 54 = (994400, 197090080, 75102060, 45970316480) := groupStats_340_117_54
private def ivs_g5_1_15 : List AQInterval := [⟨47, 338, 7, 1960860, 2212076, 0, 0, 0⟩, ⟨48, 350, 7, 2212077, 2425186, 49980605666, 45980074737, 0⟩, ⟨34, 261, 5, 2425187, 2724992, 20739083483, 19518649275, 0⟩, ⟨12, 284, 5, 2724993, 3207532, 41534175432, 39959141271, 0⟩, ⟨12, 259, 3, 3207533, 4200374, 300185581728, 298930852883, 0⟩, ⟨5, 290, 3, 4200375, 6000000, 0, 0, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 5) || ((i == 12) || ((i == 34) || ((i == 47) || ((i == 48)))))
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (412671, 63795445, 22222228, 11719652623)
  | 12 => (676077, 106078520, 48997124, 19185130148)
  | 34 => (472800, 68548600, 29215272, 11561621000)
  | 47 => (827145, 158283675, 57395250, 35839626075)
  | 48 => (994400, 197090080, 75102060, 45970316480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon false 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_34.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_47.symm | inr hi => subst hi; exact hpT_g5_1_48.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_15_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_15_34.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_15_47.symm | inr hi => subst hi; exact hst_g5_1_15_48.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_0 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) := groupStats_175_66_31
private theorem hst_g5_1_16_5 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_42
private theorem hst_g5_1_16_13 : statsWU 201 75 35 = (242802, 28771176, 11710020, 3986745126) := groupStats_201_75_35
private theorem hst_g5_1_16_20 : statsWU 207 78 37 = (269724, 32962853, 13538241, 4706181193) := groupStats_207_78_37
private theorem hst_g5_1_16_36 : statsWU 289 95 46 = (569875, 95420575, 35060120, 18881369925) := groupStats_289_95_46
private theorem hst_g5_1_16_54 : statsWU 258 86 42 = (417960, 62590800, 23264376, 11065356840) := groupStats_258_86_42
private def ivs_g5_1_16 : List AQInterval := [⟨36, 298, 6, 2091931, 2267709, 8120456235, 6040783784, 0⟩, ⟨54, 265, 5, 2267710, 2408928, 22526320245, 21263013991, 0⟩, ⟨20, 218, 4, 2408929, 2655051, 17054595275, 16111720960, 0⟩, ⟨0, 185, 3, 2655052, 3047170, 11362381933, 11005384513, 0⟩, ⟨13, 212, 3, 3047171, 3643762, 31205888032, 30522215914, 0⟩, ⟨36, 264, 2, 3643763, 5042944, 452408432447, 451607279459, 0⟩, ⟨5, 292, 3, 5042945, 6000000, 0, 0, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54))))))
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164736, 17021280, 6986960, 2055262560)
  | 5 => (410865, 63309631, 22122597, 11588968657)
  | 13 => (242802, 28771176, 11710020, 3986745126)
  | 20 => (269724, 32962853, 13538241, 4706181193)
  | 36 => (569875, 95420575, 35060120, 18881369925)
  | 54 => (417960, 62590800, 23264376, 11065356840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon false 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_36.symm | inr hi => subst hi; exact hpT_g5_1_54.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_16_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_16_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_16_36.symm | inr hi => subst hi; exact hst_g5_1_16_54.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_0 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) := groupStats_174_66_31
private theorem hst_g5_1_17_20 : statsWU 206 78 37 = (268128, 32632481, 13455610, 4637794189) := groupStats_206_78_37
private theorem hst_g5_1_17_54 : statsWU 257 86 42 = (416025, 62091570, 23153780, 10936555500) := groupStats_257_86_42
private def ivs_g5_1_17 : List AQInterval := [⟨54, 263, 5, 2223002, 2315634, 29934237120, 28603322471, 0⟩, ⟨54, 267, 5, 2315635, 2471435, 16506445336, 9119802002, 0⟩, ⟨20, 220, 4, 2471436, 2733250, 14287038222, 12749786053, 0⟩, ⟨0, 187, 3, 2733251, 3159441, 9477333510, 9076761202, 0⟩, ⟨20, 219, 3, 3159442, 3797085, 44975020249, 44295286105, 0⟩, ⟨0, 155, 1, 3797086, 6000000, 91136056985, 91087891013, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 0) || ((i == 20) || ((i == 54)))
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (163584, 16819680, 6936544, 2019982560)
  | 20 => (268128, 32632481, 13455610, 4637794189)
  | 54 => (416025, 62091570, 23153780, 10936555500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon false 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_20.symm | inr hi => subst hi; exact hpT_g5_1_54.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_17_20.symm | inr hi => subst hi; exact hst_g5_1_17_54.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_0 : statsWU 173 66 31 = (162432, 16619232, 6886128, 1985104608) := groupStats_173_66_31
private theorem hst_g5_1_18_5 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_42
private theorem hst_g5_1_18_20 : statsWU 205 78 37 = (266532, 32303705, 13372979, 4570066333) := groupStats_205_78_37
private theorem hst_g5_1_18_54 : statsWU 256 86 42 = (414090, 61594275, 23043184, 10808750685) := groupStats_256_86_42
private def ivs_g5_1_18 : List AQInterval := [⟨54, 270, 5, 2354073, 2576411, 2981713421, 1752230287, 0⟩, ⟨20, 224, 4, 2576412, 2894928, 9577363536, 8973105620, 0⟩, ⟨0, 191, 3, 2894929, 3383892, 4186615187, 3906155340, 0⟩, ⟨20, 224, 3, 3383893, 4123883, 21236840675, 20638320224, 0⟩, ⟨5, 248, 2, 4123884, 6000000, 0, 0, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 54))))
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162432, 16619232, 6886128, 1985104608)
  | 5 => (407253, 62343421, 21923335, 11330506579)
  | 20 => (266532, 32303705, 13372979, 4570066333)
  | 54 => (414090, 61594275, 23043184, 10808750685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon false 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_20.symm | inr hi => subst hi; exact hpT_g5_1_54.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_18_20.symm | inr hi => subst hi; exact hst_g5_1_18_54.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_0 : statsWU 172 66 31 = (161280, 16419936, 6835712, 1950626400) := groupStats_172_66_31
private theorem hst_g5_1_19_5 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_42
private theorem hst_g5_1_19_13 : statsWU 198 75 35 = (238374, 27885576, 11489790, 3809622174) := groupStats_198_75_35
private theorem hst_g5_1_19_20 : statsWU 204 78 37 = (264936, 31976525, 13290348, 4502994433) := groupStats_204_78_37
private def ivs_g5_1_19 : List AQInterval := [⟨20, 221, 4, 2485144, 2724903, 17183662544, 15031287088, 0⟩, ⟨0, 186, 3, 2724904, 3056274, 12848832584, 12458897032, 0⟩, ⟨13, 211, 3, 3056275, 3567348, 26515720042, 26034912581, 0⟩, ⟨0, 180, 2, 3567349, 4392005, 41399910386, 41149070890, 0⟩, ⟨5, 248, 2, 4392006, 6000000, 0, 0, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20))))
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161280, 16419936, 6835712, 1950626400)
  | 5 => (405447, 61863025, 21823704, 11202721243)
  | 13 => (238374, 27885576, 11489790, 3809622174)
  | 20 => (264936, 31976525, 13290348, 4502994433)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon false 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_13.symm | inr hi => subst hi; exact hpT_g5_1_20.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_19_13.symm | inr hi => subst hi; exact hst_g5_1_19_20.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_0 : statsWU 171 66 31 = (160128, 16221792, 6785296, 1916545632) := groupStats_171_66_31
private theorem hst_g5_1_20_20 : statsWU 203 78 37 = (263340, 31650941, 13207717, 4436575297) := groupStats_203_78_37
private def ivs_g5_1_20 : List AQInterval := [⟨20, 227, 4, 2616215, 2986451, 0, 0, 0⟩, ⟨0, 193, 3, 2986452, 3477484, 0, 0, 0⟩, ⟨20, 225, 3, 3477485, 4213828, 0, 0, 0⟩, ⟨0, 158, 1, 4213829, 6000000, 86304034937, 86223837238, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 0) || ((i == 20))
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160128, 16221792, 6785296, 1916545632)
  | 20 => (263340, 31650941, 13207717, 4436575297)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon false 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_20.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_20_0.symm | inr hi => subst hi; exact hst_g5_1_20_20.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_0 : statsWU 170 66 31 = (158976, 16024800, 6734880, 1882860000) := groupStats_170_66_31
private def ivs_g5_1_21 : List AQInterval := [⟨0, 187, 3, 2747286, 3052786, 17879566960, 17465788372, 0⟩, ⟨0, 195, 3, 3052787, 3557531, 279518617, 0, 0⟩, ⟨0, 179, 2, 3557532, 4243531, 45002521725, 44609412855, 0⟩, ⟨0, 160, 1, 4243532, 6000000, 104822787855, 104721136238, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158976, 16024800, 6734880, 1882860000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon false 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_0 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) := groupStats_169_66_31
private def ivs_g5_1_22 : List AQInterval := [⟨0, 192, 3, 2878357, 3352692, 7719261460, 7433854352, 0⟩, ⟨0, 200, 3, 3352693, 3729157, 0, 0, 0⟩, ⟨0, 183, 2, 3729158, 4623423, 38052070135, 37705819880, 0⟩, ⟨0, 158, 1, 4623424, 6000000, 56536078740, 56487688006, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157824, 15828960, 6684464, 1849567200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon false 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_0 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) := groupStats_168_66_31
private def ivs_g5_1_23 : List AQInterval := [⟨0, 196, 3, 3009428, 3563137, 0, 0, 0⟩, ⟨0, 178, 2, 3563138, 4113187, 45415778558, 45024370239, 0⟩, ⟨0, 189, 2, 4113188, 5254350, 10329538048, 10135262498, 0⟩, ⟨0, 200, 2, 5254351, 6000000, 0, 0, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156672, 15634272, 6634048, 1816664928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon false 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_0 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) := groupStats_167_66_31
private def ivs_g5_1_24 : List AQInterval := [⟨0, 199, 3, 3140499, 3639090, 0, 0, 0⟩, ⟨0, 180, 2, 3639091, 4326955, 40699223759, 40404487588, 0⟩, ⟨0, 193, 2, 4326956, 5527089, 9448310872, 9219716822, 0⟩, ⟨0, 200, 2, 5527090, 6000000, 0, 0, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155520, 15440736, 6583632, 1784150880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon false 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_0 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) := groupStats_166_66_31
private def ivs_g5_1_25 : List AQInterval := [⟨0, 200, 3, 3271570, 3594312, 0, 0, 0⟩, ⟨0, 178, 2, 3594313, 4059692, 47496503291, 47070655580, 0⟩, ⟨0, 188, 2, 4059693, 5122837, 16428366522, 16207648484, 0⟩, ⟨0, 200, 2, 5122838, 6000000, 0, 0, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154368, 15248352, 6533216, 1752022752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon false 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_5 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) := groupStats_258_83_42
private theorem hst_g5_1_26_36 : statsWU 279 95 46 = (546375, 88734825, 33576330, 16979080175) := groupStats_279_95_46
private theorem hst_g5_1_26_55 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) := groupStats_184_66_30
private theorem hst_g5_1_26_56 : statsWU 154 53 24 = (96375, 8650250, 3281150, 915111500) := groupStats_154_53_24
private def ivs_g5_1_26 : List AQInterval := [⟨55, 215, 3, 3402641, 3795172, 0, 0, 0⟩, ⟨36, 311, 4, 3795173, 4218359, 7938096034, 6082287431, 0⟩, ⟨56, 180, 2, 4218360, 4654349, 0, 0, 0⟩, ⟨55, 208, 2, 4654350, 5477087, 20896145194, 20602638626, 0⟩, ⟨5, 263, 2, 5477088, 6000000, 48410396700, 47971732002, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55) || ((i == 56))))
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (392805, 58550821, 21126287, 10334873227)
  | 36 => (546375, 88734825, 33576330, 16979080175)
  | 55 => (174344, 18805065, 7392074, 2380845105)
  | 56 => (96375, 8650250, 3281150, 915111500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon false 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_55.symm | inr hi => subst hi; exact hpT_g5_1_56.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_26_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_26_55.symm | inr hi => subst hi; exact hst_g5_1_26_56.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_36 : statsWU 278 95 46 = (544025, 88079175, 33427951, 16796153825) := groupStats_278_95_46
private def ivs_g5_1_27 : List AQInterval := [⟨36, 304, 4, 3533712, 3860909, 60970436853, 59325471184, 0⟩, ⟨36, 313, 4, 3860910, 4296260, 2889296337, 1568483172, 0⟩, ⟨36, 324, 4, 4296261, 4672921, 0, 0, 0⟩, ⟨36, 303, 3, 4672922, 5244725, 112875557221, 110843857164, 0⟩, ⟨36, 314, 3, 5244726, 6000000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 36)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (544025, 88079175, 33427951, 16796153825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon false 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_36.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_36.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_36 : statsWU 277 95 46 = (541675, 87425875, 33279572, 16614536425) := groupStats_277_95_46
private def ivs_g5_1_28 : List AQInterval := [⟨36, 309, 4, 3664783, 4093315, 38542471955, 36381722093, 0⟩, ⟨36, 319, 4, 4093316, 4509679, 0, 0, 0⟩, ⟨36, 297, 3, 4509680, 4801940, 135997116068, 133546691906, 0⟩, ⟨36, 306, 3, 4801941, 5446614, 91831577806, 90050168182, 0⟩, ⟨36, 314, 3, 5446615, 6000000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 36)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (541675, 87425875, 33279572, 16614536425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon false 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_36.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_36.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_0 : statsWU 162 66 31 = (149760, 14490336, 6331552, 1627323360) := groupStats_162_66_31
private def ivs_g5_1_29 : List AQInterval := [⟨0, 183, 2, 3795854, 4503396, 40842240708, 40431586888, 0⟩, ⟨0, 195, 2, 4503397, 5680382, 0, 0, 0⟩, ⟨0, 201, 2, 5680383, 6000000, 0, 0, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149760, 14490336, 6331552, 1627323360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon false 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_0 : statsWU 161 66 31 = (148608, 14303712, 6281136, 1597090272) := groupStats_161_66_31
private def ivs_g5_1_30 : List AQInterval := [⟨0, 186, 2, 3926925, 4817229, 29891843851, 29529804269, 0⟩, ⟨0, 200, 2, 4817230, 5972358, 0, 0, 0⟩, ⟨0, 201, 2, 5972359, 6000000, 0, 0, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148608, 14303712, 6281136, 1597090272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon false 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_0 : statsWU 160 66 31 = (147456, 14118240, 6230720, 1567229280) := groupStats_160_66_31
private def ivs_g5_1_31 : List AQInterval := [⟨0, 189, 2, 4057996, 5081592, 22643204943, 22356430618, 0⟩, ⟨0, 201, 2, 5081593, 6000000, 0, 0, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147456, 14118240, 6230720, 1567229280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon false 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_0 : statsWU 159 66 31 = (146304, 13933920, 6180304, 1537738080) := groupStats_159_66_31
private def ivs_g5_1_32 : List AQInterval := [⟨0, 192, 2, 4189067, 5307589, 18042273352, 17768634702, 0⟩, ⟨0, 201, 2, 5307590, 6000000, 0, 0, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146304, 13933920, 6180304, 1537738080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon false 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_33_0 : statsWU 158 66 31 = (145152, 13750752, 6129888, 1508614368) := groupStats_158_66_31
private def ivs_g5_1_33 : List AQInterval := [⟨0, 195, 2, 4320138, 5510599, 14636796291, 14406614875, 0⟩, ⟨0, 202, 2, 5510600, 6000000, 0, 0, 0⟩]
private def mask_g5_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145152, 13750752, 6129888, 1508614368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_33 : checkProfileCanon false 33 5 1 ivs_g5_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_33) (mask := mask_g5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_34_0 : statsWU 157 66 31 = (144000, 13568736, 6079472, 1479855840) := groupStats_157_66_31
private def ivs_g5_1_34 : List AQInterval := [⟨0, 197, 2, 4451209, 5701887, 5373890985, 5178688879, 0⟩, ⟨0, 202, 2, 5701888, 6000000, 0, 0, 0⟩]
private def mask_g5_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144000, 13568736, 6079472, 1479855840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_34 : checkProfileCanon false 34 5 1 ivs_g5_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_34) (mask := mask_g5_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_35_0 : statsWU 156 66 31 = (142848, 13387872, 6029056, 1451460192) := groupStats_156_66_31
private def ivs_g5_1_35 : List AQInterval := [⟨0, 200, 2, 4582280, 5865262, 4179688826, 3946018016, 0⟩, ⟨0, 202, 2, 5865263, 6000000, 0, 0, 0⟩]
private def mask_g5_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142848, 13387872, 6029056, 1451460192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_35 : checkProfileCanon false 35 5 1 ivs_g5_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_35) (mask := mask_g5_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_36_0 : statsWU 155 66 31 = (141696, 13208160, 5978640, 1423425120) := groupStats_155_66_31
private def ivs_g5_1_36 : List AQInterval := [⟨0, 202, 2, 4713351, 5989857, 0, 0, 0⟩, ⟨0, 203, 2, 5989858, 6000000, 0, 0, 0⟩]
private def mask_g5_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141696, 13208160, 5978640, 1423425120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_36 : checkProfileCanon false 36 5 1 ivs_g5_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_36) (mask := mask_g5_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_37_0 : statsWU 154 66 31 = (140544, 13029600, 5928224, 1395748320) := groupStats_154_66_31
private def ivs_g5_1_37 : List AQInterval := [⟨0, 203, 2, 4844422, 6000000, 0, 0, 0⟩]
private def mask_g5_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140544, 13029600, 5928224, 1395748320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_37 : checkProfileCanon false 37 5 1 ivs_g5_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_37) (mask := mask_g5_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_38_0 : statsWU 153 66 31 = (139392, 12852192, 5877808, 1368427488) := groupStats_153_66_31
private def ivs_g5_1_38 : List AQInterval := [⟨0, 204, 2, 4975493, 6000000, 0, 0, 0⟩]
private def mask_g5_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139392, 12852192, 5877808, 1368427488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_38 : checkProfileCanon false 38 5 1 ivs_g5_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_38) (mask := mask_g5_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_39_0 : statsWU 152 66 31 = (138240, 12675936, 5827392, 1341460320) := groupStats_152_66_31
private def ivs_g5_1_39 : List AQInterval := [⟨0, 204, 2, 5106564, 6000000, 0, 0, 0⟩]
private def mask_g5_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138240, 12675936, 5827392, 1341460320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_39 : checkProfileCanon false 39 5 1 ivs_g5_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_39) (mask := mask_g5_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_40_0 : statsWU 151 66 31 = (137088, 12500832, 5776976, 1314844512) := groupStats_151_66_31
private def ivs_g5_1_40 : List AQInterval := [⟨0, 206, 2, 5237635, 6000000, 0, 0, 0⟩]
private def mask_g5_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137088, 12500832, 5776976, 1314844512)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_40 : checkProfileCanon false 40 5 1 ivs_g5_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_40) (mask := mask_g5_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_41_0 : statsWU 150 66 31 = (135936, 12326880, 5726560, 1288577760) := groupStats_150_66_31
private def ivs_g5_1_41 : List AQInterval := [⟨0, 206, 2, 5368706, 5952276, 0, 0, 0⟩, ⟨0, 164, 1, 5952277, 6000000, 39083125546, 38936502737, 0⟩]
private def mask_g5_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135936, 12326880, 5726560, 1288577760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_41 : checkProfileCanon false 41 5 1 ivs_g5_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_41) (mask := mask_g5_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_41_0.symm)
    (by decide +kernel)

theorem groupLo_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | 29 => exact ⟨ivs_g5_1_29, hpr_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, hpr_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, hpr_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, hpr_g5_1_32⟩
  | 33 => exact ⟨ivs_g5_1_33, hpr_g5_1_33⟩
  | 34 => exact ⟨ivs_g5_1_34, hpr_g5_1_34⟩
  | 35 => exact ⟨ivs_g5_1_35, hpr_g5_1_35⟩
  | 36 => exact ⟨ivs_g5_1_36, hpr_g5_1_36⟩
  | 37 => exact ⟨ivs_g5_1_37, hpr_g5_1_37⟩
  | 38 => exact ⟨ivs_g5_1_38, hpr_g5_1_38⟩
  | 39 => exact ⟨ivs_g5_1_39, hpr_g5_1_39⟩
  | 40 => exact ⟨ivs_g5_1_40, hpr_g5_1_40⟩
  | 41 => exact ⟨ivs_g5_1_41, hpr_g5_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
