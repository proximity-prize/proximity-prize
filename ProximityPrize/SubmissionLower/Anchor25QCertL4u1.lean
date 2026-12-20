import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g4_1_0 := baseRank_67_31
private abbrev pT_g4_1_0 := tailRank_67_31
private theorem hpT_g4_1_0 : buildWUTables 67 31 = (pB_g4_1_0, pT_g4_1_0) := rank_eq_67_31
private abbrev pB_g4_1_1 := baseRank_69_35
private abbrev pT_g4_1_1 := tailRank_69_35
private theorem hpT_g4_1_1 : buildWUTables 69 35 = (pB_g4_1_1, pT_g4_1_1) := rank_eq_69_35
private abbrev pB_g4_1_2 := baseRank_66_33
private abbrev pT_g4_1_2 := tailRank_66_33
private theorem hpT_g4_1_2 : buildWUTables 66 33 = (pB_g4_1_2, pT_g4_1_2) := rank_eq_66_33
private abbrev pB_g4_1_3 := baseRank_51_24
private abbrev pT_g4_1_3 := tailRank_51_24
private theorem hpT_g4_1_3 : buildWUTables 51 24 = (pB_g4_1_3, pT_g4_1_3) := rank_eq_51_24
private abbrev pB_g4_1_4 := baseRank_70_35
private abbrev pT_g4_1_4 := tailRank_70_35
private theorem hpT_g4_1_4 : buildWUTables 70 35 = (pB_g4_1_4, pT_g4_1_4) := rank_eq_70_35
private abbrev pB_g4_1_5 := baseRank_84_42
private abbrev pT_g4_1_5 := tailRank_84_42
private theorem hpT_g4_1_5 : buildWUTables 84 42 = (pB_g4_1_5, pT_g4_1_5) := rank_eq_84_42
private abbrev pB_g4_1_6 := baseRank_73_37
private abbrev pT_g4_1_6 := tailRank_73_37
private theorem hpT_g4_1_6 : buildWUTables 73 37 = (pB_g4_1_6, pT_g4_1_6) := rank_eq_73_37
private abbrev pB_g4_1_7 := baseRank_64_30
private abbrev pT_g4_1_7 := tailRank_64_30
private theorem hpT_g4_1_7 : buildWUTables 64 30 = (pB_g4_1_7, pT_g4_1_7) := rank_eq_64_30
private abbrev pB_g4_1_10 := baseRank_88_42
private abbrev pT_g4_1_10 := tailRank_88_42
private theorem hpT_g4_1_10 : buildWUTables 88 42 = (pB_g4_1_10, pT_g4_1_10) := rank_eq_88_42
private abbrev pB_g4_1_11 := baseRank_114_56
private abbrev pT_g4_1_11 := tailRank_114_56
private theorem hpT_g4_1_11 : buildWUTables 114 56 = (pB_g4_1_11, pT_g4_1_11) := rank_eq_114_56
private abbrev pB_g4_1_12 := baseRank_114_56
private abbrev pT_g4_1_12 := tailRank_114_56
private theorem hpT_g4_1_12 : buildWUTables 114 56 = (pB_g4_1_12, pT_g4_1_12) := rank_eq_114_56
private abbrev pB_g4_1_13 := baseRank_76_35
private abbrev pT_g4_1_13 := tailRank_76_35
private theorem hpT_g4_1_13 : buildWUTables 76 35 = (pB_g4_1_13, pT_g4_1_13) := rank_eq_76_35
private abbrev pB_g4_1_14 := baseRank_75_35
private abbrev pT_g4_1_14 := tailRank_75_35
private theorem hpT_g4_1_14 : buildWUTables 75 35 = (pB_g4_1_14, pT_g4_1_14) := rank_eq_75_35
private abbrev pB_g4_1_15 := baseRank_61_28
private abbrev pT_g4_1_15 := tailRank_61_28
private theorem hpT_g4_1_15 : buildWUTables 61 28 = (pB_g4_1_15, pT_g4_1_15) := rank_eq_61_28
private abbrev pB_g4_1_16 := baseRank_56_26
private abbrev pT_g4_1_16 := tailRank_56_26
private theorem hpT_g4_1_16 : buildWUTables 56 26 = (pB_g4_1_16, pT_g4_1_16) := rank_eq_56_26
private abbrev pB_g4_1_17 := baseRank_65_30
private abbrev pT_g4_1_17 := tailRank_65_30
private theorem hpT_g4_1_17 : buildWUTables 65 30 = (pB_g4_1_17, pT_g4_1_17) := rank_eq_65_30
private abbrev pB_g4_1_18 := baseRank_62_29
private abbrev pT_g4_1_18 := tailRank_62_29
private theorem hpT_g4_1_18 : buildWUTables 62 29 = (pB_g4_1_18, pT_g4_1_18) := rank_eq_62_29
private abbrev pB_g4_1_19 := baseRank_80_37
private abbrev pT_g4_1_19 := tailRank_80_37
private theorem hpT_g4_1_19 : buildWUTables 80 37 = (pB_g4_1_19, pT_g4_1_19) := rank_eq_80_37
private abbrev pB_g4_1_20 := baseRank_79_37
private abbrev pT_g4_1_20 := tailRank_79_37
private theorem hpT_g4_1_20 : buildWUTables 79 37 = (pB_g4_1_20, pT_g4_1_20) := rank_eq_79_37
private abbrev pB_g4_1_21 := baseRank_112_53
private abbrev pT_g4_1_21 := tailRank_112_53
private theorem hpT_g4_1_21 : buildWUTables 112 53 = (pB_g4_1_21, pT_g4_1_21) := rank_eq_112_53
private abbrev pB_g4_1_22 := baseRank_108_53
private abbrev pT_g4_1_22 := tailRank_108_53
private theorem hpT_g4_1_22 : buildWUTables 108 53 = (pB_g4_1_22, pT_g4_1_22) := rank_eq_108_53
private abbrev pB_g4_1_23 := baseRank_95_46
private abbrev pT_g4_1_23 := tailRank_95_46
private theorem hpT_g4_1_23 : buildWUTables 95 46 = (pB_g4_1_23, pT_g4_1_23) := rank_eq_95_46
private abbrev pB_g4_1_24 := baseRank_97_47
private abbrev pT_g4_1_24 := tailRank_97_47
private theorem hpT_g4_1_24 : buildWUTables 97 47 = (pB_g4_1_24, pT_g4_1_24) := rank_eq_97_47
private abbrev pB_g4_1_25 := baseRank_84_39
private abbrev pT_g4_1_25 := tailRank_84_39
private theorem hpT_g4_1_25 : buildWUTables 84 39 = (pB_g4_1_25, pT_g4_1_25) := rank_eq_84_39
private abbrev pB_g4_1_26 := baseRank_92_46
private abbrev pT_g4_1_26 := tailRank_92_46
private theorem hpT_g4_1_26 : buildWUTables 92 46 = (pB_g4_1_26, pT_g4_1_26) := rank_eq_92_46
private abbrev pB_g4_1_27 := baseRank_112_57
private abbrev pT_g4_1_27 := tailRank_112_57
private theorem hpT_g4_1_27 : buildWUTables 112 57 = (pB_g4_1_27, pT_g4_1_27) := rank_eq_112_57
private abbrev pB_g4_1_28 := baseRank_116_55
private abbrev pT_g4_1_28 := tailRank_116_55
private theorem hpT_g4_1_28 : buildWUTables 116 55 = (pB_g4_1_28, pT_g4_1_28) := rank_eq_116_55
private abbrev pB_g4_1_29 := baseRank_96_47
private abbrev pT_g4_1_29 := tailRank_96_47
private theorem hpT_g4_1_29 : buildWUTables 96 47 = (pB_g4_1_29, pT_g4_1_29) := rank_eq_96_47
private abbrev pB_g4_1_30 := baseRank_112_55
private abbrev pT_g4_1_30 := tailRank_112_55
private theorem hpT_g4_1_30 : buildWUTables 112 55 = (pB_g4_1_30, pT_g4_1_30) := rank_eq_112_55
private abbrev pB_g4_1_31 := baseRank_116_57
private abbrev pT_g4_1_31 := tailRank_116_57
private theorem hpT_g4_1_31 : buildWUTables 116 57 = (pB_g4_1_31, pT_g4_1_31) := rank_eq_116_57
private abbrev pB_g4_1_32 := baseRank_118_57
private abbrev pT_g4_1_32 := tailRank_118_57
private theorem hpT_g4_1_32 : buildWUTables 118 57 = (pB_g4_1_32, pT_g4_1_32) := rank_eq_118_57
private abbrev pB_g4_1_33 := baseRank_114_56
private abbrev pT_g4_1_33 := tailRank_114_56
private theorem hpT_g4_1_33 : buildWUTables 114 56 = (pB_g4_1_33, pT_g4_1_33) := rank_eq_114_56
private abbrev pB_g4_1_34 := baseRank_97_47
private abbrev pT_g4_1_34 := tailRank_97_47
private theorem hpT_g4_1_34 : buildWUTables 97 47 = (pB_g4_1_34, pT_g4_1_34) := rank_eq_97_47
private abbrev pB_g4_1_35 := baseRank_118_55
private abbrev pT_g4_1_35 := tailRank_118_55
private theorem hpT_g4_1_35 : buildWUTables 118 55 = (pB_g4_1_35, pT_g4_1_35) := rank_eq_118_55
private abbrev pB_g4_1_36 := baseRank_96_46
private abbrev pT_g4_1_36 := tailRank_96_46
private theorem hpT_g4_1_36 : buildWUTables 96 46 = (pB_g4_1_36, pT_g4_1_36) := rank_eq_96_46
private abbrev pB_g4_1_37 := baseRank_114_56
private abbrev pT_g4_1_37 := tailRank_114_56
private theorem hpT_g4_1_37 : buildWUTables 114 56 = (pB_g4_1_37, pT_g4_1_37) := rank_eq_114_56
private abbrev pB_g4_1_38 := baseRank_108_53
private abbrev pT_g4_1_38 := tailRank_108_53
private theorem hpT_g4_1_38 : buildWUTables 108 53 = (pB_g4_1_38, pT_g4_1_38) := rank_eq_108_53
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g4_1_0, pT_g4_1_0)
  | 1 => (pB_g4_1_1, pT_g4_1_1)
  | 2 => (pB_g4_1_2, pT_g4_1_2)
  | 3 => (pB_g4_1_3, pT_g4_1_3)
  | 4 => (pB_g4_1_4, pT_g4_1_4)
  | 5 => (pB_g4_1_5, pT_g4_1_5)
  | 6 => (pB_g4_1_6, pT_g4_1_6)
  | 7 => (pB_g4_1_7, pT_g4_1_7)
  | 10 => (pB_g4_1_10, pT_g4_1_10)
  | 11 => (pB_g4_1_11, pT_g4_1_11)
  | 12 => (pB_g4_1_12, pT_g4_1_12)
  | 13 => (pB_g4_1_13, pT_g4_1_13)
  | 14 => (pB_g4_1_14, pT_g4_1_14)
  | 15 => (pB_g4_1_15, pT_g4_1_15)
  | 16 => (pB_g4_1_16, pT_g4_1_16)
  | 17 => (pB_g4_1_17, pT_g4_1_17)
  | 18 => (pB_g4_1_18, pT_g4_1_18)
  | 19 => (pB_g4_1_19, pT_g4_1_19)
  | 20 => (pB_g4_1_20, pT_g4_1_20)
  | 21 => (pB_g4_1_21, pT_g4_1_21)
  | 22 => (pB_g4_1_22, pT_g4_1_22)
  | 23 => (pB_g4_1_23, pT_g4_1_23)
  | 24 => (pB_g4_1_24, pT_g4_1_24)
  | 25 => (pB_g4_1_25, pT_g4_1_25)
  | 26 => (pB_g4_1_26, pT_g4_1_26)
  | 27 => (pB_g4_1_27, pT_g4_1_27)
  | 28 => (pB_g4_1_28, pT_g4_1_28)
  | 29 => (pB_g4_1_29, pT_g4_1_29)
  | 30 => (pB_g4_1_30, pT_g4_1_30)
  | 31 => (pB_g4_1_31, pT_g4_1_31)
  | 32 => (pB_g4_1_32, pT_g4_1_32)
  | 33 => (pB_g4_1_33, pT_g4_1_33)
  | 34 => (pB_g4_1_34, pT_g4_1_34)
  | 35 => (pB_g4_1_35, pT_g4_1_35)
  | 36 => (pB_g4_1_36, pT_g4_1_36)
  | 37 => (pB_g4_1_37, pT_g4_1_37)
  | 38 => (pB_g4_1_38, pT_g4_1_38)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_1 : statsWU 266 69 35 = (292950, 43883490, 13162380, 7923995520) := groupStats_266_69_35
private theorem hst_g4_1_3_2 : statsWU 256 66 33 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_33
private theorem hst_g4_1_3_3 : statsWU 188 51 24 = (114450, 12176500, 3784700, 1557119550) := groupStats_188_51_24
private theorem hst_g4_1_3_4 : statsWU 256 70 35 = (287712, 41722236, 13100220, 7262893836) := groupStats_256_70_35
private theorem hst_g4_1_3_5 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_42
private theorem hst_g4_1_3_14 : statsWU 271 75 35 = (346122, 53206356, 16848720, 9807845586) := groupStats_271_75_35
private def ivs_g4_1_3 : List AQInterval := [⟨1, 227, 8, 390609, 720388, 16452020613, 15229931408, 0⟩, ⟨2, 220, 7, 720389, 887937, 11483031600, 11214069900, 0⟩, ⟨4, 226, 7, 887938, 1042628, 9556948544, 8580608508, 0⟩, ⟨3, 170, 5, 1042629, 1215488, 0, 0, 0⟩, ⟨14, 220, 3, 1215489, 1916125, 322886588106, 322290373985, 0⟩, ⟨5, 261, 3, 1916126, 6000000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 3) || ((i == 4) || ((i == 5) || ((i == 14))))))
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (292950, 43883490, 13162380, 7923995520)
  | 2 => (258944, 37306143, 11129118, 6482292831)
  | 3 => (114450, 12176500, 3784700, 1557119550)
  | 4 => (287712, 41722236, 13100220, 7262893836)
  | 5 => (443760, 71382494, 24208828, 13680636362)
  | 14 => (346122, 53206356, 16848720, 9807845586)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon false 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_14.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_3_5.symm | inr hi => subst hi; exact hst_g4_1_3_14.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_2 : statsWU 255 66 33 = (257788, 37010207, 11078441, 6406533215) := groupStats_255_66_33
private theorem hst_g4_1_4_4 : statsWU 255 70 35 = (286416, 41390460, 13039950, 7177959180) := groupStats_255_70_35
private theorem hst_g4_1_4_5 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) := groupStats_280_84_42
private theorem hst_g4_1_4_7 : statsWU 213 64 30 = (197470, 24091340, 8180900, 3502130450) := groupStats_213_64_30
private theorem hst_g4_1_4_15 : statsWU 219 61 28 = (186847, 23227202, 7381399, 3462028410) := groupStats_219_61_28
private theorem hst_g4_1_4_16 : statsWU 187 56 26 = (133920, 14337531, 4848822, 1830060045) := groupStats_187_56_26
private def ivs_g4_1_4 : List AQInterval := [⟨4, 224, 8, 521680, 808846, 2942473887, 1697602932, 0⟩, ⟨2, 224, 7, 808847, 962908, 12204003148, 11255605371, 0⟩, ⟨4, 229, 7, 962909, 1102464, 7811884455, 6728358813, 0⟩, ⟨15, 201, 6, 1102465, 1236828, 1093128235, 627460599, 0⟩, ⟨16, 175, 5, 1236829, 1393690, 1932737554, 1622483034, 0⟩, ⟨7, 182, 3, 1393691, 1932440, 143303354394, 142963199069, 0⟩, ⟨5, 221, 2, 1932441, 6000000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 7) || ((i == 15) || ((i == 16))))))
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (257788, 37010207, 11078441, 6406533215)
  | 4 => (286416, 41390460, 13039950, 7177959180)
  | 5 => (441911, 70862925, 24105585, 13534637473)
  | 7 => (197470, 24091340, 8180900, 3502130450)
  | 15 => (186847, 23227202, 7381399, 3462028410)
  | 16 => (133920, 14337531, 4848822, 1830060045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon false 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_15.symm | inr hi => subst hi; exact hpT_g4_1_16.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_4_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_4_15.symm | inr hi => subst hi; exact hst_g4_1_4_16.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_1 : statsWU 264 69 35 = (290430, 43214430, 13046880, 7746359460) := groupStats_264_69_35
private theorem hst_g4_1_5_4 : statsWU 254 70 35 = (285120, 41059980, 12979680, 7093686780) := groupStats_254_70_35
private theorem hst_g4_1_5_5 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_42
private theorem hst_g4_1_5_6 : statsWU 264 73 37 = (321271, 48106290, 15252288, 8638686148) := groupStats_264_73_37
private theorem hst_g4_1_5_17 : statsWU 234 65 30 = (225990, 30008310, 9520410, 4778100060) := groupStats_234_65_30
private theorem hst_g4_1_5_18 : statsWU 186 62 29 = (159120, 17177225, 6364150, 2190557525) := groupStats_186_62_29
private def ivs_g4_1_5 : List AQInterval := [⟨6, 235, 8, 652751, 893478, 0, 0, 0⟩, ⟨1, 233, 7, 893479, 1021132, 5740617835, 4734132717, 0⟩, ⟨6, 238, 7, 1021133, 1139770, 19286886981, 17822407777, 0⟩, ⟨6, 243, 7, 1139771, 1270183, 0, 0, 0⟩, ⟨17, 218, 6, 1270184, 1396976, 4954963816, 4292874697, 0⟩, ⟨4, 237, 6, 1396977, 1540633, 6895922712, 6020961095, 0⟩, ⟨18, 175, 4, 1540634, 1791918, 51522729626, 51179429634, 0⟩, ⟨5, 222, 2, 1791919, 6000000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 17) || ((i == 18))))))
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (290430, 43214430, 13046880, 7746359460)
  | 4 => (285120, 41059980, 12979680, 7093686780)
  | 5 => (440062, 70345205, 24002342, 13389675873)
  | 6 => (321271, 48106290, 15252288, 8638686148)
  | 17 => (225990, 30008310, 9520410, 4778100060)
  | 18 => (159120, 17177225, 6364150, 2190557525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon false 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_17.symm | inr hi => subst hi; exact hpT_g4_1_18.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_5_17.symm | inr hi => subst hi; exact hst_g4_1_5_18.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_1 : statsWU 263 69 35 = (289170, 42881790, 12989130, 7658542500) := groupStats_263_69_35
private theorem hst_g4_1_6_2 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) := groupStats_253_66_33
private theorem hst_g4_1_6_5 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := groupStats_278_84_42
private theorem hst_g4_1_6_6 : statsWU 263 73 37 = (319865, 47735106, 15184097, 8540693572) := groupStats_263_73_37
private theorem hst_g4_1_6_13 : statsWU 211 76 35 = (263088, 32561802, 12864096, 4727229822) := groupStats_211_76_35
private theorem hst_g4_1_6_14 : statsWU 268 75 35 = (341694, 52010796, 16628490, 9485041434) := groupStats_268_75_35
private theorem hst_g4_1_6_17 : statsWU 233 65 30 = (224874, 29747166, 9472360, 4716992364) := groupStats_233_65_30
private theorem hst_g4_1_6_18 : statsWU 185 62 29 = (158100, 16987505, 6322235, 2155269605) := groupStats_185_62_29
private theorem hst_g4_1_6_19 : statsWU 261 80 37 = (371184, 55627858, 19214738, 9913240766) := groupStats_261_80_37
private def ivs_g4_1_6 : List AQInterval := [⟨2, 226, 7, 783822, 983725, 4436348145, 3483519625, 0⟩, ⟨1, 237, 7, 983726, 1095891, 3697390112, 2622721348, 0⟩, ⟨6, 240, 7, 1095892, 1193908, 1769890402, 605119512, 0⟩, ⟨14, 248, 7, 1193909, 1294755, 24339604915, 23043454314, 0⟩, ⟨17, 219, 6, 1294756, 1411477, 5776107914, 5148456080, 0⟩, ⟨19, 252, 7, 1411478, 1536214, 10336525742, 8822443652, 0⟩, ⟨18, 184, 5, 1536215, 1699001, 2052079424, 1628473883, 0⟩, ⟨13, 197, 4, 1699002, 1998032, 117797724136, 117250613009, 0⟩, ⟨5, 224, 2, 1998033, 6000000, 0, 0, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 14) || ((i == 17) || ((i == 18) || ((i == 19)))))))))
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (289170, 42881790, 12989130, 7658542500)
  | 2 => (255476, 36421803, 10977087, 6256783819)
  | 5 => (438213, 69829334, 23899099, 13245747864)
  | 6 => (319865, 47735106, 15184097, 8540693572)
  | 13 => (263088, 32561802, 12864096, 4727229822)
  | 14 => (341694, 52010796, 16628490, 9485041434)
  | 17 => (224874, 29747166, 9472360, 4716992364)
  | 18 => (158100, 16987505, 6322235, 2155269605)
  | 19 => (371184, 55627858, 19214738, 9913240766)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon false 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_18.symm | inr hi => subst hi; exact hpT_g4_1_19.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_6_18.symm | inr hi => subst hi; exact hst_g4_1_6_19.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_1 : statsWU 262 69 35 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_35
private theorem hst_g4_1_7_5 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private theorem hst_g4_1_7_6 : statsWU 262 73 37 = (318459, 47365328, 15115906, 8443441958) := groupStats_262_73_37
private theorem hst_g4_1_7_14 : statsWU 267 75 35 = (340218, 51615228, 16555080, 9379029210) := groupStats_267_75_35
private theorem hst_g4_1_7_18 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) := groupStats_184_62_29
private theorem hst_g4_1_7_19 : statsWU 260 80 37 = (369512, 55191466, 19126065, 9799342454) := groupStats_260_80_37
private theorem hst_g4_1_7_20 : statsWU 216 79 37 = (290035, 36827909, 14751733, 5477381237) := groupStats_216_79_37
private def ivs_g4_1_7 : List AQInterval := [⟨1, 238, 7, 914893, 1093756, 8549958454, 7452772193, 0⟩, ⟨6, 240, 7, 1093757, 1182252, 1762294034, 585723347, 0⟩, ⟨6, 244, 7, 1182253, 1266197, 1906452954, 695002931, 0⟩, ⟨14, 250, 7, 1266198, 1351305, 928616910, 0, 0⟩, ⟨19, 249, 7, 1351306, 1446616, 24597244400, 23162345873, 0⟩, ⟨19, 253, 7, 1446617, 1558365, 0, 0, 0⟩, ⟨18, 184, 5, 1558366, 1685570, 0, 0, 0⟩, ⟨20, 222, 6, 1685571, 1871748, 0, 0, 0⟩, ⟨20, 194, 3, 1871749, 2386541, 201307191142, 200852662051, 0⟩, ⟨5, 268, 3, 2386542, 6000000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 18) || ((i == 19) || ((i == 20)))))))
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (287910, 42550410, 12931380, 7571389560)
  | 5 => (436364, 69315312, 23795856, 13102849748)
  | 6 => (318459, 47365328, 15115906, 8443441958)
  | 14 => (340218, 51615228, 16555080, 9379029210)
  | 18 => (157080, 16798805, 6280320, 2120360105)
  | 19 => (369512, 55191466, 19126065, 9799342454)
  | 20 => (290035, 36827909, 14751733, 5477381237)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon false 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_19.symm | inr hi => subst hi; exact hpT_g4_1_20.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_7_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_19.symm | inr hi => subst hi; exact hst_g4_1_7_20.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_10 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) := groupStats_292_88_42
private theorem hst_g4_1_8_12 : statsWU 267 114 56 = (709593, 114011305, 51919267, 21148616729) := groupStats_267_114_56
private theorem hst_g4_1_8_21 : statsWU 375 112 53 = (1036800, 222551010, 75382020, 56898912510) := groupStats_375_112_53
private theorem hst_g4_1_8_22 : statsWU 369 108 53 = (955584, 201343716, 67109652, 50615509644) := groupStats_369_108_53
private theorem hst_g4_1_8_23 : statsWU 298 95 46 = (591025, 101638675, 36395531, 20709632325) := groupStats_298_95_46
private theorem hst_g4_1_8_24 : statsWU 301 97 47 = (620568, 107944152, 39010200, 22225830192) := groupStats_301_97_47
private theorem hst_g4_1_8_25 : statsWU 231 84 39 = (349600, 47435660, 18905520, 7541885380) := groupStats_231_84_39
private theorem hst_g4_1_8_26 : statsWU 251 92 46 = (455054, 67169063, 27022838, 11607161783) := groupStats_251_92_46
private def ivs_g4_1_8 : List AQInterval := [⟨21, 355, 11, 1045964, 1245737, 10709257548, 4549197311, 0⟩, ⟨22, 347, 10, 1245738, 1332479, 0, 0, 0⟩, ⟨10, 280, 8, 1332480, 1436394, 444097139, 0, 0⟩, ⟨23, 289, 8, 1436395, 1546273, 1793784490, 0, 0⟩, ⟨24, 297, 8, 1546274, 1666441, 21616691992, 18811124440, 0⟩, ⟨25, 232, 6, 1666442, 1828457, 30342676358, 29239400384, 0⟩, ⟨26, 253, 6, 1828458, 2061590, 41983749608, 39973490657, 0⟩, ⟨12, 212, 1, 2061591, 6000000, 886341267118, 886457247378, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 10) || ((i == 12) || ((i == 21) || ((i == 22) || ((i == 23) || ((i == 24) || ((i == 25) || ((i == 26))))))))
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (503229, 84200923, 28729031, 16773437033)
  | 12 => (709593, 114011305, 51919267, 21148616729)
  | 21 => (1036800, 222551010, 75382020, 56898912510)
  | 22 => (955584, 201343716, 67109652, 50615509644)
  | 23 => (591025, 101638675, 36395531, 20709632325)
  | 24 => (620568, 107944152, 39010200, 22225830192)
  | 25 => (349600, 47435660, 18905520, 7541885380)
  | 26 => (455054, 67169063, 27022838, 11607161783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon false 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_21.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_22.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_23.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_24.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_25.symm | inr hi => subst hi; exact hpT_g4_1_26.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_8_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_21.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_22.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_23.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_24.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_25.symm | inr hi => subst hi; exact hst_g4_1_8_26.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_5 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private theorem hst_g4_1_9_10 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private theorem hst_g4_1_9_12 : statsWU 266 114 56 = (706230, 113113384, 51664268, 20908871822) := groupStats_266_114_56
private theorem hst_g4_1_9_13 : statsWU 208 76 35 = (258552, 31609242, 12635658, 4527189198) := groupStats_208_76_35
private theorem hst_g4_1_9_22 : statsWU 368 108 53 = (952560, 200227860, 66892455, 50203758780) := groupStats_368_108_53
private theorem hst_g4_1_9_23 : statsWU 297 95 46 = (588675, 100938375, 36247152, 20500942925) := groupStats_297_95_46
private theorem hst_g4_1_9_27 : statsWU 364 112 57 = (1003941, 209948214, 73037748, 52164209034) := groupStats_364_112_57
private theorem hst_g4_1_9_28 : statsWU 374 116 55 = (1100624, 236725300, 82808964, 60451248060) := groupStats_374_116_55
private theorem hst_g4_1_9_29 : statsWU 280 96 47 = (559200, 91228600, 34729608, 17524445000) := groupStats_280_96_47
private def ivs_g4_1_9 : List AQInterval := [⟨22, 349, 10, 1177035, 1333670, 59118690194, 53847399211, 0⟩, ⟨27, 351, 10, 1333671, 1434725, 17602927371, 12020838752, 0⟩, ⟨28, 362, 10, 1434726, 1519471, 2306482235, 0, 0⟩, ⟨23, 293, 8, 1519472, 1620131, 0, 0, 0⟩, ⟨10, 283, 7, 1620132, 1742764, 24405605930, 22522674656, 0⟩, ⟨29, 281, 7, 1742765, 1910861, 0, 0, 0⟩, ⟨13, 214, 5, 1910862, 2173091, 7519236936, 6179400353, 0⟩, ⟨12, 238, 3, 2173092, 3006720, 552202104223, 551351013345, 0⟩, ⟨5, 272, 3, 3006721, 6000000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 5) || ((i == 10) || ((i == 12) || ((i == 13) || ((i == 22) || ((i == 23) || ((i == 27) || ((i == 28) || ((i == 29)))))))))
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (432666, 68292815, 23589370, 12820128403)
  | 10 => (501208, 83610791, 28610910, 16601118489)
  | 12 => (706230, 113113384, 51664268, 20908871822)
  | 13 => (258552, 31609242, 12635658, 4527189198)
  | 22 => (952560, 200227860, 66892455, 50203758780)
  | 23 => (588675, 100938375, 36247152, 20500942925)
  | 27 => (1003941, 209948214, 73037748, 52164209034)
  | 28 => (1100624, 236725300, 82808964, 60451248060)
  | 29 => (559200, 91228600, 34729608, 17524445000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon false 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_22.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_23.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_27.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_28.symm | inr hi => subst hi; exact hpT_g4_1_29.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_22.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_23.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_27.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_28.symm | inr hi => subst hi; exact hst_g4_1_9_29.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_0 : statsWU 181 67 31 = (175824, 18739168, 7569248, 2337736368) := groupStats_181_67_31
private theorem hst_g4_1_10_5 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private theorem hst_g4_1_10_13 : statsWU 207 76 35 = (257040, 31294746, 12559512, 4461774030) := groupStats_207_76_35
private theorem hst_g4_1_10_29 : statsWU 279 96 47 = (556800, 90556600, 34576432, 17336285000) := groupStats_279_96_47
private theorem hst_g4_1_10_30 : statsWU 368 112 55 = (1016624, 214644892, 73970932, 53893254436) := groupStats_368_112_55
private theorem hst_g4_1_10_31 : statsWU 373 116 57 = (1099680, 235971550, 82830496, 60104034970) := groupStats_373_116_57
private theorem hst_g4_1_10_32 : statsWU 363 118 57 = (1096780, 230340881, 83893607, 57205656157) := groupStats_363_118_57
private theorem hst_g4_1_10_33 : statsWU 350 114 56 = (988722, 200262166, 73084184, 47960352824) := groupStats_350_114_56
private def ivs_g4_1_10 : List AQInterval := [⟨30, 358, 10, 1308106, 1465494, 46817609409, 41188543916, 0⟩, ⟨31, 365, 10, 1465495, 1561878, 0, 0, 0⟩, ⟨32, 363, 10, 1561879, 1645213, 15890131740, 9493810112, 0⟩, ⟨33, 348, 9, 1645214, 1761726, 18337838258, 13175514496, 0⟩, ⟨29, 282, 7, 1761727, 1915000, 27327008458, 20912429682, 0⟩, ⟨13, 214, 5, 1915001, 2142391, 20201550530, 18812156947, 0⟩, ⟨0, 190, 4, 2142392, 2505392, 9009036551, 8627813941, 0⟩, ⟨5, 233, 2, 2505393, 6000000, 0, 0, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 29) || ((i == 30) || ((i == 31) || ((i == 32) || ((i == 33))))))))
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (175824, 18739168, 7569248, 2337736368)
  | 5 => (430817, 67784340, 23486127, 12680297778)
  | 13 => (257040, 31294746, 12559512, 4461774030)
  | 29 => (556800, 90556600, 34576432, 17336285000)
  | 30 => (1016624, 214644892, 73970932, 53893254436)
  | 31 => (1099680, 235971550, 82830496, 60104034970)
  | 32 => (1096780, 230340881, 83893607, 57205656157)
  | 33 => (988722, 200262166, 73084184, 47960352824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon false 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_29.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_30.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_31.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_32.symm | inr hi => subst hi; exact hpT_g4_1_33.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_29.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_30.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_31.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_32.symm | inr hi => subst hi; exact hst_g4_1_10_33.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_0 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) := groupStats_180_67_31
private theorem hst_g4_1_11_12 : statsWU 264 114 56 = (699504, 111327631, 51154270, 20434752719) := groupStats_264_114_56
private theorem hst_g4_1_11_29 : statsWU 278 96 47 = (554400, 89887000, 34423256, 17149466600) := groupStats_278_96_47
private theorem hst_g4_1_11_31 : statsWU 372 116 57 = (1096200, 234673510, 82561985, 59619866050) := groupStats_372_116_57
private theorem hst_g4_1_11_33 : statsWU 349 114 56 = (985359, 199085116, 72829185, 47548385324) := groupStats_349_114_56
private theorem hst_g4_1_11_34 : statsWU 248 97 47 = (490824, 72264552, 30645104, 12383580096) := groupStats_248_97_47
private def ivs_g4_1_11 : List AQInterval := [⟨31, 368, 10, 1439177, 1604107, 0, 0, 0⟩, ⟨33, 345, 9, 1604108, 1687676, 26195720482, 3295870747, 0⟩, ⟨33, 351, 9, 1687677, 1808866, 25710869537, 20749051767, 0⟩, ⟨29, 284, 7, 1808867, 1972225, 3492311798, 1375956547, 0⟩, ⟨34, 258, 6, 1972226, 2219175, 29499546411, 27981660789, 0⟩, ⟨12, 281, 6, 2219176, 2597239, 87400122675, 84415063572, 0⟩, ⟨0, 152, 1, 2597240, 6000000, 133499356499, 133431473209, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 0) || ((i == 12) || ((i == 29) || ((i == 31) || ((i == 33) || ((i == 34))))))
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (174640, 18524864, 7516688, 2298947344)
  | 12 => (699504, 111327631, 51154270, 20434752719)
  | 29 => (554400, 89887000, 34423256, 17149466600)
  | 31 => (1096200, 234673510, 82561985, 59619866050)
  | 33 => (985359, 199085116, 72829185, 47548385324)
  | 34 => (490824, 72264552, 30645104, 12383580096)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon false 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_29.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_31.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_33.symm | inr hi => subst hi; exact hpT_g4_1_34.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_29.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_31.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_33.symm | inr hi => subst hi; exact hst_g4_1_11_34.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_5 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := groupStats_272_84_42
private theorem hst_g4_1_12_12 : statsWU 263 114 56 = (696141, 110439799, 50899271, 20200365071) := groupStats_263_114_56
private theorem hst_g4_1_12_26 : statsWU 247 92 46 = (446218, 64964481, 26482338, 11057107529) := groupStats_247_92_46
private theorem hst_g4_1_12_29 : statsWU 277 96 47 = (552000, 89219800, 34270080, 16963985000) := groupStats_277_96_47
private theorem hst_g4_1_12_33 : statsWU 348 114 56 = (981996, 197911429, 72574186, 47138768561) := groupStats_348_114_56
private theorem hst_g4_1_12_35 : statsWU 371 118 55 = (1121792, 240105600, 85717268, 60886822528) := groupStats_371_118_55
private theorem hst_g4_1_12_36 : statsWU 293 96 46 = (589662, 100057172, 36650788, 20069619178) := groupStats_293_96_46
private def ivs_g4_1_12 : List AQInterval := [⟨35, 372, 10, 1570248, 1657030, 0, 0, 0⟩, ⟨33, 350, 9, 1657031, 1784724, 21291067387, 15166873833, 0⟩, ⟨29, 282, 7, 1784725, 1910376, 0, 0, 0⟩, ⟨26, 255, 6, 1910377, 2088390, 33157305844, 30371200592, 0⟩, ⟨12, 274, 6, 2088391, 2374456, 88322378867, 84848342885, 0⟩, ⟨12, 288, 6, 2374457, 2807154, 56459792776, 54519427052, 0⟩, ⟨36, 254, 2, 2807155, 4529797, 545638158761, 544757989659, 0⟩, ⟨5, 326, 4, 4529798, 6000000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 5) || ((i == 12) || ((i == 26) || ((i == 29) || ((i == 33) || ((i == 35) || ((i == 36)))))))
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (427119, 66772937, 23279641, 12403678133)
  | 12 => (696141, 110439799, 50899271, 20200365071)
  | 26 => (446218, 64964481, 26482338, 11057107529)
  | 29 => (552000, 89219800, 34270080, 16963985000)
  | 33 => (981996, 197911429, 72574186, 47138768561)
  | 35 => (1121792, 240105600, 85717268, 60886822528)
  | 36 => (589662, 100057172, 36650788, 20069619178)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon false 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_26.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_29.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_33.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_35.symm | inr hi => subst hi; exact hpT_g4_1_36.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_26.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_29.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_33.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_35.symm | inr hi => subst hi; exact hst_g4_1_12_36.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_5 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) := groupStats_271_84_42
private theorem hst_g4_1_13_11 : statsWU 290 114 56 = (786942, 135591676, 57784244, 27172943594) := groupStats_290_114_56
private theorem hst_g4_1_13_12 : statsWU 262 114 56 = (692778, 109555330, 50644272, 19967749724) := groupStats_262_114_56
private theorem hst_g4_1_13_33 : statsWU 347 114 56 = (978633, 196741105, 72319187, 46731495809) := groupStats_347_114_56
private theorem hst_g4_1_13_37 : statsWU 311 114 56 = (857565, 156849199, 63139223, 33574047527) := groupStats_311_114_56
private def ivs_g4_1_13 : List AQInterval := [⟨33, 356, 9, 1701319, 1861881, 23537294607, 18512010614, 0⟩, ⟨37, 324, 8, 1861882, 2030783, 27241245991, 23493534385, 0⟩, ⟨11, 305, 7, 2030784, 2266723, 68184662073, 65323865530, 0⟩, ⟨12, 283, 6, 2266724, 2648180, 70190738426, 66582177329, 0⟩, ⟨12, 264, 4, 2648181, 3273636, 295215348440, 293526435448, 0⟩, ⟨5, 235, 2, 3273637, 6000000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12) || ((i == 33) || ((i == 37)))))
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (425270, 66270009, 23176398, 12266881717)
  | 11 => (786942, 135591676, 57784244, 27172943594)
  | 12 => (692778, 109555330, 50644272, 19967749724)
  | 33 => (978633, 196741105, 72319187, 46731495809)
  | 37 => (857565, 156849199, 63139223, 33574047527)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon false 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_33.symm | inr hi => subst hi; exact hpT_g4_1_37.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_33.symm | inr hi => subst hi; exact hst_g4_1_13_37.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_5 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) := groupStats_270_84_42
private theorem hst_g4_1_14_11 : statsWU 289 114 56 = (783579, 134616406, 57529245, 26890115294) := groupStats_289_114_56
private theorem hst_g4_1_14_12 : statsWU 261 114 56 = (689415, 108674224, 50389273, 19736899952) := groupStats_261_114_56
private theorem hst_g4_1_14_38 : statsWU 310 108 53 = (777168, 140682276, 54295029, 29938879404) := groupStats_310_108_53
private def ivs_g4_1_14 : List AQInterval := [⟨38, 327, 8, 1832390, 2060231, 3205925448, 0, 0⟩, ⟨11, 307, 7, 2060232, 2309579, 62584950432, 59732870280, 0⟩, ⟨12, 285, 6, 2309580, 2717553, 36613537181, 34598922914, 0⟩, ⟨12, 284, 5, 2717554, 3324996, 67074060004, 64889257946, 0⟩, ⟨5, 236, 2, 3324997, 6000000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12) || ((i == 38))))
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (423421, 65768930, 23073155, 12131089308)
  | 11 => (783579, 134616406, 57529245, 26890115294)
  | 12 => (689415, 108674224, 50389273, 19736899952)
  | 38 => (777168, 140682276, 54295029, 29938879404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon false 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_12.symm | inr hi => subst hi; exact hpT_g4_1_38.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_14_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_14_12.symm | inr hi => subst hi; exact hst_g4_1_14_38.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_0 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) := groupStats_176_67_31
private theorem hst_g4_1_15_5 : statsWU 269 84 42 = (421572, 65269700, 22969912, 11996297208) := groupStats_269_84_42
private theorem hst_g4_1_15_13 : statsWU 202 76 35 = (249480, 29744946, 12178782, 4144049910) := groupStats_202_76_35
private theorem hst_g4_1_15_20 : statsWU 208 79 37 = (276963, 34050109, 14066669, 4887030109) := groupStats_208_79_37
private theorem hst_g4_1_15_36 : statsWU 290 96 46 = (582471, 97957400, 36192115, 19456480960) := groupStats_290_96_46
private def ivs_g4_1_15 : List AQInterval := [⟨36, 302, 7, 1963461, 2048130, 23196065394, 19561167665, 0⟩, ⟨13, 217, 5, 2048131, 2205412, 2790648479, 2117526796, 0⟩, ⟨20, 228, 5, 2205413, 2474112, 0, 0, 0⟩, ⟨13, 216, 4, 2474113, 2858264, 24452179257, 23750370934, 0⟩, ⟨0, 190, 3, 2858265, 3484439, 13860582407, 13571976354, 0⟩, ⟨5, 238, 2, 3484440, 6000000, 0, 0, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36)))))
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169904, 17679488, 7306448, 2148041808)
  | 5 => (421572, 65269700, 22969912, 11996297208)
  | 13 => (249480, 29744946, 12178782, 4144049910)
  | 20 => (276963, 34050109, 14066669, 4887030109)
  | 36 => (582471, 97957400, 36192115, 19456480960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon false 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_20.symm | inr hi => subst hi; exact hpT_g4_1_36.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_15_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_15_20.symm | inr hi => subst hi; exact hst_g4_1_15_36.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_0 : statsWU 175 67 31 = (168720, 17471104, 7253888, 2111366224) := groupStats_175_67_31
private theorem hst_g4_1_16_5 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) := groupStats_268_84_42
private theorem hst_g4_1_16_20 : statsWU 207 79 37 = (275329, 33710237, 13981036, 4816336733) := groupStats_207_79_37
private def ivs_g4_1_16 : List AQInterval := [⟨20, 226, 5, 2094532, 2327401, 25441388937, 24702634973, 0⟩, ⟨0, 194, 4, 2327402, 2624001, 0, 0, 0⟩, ⟨20, 225, 4, 2624002, 3083697, 27142628462, 26524036451, 0⟩, ⟨0, 195, 3, 3083698, 3783414, 826558862, 537727872, 0⟩, ⟨5, 239, 2, 3783415, 6000000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20)))
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (168720, 17471104, 7253888, 2111366224)
  | 5 => (419723, 64772319, 22866669, 11862501719)
  | 20 => (275329, 33710237, 13981036, 4816336733)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon false 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_20.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_16_5.symm | inr hi => subst hi; exact hst_g4_1_16_20.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_0 : statsWU 174 67 31 = (167536, 17263904, 7201328, 2075106224) := groupStats_174_67_31
private def ivs_g4_1_17 : List AQInterval := [⟨0, 192, 4, 2225603, 2481174, 12096714211, 11724374374, 0⟩, ⟨0, 198, 4, 2481175, 2753547, 0, 0, 0⟩, ⟨0, 187, 3, 2753548, 3256976, 24638681503, 24297074345, 0⟩, ⟨0, 176, 2, 3256977, 4019546, 84970245558, 84632249637, 0⟩, ⟨0, 190, 2, 4019547, 6000000, 0, 0, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167536, 17263904, 7201328, 2075106224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon false 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_17_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_0 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) := groupStats_173_67_31
private def ivs_g4_1_18 : List AQInterval := [⟨0, 197, 4, 2356674, 2700712, 0, 0, 0⟩, ⟨0, 185, 3, 2700713, 3098492, 30117109181, 29645894316, 0⟩, ⟨0, 195, 3, 3098493, 3766476, 1060660265, 772486963, 0⟩, ⟨0, 155, 1, 3766477, 6000000, 91918365726, 91857237054, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166352, 17057888, 7148768, 2039259440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon false 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_0 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) := groupStats_172_67_31
private def ivs_g4_1_19 : List AQInterval := [⟨0, 201, 4, 2487745, 2751879, 0, 0, 0⟩, ⟨0, 186, 3, 2751880, 3175760, 23505985250, 23169162722, 0⟩, ⟨0, 197, 3, 3175761, 3854640, 2378103038, 2089984089, 0⟩, ⟨0, 157, 1, 3854641, 6000000, 108276223273, 108185793638, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165168, 16853056, 7096208, 2003823504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon false 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_0 : statsWU 171 67 31 = (163984, 16649408, 7043648, 1968796048) := groupStats_171_67_31
private theorem hst_g4_1_20_5 : statsWU 264 84 42 = (412327, 62801285, 22453697, 11337211913) := groupStats_264_84_42
private theorem hst_g4_1_20_20 : statsWU 203 79 37 = (268793, 32367089, 13638504, 4540311649) := groupStats_203_79_37
private def ivs_g4_1_20 : List AQInterval := [⟨20, 227, 4, 2618816, 3090394, 37833164014, 36171067177, 0⟩, ⟨0, 195, 3, 3090395, 3734004, 5663860298, 5374338503, 0⟩, ⟨0, 184, 2, 3734005, 4832040, 53008368899, 52748159410, 0⟩, ⟨5, 292, 3, 4832041, 6000000, 0, 0, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20)))
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (163984, 16649408, 7043648, 1968796048)
  | 5 => (412327, 62801285, 22453697, 11337211913)
  | 20 => (268793, 32367089, 13638504, 4540311649)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon false 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_20.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_20_5.symm | inr hi => subst hi; exact hst_g4_1_20_20.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_0 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) := groupStats_170_67_31
private def ivs_g4_1_21 : List AQInterval := [⟨0, 186, 3, 2749887, 3089585, 36385636533, 35833853056, 0⟩, ⟨0, 195, 3, 3089586, 3726273, 5129046716, 4839599399, 0⟩, ⟨0, 183, 2, 3726274, 4714707, 53493428546, 53145814047, 0⟩, ⟨0, 195, 2, 4714708, 6000000, 0, 0, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162800, 16446944, 6991088, 1934174704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon false 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_0 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) := groupStats_169_67_31
private def ivs_g4_1_22 : List AQInterval := [⟨0, 191, 3, 2880958, 3419196, 24789694405, 24400561124, 0⟩, ⟨0, 203, 3, 3419197, 4094574, 3494737647, 3209791002, 0⟩, ⟨0, 189, 2, 4094575, 5350202, 26079595687, 25853550311, 0⟩, ⟨0, 196, 2, 5350203, 6000000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161616, 16245664, 6938528, 1899957104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon false 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_0 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) := groupStats_168_67_31
private def ivs_g4_1_23 : List AQInterval := [⟨0, 196, 3, 3012029, 3669188, 21698443966, 21324799041, 0⟩, ⟨0, 181, 2, 3669189, 4472622, 59299209986, 58539691894, 0⟩, ⟨0, 158, 1, 4472623, 6000000, 88679631980, 88597629191, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160432, 16045568, 6885968, 1866140880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon false 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_0 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) := groupStats_167_67_31
private def ivs_g4_1_24 : List AQInterval := [⟨0, 199, 3, 3143100, 3867529, 8101326192, 7808306299, 0⟩, ⟨0, 184, 2, 3867530, 4879010, 35754279656, 35486029493, 0⟩, ⟨0, 197, 2, 4879011, 6000000, 0, 0, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159248, 15846656, 6833408, 1832723664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon false 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_0 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) := groupStats_166_67_31
private def ivs_g4_1_25 : List AQInterval := [⟨0, 203, 3, 3274171, 4037129, 5180233721, 4769721836, 0⟩, ⟨0, 187, 2, 4037130, 5159247, 26971328408, 26727022461, 0⟩, ⟨0, 197, 2, 5159248, 6000000, 0, 0, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158064, 15648928, 6780848, 1799703088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon false 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_0 : statsWU 165 67 31 = (156880, 15452384, 6728288, 1767076784) := groupStats_165_67_31
private def ivs_g4_1_26 : List AQInterval := [⟨0, 206, 3, 3405242, 4163047, 0, 0, 0⟩, ⟨0, 189, 2, 4163048, 5347231, 19786013590, 19568760406, 0⟩, ⟨0, 197, 2, 5347232, 6000000, 0, 0, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156880, 15452384, 6728288, 1767076784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon false 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_0 : statsWU 164 67 31 = (155696, 15257024, 6675728, 1734842384) := groupStats_164_67_31
private def ivs_g4_1_27 : List AQInterval := [⟨0, 209, 3, 3536313, 4220969, 0, 0, 0⟩, ⟨0, 190, 2, 4220970, 5417411, 18870254129, 18624931893, 0⟩, ⟨0, 197, 2, 5417412, 6000000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155696, 15257024, 6675728, 1734842384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon false 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_0 : statsWU 163 67 31 = (154512, 15062848, 6623168, 1702997520) := groupStats_163_67_31
private def ivs_g4_1_28 : List AQInterval := [⟨0, 209, 3, 3667384, 4172333, 0, 0, 0⟩, ⟨0, 189, 2, 4172334, 5323768, 20756913879, 20539246486, 0⟩, ⟨0, 197, 2, 5323769, 6000000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154512, 15062848, 6623168, 1702997520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon false 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_29_0 : statsWU 162 67 31 = (153328, 14869856, 6570608, 1671539824) := groupStats_162_67_31
private def ivs_g4_1_29 : List AQInterval := [⟨0, 182, 2, 3798455, 4527959, 52440809884, 51957074229, 0⟩, ⟨0, 195, 2, 4527960, 5836314, 5679850648, 5484786793, 0⟩, ⟨0, 197, 2, 5836315, 6000000, 0, 0, 0⟩]
private def mask_g4_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153328, 14869856, 6570608, 1671539824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_29 : checkProfileCanon false 29 4 1 ivs_g4_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_29) (mask := mask_g4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_30_0 : statsWU 161 67 31 = (152144, 14678048, 6518048, 1640466928) := groupStats_161_67_31
private def ivs_g4_1_30 : List AQInterval := [⟨0, 185, 2, 3929526, 4858917, 40544910154, 40127253463, 0⟩, ⟨0, 198, 2, 4858918, 6000000, 0, 0, 0⟩]
private def mask_g4_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152144, 14678048, 6518048, 1640466928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_30 : checkProfileCanon false 30 4 1 ivs_g4_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_30) (mask := mask_g4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_31_0 : statsWU 160 67 31 = (150960, 14487424, 6465488, 1609776464) := groupStats_160_67_31
private def ivs_g4_1_31 : List AQInterval := [⟨0, 188, 2, 4060597, 5132098, 33126038833, 32792911041, 0⟩, ⟨0, 198, 2, 5132099, 6000000, 0, 0, 0⟩]
private def mask_g4_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150960, 14487424, 6465488, 1609776464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_31 : checkProfileCanon false 31 4 1 ivs_g4_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_31) (mask := mask_g4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_32_0 : statsWU 159 67 31 = (149776, 14297984, 6412928, 1579466064) := groupStats_159_67_31
private def ivs_g4_1_32 : List AQInterval := [⟨0, 191, 2, 4191668, 5372976, 27935847279, 27622629029, 0⟩, ⟨0, 198, 2, 5372977, 6000000, 0, 0, 0⟩]
private def mask_g4_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149776, 14297984, 6412928, 1579466064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_32 : checkProfileCanon false 32 4 1 ivs_g4_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_32) (mask := mask_g4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_33_0 : statsWU 158 67 31 = (148592, 14109728, 6360368, 1549533360) := groupStats_158_67_31
private def ivs_g4_1_33 : List AQInterval := [⟨0, 194, 2, 4322739, 5590513, 24126228591, 23860601541, 0⟩, ⟨0, 198, 2, 5590514, 6000000, 0, 0, 0⟩]
private def mask_g4_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148592, 14109728, 6360368, 1549533360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_33 : checkProfileCanon false 33 4 1 ivs_g4_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_33) (mask := mask_g4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_34_0 : statsWU 157 67 31 = (147408, 13922656, 6307808, 1519975984) := groupStats_157_67_31
private def ivs_g4_1_34 : List AQInterval := [⟨0, 196, 2, 4453810, 5796172, 13505138082, 13278431293, 0⟩, ⟨0, 198, 2, 5796173, 6000000, 0, 0, 0⟩]
private def mask_g4_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147408, 13922656, 6307808, 1519975984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_34 : checkProfileCanon false 34 4 1 ivs_g4_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_34) (mask := mask_g4_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_35_0 : statsWU 156 67 31 = (146224, 13736768, 6255248, 1490791568) := groupStats_156_67_31
private def ivs_g4_1_35 : List AQInterval := [⟨0, 199, 2, 4584881, 5982555, 11597160256, 11373089433, 0⟩, ⟨0, 198, 2, 5982556, 6000000, 0, 0, 0⟩]
private def mask_g4_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146224, 13736768, 6255248, 1490791568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_35 : checkProfileCanon false 35 4 1 ivs_g4_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_35) (mask := mask_g4_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_36_0 : statsWU 155 67 31 = (145040, 13552064, 6202688, 1461977744) := groupStats_155_67_31
private def ivs_g4_1_36 : List AQInterval := [⟨0, 198, 2, 4715952, 6000000, 0, 0, 0⟩]
private def mask_g4_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145040, 13552064, 6202688, 1461977744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_36 : checkProfileCanon false 36 4 1 ivs_g4_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_36) (mask := mask_g4_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_37_0 : statsWU 154 67 31 = (143856, 13368544, 6150128, 1433532144) := groupStats_154_67_31
private def ivs_g4_1_37 : List AQInterval := [⟨0, 199, 2, 4847023, 6000000, 0, 0, 0⟩]
private def mask_g4_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143856, 13368544, 6150128, 1433532144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_37 : checkProfileCanon false 37 4 1 ivs_g4_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_37) (mask := mask_g4_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_38_0 : statsWU 153 67 31 = (142672, 13186208, 6097568, 1405452400) := groupStats_153_67_31
private def ivs_g4_1_38 : List AQInterval := [⟨0, 199, 2, 4978094, 6000000, 0, 0, 0⟩]
private def mask_g4_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142672, 13186208, 6097568, 1405452400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_38 : checkProfileCanon false 38 4 1 ivs_g4_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_38) (mask := mask_g4_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_39_0 : statsWU 152 67 31 = (141488, 13005056, 6045008, 1377736144) := groupStats_152_67_31
private def ivs_g4_1_39 : List AQInterval := [⟨0, 199, 2, 5109165, 6000000, 0, 0, 0⟩]
private def mask_g4_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141488, 13005056, 6045008, 1377736144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_39 : checkProfileCanon false 39 4 1 ivs_g4_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_39) (mask := mask_g4_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_40_0 : statsWU 151 67 31 = (140304, 12825088, 5992448, 1350381008) := groupStats_151_67_31
private def ivs_g4_1_40 : List AQInterval := [⟨0, 199, 2, 5240236, 6000000, 0, 0, 0⟩]
private def mask_g4_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140304, 12825088, 5992448, 1350381008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_40 : checkProfileCanon false 40 4 1 ivs_g4_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_40) (mask := mask_g4_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_41_0 : statsWU 150 67 31 = (139120, 12646304, 5939888, 1323384624) := groupStats_150_67_31
private def ivs_g4_1_41 : List AQInterval := [⟨0, 200, 2, 5371307, 6000000, 0, 0, 0⟩]
private def mask_g4_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139120, 12646304, 5939888, 1323384624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_41 : checkProfileCanon false 41 4 1 ivs_g4_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_41) (mask := mask_g4_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_41_0.symm)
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
