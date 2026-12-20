import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g4_2_0 := baseRank_67_30
private abbrev pT_g4_2_0 := tailRank_67_30
private theorem hpT_g4_2_0 : buildWUTables 67 30 = (pB_g4_2_0, pT_g4_2_0) := rank_eq_67_30
private abbrev pB_g4_2_1 := baseRank_69_34
private abbrev pT_g4_2_1 := tailRank_69_34
private theorem hpT_g4_2_1 : buildWUTables 69 34 = (pB_g4_2_1, pT_g4_2_1) := rank_eq_69_34
private abbrev pB_g4_2_2 := baseRank_66_32
private abbrev pT_g4_2_2 := tailRank_66_32
private theorem hpT_g4_2_2 : buildWUTables 66 32 = (pB_g4_2_2, pT_g4_2_2) := rank_eq_66_32
private abbrev pB_g4_2_4 := baseRank_70_34
private abbrev pT_g4_2_4 := tailRank_70_34
private theorem hpT_g4_2_4 : buildWUTables 70 34 = (pB_g4_2_4, pT_g4_2_4) := rank_eq_70_34
private abbrev pB_g4_2_5 := baseRank_84_41
private abbrev pT_g4_2_5 := tailRank_84_41
private theorem hpT_g4_2_5 : buildWUTables 84 41 = (pB_g4_2_5, pT_g4_2_5) := rank_eq_84_41
private abbrev pB_g4_2_6 := baseRank_73_36
private abbrev pT_g4_2_6 := tailRank_73_36
private theorem hpT_g4_2_6 : buildWUTables 73 36 = (pB_g4_2_6, pT_g4_2_6) := rank_eq_73_36
private abbrev pB_g4_2_7 := baseRank_64_29
private abbrev pT_g4_2_7 := tailRank_64_29
private theorem hpT_g4_2_7 : buildWUTables 64 29 = (pB_g4_2_7, pT_g4_2_7) := rank_eq_64_29
private abbrev pB_g4_2_10 := baseRank_88_41
private abbrev pT_g4_2_10 := tailRank_88_41
private theorem hpT_g4_2_10 : buildWUTables 88 41 = (pB_g4_2_10, pT_g4_2_10) := rank_eq_88_41
private abbrev pB_g4_2_11 := baseRank_114_55
private abbrev pT_g4_2_11 := tailRank_114_55
private theorem hpT_g4_2_11 : buildWUTables 114 55 = (pB_g4_2_11, pT_g4_2_11) := rank_eq_114_55
private abbrev pB_g4_2_12 := baseRank_114_55
private abbrev pT_g4_2_12 := tailRank_114_55
private theorem hpT_g4_2_12 : buildWUTables 114 55 = (pB_g4_2_12, pT_g4_2_12) := rank_eq_114_55
private abbrev pB_g4_2_13 := baseRank_76_34
private abbrev pT_g4_2_13 := tailRank_76_34
private theorem hpT_g4_2_13 : buildWUTables 76 34 = (pB_g4_2_13, pT_g4_2_13) := rank_eq_76_34
private abbrev pB_g4_2_14 := baseRank_75_34
private abbrev pT_g4_2_14 := tailRank_75_34
private theorem hpT_g4_2_14 : buildWUTables 75 34 = (pB_g4_2_14, pT_g4_2_14) := rank_eq_75_34
private abbrev pB_g4_2_15 := baseRank_61_27
private abbrev pT_g4_2_15 := tailRank_61_27
private theorem hpT_g4_2_15 : buildWUTables 61 27 = (pB_g4_2_15, pT_g4_2_15) := rank_eq_61_27
private abbrev pB_g4_2_17 := baseRank_65_29
private abbrev pT_g4_2_17 := tailRank_65_29
private theorem hpT_g4_2_17 : buildWUTables 65 29 = (pB_g4_2_17, pT_g4_2_17) := rank_eq_65_29
private abbrev pB_g4_2_19 := baseRank_80_36
private abbrev pT_g4_2_19 := tailRank_80_36
private theorem hpT_g4_2_19 : buildWUTables 80 36 = (pB_g4_2_19, pT_g4_2_19) := rank_eq_80_36
private abbrev pB_g4_2_20 := baseRank_79_36
private abbrev pT_g4_2_20 := tailRank_79_36
private theorem hpT_g4_2_20 : buildWUTables 79 36 = (pB_g4_2_20, pT_g4_2_20) := rank_eq_79_36
private abbrev pB_g4_2_22 := baseRank_108_52
private abbrev pT_g4_2_22 := tailRank_108_52
private theorem hpT_g4_2_22 : buildWUTables 108 52 = (pB_g4_2_22, pT_g4_2_22) := rank_eq_108_52
private abbrev pB_g4_2_25 := baseRank_84_38
private abbrev pT_g4_2_25 := tailRank_84_38
private theorem hpT_g4_2_25 : buildWUTables 84 38 = (pB_g4_2_25, pT_g4_2_25) := rank_eq_84_38
private abbrev pB_g4_2_33 := baseRank_114_55
private abbrev pT_g4_2_33 := tailRank_114_55
private theorem hpT_g4_2_33 : buildWUTables 114 55 = (pB_g4_2_33, pT_g4_2_33) := rank_eq_114_55
private abbrev pB_g4_2_34 := baseRank_97_46
private abbrev pT_g4_2_34 := tailRank_97_46
private theorem hpT_g4_2_34 : buildWUTables 97 46 = (pB_g4_2_34, pT_g4_2_34) := rank_eq_97_46
private abbrev pB_g4_2_36 := baseRank_96_45
private abbrev pT_g4_2_36 := tailRank_96_45
private theorem hpT_g4_2_36 : buildWUTables 96 45 = (pB_g4_2_36, pT_g4_2_36) := rank_eq_96_45
private abbrev pB_g4_2_39 := baseRank_59_26
private abbrev pT_g4_2_39 := tailRank_59_26
private theorem hpT_g4_2_39 : buildWUTables 59 26 = (pB_g4_2_39, pT_g4_2_39) := rank_eq_59_26
private abbrev pB_g4_2_40 := baseRank_70_32
private abbrev pT_g4_2_40 := tailRank_70_32
private theorem hpT_g4_2_40 : buildWUTables 70 32 = (pB_g4_2_40, pT_g4_2_40) := rank_eq_70_32
private abbrev pB_g4_2_41 := baseRank_93_42
private abbrev pT_g4_2_41 := tailRank_93_42
private theorem hpT_g4_2_41 : buildWUTables 93 42 = (pB_g4_2_41, pT_g4_2_41) := rank_eq_93_42
private abbrev pB_g4_2_42 := baseRank_99_45
private abbrev pT_g4_2_42 := tailRank_99_45
private theorem hpT_g4_2_42 : buildWUTables 99 45 = (pB_g4_2_42, pT_g4_2_42) := rank_eq_99_45
private abbrev pB_g4_2_43 := baseRank_100_48
private abbrev pT_g4_2_43 := tailRank_100_48
private theorem hpT_g4_2_43 : buildWUTables 100 48 = (pB_g4_2_43, pT_g4_2_43) := rank_eq_100_48
private abbrev pB_g4_2_44 := baseRank_108_49
private abbrev pT_g4_2_44 := tailRank_108_49
private theorem hpT_g4_2_44 : buildWUTables 108 49 = (pB_g4_2_44, pT_g4_2_44) := rank_eq_108_49
private abbrev pB_g4_2_45 := baseRank_112_52
private abbrev pT_g4_2_45 := tailRank_112_52
private theorem hpT_g4_2_45 : buildWUTables 112 52 = (pB_g4_2_45, pT_g4_2_45) := rank_eq_112_52
private abbrev pB_g4_2_46 := baseRank_114_55
private abbrev pT_g4_2_46 := tailRank_114_55
private theorem hpT_g4_2_46 : buildWUTables 114 55 = (pB_g4_2_46, pT_g4_2_46) := rank_eq_114_55
private abbrev pB_g4_2_47 := baseRank_108_52
private abbrev pT_g4_2_47 := tailRank_108_52
private theorem hpT_g4_2_47 : buildWUTables 108 52 = (pB_g4_2_47, pT_g4_2_47) := rank_eq_108_52
private abbrev pB_g4_2_48 := baseRank_118_53
private abbrev pT_g4_2_48 := tailRank_118_53
private theorem hpT_g4_2_48 : buildWUTables 118 53 = (pB_g4_2_48, pT_g4_2_48) := rank_eq_118_53
private abbrev pB_g4_2_49 := baseRank_114_52
private abbrev pT_g4_2_49 := tailRank_114_52
private theorem hpT_g4_2_49 : buildWUTables 114 52 = (pB_g4_2_49, pT_g4_2_49) := rank_eq_114_52
private abbrev pB_g4_2_50 := baseRank_118_56
private abbrev pT_g4_2_50 := tailRank_118_56
private theorem hpT_g4_2_50 : buildWUTables 118 56 = (pB_g4_2_50, pT_g4_2_50) := rank_eq_118_56
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g4_2_0, pT_g4_2_0)
  | 1 => (pB_g4_2_1, pT_g4_2_1)
  | 2 => (pB_g4_2_2, pT_g4_2_2)
  | 4 => (pB_g4_2_4, pT_g4_2_4)
  | 5 => (pB_g4_2_5, pT_g4_2_5)
  | 6 => (pB_g4_2_6, pT_g4_2_6)
  | 7 => (pB_g4_2_7, pT_g4_2_7)
  | 10 => (pB_g4_2_10, pT_g4_2_10)
  | 11 => (pB_g4_2_11, pT_g4_2_11)
  | 12 => (pB_g4_2_12, pT_g4_2_12)
  | 13 => (pB_g4_2_13, pT_g4_2_13)
  | 14 => (pB_g4_2_14, pT_g4_2_14)
  | 15 => (pB_g4_2_15, pT_g4_2_15)
  | 17 => (pB_g4_2_17, pT_g4_2_17)
  | 19 => (pB_g4_2_19, pT_g4_2_19)
  | 20 => (pB_g4_2_20, pT_g4_2_20)
  | 22 => (pB_g4_2_22, pT_g4_2_22)
  | 25 => (pB_g4_2_25, pT_g4_2_25)
  | 33 => (pB_g4_2_33, pT_g4_2_33)
  | 34 => (pB_g4_2_34, pT_g4_2_34)
  | 36 => (pB_g4_2_36, pT_g4_2_36)
  | 39 => (pB_g4_2_39, pT_g4_2_39)
  | 40 => (pB_g4_2_40, pT_g4_2_40)
  | 41 => (pB_g4_2_41, pT_g4_2_41)
  | 42 => (pB_g4_2_42, pT_g4_2_42)
  | 43 => (pB_g4_2_43, pT_g4_2_43)
  | 44 => (pB_g4_2_44, pT_g4_2_44)
  | 45 => (pB_g4_2_45, pT_g4_2_45)
  | 46 => (pB_g4_2_46, pT_g4_2_46)
  | 47 => (pB_g4_2_47, pT_g4_2_47)
  | 48 => (pB_g4_2_48, pT_g4_2_48)
  | 49 => (pB_g4_2_49, pT_g4_2_49)
  | 50 => (pB_g4_2_50, pT_g4_2_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_14 : statsWU 272 75 34 = (346185, 53389175, 16819705, 9876678385) := groupStats_272_75_34
private def ivs_g4_2_2 : List AQInterval := [⟨14, 227, 9, 259538, 584892, 11219901562, 8630008639, 0⟩, ⟨14, 229, 8, 584893, 734586, 22330170161, 20841048178, 0⟩, ⟨14, 236, 8, 734587, 893692, 0, 0, 0⟩, ⟨14, 236, 7, 893693, 1024805, 38942479954, 37717781945, 0⟩, ⟨14, 223, 4, 1024806, 1449630, 243838886096, 243063714509, 0⟩, ⟨14, 212, 2, 1449631, 6000000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (346185, 53389175, 16819705, 9876678385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon false 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_2_14.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_1 : statsWU 266 69 34 = (292950, 43883490, 13162380, 7923995520) := groupStats_266_69_34
private theorem hst_g4_2_3_2 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) := groupStats_256_66_32
private theorem hst_g4_2_3_4 : statsWU 256 70 34 = (287490, 41689935, 13084680, 7257282305) := groupStats_256_70_34
private theorem hst_g4_2_3_5 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) := groupStats_281_84_41
private theorem hst_g4_2_3_14 : statsWU 271 75 34 = (344715, 52989335, 16746730, 9767921905) := groupStats_271_75_34
private theorem hst_g4_2_3_17 : statsWU 236 65 29 = (226995, 30369230, 9539840, 4875498140) := groupStats_236_65_29
private def ivs_g4_2_3 : List AQInterval := [⟨1, 227, 8, 390609, 720388, 16452020613, 15229931408, 0⟩, ⟨2, 220, 7, 720389, 887651, 8663347292, 8366752092, 0⟩, ⟨4, 226, 7, 887652, 1042662, 6784659270, 5809035884, 0⟩, ⟨17, 211, 6, 1042663, 1202008, 10429625451, 8761286451, 0⟩, ⟨14, 227, 4, 1202009, 1572270, 239454228062, 238679084323, 0⟩, ⟨5, 219, 2, 1572271, 6000000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 17))))))
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (292950, 43883490, 13162380, 7923995520)
  | 2 => (258720, 37273775, 11114334, 6476679055)
  | 4 => (287490, 41689935, 13084680, 7257282305)
  | 5 => (443520, 71343734, 24188668, 13673224642)
  | 14 => (344715, 52989335, 16746730, 9767921905)
  | 17 => (226995, 30369230, 9539840, 4875498140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon false 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_14.symm | inr hi => subst hi; exact hpT_g4_2_17.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_3_14.symm | inr hi => subst hi; exact hst_g4_2_3_17.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_2 : statsWU 255 66 32 = (257565, 36978095, 11063723, 6400984975) := groupStats_255_66_32
private theorem hst_g4_2_4_4 : statsWU 255 70 34 = (286195, 41358415, 13024480, 7172413185) := groupStats_255_70_34
private theorem hst_g4_2_4_5 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) := groupStats_280_84_41
private theorem hst_g4_2_4_15 : statsWU 219 61 27 = (185710, 23085370, 7314902, 3440931900) := groupStats_219_61_27
private theorem hst_g4_2_4_17 : statsWU 235 65 29 = (225885, 30107270, 9492165, 4813675580) := groupStats_235_65_29
private theorem hst_g4_2_4_19 : statsWU 263 80 36 = (372960, 56268120, 19271376, 10101119880) := groupStats_263_80_36
private def ivs_g4_2_4 : List AQInterval := [⟨4, 224, 8, 521680, 804665, 0, 0, 0⟩, ⟨2, 224, 7, 804666, 960772, 10369358722, 9418960416, 0⟩, ⟨4, 229, 7, 960773, 1101730, 5564389071, 4480962452, 0⟩, ⟨17, 213, 6, 1101731, 1249512, 10262488342, 10236211811, 0⟩, ⟨19, 246, 7, 1249513, 1408185, 4030645744, 2700461302, 0⟩, ⟨15, 170, 1, 1408186, 4504798, 234940545970, 234854694685, 0⟩, ⟨5, 353, 5, 4504799, 6000000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 15) || ((i == 17) || ((i == 19))))))
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (257565, 36978095, 11063723, 6400984975)
  | 4 => (286195, 41358415, 13024480, 7172413185)
  | 5 => (441672, 70824446, 24085509, 13527304714)
  | 15 => (185710, 23085370, 7314902, 3440931900)
  | 17 => (225885, 30107270, 9492165, 4813675580)
  | 19 => (372960, 56268120, 19271376, 10101119880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon false 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_17.symm | inr hi => subst hi; exact hpT_g4_2_19.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_4_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_4_17.symm | inr hi => subst hi; exact hst_g4_2_4_19.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_1 : statsWU 264 69 34 = (290430, 43214430, 13046880, 7746359460) := groupStats_264_69_34
private theorem hst_g4_2_5_5 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) := groupStats_279_84_41
private theorem hst_g4_2_5_6 : statsWU 264 73 36 = (321271, 48106290, 15252288, 8638686148) := groupStats_264_73_36
private theorem hst_g4_2_5_14 : statsWU 269 75 34 = (341775, 52194065, 16600780, 9552800635) := groupStats_269_75_34
private theorem hst_g4_2_5_19 : statsWU 262 80 36 = (371295, 55830225, 19183242, 9985953495) := groupStats_262_80_36
private theorem hst_g4_2_5_39 : statsWU 212 59 26 = (168453, 20268675, 6414057, 2924630649) := groupStats_212_59_26
private def ivs_g4_2_5 : List AQInterval := [⟨14, 238, 8, 652751, 902943, 5829115741, 3045935978, 0⟩, ⟨1, 234, 7, 902944, 1044201, 6306668315, 5367744947, 0⟩, ⟨6, 239, 7, 1044202, 1163639, 17508554374, 14015618338, 0⟩, ⟨6, 244, 7, 1163640, 1290683, 0, 0, 0⟩, ⟨19, 247, 7, 1290684, 1423587, 5387326269, 4069718926, 0⟩, ⟨39, 199, 5, 1423588, 1578867, 851001604, 465129305, 0⟩, ⟨19, 212, 2, 1578868, 3111904, 386332544031, 385800098166, 0⟩, ⟨5, 265, 3, 3111905, 6000000, 0, 0, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 19) || ((i == 39))))))
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (290430, 43214430, 13046880, 7746359460)
  | 5 => (439824, 70307006, 23982350, 13382421514)
  | 6 => (321271, 48106290, 15252288, 8638686148)
  | 14 => (341775, 52194065, 16600780, 9552800635)
  | 19 => (371295, 55830225, 19183242, 9985953495)
  | 39 => (168453, 20268675, 6414057, 2924630649)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon false 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_19.symm | inr hi => subst hi; exact hpT_g4_2_39.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_5_19.symm | inr hi => subst hi; exact hst_g4_2_5_39.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_0 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) := groupStats_185_67_30
private theorem hst_g4_2_6_1 : statsWU 263 69 34 = (289170, 42881790, 12989130, 7658542500) := groupStats_263_69_34
private theorem hst_g4_2_6_2 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) := groupStats_253_66_32
private theorem hst_g4_2_6_5 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) := groupStats_278_84_41
private theorem hst_g4_2_6_6 : statsWU 263 73 36 = (319865, 47735106, 15184097, 8540693572) := groupStats_263_73_36
private theorem hst_g4_2_6_7 : statsWU 211 64 29 = (194400, 23520870, 8033040, 3388425210) := groupStats_211_64_29
private theorem hst_g4_2_6_14 : statsWU 268 75 34 = (340305, 51798635, 16527805, 9446429965) := groupStats_268_75_34
private theorem hst_g4_2_6_19 : statsWU 261 80 36 = (369630, 55393995, 19095108, 9871661235) := groupStats_261_80_36
private theorem hst_g4_2_6_40 : statsWU 249 70 32 = (276705, 39152256, 12545687, 6635697354) := groupStats_249_70_32
private def ivs_g4_2_6 : List AQInterval := [⟨2, 226, 7, 783822, 981148, 653129236, 0, 0⟩, ⟨1, 237, 7, 981149, 1095585, 4588909519, 3512671978, 0⟩, ⟨14, 244, 7, 1095586, 1201078, 12216964459, 10971517456, 0⟩, ⟨6, 245, 7, 1201079, 1298570, 0, 0, 0⟩, ⟨19, 247, 7, 1298571, 1414200, 5227956231, 3857163060, 0⟩, ⟨40, 235, 6, 1414201, 1542441, 12692559641, 8960055718, 0⟩, ⟨7, 203, 5, 1542442, 1715041, 14113082238, 13134007514, 0⟩, ⟨0, 169, 3, 1715042, 2173661, 103440012112, 103167909575, 0⟩, ⟨5, 266, 3, 2173662, 6000000, 0, 0, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 19) || ((i == 40)))))))))
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (179645, 19508269, 7720488, 2484520389)
  | 1 => (289170, 42881790, 12989130, 7658542500)
  | 2 => (255255, 36390200, 10962501, 6251365120)
  | 5 => (437976, 69791414, 23879191, 13238571346)
  | 6 => (319865, 47735106, 15184097, 8540693572)
  | 7 => (194400, 23520870, 8033040, 3388425210)
  | 14 => (340305, 51798635, 16527805, 9446429965)
  | 19 => (369630, 55393995, 19095108, 9871661235)
  | 40 => (276705, 39152256, 12545687, 6635697354)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon false 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_19.symm | inr hi => subst hi; exact hpT_g4_2_40.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_6_19.symm | inr hi => subst hi; exact hst_g4_2_6_40.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_0 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) := groupStats_184_67_30
private theorem hst_g4_2_7_1 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_34
private theorem hst_g4_2_7_5 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private theorem hst_g4_2_7_6 : statsWU 262 73 36 = (318459, 47365328, 15115906, 8443441958) := groupStats_262_73_36
private theorem hst_g4_2_7_7 : statsWU 210 64 29 = (193320, 23292990, 7987315, 3340342530) := groupStats_210_64_29
private theorem hst_g4_2_7_19 : statsWU 260 80 36 = (367965, 54959430, 19006974, 9758239770) := groupStats_260_80_36
private theorem hst_g4_2_7_40 : statsWU 248 70 32 = (275418, 38831793, 12486034, 6555902067) := groupStats_248_70_32
private def ivs_g4_2_7 : List AQInterval := [⟨1, 238, 7, 914893, 1093756, 8549958454, 7452772193, 0⟩, ⟨6, 240, 7, 1093757, 1182252, 1762294034, 585723347, 0⟩, ⟨6, 244, 7, 1182253, 1266197, 1906452954, 695002931, 0⟩, ⟨19, 245, 7, 1266198, 1353056, 2291192779, 918423729, 0⟩, ⟨19, 249, 7, 1353057, 1448811, 0, 0, 0⟩, ⟨40, 235, 6, 1448812, 1547900, 780812789, 0, 0⟩, ⟨7, 202, 5, 1547901, 1681718, 3141583967, 2608952575, 0⟩, ⟨7, 207, 5, 1681719, 1858675, 0, 0, 0⟩, ⟨0, 171, 3, 1858676, 2296076, 88766108815, 88485929846, 0⟩, ⟨5, 268, 3, 2296077, 6000000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 19) || ((i == 40)))))))
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (178467, 19290339, 7668315, 2444203339)
  | 1 => (287910, 42550410, 12931380, 7571389560)
  | 5 => (436128, 69277670, 23776032, 13095750514)
  | 6 => (318459, 47365328, 15115906, 8443441958)
  | 7 => (193320, 23292990, 7987315, 3340342530)
  | 19 => (367965, 54959430, 19006974, 9758239770)
  | 40 => (275418, 38831793, 12486034, 6555902067)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon false 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_19.symm | inr hi => subst hi; exact hpT_g4_2_40.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_19.symm | inr hi => subst hi; exact hst_g4_2_7_40.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_0 : statsWU 183 67 30 = (177289, 19073587, 7616142, 2404320971) := groupStats_183_67_30
private theorem hst_g4_2_8_5 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private theorem hst_g4_2_8_10 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) := groupStats_292_88_41
private theorem hst_g4_2_8_13 : statsWU 209 76 34 = (258860, 31776570, 12623940, 4571904050) := groupStats_209_76_34
private theorem hst_g4_2_8_25 : statsWU 231 84 38 = (348270, 47254129, 18797818, 7513104677) := groupStats_231_84_38
private theorem hst_g4_2_8_41 : statsWU 328 93 42 = (631670, 117856206, 38048292, 26309842572) := groupStats_328_93_42
private theorem hst_g4_2_8_42 : statsWU 347 99 45 = (755205, 149177655, 48451110, 35236254955) := groupStats_347_99_45
private theorem hst_g4_2_8_43 : statsWU 338 100 48 = (750533, 145039853, 48747944, 33414978317) := groupStats_338_100_48
private theorem hst_g4_2_8_44 : statsWU 347 108 49 = (882000, 176078750, 61589950, 41728032250) := groupStats_347_108_49
private def ivs_g4_2_8 : List AQInterval := [⟨41, 306, 9, 1045964, 1240468, 2579520774, 0, 0⟩, ⟨42, 323, 9, 1240469, 1332601, 0, 0, 0⟩, ⟨43, 322, 9, 1332602, 1427428, 11857550655, 6540089728, 0⟩, ⟨44, 333, 9, 1427429, 1524923, 64071356481, 6118323254, 0⟩, ⟨10, 280, 7, 1524924, 1657889, 50818773869, 47629951680, 0⟩, ⟨25, 232, 6, 1657890, 1827088, 17148392096, 16044090833, 0⟩, ⟨13, 212, 5, 1827089, 2080039, 19252812689, 18560821263, 0⟩, ⟨0, 151, 1, 2080040, 5005328, 187643986480, 187561787415, 0⟩, ⟨5, 369, 5, 5005329, 6000000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 10) || ((i == 13) || ((i == 25) || ((i == 41) || ((i == 42) || ((i == 43) || ((i == 44)))))))))
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (177289, 19073587, 7616142, 2404320971)
  | 5 => (434280, 68765774, 23672873, 12953955322)
  | 10 => (501984, 83991768, 28621971, 16731866088)
  | 13 => (258860, 31776570, 12623940, 4571904050)
  | 25 => (348270, 47254129, 18797818, 7513104677)
  | 41 => (631670, 117856206, 38048292, 26309842572)
  | 42 => (755205, 149177655, 48451110, 35236254955)
  | 43 => (750533, 145039853, 48747944, 33414978317)
  | 44 => (882000, 176078750, 61589950, 41728032250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon false 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_25.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_41.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_42.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_43.symm | inr hi => subst hi; exact hpT_g4_2_44.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_25.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_41.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_42.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_43.symm | inr hi => subst hi; exact hst_g4_2_8_44.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_0 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) := groupStats_182_67_30
private theorem hst_g4_2_9_5 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private theorem hst_g4_2_9_10 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private theorem hst_g4_2_9_13 : statsWU 208 76 34 = (257355, 31462025, 12548305, 4506164145) := groupStats_208_76_34
private theorem hst_g4_2_9_22 : statsWU 368 108 52 = (951615, 200028466, 66791342, 50153872652) := groupStats_368_108_52
private theorem hst_g4_2_9_44 : statsWU 346 108 49 = (879000, 175037750, 61375275, 41366805250) := groupStats_346_108_49
private theorem hst_g4_2_9_45 : statsWU 364 112 52 = (998997, 208909994, 72494566, 51906843094) := groupStats_364_112_52
private def ivs_g4_2_9 : List AQInterval := [⟨22, 349, 10, 1177035, 1333198, 35142941587, 29876644215, 0⟩, ⟨45, 351, 10, 1333199, 1435030, 8671560424, 3117915664, 0⟩, ⟨44, 333, 9, 1435031, 1537110, 8487526673, 4198540526, 0⟩, ⟨44, 339, 9, 1537111, 1646762, 10516634061, 6046059920, 0⟩, ⟨10, 285, 7, 1646763, 1793396, 11969551480, 10038579122, 0⟩, ⟨13, 210, 5, 1793397, 2000483, 16104030257, 15418638091, 0⟩, ⟨0, 186, 4, 2000484, 2323156, 9120226356, 8598691706, 0⟩, ⟨5, 231, 2, 2323157, 6000000, 14820080075, 13889829134, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 10) || ((i == 13) || ((i == 22) || ((i == 44) || ((i == 45)))))))
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (176111, 18858013, 7563969, 2364870929)
  | 5 => (432432, 68255726, 23569714, 12813182074)
  | 10 => (499968, 83403096, 28504280, 16559973864)
  | 13 => (257355, 31462025, 12548305, 4506164145)
  | 22 => (951615, 200028466, 66791342, 50153872652)
  | 44 => (879000, 175037750, 61375275, 41366805250)
  | 45 => (998997, 208909994, 72494566, 51906843094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon false 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_22.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_44.symm | inr hi => subst hi; exact hpT_g4_2_45.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_22.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_44.symm | inr hi => subst hi; exact hst_g4_2_9_45.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_0 : statsWU 181 67 30 = (174933, 18643617, 7511796, 2325850857) := groupStats_181_67_30
private theorem hst_g4_2_10_5 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private theorem hst_g4_2_10_12 : statsWU 265 114 55 = (702240, 112117880, 51338420, 20652384760) := groupStats_265_114_55
private theorem hst_g4_2_10_46 : statsWU 367 114 55 = (1044960, 220588760, 77313740, 55280527960) := groupStats_367_114_55
private theorem hst_g4_2_10_47 : statsWU 336 108 52 = (854943, 165951586, 59851310, 38133531164) := groupStats_336_108_52
private theorem hst_g4_2_10_48 : statsWU 345 118 53 = (1022868, 205539741, 77766579, 48631759209) := groupStats_345_118_53
private theorem hst_g4_2_10_49 : statsWU 310 114 52 = (848106, 154684740, 62207160, 33010740798) := groupStats_310_114_52
private def ivs_g4_2_10 : List AQInterval := [⟨46, 357, 10, 1308106, 1472638, 48001726331, 42196302763, 0⟩, ⟨47, 329, 9, 1472639, 1568804, 6102346564, 1749298154, 0⟩, ⟨48, 340, 9, 1568805, 1661511, 102784083226, 97363375874, 0⟩, ⟨48, 345, 9, 1661512, 1785703, 18034158159, 11599110325, 0⟩, ⟨49, 316, 8, 1785704, 1952981, 0, 0, 0⟩, ⟨0, 184, 4, 1952982, 2208729, 13975989467, 13601320567, 0⟩, ⟨12, 266, 5, 2208730, 2601467, 243698048889, 241351763926, 0⟩, ⟨5, 230, 2, 2601468, 6000000, 0, 0, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 12) || ((i == 46) || ((i == 47) || ((i == 48) || ((i == 49)))))))
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (174933, 18643617, 7511796, 2325850857)
  | 5 => (430584, 67747526, 23466555, 12673427074)
  | 12 => (702240, 112117880, 51338420, 20652384760)
  | 46 => (1044960, 220588760, 77313740, 55280527960)
  | 47 => (854943, 165951586, 59851310, 38133531164)
  | 48 => (1022868, 205539741, 77766579, 48631759209)
  | 49 => (848106, 154684740, 62207160, 33010740798)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon false 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_46.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_47.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_48.symm | inr hi => subst hi; exact hpT_g4_2_49.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_46.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_47.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_48.symm | inr hi => subst hi; exact hst_g4_2_10_49.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_0 : statsWU 180 67 30 = (173755, 18430399, 7459623, 2287258399) := groupStats_180_67_30
private theorem hst_g4_2_11_5 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) := groupStats_273_84_41
private theorem hst_g4_2_11_12 : statsWU 264 114 55 = (698880, 111227480, 51083760, 20416428760) := groupStats_264_114_55
private theorem hst_g4_2_11_48 : statsWU 344 118 53 = (1019304, 204310161, 77488092, 48207554109) := groupStats_344_118_53
private theorem hst_g4_2_11_49 : statsWU 309 114 52 = (844767, 153649650, 61954827, 32689862898) := groupStats_309_114_52
private theorem hst_g4_2_11_50 : statsWU 372 118 56 = (1127574, 241912503, 86250766, 61502924133) := groupStats_372_118_56
private def ivs_g4_2_11 : List AQInterval := [⟨50, 368, 10, 1439177, 1605979, 0, 0, 0⟩, ⟨48, 341, 9, 1605980, 1695415, 939790799, 0, 0⟩, ⟨48, 348, 9, 1695416, 1832503, 21729940825, 16624554005, 0⟩, ⟨49, 319, 8, 1832504, 2011484, 0, 0, 0⟩, ⟨0, 186, 4, 2011485, 2286359, 15963395676, 15431139914, 0⟩, ⟨12, 284, 6, 2286360, 2703872, 44132912493, 42102784344, 0⟩, ⟨5, 232, 2, 2703873, 6000000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 12) || ((i == 48) || ((i == 49) || ((i == 50))))))
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (173755, 18430399, 7459623, 2287258399)
  | 5 => (428736, 67241174, 23363396, 12534686626)
  | 12 => (698880, 111227480, 51083760, 20416428760)
  | 48 => (1019304, 204310161, 77488092, 48207554109)
  | 49 => (844767, 153649650, 61954827, 32689862898)
  | 50 => (1127574, 241912503, 86250766, 61502924133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon false 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_48.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_49.symm | inr hi => subst hi; exact hpT_g4_2_50.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_11_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_11_48.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_11_49.symm | inr hi => subst hi; exact hst_g4_2_11_50.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_5 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) := groupStats_272_84_41
private theorem hst_g4_2_12_12 : statsWU 263 114 55 = (695520, 110340440, 50829100, 20182250200) := groupStats_263_114_55
private theorem hst_g4_2_12_33 : statsWU 348 114 55 = (981120, 197734040, 72475200, 47096623000) := groupStats_348_114_55
private theorem hst_g4_2_12_34 : statsWU 247 97 46 = (487578, 71539546, 30411068, 12212951504) := groupStats_247_97_46
private theorem hst_g4_2_12_48 : statsWU 343 118 53 = (1015740, 203084145, 77209605, 47785804605) := groupStats_343_118_53
private theorem hst_g4_2_12_49 : statsWU 308 114 52 = (841428, 152617899, 61702494, 32371051839) := groupStats_308_114_52
private def ivs_g4_2_12 : List AQInterval := [⟨33, 346, 9, 1570248, 1670442, 78082422673, 72756992766, 0⟩, ⟨48, 347, 9, 1670443, 1806523, 11259891128, 6208644532, 0⟩, ⟨49, 317, 8, 1806524, 1958269, 0, 0, 0⟩, ⟨34, 257, 6, 1958270, 2178172, 19266336088, 17756579209, 0⟩, ⟨12, 279, 6, 2178173, 2529532, 82164001849, 79415816751, 0⟩, ⟨12, 261, 4, 2529533, 3125372, 327501429537, 325740642799, 0⟩, ⟨5, 233, 2, 3125373, 6000000, 0, 0, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 5) || ((i == 12) || ((i == 33) || ((i == 34) || ((i == 48) || ((i == 49))))))
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (426888, 66736670, 23260237, 12396957034)
  | 12 => (695520, 110340440, 50829100, 20182250200)
  | 33 => (981120, 197734040, 72475200, 47096623000)
  | 34 => (487578, 71539546, 30411068, 12212951504)
  | 48 => (1015740, 203084145, 77209605, 47785804605)
  | 49 => (841428, 152617899, 61702494, 32371051839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon false 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_33.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_34.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_48.symm | inr hi => subst hi; exact hpT_g4_2_49.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_33.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_34.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_48.symm | inr hi => subst hi; exact hst_g4_2_12_49.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_5 : statsWU 271 84 41 = (425040, 66234014, 23157078, 12260234602) := groupStats_271_84_41
private theorem hst_g4_2_13_12 : statsWU 262 114 55 = (692160, 109456760, 50574440, 19949842360) := groupStats_262_114_55
private theorem hst_g4_2_13_34 : statsWU 246 97 46 = (485134, 70935878, 30253618, 12063845508) := groupStats_246_97_46
private theorem hst_g4_2_13_48 : statsWU 342 118 53 = (1012176, 201861693, 76931118, 47366503569) := groupStats_342_118_53
private theorem hst_g4_2_13_49 : statsWU 307 114 52 = (838089, 151589487, 61450161, 32054300943) := groupStats_307_114_52
private def ivs_g4_2_13 : List AQInterval := [⟨48, 353, 9, 1701319, 1888745, 14779644798, 9615729157, 0⟩, ⟨49, 323, 8, 1888746, 2073372, 6564191772, 2899620221, 0⟩, ⟨34, 263, 6, 2073373, 2330626, 36270701292, 34787461700, 0⟩, ⟨12, 286, 6, 2330627, 2747717, 39047009532, 37048198354, 0⟩, ⟨12, 250, 3, 2747718, 3738842, 434856065419, 433833868194, 0⟩, ⟨5, 279, 3, 3738843, 6000000, 0, 0, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 5) || ((i == 12) || ((i == 34) || ((i == 48) || ((i == 49)))))
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (425040, 66234014, 23157078, 12260234602)
  | 12 => (692160, 109456760, 50574440, 19949842360)
  | 34 => (485134, 70935878, 30253618, 12063845508)
  | 48 => (1012176, 201861693, 76931118, 47366503569)
  | 49 => (838089, 151589487, 61450161, 32054300943)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon false 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_12.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_34.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_48.symm | inr hi => subst hi; exact hpT_g4_2_49.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_13_12.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_13_34.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_13_48.symm | inr hi => subst hi; exact hst_g4_2_13_49.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_5 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) := groupStats_270_84_41
private theorem hst_g4_2_14_11 : statsWU 289 114 55 = (782880, 134495480, 57450260, 26866032760) := groupStats_289_114_55
private theorem hst_g4_2_14_12 : statsWU 261 114 55 = (688800, 108576440, 50319780, 19719198520) := groupStats_261_114_55
private theorem hst_g4_2_14_49 : statsWU 306 114 52 = (834750, 150564414, 61197828, 31739603532) := groupStats_306_114_52
private def ivs_g4_2_14 : List AQInterval := [⟨49, 324, 8, 1832390, 2079235, 7124641869, 3450932450, 0⟩, ⟨11, 308, 7, 2079236, 2334046, 48673717769, 45851251097, 0⟩, ⟨12, 286, 6, 2334047, 2746645, 22821248240, 20831760388, 0⟩, ⟨12, 266, 4, 2746646, 3383052, 239746619752, 238128194907, 0⟩, ⟨5, 236, 2, 3383053, 6000000, 0, 0, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12) || ((i == 49))))
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (423192, 65733206, 23053919, 12124515634)
  | 11 => (782880, 134495480, 57450260, 26866032760)
  | 12 => (688800, 108576440, 50319780, 19719198520)
  | 49 => (834750, 150564414, 61197828, 31739603532)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon false 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_12.symm | inr hi => subst hi; exact hpT_g4_2_49.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_14_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_14_12.symm | inr hi => subst hi; exact hst_g4_2_14_49.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_0 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) := groupStats_176_67_30
private theorem hst_g4_2_15_5 : statsWU 269 84 41 = (421344, 65234246, 22950760, 11989796434) := groupStats_269_84_41
private theorem hst_g4_2_15_13 : statsWU 202 76 34 = (248325, 29606360, 12094495, 4124798650) := groupStats_202_76_34
private theorem hst_g4_2_15_20 : statsWU 208 79 36 = (275946, 33924264, 13988886, 4869021586) := groupStats_208_79_36
private theorem hst_g4_2_15_36 : statsWU 290 96 45 = (581256, 97752070, 36077915, 19415801210) := groupStats_290_96_45
private def ivs_g4_2_15 : List AQInterval := [⟨36, 302, 7, 1963461, 2047815, 0, 0, 0⟩, ⟨20, 222, 5, 2047816, 2234874, 7449405157, 6702776197, 0⟩, ⟨0, 192, 4, 2234875, 2511051, 5693651787, 5326078206, 0⟩, ⟨13, 218, 4, 2511052, 2931140, 20975021614, 20416086529, 0⟩, ⟨0, 192, 3, 2931141, 3597809, 5193826124, 4905393708, 0⟩, ⟨5, 238, 2, 3597810, 6000000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36)))))
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169043, 17589307, 7250931, 2137117587)
  | 5 => (421344, 65234246, 22950760, 11989796434)
  | 13 => (248325, 29606360, 12094495, 4124798650)
  | 20 => (275946, 33924264, 13988886, 4869021586)
  | 36 => (581256, 97752070, 36077915, 19415801210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon false 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_20.symm | inr hi => subst hi; exact hpT_g4_2_36.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_15_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_15_20.symm | inr hi => subst hi; exact hst_g4_2_15_36.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_0 : statsWU 175 67 30 = (167865, 17381979, 7198758, 2100627859) := groupStats_175_67_30
private theorem hst_g4_2_16_5 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) := groupStats_268_84_41
private theorem hst_g4_2_16_13 : statsWU 201 76 34 = (246820, 29302350, 12018860, 4063388630) := groupStats_201_76_34
private theorem hst_g4_2_16_20 : statsWU 207 79 36 = (274318, 33585640, 13903712, 4798587794) := groupStats_207_79_36
private def ivs_g4_2_16 : List AQInterval := [⟨20, 226, 5, 2094532, 2332792, 9880249221, 9144737867, 0⟩, ⟨13, 211, 4, 2332793, 2585927, 30478877547, 29759050484, 0⟩, ⟨20, 224, 4, 2585928, 3025811, 24325940817, 23367734322, 0⟩, ⟨0, 194, 3, 3025812, 3712683, 0, 0, 0⟩, ⟨5, 239, 2, 3712684, 6000000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20))))
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167865, 17381979, 7198758, 2100627859)
  | 5 => (419496, 64737134, 22847601, 11856073306)
  | 13 => (246820, 29302350, 12018860, 4063388630)
  | 20 => (274318, 33585640, 13903712, 4798587794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon false 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_13.symm | inr hi => subst hi; exact hpT_g4_2_20.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_16_13.symm | inr hi => subst hi; exact hst_g4_2_16_20.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_0 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) := groupStats_174_67_30
private def ivs_g4_2_17 : List AQInterval := [⟨0, 193, 4, 2225603, 2505307, 5808401188, 5434346904, 0⟩, ⟨0, 198, 4, 2505308, 2695209, 0, 0, 0⟩, ⟨0, 186, 3, 2695210, 3170217, 26501974278, 26030276724, 0⟩, ⟨0, 197, 3, 3170218, 3851973, 0, 0, 0⟩, ⟨0, 191, 2, 3851974, 6000000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166687, 17175829, 7146585, 2064551609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon false 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_17_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_0 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) := groupStats_173_67_30
private def ivs_g4_2_18 : List AQInterval := [⟨0, 197, 4, 2356674, 2625177, 0, 0, 0⟩, ⟨0, 183, 3, 2625178, 2959749, 28629490358, 28285280055, 0⟩, ⟨0, 193, 3, 2959750, 3577896, 17487493283, 17014337163, 0⟩, ⟨0, 182, 2, 3577897, 4757444, 47052966544, 46853826093, 0⟩, ⟨0, 192, 2, 4757445, 6000000, 0, 0, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165509, 16970857, 7094412, 2028886481)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon false 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_18_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_0 : statsWU 172 67 30 = (164331, 16767063, 7042239, 1993630119) := groupStats_172_67_30
private theorem hst_g4_2_19_5 : statsWU 265 84 41 = (413952, 63256886, 22538124, 11460843394) := groupStats_265_84_41
private theorem hst_g4_2_19_13 : statsWU 198 76 34 = (242305, 28399350, 11791955, 3882785620) := groupStats_198_76_34
private def ivs_g4_2_19 : List AQInterval := [⟨13, 219, 4, 2487745, 2922480, 22897272251, 22331788979, 0⟩, ⟨0, 192, 3, 2922481, 3502198, 20115084938, 19695270520, 0⟩, ⟨0, 180, 2, 3502199, 4420918, 63536001019, 63254376967, 0⟩, ⟨5, 290, 3, 4420919, 6000000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13)))
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164331, 16767063, 7042239, 1993630119)
  | 5 => (413952, 63256886, 22538124, 11460843394)
  | 13 => (242305, 28399350, 11791955, 3882785620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon false 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_19_5.symm | inr hi => subst hi; exact hst_g4_2_19_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_0 : statsWU 171 67 30 = (163153, 16564447, 6990066, 1958780167) := groupStats_171_67_30
private theorem hst_g4_2_20_5 : statsWU 264 84 41 = (412104, 62767166, 22434965, 11331067594) := groupStats_264_84_41
private theorem hst_g4_2_20_20 : statsWU 203 79 36 = (267806, 32247424, 13563016, 4523576266) := groupStats_203_79_36
private def ivs_g4_2_20 : List AQInterval := [⟨20, 227, 4, 2618816, 3119813, 18192108148, 17567266828, 0⟩, ⟨0, 196, 3, 3119814, 3775956, 567609007, 278459009, 0⟩, ⟨0, 184, 2, 3775957, 4921338, 35355644944, 35158379555, 0⟩, ⟨5, 292, 3, 4921339, 6000000, 0, 0, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20)))
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (163153, 16564447, 6990066, 1958780167)
  | 5 => (412104, 62767166, 22434965, 11331067594)
  | 20 => (267806, 32247424, 13563016, 4523576266)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon false 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_20.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_20_5.symm | inr hi => subst hi; exact hst_g4_2_20_20.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_0 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) := groupStats_170_67_30
private def ivs_g4_2_21 : List AQInterval := [⟨0, 187, 3, 2749887, 3165179, 28336187831, 27777883719, 0⟩, ⟨0, 197, 3, 3165180, 3814976, 0, 0, 0⟩, ⟨0, 185, 2, 3814977, 4912501, 43797040582, 43526706247, 0⟩, ⟨0, 195, 2, 4912502, 6000000, 0, 0, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161975, 16363009, 6937893, 1924334269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon false 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_21_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_0 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) := groupStats_169_67_30
private def ivs_g4_2_22 : List AQInterval := [⟨0, 192, 3, 2880958, 3459756, 20795050245, 20403916349, 0⟩, ⟨0, 203, 3, 3459757, 4071528, 0, 0, 0⟩, ⟨0, 189, 2, 4071529, 5308716, 27168255040, 26943044268, 0⟩, ⟨0, 196, 2, 5308717, 6000000, 0, 0, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160797, 16162749, 6885720, 1890290069)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon false 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_22_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_0 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) := groupStats_168_67_30
private def ivs_g4_2_23 : List AQInterval := [⟨0, 196, 3, 3012029, 3686407, 11916128971, 11544520350, 0⟩, ⟨0, 181, 2, 3686408, 4563219, 43835795733, 43479105201, 0⟩, ⟨0, 197, 2, 4563220, 6000000, 2469799355, 2278481030, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159619, 15963667, 6833547, 1856645211)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon false 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_23_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_0 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) := groupStats_167_67_30
private def ivs_g4_2_24 : List AQInterval := [⟨0, 200, 3, 3143100, 3880579, 6429259992, 6136622477, 0⟩, ⟨0, 185, 2, 3880580, 4932959, 35610149643, 35337047582, 0⟩, ⟨0, 197, 2, 4932960, 6000000, 0, 0, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158441, 15765763, 6781374, 1823397339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon false 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_0 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) := groupStats_166_67_30
private def ivs_g4_2_25 : List AQInterval := [⟨0, 203, 3, 3274171, 4020192, 0, 0, 0⟩, ⟨0, 187, 2, 4020193, 5146907, 24717044905, 24474572707, 0⟩, ⟨0, 197, 2, 5146908, 6000000, 0, 0, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157263, 15569037, 6729201, 1790544097)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon false 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_0 : statsWU 165 67 30 = (156085, 15373489, 6677028, 1758083129) := groupStats_165_67_30
private def ivs_g4_2_26 : List AQInterval := [⟨0, 206, 3, 3405242, 4100272, 0, 0, 0⟩, ⟨0, 188, 2, 4100273, 5256761, 17990294565, 17776574076, 0⟩, ⟨0, 198, 2, 5256762, 6000000, 0, 0, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156085, 15373489, 6677028, 1758083129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon false 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_0 : statsWU 164 67 30 = (154907, 15179119, 6624855, 1726012079) := groupStats_164_67_30
private def ivs_g4_2_27 : List AQInterval := [⟨0, 208, 3, 3536313, 4102364, 0, 0, 0⟩, ⟨0, 188, 2, 4102365, 5242238, 19074889210, 18860913674, 0⟩, ⟨0, 198, 2, 5242239, 6000000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154907, 15179119, 6624855, 1726012079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon false 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_0 : statsWU 163 67 30 = (153729, 14985927, 6572682, 1694328591) := groupStats_163_67_30
private def ivs_g4_2_28 : List AQInterval := [⟨0, 179, 2, 3667384, 4203097, 57068613192, 56347061078, 0⟩, ⟨0, 190, 2, 4203098, 5385584, 17905445785, 17685626453, 0⟩, ⟨0, 198, 2, 5385585, 6000000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153729, 14985927, 6572682, 1694328591)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon false 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_29_0 : statsWU 162 67 30 = (152551, 14793913, 6520509, 1663030309) := groupStats_162_67_30
private def ivs_g4_2_29 : List AQInterval := [⟨0, 182, 2, 3798455, 4594677, 40981943934, 40692344639, 0⟩, ⟨0, 197, 2, 4594678, 5909318, 9080709148, 8857512554, 0⟩, ⟨0, 198, 2, 5909319, 6000000, 0, 0, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152551, 14793913, 6520509, 1663030309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_29 : checkProfileCanon false 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_30_0 : statsWU 161 67 30 = (151373, 14603077, 6468336, 1632114877) := groupStats_161_67_30
private def ivs_g4_2_30 : List AQInterval := [⟨0, 186, 2, 3929526, 4908477, 40011512135, 39589280339, 0⟩, ⟨0, 198, 2, 4908478, 6000000, 0, 0, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151373, 14603077, 6468336, 1632114877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_30 : checkProfileCanon false 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_31_0 : statsWU 160 67 30 = (150195, 14413419, 6416163, 1601579939) := groupStats_160_67_30
private def ivs_g4_2_31 : List AQInterval := [⟨0, 189, 2, 4060597, 5167048, 33369036584, 33033252060, 0⟩, ⟨0, 198, 2, 5167049, 6000000, 0, 0, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150195, 14413419, 6416163, 1601579939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_31 : checkProfileCanon false 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_32_0 : statsWU 159 67 30 = (149017, 14224939, 6363990, 1571423139) := groupStats_159_67_30
private def ivs_g4_2_32 : List AQInterval := [⟨0, 192, 2, 4191668, 5399801, 28414034467, 28099115330, 0⟩, ⟨0, 198, 2, 5399802, 6000000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149017, 14224939, 6363990, 1571423139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_32 : checkProfileCanon false 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_33_0 : statsWU 158 67 30 = (147839, 14037637, 6311817, 1541642121) := groupStats_158_67_30
private def ivs_g4_2_33 : List AQInterval := [⟨0, 194, 2, 4322739, 5612732, 17235999058, 16971806176, 0⟩, ⟨0, 198, 2, 5612733, 6000000, 0, 0, 0⟩]
private def mask_g4_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147839, 14037637, 6311817, 1541642121)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_33 : checkProfileCanon false 33 4 2 ivs_g4_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_33) (mask := mask_g4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_34_0 : statsWU 157 67 30 = (146661, 13851513, 6259644, 1512234529) := groupStats_157_67_30
private def ivs_g4_2_34 : List AQInterval := [⟨0, 197, 2, 4453810, 5808296, 14697063795, 14469868405, 0⟩, ⟨0, 199, 2, 5808297, 6000000, 0, 0, 0⟩]
private def mask_g4_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146661, 13851513, 6259644, 1512234529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_34 : checkProfileCanon false 34 4 2 ivs_g4_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_34) (mask := mask_g4_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_35_0 : statsWU 156 67 30 = (145483, 13666567, 6207471, 1483198007) := groupStats_156_67_30
private def ivs_g4_2_35 : List AQInterval := [⟨0, 199, 2, 4584881, 5992739, 5824734441, 5601865086, 0⟩, ⟨0, 199, 2, 5992740, 6000000, 0, 0, 0⟩]
private def mask_g4_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145483, 13666567, 6207471, 1483198007)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_35 : checkProfileCanon false 35 4 2 ivs_g4_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_35) (mask := mask_g4_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_36_0 : statsWU 155 67 30 = (144305, 13482799, 6155298, 1454530199) := groupStats_155_67_30
private def ivs_g4_2_36 : List AQInterval := [⟨0, 199, 2, 4715952, 6000000, 0, 0, 0⟩]
private def mask_g4_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144305, 13482799, 6155298, 1454530199)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_36 : checkProfileCanon false 36 4 2 ivs_g4_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_36) (mask := mask_g4_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_37_0 : statsWU 154 67 30 = (143127, 13300209, 6103125, 1426228749) := groupStats_154_67_30
private def ivs_g4_2_37 : List AQInterval := [⟨0, 199, 2, 4847023, 6000000, 0, 0, 0⟩]
private def mask_g4_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143127, 13300209, 6103125, 1426228749)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_37 : checkProfileCanon false 37 4 2 ivs_g4_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_37) (mask := mask_g4_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_38_0 : statsWU 153 67 30 = (141949, 13118797, 6050952, 1398291301) := groupStats_153_67_30
private def ivs_g4_2_38 : List AQInterval := [⟨0, 200, 2, 4978094, 6000000, 0, 0, 0⟩]
private def mask_g4_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141949, 13118797, 6050952, 1398291301)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_38 : checkProfileCanon false 38 4 2 ivs_g4_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_38) (mask := mask_g4_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_39_0 : statsWU 152 67 30 = (140771, 12938563, 5998779, 1370715499) := groupStats_152_67_30
private def ivs_g4_2_39 : List AQInterval := [⟨0, 200, 2, 5109165, 6000000, 0, 0, 0⟩]
private def mask_g4_2_39 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140771, 12938563, 5998779, 1370715499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_39 : checkProfileCanon false 39 4 2 ivs_g4_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_39) (mask := mask_g4_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_39_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_40_0 : statsWU 151 67 30 = (139593, 12759507, 5946606, 1343498987) := groupStats_151_67_30
private def ivs_g4_2_40 : List AQInterval := [⟨0, 200, 2, 5240236, 6000000, 0, 0, 0⟩]
private def mask_g4_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139593, 12759507, 5946606, 1343498987)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_40 : checkProfileCanon false 40 4 2 ivs_g4_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_40) (mask := mask_g4_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_41_0 : statsWU 150 67 30 = (138415, 12581629, 5894433, 1316639409) := groupStats_150_67_30
private def ivs_g4_2_41 : List AQInterval := [⟨0, 201, 2, 5371307, 6000000, 0, 0, 0⟩]
private def mask_g4_2_41 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138415, 12581629, 5894433, 1316639409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_41 : checkProfileCanon false 41 4 2 ivs_g4_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_41) (mask := mask_g4_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_41_0.symm)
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
