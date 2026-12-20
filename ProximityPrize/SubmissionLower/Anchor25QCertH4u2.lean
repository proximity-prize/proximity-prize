import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g4_2_0 := baseRank_67_30
private abbrev pT_g4_2_0 := tailRank_67_30
private theorem hpT_g4_2_0 : buildWUTables 67 30 = (pB_g4_2_0, pT_g4_2_0) := rank_eq_67_30
private abbrev pB_g4_2_2 := baseRank_66_32
private abbrev pT_g4_2_2 := tailRank_66_32
private theorem hpT_g4_2_2 : buildWUTables 66 32 = (pB_g4_2_2, pT_g4_2_2) := rank_eq_66_32
private abbrev pB_g4_2_5 := baseRank_84_41
private abbrev pT_g4_2_5 := tailRank_84_41
private theorem hpT_g4_2_5 : buildWUTables 84 41 = (pB_g4_2_5, pT_g4_2_5) := rank_eq_84_41
private abbrev pB_g4_2_14 := baseRank_75_34
private abbrev pT_g4_2_14 := tailRank_75_34
private theorem hpT_g4_2_14 : buildWUTables 75 34 = (pB_g4_2_14, pT_g4_2_14) := rank_eq_75_34
private abbrev pB_g4_2_16 := baseRank_56_25
private abbrev pT_g4_2_16 := tailRank_56_25
private theorem hpT_g4_2_16 : buildWUTables 56 25 = (pB_g4_2_16, pT_g4_2_16) := rank_eq_56_25
private abbrev pB_g4_2_18 := baseRank_62_28
private abbrev pT_g4_2_18 := tailRank_62_28
private theorem hpT_g4_2_18 : buildWUTables 62 28 = (pB_g4_2_18, pT_g4_2_18) := rank_eq_62_28
private abbrev pB_g4_2_25 := baseRank_84_38
private abbrev pT_g4_2_25 := tailRank_84_38
private theorem hpT_g4_2_25 : buildWUTables 84 38 = (pB_g4_2_25, pT_g4_2_25) := rank_eq_84_38
private abbrev pB_g4_2_34 := baseRank_97_46
private abbrev pT_g4_2_34 := tailRank_97_46
private theorem hpT_g4_2_34 : buildWUTables 97 46 = (pB_g4_2_34, pT_g4_2_34) := rank_eq_97_46
private abbrev pB_g4_2_36 := baseRank_96_45
private abbrev pT_g4_2_36 := tailRank_96_45
private theorem hpT_g4_2_36 : buildWUTables 96 45 = (pB_g4_2_36, pT_g4_2_36) := rank_eq_96_45
private abbrev pB_g4_2_42 := baseRank_99_45
private abbrev pT_g4_2_42 := tailRank_99_45
private theorem hpT_g4_2_42 : buildWUTables 99 45 = (pB_g4_2_42, pT_g4_2_42) := rank_eq_99_45
private abbrev pB_g4_2_61 := baseRank_118_53
private abbrev pT_g4_2_61 := tailRank_118_53
private theorem hpT_g4_2_61 : buildWUTables 118 53 = (pB_g4_2_61, pT_g4_2_61) := rank_eq_118_53
private abbrev pB_g4_2_64 := baseRank_119_58
private abbrev pT_g4_2_64 := tailRank_119_58
private theorem hpT_g4_2_64 : buildWUTables 119 58 = (pB_g4_2_64, pT_g4_2_64) := rank_eq_119_58
private abbrev pB_g4_2_68 := baseRank_139_68
private abbrev pT_g4_2_68 := tailRank_139_68
private theorem hpT_g4_2_68 : buildWUTables 139 68 = (pB_g4_2_68, pT_g4_2_68) := rank_eq_139_68
private abbrev pB_g4_2_69 := baseRank_124_60
private abbrev pT_g4_2_69 := tailRank_124_60
private theorem hpT_g4_2_69 : buildWUTables 124 60 = (pB_g4_2_69, pT_g4_2_69) := rank_eq_124_60
private abbrev pB_g4_2_70 := baseRank_118_54
private abbrev pT_g4_2_70 := tailRank_118_54
private theorem hpT_g4_2_70 : buildWUTables 118 54 = (pB_g4_2_70, pT_g4_2_70) := rank_eq_118_54
private abbrev pB_g4_2_71 := baseRank_138_69
private abbrev pT_g4_2_71 := tailRank_138_69
private theorem hpT_g4_2_71 : buildWUTables 138 69 = (pB_g4_2_71, pT_g4_2_71) := rank_eq_138_69
private abbrev pB_g4_2_87 := baseRank_144_70
private abbrev pT_g4_2_87 := tailRank_144_70
private theorem hpT_g4_2_87 : buildWUTables 144 70 = (pB_g4_2_87, pT_g4_2_87) := rank_eq_144_70
private abbrev pB_g4_2_89 := baseRank_162_81
private abbrev pT_g4_2_89 := tailRank_162_81
private theorem hpT_g4_2_89 : buildWUTables 162 81 = (pB_g4_2_89, pT_g4_2_89) := rank_eq_162_81
private abbrev pB_g4_2_91 := baseRank_162_77
private abbrev pT_g4_2_91 := tailRank_162_77
private theorem hpT_g4_2_91 : buildWUTables 162 77 = (pB_g4_2_91, pT_g4_2_91) := rank_eq_162_77
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g4_2_0, pT_g4_2_0)
  | 2 => (pB_g4_2_2, pT_g4_2_2)
  | 5 => (pB_g4_2_5, pT_g4_2_5)
  | 14 => (pB_g4_2_14, pT_g4_2_14)
  | 16 => (pB_g4_2_16, pT_g4_2_16)
  | 18 => (pB_g4_2_18, pT_g4_2_18)
  | 25 => (pB_g4_2_25, pT_g4_2_25)
  | 34 => (pB_g4_2_34, pT_g4_2_34)
  | 36 => (pB_g4_2_36, pT_g4_2_36)
  | 42 => (pB_g4_2_42, pT_g4_2_42)
  | 61 => (pB_g4_2_61, pT_g4_2_61)
  | 64 => (pB_g4_2_64, pT_g4_2_64)
  | 68 => (pB_g4_2_68, pT_g4_2_68)
  | 69 => (pB_g4_2_69, pT_g4_2_69)
  | 70 => (pB_g4_2_70, pT_g4_2_70)
  | 71 => (pB_g4_2_71, pT_g4_2_71)
  | 87 => (pB_g4_2_87, pT_g4_2_87)
  | 89 => (pB_g4_2_89, pT_g4_2_89)
  | 91 => (pB_g4_2_91, pT_g4_2_91)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_14 : statsWU 272 75 34 = (346185, 53389175, 16819705, 9876678385) := groupStats_272_75_34
private def ivs_g4_2_2 : List AQInterval := [⟨14, 224, 9, 258709, 1079450, 10316702942, 7704519845, 0⟩, ⟨14, 190, 2, 1079451, 6950000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (346185, 53389175, 16819705, 9876678385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon true 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_2_14.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_14 : statsWU 271 75 34 = (344715, 52989335, 16746730, 9767921905) := groupStats_271_75_34
private def ivs_g4_2_3 : List AQInterval := [⟨14, 224, 9, 389780, 837844, 0, 0, 0⟩, ⟨14, 231, 7, 837845, 1806756, 29267818354, 27718787350, 0⟩, ⟨14, 240, 3, 1806757, 6950000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (344715, 52989335, 16746730, 9767921905)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon true 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_3_14.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_14 : statsWU 270 75 34 = (343245, 52590965, 16673755, 9659963635) := groupStats_270_75_34
private def ivs_g4_2_4 : List AQInterval := [⟨14, 230, 9, 520851, 585296, 0, 0, 0⟩, ⟨14, 230, 8, 585297, 1354027, 32469934970, 30975100406, 0⟩, ⟨14, 193, 2, 1354028, 6950000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (343245, 52590965, 16673755, 9659963635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon true 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_4_14.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_14 : statsWU 269 75 34 = (341775, 52194065, 16600780, 9552800635) := groupStats_269_75_34
private def ivs_g4_2_5 : List AQInterval := [⟨14, 235, 8, 651922, 1397460, 17402853728, 15934311917, 0⟩, ⟨14, 185, 1, 1397461, 6950000, 280353927764, 280390750053, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (341775, 52194065, 16600780, 9552800635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon true 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_5_14.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_0 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) := groupStats_185_67_30
private theorem hst_g4_2_6_2 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) := groupStats_253_66_32
private def ivs_g4_2_6 : List AQInterval := [⟨2, 222, 7, 782993, 1517612, 4739566105, 3781318903, 0⟩, ⟨0, 126, 1, 1517613, 6950000, 101121115494, 101219883007, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (179645, 19508269, 7720488, 2484520389)
  | 2 => (255255, 36390200, 10962501, 6251365120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon true 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_6_0.symm | inr hi => subst hi; exact hst_g4_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_0 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) := groupStats_184_67_30
private theorem hst_g4_2_7_5 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private theorem hst_g4_2_7_42 : statsWU 348 99 45 = (757735, 150058095, 48617055, 35542648075) := groupStats_348_99_45
private def ivs_g4_2_7 : List AQInterval := [⟨42, 319, 10, 914064, 1568174, 4811582169, 702533169, 0⟩, ⟨0, 143, 2, 1568175, 4573492, 121710105431, 121592425148, 0⟩, ⟨5, 314, 4, 4573493, 6950000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 42)))
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (178467, 19290339, 7668315, 2444203339)
  | 5 => (436128, 69277670, 23776032, 13095750514)
  | 42 => (757735, 150058095, 48617055, 35542648075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon true 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_42.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_7_5.symm | inr hi => subst hi; exact hst_g4_2_7_42.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_5 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private theorem hst_g4_2_8_16 : statsWU 183 56 25 = (129792, 13634192, 4682548, 1704587248) := groupStats_183_56_25
private theorem hst_g4_2_8_64 : statsWU 422 119 58 = (1329683, 319005035, 103005681, 91578525659) := groupStats_422_119_58
private theorem hst_g4_2_8_70 : statsWU 413 118 54 = (1269125, 298433850, 97144850, 83887217700) := groupStats_413_118_54
private def ivs_g4_2_8 : List AQInterval := [⟨64, 387, 12, 1045135, 1105579, 0, 0, 0⟩, ⟨70, 374, 11, 1105580, 1628262, 52739664036, 45353535862, 0⟩, ⟨16, 158, 3, 1628263, 3617693, 44792020162, 44480942997, 0⟩, ⟨5, 264, 3, 3617694, 6950000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 5) || ((i == 16) || ((i == 64) || ((i == 70))))
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (434280, 68765774, 23672873, 12953955322)
  | 16 => (129792, 13634192, 4682548, 1704587248)
  | 64 => (1329683, 319005035, 103005681, 91578525659)
  | 70 => (1269125, 298433850, 97144850, 83887217700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon true 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_64.symm | inr hi => subst hi; exact hpT_g4_2_70.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_16.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_8_64.symm | inr hi => subst hi; exact hst_g4_2_8_70.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_0 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) := groupStats_182_67_30
private theorem hst_g4_2_9_5 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private theorem hst_g4_2_9_64 : statsWU 421 119 58 = (1326025, 317461359, 102716168, 90927094387) := groupStats_421_119_58
private theorem hst_g4_2_9_71 : statsWU 457 138 69 = (1906100, 499303875, 171047205, 155604893675) := groupStats_457_138_69
private def ivs_g4_2_9 : List AQInterval := [⟨71, 428, 13, 1176206, 1282643, 0, 0, 0⟩, ⟨64, 392, 11, 1282644, 1808625, 0, 0, 0⟩, ⟨0, 144, 2, 1808626, 4678976, 103491354084, 103384381703, 0⟩, ⟨5, 319, 4, 4678977, 6950000, 0, 0, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 64) || ((i == 71))))
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (176111, 18858013, 7563969, 2364870929)
  | 5 => (432432, 68255726, 23569714, 12813182074)
  | 64 => (1326025, 317461359, 102716168, 90927094387)
  | 71 => (1906100, 499303875, 171047205, 155604893675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon true 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_64.symm | inr hi => subst hi; exact hpT_g4_2_71.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_9_64.symm | inr hi => subst hi; exact hst_g4_2_9_71.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_5 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private theorem hst_g4_2_10_16 : statsWU 181 56 25 = (128128, 13330512, 4621006, 1649165232) := groupStats_181_56_25
private theorem hst_g4_2_10_87 : statsWU 480 144 70 = (2177925, 598741225, 203913065, 195927540575) := groupStats_480_144_70
private def ivs_g4_2_10 : List AQInterval := [⟨87, 461, 13, 1307277, 1813324, 39229653813, 23752001916, 0⟩, ⟨16, 160, 3, 1813325, 3691207, 35927622877, 35559773256, 0⟩, ⟨5, 268, 3, 3691208, 6950000, 0, 0, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 5) || ((i == 16) || ((i == 87)))
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (430584, 67747526, 23466555, 12673427074)
  | 16 => (128128, 13330512, 4621006, 1649165232)
  | 87 => (2177925, 598741225, 203913065, 195927540575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon true 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => subst hi; exact hpT_g4_2_87.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_10_16.symm | inr hi => subst hi; exact hst_g4_2_10_87.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_5 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) := groupStats_273_84_41
private theorem hst_g4_2_11_16 : statsWU 180 56 25 = (127296, 13179920, 4590235, 1621908080) := groupStats_180_56_25
private theorem hst_g4_2_11_89 : statsWU 519 162 81 = (2951836, 881783679, 310778073, 312465219679) := groupStats_519_162_81
private def ivs_g4_2_11 : List AQInterval := [⟨89, 505, 14, 1438348, 1732121, 0, 0, 0⟩, ⟨16, 174, 4, 1732122, 3127556, 4879087900, 4359234358, 0⟩, ⟨5, 269, 3, 3127557, 6950000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 5) || ((i == 16) || ((i == 89)))
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (428736, 67241174, 23363396, 12534686626)
  | 16 => (127296, 13179920, 4590235, 1621908080)
  | 89 => (2951836, 881783679, 310778073, 312465219679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon true 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_16.symm | inr hi => subst hi; exact hpT_g4_2_89.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_11_16.symm | inr hi => subst hi; exact hst_g4_2_11_89.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_5 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) := groupStats_272_84_41
private theorem hst_g4_2_12_18 : statsWU 179 62 28 = (151235, 15792385, 6026055, 1941825935) := groupStats_179_62_28
private theorem hst_g4_2_12_91 : statsWU 508 162 77 = (2871024, 841749467, 301707354, 292225025131) := groupStats_508_162_77
private def ivs_g4_2_12 : List AQInterval := [⟨91, 496, 13, 1569419, 1824156, 251998075787, 229272206423, 0⟩, ⟨18, 176, 4, 1824157, 3214494, 14783868905, 14476072712, 0⟩, ⟨5, 271, 3, 3214495, 6950000, 0, 0, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 5) || ((i == 18) || ((i == 91)))
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (426888, 66736670, 23260237, 12396957034)
  | 18 => (151235, 15792385, 6026055, 1941825935)
  | 91 => (2871024, 841749467, 301707354, 292225025131)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon true 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_18.symm | inr hi => subst hi; exact hpT_g4_2_91.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_12_18.symm | inr hi => subst hi; exact hst_g4_2_12_91.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_0 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) := groupStats_178_67_30
private theorem hst_g4_2_13_5 : statsWU 271 84 41 = (425040, 66234014, 23157078, 12260234602) := groupStats_271_84_41
private theorem hst_g4_2_13_68 : statsWU 427 139 68 = (1781028, 440082000, 160595706, 128552268564) := groupStats_427_139_68
private def ivs_g4_2_13 : List AQInterval := [⟨68, 430, 11, 1700490, 2245745, 25299126216, 14210339091, 0⟩, ⟨0, 147, 2, 2245746, 4831959, 83353309038, 83197884882, 0⟩, ⟨5, 329, 4, 4831960, 6950000, 0, 0, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 68)))
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171399, 18007497, 7355277, 2211346901)
  | 5 => (425040, 66234014, 23157078, 12260234602)
  | 68 => (1781028, 440082000, 160595706, 128552268564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon true 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_68.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_13_5.symm | inr hi => subst hi; exact hst_g4_2_13_68.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_0 : statsWU 177 67 30 = (170221, 17797813, 7303104, 2174023149) := groupStats_177_67_30
private theorem hst_g4_2_14_5 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) := groupStats_270_84_41
private theorem hst_g4_2_14_69 : statsWU 346 124 60 = (1130025, 229212685, 90558770, 54514455905) := groupStats_346_124_60
private def ivs_g4_2_14 : List AQInterval := [⟨69, 360, 9, 1831561, 2429301, 0, 0, 0⟩, ⟨0, 153, 2, 2429302, 5428064, 70088764637, 69923603064, 0⟩, ⟨5, 332, 4, 5428065, 6950000, 0, 0, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 69)))
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170221, 17797813, 7303104, 2174023149)
  | 5 => (423192, 65733206, 23053919, 12124515634)
  | 69 => (1130025, 229212685, 90558770, 54514455905)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon true 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_69.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_2_14_5.symm | inr hi => subst hi; exact hst_g4_2_14_69.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_0 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) := groupStats_176_67_30
private theorem hst_g4_2_15_61 : statsWU 321 118 53 = (937332, 177013485, 71082891, 39114154233) := groupStats_321_118_53
private def ivs_g4_2_15 : List AQInterval := [⟨61, 338, 8, 1962632, 2794950, 0, 0, 0⟩, ⟨0, 133, 1, 2794951, 6950000, 59534179362, 59535037170, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 0) || ((i == 61))
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169043, 17589307, 7250931, 2137117587)
  | 61 => (937332, 177013485, 71082891, 39114154233)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon true 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_0.symm | inr hi => subst hi; exact hpT_g4_2_61.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_15_0.symm | inr hi => subst hi; exact hst_g4_2_15_61.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_5 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) := groupStats_268_84_41
private theorem hst_g4_2_16_34 : statsWU 243 97 46 = (477802, 69139538, 29781268, 11623737320) := groupStats_243_97_46
private def ivs_g4_2_16 : List AQInterval := [⟨34, 264, 6, 2093703, 3135247, 16244885023, 14807053183, 0⟩, ⟨5, 203, 1, 3135248, 6950000, 397274997083, 397130359626, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 5) || ((i == 34))
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (419496, 64737134, 22847601, 11856073306)
  | 34 => (477802, 69139538, 29781268, 11623737320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon true 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_34.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_16_5.symm | inr hi => subst hi; exact hst_g4_2_16_34.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_5 : statsWU 267 84 41 = (417648, 64241870, 22744442, 11723342554) := groupStats_267_84_41
private theorem hst_g4_2_17_25 : statsWU 222 84 38 = (331773, 43509310, 17880421, 6662920784) := groupStats_222_84_38
private def ivs_g4_2_17 : List AQInterval := [⟨25, 240, 5, 2224774, 3456599, 21002236194, 20073869346, 0⟩, ⟨5, 227, 2, 3456600, 6950000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (417648, 64241870, 22744442, 11723342554)
  | 25 => (331773, 43509310, 17880421, 6662920784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon true 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_2_5.symm | inr hi => subst hi; exact hpT_g4_2_25.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_2_17_5.symm | inr hi => subst hi; exact hst_g4_2_17_25.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_0 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) := groupStats_173_67_30
private def ivs_g4_2_18 : List AQInterval := [⟨0, 194, 4, 2355845, 3580894, 0, 0, 0⟩, ⟨0, 167, 2, 3580895, 6950000, 0, 0, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165509, 16970857, 7094412, 2028886481)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon true 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_18_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_36 : statsWU 286 96 45 = (571688, 94991702, 35468231, 18619423082) := groupStats_286_96_45
private def ivs_g4_2_19 : List AQInterval := [⟨36, 307, 6, 2486916, 3094105, 0, 0, 0⟩, ⟨36, 287, 4, 3094106, 4222841, 152422008288, 149074174602, 0⟩, ⟨36, 293, 3, 4222842, 6950000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 36)
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (571688, 94991702, 35468231, 18619423082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon true 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_36.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_19_36.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_36 : statsWU 285 96 45 = (569296, 94307590, 35315810, 18423767050) := groupStats_285_96_45
private def ivs_g4_2_20 : List AQInterval := [⟨36, 315, 6, 2617987, 3218037, 0, 0, 0⟩, ⟨36, 290, 4, 3218038, 4396380, 107486247177, 105875350191, 0⟩, ⟨36, 295, 3, 4396381, 6950000, 0, 0, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 36)
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (569296, 94307590, 35315810, 18423767050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon true 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_36.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_20_36.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_0 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) := groupStats_170_67_30
private def ivs_g4_2_21 : List AQInterval := [⟨0, 185, 3, 2749058, 4744885, 24476185593, 23938206686, 0⟩, ⟨0, 171, 2, 4744886, 6950000, 0, 0, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161975, 16363009, 6937893, 1924334269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon true 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_21_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_0 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) := groupStats_169_67_30
private def ivs_g4_2_22 : List AQInterval := [⟨0, 189, 3, 2880129, 5014741, 9458784667, 9081870867, 0⟩, ⟨0, 174, 2, 5014742, 6950000, 0, 0, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160797, 16162749, 6885720, 1890290069)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon true 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_22_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_0 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) := groupStats_168_67_30
private def ivs_g4_2_23 : List AQInterval := [⟨0, 194, 3, 3011200, 5231164, 4599950728, 4312457473, 0⟩, ⟨0, 176, 2, 5231165, 6950000, 0, 0, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159619, 15963667, 6833547, 1856645211)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon true 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_23_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_0 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) := groupStats_167_67_30
private def ivs_g4_2_24 : List AQInterval := [⟨0, 199, 3, 3142271, 5384912, 4190031943, 3897807889, 0⟩, ⟨0, 178, 2, 5384913, 6950000, 0, 0, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158441, 15765763, 6781374, 1823397339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon true 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_0 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) := groupStats_166_67_30
private def ivs_g4_2_25 : List AQInterval := [⟨0, 202, 3, 3273342, 5467508, 0, 0, 0⟩, ⟨0, 179, 2, 5467509, 6950000, 0, 0, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157263, 15569037, 6729201, 1790544097)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon true 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_0 : statsWU 165 67 30 = (156085, 15373489, 6677028, 1758083129) := groupStats_165_67_30
private def ivs_g4_2_26 : List AQInterval := [⟨0, 206, 3, 3404413, 5508208, 0, 0, 0⟩, ⟨0, 179, 2, 5508209, 6950000, 0, 0, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156085, 15373489, 6677028, 1758083129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon true 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_0 : statsWU 164 67 30 = (154907, 15179119, 6624855, 1726012079) := groupStats_164_67_30
private def ivs_g4_2_27 : List AQInterval := [⟨0, 171, 2, 3535484, 6297237, 46362960845, 45570974046, 0⟩, ⟨0, 188, 2, 6297238, 6950000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154907, 15179119, 6624855, 1726012079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon true 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_0 : statsWU 163 67 30 = (153729, 14985927, 6572682, 1694328591) := groupStats_163_67_30
private def ivs_g4_2_28 : List AQInterval := [⟨0, 177, 2, 3666555, 6713200, 43742261916, 43455970113, 0⟩, ⟨0, 193, 2, 6713201, 6950000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153729, 14985927, 6572682, 1694328591)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon true 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_29_0 : statsWU 162 67 30 = (152551, 14793913, 6520509, 1663030309) := groupStats_162_67_30
private def ivs_g4_2_29 : List AQInterval := [⟨0, 177, 2, 3797626, 6950000, 19383191659, 19192330140, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152551, 14793913, 6520509, 1663030309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_29 : checkProfileCanon true 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_30_0 : statsWU 161 67 30 = (151373, 14603077, 6468336, 1632114877) := groupStats_161_67_30
private def ivs_g4_2_30 : List AQInterval := [⟨0, 176, 2, 3928697, 6950000, 0, 0, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151373, 14603077, 6468336, 1632114877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_30 : checkProfileCanon true 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_31_0 : statsWU 160 67 30 = (150195, 14413419, 6416163, 1601579939) := groupStats_160_67_30
private def ivs_g4_2_31 : List AQInterval := [⟨0, 176, 2, 4059768, 6950000, 0, 0, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150195, 14413419, 6416163, 1601579939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_31 : checkProfileCanon true 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_32_0 : statsWU 159 67 30 = (149017, 14224939, 6363990, 1571423139) := groupStats_159_67_30
private def ivs_g4_2_32 : List AQInterval := [⟨0, 177, 2, 4190839, 6950000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149017, 14224939, 6363990, 1571423139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_32 : checkProfileCanon true 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_33_0 : statsWU 158 67 30 = (147839, 14037637, 6311817, 1541642121) := groupStats_158_67_30
private def ivs_g4_2_33 : List AQInterval := [⟨0, 178, 2, 4321910, 6950000, 0, 0, 0⟩]
private def mask_g4_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147839, 14037637, 6311817, 1541642121)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_33 : checkProfileCanon true 33 4 2 ivs_g4_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_33) (mask := mask_g4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_34_0 : statsWU 157 67 30 = (146661, 13851513, 6259644, 1512234529) := groupStats_157_67_30
private def ivs_g4_2_34 : List AQInterval := [⟨0, 179, 2, 4452981, 6950000, 0, 0, 0⟩]
private def mask_g4_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146661, 13851513, 6259644, 1512234529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_34 : checkProfileCanon true 34 4 2 ivs_g4_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_34) (mask := mask_g4_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_35_0 : statsWU 156 67 30 = (145483, 13666567, 6207471, 1483198007) := groupStats_156_67_30
private def ivs_g4_2_35 : List AQInterval := [⟨0, 180, 2, 4584052, 6950000, 0, 0, 0⟩]
private def mask_g4_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145483, 13666567, 6207471, 1483198007)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_35 : checkProfileCanon true 35 4 2 ivs_g4_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_35) (mask := mask_g4_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_36_0 : statsWU 155 67 30 = (144305, 13482799, 6155298, 1454530199) := groupStats_155_67_30
private def ivs_g4_2_36 : List AQInterval := [⟨0, 181, 2, 4715123, 6950000, 0, 0, 0⟩]
private def mask_g4_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144305, 13482799, 6155298, 1454530199)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_36 : checkProfileCanon true 36 4 2 ivs_g4_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_36) (mask := mask_g4_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_37_0 : statsWU 154 67 30 = (143127, 13300209, 6103125, 1426228749) := groupStats_154_67_30
private def ivs_g4_2_37 : List AQInterval := [⟨0, 182, 2, 4846194, 6950000, 0, 0, 0⟩]
private def mask_g4_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143127, 13300209, 6103125, 1426228749)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_37 : checkProfileCanon true 37 4 2 ivs_g4_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_37) (mask := mask_g4_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_38_0 : statsWU 153 67 30 = (141949, 13118797, 6050952, 1398291301) := groupStats_153_67_30
private def ivs_g4_2_38 : List AQInterval := [⟨0, 184, 2, 4977265, 6950000, 0, 0, 0⟩]
private def mask_g4_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141949, 13118797, 6050952, 1398291301)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_38 : checkProfileCanon true 38 4 2 ivs_g4_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_38) (mask := mask_g4_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_39_0 : statsWU 152 67 30 = (140771, 12938563, 5998779, 1370715499) := groupStats_152_67_30
private def ivs_g4_2_39 : List AQInterval := [⟨0, 185, 2, 5108336, 6950000, 0, 0, 0⟩]
private def mask_g4_2_39 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140771, 12938563, 5998779, 1370715499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_39 : checkProfileCanon true 39 4 2 ivs_g4_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_39) (mask := mask_g4_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_39_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_40_0 : statsWU 151 67 30 = (139593, 12759507, 5946606, 1343498987) := groupStats_151_67_30
private def ivs_g4_2_40 : List AQInterval := [⟨0, 187, 2, 5239407, 6950000, 0, 0, 0⟩]
private def mask_g4_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139593, 12759507, 5946606, 1343498987)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_40 : checkProfileCanon true 40 4 2 ivs_g4_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_40) (mask := mask_g4_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_41_0 : statsWU 150 67 30 = (138415, 12581629, 5894433, 1316639409) := groupStats_150_67_30
private def ivs_g4_2_41 : List AQInterval := [⟨0, 188, 2, 5370478, 6950000, 0, 0, 0⟩]
private def mask_g4_2_41 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138415, 12581629, 5894433, 1316639409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_41 : checkProfileCanon true 41 4 2 ivs_g4_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_41) (mask := mask_g4_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_41_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_42_0 : statsWU 149 67 30 = (137237, 12404929, 5842260, 1290134409) := groupStats_149_67_30
private def ivs_g4_2_42 : List AQInterval := [⟨0, 191, 2, 5501549, 6950000, 0, 0, 0⟩]
private def mask_g4_2_42 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137237, 12404929, 5842260, 1290134409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_42 : checkProfileCanon true 42 4 2 ivs_g4_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_42) (mask := mask_g4_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_42_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_43_0 : statsWU 148 67 30 = (136059, 12229407, 5790087, 1263981631) := groupStats_148_67_30
private def ivs_g4_2_43 : List AQInterval := [⟨0, 197, 2, 5632620, 6950000, 0, 0, 0⟩]
private def mask_g4_2_43 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136059, 12229407, 5790087, 1263981631)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_43 : checkProfileCanon true 43 4 2 ivs_g4_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_43) (mask := mask_g4_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_43_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_44_0 : statsWU 147 67 30 = (134881, 12055063, 5737914, 1238178719) := groupStats_147_67_30
private def ivs_g4_2_44 : List AQInterval := [⟨0, 150, 1, 5763691, 6950000, 0, 0, 0⟩]
private def mask_g4_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (134881, 12055063, 5737914, 1238178719)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_44 : checkProfileCanon true 44 4 2 ivs_g4_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_44) (mask := mask_g4_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_45_0 : statsWU 146 67 30 = (133703, 11881897, 5685741, 1212723317) := groupStats_146_67_30
private def ivs_g4_2_45 : List AQInterval := [⟨0, 150, 1, 5894762, 6950000, 0, 0, 0⟩]
private def mask_g4_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (133703, 11881897, 5685741, 1212723317)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_45 : checkProfileCanon true 45 4 2 ivs_g4_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_45) (mask := mask_g4_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_46_0 : statsWU 145 67 30 = (132525, 11709909, 5633568, 1187613069) := groupStats_145_67_30
private def ivs_g4_2_46 : List AQInterval := [⟨0, 151, 1, 6025833, 6950000, 0, 0, 0⟩]
private def mask_g4_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (132525, 11709909, 5633568, 1187613069)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_46 : checkProfileCanon true 46 4 2 ivs_g4_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_46) (mask := mask_g4_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_47_0 : statsWU 144 67 30 = (131347, 11539099, 5581395, 1162845619) := groupStats_144_67_30
private def ivs_g4_2_47 : List AQInterval := [⟨0, 152, 1, 6156904, 6950000, 0, 0, 0⟩]
private def mask_g4_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (131347, 11539099, 5581395, 1162845619)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_47 : checkProfileCanon true 47 4 2 ivs_g4_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_47) (mask := mask_g4_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_48_0 : statsWU 143 67 30 = (130169, 11369467, 5529222, 1138418611) := groupStats_143_67_30
private def ivs_g4_2_48 : List AQInterval := [⟨0, 153, 1, 6287975, 6950000, 0, 0, 0⟩]
private def mask_g4_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g4_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130169, 11369467, 5529222, 1138418611)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_48 : checkProfileCanon true 48 4 2 ivs_g4_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_48) (mask := mask_g4_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_0.symm)
    (by intro i hi; unfold mask_g4_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g4_2_49_14 : statsWU 225 75 34 = (277095, 36185765, 13389880, 5580316735) := groupStats_225_75_34
private def ivs_g4_2_49 : List AQInterval := [⟨14, 249, 2, 6419046, 6950000, 14421691034, 15520262720, 0⟩]
private def mask_g4_2_49 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (277095, 36185765, 13389880, 5580316735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_49 : checkProfileCanon true 49 4 2 ivs_g4_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_49) (mask := mask_g4_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_49_14.symm)
    (by decide +kernel)

private theorem hst_g4_2_50_14 : statsWU 224 75 34 = (275625, 35855015, 13316905, 5505897985) := groupStats_224_75_34
private def ivs_g4_2_50 : List AQInterval := [⟨14, 251, 2, 6550117, 6950000, 0, 0, 0⟩]
private def mask_g4_2_50 (i : Nat) : Bool := (i == 14)
private def pSt_g4_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (275625, 35855015, 13316905, 5505897985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_50 : checkProfileCanon true 50 4 2 ivs_g4_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_50) (mask := mask_g4_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_14.symm)
    (by intro i hi; unfold mask_g4_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_50_14.symm)
    (by decide +kernel)

theorem groupHi_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 2 ivs = true := by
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
  | 42 => exact ⟨ivs_g4_2_42, hpr_g4_2_42⟩
  | 43 => exact ⟨ivs_g4_2_43, hpr_g4_2_43⟩
  | 44 => exact ⟨ivs_g4_2_44, hpr_g4_2_44⟩
  | 45 => exact ⟨ivs_g4_2_45, hpr_g4_2_45⟩
  | 46 => exact ⟨ivs_g4_2_46, hpr_g4_2_46⟩
  | 47 => exact ⟨ivs_g4_2_47, hpr_g4_2_47⟩
  | 48 => exact ⟨ivs_g4_2_48, hpr_g4_2_48⟩
  | 49 => exact ⟨ivs_g4_2_49, hpr_g4_2_49⟩
  | 50 => exact ⟨ivs_g4_2_50, hpr_g4_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
