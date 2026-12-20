import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g4_1_0 := baseRank_67_31
private abbrev pT_g4_1_0 := tailRank_67_31
private theorem hpT_g4_1_0 : buildWUTables 67 31 = (pB_g4_1_0, pT_g4_1_0) := rank_eq_67_31
private abbrev pB_g4_1_2 := baseRank_66_33
private abbrev pT_g4_1_2 := tailRank_66_33
private theorem hpT_g4_1_2 : buildWUTables 66 33 = (pB_g4_1_2, pT_g4_1_2) := rank_eq_66_33
private abbrev pB_g4_1_3 := baseRank_51_24
private abbrev pT_g4_1_3 := tailRank_51_24
private theorem hpT_g4_1_3 : buildWUTables 51 24 = (pB_g4_1_3, pT_g4_1_3) := rank_eq_51_24
private abbrev pB_g4_1_5 := baseRank_84_42
private abbrev pT_g4_1_5 := tailRank_84_42
private theorem hpT_g4_1_5 : buildWUTables 84 42 = (pB_g4_1_5, pT_g4_1_5) := rank_eq_84_42
private abbrev pB_g4_1_14 := baseRank_75_35
private abbrev pT_g4_1_14 := tailRank_75_35
private theorem hpT_g4_1_14 : buildWUTables 75 35 = (pB_g4_1_14, pT_g4_1_14) := rank_eq_75_35
private abbrev pB_g4_1_15 := baseRank_61_28
private abbrev pT_g4_1_15 := tailRank_61_28
private theorem hpT_g4_1_15 : buildWUTables 61 28 = (pB_g4_1_15, pT_g4_1_15) := rank_eq_61_28
private abbrev pB_g4_1_18 := baseRank_62_29
private abbrev pT_g4_1_18 := tailRank_62_29
private theorem hpT_g4_1_18 : buildWUTables 62 29 = (pB_g4_1_18, pT_g4_1_18) := rank_eq_62_29
private abbrev pB_g4_1_20 := baseRank_79_37
private abbrev pT_g4_1_20 := tailRank_79_37
private theorem hpT_g4_1_20 : buildWUTables 79 37 = (pB_g4_1_20, pT_g4_1_20) := rank_eq_79_37
private abbrev pB_g4_1_34 := baseRank_97_47
private abbrev pT_g4_1_34 := tailRank_97_47
private theorem hpT_g4_1_34 : buildWUTables 97 47 = (pB_g4_1_34, pT_g4_1_34) := rank_eq_97_47
private abbrev pB_g4_1_55 := baseRank_67_30
private abbrev pT_g4_1_55 := tailRank_67_30
private theorem hpT_g4_1_55 : buildWUTables 67 30 = (pB_g4_1_55, pT_g4_1_55) := rank_eq_67_30
private abbrev pB_g4_1_63 := baseRank_131_61
private abbrev pT_g4_1_63 := tailRank_131_61
private theorem hpT_g4_1_63 : buildWUTables 131 61 = (pB_g4_1_63, pT_g4_1_63) := rank_eq_131_61
private abbrev pB_g4_1_64 := baseRank_119_59
private abbrev pT_g4_1_64 := tailRank_119_59
private theorem hpT_g4_1_64 : buildWUTables 119 59 = (pB_g4_1_64, pT_g4_1_64) := rank_eq_119_59
private abbrev pB_g4_1_65 := baseRank_100_49
private abbrev pT_g4_1_65 := tailRank_100_49
private theorem hpT_g4_1_65 : buildWUTables 100 49 = (pB_g4_1_65, pT_g4_1_65) := rank_eq_100_49
private abbrev pB_g4_1_66 := baseRank_138_68
private abbrev pT_g4_1_66 := tailRank_138_68
private theorem hpT_g4_1_66 : buildWUTables 138 68 = (pB_g4_1_66, pT_g4_1_66) := rank_eq_138_68
private abbrev pB_g4_1_67 := baseRank_144_69
private abbrev pT_g4_1_67 := tailRank_144_69
private theorem hpT_g4_1_67 : buildWUTables 144 69 = (pB_g4_1_67, pT_g4_1_67) := rank_eq_144_69
private abbrev pB_g4_1_68 := baseRank_139_69
private abbrev pT_g4_1_68 := tailRank_139_69
private theorem hpT_g4_1_68 : buildWUTables 139 69 = (pB_g4_1_68, pT_g4_1_68) := rank_eq_139_69
private abbrev pB_g4_1_69 := baseRank_124_61
private abbrev pT_g4_1_69 := tailRank_124_61
private theorem hpT_g4_1_69 : buildWUTables 124 61 = (pB_g4_1_69, pT_g4_1_69) := rank_eq_124_61
private abbrev pB_g4_1_86 := baseRank_71_33
private abbrev pT_g4_1_86 := tailRank_71_33
private theorem hpT_g4_1_86 : buildWUTables 71 33 = (pB_g4_1_86, pT_g4_1_86) := rank_eq_71_33
private abbrev pB_g4_1_88 := baseRank_162_80
private abbrev pT_g4_1_88 := tailRank_162_80
private theorem hpT_g4_1_88 : buildWUTables 162 80 = (pB_g4_1_88, pT_g4_1_88) := rank_eq_162_80
private abbrev pB_g4_1_90 := baseRank_162_80
private abbrev pT_g4_1_90 := tailRank_162_80
private theorem hpT_g4_1_90 : buildWUTables 162 80 = (pB_g4_1_90, pT_g4_1_90) := rank_eq_162_80
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g4_1_0, pT_g4_1_0)
  | 2 => (pB_g4_1_2, pT_g4_1_2)
  | 3 => (pB_g4_1_3, pT_g4_1_3)
  | 5 => (pB_g4_1_5, pT_g4_1_5)
  | 14 => (pB_g4_1_14, pT_g4_1_14)
  | 15 => (pB_g4_1_15, pT_g4_1_15)
  | 18 => (pB_g4_1_18, pT_g4_1_18)
  | 20 => (pB_g4_1_20, pT_g4_1_20)
  | 34 => (pB_g4_1_34, pT_g4_1_34)
  | 55 => (pB_g4_1_55, pT_g4_1_55)
  | 63 => (pB_g4_1_63, pT_g4_1_63)
  | 64 => (pB_g4_1_64, pT_g4_1_64)
  | 65 => (pB_g4_1_65, pT_g4_1_65)
  | 66 => (pB_g4_1_66, pT_g4_1_66)
  | 67 => (pB_g4_1_67, pT_g4_1_67)
  | 68 => (pB_g4_1_68, pT_g4_1_68)
  | 69 => (pB_g4_1_69, pT_g4_1_69)
  | 86 => (pB_g4_1_86, pT_g4_1_86)
  | 88 => (pB_g4_1_88, pT_g4_1_88)
  | 90 => (pB_g4_1_90, pT_g4_1_90)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_14 : statsWU 271 75 35 = (346122, 53206356, 16848720, 9807845586) := groupStats_271_75_35
private def ivs_g4_1_3 : List AQInterval := [⟨14, 230, 9, 389780, 1162883, 18063316698, 16387425017, 0⟩, ⟨14, 191, 2, 1162884, 6950000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 14)
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (346122, 53206356, 16848720, 9807845586)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon true 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_14.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_3_14.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_14 : statsWU 270 75 35 = (344646, 52806360, 16775310, 9699446670) := groupStats_270_75_35
private def ivs_g4_1_4 : List AQInterval := [⟨14, 231, 9, 520851, 717800, 0, 0, 0⟩, ⟨14, 232, 8, 717801, 1491319, 17664224095, 16203409070, 0⟩, ⟨14, 194, 2, 1491320, 6950000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 14)
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (344646, 52806360, 16775310, 9699446670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon true 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_14.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_4_14.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_2 : statsWU 254 66 33 = (256632, 36715427, 11027764, 6331364315) := groupStats_254_66_33
private theorem hst_g4_1_5_5 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_42
private def ivs_g4_1_5 : List AQInterval := [⟨2, 217, 7, 651922, 1405795, 29553595889, 27751603542, 0⟩, ⟨5, 196, 1, 1405796, 6950000, 486459337108, 486385567650, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (256632, 36715427, 11027764, 6331364315)
  | 5 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon true 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_2.symm | inr hi => subst hi; exact hpT_g4_1_5.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_5_2.symm | inr hi => subst hi; exact hst_g4_1_5_5.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_0 : statsWU 185 67 31 = (180560, 19608224, 7779488, 2497214064) := groupStats_185_67_31
private theorem hst_g4_1_6_2 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) := groupStats_253_66_33
private def ivs_g4_1_6 : List AQInterval := [⟨2, 222, 7, 782993, 1523606, 8549026037, 7589985368, 0⟩, ⟨0, 126, 1, 1523607, 6950000, 93343622206, 93448973815, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (180560, 19608224, 7779488, 2497214064)
  | 2 => (255476, 36421803, 10977087, 6256783819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon true 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_6_0.symm | inr hi => subst hi; exact hst_g4_1_6_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_5 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private theorem hst_g4_1_7_18 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) := groupStats_184_62_29
private theorem hst_g4_1_7_64 : statsWU 423 119 59 = (1334070, 320728240, 103381580, 92283548050) := groupStats_423_119_59
private def ivs_g4_1_7 : List AQInterval := [⟨64, 387, 12, 914064, 1530702, 56582172688, 48007012308, 0⟩, ⟨18, 139, 2, 1530703, 4247099, 102888965149, 102802315565, 0⟩, ⟨5, 314, 4, 4247100, 6950000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 5) || ((i == 18) || ((i == 64)))
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (436364, 69315312, 23795856, 13102849748)
  | 18 => (157080, 16798805, 6280320, 2120360105)
  | 64 => (1334070, 320728240, 103381580, 92283548050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon true 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_18.symm | inr hi => subst hi; exact hpT_g4_1_64.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_7_18.symm | inr hi => subst hi; exact hst_g4_1_7_64.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_3 : statsWU 183 51 24 = (110950, 11525500, 3666450, 1436026550) := groupStats_183_51_24
private theorem hst_g4_1_8_5 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private theorem hst_g4_1_8_64 : statsWU 422 119 59 = (1330410, 319180060, 103091830, 91628667910) := groupStats_422_119_59
private theorem hst_g4_1_8_65 : statsWU 369 100 49 = (832000, 173740450, 54192900, 43560560550) := groupStats_369_100_49
private def ivs_g4_1_8 : List AQInterval := [⟨64, 387, 12, 1045135, 1123342, 0, 0, 0⟩, ⟨65, 338, 10, 1123343, 1545275, 0, 0, 0⟩, ⟨3, 151, 3, 1545276, 3167897, 36140689234, 35942953101, 0⟩, ⟨5, 264, 3, 3167898, 6950000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 64) || ((i == 65))))
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (110950, 11525500, 3666450, 1436026550)
  | 5 => (434515, 68803139, 23692613, 12960977827)
  | 64 => (1330410, 319180060, 103091830, 91628667910)
  | 65 => (832000, 173740450, 54192900, 43560560550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon true 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_64.symm | inr hi => subst hi; exact hpT_g4_1_65.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_8_64.symm | inr hi => subst hi; exact hst_g4_1_8_65.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_5 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private theorem hst_g4_1_9_15 : statsWU 214 61 28 = (181917, 22157392, 7182314, 3229869780) := groupStats_214_61_28
private theorem hst_g4_1_9_66 : statsWU 457 138 68 = (1905711, 499201568, 170993523, 155573081644) := groupStats_457_138_68
private def ivs_g4_1_9 : List AQInterval := [⟨66, 430, 13, 1176206, 1452347, 29695713697, 15891736893, 0⟩, ⟨15, 198, 5, 1452348, 2543803, 14733974872, 14263826313, 0⟩, ⟨5, 266, 3, 2543804, 6950000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 5) || ((i == 15) || ((i == 66)))
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (432666, 68292815, 23589370, 12820128403)
  | 15 => (181917, 22157392, 7182314, 3229869780)
  | 66 => (1905711, 499201568, 170993523, 155573081644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon true 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_15.symm | inr hi => subst hi; exact hpT_g4_1_66.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_9_15.symm | inr hi => subst hi; exact hst_g4_1_9_66.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_3 : statsWU 181 51 24 = (109550, 11270000, 3619150, 1389397450) := groupStats_181_51_24
private theorem hst_g4_1_10_5 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private theorem hst_g4_1_10_67 : statsWU 456 144 69 = (2048200, 538358730, 191396485, 167712365590) := groupStats_456_144_69
private def ivs_g4_1_10 : List AQInterval := [⟨67, 441, 13, 1307277, 1618042, 29204143177, 14651310585, 0⟩, ⟨3, 171, 4, 1618043, 2979268, 6910047450, 6679290882, 0⟩, ⟨5, 268, 3, 2979269, 6950000, 0, 0, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 67)))
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (109550, 11270000, 3619150, 1389397450)
  | 5 => (430817, 67784340, 23486127, 12680297778)
  | 67 => (2048200, 538358730, 191396485, 167712365590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon true 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_67.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_10_5.symm | inr hi => subst hi; exact hst_g4_1_10_67.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_5 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) := groupStats_273_84_42
private theorem hst_g4_1_11_18 : statsWU 180 62 29 = (153000, 16054205, 6112660, 1984465505) := groupStats_180_62_29
private theorem hst_g4_1_11_88 : statsWU 519 162 80 = (2951397, 881651979, 310706955, 312418659339) := groupStats_519_162_80
private def ivs_g4_1_11 : List AQInterval := [⟨88, 506, 14, 1438348, 1760450, 0, 0, 0⟩, ⟨18, 174, 4, 1760451, 3209771, 20202682975, 18789373813, 0⟩, ⟨5, 269, 3, 3209772, 6950000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 5) || ((i == 18) || ((i == 88)))
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (428968, 67277714, 23382884, 12541482254)
  | 18 => (153000, 16054205, 6112660, 1984465505)
  | 88 => (2951397, 881651979, 310706955, 312418659339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon true 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_18.symm | inr hi => subst hi; exact hpT_g4_1_88.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_11_18.symm | inr hi => subst hi; exact hst_g4_1_11_88.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_5 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := groupStats_272_84_42
private theorem hst_g4_1_12_86 : statsWU 205 71 33 = (226083, 27038687, 10344806, 3806500685) := groupStats_205_71_33
private theorem hst_g4_1_12_90 : statsWU 503 162 80 = (2843829, 826630947, 299108187, 284273115651) := groupStats_503_162_80
private def ivs_g4_1_12 : List AQInterval := [⟨90, 493, 13, 1569419, 1778819, 276072038754, 253544624559, 0⟩, ⟨86, 202, 5, 1778820, 2856853, 749458213, 193839513, 0⟩, ⟨5, 221, 2, 2856854, 6950000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 5) || ((i == 86) || ((i == 90)))
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (427119, 66772937, 23279641, 12403678133)
  | 86 => (226083, 27038687, 10344806, 3806500685)
  | 90 => (2843829, 826630947, 299108187, 284273115651)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon true 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_86.symm | inr hi => subst hi; exact hpT_g4_1_90.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_12_86.symm | inr hi => subst hi; exact hst_g4_1_12_90.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_0 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) := groupStats_178_67_31
private theorem hst_g4_1_13_5 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) := groupStats_271_84_42
private theorem hst_g4_1_13_68 : statsWU 427 139 69 = (1781745, 440259995, 160695010, 128604134995) := groupStats_427_139_69
private def ivs_g4_1_13 : List AQInterval := [⟨68, 430, 11, 1700490, 2246684, 44816533013, 33723678957, 0⟩, ⟨0, 147, 2, 2246685, 4852847, 86777468487, 86622075274, 0⟩, ⟨5, 329, 4, 4852848, 6950000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 68)))
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (172272, 18099808, 7411568, 2222649200)
  | 5 => (425270, 66270009, 23176398, 12266881717)
  | 68 => (1781745, 440259995, 160695010, 128604134995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon true 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_68.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_13_5.symm | inr hi => subst hi; exact hst_g4_1_13_68.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_0 : statsWU 177 67 31 = (171088, 17889056, 7359008, 2185135344) := groupStats_177_67_31
private theorem hst_g4_1_14_5 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) := groupStats_270_84_42
private theorem hst_g4_1_14_69 : statsWU 346 124 61 = (1130880, 229387104, 90663933, 54555824672) := groupStats_346_124_61
private def ivs_g4_1_14 : List AQInterval := [⟨69, 360, 9, 1831561, 2451050, 4123739081, 0, 0⟩, ⟨0, 154, 2, 2451051, 5538533, 72936596748, 72764688238, 0⟩, ⟨5, 331, 4, 5538534, 6950000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 69)))
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171088, 17889056, 7359008, 2185135344)
  | 5 => (423421, 65768930, 23073155, 12131089308)
  | 69 => (1130880, 229387104, 90663933, 54555824672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon true 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_69.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g4_1_14_5.symm | inr hi => subst hi; exact hst_g4_1_14_69.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_0 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) := groupStats_176_67_31
private theorem hst_g4_1_15_63 : statsWU 351 131 61 = (1261173, 261009987, 106436826, 63109376447) := groupStats_351_131_61
private def ivs_g4_1_15 : List AQInterval := [⟨63, 373, 9, 1962632, 2769165, 0, 0, 0⟩, ⟨0, 133, 1, 2769166, 6950000, 69878201999, 69872245472, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 0) || ((i == 63))
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169904, 17679488, 7306448, 2148041808)
  | 63 => (1261173, 261009987, 106436826, 63109376447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon true 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_0.symm | inr hi => subst hi; exact hpT_g4_1_63.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_15_0.symm | inr hi => subst hi; exact hst_g4_1_15_63.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_5 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) := groupStats_268_84_42
private theorem hst_g4_1_16_34 : statsWU 243 97 47 = (478584, 69253512, 29855944, 11642839776) := groupStats_243_97_47
private def ivs_g4_1_16 : List AQInterval := [⟨34, 264, 6, 2093703, 3142501, 26746192182, 25306169710, 0⟩, ⟨5, 203, 1, 3142502, 6950000, 392338433411, 392197748983, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 5) || ((i == 34))
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (419723, 64772319, 22866669, 11862501719)
  | 34 => (478584, 69253512, 29855944, 11642839776)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon true 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_34.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_16_5.symm | inr hi => subst hi; exact hst_g4_1_16_34.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_5 : statsWU 267 84 42 = (417874, 64276787, 22763426, 11729699143) := groupStats_267_84_42
private theorem hst_g4_1_17_20 : statsWU 206 79 37 = (273695, 33371999, 13895403, 4746321467) := groupStats_206_79_37
private def ivs_g4_1_17 : List AQInterval := [⟨20, 230, 5, 2224774, 3413658, 171430784, 0, 0⟩, ⟨5, 230, 2, 3413659, 6950000, 54813467943, 54467616229, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (417874, 64276787, 22763426, 11729699143)
  | 20 => (273695, 33371999, 13895403, 4746321467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon true 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g4_1_5.symm | inr hi => subst hi; exact hpT_g4_1_20.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g4_1_17_5.symm | inr hi => subst hi; exact hst_g4_1_17_20.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_0 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) := groupStats_173_67_31
private def ivs_g4_1_18 : List AQInterval := [⟨0, 195, 4, 2355845, 3768027, 0, 0, 0⟩, ⟨0, 166, 2, 3768028, 6950000, 0, 0, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166352, 17057888, 7148768, 2039259440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon true 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_0 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) := groupStats_172_67_31
private def ivs_g4_1_19 : List AQInterval := [⟨0, 197, 4, 2486916, 3001768, 0, 0, 0⟩, ⟨0, 163, 2, 3001769, 6200932, 49264330782, 49028807981, 0⟩, ⟨0, 228, 3, 6200933, 6950000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165168, 16853056, 7096208, 2003823504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon true 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_55 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) := groupStats_190_67_30
private def ivs_g4_1_20 : List AQInterval := [⟨55, 212, 4, 2617987, 3093660, 3299136064, 2872172076, 0⟩, ⟨55, 204, 3, 3093661, 4112203, 18836991192, 18457889141, 0⟩, ⟨55, 157, 1, 4112204, 6950000, 51268842791, 51369099179, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 55)
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (185535, 20615589, 7981353, 2692708329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon true 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_55.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_20_55.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_0 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) := groupStats_170_67_31
private def ivs_g4_1_21 : List AQInterval := [⟨0, 184, 3, 2749058, 4674622, 33575490640, 33046583161, 0⟩, ⟨0, 170, 2, 4674623, 6950000, 0, 0, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162800, 16446944, 6991088, 1934174704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon true 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_0 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) := groupStats_169_67_31
private def ivs_g4_1_22 : List AQInterval := [⟨0, 189, 3, 2880129, 4987149, 19609597977, 19230570651, 0⟩, ⟨0, 173, 2, 4987150, 6950000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161616, 16245664, 6938528, 1899957104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon true 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_0 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) := groupStats_168_67_31
private def ivs_g4_1_23 : List AQInterval := [⟨0, 193, 3, 3011200, 5219634, 8127002628, 7763001866, 0⟩, ⟨0, 176, 2, 5219635, 6950000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160432, 16045568, 6885968, 1866140880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon true 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_0 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) := groupStats_167_67_31
private def ivs_g4_1_24 : List AQInterval := [⟨0, 197, 3, 3142271, 5405330, 896649707, 606870439, 0⟩, ⟨0, 178, 2, 5405331, 6950000, 0, 0, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159248, 15846656, 6833408, 1832723664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon true 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_0 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) := groupStats_166_67_31
private def ivs_g4_1_25 : List AQInterval := [⟨0, 202, 3, 3273342, 5549517, 1134630630, 858905200, 0⟩, ⟨0, 180, 2, 5549518, 6950000, 0, 0, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158064, 15648928, 6780848, 1799703088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon true 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_0 : statsWU 165 67 31 = (156880, 15452384, 6728288, 1767076784) := groupStats_165_67_31
private def ivs_g4_1_26 : List AQInterval := [⟨0, 206, 3, 3404413, 5592907, 2650652315, 2369798450, 0⟩, ⟨0, 180, 2, 5592908, 6950000, 0, 0, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156880, 15452384, 6728288, 1767076784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon true 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_0 : statsWU 164 67 31 = (155696, 15257024, 6675728, 1734842384) := groupStats_164_67_31
private def ivs_g4_1_27 : List AQInterval := [⟨0, 169, 2, 3535484, 6145795, 50569893822, 49886338344, 0⟩, ⟨0, 186, 2, 6145796, 6950000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155696, 15257024, 6675728, 1734842384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon true 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_0 : statsWU 163 67 31 = (154512, 15062848, 6623168, 1702997520) := groupStats_163_67_31
private def ivs_g4_1_28 : List AQInterval := [⟨0, 176, 2, 3666555, 6673546, 46105021504, 45825310209, 0⟩, ⟨0, 192, 2, 6673547, 6950000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154512, 15062848, 6623168, 1702997520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon true 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_29_0 : statsWU 162 67 31 = (153328, 14869856, 6570608, 1671539824) := groupStats_162_67_31
private def ivs_g4_1_29 : List AQInterval := [⟨0, 178, 2, 3797626, 6950000, 29361110844, 29095096852, 0⟩]
private def mask_g4_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153328, 14869856, 6570608, 1671539824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_29 : checkProfileCanon true 29 4 1 ivs_g4_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_29) (mask := mask_g4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_30_0 : statsWU 161 67 31 = (152144, 14678048, 6518048, 1640466928) := groupStats_161_67_31
private def ivs_g4_1_30 : List AQInterval := [⟨0, 175, 2, 3928697, 6950000, 895598941, 743950585, 0⟩]
private def mask_g4_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152144, 14678048, 6518048, 1640466928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_30 : checkProfileCanon true 30 4 1 ivs_g4_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_30) (mask := mask_g4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_31_0 : statsWU 160 67 31 = (150960, 14487424, 6465488, 1609776464) := groupStats_160_67_31
private def ivs_g4_1_31 : List AQInterval := [⟨0, 176, 2, 4059768, 6950000, 0, 0, 0⟩]
private def mask_g4_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150960, 14487424, 6465488, 1609776464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_31 : checkProfileCanon true 31 4 1 ivs_g4_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_31) (mask := mask_g4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_32_0 : statsWU 159 67 31 = (149776, 14297984, 6412928, 1579466064) := groupStats_159_67_31
private def ivs_g4_1_32 : List AQInterval := [⟨0, 177, 2, 4190839, 6950000, 0, 0, 0⟩]
private def mask_g4_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149776, 14297984, 6412928, 1579466064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_32 : checkProfileCanon true 32 4 1 ivs_g4_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_32) (mask := mask_g4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_33_0 : statsWU 158 67 31 = (148592, 14109728, 6360368, 1549533360) := groupStats_158_67_31
private def ivs_g4_1_33 : List AQInterval := [⟨0, 177, 2, 4321910, 6950000, 0, 0, 0⟩]
private def mask_g4_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148592, 14109728, 6360368, 1549533360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_33 : checkProfileCanon true 33 4 1 ivs_g4_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_33) (mask := mask_g4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_34_0 : statsWU 157 67 31 = (147408, 13922656, 6307808, 1519975984) := groupStats_157_67_31
private def ivs_g4_1_34 : List AQInterval := [⟨0, 178, 2, 4452981, 6950000, 0, 0, 0⟩]
private def mask_g4_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147408, 13922656, 6307808, 1519975984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_34 : checkProfileCanon true 34 4 1 ivs_g4_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_34) (mask := mask_g4_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_35_0 : statsWU 156 67 31 = (146224, 13736768, 6255248, 1490791568) := groupStats_156_67_31
private def ivs_g4_1_35 : List AQInterval := [⟨0, 179, 2, 4584052, 6950000, 0, 0, 0⟩]
private def mask_g4_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146224, 13736768, 6255248, 1490791568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_35 : checkProfileCanon true 35 4 1 ivs_g4_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_35) (mask := mask_g4_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_36_0 : statsWU 155 67 31 = (145040, 13552064, 6202688, 1461977744) := groupStats_155_67_31
private def ivs_g4_1_36 : List AQInterval := [⟨0, 180, 2, 4715123, 6950000, 0, 0, 0⟩]
private def mask_g4_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145040, 13552064, 6202688, 1461977744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_36 : checkProfileCanon true 36 4 1 ivs_g4_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_36) (mask := mask_g4_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_37_0 : statsWU 154 67 31 = (143856, 13368544, 6150128, 1433532144) := groupStats_154_67_31
private def ivs_g4_1_37 : List AQInterval := [⟨0, 181, 2, 4846194, 6950000, 0, 0, 0⟩]
private def mask_g4_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143856, 13368544, 6150128, 1433532144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_37 : checkProfileCanon true 37 4 1 ivs_g4_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_37) (mask := mask_g4_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_38_0 : statsWU 153 67 31 = (142672, 13186208, 6097568, 1405452400) := groupStats_153_67_31
private def ivs_g4_1_38 : List AQInterval := [⟨0, 183, 2, 4977265, 6950000, 0, 0, 0⟩]
private def mask_g4_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142672, 13186208, 6097568, 1405452400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_38 : checkProfileCanon true 38 4 1 ivs_g4_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_38) (mask := mask_g4_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_39_0 : statsWU 152 67 31 = (141488, 13005056, 6045008, 1377736144) := groupStats_152_67_31
private def ivs_g4_1_39 : List AQInterval := [⟨0, 184, 2, 5108336, 6950000, 0, 0, 0⟩]
private def mask_g4_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141488, 13005056, 6045008, 1377736144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_39 : checkProfileCanon true 39 4 1 ivs_g4_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_39) (mask := mask_g4_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_40_0 : statsWU 151 67 31 = (140304, 12825088, 5992448, 1350381008) := groupStats_151_67_31
private def ivs_g4_1_40 : List AQInterval := [⟨0, 185, 2, 5239407, 6950000, 0, 0, 0⟩]
private def mask_g4_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140304, 12825088, 5992448, 1350381008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_40 : checkProfileCanon true 40 4 1 ivs_g4_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_40) (mask := mask_g4_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_41_0 : statsWU 150 67 31 = (139120, 12646304, 5939888, 1323384624) := groupStats_150_67_31
private def ivs_g4_1_41 : List AQInterval := [⟨0, 187, 2, 5370478, 6950000, 0, 0, 0⟩]
private def mask_g4_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139120, 12646304, 5939888, 1323384624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_41 : checkProfileCanon true 41 4 1 ivs_g4_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_41) (mask := mask_g4_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_41_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_42_0 : statsWU 149 67 31 = (137936, 12468704, 5887328, 1296744624) := groupStats_149_67_31
private def ivs_g4_1_42 : List AQInterval := [⟨0, 189, 2, 5501549, 6950000, 0, 0, 0⟩]
private def mask_g4_1_42 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137936, 12468704, 5887328, 1296744624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_42 : checkProfileCanon true 42 4 1 ivs_g4_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_42) (mask := mask_g4_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_42_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_43_0 : statsWU 148 67 31 = (136752, 12292288, 5834768, 1270458640) := groupStats_148_67_31
private def ivs_g4_1_43 : List AQInterval := [⟨0, 192, 2, 5632620, 6950000, 0, 0, 0⟩]
private def mask_g4_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136752, 12292288, 5834768, 1270458640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_43 : checkProfileCanon true 43 4 1 ivs_g4_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_43) (mask := mask_g4_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_44_0 : statsWU 147 67 31 = (135568, 12117056, 5782208, 1244524304) := groupStats_147_67_31
private def ivs_g4_1_44 : List AQInterval := [⟨0, 150, 1, 5763691, 6950000, 0, 0, 0⟩]
private def mask_g4_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135568, 12117056, 5782208, 1244524304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_44 : checkProfileCanon true 44 4 1 ivs_g4_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_44) (mask := mask_g4_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_45_0 : statsWU 146 67 31 = (134384, 11943008, 5729648, 1218939248) := groupStats_146_67_31
private def ivs_g4_1_45 : List AQInterval := [⟨0, 150, 1, 5894762, 6950000, 0, 0, 0⟩]
private def mask_g4_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (134384, 11943008, 5729648, 1218939248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_45 : checkProfileCanon true 45 4 1 ivs_g4_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_45) (mask := mask_g4_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_46_0 : statsWU 145 67 31 = (133200, 11770144, 5677088, 1193701104) := groupStats_145_67_31
private def ivs_g4_1_46 : List AQInterval := [⟨0, 151, 1, 6025833, 6950000, 0, 0, 0⟩]
private def mask_g4_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (133200, 11770144, 5677088, 1193701104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_46 : checkProfileCanon true 46 4 1 ivs_g4_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_46) (mask := mask_g4_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_47_0 : statsWU 144 67 31 = (132016, 11598464, 5624528, 1168807504) := groupStats_144_67_31
private def ivs_g4_1_47 : List AQInterval := [⟨0, 152, 1, 6156904, 6950000, 0, 0, 0⟩]
private def mask_g4_1_47 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (132016, 11598464, 5624528, 1168807504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_47 : checkProfileCanon true 47 4 1 ivs_g4_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_47) (mask := mask_g4_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_47_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_48_0 : statsWU 143 67 31 = (130832, 11427968, 5571968, 1144256080) := groupStats_143_67_31
private def ivs_g4_1_48 : List AQInterval := [⟨0, 153, 1, 6287975, 6950000, 0, 0, 0⟩]
private def mask_g4_1_48 (i : Nat) : Bool := (i == 0)
private def pSt_g4_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130832, 11427968, 5571968, 1144256080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_48 : checkProfileCanon true 48 4 1 ivs_g4_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_48) (mask := mask_g4_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_0.symm)
    (by intro i hi; unfold mask_g4_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_48_0.symm)
    (by decide +kernel)

private theorem hst_g4_1_49_14 : statsWU 225 75 35 = (278226, 36334200, 13471860, 5603148150) := groupStats_225_75_35
private def ivs_g4_1_49 : List AQInterval := [⟨14, 249, 2, 6419046, 6950000, 16908065504, 16762680153, 0⟩]
private def mask_g4_1_49 (i : Nat) : Bool := (i == 14)
private def pSt_g4_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (278226, 36334200, 13471860, 5603148150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_49 : checkProfileCanon true 49 4 1 ivs_g4_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_49) (mask := mask_g4_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_14.symm)
    (by intro i hi; unfold mask_g4_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_49_14.symm)
    (by decide +kernel)

private theorem hst_g4_1_50_14 : statsWU 224 75 35 = (276750, 36002100, 13398450, 5528425650) := groupStats_224_75_35
private def ivs_g4_1_50 : List AQInterval := [⟨14, 251, 2, 6550117, 6950000, 0, 0, 0⟩]
private def mask_g4_1_50 (i : Nat) : Bool := (i == 14)
private def pSt_g4_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (276750, 36002100, 13398450, 5528425650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_50 : checkProfileCanon true 50 4 1 ivs_g4_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_50) (mask := mask_g4_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_14.symm)
    (by intro i hi; unfold mask_g4_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_50_14.symm)
    (by decide +kernel)

theorem groupHi_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 1 ivs = true := by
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
  | 42 => exact ⟨ivs_g4_1_42, hpr_g4_1_42⟩
  | 43 => exact ⟨ivs_g4_1_43, hpr_g4_1_43⟩
  | 44 => exact ⟨ivs_g4_1_44, hpr_g4_1_44⟩
  | 45 => exact ⟨ivs_g4_1_45, hpr_g4_1_45⟩
  | 46 => exact ⟨ivs_g4_1_46, hpr_g4_1_46⟩
  | 47 => exact ⟨ivs_g4_1_47, hpr_g4_1_47⟩
  | 48 => exact ⟨ivs_g4_1_48, hpr_g4_1_48⟩
  | 49 => exact ⟨ivs_g4_1_49, hpr_g4_1_49⟩
  | 50 => exact ⟨ivs_g4_1_50, hpr_g4_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
