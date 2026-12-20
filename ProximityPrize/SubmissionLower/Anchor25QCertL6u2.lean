import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g6_2_0 := baseRank_65_30
private abbrev pT_g6_2_0 := tailRank_65_30
private theorem hpT_g6_2_0 : buildWUTables 65 30 = (pB_g6_2_0, pT_g6_2_0) := rank_eq_65_30
private abbrev pB_g6_2_1 := baseRank_67_34
private abbrev pT_g6_2_1 := tailRank_67_34
private theorem hpT_g6_2_1 : buildWUTables 67 34 = (pB_g6_2_1, pT_g6_2_1) := rank_eq_67_34
private abbrev pB_g6_2_2 := baseRank_64_32
private abbrev pT_g6_2_2 := tailRank_64_32
private theorem hpT_g6_2_2 : buildWUTables 64 32 = (pB_g6_2_2, pT_g6_2_2) := rank_eq_64_32
private abbrev pB_g6_2_3 := baseRank_49_23
private abbrev pT_g6_2_3 := tailRank_49_23
private theorem hpT_g6_2_3 : buildWUTables 49 23 = (pB_g6_2_3, pT_g6_2_3) := rank_eq_49_23
private abbrev pB_g6_2_4 := baseRank_68_34
private abbrev pT_g6_2_4 := tailRank_68_34
private theorem hpT_g6_2_4 : buildWUTables 68 34 = (pB_g6_2_4, pT_g6_2_4) := rank_eq_68_34
private abbrev pB_g6_2_5 := baseRank_82_41
private abbrev pT_g6_2_5 := tailRank_82_41
private theorem hpT_g6_2_5 : buildWUTables 82 41 = (pB_g6_2_5, pT_g6_2_5) := rank_eq_82_41
private abbrev pB_g6_2_6 := baseRank_71_36
private abbrev pT_g6_2_6 := tailRank_71_36
private theorem hpT_g6_2_6 : buildWUTables 71 36 = (pB_g6_2_6, pT_g6_2_6) := rank_eq_71_36
private abbrev pB_g6_2_7 := baseRank_62_29
private abbrev pT_g6_2_7 := tailRank_62_29
private theorem hpT_g6_2_7 : buildWUTables 62 29 = (pB_g6_2_7, pT_g6_2_7) := rank_eq_62_29
private abbrev pB_g6_2_13 := baseRank_74_34
private abbrev pT_g6_2_13 := tailRank_74_34
private theorem hpT_g6_2_13 : buildWUTables 74 34 = (pB_g6_2_13, pT_g6_2_13) := rank_eq_74_34
private abbrev pB_g6_2_14 := baseRank_73_34
private abbrev pT_g6_2_14 := tailRank_73_34
private theorem hpT_g6_2_14 : buildWUTables 73 34 = (pB_g6_2_14, pT_g6_2_14) := rank_eq_73_34
private abbrev pB_g6_2_16 := baseRank_54_25
private abbrev pT_g6_2_16 := tailRank_54_25
private theorem hpT_g6_2_16 : buildWUTables 54 25 = (pB_g6_2_16, pT_g6_2_16) := rank_eq_54_25
private abbrev pB_g6_2_17 := baseRank_63_29
private abbrev pT_g6_2_17 := tailRank_63_29
private theorem hpT_g6_2_17 : buildWUTables 63 29 = (pB_g6_2_17, pT_g6_2_17) := rank_eq_63_29
private abbrev pB_g6_2_18 := baseRank_60_28
private abbrev pT_g6_2_18 := tailRank_60_28
private theorem hpT_g6_2_18 : buildWUTables 60 28 = (pB_g6_2_18, pT_g6_2_18) := rank_eq_60_28
private abbrev pB_g6_2_19 := baseRank_78_36
private abbrev pT_g6_2_19 := tailRank_78_36
private theorem hpT_g6_2_19 : buildWUTables 78 36 = (pB_g6_2_19, pT_g6_2_19) := rank_eq_78_36
private abbrev pB_g6_2_20 := baseRank_77_36
private abbrev pT_g6_2_20 := tailRank_77_36
private theorem hpT_g6_2_20 : buildWUTables 77 36 = (pB_g6_2_20, pT_g6_2_20) := rank_eq_77_36
private abbrev pB_g6_2_36 := baseRank_94_45
private abbrev pT_g6_2_36 := tailRank_94_45
private theorem hpT_g6_2_36 : buildWUTables 94 45 = (pB_g6_2_36, pT_g6_2_36) := rank_eq_94_45
private abbrev pB_g6_2_40 := baseRank_68_32
private abbrev pT_g6_2_40 := tailRank_68_32
private theorem hpT_g6_2_40 : buildWUTables 68 32 = (pB_g6_2_40, pT_g6_2_40) := rank_eq_68_32
private abbrev pB_g6_2_51 := baseRank_87_41
private abbrev pT_g6_2_51 := tailRank_87_41
private theorem hpT_g6_2_51 : buildWUTables 87 41 = (pB_g6_2_51, pT_g6_2_51) := rank_eq_87_41
private abbrev pB_g6_2_54 := baseRank_85_41
private abbrev pT_g6_2_54 := tailRank_85_41
private theorem hpT_g6_2_54 : buildWUTables 85 41 = (pB_g6_2_54, pT_g6_2_54) := rank_eq_85_41
private abbrev pB_g6_2_55 := baseRank_65_29
private abbrev pT_g6_2_55 := tailRank_65_29
private theorem hpT_g6_2_55 : buildWUTables 65 29 = (pB_g6_2_55, pT_g6_2_55) := rank_eq_65_29
private abbrev pB_g6_2_56 := baseRank_52_23
private abbrev pT_g6_2_56 := tailRank_52_23
private theorem hpT_g6_2_56 : buildWUTables 52 23 = (pB_g6_2_56, pT_g6_2_56) := rank_eq_52_23
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 1 => (pB_g6_2_1, pT_g6_2_1)
  | 2 => (pB_g6_2_2, pT_g6_2_2)
  | 3 => (pB_g6_2_3, pT_g6_2_3)
  | 4 => (pB_g6_2_4, pT_g6_2_4)
  | 5 => (pB_g6_2_5, pT_g6_2_5)
  | 6 => (pB_g6_2_6, pT_g6_2_6)
  | 7 => (pB_g6_2_7, pT_g6_2_7)
  | 13 => (pB_g6_2_13, pT_g6_2_13)
  | 14 => (pB_g6_2_14, pT_g6_2_14)
  | 16 => (pB_g6_2_16, pT_g6_2_16)
  | 17 => (pB_g6_2_17, pT_g6_2_17)
  | 18 => (pB_g6_2_18, pT_g6_2_18)
  | 19 => (pB_g6_2_19, pT_g6_2_19)
  | 20 => (pB_g6_2_20, pT_g6_2_20)
  | 36 => (pB_g6_2_36, pT_g6_2_36)
  | 40 => (pB_g6_2_40, pT_g6_2_40)
  | 51 => (pB_g6_2_51, pT_g6_2_51)
  | 54 => (pB_g6_2_54, pT_g6_2_54)
  | 55 => (pB_g6_2_55, pT_g6_2_55)
  | 56 => (pB_g6_2_56, pT_g6_2_56)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_14 : statsWU 270 73 34 = (328300, 50147300, 15560370, 9202867800) := groupStats_270_73_34
private def ivs_g6_2_4 : List AQInterval := [⟨14, 233, 6, 516478, 980387, 0, 0, 0⟩, ⟨14, 231, 5, 980388, 1264280, 40732806612, 38692027747, 0⟩, ⟨14, 239, 5, 1264281, 1564184, 0, 0, 0⟩, ⟨14, 236, 4, 1564185, 1861511, 70538566529, 69785981231, 0⟩, ⟨14, 224, 2, 1861512, 6000000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (328300, 50147300, 15560370, 9202867800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon false 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_14 : statsWU 269 73 34 = (326900, 49769300, 15492610, 9100807800) := groupStats_269_73_34
private def ivs_g6_2_5 : List AQInterval := [⟨14, 232, 6, 647549, 963363, 0, 0, 0⟩, ⟨14, 231, 5, 963364, 1244598, 47950216408, 46076320279, 0⟩, ⟨14, 239, 5, 1244599, 1549461, 9024835601, 8092295344, 0⟩, ⟨14, 247, 5, 1549462, 1764419, 0, 0, 0⟩, ⟨14, 241, 4, 1764420, 2084218, 50384212899, 49633689221, 0⟩, ⟨14, 225, 2, 2084219, 6000000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 14)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (326900, 49769300, 15492610, 9100807800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon false 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_1 : statsWU 263 67 34 = (274295, 40546275, 11970210, 7235111345) := groupStats_263_67_34
private theorem hst_g6_2_6_3 : statsWU 185 49 23 = (104652, 10927116, 3325660, 1374066504) := groupStats_185_49_23
private theorem hst_g6_2_6_4 : statsWU 253 68 34 = (269500, 38548300, 11923800, 6628200600) := groupStats_253_68_34
private theorem hst_g6_2_6_5 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_41
private theorem hst_g6_2_6_14 : statsWU 268 73 34 = (325500, 49392700, 15424850, 8999502400) := groupStats_268_73_34
private def ivs_g6_2_6 : List AQInterval := [⟨1, 231, 5, 778620, 1308823, 0, 0, 0⟩, ⟨14, 241, 5, 1308824, 1595596, 9462857699, 8534334205, 0⟩, ⟨3, 168, 3, 1595597, 1908924, 5323073831, 5136041227, 0⟩, ⟨4, 235, 4, 1908925, 2252457, 4677641960, 3734857465, 0⟩, ⟨5, 232, 2, 2252458, 6000000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 4) || ((i == 5) || ((i == 14)))))
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (274295, 40546275, 11970210, 7235111345)
  | 3 => (104652, 10927116, 3325660, 1374066504)
  | 4 => (269500, 38548300, 11923800, 6628200600)
  | 5 => (419832, 66704043, 22364188, 12641350995)
  | 14 => (325500, 49392700, 15424850, 8999502400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon false 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => subst hi; exact hpT_g6_2_14.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_6_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_6_5.symm | inr hi => subst hi; exact hst_g6_2_6_14.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_5 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_41
private theorem hst_g6_2_7_6 : statsWU 262 71 36 = (303030, 44927916, 13997322, 8001615930) := groupStats_262_71_36
private theorem hst_g6_2_7_14 : statsWU 267 73 34 = (324100, 49017500, 15357090, 8898948800) := groupStats_267_73_34
private theorem hst_g6_2_7_17 : statsWU 232 63 29 = (211575, 27782125, 8640945, 4382624225) := groupStats_232_63_29
private theorem hst_g6_2_7_19 : statsWU 260 78 36 = (353202, 52590505, 17833334, 9328308243) := groupStats_260_78_36
private theorem hst_g6_2_7_40 : statsWU 248 68 32 = (262515, 36889666, 11589292, 6221896912) := groupStats_248_68_32
private def ivs_g6_2_7 : List AQInterval := [⟨6, 233, 5, 909691, 1383641, 17513375426, 16352321771, 0⟩, ⟨14, 243, 5, 1383642, 1645121, 4966884621, 4074698524, 0⟩, ⟨17, 214, 4, 1645122, 1929938, 813762850, 323823157, 0⟩, ⟨40, 232, 4, 1929939, 2248548, 2020033480, 1412767352, 0⟩, ⟨19, 220, 2, 2248549, 3506787, 279716387085, 279233883453, 0⟩, ⟨5, 282, 3, 3506788, 6000000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 14) || ((i == 17) || ((i == 19) || ((i == 40))))))
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418068, 66213651, 22268043, 12505022019)
  | 6 => (303030, 44927916, 13997322, 8001615930)
  | 14 => (324100, 49017500, 15357090, 8898948800)
  | 17 => (211575, 27782125, 8640945, 4382624225)
  | 19 => (353202, 52590505, 17833334, 9328308243)
  | 40 => (262515, 36889666, 11589292, 6221896912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon false 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_19.symm | inr hi => subst hi; exact hpT_g6_2_40.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_7_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_7_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_7_19.symm | inr hi => subst hi; exact hst_g6_2_7_40.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_4 : statsWU 251 68 34 = (267050, 37929675, 11813130, 6471997175) := groupStats_251_68_34
private theorem hst_g6_2_8_5 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_41
private theorem hst_g6_2_8_6 : statsWU 261 71 36 = (301698, 44578932, 13934496, 7910182122) := groupStats_261_71_36
private theorem hst_g6_2_8_7 : statsWU 209 62 29 = (182580, 21822305, 7328195, 3111315605) := groupStats_209_62_29
private theorem hst_g6_2_8_16 : statsWU 183 54 25 = (122460, 12807145, 4275635, 1598943125) := groupStats_183_54_25
private theorem hst_g6_2_8_17 : statsWU 231 63 29 = (210525, 27538525, 8597140, 4326109025) := groupStats_231_63_29
private def ivs_g6_2_8 : List AQInterval := [⟨6, 237, 5, 1040762, 1489772, 4581106365, 3721359672, 0⟩, ⟨17, 210, 4, 1489773, 1734801, 15510820919, 14789321783, 0⟩, ⟨4, 230, 4, 1734802, 2008777, 21119918410, 19863632227, 0⟩, ⟨16, 175, 3, 2008778, 2321990, 3642484648, 3422990360, 0⟩, ⟨7, 199, 3, 2321991, 2733315, 19361777939, 19034705855, 0⟩, ⟨5, 235, 2, 2733316, 6000000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 16) || ((i == 17))))))
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (267050, 37929675, 11813130, 6471997175)
  | 5 => (416304, 65725023, 22171898, 12369672063)
  | 6 => (301698, 44578932, 13934496, 7910182122)
  | 7 => (182580, 21822305, 7328195, 3111315605)
  | 16 => (122460, 12807145, 4275635, 1598943125)
  | 17 => (210525, 27538525, 8597140, 4326109025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon false 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_16.symm | inr hi => subst hi; exact hpT_g6_2_17.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_8_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_8_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_8_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_8_16.symm | inr hi => subst hi; exact hst_g6_2_8_17.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_4 : statsWU 250 68 34 = (265825, 37622200, 11757795, 6394820950) := groupStats_250_68_34
private theorem hst_g6_2_9_5 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_41
private theorem hst_g6_2_9_14 : statsWU 265 73 34 = (321300, 48271300, 15221570, 8700085800) := groupStats_265_73_34
private theorem hst_g6_2_9_16 : statsWU 182 54 25 = (121680, 12664405, 4247750, 1572821705) := groupStats_182_54_25
private theorem hst_g6_2_9_17 : statsWU 230 63 29 = (209475, 27295975, 8553335, 4270079975) := groupStats_230_63_29
private theorem hst_g6_2_9_18 : statsWU 182 60 28 = (146421, 15443747, 5667586, 1926269059) := groupStats_182_60_28
private def ivs_g6_2_9 : List AQInterval := [⟨14, 242, 5, 1171833, 1591108, 10362926724, 9429854187, 0⟩, ⟨17, 212, 4, 1591109, 1829129, 3214481133, 2722969423, 0⟩, ⟨4, 232, 4, 1829130, 2090602, 11983628353, 11115046282, 0⟩, ⟨16, 176, 3, 2090603, 2376176, 0, 0, 0⟩, ⟨18, 182, 3, 2376177, 2768942, 0, 0, 0⟩, ⟨5, 237, 2, 2768943, 6000000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 16) || ((i == 17) || ((i == 18))))))
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (265825, 37622200, 11757795, 6394820950)
  | 5 => (414540, 65238159, 22075753, 12235297599)
  | 14 => (321300, 48271300, 15221570, 8700085800)
  | 16 => (121680, 12664405, 4247750, 1572821705)
  | 17 => (209475, 27295975, 8553335, 4270079975)
  | 18 => (146421, 15443747, 5667586, 1926269059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon false 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_16.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_17.symm | inr hi => subst hi; exact hpT_g6_2_18.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_9_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_9_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_9_16.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_9_17.symm | inr hi => subst hi; exact hst_g6_2_9_18.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_0 : statsWU 181 65 30 = (166842, 17705526, 6973760, 2205280356) := groupStats_181_65_30
private theorem hst_g6_2_10_4 : statsWU 249 68 34 = (264600, 37315950, 11702460, 6318258450) := groupStats_249_68_34
private theorem hst_g6_2_10_5 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_41
private theorem hst_g6_2_10_14 : statsWU 264 73 34 = (319900, 47900300, 15153810, 8601770800) := groupStats_264_73_34
private theorem hst_g6_2_10_16 : statsWU 181 54 25 = (120900, 12522445, 4219865, 1546984985) := groupStats_181_54_25
private theorem hst_g6_2_10_17 : statsWU 229 63 29 = (208425, 27054475, 8509530, 4214534975) := groupStats_229_63_29
private def ivs_g6_2_10 : List AQInterval := [⟨14, 246, 5, 1302904, 1682308, 0, 0, 0⟩, ⟨17, 214, 4, 1682309, 1890700, 481662360, 0, 0⟩, ⟨4, 233, 4, 1890701, 2138149, 2404132262, 2096193268, 0⟩, ⟨16, 177, 3, 2138150, 2408577, 0, 0, 0⟩, ⟨0, 182, 3, 2408578, 2776306, 10634225780, 10194384985, 0⟩, ⟨0, 155, 1, 2776307, 5556670, 136205109348, 136120620259, 0⟩, ⟨5, 288, 3, 5556671, 6000000, 0, 0, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 16) || ((i == 17))))))
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166842, 17705526, 6973760, 2205280356)
  | 4 => (264600, 37315950, 11702460, 6318258450)
  | 5 => (412776, 64753059, 21979608, 12101895099)
  | 14 => (319900, 47900300, 15153810, 8601770800)
  | 16 => (120900, 12522445, 4219865, 1546984985)
  | 17 => (208425, 27054475, 8509530, 4214534975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon false 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_16.symm | inr hi => subst hi; exact hpT_g6_2_17.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_10_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_10_16.symm | inr hi => subst hi; exact hst_g6_2_10_17.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_0 : statsWU 180 65 30 = (165726, 17503530, 6925710, 2168719080) := groupStats_180_65_30
private theorem hst_g6_2_11_2 : statsWU 248 64 32 = (236313, 32985084, 9847024, 5552806644) := groupStats_248_64_32
private theorem hst_g6_2_11_4 : statsWU 248 68 34 = (263375, 37010925, 11647125, 6242307225) := groupStats_248_68_34
private theorem hst_g6_2_11_5 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_41
private theorem hst_g6_2_11_6 : statsWU 258 71 36 = (297702, 43539972, 13746018, 7640049858) := groupStats_258_71_36
private theorem hst_g6_2_11_18 : statsWU 180 60 28 = (144507, 15096356, 5591490, 1863217114) := groupStats_180_60_28
private theorem hst_g6_2_11_19 : statsWU 256 78 36 = (346838, 50945411, 17504330, 8903043489) := groupStats_256_78_36
private def ivs_g6_2_11 : List AQInterval := [⟨19, 241, 5, 1433975, 1695961, 16747335660, 15720115683, 0⟩, ⟨2, 229, 4, 1695962, 1881690, 13836764622, 13311220458, 0⟩, ⟨4, 233, 4, 1881691, 2089398, 17560582977, 16545292491, 0⟩, ⟨6, 245, 4, 2089399, 2315700, 16884184564, 15526032385, 0⟩, ⟨18, 180, 3, 2315701, 2628459, 3246501966, 2989353586, 0⟩, ⟨0, 187, 3, 2628460, 3070665, 0, 0, 0⟩, ⟨5, 240, 2, 3070666, 6000000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 18) || ((i == 19)))))))
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165726, 17503530, 6925710, 2168719080)
  | 2 => (236313, 32985084, 9847024, 5552806644)
  | 4 => (263375, 37010925, 11647125, 6242307225)
  | 5 => (411012, 64269723, 21883463, 11969461035)
  | 6 => (297702, 43539972, 13746018, 7640049858)
  | 18 => (144507, 15096356, 5591490, 1863217114)
  | 19 => (346838, 50945411, 17504330, 8903043489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon false 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_18.symm | inr hi => subst hi; exact hpT_g6_2_19.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_18.symm | inr hi => subst hi; exact hst_g6_2_11_19.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_0 : statsWU 179 65 30 = (164610, 17302650, 6877660, 2132560680) := groupStats_179_65_30
private theorem hst_g6_2_12_4 : statsWU 247 68 34 = (262150, 36707125, 11591790, 6166964825) := groupStats_247_68_34
private theorem hst_g6_2_12_5 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_41
private theorem hst_g6_2_12_6 : statsWU 257 71 36 = (296370, 43196316, 13683192, 7551386610) := groupStats_257_71_36
private theorem hst_g6_2_12_13 : statsWU 205 74 34 = (242515, 29170680, 11541880, 4115172460) := groupStats_205_74_34
private theorem hst_g6_2_12_19 : statsWU 255 78 36 = (345247, 50538115, 17422079, 8798775713) := groupStats_255_78_36
private theorem hst_g6_2_12_40 : statsWU 243 68 32 = (256410, 35387836, 11313962, 5852434522) := groupStats_243_68_32
private def ivs_g6_2_12 : List AQInterval := [⟨5, 257, 5, 1565046, 1827645, 24981107844, 22276141167, 0⟩, ⟨4, 231, 4, 1827646, 2001025, 16810839400, 15947084762, 0⟩, ⟨40, 232, 4, 2001026, 2186880, 0, 0, 0⟩, ⟨6, 247, 4, 2186881, 2405190, 4004571221, 3310099142, 0⟩, ⟨19, 251, 4, 2405191, 2702825, 18403810040, 17124462483, 0⟩, ⟨13, 206, 3, 2702826, 3136277, 43934340245, 43227465125, 0⟩, ⟨0, 155, 1, 3136278, 6000000, 86283935486, 86227325417, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 19) || ((i == 40)))))))
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164610, 17302650, 6877660, 2132560680)
  | 4 => (262150, 36707125, 11591790, 6166964825)
  | 5 => (409248, 63788151, 21787318, 11837991879)
  | 6 => (296370, 43196316, 13683192, 7551386610)
  | 13 => (242515, 29170680, 11541880, 4115172460)
  | 19 => (345247, 50538115, 17422079, 8798775713)
  | 40 => (256410, 35387836, 11313962, 5852434522)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon false 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_19.symm | inr hi => subst hi; exact hpT_g6_2_40.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_12_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_12_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_12_19.symm | inr hi => subst hi; exact hst_g6_2_12_40.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_0 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) := groupStats_178_65_30
private theorem hst_g6_2_13_4 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) := groupStats_246_68_34
private theorem hst_g6_2_13_5 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private theorem hst_g6_2_13_6 : statsWU 256 71 36 = (295038, 42853992, 13620366, 7463409342) := groupStats_256_71_36
private theorem hst_g6_2_13_13 : statsWU 204 74 34 = (241080, 28876505, 11471530, 4054866585) := groupStats_204_74_34
private theorem hst_g6_2_13_19 : statsWU 254 78 36 = (343656, 50132410, 17339828, 8695320938) := groupStats_254_78_36
private def ivs_g6_2_13 : List AQInterval := [⟨5, 262, 5, 1696117, 1974204, 7808811305, 6602278021, 0⟩, ⟨4, 234, 4, 1974205, 2130228, 3377074321, 2892704275, 0⟩, ⟨6, 245, 4, 2130229, 2313108, 6320223949, 5799460324, 0⟩, ⟨19, 248, 4, 2313109, 2555994, 26719632575, 25673757114, 0⟩, ⟨0, 184, 3, 2555995, 2884411, 0, 0, 0⟩, ⟨13, 210, 3, 2884412, 3422975, 21157870228, 20591828237, 0⟩, ⟨5, 243, 2, 3422976, 6000000, 0, 0, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 19))))))
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (163494, 17102886, 6829610, 2096802924)
  | 4 => (260925, 36404550, 11536455, 6092228800)
  | 5 => (407484, 63308343, 21691173, 11707484103)
  | 6 => (295038, 42853992, 13620366, 7463409342)
  | 13 => (241080, 28876505, 11471530, 4054866585)
  | 19 => (343656, 50132410, 17339828, 8695320938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon false 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => subst hi; exact hpT_g6_2_19.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_13_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_13_13.symm | inr hi => subst hi; exact hst_g6_2_13_19.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_0 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) := groupStats_177_65_30
private theorem hst_g6_2_14_5 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private theorem hst_g6_2_14_13 : statsWU 203 74 34 = (239645, 28583765, 11401180, 3995147625) := groupStats_203_74_34
private theorem hst_g6_2_14_19 : statsWU 253 78 36 = (342065, 49728296, 17257577, 8592675982) := groupStats_253_78_36
private theorem hst_g6_2_14_36 : statsWU 291 94 45 = (563500, 94789325, 34306225, 18871628225) := groupStats_291_94_45
private theorem hst_g6_2_14_51 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) := groupStats_286_87_41
private def ivs_g6_2_14 : List AQInterval := [⟨5, 264, 5, 1827188, 2015081, 0, 0, 0⟩, ⟨51, 278, 5, 2015082, 2186747, 12974685581, 11542971507, 0⟩, ⟨36, 286, 5, 2186748, 2360498, 31971452403, 30301622957, 0⟩, ⟨19, 249, 4, 2360499, 2586345, 24735654044, 23607891346, 0⟩, ⟨0, 185, 3, 2586346, 2904436, 4466204675, 4197418133, 0⟩, ⟨13, 210, 3, 2904437, 3437545, 14038970789, 13620935308, 0⟩, ⟨0, 157, 1, 3437546, 6000000, 99885187068, 99800945912, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 51))))))
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162378, 16904238, 6781560, 2061443580)
  | 5 => (405720, 62830299, 21595028, 11577934179)
  | 13 => (239645, 28583765, 11401180, 3995147625)
  | 19 => (342065, 49728296, 17257577, 8592675982)
  | 36 => (563500, 94789325, 34306225, 18871628225)
  | 51 => (480669, 78863603, 27104553, 15393454993)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon false 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_51.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_14_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_14_36.symm | inr hi => subst hi; exact hst_g6_2_14_51.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_5 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_41
private theorem hst_g6_2_15_13 : statsWU 202 74 34 = (238210, 28292460, 11330830, 3936012710) := groupStats_202_74_34
private theorem hst_g6_2_15_19 : statsWU 252 78 36 = (340474, 49325773, 17175326, 8490837663) := groupStats_252_78_36
private theorem hst_g6_2_15_20 : statsWU 208 77 36 = (264957, 32453218, 13126268, 4651279990) := groupStats_208_77_36
private theorem hst_g6_2_15_36 : statsWU 290 94 45 = (561200, 94120025, 34162590, 18676861925) := groupStats_290_94_45
private theorem hst_g6_2_15_51 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private def ivs_g6_2_15 : List AQInterval := [⟨51, 279, 5, 1958259, 2203254, 19990336047, 18564908984, 0⟩, ⟨36, 286, 5, 2203255, 2353749, 23876516075, 22202943376, 0⟩, ⟨36, 291, 5, 2353750, 2546144, 0, 0, 0⟩, ⟨19, 254, 4, 2546145, 2807485, 7220600380, 6398032850, 0⟩, ⟨13, 207, 3, 2807486, 3225793, 22305349127, 21793565004, 0⟩, ⟨20, 221, 3, 3225794, 3876895, 0, 0, 0⟩, ⟨5, 246, 2, 3876896, 6000000, 0, 0, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403956, 62354019, 21498883, 11449338579)
  | 13 => (238210, 28292460, 11330830, 3936012710)
  | 19 => (340474, 49325773, 17175326, 8490837663)
  | 20 => (264957, 32453218, 13126268, 4651279990)
  | 36 => (561200, 94120025, 34162590, 18676861925)
  | 51 => (478695, 78299039, 26990558, 15231989689)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon false 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_51.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_15_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_15_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_15_36.symm | inr hi => subst hi; exact hst_g6_2_15_51.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_5 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) := groupStats_268_82_41
private theorem hst_g6_2_16_13 : statsWU 201 74 34 = (236775, 28002590, 11260480, 3877458970) := groupStats_201_74_34
private theorem hst_g6_2_16_19 : statsWU 251 78 36 = (338883, 48924841, 17093075, 8389802799) := groupStats_251_78_36
private theorem hst_g6_2_16_20 : statsWU 207 77 36 = (263403, 32129986, 13046903, 4584047734) := groupStats_207_77_36
private theorem hst_g6_2_16_36 : statsWU 289 94 45 = (558900, 93453025, 34018955, 18483431925) := groupStats_289_94_45
private theorem hst_g6_2_16_51 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private def ivs_g6_2_16 : List AQInterval := [⟨51, 284, 5, 2089330, 2333132, 6112898744, 4674087559, 0⟩, ⟨36, 291, 5, 2333133, 2539160, 1250363333, 0, 0⟩, ⟨19, 253, 4, 2539161, 2761475, 191566758, 0, 0⟩, ⟨13, 206, 3, 2761476, 3080268, 43293582750, 42436695306, 0⟩, ⟨20, 218, 3, 3080269, 3655365, 19610629574, 18968832337, 0⟩, ⟨20, 206, 2, 3655366, 4844742, 87932951551, 87614119803, 0⟩, ⟨5, 301, 3, 4844743, 6000000, 0, 0, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (402192, 61879503, 21402738, 11321693775)
  | 13 => (236775, 28002590, 11260480, 3877458970)
  | 19 => (338883, 48924841, 17093075, 8389802799)
  | 20 => (263403, 32129986, 13046903, 4584047734)
  | 36 => (558900, 93453025, 34018955, 18483431925)
  | 51 => (476721, 77736449, 26876563, 15071651539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon false 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_51.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_16_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_16_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_16_36.symm | inr hi => subst hi; exact hst_g6_2_16_51.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_0 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) := groupStats_174_65_30
private theorem hst_g6_2_17_13 : statsWU 200 74 34 = (235340, 27714155, 11190130, 3819483535) := groupStats_200_74_34
private theorem hst_g6_2_17_20 : statsWU 206 77 36 = (261849, 31808308, 12967538, 4517460388) := groupStats_206_77_36
private theorem hst_g6_2_17_36 : statsWU 288 94 45 = (556600, 92788325, 33875320, 18291333625) := groupStats_288_94_45
private theorem hst_g6_2_17_54 : statsWU 257 85 41 = (407295, 60694200, 22403647, 10684771020) := groupStats_257_85_41
private def ivs_g6_2_17 : List AQInterval := [⟨36, 291, 5, 2220401, 2473740, 39292371088, 36734837517, 0⟩, ⟨36, 295, 5, 2473741, 2644188, 0, 0, 0⟩, ⟨54, 261, 4, 2644189, 2870332, 33208586274, 30837269760, 0⟩, ⟨13, 208, 3, 2870333, 3268225, 18974294040, 18429769676, 0⟩, ⟨20, 222, 3, 3268226, 3907099, 1407041500, 944280035, 0⟩, ⟨0, 158, 1, 3907100, 6000000, 91934778715, 91849949761, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159030, 16314990, 6637410, 1957733700)
  | 13 => (235340, 27714155, 11190130, 3819483535)
  | 20 => (261849, 31808308, 12967538, 4517460388)
  | 36 => (556600, 92788325, 33875320, 18291333625)
  | 54 => (407295, 60694200, 22403647, 10684771020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon false 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_17_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_17_36.symm | inr hi => subst hi; exact hst_g6_2_17_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_0 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) := groupStats_173_65_30
private theorem hst_g6_2_18_5 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_41
private theorem hst_g6_2_18_20 : statsWU 205 77 36 = (260295, 31488184, 12888173, 4451514844) := groupStats_205_77_36
private theorem hst_g6_2_18_36 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) := groupStats_287_94_45
private theorem hst_g6_2_18_54 : statsWU 256 85 41 = (405405, 60208470, 22296918, 10559938410) := groupStats_256_85_41
private def ivs_g6_2_18 : List AQInterval := [⟨36, 296, 5, 2351472, 2646487, 7992203276, 6320541330, 0⟩, ⟨54, 260, 4, 2646488, 2834197, 20284701774, 19357396183, 0⟩, ⟨54, 266, 4, 2834198, 3122293, 0, 0, 0⟩, ⟨20, 218, 3, 3122294, 3666899, 7661613418, 7203377514, 0⟩, ⟨0, 183, 2, 3666900, 4588440, 19272777197, 19054619287, 0⟩, ⟨5, 250, 2, 4588441, 6000000, 0, 0, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157914, 16120806, 6589360, 1923945684)
  | 5 => (398664, 60935763, 21210448, 11069242443)
  | 20 => (260295, 31488184, 12888173, 4451514844)
  | 36 => (554300, 92125925, 33731685, 18100562425)
  | 54 => (405405, 60208470, 22296918, 10559938410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon false 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_18_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_18_36.symm | inr hi => subst hi; exact hst_g6_2_18_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_0 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) := groupStats_172_65_30
private theorem hst_g6_2_19_5 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_41
private theorem hst_g6_2_19_20 : statsWU 204 77 36 = (258741, 31169614, 12808808, 4386207994) := groupStats_204_77_36
private theorem hst_g6_2_19_36 : statsWU 286 94 45 = (552000, 91465825, 33588050, 17911113725) := groupStats_286_94_45
private theorem hst_g6_2_19_54 : statsWU 255 85 41 = (403515, 59724630, 22190189, 10436075370) := groupStats_255_85_41
private def ivs_g6_2_19 : List AQInterval := [⟨36, 297, 5, 2482543, 2657763, 0, 0, 0⟩, ⟨54, 260, 4, 2657764, 2821797, 19925511809, 18985205782, 0⟩, ⟨54, 266, 4, 2821798, 3092879, 12153816659, 9822291040, 0⟩, ⟨20, 217, 3, 3092880, 3595520, 10266333360, 9809366861, 0⟩, ⟨0, 182, 2, 3595521, 4426513, 29509799022, 29122812949, 0⟩, ⟨5, 254, 2, 4426514, 6000000, 40109240740, 39606418069, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156798, 15927738, 6541310, 1890544920)
  | 5 => (396900, 60466539, 21114303, 10944428859)
  | 20 => (258741, 31169614, 12808808, 4386207994)
  | 36 => (552000, 91465825, 33588050, 17911113725)
  | 54 => (403515, 59724630, 22190189, 10436075370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon false 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_19_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_19_36.symm | inr hi => subst hi; exact hst_g6_2_19_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_0 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) := groupStats_171_65_30
private theorem hst_g6_2_20_5 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private theorem hst_g6_2_20_13 : statsWU 197 74 34 = (231035, 26857460, 10979080, 3648998360) := groupStats_197_74_34
private theorem hst_g6_2_20_19 : statsWU 247 78 36 = (332519, 47337023, 16764071, 7993634253) := groupStats_247_78_36
private theorem hst_g6_2_20_20 : statsWU 203 77 36 = (257187, 30852598, 12729443, 4321536730) := groupStats_203_77_36
private theorem hst_g6_2_20_54 : statsWU 254 85 41 = (401625, 59242680, 22083460, 10313178120) := groupStats_254_85_41
private def ivs_g6_2_20 : List AQInterval := [⟨19, 255, 4, 2613614, 2724484, 11878409108, 11040193071, 0⟩, ⟨54, 263, 4, 2724485, 2948540, 19175376663, 18187500564, 0⟩, ⟨13, 209, 3, 2948541, 3289202, 16903639970, 16261280114, 0⟩, ⟨20, 222, 3, 3289203, 3871085, 3561074989, 2875323036, 0⟩, ⟨0, 186, 2, 3871086, 4864868, 8237714243, 8019042299, 0⟩, ⟨5, 253, 2, 4864869, 6000000, 0, 0, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 20) || ((i == 54))))))
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155682, 15735786, 6493260, 1857529176)
  | 5 => (395136, 59999079, 21018158, 10820551959)
  | 13 => (231035, 26857460, 10979080, 3648998360)
  | 19 => (332519, 47337023, 16764071, 7993634253)
  | 20 => (257187, 30852598, 12729443, 4321536730)
  | 54 => (401625, 59242680, 22083460, 10313178120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon false 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_20_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_20_20.symm | inr hi => subst hi; exact hst_g6_2_20_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_0 : statsWU 170 65 30 = (154566, 15544950, 6445210, 1824896220) := groupStats_170_65_30
private theorem hst_g6_2_21_5 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private theorem hst_g6_2_21_13 : statsWU 196 74 34 = (229600, 26574765, 10908730, 3593307445) := groupStats_196_74_34
private theorem hst_g6_2_21_20 : statsWU 202 77 36 = (255633, 30537136, 12650078, 4257497944) := groupStats_202_77_36
private theorem hst_g6_2_21_54 : statsWU 253 85 41 = (399735, 58762620, 21976731, 10191242880) := groupStats_253_85_41
private def ivs_g6_2_21 : List AQInterval := [⟨54, 266, 4, 2744685, 3042586, 25033361126, 23577589188, 0⟩, ⟨13, 212, 3, 3042587, 3458016, 14583217862, 14169802746, 0⟩, ⟨20, 226, 3, 3458017, 4032795, 7144172574, 6691842011, 0⟩, ⟨0, 189, 2, 4032796, 5080128, 6498383826, 6303917323, 0⟩, ⟨5, 255, 2, 5080129, 6000000, 0, 0, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 54)))))
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154566, 15544950, 6445210, 1824896220)
  | 5 => (393372, 59533383, 20922013, 10697608215)
  | 13 => (229600, 26574765, 10908730, 3593307445)
  | 20 => (255633, 30537136, 12650078, 4257497944)
  | 54 => (399735, 58762620, 21976731, 10191242880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon false 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => subst hi; exact hpT_g6_2_54.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_21_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_21_20.symm | inr hi => subst hi; exact hst_g6_2_21_54.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_0 : statsWU 169 65 30 = (153450, 15355230, 6397160, 1792643820) := groupStats_169_65_30
private theorem hst_g6_2_22_5 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private theorem hst_g6_2_22_20 : statsWU 201 77 36 = (254079, 30223228, 12570713, 4194088528) := groupStats_201_77_36
private theorem hst_g6_2_22_54 : statsWU 252 85 41 = (397845, 58284450, 21870002, 10070265870) := groupStats_252_85_41
private theorem hst_g6_2_22_55 : statsWU 188 65 29 = (173715, 19047230, 7251440, 2459347820) := groupStats_188_65_29
private def ivs_g6_2_22 : List AQInterval := [⟨54, 270, 4, 2875756, 3221216, 2718043843, 1729350159, 0⟩, ⟨20, 220, 3, 3221217, 3732053, 6681356753, 6226060436, 0⟩, ⟨0, 183, 2, 3732054, 4572968, 14738620844, 14519361950, 0⟩, ⟨55, 208, 2, 4572969, 5368752, 6259926605, 5988778852, 0⟩, ⟨5, 257, 2, 5368753, 6000000, 0, 0, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 54) || ((i == 55)))))
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153450, 15355230, 6397160, 1792643820)
  | 5 => (391608, 59069451, 20825868, 10575594099)
  | 20 => (254079, 30223228, 12570713, 4194088528)
  | 54 => (397845, 58284450, 21870002, 10070265870)
  | 55 => (173715, 19047230, 7251440, 2459347820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon false 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_54.symm | inr hi => subst hi; exact hpT_g6_2_55.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_22_54.symm | inr hi => subst hi; exact hst_g6_2_22_55.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_0 : statsWU 168 65 30 = (152334, 15166626, 6349110, 1760769744) := groupStats_168_65_30
private theorem hst_g6_2_23_5 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private theorem hst_g6_2_23_13 : statsWU 194 74 34 = (226730, 26013680, 10768030, 3483614610) := groupStats_194_74_34
private theorem hst_g6_2_23_20 : statsWU 200 77 36 = (252525, 29910874, 12491348, 4131305374) := groupStats_200_77_36
private theorem hst_g6_2_23_55 : statsWU 187 65 29 = (172605, 18838550, 7203765, 2420115980) := groupStats_187_65_29
private def ivs_g6_2_23 : List AQInterval := [⟨13, 211, 3, 3006827, 3305112, 24821825874, 23810969245, 0⟩, ⟨20, 222, 3, 3305113, 3845472, 0, 0, 0⟩, ⟨0, 185, 2, 3845473, 4751892, 9882367648, 9690172149, 0⟩, ⟨55, 211, 2, 4751893, 5572960, 3951910586, 3729174520, 0⟩, ⟨5, 258, 2, 5572961, 6000000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 55)))))
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152334, 15166626, 6349110, 1760769744)
  | 5 => (389844, 58607283, 20729723, 10454506083)
  | 13 => (226730, 26013680, 10768030, 3483614610)
  | 20 => (252525, 29910874, 12491348, 4131305374)
  | 55 => (172605, 18838550, 7203765, 2420115980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon false 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_20.symm | inr hi => subst hi; exact hpT_g6_2_55.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_23_20.symm | inr hi => subst hi; exact hst_g6_2_23_55.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_5 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_41
private theorem hst_g6_2_24_36 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) := groupStats_281_94_45
private theorem hst_g6_2_24_55 : statsWU 186 65 29 = (171495, 18630980, 7156090, 2381300390) := groupStats_186_65_29
private def ivs_g6_2_24 : List AQInterval := [⟨36, 296, 4, 3137898, 3417683, 64277331163, 61171106630, 0⟩, ⟨36, 303, 4, 3417684, 3777439, 7146410798, 5801818229, 0⟩, ⟨36, 311, 4, 3777440, 4057383, 0, 0, 0⟩, ⟨5, 276, 3, 4057384, 4368948, 32776698142, 31886472439, 0⟩, ⟨55, 205, 2, 4368949, 5055225, 20512716584, 20243774550, 0⟩, ⟨36, 278, 2, 5055226, 6000000, 252950032332, 252245806642, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (388080, 58146879, 20633578, 10334340639)
  | 36 => (540500, 88199825, 32869875, 16983546725)
  | 55 => (171495, 18630980, 7156090, 2381300390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon false 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_55.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_24_36.symm | inr hi => subst hi; exact hst_g6_2_24_55.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_5 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_41
private theorem hst_g6_2_25_36 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) := groupStats_280_94_45
private theorem hst_g6_2_25_55 : statsWU 185 65 29 = (170385, 18424520, 7108415, 2342898830) := groupStats_185_65_29
private def ivs_g6_2_25 : List AQInterval := [⟨36, 302, 4, 3268969, 3656322, 51916969552, 49997027731, 0⟩, ⟨36, 309, 4, 3656323, 3992189, 0, 0, 0⟩, ⟨5, 274, 3, 3992190, 4191002, 48788196086, 47422618311, 0⟩, ⟨55, 201, 2, 4191003, 4709982, 24565682397, 24257614866, 0⟩, ⟨55, 210, 2, 4709983, 5514613, 2232673382, 2010147830, 0⟩, ⟨5, 263, 2, 5514614, 6000000, 0, 0, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386316, 57688239, 20537433, 10215094239)
  | 36 => (538200, 87553525, 32726240, 16801936425)
  | 55 => (170385, 18424520, 7108415, 2342898830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon false 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_55.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_25_36.symm | inr hi => subst hi; exact hst_g6_2_25_55.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_5 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) := groupStats_258_82_41
private theorem hst_g6_2_26_36 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) := groupStats_279_94_45
private theorem hst_g6_2_26_55 : statsWU 184 65 29 = (169275, 18219170, 7060740, 2304909080) := groupStats_184_65_29
private def ivs_g6_2_26 : List AQInterval := [⟨36, 306, 4, 3400040, 3843896, 22121456806, 20778109239, 0⟩, ⟨36, 313, 4, 3843897, 4085933, 0, 0, 0⟩, ⟨5, 276, 3, 4085934, 4349025, 30427931960, 29515420757, 0⟩, ⟨55, 204, 2, 4349026, 4996850, 16818682581, 16554797158, 0⟩, ⟨55, 214, 2, 4996851, 5765762, 0, 0, 0⟩, ⟨5, 264, 2, 5765763, 6000000, 0, 0, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384552, 57231363, 20441288, 10096763355)
  | 36 => (535900, 86909525, 32582605, 16621616425)
  | 55 => (169275, 18219170, 7060740, 2304909080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon false 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => subst hi; exact hpT_g6_2_55.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_26_36.symm | inr hi => subst hi; exact hst_g6_2_26_55.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_5 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) := groupStats_257_82_41
private theorem hst_g6_2_27_36 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) := groupStats_278_94_45
private theorem hst_g6_2_27_55 : statsWU 183 65 29 = (168165, 18014930, 7013065, 2267328920) := groupStats_183_65_29
private theorem hst_g6_2_27_56 : statsWU 153 52 23 = (92160, 8204100, 3073160, 861790860) := groupStats_153_52_23
private def ivs_g6_2_27 : List AQInterval := [⟨36, 310, 4, 3531111, 4004097, 0, 0, 0⟩, ⟨56, 177, 2, 4004098, 4087536, 0, 0, 0⟩, ⟨5, 276, 3, 4087537, 4334886, 33685284344, 32770634694, 0⟩, ⟨55, 204, 2, 4334887, 4970161, 20410476551, 20010177313, 0⟩, ⟨55, 214, 2, 4970162, 5761646, 0, 0, 0⟩, ⟨5, 266, 2, 5761647, 6000000, 55986687140, 55535522189, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55) || ((i == 56))))
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382788, 56776251, 20345143, 9979344459)
  | 36 => (533600, 86267825, 32438970, 16442582125)
  | 55 => (168165, 18014930, 7013065, 2267328920)
  | 56 => (92160, 8204100, 3073160, 861790860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon false 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_55.symm | inr hi => subst hi; exact hpT_g6_2_56.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_27_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_27_55.symm | inr hi => subst hi; exact hst_g6_2_27_56.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_0 : statsWU 163 65 30 = (146754, 14240346, 6108860, 1606996104) := groupStats_163_65_30
private def ivs_g6_2_28 : List AQInterval := [⟨0, 180, 2, 3662182, 4081140, 32741992449, 32249190153, 0⟩, ⟨0, 189, 2, 4081141, 5009100, 6123272949, 5882554556, 0⟩, ⟨0, 202, 2, 5009101, 5783018, 0, 0, 0⟩, ⟨0, 161, 1, 5783019, 6000000, 38384838000, 38349215696, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146754, 14240346, 6108860, 1606996104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon false 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_0 : statsWU 162 65 30 = (145638, 14058438, 6060810, 1577345100) := groupStats_162_65_30
private def ivs_g6_2_29 : List AQInterval := [⟨0, 185, 2, 3793253, 4510522, 28467477846, 28128005819, 0⟩, ⟨0, 196, 2, 4510523, 5475644, 0, 0, 0⟩, ⟨0, 163, 1, 5475645, 6000000, 47080279875, 46981905077, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145638, 14058438, 6060810, 1577345100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon false 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_0 : statsWU 161 65 30 = (144522, 13877646, 6012760, 1548056796) := groupStats_161_65_30
private def ivs_g6_2_30 : List AQInterval := [⟨0, 187, 2, 3924324, 4788434, 12699096446, 12395586605, 0⟩, ⟨0, 200, 2, 4788435, 5664308, 0, 0, 0⟩, ⟨0, 163, 1, 5664309, 6000000, 37764392180, 37673473306, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144522, 13877646, 6012760, 1548056796)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon false 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_0 : statsWU 160 65 30 = (143406, 13697970, 5964710, 1519128960) := groupStats_160_65_30
private def ivs_g6_2_31 : List AQInterval := [⟨0, 190, 2, 4055395, 5016599, 7811077489, 7572975545, 0⟩, ⟨0, 202, 2, 5016600, 5721882, 0, 0, 0⟩, ⟨0, 163, 1, 5721883, 6000000, 39698894767, 39596943122, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143406, 13697970, 5964710, 1519128960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon false 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_0 : statsWU 159 65 30 = (142290, 13519410, 5916660, 1490559360) := groupStats_159_65_30
private def ivs_g6_2_32 : List AQInterval := [⟨0, 193, 2, 4186466, 5217419, 4287160008, 4094752104, 0⟩, ⟨0, 204, 2, 5217420, 5749228, 0, 0, 0⟩, ⟨0, 163, 1, 5749229, 6000000, 44179758880, 44010389827, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142290, 13519410, 5916660, 1490559360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon false 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_33_0 : statsWU 158 65 30 = (141174, 13341966, 5868610, 1462345764) := groupStats_158_65_30
private def ivs_g6_2_33 : List AQInterval := [⟨0, 196, 2, 4317537, 5386546, 2295168498, 2077451753, 0⟩, ⟨0, 205, 2, 5386547, 5707649, 0, 0, 0⟩, ⟨0, 164, 1, 5707650, 6000000, 42501174454, 42366612735, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141174, 13341966, 5868610, 1462345764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_33 : checkProfileCanon false 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_34_0 : statsWU 157 65 30 = (140058, 13165638, 5820560, 1434485940) := groupStats_157_65_30
private def ivs_g6_2_34 : List AQInterval := [⟨0, 198, 2, 4448608, 5481258, 0, 0, 0⟩, ⟨0, 204, 2, 5481259, 5652544, 0, 0, 0⟩, ⟨0, 164, 1, 5652545, 6000000, 55089674157, 54605770702, 0⟩]
private def mask_g6_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140058, 13165638, 5820560, 1434485940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_34 : checkProfileCanon false 34 6 2 ivs_g6_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_34) (mask := mask_g6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_35_0 : statsWU 156 65 30 = (138942, 12990426, 5772510, 1406977656) := groupStats_156_65_30
private def ivs_g6_2_35 : List AQInterval := [⟨0, 200, 2, 4579679, 5528706, 0, 0, 0⟩, ⟨0, 203, 2, 5528707, 5588750, 0, 0, 0⟩, ⟨0, 165, 1, 5588751, 6000000, 60578549935, 60248708166, 0⟩]
private def mask_g6_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138942, 12990426, 5772510, 1406977656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_35 : checkProfileCanon false 35 6 2 ivs_g6_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_35) (mask := mask_g6_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_36_36 : statsWU 269 94 45 = (512900, 80596025, 31146255, 14888370925) := groupStats_269_94_45
private def ivs_g6_2_36 : List AQInterval := [⟨36, 307, 3, 4710750, 5380827, 53228737453, 51762038590, 0⟩, ⟨36, 319, 3, 5380828, 6000000, 0, 0, 0⟩]
private def mask_g6_2_36 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (512900, 80596025, 31146255, 14888370925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_36 : checkProfileCanon false 36 6 2 ivs_g6_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_36) (mask := mask_g6_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_36_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_37_36 : statsWU 268 94 45 = (510600, 79977325, 31002620, 14721940625) := groupStats_268_94_45
private def ivs_g6_2_37 : List AQInterval := [⟨36, 310, 3, 4841821, 5572526, 29301723183, 28145751203, 0⟩, ⟨36, 319, 3, 5572527, 6000000, 0, 0, 0⟩]
private def mask_g6_2_37 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (510600, 79977325, 31002620, 14721940625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_37 : checkProfileCanon false 37 6 2 ivs_g6_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_37) (mask := mask_g6_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_37_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_38_36 : statsWU 267 94 45 = (508300, 79360925, 30858985, 14556745425) := groupStats_267_94_45
private def ivs_g6_2_38 : List AQInterval := [⟨36, 313, 3, 4972892, 5745591, 10332109851, 9069914021, 0⟩, ⟨36, 319, 3, 5745592, 6000000, 0, 0, 0⟩]
private def mask_g6_2_38 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (508300, 79360925, 30858985, 14556745425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_38 : checkProfileCanon false 38 6 2 ivs_g6_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_38) (mask := mask_g6_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_38_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_39_36 : statsWU 266 94 45 = (506000, 78746825, 30715350, 14392780725) := groupStats_266_94_45
private def ivs_g6_2_39 : List AQInterval := [⟨36, 317, 3, 5103963, 5907164, 10056746150, 9056042238, 0⟩, ⟨36, 319, 3, 5907165, 6000000, 0, 0, 0⟩]
private def mask_g6_2_39 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (506000, 78746825, 30715350, 14392780725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_39 : checkProfileCanon false 39 6 2 ivs_g6_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_39) (mask := mask_g6_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_39_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_40_36 : statsWU 265 94 45 = (503700, 78135025, 30571715, 14230041925) := groupStats_265_94_45
private def ivs_g6_2_40 : List AQInterval := [⟨36, 319, 3, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_2_40 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503700, 78135025, 30571715, 14230041925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_40 : checkProfileCanon false 40 6 2 ivs_g6_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_40) (mask := mask_g6_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_40_36.symm)
    (by decide +kernel)

private theorem hst_g6_2_41_36 : statsWU 264 94 45 = (501400, 77525525, 30428080, 14068524425) := groupStats_264_94_45
private def ivs_g6_2_41 : List AQInterval := [⟨36, 320, 3, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_2_41 (i : Nat) : Bool := (i == 36)
private def pSt_g6_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501400, 77525525, 30428080, 14068524425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_41 : checkProfileCanon false 41 6 2 ivs_g6_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_41) (mask := mask_g6_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_36.symm)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_41_36.symm)
    (by decide +kernel)

theorem groupLo_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | 33 => exact ⟨ivs_g6_2_33, hpr_g6_2_33⟩
  | 34 => exact ⟨ivs_g6_2_34, hpr_g6_2_34⟩
  | 35 => exact ⟨ivs_g6_2_35, hpr_g6_2_35⟩
  | 36 => exact ⟨ivs_g6_2_36, hpr_g6_2_36⟩
  | 37 => exact ⟨ivs_g6_2_37, hpr_g6_2_37⟩
  | 38 => exact ⟨ivs_g6_2_38, hpr_g6_2_38⟩
  | 39 => exact ⟨ivs_g6_2_39, hpr_g6_2_39⟩
  | 40 => exact ⟨ivs_g6_2_40, hpr_g6_2_40⟩
  | 41 => exact ⟨ivs_g6_2_41, hpr_g6_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
