import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g3_1_0 := baseRank_68_31
private abbrev pT_g3_1_0 := tailRank_68_31
private theorem hpT_g3_1_0 : buildWUTables 68 31 = (pB_g3_1_0, pT_g3_1_0) := rank_eq_68_31
private abbrev pB_g3_1_1 := baseRank_70_35
private abbrev pT_g3_1_1 := tailRank_70_35
private theorem hpT_g3_1_1 : buildWUTables 70 35 = (pB_g3_1_1, pT_g3_1_1) := rank_eq_70_35
private abbrev pB_g3_1_3 := baseRank_52_24
private abbrev pT_g3_1_3 := tailRank_52_24
private theorem hpT_g3_1_3 : buildWUTables 52 24 = (pB_g3_1_3, pT_g3_1_3) := rank_eq_52_24
private abbrev pB_g3_1_4 := baseRank_71_35
private abbrev pT_g3_1_4 := tailRank_71_35
private theorem hpT_g3_1_4 : buildWUTables 71 35 = (pB_g3_1_4, pT_g3_1_4) := rank_eq_71_35
private abbrev pB_g3_1_5 := baseRank_85_42
private abbrev pT_g3_1_5 := tailRank_85_42
private theorem hpT_g3_1_5 : buildWUTables 85 42 = (pB_g3_1_5, pT_g3_1_5) := rank_eq_85_42
private abbrev pB_g3_1_13 := baseRank_77_35
private abbrev pT_g3_1_13 := tailRank_77_35
private theorem hpT_g3_1_13 : buildWUTables 77 35 = (pB_g3_1_13, pT_g3_1_13) := rank_eq_77_35
private abbrev pB_g3_1_14 := baseRank_76_35
private abbrev pT_g3_1_14 := tailRank_76_35
private theorem hpT_g3_1_14 : buildWUTables 76 35 = (pB_g3_1_14, pT_g3_1_14) := rank_eq_76_35
private abbrev pB_g3_1_34 := baseRank_98_47
private abbrev pT_g3_1_34 := tailRank_98_47
private theorem hpT_g3_1_34 : buildWUTables 98 47 = (pB_g3_1_34, pT_g3_1_34) := rank_eq_98_47
private abbrev pB_g3_1_62 := baseRank_89_43
private abbrev pT_g3_1_62 := tailRank_89_43
private theorem hpT_g3_1_62 : buildWUTables 89 43 = (pB_g3_1_62, pT_g3_1_62) := rank_eq_89_43
private abbrev pB_g3_1_63 := baseRank_132_61
private abbrev pT_g3_1_63 := tailRank_132_61
private theorem hpT_g3_1_63 : buildWUTables 132 61 = (pB_g3_1_63, pT_g3_1_63) := rank_eq_132_61
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g3_1_0, pT_g3_1_0)
  | 1 => (pB_g3_1_1, pT_g3_1_1)
  | 3 => (pB_g3_1_3, pT_g3_1_3)
  | 4 => (pB_g3_1_4, pT_g3_1_4)
  | 5 => (pB_g3_1_5, pT_g3_1_5)
  | 13 => (pB_g3_1_13, pT_g3_1_13)
  | 14 => (pB_g3_1_14, pT_g3_1_14)
  | 34 => (pB_g3_1_34, pT_g3_1_34)
  | 62 => (pB_g3_1_62, pT_g3_1_62)
  | 63 => (pB_g3_1_63, pT_g3_1_63)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_1 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) := groupStats_267_70_35
private theorem hst_g3_1_2_5 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := groupStats_282_85_42
private def ivs_g3_1_2 : List AQInterval := [⟨1, 220, 11, 262139, 856795, 22499139225, 20781406228, 0⟩, ⟨5, 203, 2, 856796, 6950000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 1) || ((i == 5))
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (301968, 45457308, 13763190, 8241625260)
  | 5 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon true 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_1.symm | inr hi => subst hi; exact hpT_g3_1_5.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_2_1.symm | inr hi => subst hi; exact hst_g3_1_2_5.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_0 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) := groupStats_188_68_31
private theorem hst_g3_1_3_4 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) := groupStats_256_71_35
private def ivs_g3_1_3 : List AQInterval := [⟨4, 218, 11, 393210, 906747, 1510461386, 0, 0⟩, ⟨0, 123, 1, 906748, 6950000, 162622036233, 162821145262, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 0) || ((i == 4))
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188480, 20796336, 8234192, 2691227792)
  | 4 => (295038, 42853992, 13620366, 7463409342)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon true 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_4.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_3_0.symm | inr hi => subst hi; exact hst_g3_1_3_4.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_3 : statsWU 187 52 24 = (117450, 12464200, 3953450, 1586745150) := groupStats_187_52_24
private theorem hst_g3_1_4_5 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_42
private theorem hst_g3_1_4_62 : statsWU 342 89 43 = (617298, 118935850, 35791976, 27605428004) := groupStats_342_89_43
private def ivs_g3_1_4 : List AQInterval := [⟨62, 294, 13, 524281, 906124, 18185566606, 9437424879, 0⟩, ⟨3, 156, 5, 906125, 1997982, 34515775532, 34154342781, 0⟩, ⟨5, 251, 3, 1997983, 6950000, 0, 0, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 62)))
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (117450, 12464200, 3953450, 1586745150)
  | 5 => (451242, 72464546, 24898720, 13846880124)
  | 62 => (617298, 118935850, 35791976, 27605428004)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon true 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_62.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_4_5.symm | inr hi => subst hi; exact hst_g3_1_4_62.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_0 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) := groupStats_179_68_31
private theorem hst_g3_1_12_5 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_42
private theorem hst_g3_1_12_63 : statsWU 354 132 61 = (1290096, 269241324, 109660113, 65652374244) := groupStats_354_132_61
private def ivs_g3_1_12 : List AQInterval := [⟨63, 377, 12, 1572849, 2080009, 20564187072, 12166121318, 0⟩, ⟨0, 146, 2, 2080010, 5039107, 96899440734, 96783281463, 0⟩, ⟨5, 316, 4, 5039108, 6950000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 63)))
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (177536, 18782640, 7741568, 2320634768)
  | 5 => (436106, 68279442, 24043536, 12689619404)
  | 63 => (1290096, 269241324, 109660113, 65652374244)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon true 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_63.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_12_5.symm | inr hi => subst hi; exact hst_g3_1_12_63.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_5 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_42
private theorem hst_g3_1_13_34 : statsWU 246 98 47 = (494208, 72375056, 31140880, 12316148624) := groupStats_246_98_47
private def ivs_g3_1_13 : List AQInterval := [⟨34, 272, 8, 1703920, 2536438, 5068209594, 3019717609, 0⟩, ⟨5, 200, 1, 2536439, 6950000, 455808589697, 455695458964, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 5) || ((i == 34))
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (434214, 67764818, 23936638, 12549641676)
  | 34 => (494208, 72375056, 31140880, 12316148624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon true 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_34.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_13_5.symm | inr hi => subst hi; exact hst_g3_1_13_34.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_5 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) := groupStats_270_85_42
private theorem hst_g3_1_14_13 : statsWU 203 77 35 = (256194, 30732702, 12655482, 4304792436) := groupStats_203_77_35
private def ivs_g3_1_14 : List AQInterval := [⟨13, 222, 6, 1834991, 2855837, 4668837630, 3844898842, 0⟩, ⟨5, 220, 2, 2855838, 6950000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (432322, 67252086, 23829740, 12410691304)
  | 13 => (256194, 30732702, 12655482, 4304792436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon true 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_13.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_14_5.symm | inr hi => subst hi; exact hst_g3_1_14_13.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_0 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) := groupStats_176_68_31
private def ivs_g3_1_15 : List AQInterval := [⟨0, 197, 5, 1966062, 3195443, 0, 0, 0⟩, ⟨0, 161, 2, 3195444, 6950000, 0, 0, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (173888, 18133296, 7577360, 2205049104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon true 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_0 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) := groupStats_175_68_31
private def ivs_g3_1_16 : List AQInterval := [⟨0, 203, 5, 2097133, 3266383, 0, 0, 0⟩, ⟨0, 162, 2, 3266384, 6950000, 0, 0, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (172672, 17919280, 7522624, 2167382288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon true 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_0 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) := groupStats_174_68_31
private def ivs_g3_1_17 : List AQInterval := [⟨0, 189, 4, 2228204, 3748770, 32093045848, 31519952138, 0⟩, ⟨0, 163, 2, 3748771, 6950000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171456, 17706480, 7467888, 2130142288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon true 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_17_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_0 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) := groupStats_173_68_31
private def ivs_g3_1_18 : List AQInterval := [⟨0, 194, 4, 2359275, 4010504, 11709431982, 11186800062, 0⟩, ⟨0, 163, 2, 4010505, 6950000, 0, 0, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170240, 17494896, 7413152, 2093326672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon true 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_0 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) := groupStats_172_68_31
private def ivs_g3_1_19 : List AQInterval := [⟨0, 200, 4, 2490346, 4209243, 6057800970, 5670340430, 0⟩, ⟨0, 165, 2, 4209244, 6950000, 0, 0, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169024, 17284528, 7358416, 2056933008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon true 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_0 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) := groupStats_171_68_31
private def ivs_g3_1_20 : List AQInterval := [⟨0, 174, 3, 2621417, 4364226, 49711042448, 48995069185, 0⟩, ⟨0, 221, 3, 4364227, 6950000, 0, 0, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167808, 17075376, 7303680, 2020958864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon true 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_0 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) := groupStats_170_68_31
private def ivs_g3_1_21 : List AQInterval := [⟨0, 182, 3, 2752488, 4833646, 38326046135, 37786973613, 0⟩, ⟨0, 222, 3, 4833647, 6950000, 0, 0, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166592, 16867440, 7248944, 1985401808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon true 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_0 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) := groupStats_169_68_31
private def ivs_g3_1_22 : List AQInterval := [⟨0, 187, 3, 2883559, 5108605, 28852494627, 28385595509, 0⟩, ⟨0, 223, 3, 5108606, 6950000, 0, 0, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165376, 16660720, 7194208, 1950259408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon true 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_0 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) := groupStats_168_68_31
private def ivs_g3_1_23 : List AQInterval := [⟨0, 191, 3, 3014630, 5343610, 17222476829, 16897798645, 0⟩, ⟨0, 225, 3, 5343611, 6950000, 0, 0, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164160, 16455216, 7139472, 1915529232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon true 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_0 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) := groupStats_167_68_31
private def ivs_g3_1_24 : List AQInterval := [⟨0, 195, 3, 3145701, 5543806, 9396213965, 9045325744, 0⟩, ⟨0, 227, 3, 5543807, 6950000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162944, 16250928, 7084736, 1881208848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon true 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_0 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) := groupStats_166_68_31
private def ivs_g3_1_25 : List AQInterval := [⟨0, 199, 3, 3276772, 5730005, 2811595558, 2520979363, 0⟩, ⟨0, 229, 3, 5730006, 6950000, 0, 0, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161728, 16047856, 7030000, 1847295824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon true 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_0 : statsWU 165 68 31 = (160512, 15846000, 6975264, 1813787728) := groupStats_165_68_31
private def ivs_g3_1_26 : List AQInterval := [⟨0, 165, 2, 3407843, 6115532, 57026842336, 56759113652, 0⟩, ⟨0, 231, 3, 6115533, 6950000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160512, 15846000, 6975264, 1813787728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon true 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_0 : statsWU 164 68 31 = (159296, 15645360, 6920528, 1780682128) := groupStats_164_68_31
private def ivs_g3_1_27 : List AQInterval := [⟨0, 171, 2, 3538914, 6532928, 56636458330, 56326996299, 0⟩, ⟨0, 237, 3, 6532929, 6950000, 0, 0, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159296, 15645360, 6920528, 1780682128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon true 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_0 : statsWU 163 68 31 = (158080, 15445936, 6865792, 1747976592) := groupStats_163_68_31
private def ivs_g3_1_28 : List AQInterval := [⟨0, 174, 2, 3669985, 6856797, 42996076220, 42697120327, 0⟩, ⟨0, 194, 2, 6856798, 6950000, 0, 0, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158080, 15445936, 6865792, 1747976592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon true 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_29_0 : statsWU 162 68 31 = (156864, 15247728, 6811056, 1715668688) := groupStats_162_68_31
private def ivs_g3_1_29 : List AQInterval := [⟨0, 172, 2, 3801056, 6950000, 12347159380, 12183696770, 0⟩]
private def mask_g3_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156864, 15247728, 6811056, 1715668688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_29 : checkProfileCanon true 29 3 1 ivs_g3_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_29) (mask := mask_g3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_30_0 : statsWU 161 68 31 = (155648, 15050736, 6756320, 1683755984) := groupStats_161_68_31
private def ivs_g3_1_30 : List AQInterval := [⟨0, 172, 2, 3932127, 6950000, 0, 0, 0⟩]
private def mask_g3_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155648, 15050736, 6756320, 1683755984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_30 : checkProfileCanon true 30 3 1 ivs_g3_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_30) (mask := mask_g3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_31_0 : statsWU 160 68 31 = (154432, 14854960, 6701584, 1652236048) := groupStats_160_68_31
private def ivs_g3_1_31 : List AQInterval := [⟨0, 172, 2, 4063198, 6950000, 0, 0, 0⟩]
private def mask_g3_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154432, 14854960, 6701584, 1652236048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_31 : checkProfileCanon true 31 3 1 ivs_g3_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_31) (mask := mask_g3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_32_0 : statsWU 159 68 31 = (153216, 14660400, 6646848, 1621106448) := groupStats_159_68_31
private def ivs_g3_1_32 : List AQInterval := [⟨0, 173, 2, 4194269, 6950000, 0, 0, 0⟩]
private def mask_g3_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153216, 14660400, 6646848, 1621106448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_32 : checkProfileCanon true 32 3 1 ivs_g3_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_32) (mask := mask_g3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_33_0 : statsWU 158 68 31 = (152000, 14467056, 6592112, 1590364752) := groupStats_158_68_31
private def ivs_g3_1_33 : List AQInterval := [⟨0, 174, 2, 4325340, 6950000, 0, 0, 0⟩]
private def mask_g3_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152000, 14467056, 6592112, 1590364752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_33 : checkProfileCanon true 33 3 1 ivs_g3_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_33) (mask := mask_g3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_34_0 : statsWU 157 68 31 = (150784, 14274928, 6537376, 1560008528) := groupStats_157_68_31
private def ivs_g3_1_34 : List AQInterval := [⟨0, 175, 2, 4456411, 6950000, 0, 0, 0⟩]
private def mask_g3_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150784, 14274928, 6537376, 1560008528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_34 : checkProfileCanon true 34 3 1 ivs_g3_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_34) (mask := mask_g3_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_35_0 : statsWU 156 68 31 = (149568, 14084016, 6482640, 1530035344) := groupStats_156_68_31
private def ivs_g3_1_35 : List AQInterval := [⟨0, 176, 2, 4587482, 6950000, 0, 0, 0⟩]
private def mask_g3_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149568, 14084016, 6482640, 1530035344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_35 : checkProfileCanon true 35 3 1 ivs_g3_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_35) (mask := mask_g3_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_36_0 : statsWU 155 68 31 = (148352, 13894320, 6427904, 1500442768) := groupStats_155_68_31
private def ivs_g3_1_36 : List AQInterval := [⟨0, 177, 2, 4718553, 6950000, 0, 0, 0⟩]
private def mask_g3_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148352, 13894320, 6427904, 1500442768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_36 : checkProfileCanon true 36 3 1 ivs_g3_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_36) (mask := mask_g3_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_37_0 : statsWU 154 68 31 = (147136, 13705840, 6373168, 1471228368) := groupStats_154_68_31
private def ivs_g3_1_37 : List AQInterval := [⟨0, 177, 2, 4849624, 6950000, 0, 0, 0⟩]
private def mask_g3_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147136, 13705840, 6373168, 1471228368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_37 : checkProfileCanon true 37 3 1 ivs_g3_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_37) (mask := mask_g3_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_38_0 : statsWU 153 68 31 = (145920, 13518576, 6318432, 1442389712) := groupStats_153_68_31
private def ivs_g3_1_38 : List AQInterval := [⟨0, 178, 2, 4980695, 6950000, 0, 0, 0⟩]
private def mask_g3_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145920, 13518576, 6318432, 1442389712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_38 : checkProfileCanon true 38 3 1 ivs_g3_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_38) (mask := mask_g3_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_39_14 : statsWU 235 76 35 = (299376, 40672170, 14691600, 6541635870) := groupStats_235_76_35
private def ivs_g3_1_39 : List AQInterval := [⟨14, 267, 3, 5111766, 6370180, 5668103345, 5635017165, 0⟩, ⟨14, 284, 3, 6370181, 6950000, 0, 0, 0⟩]
private def mask_g3_1_39 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (299376, 40672170, 14691600, 6541635870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_39 : checkProfileCanon true 39 3 1 ivs_g3_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_39) (mask := mask_g3_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_39_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_40_14 : statsWU 234 76 35 = (297864, 40316850, 14615454, 6458135670) := groupStats_234_76_35
private def ivs_g3_1_40 : List AQInterval := [⟨14, 273, 3, 5242837, 6696180, 0, 0, 0⟩, ⟨14, 290, 3, 6696181, 6950000, 0, 0, 0⟩]
private def mask_g3_1_40 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (297864, 40316850, 14615454, 6458135670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_40 : checkProfileCanon true 40 3 1 ivs_g3_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_40) (mask := mask_g3_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_40_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_41_14 : statsWU 233 76 35 = (296352, 39963042, 14539308, 6375344598) := groupStats_233_76_35
private def ivs_g3_1_41 : List AQInterval := [⟨14, 277, 3, 5373908, 6850632, 0, 0, 0⟩, ⟨14, 292, 3, 6850633, 6950000, 0, 0, 0⟩]
private def mask_g3_1_41 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (296352, 39963042, 14539308, 6375344598)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_41 : checkProfileCanon true 41 3 1 ivs_g3_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_41) (mask := mask_g3_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_41_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_42_14 : statsWU 232 76 35 = (294840, 39610746, 14463162, 6293259630) := groupStats_232_76_35
private def ivs_g3_1_42 : List AQInterval := [⟨14, 281, 3, 5504979, 6950000, 0, 0, 0⟩]
private def mask_g3_1_42 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (294840, 39610746, 14463162, 6293259630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_42 : checkProfileCanon true 42 3 1 ivs_g3_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_42) (mask := mask_g3_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_42_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_43_0 : statsWU 148 68 31 = (139840, 12600496, 6044752, 1303747472) := groupStats_148_68_31
private def ivs_g3_1_43 : List AQInterval := [⟨0, 185, 2, 5636050, 6950000, 0, 0, 0⟩]
private def mask_g3_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139840, 12600496, 6044752, 1303747472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_43 : checkProfileCanon true 43 3 1 ivs_g3_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_43) (mask := mask_g3_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_44_0 : statsWU 147 68 31 = (138624, 12420528, 5990016, 1277112208) := groupStats_147_68_31
private def ivs_g3_1_44 : List AQInterval := [⟨0, 186, 2, 5767121, 6950000, 0, 0, 0⟩]
private def mask_g3_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138624, 12420528, 5990016, 1277112208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_44 : checkProfileCanon true 44 3 1 ivs_g3_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_44) (mask := mask_g3_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_45_0 : statsWU 146 68 31 = (137408, 12241776, 5935280, 1250835664) := groupStats_146_68_31
private def ivs_g3_1_45 : List AQInterval := [⟨0, 189, 2, 5898192, 6950000, 0, 0, 0⟩]
private def mask_g3_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137408, 12241776, 5935280, 1250835664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_45 : checkProfileCanon true 45 3 1 ivs_g3_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_45) (mask := mask_g3_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_46_0 : statsWU 145 68 31 = (136192, 12064240, 5880544, 1224915408) := groupStats_145_68_31
private def ivs_g3_1_46 : List AQInterval := [⟨0, 192, 2, 6029263, 6950000, 0, 0, 0⟩]
private def mask_g3_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (136192, 12064240, 5880544, 1224915408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_46 : checkProfileCanon true 46 3 1 ivs_g3_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_46) (mask := mask_g3_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_47_14 : statsWU 227 76 35 = (287280, 37871946, 14082432, 5893320510) := groupStats_227_76_35
private def ivs_g3_1_47 : List AQInterval := [⟨14, 246, 2, 6160334, 6950000, 57806759856, 57488455417, 0⟩]
private def mask_g3_1_47 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287280, 37871946, 14082432, 5893320510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_47 : checkProfileCanon true 47 3 1 ivs_g3_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_47) (mask := mask_g3_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_47_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_48_14 : statsWU 226 76 35 = (285768, 37528722, 14006286, 5815408662) := groupStats_226_76_35
private def ivs_g3_1_48 : List AQInterval := [⟨14, 248, 2, 6291405, 6950000, 32114909727, 31840422512, 0⟩]
private def mask_g3_1_48 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (285768, 37528722, 14006286, 5815408662)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_48 : checkProfileCanon true 48 3 1 ivs_g3_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_48) (mask := mask_g3_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_48_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_49_14 : statsWU 225 76 35 = (284256, 37187010, 13930140, 5738181750) := groupStats_225_76_35
private def ivs_g3_1_49 : List AQInterval := [⟨14, 249, 2, 6422476, 6950000, 11220602436, 10997734170, 0⟩]
private def mask_g3_1_49 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (284256, 37187010, 13930140, 5738181750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_49 : checkProfileCanon true 49 3 1 ivs_g3_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_49) (mask := mask_g3_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_49_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_50_14 : statsWU 224 76 35 = (282744, 36846810, 13853994, 5661636750) := groupStats_224_76_35
private def ivs_g3_1_50 : List AQInterval := [⟨14, 251, 2, 6553547, 6950000, 0, 0, 0⟩]
private def mask_g3_1_50 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (282744, 36846810, 13853994, 5661636750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_50 : checkProfileCanon true 50 3 1 ivs_g3_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_50) (mask := mask_g3_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_50_14.symm)
    (by decide +kernel)

theorem groupHi_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 50) (hok : d < 5 ∨ 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | 29 => exact ⟨ivs_g3_1_29, hpr_g3_1_29⟩
  | 30 => exact ⟨ivs_g3_1_30, hpr_g3_1_30⟩
  | 31 => exact ⟨ivs_g3_1_31, hpr_g3_1_31⟩
  | 32 => exact ⟨ivs_g3_1_32, hpr_g3_1_32⟩
  | 33 => exact ⟨ivs_g3_1_33, hpr_g3_1_33⟩
  | 34 => exact ⟨ivs_g3_1_34, hpr_g3_1_34⟩
  | 35 => exact ⟨ivs_g3_1_35, hpr_g3_1_35⟩
  | 36 => exact ⟨ivs_g3_1_36, hpr_g3_1_36⟩
  | 37 => exact ⟨ivs_g3_1_37, hpr_g3_1_37⟩
  | 38 => exact ⟨ivs_g3_1_38, hpr_g3_1_38⟩
  | 39 => exact ⟨ivs_g3_1_39, hpr_g3_1_39⟩
  | 40 => exact ⟨ivs_g3_1_40, hpr_g3_1_40⟩
  | 41 => exact ⟨ivs_g3_1_41, hpr_g3_1_41⟩
  | 42 => exact ⟨ivs_g3_1_42, hpr_g3_1_42⟩
  | 43 => exact ⟨ivs_g3_1_43, hpr_g3_1_43⟩
  | 44 => exact ⟨ivs_g3_1_44, hpr_g3_1_44⟩
  | 45 => exact ⟨ivs_g3_1_45, hpr_g3_1_45⟩
  | 46 => exact ⟨ivs_g3_1_46, hpr_g3_1_46⟩
  | 47 => exact ⟨ivs_g3_1_47, hpr_g3_1_47⟩
  | 48 => exact ⟨ivs_g3_1_48, hpr_g3_1_48⟩
  | 49 => exact ⟨ivs_g3_1_49, hpr_g3_1_49⟩
  | 50 => exact ⟨ivs_g3_1_50, hpr_g3_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
