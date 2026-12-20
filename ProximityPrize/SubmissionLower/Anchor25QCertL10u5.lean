import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g10_5_4 := baseRank_64_31
private abbrev pT_g10_5_4 := tailRank_64_31
private theorem hpT_g10_5_4 : buildWUTables 64 31 = (pB_g10_5_4, pT_g10_5_4) := rank_eq_64_31
private abbrev pB_g10_5_5 := baseRank_78_38
private abbrev pT_g10_5_5 := tailRank_78_38
private theorem hpT_g10_5_5 : buildWUTables 78 38 = (pB_g10_5_5, pT_g10_5_5) := rank_eq_78_38
private abbrev pB_g10_5_17 := baseRank_59_26
private abbrev pT_g10_5_17 := tailRank_59_26
private theorem hpT_g10_5_17 : buildWUTables 59 26 = (pB_g10_5_17, pT_g10_5_17) := rank_eq_59_26
private abbrev pB_g10_5_19 := baseRank_74_33
private abbrev pT_g10_5_19 := tailRank_74_33
private theorem hpT_g10_5_19 : buildWUTables 74 33 = (pB_g10_5_19, pT_g10_5_19) := rank_eq_74_33
private abbrev pB_g10_5_36 := baseRank_90_42
private abbrev pT_g10_5_36 := tailRank_90_42
private theorem hpT_g10_5_36 : buildWUTables 90 42 = (pB_g10_5_36, pT_g10_5_36) := rank_eq_90_42
private abbrev pB_g10_5_39 := baseRank_53_23
private abbrev pT_g10_5_39 := tailRank_53_23
private theorem hpT_g10_5_39 : buildWUTables 53 23 = (pB_g10_5_39, pT_g10_5_39) := rank_eq_53_23
private abbrev pB_g10_5_40 := baseRank_64_29
private abbrev pT_g10_5_40 := tailRank_64_29
private theorem hpT_g10_5_40 : buildWUTables 64 29 = (pB_g10_5_40, pT_g10_5_40) := rank_eq_64_29
private abbrev pB_g10_5_51 := baseRank_83_38
private abbrev pT_g10_5_51 := tailRank_83_38
private theorem hpT_g10_5_51 : buildWUTables 83 38 = (pB_g10_5_51, pT_g10_5_51) := rank_eq_83_38
private abbrev pB_g10_5_53 := baseRank_108_52
private abbrev pT_g10_5_53 := tailRank_108_52
private theorem hpT_g10_5_53 : buildWUTables 108 52 = (pB_g10_5_53, pT_g10_5_53) := rank_eq_108_52
private abbrev pB_g10_5_54 := baseRank_81_38
private abbrev pT_g10_5_54 := tailRank_81_38
private theorem hpT_g10_5_54 : buildWUTables 81 38 = (pB_g10_5_54, pT_g10_5_54) := rank_eq_81_38
private abbrev pB_g10_5_58 := baseRank_81_37
private abbrev pT_g10_5_58 := tailRank_81_37
private theorem hpT_g10_5_58 : buildWUTables 81 37 = (pB_g10_5_58, pT_g10_5_58) := rank_eq_81_37
private abbrev pB_g10_5_59 := baseRank_102_49
private abbrev pT_g10_5_59 := tailRank_102_49
private theorem hpT_g10_5_59 : buildWUTables 102 49 = (pB_g10_5_59, pT_g10_5_59) := rank_eq_102_49
private def pTbl_g10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 4 => (pB_g10_5_4, pT_g10_5_4)
  | 5 => (pB_g10_5_5, pT_g10_5_5)
  | 17 => (pB_g10_5_17, pT_g10_5_17)
  | 19 => (pB_g10_5_19, pT_g10_5_19)
  | 36 => (pB_g10_5_36, pT_g10_5_36)
  | 39 => (pB_g10_5_39, pT_g10_5_39)
  | 40 => (pB_g10_5_40, pT_g10_5_40)
  | 51 => (pB_g10_5_51, pT_g10_5_51)
  | 53 => (pB_g10_5_53, pT_g10_5_53)
  | 54 => (pB_g10_5_54, pT_g10_5_54)
  | 58 => (pB_g10_5_58, pT_g10_5_58)
  | 59 => (pB_g10_5_59, pT_g10_5_59)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_5_5_5 : statsWU 279 78 38 = (385359, 61058881, 19543342, 11590982039) := groupStats_279_78_38
private theorem hst_g10_5_5_51 : statsWU 295 83 38 = (456573, 76546691, 24564774, 15366740519) := groupStats_295_83_38
private def ivs_g10_5_5 : List AQInterval := [⟨51, 252, 4, 637145, 1432340, 0, 0, 0⟩, ⟨5, 234, 3, 1432341, 1831829, 59703193258, 58089202053, 0⟩, ⟨5, 243, 3, 1831830, 2396780, 23282056368, 22426125689, 0⟩, ⟨51, 265, 3, 2396781, 3002417, 19747742971, 18889063962, 0⟩, ⟨5, 251, 2, 3002418, 6000000, 0, 0, 0⟩]
private def mask_g10_5_5 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (385359, 61058881, 19543342, 11590982039)
  | 51 => (456573, 76546691, 24564774, 15366740519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_5 : checkProfileCanon false 5 10 5 ivs_g10_5_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_5) (mask := mask_g10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_5_5.symm | inr hi => subst hi; exact hst_g10_5_5_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_6_5 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) := groupStats_278_78_38
private theorem hst_g10_5_6_51 : statsWU 294 83 38 = (454779, 76017461, 24466117, 15210617669) := groupStats_294_83_38
private def ivs_g10_5_6 : List AQInterval := [⟨51, 252, 4, 768216, 1422855, 0, 0, 0⟩, ⟨5, 234, 3, 1422856, 1804811, 68141255639, 66570154386, 0⟩, ⟨5, 242, 3, 1804812, 2345113, 20680749272, 19837961470, 0⟩, ⟨51, 264, 3, 2345114, 2926834, 29465889387, 28008149987, 0⟩, ⟨5, 215, 1, 2926835, 6000000, 0, 0, 0⟩]
private def mask_g10_5_6 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (383760, 60612760, 19460480, 11466514280)
  | 51 => (454779, 76017461, 24466117, 15210617669)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_6 : checkProfileCanon false 6 10 5 ivs_g10_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_6) (mask := mask_g10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_6_5.symm | inr hi => subst hi; exact hst_g10_5_6_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_7_5 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) := groupStats_277_78_38
private theorem hst_g10_5_7_36 : statsWU 298 90 42 = (535178, 91410088, 31211894, 18584848282) := groupStats_298_90_42
private theorem hst_g10_5_7_51 : statsWU 293 83 38 = (452985, 75490025, 24367460, 15055551485) := groupStats_293_83_38
private def ivs_g10_5_7 : List AQInterval := [⟨36, 258, 4, 899287, 1575868, 39523020023, 37996448560, 0⟩, ⟨5, 238, 3, 1575869, 2041177, 60372701893, 58816415135, 0⟩, ⟨5, 247, 3, 2041178, 2606740, 9196937718, 8468797937, 0⟩, ⟨51, 269, 3, 2606741, 3166038, 15761179948, 14273733249, 0⟩, ⟨5, 214, 1, 3166039, 6000000, 0, 0, 0⟩]
private def mask_g10_5_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382161, 60168238, 19377618, 11342937164)
  | 36 => (535178, 91410088, 31211894, 18584848282)
  | 51 => (452985, 75490025, 24367460, 15055551485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_7 : checkProfileCanon false 7 10 5 ivs_g10_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_7) (mask := mask_g10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_7_36.symm | inr hi => subst hi; exact hst_g10_5_7_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_8_5 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) := groupStats_276_78_38
private theorem hst_g10_5_8_36 : statsWU 297 90 42 = (533071, 90782202, 31086076, 18397738254) := groupStats_297_90_42
private theorem hst_g10_5_8_51 : statsWU 292 83 38 = (451191, 74964383, 24268803, 14901538379) := groupStats_292_83_38
private def ivs_g10_5_8 : List AQInterval := [⟨36, 261, 4, 1030358, 1716496, 13660762516, 12348847292, 0⟩, ⟨5, 241, 3, 1716497, 2216059, 48650414466, 46258299558, 0⟩, ⟨51, 261, 3, 2216060, 2763513, 35515757730, 34492508990, 0⟩, ⟨51, 271, 3, 2763514, 3280717, 0, 0, 0⟩, ⟨5, 218, 1, 3280718, 6000000, 0, 0, 0⟩]
private def mask_g10_5_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (380562, 59725315, 19294756, 11220247493)
  | 36 => (533071, 90782202, 31086076, 18397738254)
  | 51 => (451191, 74964383, 24268803, 14901538379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_8 : checkProfileCanon false 8 10 5 ivs_g10_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_8) (mask := mask_g10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_8_36.symm | inr hi => subst hi; exact hst_g10_5_8_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_9_5 : statsWU 275 78 38 = (378963, 59283991, 19211894, 11098442069) := groupStats_275_78_38
private theorem hst_g10_5_9_36 : statsWU 296 90 42 = (530964, 90156423, 30960258, 18211881891) := groupStats_296_90_42
private theorem hst_g10_5_9_51 : statsWU 291 83 38 = (449397, 74440535, 24170146, 14748574763) := groupStats_291_83_38
private def ivs_g10_5_9 : List AQInterval := [⟨36, 264, 4, 1161429, 1794091, 0, 0, 0⟩, ⟨5, 242, 3, 1794092, 2313926, 28888660929, 27691990148, 0⟩, ⟨51, 263, 3, 2313927, 2863346, 30678915770, 29320923700, 0⟩, ⟨36, 275, 3, 2863347, 3388675, 17230759610, 16237797571, 0⟩, ⟨5, 222, 1, 3388676, 6000000, 10966101802, 10752608256, 0⟩]
private def mask_g10_5_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378963, 59283991, 19211894, 11098442069)
  | 36 => (530964, 90156423, 30960258, 18211881891)
  | 51 => (449397, 74440535, 24170146, 14748574763)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_9 : checkProfileCanon false 9 10 5 ivs_g10_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_9) (mask := mask_g10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_9_36.symm | inr hi => subst hi; exact hst_g10_5_9_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_10_5 : statsWU 274 78 38 = (377364, 58844266, 19129032, 10977517694) := groupStats_274_78_38
private theorem hst_g10_5_10_36 : statsWU 295 90 42 = (528857, 89532751, 30834440, 18027274979) := groupStats_295_90_42
private theorem hst_g10_5_10_51 : statsWU 290 83 38 = (447603, 73918481, 24071489, 14596657049) := groupStats_290_83_38
private def ivs_g10_5_10 : List AQInterval := [⟨36, 264, 4, 1292500, 1778072, 0, 0, 0⟩, ⟨5, 242, 3, 1778073, 2295005, 33452425102, 32294642576, 0⟩, ⟨51, 262, 3, 2295006, 2835068, 19804706927, 18916071413, 0⟩, ⟨36, 275, 3, 2835069, 3336696, 41516018089, 40234513812, 0⟩, ⟨5, 247, 2, 3336697, 4161281, 125802739160, 125287687328, 0⟩, ⟨5, 258, 2, 4161282, 6000000, 0, 0, 0⟩]
private def mask_g10_5_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377364, 58844266, 19129032, 10977517694)
  | 36 => (528857, 89532751, 30834440, 18027274979)
  | 51 => (447603, 73918481, 24071489, 14596657049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_10 : checkProfileCanon false 10 10 5 ivs_g10_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_10) (mask := mask_g10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_10_36.symm | inr hi => subst hi; exact hst_g10_5_10_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_11_5 : statsWU 273 78 38 = (375765, 58406140, 19046170, 10857471170) := groupStats_273_78_38
private theorem hst_g10_5_11_36 : statsWU 294 90 42 = (526750, 88911186, 30708622, 17843913304) := groupStats_294_90_42
private theorem hst_g10_5_11_51 : statsWU 289 83 38 = (445809, 73398221, 23972832, 14445781649) := groupStats_289_83_38
private def ivs_g10_5_11 : List AQInterval := [⟨5, 239, 3, 1423571, 1985400, 76485186810, 74892263711, 0⟩, ⟨5, 246, 3, 1985401, 2529842, 13930290915, 13203390970, 0⟩, ⟨51, 267, 3, 2529843, 3069525, 14184104854, 13009071818, 0⟩, ⟨36, 279, 3, 3069526, 3604635, 0, 0, 0⟩, ⟨36, 265, 2, 3604636, 4749504, 196989466487, 196251987431, 0⟩, ⟨5, 259, 2, 4749505, 6000000, 0, 0, 0⟩]
private def mask_g10_5_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (375765, 58406140, 19046170, 10857471170)
  | 36 => (526750, 88911186, 30708622, 17843913304)
  | 51 => (445809, 73398221, 23972832, 14445781649)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_11 : checkProfileCanon false 11 10 5 ivs_g10_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_11) (mask := mask_g10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_11_36.symm | inr hi => subst hi; exact hst_g10_5_11_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_12_5 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) := groupStats_272_78_38
private theorem hst_g10_5_12_36 : statsWU 293 90 42 = (524643, 88291728, 30582804, 17661792652) := groupStats_293_90_42
private theorem hst_g10_5_12_51 : statsWU 288 83 38 = (444015, 72879755, 23874175, 14295944975) := groupStats_288_83_38
private def ivs_g10_5_12 : List AQInterval := [⟨5, 243, 3, 1554642, 2217762, 60985374120, 59738289343, 0⟩, ⟨5, 250, 3, 2217763, 2732115, 0, 0, 0⟩, ⟨51, 270, 3, 2732116, 3221232, 0, 0, 0⟩, ⟨36, 282, 3, 3221233, 3730914, 0, 0, 0⟩, ⟨36, 267, 2, 3730915, 4705313, 223582601239, 222689561235, 0⟩, ⟨5, 261, 2, 4705314, 6000000, 0, 0, 0⟩]
private def mask_g10_5_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374166, 57969613, 18963308, 10738299299)
  | 36 => (524643, 88291728, 30582804, 17661792652)
  | 51 => (444015, 72879755, 23874175, 14295944975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_12 : checkProfileCanon false 12 10 5 ivs_g10_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_12) (mask := mask_g10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_12_36.symm | inr hi => subst hi; exact hst_g10_5_12_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_13_5 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) := groupStats_271_78_38
private theorem hst_g10_5_13_36 : statsWU 292 90 42 = (522536, 87674377, 30456986, 17480908809) := groupStats_292_90_42
private theorem hst_g10_5_13_51 : statsWU 287 83 38 = (442221, 72363083, 23775518, 14147143439) := groupStats_287_83_38
private def ivs_g10_5_13 : List AQInterval := [⟨5, 246, 3, 1685713, 2403071, 44580991916, 43566148541, 0⟩, ⟨51, 264, 3, 2403072, 2923204, 14761787382, 13737819792, 0⟩, ⟨36, 276, 3, 2923205, 3417044, 17556035172, 16556558282, 0⟩, ⟨36, 286, 3, 3417045, 3876518, 0, 0, 0⟩, ⟨36, 268, 2, 3876519, 4772114, 207785031969, 206376665689, 0⟩, ⟨5, 262, 2, 4772115, 6000000, 0, 0, 0⟩]
private def mask_g10_5_13 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372567, 57534685, 18880446, 10619998883)
  | 36 => (522536, 87674377, 30456986, 17480908809)
  | 51 => (442221, 72363083, 23775518, 14147143439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_13 : checkProfileCanon false 13 10 5 ivs_g10_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_13) (mask := mask_g10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_13_36.symm | inr hi => subst hi; exact hst_g10_5_13_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_14_5 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) := groupStats_270_78_38
private theorem hst_g10_5_14_36 : statsWU 291 90 42 = (520429, 87059133, 30331168, 17301257561) := groupStats_291_90_42
private theorem hst_g10_5_14_51 : statsWU 286 83 38 = (440427, 71848205, 23676861, 13999373453) := groupStats_286_83_38
private def ivs_g10_5_14 : List AQInterval := [⟨5, 249, 3, 1816784, 2563222, 31246801641, 30399552404, 0⟩, ⟨51, 267, 3, 2563223, 3084772, 860190415, 6505781, 0⟩, ⟨36, 279, 3, 3084773, 3588720, 0, 0, 0⟩, ⟨36, 288, 3, 3588721, 3931648, 0, 0, 0⟩, ⟨5, 253, 2, 3931649, 4582944, 86981990673, 86327302949, 0⟩, ⟨5, 263, 2, 4582945, 6000000, 0, 0, 0⟩]
private def mask_g10_5_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370968, 57101356, 18797584, 10502566724)
  | 36 => (520429, 87059133, 30331168, 17301257561)
  | 51 => (440427, 71848205, 23676861, 13999373453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_14 : checkProfileCanon false 14 10 5 ivs_g10_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_14) (mask := mask_g10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_14_36.symm | inr hi => subst hi; exact hst_g10_5_14_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_15_5 : statsWU 269 78 38 = (369369, 56669626, 18714722, 10385999624) := groupStats_269_78_38
private theorem hst_g10_5_15_17 : statsWU 224 59 26 = (179469, 22675671, 6842925, 3450690549) := groupStats_224_59_26
private theorem hst_g10_5_15_19 : statsWU 252 74 33 = (308448, 44397115, 14741006, 7627017139) := groupStats_252_74_33
private theorem hst_g10_5_15_39 : statsWU 202 53 23 = (131316, 14955268, 4488888, 2052489664) := groupStats_202_53_23
private theorem hst_g10_5_15_40 : statsWU 240 64 29 = (225720, 30599190, 9359065, 4990317930) := groupStats_240_64_29
private def ivs_g10_5_15 : List AQInterval := [⟨39, 187, 2, 1947855, 2703516, 4042927207, 3857234871, 0⟩, ⟨17, 207, 2, 2703517, 3300092, 7342193139, 7054112616, 0⟩, ⟨40, 226, 2, 3300093, 3963715, 18534705307, 18105415081, 0⟩, ⟨19, 242, 2, 3963716, 4815887, 25674584144, 25191747362, 0⟩, ⟨5, 265, 2, 4815888, 6000000, 0, 0, 0⟩]
private def mask_g10_5_15 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 39) || ((i == 40)))))
private def pSt_g10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369369, 56669626, 18714722, 10385999624)
  | 17 => (179469, 22675671, 6842925, 3450690549)
  | 19 => (308448, 44397115, 14741006, 7627017139)
  | 39 => (131316, 14955268, 4488888, 2052489664)
  | 40 => (225720, 30599190, 9359065, 4990317930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_15 : checkProfileCanon false 15 10 5 ivs_g10_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_15) (mask := mask_g10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_39.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_15_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_15_39.symm | inr hi => subst hi; exact hst_g10_5_15_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_16_5 : statsWU 268 78 38 = (367770, 56239495, 18631860, 10270294385) := groupStats_268_78_38
private theorem hst_g10_5_16_17 : statsWU 223 59 26 = (178551, 22470039, 6807186, 3404628981) := groupStats_223_59_26
private theorem hst_g10_5_16_19 : statsWU 251 74 33 = (307020, 44037259, 14671153, 7536333427) := groupStats_251_74_33
private theorem hst_g10_5_16_40 : statsWU 239 64 29 = (224640, 30339990, 9313340, 4928109930) := groupStats_239_64_29
private def ivs_g10_5_16 : List AQInterval := [⟨5, 254, 3, 2078926, 2818633, 5609822895, 4736026328, 0⟩, ⟨17, 209, 2, 2818634, 3401062, 9073429542, 8765291635, 0⟩, ⟨40, 227, 2, 3401063, 4067480, 11093324525, 10739645181, 0⟩, ⟨19, 244, 2, 4067481, 4921705, 29084997318, 28466842675, 0⟩, ⟨5, 266, 2, 4921706, 6000000, 0, 0, 0⟩]
private def mask_g10_5_16 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40))))
private def pSt_g10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367770, 56239495, 18631860, 10270294385)
  | 17 => (178551, 22470039, 6807186, 3404628981)
  | 19 => (307020, 44037259, 14671153, 7536333427)
  | 40 => (224640, 30339990, 9313340, 4928109930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_16 : checkProfileCanon false 16 10 5 ivs_g10_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_16) (mask := mask_g10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_16_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_16_19.symm | inr hi => subst hi; exact hst_g10_5_16_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_17_5 : statsWU 267 78 38 = (366171, 55810963, 18548998, 10155447809) := groupStats_267_78_38
private theorem hst_g10_5_17_17 : statsWU 222 59 26 = (177633, 22265325, 6771447, 3358977759) := groupStats_222_59_26
private theorem hst_g10_5_17_19 : statsWU 250 74 33 = (305592, 43678831, 14601300, 7446367999) := groupStats_250_74_33
private theorem hst_g10_5_17_40 : statsWU 238 64 29 = (223560, 30081870, 9267615, 4866419250) := groupStats_238_64_29
private theorem hst_g10_5_17_51 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) := groupStats_283_83_38
private def ivs_g10_5_17 : List AQInterval := [⟨51, 266, 3, 2209997, 2907767, 40546217393, 39368578594, 0⟩, ⟨17, 210, 2, 2907768, 3467952, 6326246754, 5982819741, 0⟩, ⟨40, 228, 2, 3467953, 4109937, 11958179222, 11593462014, 0⟩, ⟨19, 244, 2, 4109938, 4954534, 20362701189, 19826492961, 0⟩, ⟨5, 267, 2, 4954535, 6000000, 0, 0, 0⟩]
private def mask_g10_5_17 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40) || ((i == 51)))))
private def pSt_g10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366171, 55810963, 18548998, 10155447809)
  | 17 => (177633, 22265325, 6771447, 3358977759)
  | 19 => (305592, 43678831, 14601300, 7446367999)
  | 40 => (223560, 30081870, 9267615, 4866419250)
  | 51 => (435045, 70314335, 23380890, 13562216915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_17 : checkProfileCanon false 17 10 5 ivs_g10_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_17) (mask := mask_g10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_40.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_17_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_17_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_17_40.symm | inr hi => subst hi; exact hst_g10_5_17_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_18_5 : statsWU 266 78 38 = (364572, 55384030, 18466136, 10041456698) := groupStats_266_78_38
private theorem hst_g10_5_18_17 : statsWU 221 59 26 = (176715, 22061529, 6735708, 3313735047) := groupStats_221_59_26
private theorem hst_g10_5_18_19 : statsWU 249 74 33 = (304164, 43321831, 14531447, 7357117999) := groupStats_249_74_33
private theorem hst_g10_5_18_40 : statsWU 237 64 29 = (222480, 29824830, 9221890, 4805243730) := groupStats_237_64_29
private theorem hst_g10_5_18_51 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) := groupStats_282_83_38
private def ivs_g10_5_18 : List AQInterval := [⟨51, 269, 3, 2341068, 3059614, 26883490080, 25892802929, 0⟩, ⟨17, 212, 2, 3059615, 3560821, 5799195713, 5559123873, 0⟩, ⟨40, 229, 2, 3560822, 4184028, 7792804029, 7403090811, 0⟩, ⟨19, 245, 2, 4184029, 5037794, 15959774671, 15390084253, 0⟩, ⟨5, 268, 2, 5037795, 6000000, 0, 0, 0⟩]
private def mask_g10_5_18 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40) || ((i == 51)))))
private def pSt_g10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364572, 55384030, 18466136, 10041456698)
  | 17 => (176715, 22061529, 6735708, 3313735047)
  | 19 => (304164, 43321831, 14531447, 7357117999)
  | 40 => (222480, 29824830, 9221890, 4805243730)
  | 51 => (433251, 69806633, 23282233, 13418537249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_18 : checkProfileCanon false 18 10 5 ivs_g10_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_18) (mask := mask_g10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_40.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_18_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_18_40.symm | inr hi => subst hi; exact hst_g10_5_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_19_5 : statsWU 265 78 38 = (362973, 54958696, 18383274, 9928317854) := groupStats_265_78_38
private theorem hst_g10_5_19_19 : statsWU 248 74 33 = (302736, 42966259, 14461594, 7268580571) := groupStats_248_74_33
private theorem hst_g10_5_19_40 : statsWU 236 64 29 = (221400, 29568870, 9176165, 4744581210) := groupStats_236_64_29
private theorem hst_g10_5_19_51 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) := groupStats_281_83_38
private def ivs_g10_5_19 : List AQInterval := [⟨51, 271, 3, 2472139, 3190657, 8578330254, 7729973915, 0⟩, ⟨40, 223, 2, 3190658, 3654742, 23700776171, 23232994608, 0⟩, ⟨40, 230, 2, 3654743, 4262839, 3155894888, 2852618928, 0⟩, ⟨19, 246, 2, 4262840, 5112410, 12009281247, 11540182151, 0⟩, ⟨5, 269, 2, 5112411, 6000000, 0, 0, 0⟩]
private def mask_g10_5_19 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 40) || ((i == 51))))
private def pSt_g10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (362973, 54958696, 18383274, 9928317854)
  | 19 => (302736, 42966259, 14461594, 7268580571)
  | 40 => (221400, 29568870, 9176165, 4744581210)
  | 51 => (431457, 69300725, 23183576, 13275871193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_19 : checkProfileCanon false 19 10 5 ivs_g10_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_19) (mask := mask_g10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_40.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_19_40.symm | inr hi => subst hi; exact hst_g10_5_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_20_19 : statsWU 247 74 33 = (301308, 42612115, 14391741, 7180752859) := groupStats_247_74_33
private theorem hst_g10_5_20_36 : statsWU 285 90 42 = (507787, 83411916, 29576260, 16248998584) := groupStats_285_90_42
private theorem hst_g10_5_20_40 : statsWU 235 64 29 = (220320, 29313990, 9130440, 4684429530) := groupStats_235_64_29
private theorem hst_g10_5_20_51 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) := groupStats_280_83_38
private def ivs_g10_5_20 : List AQInterval := [⟨51, 274, 3, 2603210, 3295487, 453056412, 0, 0⟩, ⟨40, 224, 2, 3295488, 3765155, 15386667384, 15018853198, 0⟩, ⟨40, 231, 2, 3765156, 4324224, 0, 0, 0⟩, ⟨19, 247, 2, 4324225, 5165034, 12613745603, 12131655057, 0⟩, ⟨36, 279, 2, 5165035, 6000000, 0, 0, 0⟩]
private def mask_g10_5_20 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 51))))
private def pSt_g10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (301308, 42612115, 14391741, 7180752859)
  | 36 => (507787, 83411916, 29576260, 16248998584)
  | 40 => (220320, 29313990, 9130440, 4684429530)
  | 51 => (429663, 68796611, 23084919, 13134215159)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_20 : checkProfileCanon false 20 10 5 ivs_g10_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_20) (mask := mask_g10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_40.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_20_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_20_40.symm | inr hi => subst hi; exact hst_g10_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_21_4 : statsWU 238 64 31 = (225216, 30305424, 9370896, 4902512496) := groupStats_238_64_31
private theorem hst_g10_5_21_5 : statsWU 263 78 38 = (359775, 54112825, 18217550, 9704584175) := groupStats_263_78_38
private theorem hst_g10_5_21_19 : statsWU 246 74 33 = (299880, 42259399, 14321888, 7093632007) := groupStats_246_74_33
private theorem hst_g10_5_21_36 : statsWU 284 90 42 = (505680, 82811421, 29450442, 16077857509) := groupStats_284_90_42
private theorem hst_g10_5_21_40 : statsWU 234 64 29 = (219240, 29060190, 9084715, 4624786530) := groupStats_234_64_29
private theorem hst_g10_5_21_51 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) := groupStats_279_83_38
private def ivs_g10_5_21 : List AQInterval := [⟨51, 275, 3, 2734281, 3298965, 0, 0, 0⟩, ⟨40, 224, 2, 3298966, 3735461, 17671070567, 17302074958, 0⟩, ⟨4, 233, 2, 3735462, 4268598, 2572129042, 2178653334, 0⟩, ⟨19, 246, 2, 4268599, 5072462, 15944804419, 15473972859, 0⟩, ⟨36, 283, 2, 5072463, 5981238, 103262747154, 102445715029, 0⟩, ⟨5, 270, 2, 5981239, 6000000, 0, 0, 0⟩]
private def mask_g10_5_21 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51))))))
private def pSt_g10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (225216, 30305424, 9370896, 4902512496)
  | 5 => (359775, 54112825, 18217550, 9704584175)
  | 19 => (299880, 42259399, 14321888, 7093632007)
  | 36 => (505680, 82811421, 29450442, 16077857509)
  | 40 => (219240, 29060190, 9084715, 4624786530)
  | 51 => (427869, 68294291, 22986262, 12993565559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_21 : checkProfileCanon false 21 10 5 ivs_g10_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_21) (mask := mask_g10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_40.symm | inr hi => subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_21_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_21_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_21_40.symm | inr hi => subst hi; exact hst_g10_5_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_22_5 : statsWU 262 78 38 = (358176, 53692288, 18134688, 9593982944) := groupStats_262_78_38
private theorem hst_g10_5_22_19 : statsWU 245 74 33 = (298452, 41908111, 14252035, 7007215159) := groupStats_245_74_33
private theorem hst_g10_5_22_36 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) := groupStats_283_90_42
private theorem hst_g10_5_22_40 : statsWU 233 64 29 = (218160, 28807470, 9038990, 4565650050) := groupStats_233_64_29
private def ivs_g10_5_22 : List AQInterval := [⟨36, 279, 3, 2865352, 3451439, 32844018442, 31208250183, 0⟩, ⟨40, 226, 2, 3451440, 3910620, 9840072684, 9480767194, 0⟩, ⟨19, 240, 2, 3910621, 4447800, 46603010651, 45857578015, 0⟩, ⟨19, 248, 2, 4447801, 5270189, 0, 0, 0⟩, ⟨5, 270, 2, 5270190, 6000000, 0, 0, 0⟩]
private def mask_g10_5_22 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358176, 53692288, 18134688, 9593982944)
  | 19 => (298452, 41908111, 14252035, 7007215159)
  | 36 => (503573, 82213033, 29324624, 15907915317)
  | 40 => (218160, 28807470, 9038990, 4565650050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_22 : checkProfileCanon false 22 10 5 ivs_g10_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_22) (mask := mask_g10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_22_36.symm | inr hi => subst hi; exact hst_g10_5_22_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_23_5 : statsWU 261 78 38 = (356577, 53273350, 18051826, 9484221188) := groupStats_261_78_38
private theorem hst_g10_5_23_19 : statsWU 244 74 33 = (297024, 41558251, 14182182, 6921499459) := groupStats_244_74_33
private theorem hst_g10_5_23_36 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) := groupStats_282_90_42
private theorem hst_g10_5_23_40 : statsWU 232 64 29 = (217080, 28555830, 8993265, 4507017930) := groupStats_232_64_29
private def ivs_g10_5_23 : List AQInterval := [⟨36, 282, 3, 2996423, 3613518, 15131556487, 13882043967, 0⟩, ⟨40, 228, 2, 3613519, 4075129, 2181651181, 1879179540, 0⟩, ⟨19, 242, 2, 4075130, 4716572, 24272619254, 23728634013, 0⟩, ⟨5, 263, 2, 4716573, 5363298, 39033406846, 37835918711, 0⟩, ⟨5, 271, 2, 5363299, 6000000, 0, 0, 0⟩]
private def mask_g10_5_23 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356577, 53273350, 18051826, 9484221188)
  | 19 => (297024, 41558251, 14182182, 6921499459)
  | 36 => (501466, 81616752, 29198806, 15739167794)
  | 40 => (217080, 28555830, 8993265, 4507017930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_23 : checkProfileCanon false 23 10 5 ivs_g10_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_23) (mask := mask_g10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_23_36.symm | inr hi => subst hi; exact hst_g10_5_23_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_24_5 : statsWU 260 78 38 = (354978, 52856011, 17968964, 9375295709) := groupStats_260_78_38
private theorem hst_g10_5_24_19 : statsWU 243 74 33 = (295596, 41209819, 14112329, 6836482051) := groupStats_243_74_33
private theorem hst_g10_5_24_36 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) := groupStats_281_90_42
private theorem hst_g10_5_24_40 : statsWU 231 64 29 = (216000, 28305270, 8947540, 4448888010) := groupStats_231_64_29
private def ivs_g10_5_24 : List AQInterval := [⟨36, 285, 3, 3127494, 3752547, 633506524, 0, 0⟩, ⟨40, 230, 2, 3752548, 4191988, 738888793, 438623361, 0⟩, ⟨19, 244, 2, 4191989, 4871373, 20422641203, 19849705946, 0⟩, ⟨5, 265, 2, 4871374, 5574258, 22572879398, 21998600419, 0⟩, ⟨5, 271, 2, 5574259, 6000000, 0, 0, 0⟩]
private def mask_g10_5_24 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (354978, 52856011, 17968964, 9375295709)
  | 19 => (295596, 41209819, 14112329, 6836482051)
  | 36 => (499359, 81022578, 29072988, 15571610726)
  | 40 => (216000, 28305270, 8947540, 4448888010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_24 : checkProfileCanon false 24 10 5 ivs_g10_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_24) (mask := mask_g10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_24_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_24_36.symm | inr hi => subst hi; exact hst_g10_5_24_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_25_5 : statsWU 259 78 38 = (353379, 52440271, 17886102, 9267203309) := groupStats_259_78_38
private theorem hst_g10_5_25_19 : statsWU 242 74 33 = (294168, 40862815, 14042476, 6752160079) := groupStats_242_74_33
private theorem hst_g10_5_25_36 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) := groupStats_280_90_42
private theorem hst_g10_5_25_40 : statsWU 230 64 29 = (214920, 28055790, 8901815, 4391258130) := groupStats_230_64_29
private def ivs_g10_5_25 : List AQInterval := [⟨36, 287, 3, 3258565, 3775352, 0, 0, 0⟩, ⟨40, 230, 2, 3775353, 4174595, 252955320, 0, 0⟩, ⟨19, 244, 2, 4174596, 4804010, 30092213390, 29108613687, 0⟩, ⟨5, 264, 2, 4804011, 5451077, 31704181854, 30949278204, 0⟩, ⟨5, 271, 2, 5451078, 6000000, 0, 0, 0⟩]
private def mask_g10_5_25 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353379, 52440271, 17886102, 9267203309)
  | 19 => (294168, 40862815, 14042476, 6752160079)
  | 36 => (497252, 80430511, 28947170, 15405239899)
  | 40 => (214920, 28055790, 8901815, 4391258130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_25 : checkProfileCanon false 25 10 5 ivs_g10_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_25) (mask := mask_g10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_25_36.symm | inr hi => subst hi; exact hst_g10_5_25_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_26_5 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) := groupStats_258_78_38
private theorem hst_g10_5_26_19 : statsWU 241 74 33 = (292740, 40517239, 13972623, 6668530687) := groupStats_241_74_33
private theorem hst_g10_5_26_36 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) := groupStats_279_90_42
private theorem hst_g10_5_26_40 : statsWU 229 64 29 = (213840, 27807390, 8856090, 4334126130) := groupStats_229_64_29
private def ivs_g10_5_26 : List AQInterval := [⟨36, 287, 3, 3389636, 3746885, 0, 0, 0⟩, ⟨40, 229, 2, 3746886, 4084791, 59146559, 0, 0⟩, ⟨19, 242, 2, 4084792, 4607703, 35582616999, 34950997385, 0⟩, ⟨19, 250, 2, 4607704, 5354899, 0, 0, 0⟩, ⟨5, 271, 2, 5354900, 6000000, 0, 0, 0⟩]
private def mask_g10_5_26 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 52026130, 17803240, 9159940790)
  | 19 => (292740, 40517239, 13972623, 6668530687)
  | 36 => (495145, 79840551, 28821352, 15240051099)
  | 40 => (213840, 27807390, 8856090, 4334126130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_26 : checkProfileCanon false 26 10 5 ivs_g10_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_26) (mask := mask_g10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_26_36.symm | inr hi => subst hi; exact hst_g10_5_26_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_27_5 : statsWU 257 78 38 = (350181, 51613588, 17720378, 9053504954) := groupStats_257_78_38
private theorem hst_g10_5_27_19 : statsWU 240 74 33 = (291312, 40173091, 13902770, 6585591019) := groupStats_240_74_33
private theorem hst_g10_5_27_36 : statsWU 278 90 42 = (493038, 79252698, 28695534, 15076040112) := groupStats_278_90_42
private theorem hst_g10_5_27_40 : statsWU 228 64 29 = (212760, 27560070, 8810365, 4277489850) := groupStats_228_64_29
private def ivs_g10_5_27 : List AQInterval := [⟨36, 286, 3, 3520707, 3719283, 0, 0, 0⟩, ⟨40, 228, 2, 3719284, 3978224, 1460190187, 1160455166, 0⟩, ⟨40, 232, 2, 3978225, 4228234, 0, 0, 0⟩, ⟨19, 244, 2, 4228235, 4820622, 21996008196, 21398759960, 0⟩, ⟨5, 264, 2, 4820623, 5431205, 32154996756, 31376497893, 0⟩, ⟨5, 271, 2, 5431206, 6000000, 0, 0, 0⟩]
private def mask_g10_5_27 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350181, 51613588, 17720378, 9053504954)
  | 19 => (291312, 40173091, 13902770, 6585591019)
  | 36 => (493038, 79252698, 28695534, 15076040112)
  | 40 => (212760, 27560070, 8810365, 4277489850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_27 : checkProfileCanon false 27 10 5 ivs_g10_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_27) (mask := mask_g10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_27_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_27_36.symm | inr hi => subst hi; exact hst_g10_5_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_28_5 : statsWU 256 78 38 = (348582, 51202645, 17637516, 8947892603) := groupStats_256_78_38
private theorem hst_g10_5_28_19 : statsWU 239 74 33 = (289884, 39830371, 13832917, 6503338219) := groupStats_239_74_33
private theorem hst_g10_5_28_40 : statsWU 227 64 29 = (211680, 27313830, 8764640, 4221347130) := groupStats_227_64_29
private def ivs_g10_5_28 : List AQInterval := [⟨40, 228, 2, 3651778, 3858743, 11923998583, 11465464356, 0⟩, ⟨40, 230, 2, 3858744, 4089233, 0, 0, 0⟩, ⟨19, 241, 2, 4089234, 4492831, 34455232193, 33823282548, 0⟩, ⟨19, 248, 2, 4492832, 5174109, 5818454916, 5407757973, 0⟩, ⟨5, 269, 2, 5174110, 5873338, 6501493364, 5870203955, 0⟩, ⟨5, 271, 2, 5873339, 6000000, 0, 0, 0⟩]
private def mask_g10_5_28 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 40)))
private def pSt_g10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348582, 51202645, 17637516, 8947892603)
  | 19 => (289884, 39830371, 13832917, 6503338219)
  | 40 => (211680, 27313830, 8764640, 4221347130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_28 : checkProfileCanon false 28 10 5 ivs_g10_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_28) (mask := mask_g10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_28_19.symm | inr hi => subst hi; exact hst_g10_5_28_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_29_4 : statsWU 230 64 31 = (216512, 28264336, 9001104, 4423831664) := groupStats_230_64_31
private theorem hst_g10_5_29_5 : statsWU 255 78 38 = (346983, 50793301, 17554654, 8843100539) := groupStats_255_78_38
private theorem hst_g10_5_29_19 : statsWU 238 74 33 = (288456, 39489079, 13763064, 6421769431) := groupStats_238_74_33
private theorem hst_g10_5_29_40 : statsWU 226 64 29 = (210600, 27068670, 8718915, 4165695810) := groupStats_226_64_29
private def ivs_g10_5_29 : List AQInterval := [⟨40, 229, 2, 3782849, 3952850, 4395986656, 4097048805, 0⟩, ⟨40, 230, 2, 3952851, 4040518, 0, 0, 0⟩, ⟨4, 234, 2, 4040519, 4113596, 830913211, 1054043640, 0⟩, ⟨19, 241, 2, 4113597, 4468919, 34500290545, 33839042049, 0⟩, ⟨19, 247, 2, 4468920, 5105170, 2819141555, 2410890822, 0⟩, ⟨5, 268, 2, 5105171, 5774143, 12775717660, 12183139370, 0⟩, ⟨5, 271, 2, 5774144, 6000000, 0, 0, 0⟩]
private def mask_g10_5_29 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 19) || ((i == 40))))
private def pSt_g10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (216512, 28264336, 9001104, 4423831664)
  | 5 => (346983, 50793301, 17554654, 8843100539)
  | 19 => (288456, 39489079, 13763064, 6421769431)
  | 40 => (210600, 27068670, 8718915, 4165695810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_29 : checkProfileCanon false 29 10 5 ivs_g10_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_29) (mask := mask_g10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_29_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_29_19.symm | inr hi => subst hi; exact hst_g10_5_29_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_30_5 : statsWU 254 78 38 = (345384, 50385556, 17471792, 8739125564) := groupStats_254_78_38
private theorem hst_g10_5_30_54 : statsWU 244 81 38 = (350922, 49671622, 18365334, 8304107240) := groupStats_244_81_38
private theorem hst_g10_5_30_59 : statsWU 304 102 49 = (685800, 121120425, 45270200, 25232501925) := groupStats_304_102_49
private def ivs_g10_5_30 : List AQInterval := [⟨59, 319, 3, 3913920, 4679198, 13158221661, 11790479256, 0⟩, ⟨54, 255, 2, 4679199, 5365376, 33209382852, 32551993844, 0⟩, ⟨5, 271, 2, 5365377, 6000000, 0, 0, 0⟩]
private def mask_g10_5_30 (i : Nat) : Bool := (i == 5) || ((i == 54) || ((i == 59)))
private def pSt_g10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345384, 50385556, 17471792, 8739125564)
  | 54 => (350922, 49671622, 18365334, 8304107240)
  | 59 => (685800, 121120425, 45270200, 25232501925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_30 : checkProfileCanon false 30 10 5 ivs_g10_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_30) (mask := mask_g10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_54.symm | inr hi => subst hi; exact hpT_g10_5_59.symm)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_30_54.symm | inr hi => subst hi; exact hst_g10_5_30_59.symm)
    (by decide +kernel)

private theorem hst_g10_5_31_5 : statsWU 253 78 38 = (343785, 49979410, 17388930, 8635964480) := groupStats_253_78_38
private theorem hst_g10_5_31_58 : statsWU 243 81 37 = (347985, 49079850, 18177281, 8173196940) := groupStats_243_81_37
private theorem hst_g10_5_31_59 : statsWU 303 102 49 = (683100, 120299625, 45087175, 24982978725) := groupStats_303_102_49
private def ivs_g10_5_31 : List AQInterval := [⟨59, 323, 3, 4044991, 4829527, 6306534646, 4938099458, 0⟩, ⟨58, 257, 2, 4829528, 5482223, 17061893640, 16495787651, 0⟩, ⟨5, 272, 2, 5482224, 6000000, 0, 0, 0⟩]
private def mask_g10_5_31 (i : Nat) : Bool := (i == 5) || ((i == 58) || ((i == 59)))
private def pSt_g10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343785, 49979410, 17388930, 8635964480)
  | 58 => (347985, 49079850, 18177281, 8173196940)
  | 59 => (683100, 120299625, 45087175, 24982978725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_31 : checkProfileCanon false 31 10 5 ivs_g10_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_31) (mask := mask_g10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_58.symm | inr hi => subst hi; exact hpT_g10_5_59.symm)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_31_58.symm | inr hi => subst hi; exact hst_g10_5_31_59.symm)
    (by decide +kernel)

private theorem hst_g10_5_32_5 : statsWU 252 78 38 = (342186, 49574863, 17306068, 8533614089) := groupStats_252_78_38
private theorem hst_g10_5_32_53 : statsWU 302 108 52 = (752229, 133134463, 52477526, 27638574143) := groupStats_302_108_52
private def ivs_g10_5_32 : List AQInterval := [⟨53, 326, 3, 4176062, 5017758, 34736342042, 33242288758, 0⟩, ⟨5, 266, 2, 5017759, 5620447, 13032405949, 12380217104, 0⟩, ⟨5, 272, 2, 5620448, 6000000, 0, 0, 0⟩]
private def mask_g10_5_32 (i : Nat) : Bool := (i == 5) || ((i == 53))
private def pSt_g10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342186, 49574863, 17306068, 8533614089)
  | 53 => (752229, 133134463, 52477526, 27638574143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_32 : checkProfileCanon false 32 10 5 ivs_g10_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_32) (mask := mask_g10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_53.symm)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_32_5.symm | inr hi => subst hi; exact hst_g10_5_32_53.symm)
    (by decide +kernel)

private theorem hst_g10_5_33_19 : statsWU 234 74 33 = (282744, 38138191, 13483652, 6102277279) := groupStats_234_74_33
private theorem hst_g10_5_33_36 : statsWU 272 90 42 = (480396, 75769827, 27940626, 14116472279) := groupStats_272_90_42
private theorem hst_g10_5_33_54 : statsWU 241 81 38 = (345774, 48420658, 18088668, 8000119556) := groupStats_241_81_38
private def ivs_g10_5_33 : List AQInterval := [⟨19, 245, 2, 4307133, 4752657, 26913787120, 26223846387, 0⟩, ⟨54, 256, 2, 4752658, 5404839, 33639670494, 32931232383, 0⟩, ⟨36, 283, 2, 5404840, 6000000, 37606396580, 36813757338, 0⟩]
private def mask_g10_5_33 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (282744, 38138191, 13483652, 6102277279)
  | 36 => (480396, 75769827, 27940626, 14116472279)
  | 54 => (345774, 48420658, 18088668, 8000119556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_33 : checkProfileCanon false 33 10 5 ivs_g10_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_33) (mask := mask_g10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_54.symm)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_33_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_33_36.symm | inr hi => subst hi; exact hst_g10_5_33_54.symm)
    (by decide +kernel)

private theorem hst_g10_5_34_5 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) := groupStats_250_78_38
private theorem hst_g10_5_34_19 : statsWU 233 74 33 = (281316, 37804039, 13413799, 6024085711) := groupStats_233_74_33
private def ivs_g10_5_34 : List AQInterval := [⟨19, 248, 2, 4438204, 4992221, 18683509534, 18159876341, 0⟩, ⟨5, 265, 2, 4992222, 5531246, 12414846394, 11786547518, 0⟩, ⟨5, 272, 2, 5531247, 6000000, 0, 0, 0⟩]
private def mask_g10_5_34 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338988, 48770566, 17140344, 8331332594)
  | 19 => (281316, 37804039, 13413799, 6024085711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_34 : checkProfileCanon false 34 10 5 ivs_g10_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_34) (mask := mask_g10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_19.symm)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_34_5.symm | inr hi => subst hi; exact hst_g10_5_34_19.symm)
    (by decide +kernel)

private theorem hst_g10_5_35_5 : statsWU 249 78 38 = (337389, 48370816, 17057482, 8231395094) := groupStats_249_78_38
private theorem hst_g10_5_35_19 : statsWU 232 74 33 = (279888, 37471315, 13343946, 5946561019) := groupStats_232_74_33
private def ivs_g10_5_35 : List AQInterval := [⟨19, 250, 2, 4569275, 5170552, 8204702329, 7790664538, 0⟩, ⟨5, 268, 2, 5170553, 5742553, 8370194770, 7741612167, 0⟩, ⟨5, 272, 2, 5742554, 6000000, 0, 0, 0⟩]
private def mask_g10_5_35 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337389, 48370816, 17057482, 8231395094)
  | 19 => (279888, 37471315, 13343946, 5946561019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_35 : checkProfileCanon false 35 10 5 ivs_g10_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_35) (mask := mask_g10_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_19.symm)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_35_5.symm | inr hi => subst hi; exact hst_g10_5_35_19.symm)
    (by decide +kernel)

private theorem hst_g10_5_36_5 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) := groupStats_248_78_38
private theorem hst_g10_5_36_36 : statsWU 269 90 42 = (474075, 74056836, 27563172, 13652247504) := groupStats_269_90_42
private theorem hst_g10_5_36_54 : statsWU 238 81 38 = (340626, 47185138, 17812002, 7703591324) := groupStats_238_81_38
private def ivs_g10_5_36 : List AQInterval := [⟨54, 256, 2, 4700346, 5323871, 40992960334, 39866503205, 0⟩, ⟨36, 284, 2, 5323872, 5950589, 85823825176, 84165351416, 0⟩, ⟨5, 273, 2, 5950590, 6000000, 0, 0, 0⟩]
private def mask_g10_5_36 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 54)))
private def pSt_g10_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335790, 47972665, 16974620, 8132255495)
  | 36 => (474075, 74056836, 27563172, 13652247504)
  | 54 => (340626, 47185138, 17812002, 7703591324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_36 : checkProfileCanon false 36 10 5 ivs_g10_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_36) (mask := mask_g10_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_54.symm)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_36_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_36_36.symm | inr hi => subst hi; exact hst_g10_5_36_54.symm)
    (by decide +kernel)

private theorem hst_g10_5_37_5 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) := groupStats_247_78_38
private def ivs_g10_5_37 : List AQInterval := [⟨5, 262, 2, 4831417, 5163830, 33338838045, 32549369970, 0⟩, ⟨5, 268, 2, 5163831, 5693452, 14046444116, 13421561824, 0⟩, ⟨5, 273, 2, 5693453, 6000000, 0, 0, 0⟩]
private def mask_g10_5_37 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 47576113, 16891758, 8033910599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_37 : checkProfileCanon false 37 10 5 ivs_g10_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_37) (mask := mask_g10_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_37_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_38_5 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) := groupStats_246_78_38
private def ivs_g10_5_38 : List AQInterval := [⟨5, 265, 2, 4962488, 5436210, 22875141795, 22263993278, 0⟩, ⟨5, 271, 2, 5436211, 5926768, 0, 0, 0⟩, ⟨5, 273, 2, 5926769, 6000000, 0, 0, 0⟩]
private def mask_g10_5_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332592, 47181160, 16808896, 7936357208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_38 : checkProfileCanon false 38 10 5 ivs_g10_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_38) (mask := mask_g10_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_39_5 : statsWU 245 78 38 = (330993, 46787806, 16726034, 7839592124) := groupStats_245_78_38
private def ivs_g10_5_39 : List AQInterval := [⟨5, 268, 2, 5093559, 5634698, 18803352852, 17754310427, 0⟩, ⟨5, 273, 2, 5634699, 6000000, 0, 0, 0⟩]
private def mask_g10_5_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330993, 46787806, 16726034, 7839592124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_39 : checkProfileCanon false 39 10 5 ivs_g10_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_39) (mask := mask_g10_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_40_51 : statsWU 260 83 38 = (393783, 59091071, 21111779, 10507673579) := groupStats_260_83_38
private def ivs_g10_5_40 : List AQInterval := [⟨51, 277, 2, 5224630, 5488436, 48861770960, 47636961109, 0⟩, ⟨51, 282, 2, 5488437, 6000000, 17473232172, 16763036127, 0⟩]
private def mask_g10_5_40 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393783, 59091071, 21111779, 10507673579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_40 : checkProfileCanon false 40 10 5 ivs_g10_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_40) (mask := mask_g10_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_40_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_41_51 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) := groupStats_259_83_38
private def ivs_g10_5_41 : List AQInterval := [⟨51, 281, 2, 5355701, 5844996, 42047463098, 41133706309, 0⟩, ⟨51, 282, 2, 5844997, 6000000, 0, 0, 0⟩]
private def mask_g10_5_41 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391989, 58624631, 21013122, 10386399179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_41 : checkProfileCanon false 41 10 5 ivs_g10_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_41) (mask := mask_g10_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_41_51.symm)
    (by decide +kernel)

theorem groupLo_10_5_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 10 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g10_5_5, hpr_g10_5_5⟩
  | 6 => exact ⟨ivs_g10_5_6, hpr_g10_5_6⟩
  | 7 => exact ⟨ivs_g10_5_7, hpr_g10_5_7⟩
  | 8 => exact ⟨ivs_g10_5_8, hpr_g10_5_8⟩
  | 9 => exact ⟨ivs_g10_5_9, hpr_g10_5_9⟩
  | 10 => exact ⟨ivs_g10_5_10, hpr_g10_5_10⟩
  | 11 => exact ⟨ivs_g10_5_11, hpr_g10_5_11⟩
  | 12 => exact ⟨ivs_g10_5_12, hpr_g10_5_12⟩
  | 13 => exact ⟨ivs_g10_5_13, hpr_g10_5_13⟩
  | 14 => exact ⟨ivs_g10_5_14, hpr_g10_5_14⟩
  | 15 => exact ⟨ivs_g10_5_15, hpr_g10_5_15⟩
  | 16 => exact ⟨ivs_g10_5_16, hpr_g10_5_16⟩
  | 17 => exact ⟨ivs_g10_5_17, hpr_g10_5_17⟩
  | 18 => exact ⟨ivs_g10_5_18, hpr_g10_5_18⟩
  | 19 => exact ⟨ivs_g10_5_19, hpr_g10_5_19⟩
  | 20 => exact ⟨ivs_g10_5_20, hpr_g10_5_20⟩
  | 21 => exact ⟨ivs_g10_5_21, hpr_g10_5_21⟩
  | 22 => exact ⟨ivs_g10_5_22, hpr_g10_5_22⟩
  | 23 => exact ⟨ivs_g10_5_23, hpr_g10_5_23⟩
  | 24 => exact ⟨ivs_g10_5_24, hpr_g10_5_24⟩
  | 25 => exact ⟨ivs_g10_5_25, hpr_g10_5_25⟩
  | 26 => exact ⟨ivs_g10_5_26, hpr_g10_5_26⟩
  | 27 => exact ⟨ivs_g10_5_27, hpr_g10_5_27⟩
  | 28 => exact ⟨ivs_g10_5_28, hpr_g10_5_28⟩
  | 29 => exact ⟨ivs_g10_5_29, hpr_g10_5_29⟩
  | 30 => exact ⟨ivs_g10_5_30, hpr_g10_5_30⟩
  | 31 => exact ⟨ivs_g10_5_31, hpr_g10_5_31⟩
  | 32 => exact ⟨ivs_g10_5_32, hpr_g10_5_32⟩
  | 33 => exact ⟨ivs_g10_5_33, hpr_g10_5_33⟩
  | 34 => exact ⟨ivs_g10_5_34, hpr_g10_5_34⟩
  | 35 => exact ⟨ivs_g10_5_35, hpr_g10_5_35⟩
  | 36 => exact ⟨ivs_g10_5_36, hpr_g10_5_36⟩
  | 37 => exact ⟨ivs_g10_5_37, hpr_g10_5_37⟩
  | 38 => exact ⟨ivs_g10_5_38, hpr_g10_5_38⟩
  | 39 => exact ⟨ivs_g10_5_39, hpr_g10_5_39⟩
  | 40 => exact ⟨ivs_g10_5_40, hpr_g10_5_40⟩
  | 41 => exact ⟨ivs_g10_5_41, hpr_g10_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
