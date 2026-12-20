import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup41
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

private abbrev pB_g10_5_0 := baseRank_90_42
private abbrev pT_g10_5_0 := tailRank_90_42
private theorem hpT_g10_5_0 : buildWUTables 90 42 = (pB_g10_5_0, pT_g10_5_0) := rank_eq_90_42
private abbrev pB_g10_5_2 := baseRank_83_38
private abbrev pT_g10_5_2 := tailRank_83_38
private theorem hpT_g10_5_2 : buildWUTables 83 38 = (pB_g10_5_2, pT_g10_5_2) := rank_eq_83_38
private abbrev pB_g10_5_11 := baseRank_78_38
private abbrev pT_g10_5_11 := tailRank_78_38
private theorem hpT_g10_5_11 : buildWUTables 78 38 = (pB_g10_5_11, pT_g10_5_11) := rank_eq_78_38
private abbrev pB_g10_5_14 := baseRank_69_31
private abbrev pT_g10_5_14 := tailRank_69_31
private theorem hpT_g10_5_14 : buildWUTables 69 31 = (pB_g10_5_14, pT_g10_5_14) := rank_eq_69_31
private abbrev pB_g10_5_16 := baseRank_74_33
private abbrev pT_g10_5_16 := tailRank_74_33
private theorem hpT_g10_5_16 : buildWUTables 74 33 = (pB_g10_5_16, pT_g10_5_16) := rank_eq_74_33
private abbrev pB_g10_5_20 := baseRank_64_29
private abbrev pT_g10_5_20 := tailRank_64_29
private theorem hpT_g10_5_20 : buildWUTables 64 29 = (pB_g10_5_20, pT_g10_5_20) := rank_eq_64_29
private abbrev pB_g10_5_22 := baseRank_64_31
private abbrev pT_g10_5_22 := tailRank_64_31
private theorem hpT_g10_5_22 : buildWUTables 64 31 = (pB_g10_5_22, pT_g10_5_22) := rank_eq_64_31
private def pTbl_g10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_5_0, pT_g10_5_0)
  | 2 => (pB_g10_5_2, pT_g10_5_2)
  | 11 => (pB_g10_5_11, pT_g10_5_11)
  | 14 => (pB_g10_5_14, pT_g10_5_14)
  | 16 => (pB_g10_5_16, pT_g10_5_16)
  | 20 => (pB_g10_5_20, pT_g10_5_20)
  | 22 => (pB_g10_5_22, pT_g10_5_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_5_5_2 : statsWU 295 83 38 = (456573, 76546691, 24564774, 15366740519) := groupStats_295_83_38
private def ivs_g10_5_5 : List AQInterval := [⟨2, 253, 4, 637145, 1529616, 0, 0, 0⟩, ⟨2, 246, 3, 1529617, 1982653, 144548797486, 141107080218, 0⟩, ⟨2, 257, 3, 1982654, 2744687, 64219837230, 63296997356, 0⟩, ⟨2, 256, 2, 2744688, 6000000, 0, 0, 0⟩]
private def mask_g10_5_5 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456573, 76546691, 24564774, 15366740519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_5 : checkProfileCanon false 5 10 5 ivs_g10_5_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_5) (mask := mask_g10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_5_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_6_0 : statsWU 299 90 42 = (537285, 92040081, 31337712, 18773216189) := groupStats_299_90_42
private theorem hst_g10_5_6_2 : statsWU 294 83 38 = (454779, 76017461, 24466117, 15210617669) := groupStats_294_83_38
private theorem hst_g10_5_6_11 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) := groupStats_278_78_38
private def ivs_g10_5_6 : List AQInterval := [⟨0, 255, 4, 768216, 1548466, 78016422558, 76544758632, 0⟩, ⟨11, 238, 3, 1548467, 2222425, 49820066971, 48813906152, 0⟩, ⟨2, 262, 3, 2222426, 3026950, 38164581601, 37252851076, 0⟩, ⟨2, 257, 2, 3026951, 6000000, 0, 0, 0⟩]
private def mask_g10_5_6 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537285, 92040081, 31337712, 18773216189)
  | 2 => (454779, 76017461, 24466117, 15210617669)
  | 11 => (383760, 60612760, 19460480, 11466514280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_6 : checkProfileCanon false 6 10 5 ivs_g10_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_6) (mask := mask_g10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_6_2.symm | inr hi => subst hi; exact hst_g10_5_6_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_7_0 : statsWU 298 90 42 = (535178, 91410088, 31211894, 18584848282) := groupStats_298_90_42
private theorem hst_g10_5_7_2 : statsWU 293 83 38 = (452985, 75490025, 24367460, 15055551485) := groupStats_293_83_38
private theorem hst_g10_5_7_11 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) := groupStats_277_78_38
private def ivs_g10_5_7 : List AQInterval := [⟨0, 259, 4, 899287, 1709405, 47524808663, 46281525577, 0⟩, ⟨11, 241, 3, 1709406, 2421386, 31813183502, 30960333916, 0⟩, ⟨2, 266, 3, 2421387, 3224378, 24597027148, 23744616259, 0⟩, ⟨2, 258, 2, 3224379, 6000000, 0, 0, 0⟩]
private def mask_g10_5_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535178, 91410088, 31211894, 18584848282)
  | 2 => (452985, 75490025, 24367460, 15055551485)
  | 11 => (382161, 60168238, 19377618, 11342937164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_7 : checkProfileCanon false 7 10 5 ivs_g10_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_7) (mask := mask_g10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_7_2.symm | inr hi => subst hi; exact hst_g10_5_7_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_8_0 : statsWU 297 90 42 = (533071, 90782202, 31086076, 18397738254) := groupStats_297_90_42
private theorem hst_g10_5_8_2 : statsWU 292 83 38 = (451191, 74964383, 24268803, 14901538379) := groupStats_292_83_38
private theorem hst_g10_5_8_11 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) := groupStats_276_78_38
private def ivs_g10_5_8 : List AQInterval := [⟨0, 262, 4, 1030358, 1847126, 12982705407, 11914144702, 0⟩, ⟨11, 244, 3, 1847127, 2577249, 25007583550, 24298729415, 0⟩, ⟨2, 269, 3, 2577250, 3350929, 19842309793, 18758152684, 0⟩, ⟨2, 260, 2, 3350930, 6000000, 0, 0, 0⟩]
private def mask_g10_5_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533071, 90782202, 31086076, 18397738254)
  | 2 => (451191, 74964383, 24268803, 14901538379)
  | 11 => (380562, 59725315, 19294756, 11220247493)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_8 : checkProfileCanon false 8 10 5 ivs_g10_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_8) (mask := mask_g10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_8_2.symm | inr hi => subst hi; exact hst_g10_5_8_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_9_0 : statsWU 296 90 42 = (530964, 90156423, 30960258, 18211881891) := groupStats_296_90_42
private theorem hst_g10_5_9_2 : statsWU 291 83 38 = (449397, 74440535, 24170146, 14748574763) := groupStats_291_83_38
private theorem hst_g10_5_9_11 : statsWU 275 78 38 = (378963, 59283991, 19211894, 11098442069) := groupStats_275_78_38
private def ivs_g10_5_9 : List AQInterval := [⟨0, 266, 4, 1161429, 1920612, 0, 0, 0⟩, ⟨11, 245, 3, 1920613, 2651354, 13374262556, 12627532944, 0⟩, ⟨2, 270, 3, 2651355, 3423317, 0, 0, 0⟩, ⟨2, 261, 2, 3423318, 6000000, 0, 0, 0⟩]
private def mask_g10_5_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530964, 90156423, 30960258, 18211881891)
  | 2 => (449397, 74440535, 24170146, 14748574763)
  | 11 => (378963, 59283991, 19211894, 11098442069)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_9 : checkProfileCanon false 9 10 5 ivs_g10_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_9) (mask := mask_g10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_9_2.symm | inr hi => subst hi; exact hst_g10_5_9_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_10_2 : statsWU 290 83 38 = (447603, 73918481, 24071489, 14596657049) := groupStats_290_83_38
private theorem hst_g10_5_10_11 : statsWU 274 78 38 = (377364, 58844266, 19129032, 10977517694) := groupStats_274_78_38
private def ivs_g10_5_10 : List AQInterval := [⟨11, 237, 3, 1292500, 1938426, 80276929454, 78506837119, 0⟩, ⟨11, 246, 3, 1938427, 2659456, 20045110378, 19283596477, 0⟩, ⟨2, 270, 3, 2659457, 3412977, 0, 0, 0⟩, ⟨2, 233, 1, 3412978, 6000000, 545625897009, 545326379031, 0⟩]
private def mask_g10_5_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (447603, 73918481, 24071489, 14596657049)
  | 11 => (377364, 58844266, 19129032, 10977517694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_10 : checkProfileCanon false 10 10 5 ivs_g10_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_10) (mask := mask_g10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_10_2.symm | inr hi => subst hi; exact hst_g10_5_10_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_11_0 : statsWU 294 90 42 = (526750, 88911186, 30708622, 17843913304) := groupStats_294_90_42
private theorem hst_g10_5_11_2 : statsWU 289 83 38 = (445809, 73398221, 23972832, 14445781649) := groupStats_289_83_38
private theorem hst_g10_5_11_11 : statsWU 273 78 38 = (375765, 58406140, 19046170, 10857471170) := groupStats_273_78_38
private def ivs_g10_5_11 : List AQInterval := [⟨11, 240, 3, 1423571, 2211633, 56442913099, 55143292429, 0⟩, ⟨2, 261, 3, 2211634, 2919189, 42878505543, 42042770890, 0⟩, ⟨0, 277, 3, 2919190, 3692533, 10944485349, 10123707597, 0⟩, ⟨0, 265, 2, 3692534, 6000000, 0, 0, 0⟩]
private def mask_g10_5_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526750, 88911186, 30708622, 17843913304)
  | 2 => (445809, 73398221, 23972832, 14445781649)
  | 11 => (375765, 58406140, 19046170, 10857471170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_11 : checkProfileCanon false 11 10 5 ivs_g10_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_11) (mask := mask_g10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_11_2.symm | inr hi => subst hi; exact hst_g10_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_12_0 : statsWU 293 90 42 = (524643, 88291728, 30582804, 17661792652) := groupStats_293_90_42
private theorem hst_g10_5_12_2 : statsWU 288 83 38 = (444015, 72879755, 23874175, 14295944975) := groupStats_288_83_38
private theorem hst_g10_5_12_11 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) := groupStats_272_78_38
private def ivs_g10_5_12 : List AQInterval := [⟨11, 244, 3, 1554642, 2417469, 46440918914, 45424254829, 0⟩, ⟨2, 265, 3, 2417470, 3142780, 17347285510, 16498563254, 0⟩, ⟨0, 281, 3, 3142781, 3884274, 0, 0, 0⟩, ⟨0, 266, 2, 3884275, 6000000, 0, 0, 0⟩]
private def mask_g10_5_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524643, 88291728, 30582804, 17661792652)
  | 2 => (444015, 72879755, 23874175, 14295944975)
  | 11 => (374166, 57969613, 18963308, 10738299299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_12 : checkProfileCanon false 12 10 5 ivs_g10_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_12) (mask := mask_g10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_12_2.symm | inr hi => subst hi; exact hst_g10_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_13_0 : statsWU 292 90 42 = (522536, 87674377, 30456986, 17480908809) := groupStats_292_90_42
private theorem hst_g10_5_13_2 : statsWU 287 83 38 = (442221, 72363083, 23775518, 14147143439) := groupStats_287_83_38
private theorem hst_g10_5_13_11 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) := groupStats_271_78_38
private def ivs_g10_5_13 : List AQInterval := [⟨11, 247, 3, 1685713, 2589956, 33882686431, 33055536088, 0⟩, ⟨2, 268, 3, 2589957, 3297322, 0, 0, 0⟩, ⟨0, 284, 3, 3297323, 3999950, 0, 0, 0⟩, ⟨0, 267, 2, 3999951, 6000000, 0, 0, 0⟩]
private def mask_g10_5_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522536, 87674377, 30456986, 17480908809)
  | 2 => (442221, 72363083, 23775518, 14147143439)
  | 11 => (372567, 57534685, 18880446, 10619998883)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_13 : checkProfileCanon false 13 10 5 ivs_g10_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_13) (mask := mask_g10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_13_2.symm | inr hi => subst hi; exact hst_g10_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_14_0 : statsWU 291 90 42 = (520429, 87059133, 30331168, 17301257561) := groupStats_291_90_42
private theorem hst_g10_5_14_2 : statsWU 286 83 38 = (440427, 71848205, 23676861, 13999373453) := groupStats_286_83_38
private theorem hst_g10_5_14_11 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) := groupStats_270_78_38
private def ivs_g10_5_14 : List AQInterval := [⟨11, 250, 3, 1816784, 2741018, 23515330719, 22824965737, 0⟩, ⟨2, 271, 3, 2741019, 3409673, 0, 0, 0⟩, ⟨0, 286, 3, 3409674, 4067230, 0, 0, 0⟩, ⟨0, 242, 1, 4067231, 6000000, 624851410058, 624495271211, 0⟩]
private def mask_g10_5_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520429, 87059133, 30331168, 17301257561)
  | 2 => (440427, 71848205, 23676861, 13999373453)
  | 11 => (370968, 57101356, 18797584, 10502566724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_14 : checkProfileCanon false 14 10 5 ivs_g10_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_14) (mask := mask_g10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_14_2.symm | inr hi => subst hi; exact hst_g10_5_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_15_0 : statsWU 290 90 42 = (518322, 86445996, 30205350, 17122834694) := groupStats_290_90_42
private theorem hst_g10_5_15_11 : statsWU 269 78 38 = (369369, 56669626, 18714722, 10385999624) := groupStats_269_78_38
private def ivs_g10_5_15 : List AQInterval := [⟨11, 252, 3, 1947855, 2873235, 9510986811, 8834267109, 0⟩, ⟨0, 275, 3, 2873236, 3541615, 17351626934, 16537738790, 0⟩, ⟨0, 288, 3, 3541616, 4127636, 0, 0, 0⟩, ⟨0, 272, 2, 4127637, 5540343, 204376152594, 203800121900, 0⟩, ⟨0, 270, 2, 5540344, 6000000, 0, 0, 0⟩]
private def mask_g10_5_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518322, 86445996, 30205350, 17122834694)
  | 11 => (369369, 56669626, 18714722, 10385999624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_15 : checkProfileCanon false 15 10 5 ivs_g10_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_15) (mask := mask_g10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_15_0.symm | inr hi => subst hi; exact hst_g10_5_15_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_16_0 : statsWU 289 90 42 = (516215, 85834966, 30079532, 16945635994) := groupStats_289_90_42
private theorem hst_g10_5_16_11 : statsWU 268 78 38 = (367770, 56239495, 18631860, 10270294385) := groupStats_268_78_38
private def ivs_g10_5_16 : List AQInterval := [⟨11, 255, 3, 2078926, 2993789, 1973488950, 1387363122, 0⟩, ⟨0, 278, 3, 2993790, 3669554, 22244288709, 21300612846, 0⟩, ⟨0, 290, 3, 3669555, 4178520, 0, 0, 0⟩, ⟨0, 272, 2, 4178521, 5421518, 220049725744, 219369338156, 0⟩, ⟨0, 271, 2, 5421519, 6000000, 0, 0, 0⟩]
private def mask_g10_5_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516215, 85834966, 30079532, 16945635994)
  | 11 => (367770, 56239495, 18631860, 10270294385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_16 : checkProfileCanon false 16 10 5 ivs_g10_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_16) (mask := mask_g10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_16_0.symm | inr hi => subst hi; exact hst_g10_5_16_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_17_0 : statsWU 288 90 42 = (514108, 85226043, 29953714, 16769657247) := groupStats_288_90_42
private theorem hst_g10_5_17_2 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) := groupStats_283_83_38
private theorem hst_g10_5_17_11 : statsWU 267 78 38 = (366171, 55810963, 18548998, 10155447809) := groupStats_267_78_38
private def ivs_g10_5_17 : List AQInterval := [⟨2, 267, 3, 2209997, 3098504, 45895169159, 44934680233, 0⟩, ⟨0, 280, 3, 3098505, 3780526, 5310412134, 4490318831, 0⟩, ⟨11, 249, 2, 3780527, 4398210, 82116816260, 81033975045, 0⟩, ⟨0, 275, 2, 4398211, 5742234, 177927275248, 177361151932, 0⟩, ⟨0, 272, 2, 5742235, 6000000, 0, 0, 0⟩]
private def mask_g10_5_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514108, 85226043, 29953714, 16769657247)
  | 2 => (435045, 70314335, 23380890, 13562216915)
  | 11 => (366171, 55810963, 18548998, 10155447809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_17 : checkProfileCanon false 17 10 5 ivs_g10_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_17) (mask := mask_g10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_17_2.symm | inr hi => subst hi; exact hst_g10_5_17_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_18_0 : statsWU 287 90 42 = (512001, 84619227, 29827896, 16594894239) := groupStats_287_90_42
private theorem hst_g10_5_18_2 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) := groupStats_282_83_38
private theorem hst_g10_5_18_11 : statsWU 266 78 38 = (364572, 55384030, 18466136, 10041456698) := groupStats_266_78_38
private def ivs_g10_5_18 : List AQInterval := [⟨2, 270, 3, 2341068, 3241414, 29193035696, 28385151296, 0⟩, ⟨0, 283, 3, 3241415, 3886144, 9716973494, 8870114344, 0⟩, ⟨11, 251, 2, 3886145, 4613804, 73061336426, 72195098256, 0⟩, ⟨0, 276, 2, 4613805, 6000000, 92017611340, 91463253414, 0⟩]
private def mask_g10_5_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512001, 84619227, 29827896, 16594894239)
  | 2 => (433251, 69806633, 23282233, 13418537249)
  | 11 => (364572, 55384030, 18466136, 10041456698)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_18 : checkProfileCanon false 18 10 5 ivs_g10_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_18) (mask := mask_g10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_18_2.symm | inr hi => subst hi; exact hst_g10_5_18_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_19_0 : statsWU 286 90 42 = (509894, 84014518, 29702078, 16421342756) := groupStats_286_90_42
private theorem hst_g10_5_19_2 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) := groupStats_281_83_38
private theorem hst_g10_5_19_11 : statsWU 265 78 38 = (362973, 54958696, 18383274, 9928317854) := groupStats_265_78_38
private def ivs_g10_5_19 : List AQInterval := [⟨2, 273, 3, 2472139, 3370915, 14260059280, 13569441787, 0⟩, ⟨0, 285, 3, 3370916, 3968546, 0, 0, 0⟩, ⟨11, 252, 2, 3968547, 4750896, 62055040653, 61331839544, 0⟩, ⟨11, 265, 2, 4750897, 6000000, 5797964251, 5399798795, 0⟩]
private def mask_g10_5_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509894, 84014518, 29702078, 16421342756)
  | 2 => (431457, 69300725, 23183576, 13275871193)
  | 11 => (362973, 54958696, 18383274, 9928317854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_19 : checkProfileCanon false 19 10 5 ivs_g10_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_19) (mask := mask_g10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_19_2.symm | inr hi => subst hi; exact hst_g10_5_19_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_20_0 : statsWU 285 90 42 = (507787, 83411916, 29576260, 16248998584) := groupStats_285_90_42
private theorem hst_g10_5_20_2 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) := groupStats_280_83_38
private theorem hst_g10_5_20_11 : statsWU 264 78 38 = (361374, 54534961, 18300412, 9816028079) := groupStats_264_78_38
private def ivs_g10_5_20 : List AQInterval := [⟨2, 276, 3, 2603210, 3458052, 4268684921, 3592184402, 0⟩, ⟨0, 286, 3, 3458053, 3990243, 0, 0, 0⟩, ⟨11, 252, 2, 3990244, 4735730, 61322287606, 60576379500, 0⟩, ⟨0, 279, 2, 4735731, 5993368, 152031428982, 151405539182, 0⟩, ⟨0, 276, 2, 5993369, 6000000, 0, 0, 0⟩]
private def mask_g10_5_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507787, 83411916, 29576260, 16248998584)
  | 2 => (429663, 68796611, 23084919, 13134215159)
  | 11 => (361374, 54534961, 18300412, 9816028079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_20 : checkProfileCanon false 20 10 5 ivs_g10_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_20) (mask := mask_g10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_2.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_20_2.symm | inr hi => subst hi; exact hst_g10_5_20_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_21_0 : statsWU 284 90 42 = (505680, 82811421, 29450442, 16077857509) := groupStats_284_90_42
private theorem hst_g10_5_21_11 : statsWU 263 78 38 = (359775, 54112825, 18217550, 9704584175) := groupStats_263_78_38
private def ivs_g10_5_21 : List AQInterval := [⟨0, 278, 3, 2734281, 3511457, 63190968698, 62220197958, 0⟩, ⟨0, 287, 3, 3511458, 4007740, 0, 0, 0⟩, ⟨11, 252, 2, 4007741, 4711684, 62018843735, 61251875693, 0⟩, ⟨11, 264, 2, 4711685, 5907241, 10887734115, 10445264133, 0⟩, ⟨11, 265, 2, 5907242, 6000000, 0, 0, 0⟩]
private def mask_g10_5_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505680, 82811421, 29450442, 16077857509)
  | 11 => (359775, 54112825, 18217550, 9704584175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_21 : checkProfileCanon false 21 10 5 ivs_g10_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_21) (mask := mask_g10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_21_0.symm | inr hi => subst hi; exact hst_g10_5_21_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_22_0 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) := groupStats_283_90_42
private theorem hst_g10_5_22_11 : statsWU 262 78 38 = (358176, 53692288, 18134688, 9593982944) := groupStats_262_78_38
private def ivs_g10_5_22 : List AQInterval := [⟨0, 281, 3, 2865352, 3684697, 36614983718, 35670671033, 0⟩, ⟨0, 289, 3, 3684698, 4044616, 0, 0, 0⟩, ⟨11, 253, 2, 4044617, 4733242, 68643292293, 66473774646, 0⟩, ⟨11, 264, 2, 4733243, 5909295, 8259441790, 7815007837, 0⟩, ⟨11, 265, 2, 5909296, 6000000, 0, 0, 0⟩]
private def mask_g10_5_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503573, 82213033, 29324624, 15907915317)
  | 11 => (358176, 53692288, 18134688, 9593982944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_22 : checkProfileCanon false 22 10 5 ivs_g10_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_22) (mask := mask_g10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_22_0.symm | inr hi => subst hi; exact hst_g10_5_22_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_23_0 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) := groupStats_282_90_42
private theorem hst_g10_5_23_11 : statsWU 261 78 38 = (356577, 53273350, 18051826, 9484221188) := groupStats_261_78_38
private def ivs_g10_5_23 : List AQInterval := [⟨0, 284, 3, 2996423, 3836227, 14594308794, 13576591126, 0⟩, ⟨0, 290, 3, 3836228, 4034958, 0, 0, 0⟩, ⟨11, 252, 2, 4034959, 4610932, 69987531367, 68036278524, 0⟩, ⟨11, 262, 2, 4610933, 5713058, 17002664877, 16495804523, 0⟩, ⟨11, 265, 2, 5713059, 6000000, 0, 0, 0⟩]
private def mask_g10_5_23 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501466, 81616752, 29198806, 15739167794)
  | 11 => (356577, 53273350, 18051826, 9484221188)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_23 : checkProfileCanon false 23 10 5 ivs_g10_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_23) (mask := mask_g10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_23_0.symm | inr hi => subst hi; exact hst_g10_5_23_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_24_0 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) := groupStats_281_90_42
private theorem hst_g10_5_24_16 : statsWU 243 74 33 = (295596, 41209819, 14112329, 6836482051) := groupStats_243_74_33
private def ivs_g10_5_24 : List AQInterval := [⟨0, 287, 3, 3127494, 3948577, 0, 0, 0⟩, ⟨16, 240, 2, 3948578, 4969113, 29294795819, 28854541392, 0⟩, ⟨16, 254, 2, 4969114, 6000000, 0, 0, 0⟩]
private def mask_g10_5_24 (i : Nat) : Bool := (i == 0) || ((i == 16))
private def pSt_g10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499359, 81022578, 29072988, 15571610726)
  | 16 => (295596, 41209819, 14112329, 6836482051)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_24 : checkProfileCanon false 24 10 5 ivs_g10_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_24) (mask := mask_g10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_24_0.symm | inr hi => subst hi; exact hst_g10_5_24_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_25_16 : statsWU 242 74 33 = (294168, 40862815, 14042476, 6752160079) := groupStats_242_74_33
private theorem hst_g10_5_25_20 : statsWU 230 64 29 = (214920, 28055790, 8901815, 4391258130) := groupStats_230_64_29
private def ivs_g10_5_25 : List AQInterval := [⟨20, 225, 2, 3258565, 3983665, 31280934365, 30735820117, 0⟩, ⟨16, 241, 2, 3983666, 4970702, 41289895000, 40833271685, 0⟩, ⟨16, 255, 2, 4970703, 6000000, 0, 0, 0⟩]
private def mask_g10_5_25 (i : Nat) : Bool := (i == 16) || ((i == 20))
private def pSt_g10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (294168, 40862815, 14042476, 6752160079)
  | 20 => (214920, 28055790, 8901815, 4391258130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_25 : checkProfileCanon false 25 10 5 ivs_g10_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_25) (mask := mask_g10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_16.symm | inr hi => subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_25_16.symm | inr hi => subst hi; exact hst_g10_5_25_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_26_11 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) := groupStats_258_78_38
private theorem hst_g10_5_26_14 : statsWU 248 69 31 = (267696, 37679824, 11950016, 6358335776) := groupStats_248_69_31
private theorem hst_g10_5_26_20 : statsWU 229 64 29 = (213840, 27807390, 8856090, 4334126130) := groupStats_229_64_29
private def ivs_g10_5_26 : List AQInterval := [⟨20, 227, 2, 3389636, 4154179, 21170275776, 20771395088, 0⟩, ⟨14, 248, 2, 4154180, 5091853, 4025136807, 3666905284, 0⟩, ⟨11, 266, 2, 5091854, 6000000, 0, 0, 0⟩]
private def mask_g10_5_26 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 20)))
private def pSt_g10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (351780, 52026130, 17803240, 9159940790)
  | 14 => (267696, 37679824, 11950016, 6358335776)
  | 20 => (213840, 27807390, 8856090, 4334126130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_26 : checkProfileCanon false 26 10 5 ivs_g10_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_26) (mask := mask_g10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_14.symm | inr hi => subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_26_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_26_14.symm | inr hi => subst hi; exact hst_g10_5_26_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_27_11 : statsWU 257 78 38 = (350181, 51613588, 17720378, 9053504954) := groupStats_257_78_38
private theorem hst_g10_5_27_14 : statsWU 247 69 31 = (266448, 37370320, 11893072, 6281578784) := groupStats_247_69_31
private theorem hst_g10_5_27_20 : statsWU 228 64 29 = (212760, 27560070, 8810365, 4277489850) := groupStats_228_64_29
private def ivs_g10_5_27 : List AQInterval := [⟨20, 229, 2, 3520707, 4297692, 13215903055, 12905691071, 0⟩, ⟨14, 250, 2, 4297693, 5216311, 0, 0, 0⟩, ⟨11, 266, 2, 5216312, 6000000, 0, 0, 0⟩]
private def mask_g10_5_27 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 20)))
private def pSt_g10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (350181, 51613588, 17720378, 9053504954)
  | 14 => (266448, 37370320, 11893072, 6281578784)
  | 20 => (212760, 27560070, 8810365, 4277489850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_27 : checkProfileCanon false 27 10 5 ivs_g10_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_27) (mask := mask_g10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_14.symm | inr hi => subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_27_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_27_14.symm | inr hi => subst hi; exact hst_g10_5_27_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_28_11 : statsWU 256 78 38 = (348582, 51202645, 17637516, 8947892603) := groupStats_256_78_38
private theorem hst_g10_5_28_14 : statsWU 246 69 31 = (265200, 37062064, 11836128, 6205439552) := groupStats_246_69_31
private theorem hst_g10_5_28_20 : statsWU 227 64 29 = (211680, 27313830, 8764640, 4221347130) := groupStats_227_64_29
private def ivs_g10_5_28 : List AQInterval := [⟨20, 231, 2, 3651778, 4424877, 6328032597, 6077746016, 0⟩, ⟨14, 252, 2, 4424878, 5310113, 901375793, 594641890, 0⟩, ⟨11, 266, 2, 5310114, 6000000, 0, 0, 0⟩]
private def mask_g10_5_28 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 20)))
private def pSt_g10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348582, 51202645, 17637516, 8947892603)
  | 14 => (265200, 37062064, 11836128, 6205439552)
  | 20 => (211680, 27313830, 8764640, 4221347130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_28 : checkProfileCanon false 28 10 5 ivs_g10_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_28) (mask := mask_g10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_14.symm | inr hi => subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_28_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_28_14.symm | inr hi => subst hi; exact hst_g10_5_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_29_11 : statsWU 255 78 38 = (346983, 50793301, 17554654, 8843100539) := groupStats_255_78_38
private theorem hst_g10_5_29_20 : statsWU 226 64 29 = (210600, 27068670, 8718915, 4165695810) := groupStats_226_64_29
private def ivs_g10_5_29 : List AQInterval := [⟨20, 233, 2, 3782849, 4502961, 2300914613, 2054752575, 0⟩, ⟨11, 259, 2, 4502962, 5306353, 33964732221, 33432096438, 0⟩, ⟨11, 267, 2, 5306354, 6000000, 0, 0, 0⟩]
private def mask_g10_5_29 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (346983, 50793301, 17554654, 8843100539)
  | 20 => (210600, 27068670, 8718915, 4165695810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_29 : checkProfileCanon false 29 10 5 ivs_g10_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_29) (mask := mask_g10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_29_11.symm | inr hi => subst hi; exact hst_g10_5_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_30_11 : statsWU 254 78 38 = (345384, 50385556, 17471792, 8739125564) := groupStats_254_78_38
private theorem hst_g10_5_30_22 : statsWU 229 64 31 = (215424, 28014096, 8954880, 4366276464) := groupStats_229_64_31
private def ivs_g10_5_30 : List AQInterval := [⟨22, 236, 2, 3913920, 4539486, 0, 0, 0⟩, ⟨11, 259, 2, 4539487, 5316277, 28884314032, 28335536644, 0⟩, ⟨11, 267, 2, 5316278, 6000000, 0, 0, 0⟩]
private def mask_g10_5_30 (i : Nat) : Bool := (i == 11) || ((i == 22))
private def pSt_g10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345384, 50385556, 17471792, 8739125564)
  | 22 => (215424, 28014096, 8954880, 4366276464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_30 : checkProfileCanon false 30 10 5 ivs_g10_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_30) (mask := mask_g10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => subst hi; exact hpT_g10_5_22.symm)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_30_11.symm | inr hi => subst hi; exact hst_g10_5_30_22.symm)
    (by decide +kernel)

private theorem hst_g10_5_31_16 : statsWU 236 74 33 = (285600, 38810779, 13623358, 6260672467) := groupStats_236_74_33
private def ivs_g10_5_31 : List AQInterval := [⟨16, 242, 2, 4044991, 4750873, 60376964953, 59249229774, 0⟩, ⟨16, 252, 2, 4750874, 5746740, 0, 0, 0⟩, ⟨16, 258, 2, 5746741, 6000000, 0, 0, 0⟩]
private def mask_g10_5_31 (i : Nat) : Bool := (i == 16)
private def pSt_g10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285600, 38810779, 13623358, 6260672467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_31 : checkProfileCanon false 31 10 5 ivs_g10_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_31) (mask := mask_g10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_31_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_32_11 : statsWU 252 78 38 = (342186, 49574863, 17306068, 8533614089) := groupStats_252_78_38
private theorem hst_g10_5_32_16 : statsWU 235 74 33 = (284172, 38473771, 13553505, 6181138579) := groupStats_235_74_33
private def ivs_g10_5_32 : List AQInterval := [⟨16, 245, 2, 4176062, 5060009, 40121253959, 39306779800, 0⟩, ⟨11, 267, 2, 5060010, 6000000, 0, 0, 0⟩]
private def mask_g10_5_32 (i : Nat) : Bool := (i == 11) || ((i == 16))
private def pSt_g10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (342186, 49574863, 17306068, 8533614089)
  | 16 => (284172, 38473771, 13553505, 6181138579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_32 : checkProfileCanon false 32 10 5 ivs_g10_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_32) (mask := mask_g10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_32_11.symm | inr hi => subst hi; exact hst_g10_5_32_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_33_11 : statsWU 251 78 38 = (340587, 49171915, 17223206, 8432071193) := groupStats_251_78_38
private theorem hst_g10_5_33_16 : statsWU 234 74 33 = (282744, 38138191, 13483652, 6102277279) := groupStats_234_74_33
private def ivs_g10_5_33 : List AQInterval := [⟨16, 247, 2, 4307133, 5258461, 23465890418, 23072411341, 0⟩, ⟨11, 267, 2, 5258462, 6000000, 0, 0, 0⟩]
private def mask_g10_5_33 (i : Nat) : Bool := (i == 11) || ((i == 16))
private def pSt_g10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340587, 49171915, 17223206, 8432071193)
  | 16 => (282744, 38138191, 13483652, 6102277279)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_33 : checkProfileCanon false 33 10 5 ivs_g10_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_33) (mask := mask_g10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_33_11.symm | inr hi => subst hi; exact hst_g10_5_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_34_11 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) := groupStats_250_78_38
private theorem hst_g10_5_34_16 : statsWU 233 74 33 = (281316, 37804039, 13413799, 6024085711) := groupStats_233_74_33
private def ivs_g10_5_34 : List AQInterval := [⟨16, 250, 2, 4438204, 5431705, 18696221202, 18265908781, 0⟩, ⟨11, 268, 2, 5431706, 6000000, 0, 0, 0⟩]
private def mask_g10_5_34 (i : Nat) : Bool := (i == 11) || ((i == 16))
private def pSt_g10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338988, 48770566, 17140344, 8331332594)
  | 16 => (281316, 37804039, 13413799, 6024085711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_34 : checkProfileCanon false 34 10 5 ivs_g10_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_34) (mask := mask_g10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_11.symm | inr hi => subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_34_11.symm | inr hi => subst hi; exact hst_g10_5_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_35_11 : statsWU 249 78 38 = (337389, 48370816, 17057482, 8231395094) := groupStats_249_78_38
private def ivs_g10_5_35 : List AQInterval := [⟨11, 259, 2, 4569275, 5097285, 44500085365, 43309339275, 0⟩, ⟨11, 267, 2, 5097286, 5969257, 0, 0, 0⟩, ⟨11, 268, 2, 5969258, 6000000, 0, 0, 0⟩]
private def mask_g10_5_35 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337389, 48370816, 17057482, 8231395094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_35 : checkProfileCanon false 35 10 5 ivs_g10_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_35) (mask := mask_g10_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_35_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_36_11 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) := groupStats_248_78_38
private def ivs_g10_5_36 : List AQInterval := [⟨11, 262, 2, 4700346, 5412401, 30399750002, 29491778510, 0⟩, ⟨11, 268, 2, 5412402, 6000000, 0, 0, 0⟩]
private def mask_g10_5_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335790, 47972665, 16974620, 8132255495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_36 : checkProfileCanon false 36 10 5 ivs_g10_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_36) (mask := mask_g10_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_37_11 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) := groupStats_247_78_38
private def ivs_g10_5_37 : List AQInterval := [⟨11, 265, 2, 4831417, 5640921, 24050625356, 23395160527, 0⟩, ⟨11, 268, 2, 5640922, 6000000, 0, 0, 0⟩]
private def mask_g10_5_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 47576113, 16891758, 8033910599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_37 : checkProfileCanon false 37 10 5 ivs_g10_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_37) (mask := mask_g10_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_38_2 : statsWU 262 83 38 = (397371, 60029333, 21309093, 10753029989) := groupStats_262_83_38
private def ivs_g10_5_38 : List AQInterval := [⟨2, 273, 2, 4962488, 5291285, 102118476806, 99615599646, 0⟩, ⟨2, 278, 2, 5291286, 6000000, 10545240340, 10028811626, 0⟩]
private def mask_g10_5_38 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397371, 60029333, 21309093, 10753029989)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_38 : checkProfileCanon false 38 10 5 ivs_g10_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_38) (mask := mask_g10_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_38_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_39_2 : statsWU 261 83 38 = (395577, 59559305, 21210436, 10629882653) := groupStats_261_83_38
private def ivs_g10_5_39 : List AQInterval := [⟨2, 277, 2, 5093559, 5769463, 68110641995, 67361262684, 0⟩, ⟨2, 278, 2, 5769464, 6000000, 0, 0, 0⟩]
private def mask_g10_5_39 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395577, 59559305, 21210436, 10629882653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_39 : checkProfileCanon false 39 10 5 ivs_g10_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_39) (mask := mask_g10_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_40_2 : statsWU 260 83 38 = (393783, 59091071, 21111779, 10507673579) := groupStats_260_83_38
private def ivs_g10_5_40 : List AQInterval := [⟨2, 280, 2, 5224630, 6000000, 53256364033, 52623835323, 0⟩]
private def mask_g10_5_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393783, 59091071, 21111779, 10507673579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_40 : checkProfileCanon false 40 10 5 ivs_g10_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_40) (mask := mask_g10_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_41_2 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) := groupStats_259_83_38
private def ivs_g10_5_41 : List AQInterval := [⟨2, 279, 2, 5355701, 6000000, 12415658762, 11884649670, 0⟩]
private def mask_g10_5_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391989, 58624631, 21013122, 10386399179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_41 : checkProfileCanon false 41 10 5 ivs_g10_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_41) (mask := mask_g10_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_41_2.symm)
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
