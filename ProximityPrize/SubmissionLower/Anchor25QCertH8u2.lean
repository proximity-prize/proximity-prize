import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g8_2_0 := baseRank_63_30
private abbrev pT_g8_2_0 := tailRank_63_30
private theorem hpT_g8_2_0 : buildWUTables 63 30 = (pB_g8_2_0, pT_g8_2_0) := rank_eq_63_30
private abbrev pB_g8_2_5 := baseRank_80_41
private abbrev pT_g8_2_5 := tailRank_80_41
private theorem hpT_g8_2_5 : buildWUTables 80 41 = (pB_g8_2_5, pT_g8_2_5) := rank_eq_80_41
private abbrev pB_g8_2_13 := baseRank_72_34
private abbrev pT_g8_2_13 := tailRank_72_34
private theorem hpT_g8_2_13 : buildWUTables 72 34 = (pB_g8_2_13, pT_g8_2_13) := rank_eq_72_34
private abbrev pB_g8_2_14 := baseRank_71_34
private abbrev pT_g8_2_14 := tailRank_71_34
private theorem hpT_g8_2_14 : buildWUTables 71 34 = (pB_g8_2_14, pT_g8_2_14) := rank_eq_71_34
private abbrev pB_g8_2_19 := baseRank_76_36
private abbrev pT_g8_2_19 := tailRank_76_36
private theorem hpT_g8_2_19 : buildWUTables 76 36 = (pB_g8_2_19, pT_g8_2_19) := rank_eq_76_36
private abbrev pB_g8_2_20 := baseRank_75_36
private abbrev pT_g8_2_20 := tailRank_75_36
private theorem hpT_g8_2_20 : buildWUTables 75 36 = (pB_g8_2_20, pT_g8_2_20) := rank_eq_75_36
private abbrev pB_g8_2_36 := baseRank_92_45
private abbrev pT_g8_2_36 := tailRank_92_45
private theorem hpT_g8_2_36 : buildWUTables 92 45 = (pB_g8_2_36, pT_g8_2_36) := rank_eq_92_45
private abbrev pB_g8_2_42 := baseRank_95_45
private abbrev pT_g8_2_42 := tailRank_95_45
private theorem hpT_g8_2_42 : buildWUTables 95 45 = (pB_g8_2_42, pT_g8_2_42) := rank_eq_95_45
private abbrev pB_g8_2_51 := baseRank_85_41
private abbrev pT_g8_2_51 := tailRank_85_41
private theorem hpT_g8_2_51 : buildWUTables 85 41 = (pB_g8_2_51, pT_g8_2_51) := rank_eq_85_41
private abbrev pB_g8_2_54 := baseRank_83_41
private abbrev pT_g8_2_54 := tailRank_83_41
private theorem hpT_g8_2_54 : buildWUTables 83 41 = (pB_g8_2_54, pT_g8_2_54) := rank_eq_83_41
private abbrev pB_g8_2_55 := baseRank_63_29
private abbrev pT_g8_2_55 := tailRank_63_29
private theorem hpT_g8_2_55 : buildWUTables 63 29 = (pB_g8_2_55, pT_g8_2_55) := rank_eq_63_29
private abbrev pB_g8_2_58 := baseRank_83_40
private abbrev pT_g8_2_58 := tailRank_83_40
private theorem hpT_g8_2_58 : buildWUTables 83 40 = (pB_g8_2_58, pT_g8_2_58) := rank_eq_83_40
private abbrev pB_g8_2_80 := baseRank_73_38
private abbrev pT_g8_2_80 := tailRank_73_38
private theorem hpT_g8_2_80 : buildWUTables 73 38 = (pB_g8_2_80, pT_g8_2_80) := rank_eq_73_38
private abbrev pB_g8_2_81 := baseRank_79_41
private abbrev pT_g8_2_81 := tailRank_79_41
private theorem hpT_g8_2_81 : buildWUTables 79 41 = (pB_g8_2_81, pT_g8_2_81) := rank_eq_79_41
private def pTbl_g8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_2_0, pT_g8_2_0)
  | 5 => (pB_g8_2_5, pT_g8_2_5)
  | 13 => (pB_g8_2_13, pT_g8_2_13)
  | 14 => (pB_g8_2_14, pT_g8_2_14)
  | 19 => (pB_g8_2_19, pT_g8_2_19)
  | 20 => (pB_g8_2_20, pT_g8_2_20)
  | 36 => (pB_g8_2_36, pT_g8_2_36)
  | 42 => (pB_g8_2_42, pT_g8_2_42)
  | 51 => (pB_g8_2_51, pT_g8_2_51)
  | 54 => (pB_g8_2_54, pT_g8_2_54)
  | 55 => (pB_g8_2_55, pT_g8_2_55)
  | 58 => (pB_g8_2_58, pT_g8_2_58)
  | 80 => (pB_g8_2_80, pT_g8_2_80)
  | 81 => (pB_g8_2_81, pT_g8_2_81)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_2_6_14 : statsWU 268 71 34 = (310555, 46978925, 14341355, 8552121445) := groupStats_268_71_34
private def ivs_g8_2_6 : List AQInterval := [⟨14, 229, 4, 769273, 2651856, 18457450625, 17574342360, 0⟩, ⟨14, 213, 2, 2651857, 6950000, 0, 0, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 14)
private def pSt_g8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (310555, 46978925, 14341355, 8552121445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_6 : checkProfileCanon true 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_14.symm)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_6_14.symm)
    (by decide +kernel)

private theorem hst_g8_2_7_14 : statsWU 267 71 34 = (309225, 46622485, 14278670, 8456595525) := groupStats_267_71_34
private def ivs_g8_2_7 : List AQInterval := [⟨14, 232, 4, 900344, 2766115, 5015528795, 4273115551, 0⟩, ⟨14, 214, 2, 2766116, 6950000, 0, 0, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 14)
private def pSt_g8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (309225, 46622485, 14278670, 8456595525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_7 : checkProfileCanon true 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_14.symm)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_7_14.symm)
    (by decide +kernel)

private theorem hst_g8_2_8_14 : statsWU 266 71 34 = (307895, 46267375, 14215985, 8361781155) := groupStats_266_71_34
private def ivs_g8_2_8 : List AQInterval := [⟨14, 237, 4, 1031415, 2842111, 2440352858, 1534100174, 0⟩, ⟨14, 216, 2, 2842112, 6950000, 0, 0, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 14)
private def pSt_g8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (307895, 46267375, 14215985, 8361781155)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_8 : checkProfileCanon true 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_14.symm)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_8_14.symm)
    (by decide +kernel)

private theorem hst_g8_2_9_14 : statsWU 265 71 34 = (306565, 45913595, 14153300, 8267675675) := groupStats_265_71_34
private def ivs_g8_2_9 : List AQInterval := [⟨14, 238, 4, 1162486, 2708880, 0, 0, 0⟩, ⟨14, 217, 2, 2708881, 6950000, 0, 0, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 14)
private def pSt_g8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (306565, 45913595, 14153300, 8267675675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_9 : checkProfileCanon true 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_14.symm)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_9_14.symm)
    (by decide +kernel)

private theorem hst_g8_2_10_14 : statsWU 264 71 34 = (305235, 45561145, 14090615, 8174276425) := groupStats_264_71_34
private def ivs_g8_2_10 : List AQInterval := [⟨14, 233, 4, 1293557, 1943883, 0, 0, 0⟩, ⟨14, 229, 3, 1943884, 4095792, 47666524375, 46895887594, 0⟩, ⟨14, 223, 2, 4095793, 6950000, 0, 0, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 14)
private def pSt_g8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (305235, 45561145, 14090615, 8174276425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_10 : checkProfileCanon true 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_14.symm)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_10_14.symm)
    (by decide +kernel)

private theorem hst_g8_2_11_5 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g8_2_11 : List AQInterval := [⟨5, 248, 4, 1424628, 2621575, 17978520836, 16720850725, 0⟩, ⟨5, 227, 2, 2621576, 4845959, 206567264202, 205824126627, 0⟩, ⟨5, 240, 2, 4845960, 6950000, 0, 0, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 5)
private def pSt_g8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_11 : checkProfileCanon true 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_5.symm)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_11_5.symm)
    (by decide +kernel)

private theorem hst_g8_2_12_5 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_41
private def ivs_g8_2_12 : List AQInterval := [⟨5, 252, 4, 1555699, 2742151, 4843272286, 3883283122, 0⟩, ⟨5, 227, 2, 2742152, 4897406, 183880660036, 183338145398, 0⟩, ⟨5, 240, 2, 4897407, 6950000, 0, 0, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 5)
private def pSt_g8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_12 : checkProfileCanon true 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_5.symm)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_12_5.symm)
    (by decide +kernel)

private theorem hst_g8_2_13_51 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) := groupStats_287_85_41
private def ivs_g8_2_13 : List AQInterval := [⟨51, 262, 4, 1686770, 2617426, 73049977961, 70662942698, 0⟩, ⟨51, 259, 3, 2617427, 4084467, 100059133090, 98352865544, 0⟩, ⟨51, 247, 2, 4084468, 6950000, 0, 0, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (463995, 76144950, 25605517, 14899348170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_13 : checkProfileCanon true 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_13_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_14_51 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) := groupStats_286_85_41
private def ivs_g8_2_14 : List AQInterval := [⟨51, 267, 4, 1817841, 2871902, 45174418817, 43190980917, 0⟩, ⟨51, 265, 3, 2871903, 4516234, 56833851196, 55848602669, 0⟩, ⟨51, 248, 2, 4516235, 6950000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (462105, 75602520, 25498788, 14743670760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_14 : checkProfileCanon true 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_14_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_15_51 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) := groupStats_285_85_41
private def ivs_g8_2_15 : List AQInterval := [⟨51, 270, 4, 1948912, 3031720, 19054207757, 17593628765, 0⟩, ⟨51, 269, 3, 3031721, 4736893, 44854344016, 43916733046, 0⟩, ⟨51, 250, 2, 4736894, 6950000, 0, 0, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (460215, 75061980, 25392059, 14589076320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_15 : checkProfileCanon true 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_16_51 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) := groupStats_284_85_41
private def ivs_g8_2_16 : List AQInterval := [⟨51, 274, 4, 2079983, 3161028, 3222773854, 2088124378, 0⟩, ⟨51, 272, 3, 3161029, 4882227, 37970045438, 36920998869, 0⟩, ⟨51, 251, 2, 4882228, 6950000, 0, 0, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (458325, 74523330, 25285330, 14435561070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_16 : checkProfileCanon true 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_17_51 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) := groupStats_283_85_41
private def ivs_g8_2_17 : List AQInterval := [⟨51, 274, 4, 2211054, 2995686, 0, 0, 0⟩, ⟨51, 267, 3, 2995687, 4495726, 64537853221, 63476676504, 0⟩, ⟨51, 252, 2, 4495727, 6950000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (456435, 73986570, 25178601, 14283121230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_17 : checkProfileCanon true 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_17_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_18_36 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) := groupStats_287_92_45
private def ivs_g8_2_18 : List AQInterval := [⟨36, 281, 4, 2342125, 3281746, 30860109937, 29063628469, 0⟩, ⟨36, 276, 3, 3281747, 4920515, 63653059844, 62482964815, 0⟩, ⟨36, 255, 2, 4920516, 6950000, 0, 0, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 36)
private def pSt_g8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534336, 88560488, 31865074, 17383701944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_18 : checkProfileCanon true 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_19_36 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) := groupStats_286_92_45
private def ivs_g8_2_19 : List AQInterval := [⟨36, 285, 4, 2473196, 3456169, 4705961263, 3370906891, 0⟩, ⟨36, 280, 3, 3456170, 5165658, 39558698622, 38491503584, 0⟩, ⟨36, 258, 2, 5165659, 6950000, 0, 0, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 36)
private def pSt_g8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (532128, 87926792, 31730041, 17201831192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_19 : checkProfileCanon true 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_19_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_20_5 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_41
private theorem hst_g8_2_20_36 : statsWU 285 92 45 = (529920, 87295304, 31595008, 17021225624) := groupStats_285_92_45
private def ivs_g8_2_20 : List AQInterval := [⟨36, 284, 4, 2604267, 2902926, 0, 0, 0⟩, ⟨5, 254, 3, 2902927, 4121597, 49053889070, 47779817018, 0⟩, ⟨5, 249, 2, 4121598, 6950000, 70014196168, 69552322494, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378225, 57254860, 19639820, 10315523740)
  | 36 => (529920, 87295304, 31595008, 17021225624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_20 : checkProfileCanon true 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_20_5.symm | inr hi => subst hi; exact hst_g8_2_20_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_21_5 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_41
private theorem hst_g8_2_21_80 : statsWU 248 73 38 = (298775, 42336066, 14161232, 7158145652) := groupStats_248_73_38
private def ivs_g8_2_21 : List AQInterval := [⟨80, 244, 3, 2735338, 4325615, 17302841594, 16463116591, 0⟩, ⟨5, 246, 2, 4325616, 6950000, 0, 0, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 5) || ((i == 80))
private def pSt_g8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376544, 56811076, 19550440, 10198364764)
  | 80 => (298775, 42336066, 14161232, 7158145652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_21 : checkProfileCanon true 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_80.symm)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_21_5.symm | inr hi => subst hi; exact hst_g8_2_21_80.symm)
    (by decide +kernel)

private theorem hst_g8_2_22_5 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_41
private theorem hst_g8_2_22_42 : statsWU 333 95 45 = (672129, 127411651, 41481650, 28881859759) := groupStats_333_95_45
private def ivs_g8_2_22 : List AQInterval := [⟨42, 327, 4, 2866409, 4344602, 36901438847, 34715249617, 0⟩, ⟨5, 247, 2, 4344603, 6950000, 7962266540, 7536818778, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374863, 56368973, 19461060, 10082091675)
  | 42 => (672129, 127411651, 41481650, 28881859759)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_22 : checkProfileCanon true 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_42.symm)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_22_5.symm | inr hi => subst hi; exact hst_g8_2_22_42.symm)
    (by decide +kernel)

private theorem hst_g8_2_23_5 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_41
private theorem hst_g8_2_23_42 : statsWU 332 95 45 = (669783, 126630433, 41333645, 28621714165) := groupStats_332_95_45
private def ivs_g8_2_23 : List AQInterval := [⟨42, 330, 4, 2997480, 4468322, 11221708432, 9566502593, 0⟩, ⟨5, 247, 2, 4468323, 6950000, 0, 0, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373182, 55928551, 19371680, 9966701111)
  | 42 => (669783, 126630433, 41333645, 28621714165)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_23 : checkProfileCanon true 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_42.symm)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_23_5.symm | inr hi => subst hi; exact hst_g8_2_23_42.symm)
    (by decide +kernel)

private theorem hst_g8_2_24_5 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_41
private theorem hst_g8_2_24_81 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_41
private def ivs_g8_2_24 : List AQInterval := [⟨81, 251, 3, 3128551, 4802972, 12165829747, 11477626214, 0⟩, ⟨5, 248, 2, 4802973, 6950000, 0, 0, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 5) || ((i == 81))
private def pSt_g8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371501, 55489810, 19282300, 9852189710)
  | 81 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_24 : checkProfileCanon true 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_81.symm)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_24_5.symm | inr hi => subst hi; exact hst_g8_2_24_81.symm)
    (by decide +kernel)

private theorem hst_g8_2_25_5 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_41
private theorem hst_g8_2_25_19 : statsWU 242 76 36 = (310985, 43345241, 15300462, 7169926045) := groupStats_242_76_36
private def ivs_g8_2_25 : List AQInterval := [⟨19, 252, 3, 3259622, 4808437, 0, 0, 0⟩, ⟨5, 248, 2, 4808438, 6950000, 0, 0, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55052750, 19192920, 9738554110)
  | 19 => (310985, 43345241, 15300462, 7169926045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_25 : checkProfileCanon true 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_19.symm)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_25_5.symm | inr hi => subst hi; exact hst_g8_2_25_19.symm)
    (by decide +kernel)

private theorem hst_g8_2_26_5 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_41
private def ivs_g8_2_26 : List AQInterval := [⟨5, 266, 3, 3390693, 4542033, 5971387458, 5241685233, 0⟩, ⟨5, 249, 2, 4542034, 6950000, 16030281576, 15580852645, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 5)
private def pSt_g8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_26 : checkProfileCanon true 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_5.symm)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_26_5.symm)
    (by decide +kernel)

private theorem hst_g8_2_27_5 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_41
private def ivs_g8_2_27 : List AQInterval := [⟨5, 269, 3, 3521764, 4586711, 0, 0, 0⟩, ⟨5, 250, 2, 4586712, 6950000, 22840614373, 22385490361, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 5)
private def pSt_g8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_27 : checkProfileCanon true 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_5.symm)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_27_5.symm)
    (by decide +kernel)

private theorem hst_g8_2_28_5 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_41
private theorem hst_g8_2_28_54 : statsWU 246 83 41 = (371133, 53078641, 19930715, 8952889519) := groupStats_246_83_41
private def ivs_g8_2_28 : List AQInterval := [⟨54, 267, 3, 3652835, 4869546, 0, 0, 0⟩, ⟨5, 250, 2, 4869547, 6950000, 0, 0, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364777, 53751656, 18924780, 9402868496)
  | 54 => (371133, 53078641, 19930715, 8952889519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_28 : checkProfileCanon true 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_54.symm)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_28_5.symm | inr hi => subst hi; exact hst_g8_2_28_54.symm)
    (by decide +kernel)

private theorem hst_g8_2_29_51 : statsWU 271 85 41 = (433755, 67692870, 23897853, 12536349210) := groupStats_271_85_41
private def ivs_g8_2_29 : List AQInterval := [⟨51, 283, 3, 3783906, 4880347, 23524884944, 22358028053, 0⟩, ⟨51, 262, 2, 4880348, 6950000, 32583993613, 32040747612, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433755, 67692870, 23897853, 12536349210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_29 : checkProfileCanon true 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_29_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_30_51 : statsWU 270 85 41 = (431865, 67180680, 23791124, 12397545720) := groupStats_270_85_41
private def ivs_g8_2_30 : List AQInterval := [⟨51, 286, 3, 3914977, 5062045, 4689479277, 3832665441, 0⟩, ⟨51, 261, 2, 5062046, 6950000, 0, 0, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431865, 67180680, 23791124, 12397545720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_30 : checkProfileCanon true 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_30_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_31_51 : statsWU 269 85 41 = (429975, 66670380, 23684395, 12259764720) := groupStats_269_85_41
private def ivs_g8_2_31 : List AQInterval := [⟨51, 290, 3, 4046048, 5153809, 2647433961, 1744084134, 0⟩, ⟨51, 262, 2, 5153810, 6950000, 0, 0, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 51)
private def pSt_g8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429975, 66670380, 23684395, 12259764720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_31 : checkProfileCanon true 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_51.symm)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_31_51.symm)
    (by decide +kernel)

private theorem hst_g8_2_32_55 : statsWU 178 63 29 = (154875, 16130275, 6275475, 1974395675) := groupStats_178_63_29
private def ivs_g8_2_32 : List AQInterval := [⟨55, 202, 2, 4177119, 5123063, 2095337121, 1877689274, 0⟩, ⟨55, 209, 2, 5123064, 5487708, 0, 0, 0⟩, ⟨55, 170, 1, 5487709, 6950000, 40209047855, 40087282969, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 55)
private def pSt_g8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (154875, 16130275, 6275475, 1974395675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_32 : checkProfileCanon true 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_55.symm)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_32_55.symm)
    (by decide +kernel)

private theorem hst_g8_2_33_36 : statsWU 272 92 45 = (501216, 79286888, 29839579, 14786475704) := groupStats_272_92_45
private def ivs_g8_2_33 : List AQInterval := [⟨36, 302, 3, 4308190, 5749538, 0, 0, 0⟩, ⟨36, 265, 2, 5749539, 6950000, 0, 0, 0⟩]
private def mask_g8_2_33 (i : Nat) : Bool := (i == 36)
private def pSt_g8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501216, 79286888, 29839579, 14786475704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_33 : checkProfileCanon true 33 8 2 ivs_g8_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_33) (mask := mask_g8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_33_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_34_36 : statsWU 271 92 45 = (499008, 78686312, 29704546, 14623119032) := groupStats_271_92_45
private def ivs_g8_2_34 : List AQInterval := [⟨36, 306, 3, 4439261, 5800062, 0, 0, 0⟩, ⟨36, 266, 2, 5800063, 6950000, 0, 0, 0⟩]
private def mask_g8_2_34 (i : Nat) : Bool := (i == 36)
private def pSt_g8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499008, 78686312, 29704546, 14623119032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_34 : checkProfileCanon true 34 8 2 ivs_g8_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_34) (mask := mask_g8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_34_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_35_36 : statsWU 270 92 45 = (496800, 78087944, 29569513, 14460961304) := groupStats_270_92_45
private def ivs_g8_2_35 : List AQInterval := [⟨36, 304, 3, 4570332, 5538737, 0, 0, 0⟩, ⟨36, 266, 2, 5538738, 6950000, 0, 0, 0⟩]
private def mask_g8_2_35 (i : Nat) : Bool := (i == 36)
private def pSt_g8_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (496800, 78087944, 29569513, 14460961304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_35 : checkProfileCanon true 35 8 2 ivs_g8_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_35) (mask := mask_g8_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_36.symm)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_35_36.symm)
    (by decide +kernel)

private theorem hst_g8_2_36_13 : statsWU 181 72 34 = (199290, 21466900, 9207800, 2688999950) := groupStats_181_72_34
private def ivs_g8_2_36 : List AQInterval := [⟨13, 210, 2, 4701403, 6950000, 0, 0, 0⟩]
private def mask_g8_2_36 (i : Nat) : Bool := (i == 13)
private def pSt_g8_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (199290, 21466900, 9207800, 2688999950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_36 : checkProfileCanon true 36 8 2 ivs_g8_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_36) (mask := mask_g8_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_36_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_37_13 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) := groupStats_180_72_34
private def ivs_g8_2_37 : List AQInterval := [⟨13, 213, 2, 4832474, 6950000, 0, 0, 0⟩]
private def mask_g8_2_37 (i : Nat) : Bool := (i == 13)
private def pSt_g8_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (197925, 21219835, 9142595, 2644281185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_37 : checkProfileCanon true 37 8 2 ivs_g8_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_37) (mask := mask_g8_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_37_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_38_5 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_41
private theorem hst_g8_2_38_13 : statsWU 179 72 34 = (196560, 20974135, 9077390, 2600055185) := groupStats_179_72_34
private def ivs_g8_2_38 : List AQInterval := [⟨13, 216, 2, 4963545, 6023653, 0, 0, 0⟩, ⟨5, 255, 2, 6023654, 6950000, 0, 0, 0⟩]
private def mask_g8_2_38 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347967, 49523941, 18030980, 8339459491)
  | 13 => (196560, 20974135, 9077390, 2600055185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_38 : checkProfileCanon true 38 8 2 ivs_g8_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_38) (mask := mask_g8_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_38_5.symm | inr hi => subst hi; exact hst_g8_2_38_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_39_20 : statsWU 184 75 36 = (218300, 23993760, 10505410, 3059797140) := groupStats_184_75_36
private def ivs_g8_2_39 : List AQInterval := [⟨20, 217, 2, 5094616, 6950000, 0, 0, 0⟩]
private def mask_g8_2_39 (i : Nat) : Bool := (i == 20)
private def pSt_g8_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (218300, 23993760, 10505410, 3059797140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_39 : checkProfileCanon true 39 8 2 ivs_g8_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_39) (mask := mask_g8_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_20.symm)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_39_20.symm)
    (by decide +kernel)

private theorem hst_g8_2_40_5 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) := groupStats_244_80_41
private theorem hst_g8_2_40_58 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) := groupStats_234_83_40
private def ivs_g8_2_40 : List AQInterval := [⟨58, 256, 2, 5225687, 6422982, 65388449183, 64191307879, 0⟩, ⟨5, 257, 2, 6422983, 6950000, 0, 0, 0⟩]
private def mask_g8_2_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344605, 48698570, 17852220, 8136830070)
  | 58 => (349074, 47813216, 18703216, 7690566554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_40 : checkProfileCanon true 40 8 2 ivs_g8_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_40) (mask := mask_g8_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_40_5.symm | inr hi => subst hi; exact hst_g8_2_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_41_5 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) := groupStats_243_80_41
private theorem hst_g8_2_41_58 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) := groupStats_233_83_40
private def ivs_g8_2_41 : List AQInterval := [⟨58, 261, 2, 5356758, 6782060, 62169310555, 61251402607, 0⟩, ⟨5, 261, 2, 6782061, 6950000, 0, 0, 0⟩]
private def mask_g8_2_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342924, 48288406, 17762840, 8036750054)
  | 58 => (347270, 47391080, 18603750, 7591786730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_41 : checkProfileCanon true 41 8 2 ivs_g8_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_41) (mask := mask_g8_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_5.symm | inr hi => subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_41_5.symm | inr hi => subst hi; exact hst_g8_2_41_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_42_58 : statsWU 232 83 40 = (345466, 46970748, 18504284, 7493849374) := groupStats_232_83_40
private def ivs_g8_2_42 : List AQInterval := [⟨58, 261, 2, 5487829, 6950000, 25483035074, 24940503758, 0⟩]
private def mask_g8_2_42 (i : Nat) : Bool := (i == 58)
private def pSt_g8_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (345466, 46970748, 18504284, 7493849374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_42 : checkProfileCanon true 42 8 2 ivs_g8_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_42) (mask := mask_g8_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_42_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_43_58 : statsWU 231 83 40 = (343662, 46552220, 18404818, 7396750878) := groupStats_231_83_40
private def ivs_g8_2_43 : List AQInterval := [⟨58, 260, 2, 5618900, 6950000, 0, 0, 0⟩]
private def mask_g8_2_43 (i : Nat) : Bool := (i == 58)
private def pSt_g8_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (343662, 46552220, 18404818, 7396750878)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_43 : checkProfileCanon true 43 8 2 ivs_g8_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_43) (mask := mask_g8_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_58.symm)
    (by intro i hi; unfold mask_g8_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_43_58.symm)
    (by decide +kernel)

private theorem hst_g8_2_44_0 : statsWU 147 63 30 = (122791, 10866213, 4946174, 1111209539) := groupStats_147_63_30
private def ivs_g8_2_44 : List AQInterval := [⟨0, 163, 1, 5749971, 6950000, 34398106697, 34230579087, 0⟩]
private def mask_g8_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122791, 10866213, 4946174, 1111209539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_44 : checkProfileCanon true 44 8 2 ivs_g8_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_44) (mask := mask_g8_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_45_0 : statsWU 146 63 30 = (121737, 10711275, 4902123, 1088433653) := groupStats_146_63_30
private def ivs_g8_2_45 : List AQInterval := [⟨0, 160, 1, 5881042, 6950000, 24016550665, 24023030275, 0⟩]
private def mask_g8_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121737, 10711275, 4902123, 1088433653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_45 : checkProfileCanon true 45 8 2 ivs_g8_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_45) (mask := mask_g8_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_46_0 : statsWU 145 63 30 = (120683, 10557391, 4858072, 1065966589) := groupStats_145_63_30
private def ivs_g8_2_46 : List AQInterval := [⟨0, 159, 1, 6012113, 6950000, 15185725087, 15262085632, 0⟩]
private def mask_g8_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120683, 10557391, 4858072, 1065966589)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_46 : checkProfileCanon true 46 8 2 ivs_g8_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_46) (mask := mask_g8_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_47_0 : statsWU 144 63 30 = (119629, 10404561, 4814021, 1043806239) := groupStats_144_63_30
private def ivs_g8_2_47 : List AQInterval := [⟨0, 159, 1, 6143184, 6950000, 5680930039, 5675033985, 0⟩]
private def mask_g8_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119629, 10404561, 4814021, 1043806239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_47 : checkProfileCanon true 47 8 2 ivs_g8_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_47) (mask := mask_g8_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_48_0 : statsWU 143 63 30 = (118575, 10252785, 4769970, 1021950495) := groupStats_143_63_30
private def ivs_g8_2_48 : List AQInterval := [⟨0, 158, 1, 6274255, 6950000, 5522700716, 5610609865, 0⟩]
private def mask_g8_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118575, 10252785, 4769970, 1021950495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_48 : checkProfileCanon true 48 8 2 ivs_g8_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_48) (mask := mask_g8_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_49_0 : statsWU 142 63 30 = (117521, 10102063, 4725919, 1000397249) := groupStats_142_63_30
private def ivs_g8_2_49 : List AQInterval := [⟨0, 158, 1, 6405326, 6950000, 0, 0, 0⟩]
private def mask_g8_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117521, 10102063, 4725919, 1000397249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_49 : checkProfileCanon true 49 8 2 ivs_g8_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_49) (mask := mask_g8_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_50_0 : statsWU 141 63 30 = (116467, 9952395, 4681868, 979144393) := groupStats_141_63_30
private def ivs_g8_2_50 : List AQInterval := [⟨0, 158, 1, 6536397, 6950000, 0, 0, 0⟩]
private def mask_g8_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116467, 9952395, 4681868, 979144393)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_50 : checkProfileCanon true 50 8 2 ivs_g8_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_50) (mask := mask_g8_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g8_2_6, hpr_g8_2_6⟩
  | 7 => exact ⟨ivs_g8_2_7, hpr_g8_2_7⟩
  | 8 => exact ⟨ivs_g8_2_8, hpr_g8_2_8⟩
  | 9 => exact ⟨ivs_g8_2_9, hpr_g8_2_9⟩
  | 10 => exact ⟨ivs_g8_2_10, hpr_g8_2_10⟩
  | 11 => exact ⟨ivs_g8_2_11, hpr_g8_2_11⟩
  | 12 => exact ⟨ivs_g8_2_12, hpr_g8_2_12⟩
  | 13 => exact ⟨ivs_g8_2_13, hpr_g8_2_13⟩
  | 14 => exact ⟨ivs_g8_2_14, hpr_g8_2_14⟩
  | 15 => exact ⟨ivs_g8_2_15, hpr_g8_2_15⟩
  | 16 => exact ⟨ivs_g8_2_16, hpr_g8_2_16⟩
  | 17 => exact ⟨ivs_g8_2_17, hpr_g8_2_17⟩
  | 18 => exact ⟨ivs_g8_2_18, hpr_g8_2_18⟩
  | 19 => exact ⟨ivs_g8_2_19, hpr_g8_2_19⟩
  | 20 => exact ⟨ivs_g8_2_20, hpr_g8_2_20⟩
  | 21 => exact ⟨ivs_g8_2_21, hpr_g8_2_21⟩
  | 22 => exact ⟨ivs_g8_2_22, hpr_g8_2_22⟩
  | 23 => exact ⟨ivs_g8_2_23, hpr_g8_2_23⟩
  | 24 => exact ⟨ivs_g8_2_24, hpr_g8_2_24⟩
  | 25 => exact ⟨ivs_g8_2_25, hpr_g8_2_25⟩
  | 26 => exact ⟨ivs_g8_2_26, hpr_g8_2_26⟩
  | 27 => exact ⟨ivs_g8_2_27, hpr_g8_2_27⟩
  | 28 => exact ⟨ivs_g8_2_28, hpr_g8_2_28⟩
  | 29 => exact ⟨ivs_g8_2_29, hpr_g8_2_29⟩
  | 30 => exact ⟨ivs_g8_2_30, hpr_g8_2_30⟩
  | 31 => exact ⟨ivs_g8_2_31, hpr_g8_2_31⟩
  | 32 => exact ⟨ivs_g8_2_32, hpr_g8_2_32⟩
  | 33 => exact ⟨ivs_g8_2_33, hpr_g8_2_33⟩
  | 34 => exact ⟨ivs_g8_2_34, hpr_g8_2_34⟩
  | 35 => exact ⟨ivs_g8_2_35, hpr_g8_2_35⟩
  | 36 => exact ⟨ivs_g8_2_36, hpr_g8_2_36⟩
  | 37 => exact ⟨ivs_g8_2_37, hpr_g8_2_37⟩
  | 38 => exact ⟨ivs_g8_2_38, hpr_g8_2_38⟩
  | 39 => exact ⟨ivs_g8_2_39, hpr_g8_2_39⟩
  | 40 => exact ⟨ivs_g8_2_40, hpr_g8_2_40⟩
  | 41 => exact ⟨ivs_g8_2_41, hpr_g8_2_41⟩
  | 42 => exact ⟨ivs_g8_2_42, hpr_g8_2_42⟩
  | 43 => exact ⟨ivs_g8_2_43, hpr_g8_2_43⟩
  | 44 => exact ⟨ivs_g8_2_44, hpr_g8_2_44⟩
  | 45 => exact ⟨ivs_g8_2_45, hpr_g8_2_45⟩
  | 46 => exact ⟨ivs_g8_2_46, hpr_g8_2_46⟩
  | 47 => exact ⟨ivs_g8_2_47, hpr_g8_2_47⟩
  | 48 => exact ⟨ivs_g8_2_48, hpr_g8_2_48⟩
  | 49 => exact ⟨ivs_g8_2_49, hpr_g8_2_49⟩
  | 50 => exact ⟨ivs_g8_2_50, hpr_g8_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
