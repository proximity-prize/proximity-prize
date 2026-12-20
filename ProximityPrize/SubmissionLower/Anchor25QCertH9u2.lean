import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g9_2_0 := baseRank_62_30
private abbrev pT_g9_2_0 := tailRank_62_30
private theorem hpT_g9_2_0 : buildWUTables 62 30 = (pB_g9_2_0, pT_g9_2_0) := rank_eq_62_30
private abbrev pB_g9_2_5 := baseRank_79_41
private abbrev pT_g9_2_5 := tailRank_79_41
private theorem hpT_g9_2_5 : buildWUTables 79 41 = (pB_g9_2_5, pT_g9_2_5) := rank_eq_79_41
private abbrev pB_g9_2_13 := baseRank_71_34
private abbrev pT_g9_2_13 := tailRank_71_34
private theorem hpT_g9_2_13 : buildWUTables 71 34 = (pB_g9_2_13, pT_g9_2_13) := rank_eq_71_34
private abbrev pB_g9_2_14 := baseRank_70_34
private abbrev pT_g9_2_14 := tailRank_70_34
private theorem hpT_g9_2_14 : buildWUTables 70 34 = (pB_g9_2_14, pT_g9_2_14) := rank_eq_70_34
private abbrev pB_g9_2_20 := baseRank_74_36
private abbrev pT_g9_2_20 := tailRank_74_36
private theorem hpT_g9_2_20 : buildWUTables 74 36 = (pB_g9_2_20, pT_g9_2_20) := rank_eq_74_36
private abbrev pB_g9_2_36 := baseRank_91_45
private abbrev pT_g9_2_36 := tailRank_91_45
private theorem hpT_g9_2_36 : buildWUTables 91 45 = (pB_g9_2_36, pT_g9_2_36) := rank_eq_91_45
private abbrev pB_g9_2_51 := baseRank_84_41
private abbrev pT_g9_2_51 := tailRank_84_41
private theorem hpT_g9_2_51 : buildWUTables 84 41 = (pB_g9_2_51, pT_g9_2_51) := rank_eq_84_41
private abbrev pB_g9_2_58 := baseRank_82_40
private abbrev pT_g9_2_58 := tailRank_82_40
private theorem hpT_g9_2_58 : buildWUTables 82 40 = (pB_g9_2_58, pT_g9_2_58) := rank_eq_82_40
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_2_0, pT_g9_2_0)
  | 5 => (pB_g9_2_5, pT_g9_2_5)
  | 13 => (pB_g9_2_13, pT_g9_2_13)
  | 14 => (pB_g9_2_14, pT_g9_2_14)
  | 20 => (pB_g9_2_20, pT_g9_2_20)
  | 36 => (pB_g9_2_36, pT_g9_2_36)
  | 51 => (pB_g9_2_51, pT_g9_2_51)
  | 58 => (pB_g9_2_58, pT_g9_2_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_51 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) := groupStats_293_84_41
private def ivs_g9_2_7 : List AQInterval := [⟨51, 249, 4, 896914, 2098679, 81049886670, 78841112394, 0⟩, ⟨51, 253, 3, 2098680, 3789395, 87431683496, 86373680846, 0⟩, ⟨51, 244, 2, 3789396, 6950000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (465696, 77719334, 25426576, 15506473906)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon true 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_7_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_51 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) := groupStats_292_84_41
private def ivs_g9_2_8 : List AQInterval := [⟨51, 253, 4, 1027985, 2305845, 54001447025, 52301153060, 0⟩, ⟨51, 235, 2, 2305846, 4448342, 263790973390, 263096930617, 0⟩, ⟨51, 246, 2, 4448343, 6950000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (463848, 77177870, 25323417, 15347824954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon true 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_51 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) := groupStats_291_84_41
private def ivs_g9_2_9 : List AQInterval := [⟨51, 257, 4, 1159056, 2470427, 33881931612, 32517383450, 0⟩, ⟨51, 238, 2, 2470428, 4703125, 254556944300, 253856412580, 0⟩, ⟨51, 249, 2, 4703126, 6950000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (462000, 76638254, 25220258, 15190257082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon true 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_51 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) := groupStats_290_84_41
private def ivs_g9_2_10 : List AQInterval := [⟨51, 261, 4, 1290127, 2603240, 18433494897, 17108074685, 0⟩, ⟨51, 239, 2, 2603241, 4801080, 238049140002, 237371567775, 0⟩, ⟨51, 250, 2, 4801081, 6950000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (460152, 76100486, 25117099, 15033766594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon true 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_51 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private def ivs_g9_2_11 : List AQInterval := [⟨51, 265, 4, 1421198, 2710822, 5035127888, 3914015243, 0⟩, ⟨51, 240, 2, 2710823, 4773886, 243497176060, 242535286341, 0⟩, ⟨51, 250, 2, 4773887, 6950000, 0, 0, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon true 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_11_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_14 : statsWU 262 70 34 = (295260, 43706250, 13445880, 7780538710) := groupStats_262_70_34
private def ivs_g9_2_12 : List AQInterval := [⟨14, 231, 3, 1552269, 3545278, 52906947577, 51944788010, 0⟩, ⟨14, 225, 2, 3545279, 6950000, 0, 0, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (295260, 43706250, 13445880, 7780538710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon true 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_12_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_14 : statsWU 261 70 34 = (293965, 43366960, 13385680, 7691644730) := groupStats_261_70_34
private def ivs_g9_2_13 : List AQInterval := [⟨14, 235, 3, 1683340, 3752579, 41825092707, 40991622408, 0⟩, ⟨14, 226, 2, 3752580, 6950000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (293965, 43366960, 13385680, 7691644730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon true 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_13_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_14 : statsWU 260 70 34 = (292670, 43028965, 13325480, 7603428035) := groupStats_260_70_34
private def ivs_g9_2_14 : List AQInterval := [⟨14, 237, 3, 1814411, 3915863, 26521995324, 25860482991, 0⟩, ⟨14, 226, 2, 3915864, 6950000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292670, 43028965, 13325480, 7603428035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon true 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_14_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_14 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) := groupStats_259_70_34
private def ivs_g9_2_15 : List AQInterval := [⟨14, 240, 3, 1945482, 4046092, 17413743924, 16545212977, 0⟩, ⟨14, 227, 2, 4046093, 6950000, 0, 0, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291375, 42692265, 13265280, 7515886035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon true 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_15_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_14 : statsWU 258 70 34 = (290080, 42356860, 13205080, 7429016140) := groupStats_258_70_34
private def ivs_g9_2_16 : List AQInterval := [⟨14, 241, 3, 2076553, 4155155, 2396566460, 1836632415, 0⟩, ⟨14, 228, 2, 4155156, 6950000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290080, 42356860, 13205080, 7429016140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon true 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_14 : statsWU 257 70 34 = (288785, 42022750, 13144880, 7342815760) := groupStats_257_70_34
private def ivs_g9_2_17 : List AQInterval := [⟨14, 245, 3, 2207624, 4211046, 1219839167, 664740645, 0⟩, ⟨14, 229, 2, 4211047, 6950000, 0, 0, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288785, 42022750, 13144880, 7342815760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon true 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_17_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_14 : statsWU 256 70 34 = (287490, 41689935, 13084680, 7257282305) := groupStats_256_70_34
private def ivs_g9_2_18 : List AQInterval := [⟨14, 246, 3, 2338695, 4023926, 0, 0, 0⟩, ⟨14, 229, 2, 4023927, 6950000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 14)
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287490, 41689935, 13084680, 7257282305)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon true 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_18_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_5 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private def ivs_g9_2_19 : List AQInterval := [⟨5, 254, 3, 2469766, 3789903, 38045701264, 37118357873, 0⟩, ⟨5, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨5, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon true 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_19_5.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_5 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private def ivs_g9_2_20 : List AQInterval := [⟨5, 257, 3, 2600837, 3964107, 22367421649, 21482370197, 0⟩, ⟨5, 248, 2, 3964108, 6584266, 67594315481, 67019349449, 0⟩, ⟨5, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon true 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_20_5.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_5 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private def ivs_g9_2_21 : List AQInterval := [⟨5, 259, 3, 2731908, 4103007, 5354991910, 4628573843, 0⟩, ⟨5, 250, 2, 4103008, 6764991, 56066138187, 55498177455, 0⟩, ⟨5, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon true 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_21_5.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_5 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_41
private def ivs_g9_2_22 : List AQInterval := [⟨5, 262, 3, 2862979, 4143038, 0, 0, 0⟩, ⟨5, 250, 2, 4143039, 6738654, 53681996409, 53109937442, 0⟩, ⟨5, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon true 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_22_5.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_5 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_41
private theorem hst_g9_2_23_36 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) := groupStats_282_91_45
private def ivs_g9_2_23 : List AQInterval := [⟨5, 260, 3, 2994050, 3423568, 0, 0, 0⟩, ⟨36, 281, 3, 3423569, 4851009, 25105713481, 23747805717, 0⟩, ⟨5, 250, 2, 4851010, 6950000, 0, 0, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364900, 54602160, 18709120, 9725535380)
  | 36 => (513475, 83692101, 30286377, 16146859165)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon true 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_23_5.symm | inr hi => subst hi; exact hst_g9_2_23_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_51 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g9_2_24 : List AQInterval := [⟨51, 275, 3, 3125121, 4329811, 35408772015, 33546397693, 0⟩, ⟨51, 261, 2, 4329812, 6611132, 98821829423, 97943049427, 0⟩, ⟨51, 270, 2, 6611133, 6950000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon true 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_51 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private def ivs_g9_2_25 : List AQInterval := [⟨51, 278, 3, 3256192, 4513206, 16749729608, 15549212302, 0⟩, ⟨51, 265, 2, 4513207, 6932205, 91817486207, 90975118514, 0⟩, ⟨51, 274, 2, 6932206, 6950000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon true 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_51 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private def ivs_g9_2_26 : List AQInterval := [⟨51, 281, 3, 3387263, 4649539, 3379442605, 2516940837, 0⟩, ⟨51, 262, 2, 4649540, 6950000, 20661327913, 20131870870, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon true 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_51 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) := groupStats_273_84_41
private def ivs_g9_2_27 : List AQInterval := [⟨51, 285, 3, 3518334, 4683676, 884724257, 29119288, 0⟩, ⟨51, 263, 2, 4683677, 6950000, 31123011068, 30546700763, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 51)
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428736, 67241174, 23363396, 12534686626)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon true 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_27_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_36 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_45
private def ivs_g9_2_28 : List AQInterval := [⟨36, 290, 3, 3649405, 5033843, 15693346328, 14540763548, 0⟩, ⟨36, 265, 2, 5033844, 6950000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 36)
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502665, 80665301, 29632372, 15299333545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon true 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_28_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_36 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_45
private def ivs_g9_2_29 : List AQInterval := [⟨36, 293, 3, 3780476, 5167699, 0, 0, 0⟩, ⟨36, 265, 2, 5167700, 6950000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 36)
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon true 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_36 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_45
private def ivs_g9_2_30 : List AQInterval := [⟨36, 297, 3, 3911547, 5197140, 0, 0, 0⟩, ⟨36, 266, 2, 5197141, 6950000, 0, 0, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 36)
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon true 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_5 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_41
private theorem hst_g9_2_31_36 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_45
private def ivs_g9_2_31 : List AQInterval := [⟨36, 293, 3, 4042618, 4590470, 0, 0, 0⟩, ⟨5, 253, 2, 4590471, 6576623, 50704148521, 50062618287, 0⟩, ⟨5, 259, 2, 6576624, 6950000, 0, 0, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 36 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon true 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_31_5.symm | inr hi => subst hi; exact hst_g9_2_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_5 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_41
private theorem hst_g9_2_32_13 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) := groupStats_185_71_34
private theorem hst_g9_2_32_36 : statsWU 273 91 45 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_45
private def ivs_g9_2_32 : List AQInterval := [⟨36, 296, 3, 4173689, 4360303, 0, 0, 0⟩, ⟨13, 210, 2, 4360304, 6884069, 0, 0, 0⟩, ⟨5, 262, 2, 6884070, 6950000, 0, 0, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (200165, 21920395, 9138500, 2800471275)
  | 36 => (494017, 78282777, 29109168, 14642937373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon true 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_32_13.symm | inr hi => subst hi; exact hst_g9_2_32_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_33_5 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_41
private theorem hst_g9_2_33_13 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) := groupStats_184_71_34
private def ivs_g9_2_33 : List AQInterval := [⟨13, 211, 2, 4304760, 6776640, 0, 0, 0⟩, ⟨5, 261, 2, 6776641, 6950000, 0, 0, 0⟩]
private def mask_g9_2_33 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 13 => (198835, 21674345, 9075815, 2754952025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_33 : checkProfileCanon true 33 9 2 ivs_g9_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_33) (mask := mask_g9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_33_5.symm | inr hi => subst hi; exact hst_g9_2_33_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_34_5 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_41
private theorem hst_g9_2_34_13 : statsWU 183 71 34 = (197505, 21429625, 9013130, 2709923545) := groupStats_183_71_34
private def ivs_g9_2_34 : List AQInterval := [⟨13, 212, 2, 4435831, 6450583, 0, 0, 0⟩, ⟨5, 258, 2, 6450584, 6950000, 0, 0, 0⟩]
private def mask_g9_2_34 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346860, 49983920, 17762020, 8543085540)
  | 13 => (197505, 21429625, 9013130, 2709923545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_34 : checkProfileCanon true 34 9 2 ivs_g9_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_34) (mask := mask_g9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_34_5.symm | inr hi => subst hi; exact hst_g9_2_34_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_35_20 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) := groupStats_188_74_36
private def ivs_g9_2_35 : List AQInterval := [⟨20, 218, 2, 4566902, 6950000, 0, 0, 0⟩]
private def mask_g9_2_35 (i : Nat) : Bool := (i == 20)
private def pSt_g9_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (219336, 24501659, 10433926, 3185572091)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_35 : checkProfileCanon true 35 9 2 ivs_g9_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_35) (mask := mask_g9_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_36_5 : statsWU 248 79 41 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_41
private theorem hst_g9_2_36_20 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) := groupStats_187_74_36
private def ivs_g9_2_36 : List AQInterval := [⟨20, 218, 2, 4697973, 6294696, 0, 0, 0⟩, ⟨5, 257, 2, 6294697, 6950000, 0, 0, 0⟩]
private def mask_g9_2_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (217893, 24230375, 10362997, 3134570699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_36 : checkProfileCanon true 36 9 2 ivs_g9_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_36) (mask := mask_g9_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_36_5.symm | inr hi => subst hi; exact hst_g9_2_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_37_5 : statsWU 247 79 41 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_41
private theorem hst_g9_2_37_20 : statsWU 186 74 36 = (216450, 23960534, 10292068, 3084110432) := groupStats_186_74_36
private def ivs_g9_2_37 : List AQInterval := [⟨20, 220, 2, 4829044, 5128413, 0, 0, 0⟩, ⟨5, 259, 2, 5128414, 6950000, 10932643634, 10424452995, 0⟩]
private def mask_g9_2_37 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (216450, 23960534, 10292068, 3084110432)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_37 : checkProfileCanon true 37 9 2 ivs_g9_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_37) (mask := mask_g9_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_37_5.symm | inr hi => subst hi; exact hst_g9_2_37_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_38_5 : statsWU 246 79 41 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_41
private theorem hst_g9_2_38_20 : statsWU 185 74 36 = (215007, 23692136, 10221139, 3034188404) := groupStats_185_74_36
private theorem hst_g9_2_38_58 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) := groupStats_236_82_40
private def ivs_g9_2_38 : List AQInterval := [⟨20, 222, 2, 4960115, 5041502, 0, 0, 0⟩, ⟨58, 256, 2, 5041503, 6300109, 51932595251, 50905834510, 0⟩, ⟨5, 259, 2, 6300110, 6950000, 0, 0, 0⟩]
private def mask_g9_2_38 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 20 => (215007, 23692136, 10221139, 3034188404)
  | 58 => (345548, 47599237, 18310026, 7713581617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_38 : checkProfileCanon true 38 9 2 ivs_g9_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_38) (mask := mask_g9_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_38_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_38_20.symm | inr hi => subst hi; exact hst_g9_2_38_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_39_5 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_41
private theorem hst_g9_2_39_58 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) := groupStats_235_82_40
private def ivs_g9_2_39 : List AQInterval := [⟨58, 257, 2, 5091186, 6382337, 44602300436, 43607467943, 0⟩, ⟨5, 260, 2, 6382338, 6950000, 0, 0, 0⟩]
private def mask_g9_2_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (343785, 47183169, 18213963, 7615389569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_39 : checkProfileCanon true 39 9 2 ivs_g9_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_39) (mask := mask_g9_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_39_5.symm | inr hi => subst hi; exact hst_g9_2_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_40_5 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_41
private theorem hst_g9_2_40_58 : statsWU 234 82 40 = (342022, 46768864, 18117900, 7518027894) := groupStats_234_82_40
private def ivs_g9_2_40 : List AQInterval := [⟨58, 261, 2, 5222257, 6685756, 36198305576, 35457042446, 0⟩, ⟨5, 261, 2, 6685757, 6950000, 0, 0, 0⟩]
private def mask_g9_2_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (342022, 46768864, 18117900, 7518027894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_40 : checkProfileCanon true 40 9 2 ivs_g9_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_40) (mask := mask_g9_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_40_5.symm | inr hi => subst hi; exact hst_g9_2_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_41_5 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_41
private theorem hst_g9_2_41_58 : statsWU 233 82 40 = (340259, 46356322, 18021837, 7421493066) := groupStats_233_82_40
private def ivs_g9_2_41 : List AQInterval := [⟨58, 264, 2, 5353328, 6905647, 27353483281, 26571930527, 0⟩, ⟨5, 263, 2, 6905648, 6950000, 0, 0, 0⟩]
private def mask_g9_2_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | 58 => (340259, 46356322, 18021837, 7421493066)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_41 : checkProfileCanon true 41 9 2 ivs_g9_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_41) (mask := mask_g9_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_41_5.symm | inr hi => subst hi; exact hst_g9_2_41_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_42_5 : statsWU 242 79 41 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_41
private def ivs_g9_2_42 : List AQInterval := [⟨5, 263, 2, 5484399, 6950000, 8371238900, 7924101262, 0⟩]
private def mask_g9_2_42 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_42 : checkProfileCanon true 42 9 2 ivs_g9_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_42) (mask := mask_g9_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_42_5.symm)
    (by decide +kernel)

private theorem hst_g9_2_43_5 : statsWU 241 79 41 = (332100, 46352960, 16987120, 7649770980) := groupStats_241_79_41
private def ivs_g9_2_43 : List AQInterval := [⟨5, 263, 2, 5615470, 6950000, 0, 0, 0⟩]
private def mask_g9_2_43 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332100, 46352960, 16987120, 7649770980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_43 : checkProfileCanon true 43 9 2 ivs_g9_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_43) (mask := mask_g9_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_43_5.symm)
    (by decide +kernel)

private theorem hst_g9_2_44_36 : statsWU 261 91 45 = (468073, 71342757, 27539556, 12786172857) := groupStats_261_91_45
private def ivs_g9_2_44 : List AQInterval := [⟨36, 276, 2, 5746541, 6950000, 64741768199, 63626228038, 0⟩]
private def mask_g9_2_44 (i : Nat) : Bool := (i == 36)
private def pSt_g9_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (468073, 71342757, 27539556, 12786172857)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_44 : checkProfileCanon true 44 9 2 ivs_g9_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_44) (mask := mask_g9_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_44_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_45_0 : statsWU 146 62 30 = (118668, 10414822, 4708776, 1057168882) := groupStats_146_62_30
private def ivs_g9_2_45 : List AQInterval := [⟨0, 165, 1, 5877612, 6950000, 23875878819, 23761890236, 0⟩]
private def mask_g9_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118668, 10414822, 4708776, 1057168882)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_45 : checkProfileCanon true 45 9 2 ivs_g9_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_45) (mask := mask_g9_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_46_0 : statsWU 145 62 30 = (117645, 10265464, 4666678, 1035362614) := groupStats_145_62_30
private def ivs_g9_2_46 : List AQInterval := [⟨0, 163, 1, 6008683, 6950000, 18657244783, 18586915172, 0⟩]
private def mask_g9_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117645, 10265464, 4666678, 1035362614)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_46 : checkProfileCanon true 46 9 2 ivs_g9_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_46) (mask := mask_g9_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_47_0 : statsWU 144 62 30 = (116622, 10117129, 4624580, 1013854039) := groupStats_144_62_30
private def ivs_g9_2_47 : List AQInterval := [⟨0, 163, 1, 6139754, 6950000, 6237084225, 6191783040, 0⟩]
private def mask_g9_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116622, 10117129, 4624580, 1013854039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_47 : checkProfileCanon true 47 9 2 ivs_g9_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_47) (mask := mask_g9_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_48_0 : statsWU 143 62 30 = (115599, 9969817, 4582482, 992641111) := groupStats_143_62_30
private def ivs_g9_2_48 : List AQInterval := [⟨0, 162, 1, 6270825, 6950000, 3729315996, 3742903262, 0⟩]
private def mask_g9_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115599, 9969817, 4582482, 992641111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_48 : checkProfileCanon true 48 9 2 ivs_g9_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_48) (mask := mask_g9_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_49_0 : statsWU 142 62 30 = (114576, 9823528, 4540384, 971721784) := groupStats_142_62_30
private def ivs_g9_2_49 : List AQInterval := [⟨0, 162, 1, 6401896, 6950000, 0, 0, 0⟩]
private def mask_g9_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114576, 9823528, 4540384, 971721784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_49 : checkProfileCanon true 49 9 2 ivs_g9_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_49) (mask := mask_g9_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_50_0 : statsWU 141 62 30 = (113553, 9678262, 4498286, 951094012) := groupStats_141_62_30
private def ivs_g9_2_50 : List AQInterval := [⟨0, 162, 1, 6532967, 6950000, 0, 0, 0⟩]
private def mask_g9_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113553, 9678262, 4498286, 951094012)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_50 : checkProfileCanon true 50 9 2 ivs_g9_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_50) (mask := mask_g9_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, hpr_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, hpr_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, hpr_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, hpr_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, hpr_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, hpr_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, hpr_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, hpr_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, hpr_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, hpr_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, hpr_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, hpr_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, hpr_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, hpr_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, hpr_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, hpr_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, hpr_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, hpr_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, hpr_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, hpr_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, hpr_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, hpr_g9_2_28⟩
  | 29 => exact ⟨ivs_g9_2_29, hpr_g9_2_29⟩
  | 30 => exact ⟨ivs_g9_2_30, hpr_g9_2_30⟩
  | 31 => exact ⟨ivs_g9_2_31, hpr_g9_2_31⟩
  | 32 => exact ⟨ivs_g9_2_32, hpr_g9_2_32⟩
  | 33 => exact ⟨ivs_g9_2_33, hpr_g9_2_33⟩
  | 34 => exact ⟨ivs_g9_2_34, hpr_g9_2_34⟩
  | 35 => exact ⟨ivs_g9_2_35, hpr_g9_2_35⟩
  | 36 => exact ⟨ivs_g9_2_36, hpr_g9_2_36⟩
  | 37 => exact ⟨ivs_g9_2_37, hpr_g9_2_37⟩
  | 38 => exact ⟨ivs_g9_2_38, hpr_g9_2_38⟩
  | 39 => exact ⟨ivs_g9_2_39, hpr_g9_2_39⟩
  | 40 => exact ⟨ivs_g9_2_40, hpr_g9_2_40⟩
  | 41 => exact ⟨ivs_g9_2_41, hpr_g9_2_41⟩
  | 42 => exact ⟨ivs_g9_2_42, hpr_g9_2_42⟩
  | 43 => exact ⟨ivs_g9_2_43, hpr_g9_2_43⟩
  | 44 => exact ⟨ivs_g9_2_44, hpr_g9_2_44⟩
  | 45 => exact ⟨ivs_g9_2_45, hpr_g9_2_45⟩
  | 46 => exact ⟨ivs_g9_2_46, hpr_g9_2_46⟩
  | 47 => exact ⟨ivs_g9_2_47, hpr_g9_2_47⟩
  | 48 => exact ⟨ivs_g9_2_48, hpr_g9_2_48⟩
  | 49 => exact ⟨ivs_g9_2_49, hpr_g9_2_49⟩
  | 50 => exact ⟨ivs_g9_2_50, hpr_g9_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
