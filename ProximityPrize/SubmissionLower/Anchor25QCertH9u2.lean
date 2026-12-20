import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g9_2_0 := baseRank_91_45
private abbrev pT_g9_2_0 := tailRank_91_45
private theorem hpT_g9_2_0 : buildWUTables 91 45 = (pB_g9_2_0, pT_g9_2_0) := rank_eq_91_45
private abbrev pB_g9_2_2 := baseRank_84_41
private abbrev pT_g9_2_2 := tailRank_84_41
private theorem hpT_g9_2_2 : buildWUTables 84 41 = (pB_g9_2_2, pT_g9_2_2) := rank_eq_84_41
private abbrev pB_g9_2_7 := baseRank_74_36
private abbrev pT_g9_2_7 := tailRank_74_36
private theorem hpT_g9_2_7 : buildWUTables 74 36 = (pB_g9_2_7, pT_g9_2_7) := rank_eq_74_36
private abbrev pB_g9_2_8 := baseRank_71_34
private abbrev pT_g9_2_8 := tailRank_71_34
private theorem hpT_g9_2_8 : buildWUTables 71 34 = (pB_g9_2_8, pT_g9_2_8) := rank_eq_71_34
private abbrev pB_g9_2_11 := baseRank_79_41
private abbrev pT_g9_2_11 := tailRank_79_41
private theorem hpT_g9_2_11 : buildWUTables 79 41 = (pB_g9_2_11, pT_g9_2_11) := rank_eq_79_41
private abbrev pB_g9_2_16 := baseRank_75_36
private abbrev pT_g9_2_16 := tailRank_75_36
private theorem hpT_g9_2_16 : buildWUTables 75 36 = (pB_g9_2_16, pT_g9_2_16) := rank_eq_75_36
private abbrev pB_g9_2_21 := baseRank_82_40
private abbrev pT_g9_2_21 := tailRank_82_40
private theorem hpT_g9_2_21 : buildWUTables 82 40 = (pB_g9_2_21, pT_g9_2_21) := rank_eq_82_40
private abbrev pB_g9_2_34 := baseRank_71_34
private abbrev pT_g9_2_34 := tailRank_71_34
private theorem hpT_g9_2_34 : buildWUTables 71 34 = (pB_g9_2_34, pT_g9_2_34) := rank_eq_71_34
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 34 => (pB_g9_2_34, pT_g9_2_34)
  | 0 => (pB_g9_2_0, pT_g9_2_0)
  | 2 => (pB_g9_2_2, pT_g9_2_2)
  | 7 => (pB_g9_2_7, pT_g9_2_7)
  | 8 => (pB_g9_2_8, pT_g9_2_8)
  | 11 => (pB_g9_2_11, pT_g9_2_11)
  | 16 => (pB_g9_2_16, pT_g9_2_16)
  | 21 => (pB_g9_2_21, pT_g9_2_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_2 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) := groupStats_293_84_41
private def ivs_g9_2_7 : List AQInterval := [⟨2, 249, 4, 897556, 2175910, 93540812442, 92898946812, 0⟩, ⟨2, 250, 4, 2175911, 2424253, 0, 0, 0⟩, ⟨2, 236, 2, 2424254, 4730411, 342143286408, 341817543144, 0⟩, ⟨2, 236, 2, 4730412, 6173282, 0, 0, 0⟩, ⟨2, 304, 3, 6173283, 6560000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465696, 77719334, 25426576, 15506473906)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon true 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_2 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) := groupStats_292_84_41
private def ivs_g9_2_8 : List AQInterval := [⟨2, 254, 4, 1028627, 2384094, 65265603682, 64623768224, 0⟩, ⟨2, 255, 4, 2384095, 2582795, 0, 0, 0⟩, ⟨2, 239, 2, 2582796, 4983008, 327781681920, 327455938656, 0⟩, ⟨2, 239, 2, 4983009, 6365063, 0, 0, 0⟩, ⟨2, 241, 2, 6365064, 6560000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463848, 77177870, 25323417, 15347824954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon true 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_2 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) := groupStats_291_84_41
private def ivs_g9_2_9 : List AQInterval := [⟨2, 257, 4, 1159698, 2525346, 34404812442, 33770283372, 0⟩, ⟨2, 258, 4, 2525347, 2650087, 0, 0, 0⟩, ⟨2, 244, 2, 2650088, 5279122, 344732059497, 344395311393, 0⟩, ⟨2, 241, 2, 5279123, 6446350, 0, 0, 0⟩, ⟨2, 243, 2, 6446351, 6560000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462000, 76638254, 25220258, 15190257082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon true 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_2 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) := groupStats_290_84_41
private def ivs_g9_2_10 : List AQInterval := [⟨2, 259, 4, 1290769, 2635198, 0, 0, 0⟩, ⟨2, 261, 4, 2635199, 2702114, 0, 0, 0⟩, ⟨2, 244, 2, 2702115, 5193905, 344732059497, 344395311393, 0⟩, ⟨2, 242, 2, 5193906, 6420545, 0, 0, 0⟩, ⟨2, 244, 2, 6420546, 6560000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460152, 76100486, 25117099, 15033766594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon true 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_2 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private def ivs_g9_2_11 : List AQInterval := [⟨2, 265, 4, 1421840, 2758084, 0, 0, 0⟩, ⟨2, 266, 4, 2758085, 2783847, 0, 0, 0⟩, ⟨2, 243, 2, 2783848, 5140340, 316802472945, 316474528713, 0⟩, ⟨2, 243, 2, 5140341, 6397009, 0, 0, 0⟩, ⟨2, 245, 2, 6397010, 6560000, 0, 0, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon true 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_2 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) := groupStats_288_84_41
private def ivs_g9_2_12 : List AQInterval := [⟨2, 267, 4, 1552911, 2682529, 0, 0, 0⟩, ⟨2, 266, 3, 2682530, 4409798, 76946052414, 76480914510, 0⟩, ⟨2, 266, 3, 4409799, 4583142, 0, 0, 0⟩, ⟨2, 247, 2, 4583143, 6560000, 0, 0, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon true 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_2 : statsWU 287 84 41 = (454608, 74498270, 24807622, 14570722474) := groupStats_287_84_41
private def ivs_g9_2_13 : List AQInterval := [⟨2, 262, 4, 1683982, 2323012, 0, 0, 0⟩, ⟨2, 254, 3, 2323013, 3640194, 110942892606, 110489493198, 0⟩, ⟨2, 256, 3, 3640195, 3972666, 0, 0, 0⟩, ⟨2, 247, 2, 3972667, 6560000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454608, 74498270, 24807622, 14570722474)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon true 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_13_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_0 : statsWU 291 91 45 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_45
private def ivs_g9_2_14 : List AQInterval := [⟨0, 275, 4, 1815053, 2997227, 17396542633, 16657009445, 0⟩, ⟨0, 275, 4, 2997228, 3057749, 0, 0, 0⟩, ⟨0, 273, 3, 3057750, 4836165, 0, 0, 0⟩, ⟨0, 275, 3, 4836166, 4944955, 0, 0, 0⟩, ⟨0, 312, 3, 4944956, 6560000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532933, 89276547, 31463586, 17749724887)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon true 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_0 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_45
private def ivs_g9_2_15 : List AQInterval := [⟨0, 278, 4, 1946124, 3005474, 0, 0, 0⟩, ⟨0, 274, 3, 3005475, 4698966, 85925086416, 85392933324, 0⟩, ⟨0, 274, 3, 4698967, 4859454, 0, 0, 0⟩, ⟨0, 254, 2, 4859455, 6560000, 0, 0, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon true 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_0 : statsWU 289 91 45 = (528609, 88020425, 31201984, 17384820365) := groupStats_289_91_45
private theorem hst_g9_2_16_11 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_41
private def ivs_g9_2_16 : List AQInterval := [⟨0, 275, 4, 2077195, 2464119, 0, 0, 0⟩, ⟨11, 250, 3, 2464120, 3967332, 12079028600, 11690984920, 0⟩, ⟨11, 252, 3, 3967333, 4129865, 0, 0, 0⟩, ⟨11, 241, 2, 4129866, 6560000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528609, 88020425, 31201984, 17384820365)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon true 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_16_0.symm | inr hi => subst hi; exact hst_g9_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_0 : statsWU 288 91 45 = (526447, 87395607, 31071183, 17204247963) := groupStats_288_91_45
private theorem hst_g9_2_17_11 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_41
private def ivs_g9_2_17 : List AQInterval := [⟨0, 279, 4, 2208266, 2396228, 0, 0, 0⟩, ⟨11, 251, 3, 2396229, 3721460, 45752986656, 45341606919, 0⟩, ⟨11, 248, 2, 3721461, 6414226, 101179354410, 100902970950, 0⟩, ⟨11, 250, 2, 6414227, 6560000, 0, 0, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526447, 87395607, 31071183, 17204247963)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon true 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_17_0.symm | inr hi => subst hi; exact hst_g9_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_11 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_41
private def ivs_g9_2_18 : List AQInterval := [⟨11, 253, 3, 2339337, 3693751, 47702974801, 47286501554, 0⟩, ⟨11, 252, 3, 3693752, 4027892, 0, 0, 0⟩, ⟨11, 246, 2, 4027893, 6560000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon true 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_11 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private def ivs_g9_2_19 : List AQInterval := [⟨11, 253, 3, 2470408, 3521958, 47440974801, 47024553561, 0⟩, ⟨11, 255, 3, 3521959, 4121449, 0, 0, 0⟩, ⟨11, 244, 2, 4121450, 6560000, 0, 0, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon true 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_11 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private def ivs_g9_2_20 : List AQInterval := [⟨11, 256, 3, 2601479, 3718876, 34320974801, 33907157881, 0⟩, ⟨11, 258, 3, 3718877, 4196783, 0, 0, 0⟩, ⟨11, 244, 2, 4196784, 6560000, 0, 0, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon true 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_11 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private def ivs_g9_2_21 : List AQInterval := [⟨11, 260, 3, 2732550, 4206806, 0, 0, 0⟩, ⟨11, 261, 3, 4206807, 4247947, 0, 0, 0⟩, ⟨11, 245, 2, 4247948, 6560000, 0, 0, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon true 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_2 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) := groupStats_278_84_41
private def ivs_g9_2_22 : List AQInterval := [⟨2, 270, 3, 2863621, 3890498, 115125206039, 114636920653, 0⟩, ⟨2, 271, 3, 3890499, 4462338, 0, 0, 0⟩, ⟨2, 259, 2, 4462339, 6560000, 0, 0, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437976, 69791414, 23879191, 13238571346)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon true 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_22_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_2 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private def ivs_g9_2_23 : List AQInterval := [⟨2, 275, 3, 2994692, 4122803, 95685192936, 95194117434, 0⟩, ⟨2, 275, 3, 4122804, 4617141, 0, 0, 0⟩, ⟨2, 256, 2, 4617142, 6560000, 0, 0, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436128, 69277670, 23776032, 13095750514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon true 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_2 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g9_2_24 : List AQInterval := [⟨2, 278, 3, 3125763, 4310296, 72030792936, 71542652058, 0⟩, ⟨2, 278, 3, 4310297, 4705678, 0, 0, 0⟩, ⟨2, 257, 2, 4705679, 6560000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon true 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_2 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private def ivs_g9_2_25 : List AQInterval := [⟨2, 280, 3, 3256834, 4662457, 16619619214, 16148785154, 0⟩, ⟨2, 281, 3, 4662458, 4778300, 0, 0, 0⟩, ⟨2, 257, 2, 4778301, 6560000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon true 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_2 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private def ivs_g9_2_26 : List AQInterval := [⟨2, 283, 3, 3387905, 4785175, 0, 0, 0⟩, ⟨2, 284, 3, 4785176, 4824633, 0, 0, 0⟩, ⟨2, 257, 2, 4824634, 6560000, 0, 0, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon true 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_2 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) := groupStats_273_84_41
private def ivs_g9_2_27 : List AQInterval := [⟨2, 287, 3, 3518976, 4799947, 0, 0, 0⟩, ⟨2, 258, 2, 4799948, 6560000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428736, 67241174, 23363396, 12534686626)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon true 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_0 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_45
private def ivs_g9_2_28 : List AQInterval := [⟨0, 290, 3, 3650047, 5137132, 0, 0, 0⟩, ⟨0, 292, 3, 5137133, 5227499, 0, 0, 0⟩, ⟨0, 261, 2, 5227500, 6560000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502665, 80665301, 29632372, 15299333545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon true 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_0 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_45
private def ivs_g9_2_29 : List AQInterval := [⟨0, 295, 3, 3781118, 5280947, 0, 0, 0⟩, ⟨0, 261, 2, 5280948, 6560000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon true 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_0 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_45
private def ivs_g9_2_30 : List AQInterval := [⟨0, 299, 3, 3912189, 5298110, 0, 0, 0⟩, ⟨0, 262, 2, 5298111, 6560000, 0, 0, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon true 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_0 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_45
private def ivs_g9_2_31 : List AQInterval := [⟨0, 294, 3, 4043260, 4946727, 0, 0, 0⟩, ⟨0, 265, 2, 4946728, 6560000, 133163988705, 132825383832, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon true 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_0 : statsWU 273 91 45 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_45
private theorem hst_g9_2_32_8 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) := groupStats_185_71_34
private def ivs_g9_2_32 : List AQInterval := [⟨0, 297, 3, 4174331, 4510390, 0, 0, 0⟩, ⟨8, 205, 2, 4510391, 6560000, 0, 0, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 0) || (((i == 8)))
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494017, 78282777, 29109168, 14642937373)
  | 8 => (200165, 21920395, 9138500, 2800471275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon true 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_32_0.symm | inr hi => subst hi; exact hst_g9_2_32_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_33_8 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) := groupStats_184_71_34
private def ivs_g9_2_33 : List AQInterval := [⟨8, 208, 2, 4305402, 6560000, 0, 0, 0⟩]
private def mask_g9_2_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198835, 21674345, 9075815, 2754952025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_33 : checkProfileCanon true 33 9 2 ivs_g9_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_33) (mask := mask_g9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_34_8 : statsWU 183 71 34 = (197505, 21429625, 9013130, 2709923545) := groupStats_183_71_34
private def ivs_g9_2_34 : List AQInterval := [⟨8, 212, 2, 4436473, 6560000, 0, 0, 0⟩]
private def mask_g9_2_34 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197505, 21429625, 9013130, 2709923545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_34 : checkProfileCanon true 34 9 2 ivs_g9_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_34) (mask := mask_g9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_34_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_35_7 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) := groupStats_188_74_36
private def ivs_g9_2_35 : List AQInterval := [⟨7, 212, 2, 4567544, 6560000, 0, 0, 0⟩]
private def mask_g9_2_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219336, 24501659, 10433926, 3185572091)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_35 : checkProfileCanon true 35 9 2 ivs_g9_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_35) (mask := mask_g9_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_7.symm)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_2_36_7 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) := groupStats_187_74_36
private def ivs_g9_2_36 : List AQInterval := [⟨7, 216, 2, 4698615, 6560000, 0, 0, 0⟩]
private def mask_g9_2_36 (i : Nat) : Bool := (i == 7)
private def pSt_g9_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (217893, 24230375, 10362997, 3134570699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_36 : checkProfileCanon true 36 9 2 ivs_g9_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_36) (mask := mask_g9_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_7.symm)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_36_7.symm)
    (by decide +kernel)

private theorem hst_g9_2_37_34 : statsWU 218 71 34 = (244055, 30786175, 11207105, 4595338195) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 71 34 = (47215, 2342795, 1929725, 125987575)) (by decide +kernel : tailPlate 71 34 = (1330, 62685)) (by decide +kernel)
private def ivs_g9_2_37 : List AQInterval := [⟨34, 235, 2, 4829686, 6560000, 19746725541, 19555915431, 0⟩]
private def mask_g9_2_37 (i : Nat) : Bool := (i == 34)
private def pSt_g9_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (244055, 30786175, 11207105, 4595338195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_37 : checkProfileCanon true 37 9 2 ivs_g9_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_37) (mask := mask_g9_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g9_2_34.symm)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g9_2_37_34.symm)
    (by decide +kernel)

private theorem hst_g9_2_38_21 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) := groupStats_236_82_40
private def ivs_g9_2_38 : List AQInterval := [⟨21, 256, 2, 4960757, 6138317, 63831330019, 63552676910, 0⟩, ⟨21, 257, 2, 6138318, 6560000, 0, 0, 0⟩]
private def mask_g9_2_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345548, 47599237, 18310026, 7713581617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_38 : checkProfileCanon true 38 9 2 ivs_g9_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_38) (mask := mask_g9_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_21.symm)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_2_39_21 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) := groupStats_235_82_40
private def ivs_g9_2_39 : List AQInterval := [⟨21, 261, 2, 5091828, 6476963, 58549317560, 58266766705, 0⟩, ⟨21, 258, 2, 6476964, 6560000, 0, 0, 0⟩]
private def mask_g9_2_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343785, 47183169, 18213963, 7615389569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_39 : checkProfileCanon true 39 9 2 ivs_g9_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_39) (mask := mask_g9_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_21.symm)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_2_40_11 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_41
private def ivs_g9_2_40 : List AQInterval := [⟨11, 259, 2, 5222899, 6560000, 26857366505, 26600537677, 0⟩]
private def mask_g9_2_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_40 : checkProfileCanon true 40 9 2 ivs_g9_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_40) (mask := mask_g9_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_41_11 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_41
private def ivs_g9_2_41 : List AQInterval := [⟨11, 260, 2, 5353970, 6560000, 28497362469, 28238605809, 0⟩]
private def mask_g9_2_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_41 : checkProfileCanon true 41 9 2 ivs_g9_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_41) (mask := mask_g9_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_42_11 : statsWU 242 79 41 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_41
private def ivs_g9_2_42 : List AQInterval := [⟨11, 259, 2, 5485041, 6560000, 13545374588, 13294397143, 0⟩]
private def mask_g9_2_42 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_42 : checkProfileCanon true 42 9 2 ivs_g9_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_42) (mask := mask_g9_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_42_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_43_2 : statsWU 257 84 41 = (399168, 59390870, 21712852, 10449802594) := groupStats_257_84_41
private def ivs_g9_2_43 : List AQInterval := [⟨2, 276, 2, 5616112, 6560000, 84940050549, 84631980534, 0⟩]
private def mask_g9_2_43 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (399168, 59390870, 21712852, 10449802594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_43 : checkProfileCanon true 43 9 2 ivs_g9_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_43) (mask := mask_g9_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_43_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_44_2 : statsWU 256 84 41 = (397320, 58915934, 21609693, 10327744042) := groupStats_256_84_41
private def ivs_g9_2_44 : List AQInterval := [⟨2, 274, 2, 5747183, 6560000, 53967268460, 53670151675, 0⟩]
private def mask_g9_2_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397320, 58915934, 21609693, 10327744042)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_44 : checkProfileCanon true 44 9 2 ivs_g9_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_44) (mask := mask_g9_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_45_2 : statsWU 255 84 41 = (395472, 58442846, 21506534, 10206633514) := groupStats_255_84_41
private def ivs_g9_2_45 : List AQInterval := [⟨2, 273, 2, 5878254, 6560000, 50578472945, 50283557128, 0⟩]
private def mask_g9_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395472, 58442846, 21506534, 10206633514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_45 : checkProfileCanon true 45 9 2 ivs_g9_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_45) (mask := mask_g9_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_46_2 : statsWU 254 84 41 = (393624, 57971606, 21403375, 10086467314) := groupStats_254_84_41
private def ivs_g9_2_46 : List AQInterval := [⟨2, 274, 2, 6009325, 6560000, 29503277432, 29212757596, 0⟩]
private def mask_g9_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393624, 57971606, 21403375, 10086467314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_46 : checkProfileCanon true 46 9 2 ivs_g9_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_46) (mask := mask_g9_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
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
  | _ + 47 => omega

end Koala7000.Anchor25QCert
