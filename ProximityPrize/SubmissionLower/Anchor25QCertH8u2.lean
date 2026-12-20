import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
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

private abbrev pB_g8_2_0 := baseRank_92_45
private abbrev pT_g8_2_0 := tailRank_92_45
private theorem hpT_g8_2_0 : buildWUTables 92 45 = (pB_g8_2_0, pT_g8_2_0) := rank_eq_92_45
private abbrev pB_g8_2_1 := baseRank_63_29
private abbrev pT_g8_2_1 := tailRank_63_29
private theorem hpT_g8_2_1 : buildWUTables 63 29 = (pB_g8_2_1, pT_g8_2_1) := rank_eq_63_29
private abbrev pB_g8_2_2 := baseRank_85_41
private abbrev pT_g8_2_2 := tailRank_85_41
private theorem hpT_g8_2_2 : buildWUTables 85 41 = (pB_g8_2_2, pT_g8_2_2) := rank_eq_85_41
private abbrev pB_g8_2_8 := baseRank_72_34
private abbrev pT_g8_2_8 := tailRank_72_34
private theorem hpT_g8_2_8 : buildWUTables 72 34 = (pB_g8_2_8, pT_g8_2_8) := rank_eq_72_34
private abbrev pB_g8_2_11 := baseRank_80_41
private abbrev pT_g8_2_11 := tailRank_80_41
private theorem hpT_g8_2_11 : buildWUTables 80 41 = (pB_g8_2_11, pT_g8_2_11) := rank_eq_80_41
private abbrev pB_g8_2_16 := baseRank_76_36
private abbrev pT_g8_2_16 := tailRank_76_36
private theorem hpT_g8_2_16 : buildWUTables 76 36 = (pB_g8_2_16, pT_g8_2_16) := rank_eq_76_36
private abbrev pB_g8_2_21 := baseRank_83_40
private abbrev pT_g8_2_21 := tailRank_83_40
private theorem hpT_g8_2_21 : buildWUTables 83 40 = (pB_g8_2_21, pT_g8_2_21) := rank_eq_83_40
private abbrev pB_g8_2_14 := baseRank_71_34
private abbrev pT_g8_2_14 := tailRank_71_34
private theorem hpT_g8_2_14 : buildWUTables 71 34 = (pB_g8_2_14, pT_g8_2_14) := rank_eq_71_34
private def pTbl_g8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 14 => (pB_g8_2_14, pT_g8_2_14)
  | 0 => (pB_g8_2_0, pT_g8_2_0)
  | 1 => (pB_g8_2_1, pT_g8_2_1)
  | 2 => (pB_g8_2_2, pT_g8_2_2)
  | 8 => (pB_g8_2_8, pT_g8_2_8)
  | 11 => (pB_g8_2_11, pT_g8_2_11)
  | 16 => (pB_g8_2_16, pT_g8_2_16)
  | 21 => (pB_g8_2_21, pT_g8_2_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_2_6_2 : statsWU 294 85 41 = (477225, 79994880, 26352620, 16019730720) := groupStats_294_85_41
private def ivs_g8_2_6 : List AQInterval := [⟨2, 257, 5, 769808, 1940188, 0, 0, 0⟩, ⟨2, 258, 5, 1940189, 1961765, 0, 0, 0⟩, ⟨2, 231, 2, 1961766, 4287141, 450959281920, 450618256935, 0⟩, ⟨2, 230, 2, 4287142, 6100477, 0, 0, 0⟩, ⟨2, 291, 3, 6100478, 6560000, 0, 0, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477225, 79994880, 26352620, 16019730720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_6 : checkProfileCanon true 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_7_2 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) := groupStats_293_85_41
private def ivs_g8_2_7 : List AQInterval := [⟨2, 258, 5, 900879, 1860677, 0, 0, 0⟩, ⟨2, 263, 4, 1860678, 3176578, 0, 0, 0⟩, ⟨2, 264, 4, 3176579, 3216181, 0, 0, 0⟩, ⟨2, 236, 2, 3216182, 6560000, 0, 0, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475335, 79439220, 26245891, 15856366680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_7 : checkProfileCanon true 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_8_2 : statsWU 292 85 41 = (473445, 78885450, 26139162, 15694112070) := groupStats_292_85_41
private def ivs_g8_2_8 : List AQInterval := [⟨2, 254, 5, 1031950, 1523823, 0, 0, 0⟩, ⟨2, 254, 4, 1523824, 2547539, 129809638856, 129173759986, 0⟩, ⟨2, 254, 4, 2547540, 2763504, 0, 0, 0⟩, ⟨2, 237, 2, 2763505, 6560000, 0, 0, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (473445, 78885450, 26139162, 15694112070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_8 : checkProfileCanon true 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_9_0 : statsWU 296 92 45 = (554208, 94363112, 33080371, 19078200632) := groupStats_296_92_45
private def ivs_g8_2_9 : List AQInterval := [⟨0, 265, 5, 1163021, 2095937, 0, 0, 0⟩, ⟨0, 268, 5, 2095938, 2177158, 0, 0, 0⟩, ⟨0, 273, 4, 2177159, 3482215, 0, 0, 0⟩, ⟨0, 295, 3, 3482216, 6560000, 0, 0, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554208, 94363112, 33080371, 19078200632)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_9 : checkProfileCanon true 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_9_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_10_0 : statsWU 295 92 45 = (552000, 93709544, 32945338, 18884744504) := groupStats_295_92_45
private def ivs_g8_2_10 : List AQInterval := [⟨0, 266, 5, 1294092, 1785213, 0, 0, 0⟩, ⟨0, 259, 4, 1785214, 2589494, 177393423082, 176665978544, 0⟩, ⟨0, 262, 4, 2589495, 2970675, 0, 0, 0⟩, ⟨0, 217, 1, 2970676, 6560000, 704716408608, 704473597056, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552000, 93709544, 32945338, 18884744504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_10 : checkProfileCanon true 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_10_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_11_11 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g8_2_11 : List AQInterval := [⟨11, 249, 4, 1425163, 2690124, 12488644921, 11948199293, 0⟩, ⟨11, 250, 4, 2690125, 2790363, 0, 0, 0⟩, ⟨11, 234, 2, 2790364, 5510710, 173301370545, 173017076463, 0⟩, ⟨11, 231, 2, 5510711, 6515348, 0, 0, 0⟩, ⟨11, 232, 2, 6515349, 6560000, 0, 0, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_11 : checkProfileCanon true 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_12_2 : statsWU 288 85 41 = (465885, 76689270, 25712246, 15056112330) := groupStats_288_85_41
private def ivs_g8_2_12 : List AQInterval := [⟨2, 258, 4, 1556234, 2406962, 135944003682, 135293399685, 0⟩, ⟨2, 259, 4, 2406963, 2831333, 0, 0, 0⟩, ⟨2, 257, 3, 2831334, 4236526, 0, 0, 0⟩, ⟨2, 242, 2, 4236527, 6560000, 0, 0, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465885, 76689270, 25712246, 15056112330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_12 : checkProfileCanon true 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_12_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_13_2 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) := groupStats_287_85_41
private def ivs_g8_2_13 : List AQInterval := [⟨2, 265, 4, 1687305, 2668841, 110884777556, 110226910444, 0⟩, ⟨2, 265, 4, 2668842, 3042119, 0, 0, 0⟩, ⟨2, 266, 3, 3042120, 4754892, 0, 0, 0⟩, ⟨2, 303, 3, 4754893, 6560000, 0, 0, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463995, 76144950, 25605517, 14899348170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_13 : checkProfileCanon true 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_13_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_14_2 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) := groupStats_286_85_41
private def ivs_g8_2_14 : List AQInterval := [⟨2, 267, 4, 1818376, 2970022, 40379230030, 39750942197, 0⟩, ⟨2, 269, 4, 2970023, 3147965, 0, 0, 0⟩, ⟨2, 241, 2, 3147966, 5068644, 308821699872, 308505435777, 0⟩, ⟨2, 241, 2, 5068645, 6174398, 0, 0, 0⟩, ⟨2, 305, 3, 6174399, 6560000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462105, 75602520, 25498788, 14743670760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_14 : checkProfileCanon true 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_14_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_15_2 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) := groupStats_285_85_41
private def ivs_g8_2_15 : List AQInterval := [⟨2, 270, 4, 1949447, 3110209, 8385638856, 7764824151, 0⟩, ⟨2, 272, 4, 3110210, 3200679, 0, 0, 0⟩, ⟨2, 243, 2, 3200680, 5151907, 316386490896, 316065724821, 0⟩, ⟨2, 243, 2, 5151908, 6272197, 0, 0, 0⟩, ⟨2, 246, 2, 6272198, 6560000, 0, 0, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460215, 75061980, 25392059, 14589076320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_15 : checkProfileCanon true 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_15_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_16_2 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) := groupStats_284_85_41
private def ivs_g8_2_16 : List AQInterval := [⟨2, 275, 4, 2080518, 3228898, 0, 0, 0⟩, ⟨2, 276, 4, 3228899, 3258334, 0, 0, 0⟩, ⟨2, 273, 3, 3258335, 5052559, 0, 0, 0⟩, ⟨2, 275, 3, 5052560, 5158565, 0, 0, 0⟩, ⟨2, 307, 3, 5158566, 6560000, 0, 0, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458325, 74523330, 25285330, 14435561070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_16 : checkProfileCanon true 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_16_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_17_2 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) := groupStats_283_85_41
private def ivs_g8_2_17 : List AQInterval := [⟨2, 277, 4, 2211589, 3132901, 0, 0, 0⟩, ⟨2, 271, 3, 3132902, 4774767, 66360479178, 65907279858, 0⟩, ⟨2, 272, 3, 4774768, 4966311, 0, 0, 0⟩, ⟨2, 251, 2, 4966312, 6560000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456435, 73986570, 25178601, 14283121230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_17 : checkProfileCanon true 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_17_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_18_0 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) := groupStats_287_92_45
private def ivs_g8_2_18 : List AQInterval := [⟨0, 284, 4, 2342660, 3326270, 54900532716, 54152409639, 0⟩, ⟨0, 283, 4, 3326271, 3512766, 0, 0, 0⟩, ⟨0, 283, 3, 3512767, 5319670, 78251486416, 77720285330, 0⟩, ⟨0, 282, 3, 5319671, 5410422, 0, 0, 0⟩, ⟨0, 307, 3, 5410423, 6560000, 0, 0, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534336, 88560488, 31865074, 17383701944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_18 : checkProfileCanon true 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_18_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_19_0 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) := groupStats_286_92_45
private def ivs_g8_2_19 : List AQInterval := [⟨0, 287, 4, 2473731, 3567535, 0, 0, 0⟩, ⟨0, 288, 4, 3567536, 3597015, 0, 0, 0⟩, ⟨0, 282, 3, 3597016, 5379742, 0, 0, 0⟩, ⟨0, 284, 3, 5379743, 5487145, 0, 0, 0⟩, ⟨0, 307, 3, 5487146, 6560000, 0, 0, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532128, 87926792, 31730041, 17201831192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_19 : checkProfileCanon true 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_19_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_20_0 : statsWU 285 92 45 = (529920, 87295304, 31595008, 17021225624) := groupStats_285_92_45
private def ivs_g8_2_20 : List AQInterval := [⟨0, 284, 4, 2604802, 3252873, 0, 0, 0⟩, ⟨0, 274, 3, 3252874, 4673154, 123726709470, 123199019055, 0⟩, ⟨0, 277, 3, 4673155, 5064682, 0, 0, 0⟩, ⟨0, 308, 3, 5064683, 6560000, 0, 0, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529920, 87295304, 31595008, 17021225624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_20 : checkProfileCanon true 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_20_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_21_0 : statsWU 284 92 45 = (527712, 86666024, 31459975, 16841880824) := groupStats_284_92_45
private theorem hst_g8_2_21_11 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_41
private def ivs_g8_2_21 : List AQInterval := [⟨0, 288, 4, 2735873, 2923378, 0, 0, 0⟩, ⟨11, 255, 3, 2923379, 4113729, 43397016556, 42997974785, 0⟩, ⟨11, 256, 3, 4113730, 4412178, 0, 0, 0⟩, ⟨11, 242, 2, 4412179, 6560000, 0, 0, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527712, 86666024, 31459975, 16841880824)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_21 : checkProfileCanon true 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_21_0.symm | inr hi => subst hi; exact hst_g8_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_22_0 : statsWU 283 92 45 = (525504, 86038952, 31324942, 16663792376) := groupStats_283_92_45
private theorem hst_g8_2_22_16 : statsWU 245 76 36 = (315536, 44455685, 15530010, 7440877415) := groupStats_245_76_36
private def ivs_g8_2_22 : List AQInterval := [⟨0, 292, 4, 2866944, 2926251, 0, 0, 0⟩, ⟨16, 246, 3, 2926252, 4684250, 39899948215, 39556839377, 0⟩, ⟨16, 244, 2, 4684251, 6560000, 96009052026, 95779595157, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 0) || (((i == 16)))
private def pSt_g8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525504, 86038952, 31324942, 16663792376)
  | 16 => (315536, 44455685, 15530010, 7440877415)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_22 : checkProfileCanon true 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_16.symm)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_22_0.symm | inr hi => subst hi; exact hst_g8_2_22_16.symm)
    (by decide +kernel)

private theorem hst_g8_2_23_11 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_41
private theorem hst_g8_2_23_14 : statsWU 251 71 34 = (287945, 41100325, 13275710, 7023142805) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 71 34 = (47215, 2342795, 1929725, 125987575)) (by decide +kernel : tailPlate 71 34 = (1330, 62685)) (by decide +kernel)
private def ivs_g8_2_23 : List AQInterval := [⟨14, 253, 3, 2998015, 4603888, 0, 0, 0⟩, ⟨11, 254, 2, 4603889, 6560000, 100687354410, 100411068612, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 11) || (((i == 14)))
private def pSt_g8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | 14 => (287945, 41100325, 13275710, 7023142805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_23 : checkProfileCanon true 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_11.symm | inr hi => subst hi; exact hpT_g8_2_14.symm)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_23_11.symm | inr hi => subst hi; exact hst_g8_2_23_14.symm)
    (by decide +kernel)

private theorem hst_g8_2_24_11 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_41
private def ivs_g8_2_24 : List AQInterval := [⟨11, 264, 3, 3129086, 4330429, 37494980720, 37082883604, 0⟩, ⟨11, 263, 3, 4330430, 4616968, 0, 0, 0⟩, ⟨11, 243, 2, 4616969, 6560000, 0, 0, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_24 : checkProfileCanon true 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_25_11 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_41
private def ivs_g8_2_25 : List AQInterval := [⟨11, 263, 3, 3260157, 4538879, 1639022573, 1250658514, 0⟩, ⟨11, 266, 3, 4538880, 4693590, 0, 0, 0⟩, ⟨11, 244, 2, 4693591, 6560000, 0, 0, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_25 : checkProfileCanon true 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_26_11 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_41
private def ivs_g8_2_26 : List AQInterval := [⟨11, 268, 3, 3391228, 4703211, 0, 0, 0⟩, ⟨11, 244, 2, 4703212, 6560000, 0, 0, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_26 : checkProfileCanon true 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_27_2 : statsWU 273 85 41 = (437535, 68722920, 24111311, 12817038780) := groupStats_273_85_41
private def ivs_g8_2_27 : List AQInterval := [⟨2, 278, 3, 3522299, 4567745, 84427632453, 83953641846, 0⟩, ⟨2, 279, 3, 4567746, 4938570, 0, 0, 0⟩, ⟨2, 257, 2, 4938571, 6560000, 0, 0, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437535, 68722920, 24111311, 12817038780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_27 : checkProfileCanon true 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_28_2 : statsWU 272 85 41 = (435645, 68206950, 24004582, 12676178970) := groupStats_272_85_41
private def ivs_g8_2_28 : List AQInterval := [⟨2, 284, 3, 3653370, 4852876, 67893212618, 67413398815, 0⟩, ⟨2, 283, 3, 4852877, 5096961, 0, 0, 0⟩, ⟨2, 257, 2, 5096962, 6560000, 0, 0, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435645, 68206950, 24004582, 12676178970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_28 : checkProfileCanon true 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_29_2 : statsWU 271 85 41 = (433755, 67692870, 23897853, 12536349210) := groupStats_271_85_41
private def ivs_g8_2_29 : List AQInterval := [⟨2, 284, 3, 3784441, 5072835, 4293252414, 3837127998, 0⟩, ⟨2, 286, 3, 5072836, 5183153, 0, 0, 0⟩, ⟨2, 257, 2, 5183154, 6560000, 0, 0, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433755, 67692870, 23897853, 12536349210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_29 : checkProfileCanon true 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_30_2 : statsWU 270 85 41 = (431865, 67180680, 23791124, 12397545720) := groupStats_270_85_41
private def ivs_g8_2_30 : List AQInterval := [⟨2, 288, 3, 3915512, 5207333, 0, 0, 0⟩, ⟨2, 290, 3, 5207334, 5296913, 0, 0, 0⟩, ⟨2, 258, 2, 5296914, 6560000, 0, 0, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431865, 67180680, 23791124, 12397545720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_30 : checkProfileCanon true 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_31_2 : statsWU 269 85 41 = (429975, 66670380, 23684395, 12259764720) := groupStats_269_85_41
private def ivs_g8_2_31 : List AQInterval := [⟨2, 293, 3, 4046583, 5330892, 0, 0, 0⟩, ⟨2, 258, 2, 5330893, 6560000, 0, 0, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429975, 66670380, 23684395, 12259764720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_31 : checkProfileCanon true 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_32_2 : statsWU 268 85 41 = (428085, 66161970, 23577666, 12123002430) := groupStats_268_85_41
private def ivs_g8_2_32 : List AQInterval := [⟨2, 294, 3, 4177654, 5187016, 0, 0, 0⟩, ⟨2, 259, 2, 5187017, 6560000, 0, 0, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428085, 66161970, 23577666, 12123002430)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_32 : checkProfileCanon true 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_32_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_33_1 : statsWU 177 63 29 = (153825, 15943375, 6231670, 1941127475) := groupStats_177_63_29
private def ivs_g8_2_33 : List AQInterval := [⟨1, 207, 2, 4308725, 5338787, 0, 0, 0⟩, ⟨1, 172, 1, 5338788, 6560000, 99731058966, 99662695566, 0⟩]
private def mask_g8_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_g8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (153825, 15943375, 6231670, 1941127475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_33 : checkProfileCanon true 33 8 2 ivs_g8_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_33) (mask := mask_g8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_1.symm)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_33_1.symm)
    (by decide +kernel)

private theorem hst_g8_2_34_0 : statsWU 271 92 45 = (499008, 78686312, 29704546, 14623119032) := groupStats_271_92_45
private def ivs_g8_2_34 : List AQInterval := [⟨0, 308, 3, 4439796, 5901214, 0, 0, 0⟩, ⟨0, 267, 2, 5901215, 6560000, 98610409440, 98284323168, 0⟩]
private def mask_g8_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499008, 78686312, 29704546, 14623119032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_34 : checkProfileCanon true 34 8 2 ivs_g8_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_34) (mask := mask_g8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_35_0 : statsWU 270 92 45 = (496800, 78087944, 29569513, 14460961304) := groupStats_270_92_45
private def ivs_g8_2_35 : List AQInterval := [⟨0, 306, 3, 4570867, 5685305, 0, 0, 0⟩, ⟨0, 264, 2, 5685306, 6560000, 115199214624, 114873128352, 0⟩]
private def mask_g8_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496800, 78087944, 29569513, 14460961304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_35 : checkProfileCanon true 35 8 2 ivs_g8_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_35) (mask := mask_g8_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_36_0 : statsWU 269 92 45 = (494592, 77491784, 29434480, 14299998104) := groupStats_269_92_45
private def ivs_g8_2_36 : List AQInterval := [⟨0, 303, 3, 4701938, 5162164, 0, 0, 0⟩, ⟨0, 266, 2, 5162165, 6560000, 154827993888, 154488758976, 0⟩]
private def mask_g8_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494592, 77491784, 29434480, 14299998104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_36 : checkProfileCanon true 36 8 2 ivs_g8_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_36) (mask := mask_g8_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_37_8 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) := groupStats_180_72_34
private def ivs_g8_2_37 : List AQInterval := [⟨8, 207, 2, 4833009, 6556018, 0, 0, 0⟩, ⟨8, 208, 2, 6556019, 6560000, 0, 0, 0⟩]
private def mask_g8_2_37 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197925, 21219835, 9142595, 2644281185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_37 : checkProfileCanon true 37 8 2 ivs_g8_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_37) (mask := mask_g8_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_38_8 : statsWU 179 72 34 = (196560, 20974135, 9077390, 2600055185) := groupStats_179_72_34
private def ivs_g8_2_38 : List AQInterval := [⟨8, 216, 2, 4964080, 6342800, 0, 0, 0⟩, ⟨8, 172, 1, 6342801, 6560000, 57443038495, 57371794463, 0⟩]
private def mask_g8_2_38 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196560, 20974135, 9077390, 2600055185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_38 : checkProfileCanon true 38 8 2 ivs_g8_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_38) (mask := mask_g8_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_38_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_39_21 : statsWU 235 83 40 = (350878, 48237156, 18802682, 7790192454) := groupStats_235_83_40
private def ivs_g8_2_39 : List AQInterval := [⟨21, 254, 2, 5095151, 6200987, 71741346810, 71467789593, 0⟩, ⟨21, 255, 2, 6200988, 6560000, 0, 0, 0⟩]
private def mask_g8_2_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (350878, 48237156, 18802682, 7790192454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_39 : checkProfileCanon true 39 8 2 ivs_g8_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_39) (mask := mask_g8_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_40_21 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) := groupStats_234_83_40
private def ivs_g8_2_40 : List AQInterval := [⟨21, 257, 2, 5226222, 6560000, 48297351035, 48030124777, 0⟩]
private def mask_g8_2_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (349074, 47813216, 18703216, 7690566554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_40 : checkProfileCanon true 40 8 2 ivs_g8_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_40) (mask := mask_g8_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_41_21 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) := groupStats_233_83_40
private def ivs_g8_2_41 : List AQInterval := [⟨21, 256, 2, 5357293, 6560000, 31095363766, 30836606312, 0⟩]
private def mask_g8_2_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347270, 47391080, 18603750, 7591786730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_41 : checkProfileCanon true 41 8 2 ivs_g8_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_41) (mask := mask_g8_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_41_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_42_11 : statsWU 242 80 41 = (341243, 47879923, 17673460, 7937488685) := groupStats_242_80_41
private def ivs_g8_2_42 : List AQInterval := [⟨11, 261, 2, 5488364, 6560000, 43949366505, 43689144915, 0⟩]
private def mask_g8_2_42 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341243, 47879923, 17673460, 7937488685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_42 : checkProfileCanon true 42 8 2 ivs_g8_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_42) (mask := mask_g8_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_42_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_43_11 : statsWU 241 80 41 = (339562, 47473121, 17584080, 7839042601) := groupStats_241_80_41
private def ivs_g8_2_43 : List AQInterval := [⟨11, 259, 2, 5619435, 6560000, 26069382680, 25819131745, 0⟩]
private def mask_g8_2_43 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339562, 47473121, 17584080, 7839042601)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_43 : checkProfileCanon true 43 8 2 ivs_g8_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_43) (mask := mask_g8_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_43_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_44_0 : statsWU 261 92 45 = (476928, 72801992, 28354216, 13054765592) := groupStats_261_92_45
private def ivs_g8_2_44 : List AQInterval := [⟨0, 274, 2, 5750506, 6560000, 130536773169, 130192326441, 0⟩]
private def mask_g8_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (476928, 72801992, 28354216, 13054765592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_44 : checkProfileCanon true 44 8 2 ivs_g8_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_44) (mask := mask_g8_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_45_2 : statsWU 255 85 41 = (403515, 59724630, 22190189, 10436075370) := groupStats_255_85_41
private def ivs_g8_2_45 : List AQInterval := [⟨2, 276, 2, 5881577, 6560000, 106517659497, 106210464867, 0⟩]
private def mask_g8_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403515, 59724630, 22190189, 10436075370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_45 : checkProfileCanon true 45 8 2 ivs_g8_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_45) (mask := mask_g8_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_46_2 : statsWU 254 85 41 = (401625, 59242680, 22083460, 10313178120) := groupStats_254_85_41
private def ivs_g8_2_46 : List AQInterval := [⟨2, 273, 2, 6012648, 6560000, 69871281920, 69577535665, 0⟩]
private def mask_g8_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (401625, 59242680, 22083460, 10313178120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_46 : checkProfileCanon true 46 8 2 ivs_g8_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_46) (mask := mask_g8_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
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
  | _ + 47 => omega

end Koala7000.Anchor25QCert
