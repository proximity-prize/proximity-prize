import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g14_6_0 := baseRank_86_41
private abbrev pT_g14_6_0 := tailRank_86_41
private theorem hpT_g14_6_0 : buildWUTables 86 41 = (pB_g14_6_0, pT_g14_6_0) := rank_eq_86_41
private abbrev pB_g14_6_1 := baseRank_57_25
private abbrev pT_g14_6_1 := tailRank_57_25
private theorem hpT_g14_6_1 : buildWUTables 57 25 = (pB_g14_6_1, pT_g14_6_1) := rank_eq_57_25
private abbrev pB_g14_6_2 := baseRank_79_37
private abbrev pT_g14_6_2 := tailRank_79_37
private theorem hpT_g14_6_2 : buildWUTables 79 37 = (pB_g14_6_2, pT_g14_6_2) := rank_eq_79_37
private abbrev pB_g14_6_11 := baseRank_74_37
private abbrev pT_g14_6_11 := tailRank_74_37
private theorem hpT_g14_6_11 : buildWUTables 74 37 = (pB_g14_6_11, pT_g14_6_11) := rank_eq_74_37
private abbrev pB_g14_6_13 := baseRank_49_22
private abbrev pT_g14_6_13 := tailRank_49_22
private theorem hpT_g14_6_13 : buildWUTables 49 22 = (pB_g14_6_13, pT_g14_6_13) := rank_eq_49_22
private abbrev pB_g14_6_17 := baseRank_54_25
private abbrev pT_g14_6_17 := tailRank_54_25
private theorem hpT_g14_6_17 : buildWUTables 54 25 = (pB_g14_6_17, pT_g14_6_17) := rank_eq_54_25
private abbrev pB_g14_6_39 := baseRank_98_48
private abbrev pT_g14_6_39 := tailRank_98_48
private theorem hpT_g14_6_39 : buildWUTables 98 48 = (pB_g14_6_39, pT_g14_6_39) := rank_eq_98_48
private abbrev pB_g14_6_40 := baseRank_104_51
private abbrev pT_g14_6_40 := tailRank_104_51
private theorem hpT_g14_6_40 : buildWUTables 104 51 = (pB_g14_6_40, pT_g14_6_40) := rank_eq_104_51
private def pTbl_g14_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g14_6_0, pT_g14_6_0)
  | 1 => (pB_g14_6_1, pT_g14_6_1)
  | 2 => (pB_g14_6_2, pT_g14_6_2)
  | 11 => (pB_g14_6_11, pT_g14_6_11)
  | 13 => (pB_g14_6_13, pT_g14_6_13)
  | 17 => (pB_g14_6_17, pT_g14_6_17)
  | 39 => (pB_g14_6_39, pT_g14_6_39)
  | 40 => (pB_g14_6_40, pT_g14_6_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_6_8_0 : statsWU 297 86 41 = (492660, 83440021, 27512597, 16880899105) := groupStats_297_86_41
private theorem hst_g14_6_8_11 : statsWU 276 74 37 = (346560, 54062999, 16693438, 10138817487) := groupStats_276_74_37
private def ivs_g14_6_8 : List AQInterval := [⟨0, 249, 3, 1011715, 1889165, 0, 0, 0⟩, ⟨11, 232, 2, 1889166, 4455412, 33138303710, 32638073209, 0⟩, ⟨11, 210, 1, 4455413, 6560000, 0, 0, 0⟩]
private def mask_g14_6_8 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492660, 83440021, 27512597, 16880899105)
  | 11 => (346560, 54062999, 16693438, 10138817487)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_8 : checkProfileCanon true 8 14 6 ivs_g14_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_8) (mask := mask_g14_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_8_0.symm | inr hi => subst hi; exact hst_g14_6_8_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_9_0 : statsWU 296 86 41 = (490728, 82866217, 27402256, 16710479317) := groupStats_296_86_41
private theorem hst_g14_6_9_11 : statsWU 275 74 37 = (345116, 53664455, 16622435, 10028819343) := groupStats_275_74_37
private def ivs_g14_6_9 : List AQInterval := [⟨0, 251, 3, 1142786, 1766304, 0, 0, 0⟩, ⟨11, 231, 2, 1766305, 4179877, 48864181020, 48179309579, 0⟩, ⟨11, 209, 1, 4179878, 6560000, 0, 0, 0⟩]
private def mask_g14_6_9 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490728, 82866217, 27402256, 16710479317)
  | 11 => (345116, 53664455, 16622435, 10028819343)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_9 : checkProfileCanon true 9 14 6 ivs_g14_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_9) (mask := mask_g14_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_9_0.symm | inr hi => subst hi; exact hst_g14_6_9_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_10_0 : statsWU 295 86 41 = (488796, 82294345, 27291915, 16541205205) := groupStats_295_86_41
private theorem hst_g14_6_10_11 : statsWU 274 74 37 = (343672, 53267355, 16551432, 9919616843) := groupStats_274_74_37
private def ivs_g14_6_10 : List AQInterval := [⟨0, 253, 3, 1273857, 1723536, 0, 0, 0⟩, ⟨11, 231, 2, 1723537, 4058214, 54911709941, 54254595934, 0⟩, ⟨11, 208, 1, 4058215, 6560000, 0, 0, 0⟩]
private def mask_g14_6_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (488796, 82294345, 27291915, 16541205205)
  | 11 => (343672, 53267355, 16551432, 9919616843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_10 : checkProfileCanon true 10 14 6 ivs_g14_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_10) (mask := mask_g14_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_10_0.symm | inr hi => subst hi; exact hst_g14_6_10_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_11_0 : statsWU 294 86 41 = (486864, 81724405, 27181574, 16373072905) := groupStats_294_86_41
private theorem hst_g14_6_11_11 : statsWU 273 74 37 = (342228, 52871699, 16480429, 9811207099) := groupStats_273_74_37
private def ivs_g14_6_11 : List AQInterval := [⟨0, 255, 3, 1404928, 1717525, 0, 0, 0⟩, ⟨11, 231, 2, 1717526, 4013633, 53644801853, 52991550329, 0⟩, ⟨11, 208, 1, 4013634, 6560000, 0, 0, 0⟩]
private def mask_g14_6_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (486864, 81724405, 27181574, 16373072905)
  | 11 => (342228, 52871699, 16480429, 9811207099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_11 : checkProfileCanon true 11 14 6 ivs_g14_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_11) (mask := mask_g14_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_11_0.symm | inr hi => subst hi; exact hst_g14_6_11_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_12_11 : statsWU 272 74 37 = (340784, 52477487, 16409426, 9703587223) := groupStats_272_74_37
private def ivs_g14_6_12 : List AQInterval := [⟨11, 232, 2, 1535999, 3747762, 71913248060, 70907489885, 0⟩, ⟨11, 206, 1, 3747763, 6560000, 132416522875, 132284306553, 0⟩]
private def mask_g14_6_12 (i : Nat) : Bool := (i == 11)
private def pSt_g14_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340784, 52477487, 16409426, 9703587223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_12 : checkProfileCanon true 12 14 6 ivs_g14_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_12) (mask := mask_g14_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_12_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_13_11 : statsWU 271 74 37 = (339340, 52084719, 16338423, 9596754327) := groupStats_271_74_37
private def ivs_g14_6_13 : List AQInterval := [⟨11, 234, 2, 1667070, 4033249, 57000043506, 56369149429, 0⟩, ⟨11, 208, 1, 4033250, 6560000, 91469272278, 91348647558, 0⟩]
private def mask_g14_6_13 (i : Nat) : Bool := (i == 11)
private def pSt_g14_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339340, 52084719, 16338423, 9596754327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_13 : checkProfileCanon true 13 14 6 ivs_g14_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_13) (mask := mask_g14_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_13_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_14_11 : statsWU 270 74 37 = (337896, 51693395, 16267420, 9490705523) := groupStats_270_74_37
private def ivs_g14_6_14 : List AQInterval := [⟨11, 237, 2, 1798141, 4248421, 49776264468, 49060177782, 0⟩, ⟨11, 209, 1, 4248422, 6560000, 70280517489, 70168402487, 0⟩]
private def mask_g14_6_14 (i : Nat) : Bool := (i == 11)
private def pSt_g14_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337896, 51693395, 16267420, 9490705523)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_14 : checkProfileCanon true 14 14 6 ivs_g14_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_14) (mask := mask_g14_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_14_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_15_11 : statsWU 269 74 37 = (336452, 51303515, 16196417, 9385437923) := groupStats_269_74_37
private def ivs_g14_6_15 : List AQInterval := [⟨11, 239, 2, 1929212, 4434637, 40199517257, 39646875730, 0⟩, ⟨11, 210, 1, 4434638, 6560000, 54647311082, 54539201525, 0⟩]
private def mask_g14_6_15 (i : Nat) : Bool := (i == 11)
private def pSt_g14_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336452, 51303515, 16196417, 9385437923)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_15 : checkProfileCanon true 15 14 6 ivs_g14_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_15) (mask := mask_g14_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_15_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_16_11 : statsWU 268 74 37 = (335008, 50915079, 16125414, 9280948639) := groupStats_268_74_37
private def ivs_g14_6_16 : List AQInterval := [⟨11, 241, 2, 2060283, 4597954, 31866961750, 31362295407, 0⟩, ⟨11, 211, 1, 4597955, 6560000, 44279685092, 44171673500, 0⟩]
private def mask_g14_6_16 (i : Nat) : Bool := (i == 11)
private def pSt_g14_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335008, 50915079, 16125414, 9280948639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_16 : checkProfileCanon true 16 14 6 ivs_g14_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_16) (mask := mask_g14_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_16_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_17_11 : statsWU 267 74 37 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_37
private def ivs_g14_6_17 : List AQInterval := [⟨11, 242, 2, 2191354, 4740926, 20735564983, 20272901958, 0⟩, ⟨11, 212, 1, 4740927, 6560000, 38513113362, 38402039875, 0⟩]
private def mask_g14_6_17 (i : Nat) : Bool := (i == 11)
private def pSt_g14_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_17 : checkProfileCanon true 17 14 6 ivs_g14_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_17) (mask := mask_g14_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_17_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_18_2 : statsWU 282 79 37 = (397879, 63734987, 20403511, 12229835583) := groupStats_282_79_37
private def ivs_g14_6_18 : List AQInterval := [⟨2, 251, 2, 2322425, 4394171, 119659103754, 118207244540, 0⟩, ⟨2, 226, 1, 4394172, 6560000, 292349045775, 292060415424, 0⟩]
private def mask_g14_6_18 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397879, 63734987, 20403511, 12229835583)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_18 : checkProfileCanon true 18 14 6 ivs_g14_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_18) (mask := mask_g14_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_18_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_19_2 : statsWU 281 79 37 = (396245, 63274199, 20317878, 12099893367) := groupStats_281_79_37
private def ivs_g14_6_19 : List AQInterval := [⟨2, 254, 2, 2453496, 4670030, 100567799252, 99780105491, 0⟩, ⟨2, 277, 2, 4670031, 6560000, 0, 0, 0⟩]
private def mask_g14_6_19 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396245, 63274199, 20317878, 12099893367)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_19 : checkProfileCanon true 19 14 6 ivs_g14_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_19) (mask := mask_g14_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_19_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_20_2 : statsWU 280 79 37 = (394611, 62815045, 20232245, 11970871093) := groupStats_280_79_37
private def ivs_g14_6_20 : List AQInterval := [⟨2, 257, 2, 2584567, 4884243, 87625548506, 86926892032, 0⟩, ⟨2, 279, 2, 4884244, 6560000, 0, 0, 0⟩]
private def mask_g14_6_20 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394611, 62815045, 20232245, 11970871093)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_20 : checkProfileCanon true 20 14 6 ivs_g14_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_20) (mask := mask_g14_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_20_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_21_2 : statsWU 279 79 37 = (392977, 62357525, 20146612, 11842765493) := groupStats_279_79_37
private def ivs_g14_6_21 : List AQInterval := [⟨2, 259, 2, 2715638, 5070587, 70269544028, 69644787906, 0⟩, ⟨2, 225, 1, 5070588, 6560000, 217610735317, 217426025978, 0⟩]
private def mask_g14_6_21 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392977, 62357525, 20146612, 11842765493)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_21 : checkProfileCanon true 21 14 6 ivs_g14_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_21) (mask := mask_g14_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_21_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_22_2 : statsWU 278 79 37 = (391343, 61901639, 20060979, 11715573299) := groupStats_278_79_37
private def ivs_g14_6_22 : List AQInterval := [⟨2, 261, 2, 2846709, 5236420, 54943685662, 54334879164, 0⟩, ⟨2, 226, 1, 5236421, 6560000, 193625014886, 193447928931, 0⟩]
private def mask_g14_6_22 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391343, 61901639, 20060979, 11715573299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_22 : checkProfileCanon true 22 14 6 ivs_g14_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_22) (mask := mask_g14_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_22_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_23_2 : statsWU 277 79 37 = (389709, 61447387, 19975346, 11589291243) := groupStats_277_79_37
private def ivs_g14_6_23 : List AQInterval := [⟨2, 263, 2, 2977780, 5385327, 41265160926, 40712049348, 0⟩, ⟨2, 227, 1, 5385328, 6560000, 175668757237, 175495762676, 0⟩]
private def mask_g14_6_23 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389709, 61447387, 19975346, 11589291243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_23 : checkProfileCanon true 23 14 6 ivs_g14_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_23) (mask := mask_g14_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_23_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_24_2 : statsWU 276 79 37 = (388075, 60994769, 19889713, 11463916057) := groupStats_276_79_37
private def ivs_g14_6_24 : List AQInterval := [⟨2, 264, 2, 3108851, 5523506, 21641451797, 21136577063, 0⟩, ⟨2, 227, 1, 5523507, 6560000, 175216523313, 175043384420, 0⟩]
private def mask_g14_6_24 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388075, 60994769, 19889713, 11463916057)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_24 : checkProfileCanon true 24 14 6 ivs_g14_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_24) (mask := mask_g14_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_24_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_25_2 : statsWU 275 79 37 = (386441, 60543785, 19804080, 11339444473) := groupStats_275_79_37
private def ivs_g14_6_25 : List AQInterval := [⟨2, 266, 2, 3239922, 5649055, 10239809339, 9726235130, 0⟩, ⟨2, 228, 1, 5649056, 6560000, 161442899383, 161267340635, 0⟩]
private def mask_g14_6_25 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386441, 60543785, 19804080, 11339444473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_25 : checkProfileCanon true 25 14 6 ivs_g14_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_25) (mask := mask_g14_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_25_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_26_2 : statsWU 274 79 37 = (384807, 60094435, 19718447, 11215873223) := groupStats_274_79_37
private def ivs_g14_6_26 : List AQInterval := [⟨2, 268, 2, 3370993, 5753830, 514314748, 52986748, 0⟩, ⟨2, 229, 1, 5753831, 6560000, 152226969860, 152047520103, 0⟩]
private def mask_g14_6_26 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384807, 60094435, 19718447, 11215873223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_26 : checkProfileCanon true 26 14 6 ivs_g14_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_26) (mask := mask_g14_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_26_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_27_2 : statsWU 273 79 37 = (383173, 59646719, 19632814, 11093199039) := groupStats_273_79_37
private def ivs_g14_6_27 : List AQInterval := [⟨2, 271, 2, 3502064, 5801223, 486139707, 31228959, 0⟩, ⟨2, 229, 1, 5801224, 6560000, 170490659834, 170293225791, 0⟩]
private def mask_g14_6_27 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383173, 59646719, 19632814, 11093199039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_27 : checkProfileCanon true 27 14 6 ivs_g14_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_27) (mask := mask_g14_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_27_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_28_2 : statsWU 272 79 37 = (381539, 59200637, 19547181, 10971418653) := groupStats_272_79_37
private def ivs_g14_6_28 : List AQInterval := [⟨2, 273, 2, 3633135, 5741311, 0, 0, 0⟩, ⟨2, 230, 1, 5741312, 6560000, 212742938013, 212413708856, 0⟩]
private def mask_g14_6_28 (i : Nat) : Bool := (i == 2)
private def pSt_g14_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381539, 59200637, 19547181, 10971418653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_28 : checkProfileCanon true 28 14 6 ivs_g14_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_28) (mask := mask_g14_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_2.symm)
    (by intro i hi; unfold mask_g14_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_28_2.symm)
    (by decide +kernel)

private theorem hst_g14_6_29_0 : statsWU 276 86 41 = (452088, 71795857, 25195436, 13537536397) := groupStats_276_86_41
private def ivs_g14_6_29 : List AQInterval := [⟨0, 273, 2, 3764206, 5987975, 40613753680, 40008846033, 0⟩, ⟨0, 279, 2, 5987976, 6560000, 0, 0, 0⟩]
private def mask_g14_6_29 (i : Nat) : Bool := (i == 0)
private def pSt_g14_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (452088, 71795857, 25195436, 13537536397)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_29 : checkProfileCanon true 29 14 6 ivs_g14_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_29) (mask := mask_g14_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_0.symm)
    (by intro i hi; unfold mask_g14_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_29_0.symm)
    (by decide +kernel)

private theorem hst_g14_6_30_0 : statsWU 275 86 41 = (450156, 71262625, 25085095, 13390364365) := groupStats_275_86_41
private def ivs_g14_6_30 : List AQInterval := [⟨0, 275, 2, 3895277, 6154464, 22414598555, 21817977689, 0⟩, ⟨0, 280, 2, 6154465, 6560000, 0, 0, 0⟩]
private def mask_g14_6_30 (i : Nat) : Bool := (i == 0)
private def pSt_g14_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450156, 71262625, 25085095, 13390364365)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_30 : checkProfileCanon true 30 14 6 ivs_g14_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_30) (mask := mask_g14_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_0.symm)
    (by intro i hi; unfold mask_g14_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_30_0.symm)
    (by decide +kernel)

private theorem hst_g14_6_31_0 : statsWU 274 86 41 = (448224, 70731325, 24974754, 13244256865) := groupStats_274_86_41
private def ivs_g14_6_31 : List AQInterval := [⟨0, 277, 2, 4026348, 6300696, 6549780811, 5936560081, 0⟩, ⟨0, 282, 2, 6300697, 6560000, 0, 0, 0⟩]
private def mask_g14_6_31 (i : Nat) : Bool := (i == 0)
private def pSt_g14_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448224, 70731325, 24974754, 13244256865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_31 : checkProfileCanon true 31 14 6 ivs_g14_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_31) (mask := mask_g14_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_0.symm)
    (by intro i hi; unfold mask_g14_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_31_0.symm)
    (by decide +kernel)

private theorem hst_g14_6_32_0 : statsWU 273 86 41 = (446292, 70201957, 24864413, 13099210033) := groupStats_273_86_41
private def ivs_g14_6_32 : List AQInterval := [⟨0, 280, 2, 4157419, 6413308, 1416853842, 874552953, 0⟩, ⟨0, 284, 2, 6413309, 6560000, 0, 0, 0⟩]
private def mask_g14_6_32 (i : Nat) : Bool := (i == 0)
private def pSt_g14_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446292, 70201957, 24864413, 13099210033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_32 : checkProfileCanon true 32 14 6 ivs_g14_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_32) (mask := mask_g14_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_0.symm)
    (by intro i hi; unfold mask_g14_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_32_0.symm)
    (by decide +kernel)

private theorem hst_g14_6_33_0 : statsWU 272 86 41 = (444360, 69674521, 24754072, 12955220005) := groupStats_272_86_41
private def ivs_g14_6_33 : List AQInterval := [⟨0, 283, 2, 4288490, 6450950, 0, 0, 0⟩, ⟨0, 237, 1, 6450951, 6560000, 184243299717, 183965356735, 0⟩]
private def mask_g14_6_33 (i : Nat) : Bool := (i == 0)
private def pSt_g14_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444360, 69674521, 24754072, 12955220005)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_33 : checkProfileCanon true 33 14 6 ivs_g14_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_33) (mask := mask_g14_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_0.symm)
    (by intro i hi; unfold mask_g14_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_33_0.symm)
    (by decide +kernel)

private theorem hst_g14_6_34_0 : statsWU 271 86 41 = (442428, 69149017, 24643731, 12812282917) := groupStats_271_86_41
private def ivs_g14_6_34 : List AQInterval := [⟨0, 284, 2, 4419561, 6322455, 0, 0, 0⟩, ⟨0, 239, 1, 6322456, 6560000, 242879436473, 242322752034, 0⟩]
private def mask_g14_6_34 (i : Nat) : Bool := (i == 0)
private def pSt_g14_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442428, 69149017, 24643731, 12812282917)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_34 : checkProfileCanon true 34 14 6 ivs_g14_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_34) (mask := mask_g14_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_0.symm)
    (by intro i hi; unfold mask_g14_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_34_0.symm)
    (by decide +kernel)

private theorem hst_g14_6_35_0 : statsWU 270 86 41 = (440496, 68625445, 24533390, 12670394905) := groupStats_270_86_41
private theorem hst_g14_6_35_11 : statsWU 249 74 37 = (307572, 43809155, 14776357, 7439691243) := groupStats_249_74_37
private def ivs_g14_6_35 : List AQInterval := [⟨0, 280, 2, 4550632, 6013889, 0, 0, 0⟩, ⟨11, 222, 1, 6013890, 6560000, 77482479691, 77170187189, 0⟩]
private def mask_g14_6_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440496, 68625445, 24533390, 12670394905)
  | 11 => (307572, 43809155, 14776357, 7439691243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_35 : checkProfileCanon true 35 14 6 ivs_g14_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_35) (mask := mask_g14_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_11.symm)
    (by intro i hi; unfold mask_g14_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_35_0.symm | inr hi => subst hi; exact hst_g14_6_35_11.symm)
    (by decide +kernel)

private theorem hst_g14_6_36_0 : statsWU 269 86 41 = (438564, 68103805, 24423049, 12529552105) := groupStats_269_86_41
private theorem hst_g14_6_36_1 : statsWU 174 57 25 = (125697, 12663794, 4599010, 1509862354) := groupStats_174_57_25
private def ivs_g14_6_36 : List AQInterval := [⟨0, 279, 2, 4681703, 5511836, 0, 0, 0⟩, ⟨1, 176, 1, 5511837, 6560000, 0, 0, 0⟩]
private def mask_g14_6_36 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438564, 68103805, 24423049, 12529552105)
  | 1 => (125697, 12663794, 4599010, 1509862354)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_36 : checkProfileCanon true 36 14 6 ivs_g14_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_36) (mask := mask_g14_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_1.symm)
    (by intro i hi; unfold mask_g14_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_36_0.symm | inr hi => subst hi; exact hst_g14_6_36_1.symm)
    (by decide +kernel)

private theorem hst_g14_6_37_0 : statsWU 268 86 41 = (436632, 67584097, 24312708, 12389750653) := groupStats_268_86_41
private theorem hst_g14_6_37_1 : statsWU 173 57 25 = (124839, 12514502, 4566757, 1483885546) := groupStats_173_57_25
private def ivs_g14_6_37 : List AQInterval := [⟨0, 281, 2, 4812774, 5324559, 0, 0, 0⟩, ⟨1, 178, 1, 5324560, 6560000, 12603856814, 12487696936, 0⟩]
private def mask_g14_6_37 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436632, 67584097, 24312708, 12389750653)
  | 1 => (124839, 12514502, 4566757, 1483885546)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_37 : checkProfileCanon true 37 14 6 ivs_g14_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_37) (mask := mask_g14_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_1.symm)
    (by intro i hi; unfold mask_g14_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_37_0.symm | inr hi => subst hi; exact hst_g14_6_37_1.symm)
    (by decide +kernel)

private theorem hst_g14_6_38_0 : statsWU 267 86 41 = (434700, 67066321, 24202367, 12250986685) := groupStats_267_86_41
private theorem hst_g14_6_38_13 : statsWU 179 49 22 = (100142, 10154270, 3169952, 1236867688) := groupStats_179_49_22
private def ivs_g14_6_38 : List AQInterval := [⟨0, 283, 2, 4943845, 5268053, 0, 0, 0⟩, ⟨13, 183, 1, 5268054, 6560000, 0, 0, 0⟩]
private def mask_g14_6_38 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g14_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (434700, 67066321, 24202367, 12250986685)
  | 13 => (100142, 10154270, 3169952, 1236867688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_38 : checkProfileCanon true 38 14 6 ivs_g14_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_38) (mask := mask_g14_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_13.symm)
    (by intro i hi; unfold mask_g14_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_38_0.symm | inr hi => subst hi; exact hst_g14_6_38_13.symm)
    (by decide +kernel)

private theorem hst_g14_6_39_0 : statsWU 266 86 41 = (432768, 66550477, 24092026, 12113256337) := groupStats_266_86_41
private theorem hst_g14_6_39_13 : statsWU 178 49 22 = (99498, 10038994, 3149114, 1216233284) := groupStats_178_49_22
private def ivs_g14_6_39 : List AQInterval := [⟨0, 285, 2, 5074916, 5262501, 0, 0, 0⟩, ⟨13, 186, 1, 5262502, 6560000, 3300256915, 3193025270, 0⟩]
private def mask_g14_6_39 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g14_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (432768, 66550477, 24092026, 12113256337)
  | 13 => (99498, 10038994, 3149114, 1216233284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_39 : checkProfileCanon true 39 14 6 ivs_g14_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_39) (mask := mask_g14_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_13.symm)
    (by intro i hi; unfold mask_g14_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_39_0.symm | inr hi => subst hi; exact hst_g14_6_39_13.symm)
    (by decide +kernel)

private theorem hst_g14_6_40_1 : statsWU 170 57 25 = (122265, 12071774, 4469998, 1407734614) := groupStats_170_57_25
private theorem hst_g14_6_40_39 : statsWU 263 98 48 = (537285, 83295835, 33966555, 15094488955) := groupStats_263_98_48
private def ivs_g14_6_40 : List AQInterval := [⟨39, 291, 2, 5205987, 6132939, 0, 0, 0⟩, ⟨1, 178, 1, 6132940, 6560000, 0, 0, 0⟩]
private def mask_g14_6_40 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (122265, 12071774, 4469998, 1407734614)
  | 39 => (537285, 83295835, 33966555, 15094488955)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_40 : checkProfileCanon true 40 14 6 ivs_g14_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_40) (mask := mask_g14_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_1.symm | inr hi => subst hi; exact hpT_g14_6_39.symm)
    (by intro i hi; unfold mask_g14_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_40_1.symm | inr hi => subst hi; exact hst_g14_6_40_39.symm)
    (by decide +kernel)

private theorem hst_g14_6_41_1 : statsWU 169 57 25 = (121407, 11925914, 4437745, 1382938414) := groupStats_169_57_25
private theorem hst_g14_6_41_39 : statsWU 262 98 48 = (534786, 82638598, 33803728, 14921635624) := groupStats_262_98_48
private def ivs_g14_6_41 : List AQInterval := [⟨39, 291, 2, 5337058, 6076213, 0, 0, 0⟩, ⟨1, 179, 1, 6076214, 6560000, 0, 0, 0⟩]
private def mask_g14_6_41 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (121407, 11925914, 4437745, 1382938414)
  | 39 => (534786, 82638598, 33803728, 14921635624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_41 : checkProfileCanon true 41 14 6 ivs_g14_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_41) (mask := mask_g14_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_1.symm | inr hi => subst hi; exact hpT_g14_6_39.symm)
    (by intro i hi; unfold mask_g14_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_41_1.symm | inr hi => subst hi; exact hst_g14_6_41_39.symm)
    (by decide +kernel)

private theorem hst_g14_6_42_1 : statsWU 168 57 25 = (120549, 11780912, 4405492, 1358433076) := groupStats_168_57_25
private theorem hst_g14_6_42_40 : statsWU 261 104 51 = (589680, 91627614, 39466128, 16541912322) := groupStats_261_104_51
private def ivs_g14_6_42 : List AQInterval := [⟨40, 292, 2, 5468129, 6352377, 0, 0, 0⟩, ⟨1, 179, 1, 6352378, 6560000, 0, 0, 0⟩]
private def mask_g14_6_42 (i : Nat) : Bool := (i == 1) || ((i == 40))
private def pSt_g14_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (120549, 11780912, 4405492, 1358433076)
  | 40 => (589680, 91627614, 39466128, 16541912322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_42 : checkProfileCanon true 42 14 6 ivs_g14_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_42) (mask := mask_g14_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_1.symm | inr hi => subst hi; exact hpT_g14_6_40.symm)
    (by intro i hi; unfold mask_g14_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_42_1.symm | inr hi => subst hi; exact hst_g14_6_42_40.symm)
    (by decide +kernel)

private theorem hst_g14_6_43_17 : statsWU 174 54 25 = (115440, 11550565, 4024670, 1373968505) := groupStats_174_54_25
private def ivs_g14_6_43 : List AQInterval := [⟨17, 189, 1, 5599200, 6560000, 13534138372, 13369304855, 0⟩]
private def mask_g14_6_43 (i : Nat) : Bool := (i == 17)
private def pSt_g14_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (115440, 11550565, 4024670, 1373968505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_43 : checkProfileCanon true 43 14 6 ivs_g14_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_43) (mask := mask_g14_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_17.symm)
    (by intro i hi; unfold mask_g14_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_43_17.symm)
    (by decide +kernel)

private theorem hst_g14_6_44_1 : statsWU 166 57 25 = (118833, 11493482, 4340986, 1310288122) := groupStats_166_57_25
private def ivs_g14_6_44 : List AQInterval := [⟨1, 186, 1, 5730271, 6560000, 11853373130, 11733712410, 0⟩]
private def mask_g14_6_44 (i : Nat) : Bool := (i == 1)
private def pSt_g14_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (118833, 11493482, 4340986, 1310288122)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_44 : checkProfileCanon true 44 14 6 ivs_g14_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_44) (mask := mask_g14_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_1.symm)
    (by intro i hi; unfold mask_g14_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_44_1.symm)
    (by decide +kernel)

private theorem hst_g14_6_45_1 : statsWU 165 57 25 = (117975, 11351054, 4308733, 1286645074) := groupStats_165_57_25
private def ivs_g14_6_45 : List AQInterval := [⟨1, 185, 1, 5861342, 6560000, 7912594189, 7727847150, 0⟩]
private def mask_g14_6_45 (i : Nat) : Bool := (i == 1)
private def pSt_g14_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (117975, 11351054, 4308733, 1286645074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_45 : checkProfileCanon true 45 14 6 ivs_g14_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_45) (mask := mask_g14_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_1.symm)
    (by intro i hi; unfold mask_g14_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_45_1.symm)
    (by decide +kernel)

private theorem hst_g14_6_46_1 : statsWU 164 57 25 = (117117, 11209484, 4276480, 1263286024) := groupStats_164_57_25
private def ivs_g14_6_46 : List AQInterval := [⟨1, 185, 1, 5992413, 6560000, 2697534566, 2617436508, 0⟩]
private def mask_g14_6_46 (i : Nat) : Bool := (i == 1)
private def pSt_g14_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (117117, 11209484, 4276480, 1263286024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_46 : checkProfileCanon true 46 14 6 ivs_g14_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_46) (mask := mask_g14_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_6_1.symm)
    (by intro i hi; unfold mask_g14_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_6_46_1.symm)
    (by decide +kernel)

theorem groupHi_14_6_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g14_6_8, hpr_g14_6_8⟩
  | 9 => exact ⟨ivs_g14_6_9, hpr_g14_6_9⟩
  | 10 => exact ⟨ivs_g14_6_10, hpr_g14_6_10⟩
  | 11 => exact ⟨ivs_g14_6_11, hpr_g14_6_11⟩
  | 12 => exact ⟨ivs_g14_6_12, hpr_g14_6_12⟩
  | 13 => exact ⟨ivs_g14_6_13, hpr_g14_6_13⟩
  | 14 => exact ⟨ivs_g14_6_14, hpr_g14_6_14⟩
  | 15 => exact ⟨ivs_g14_6_15, hpr_g14_6_15⟩
  | 16 => exact ⟨ivs_g14_6_16, hpr_g14_6_16⟩
  | 17 => exact ⟨ivs_g14_6_17, hpr_g14_6_17⟩
  | 18 => exact ⟨ivs_g14_6_18, hpr_g14_6_18⟩
  | 19 => exact ⟨ivs_g14_6_19, hpr_g14_6_19⟩
  | 20 => exact ⟨ivs_g14_6_20, hpr_g14_6_20⟩
  | 21 => exact ⟨ivs_g14_6_21, hpr_g14_6_21⟩
  | 22 => exact ⟨ivs_g14_6_22, hpr_g14_6_22⟩
  | 23 => exact ⟨ivs_g14_6_23, hpr_g14_6_23⟩
  | 24 => exact ⟨ivs_g14_6_24, hpr_g14_6_24⟩
  | 25 => exact ⟨ivs_g14_6_25, hpr_g14_6_25⟩
  | 26 => exact ⟨ivs_g14_6_26, hpr_g14_6_26⟩
  | 27 => exact ⟨ivs_g14_6_27, hpr_g14_6_27⟩
  | 28 => exact ⟨ivs_g14_6_28, hpr_g14_6_28⟩
  | 29 => exact ⟨ivs_g14_6_29, hpr_g14_6_29⟩
  | 30 => exact ⟨ivs_g14_6_30, hpr_g14_6_30⟩
  | 31 => exact ⟨ivs_g14_6_31, hpr_g14_6_31⟩
  | 32 => exact ⟨ivs_g14_6_32, hpr_g14_6_32⟩
  | 33 => exact ⟨ivs_g14_6_33, hpr_g14_6_33⟩
  | 34 => exact ⟨ivs_g14_6_34, hpr_g14_6_34⟩
  | 35 => exact ⟨ivs_g14_6_35, hpr_g14_6_35⟩
  | 36 => exact ⟨ivs_g14_6_36, hpr_g14_6_36⟩
  | 37 => exact ⟨ivs_g14_6_37, hpr_g14_6_37⟩
  | 38 => exact ⟨ivs_g14_6_38, hpr_g14_6_38⟩
  | 39 => exact ⟨ivs_g14_6_39, hpr_g14_6_39⟩
  | 40 => exact ⟨ivs_g14_6_40, hpr_g14_6_40⟩
  | 41 => exact ⟨ivs_g14_6_41, hpr_g14_6_41⟩
  | 42 => exact ⟨ivs_g14_6_42, hpr_g14_6_42⟩
  | 43 => exact ⟨ivs_g14_6_43, hpr_g14_6_43⟩
  | 44 => exact ⟨ivs_g14_6_44, hpr_g14_6_44⟩
  | 45 => exact ⟨ivs_g14_6_45, hpr_g14_6_45⟩
  | 46 => exact ⟨ivs_g14_6_46, hpr_g14_6_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
