import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g14_5_0 := baseRank_86_42
private abbrev pT_g14_5_0 := tailRank_86_42
private theorem hpT_g14_5_0 : buildWUTables 86 42 = (pB_g14_5_0, pT_g14_5_0) := rank_eq_86_42
private abbrev pB_g14_5_1 := baseRank_57_26
private abbrev pT_g14_5_1 := tailRank_57_26
private theorem hpT_g14_5_1 : buildWUTables 57 26 = (pB_g14_5_1, pT_g14_5_1) := rank_eq_57_26
private abbrev pB_g14_5_2 := baseRank_79_38
private abbrev pT_g14_5_2 := tailRank_79_38
private theorem hpT_g14_5_2 : buildWUTables 79 38 = (pB_g14_5_2, pT_g14_5_2) := rank_eq_79_38
private abbrev pB_g14_5_11 := baseRank_74_38
private abbrev pT_g14_5_11 := tailRank_74_38
private theorem hpT_g14_5_11 : buildWUTables 74 38 = (pB_g14_5_11, pT_g14_5_11) := rank_eq_74_38
private abbrev pB_g14_5_13 := baseRank_49_23
private abbrev pT_g14_5_13 := tailRank_49_23
private theorem hpT_g14_5_13 : buildWUTables 49 23 = (pB_g14_5_13, pT_g14_5_13) := rank_eq_49_23
private abbrev pB_g14_5_17 := baseRank_54_26
private abbrev pT_g14_5_17 := tailRank_54_26
private theorem hpT_g14_5_17 : buildWUTables 54 26 = (pB_g14_5_17, pT_g14_5_17) := rank_eq_54_26
private abbrev pB_g14_5_39 := baseRank_98_49
private abbrev pT_g14_5_39 := tailRank_98_49
private theorem hpT_g14_5_39 : buildWUTables 98 49 = (pB_g14_5_39, pT_g14_5_39) := rank_eq_98_49
private abbrev pB_g14_5_40 := baseRank_104_52
private abbrev pT_g14_5_40 := tailRank_104_52
private theorem hpT_g14_5_40 : buildWUTables 104 52 = (pB_g14_5_40, pT_g14_5_40) := rank_eq_104_52
private def pTbl_g14_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g14_5_0, pT_g14_5_0)
  | 1 => (pB_g14_5_1, pT_g14_5_1)
  | 2 => (pB_g14_5_2, pT_g14_5_2)
  | 11 => (pB_g14_5_11, pT_g14_5_11)
  | 13 => (pB_g14_5_13, pT_g14_5_13)
  | 17 => (pB_g14_5_17, pT_g14_5_17)
  | 39 => (pB_g14_5_39, pT_g14_5_39)
  | 40 => (pB_g14_5_40, pT_g14_5_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_5_9_0 : statsWU 296 86 42 = (491490, 82995375, 27467024, 16736468385) := groupStats_296_86_42
private theorem hst_g14_5_9_11 : statsWU 275 74 38 = (345116, 53664455, 16622435, 10028819343) := groupStats_275_74_38
private def ivs_g14_5_9 : List AQInterval := [⟨0, 251, 3, 1142786, 1852672, 0, 0, 0⟩, ⟨11, 232, 2, 1852673, 4334463, 40600125554, 40018332154, 0⟩, ⟨11, 210, 1, 4334464, 6560000, 0, 0, 0⟩]
private def mask_g14_5_9 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491490, 82995375, 27467024, 16736468385)
  | 11 => (345116, 53664455, 16622435, 10028819343)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_9 : checkProfileCanon true 9 14 5 ivs_g14_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_9) (mask := mask_g14_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_9_0.symm | inr hi => subst hi; exact hst_g14_5_9_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_10_0 : statsWU 295 86 42 = (489555, 82422615, 27356428, 16566931425) := groupStats_295_86_42
private theorem hst_g14_5_10_11 : statsWU 274 74 38 = (343672, 53267355, 16551432, 9919616843) := groupStats_274_74_38
private def ivs_g14_5_10 : List AQInterval := [⟨0, 253, 3, 1273857, 1786005, 0, 0, 0⟩, ⟨11, 231, 2, 1786006, 4166518, 45269893874, 44616118842, 0⟩, ⟨11, 209, 1, 4166519, 6560000, 0, 0, 0⟩]
private def mask_g14_5_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (489555, 82422615, 27356428, 16566931425)
  | 11 => (343672, 53267355, 16551432, 9919616843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_10 : checkProfileCanon true 10 14 5 ivs_g14_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_10) (mask := mask_g14_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_10_0.symm | inr hi => subst hi; exact hst_g14_5_10_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_11_0 : statsWU 294 86 42 = (487620, 81851790, 27245832, 16398538050) := groupStats_294_86_42
private theorem hst_g14_5_11_11 : statsWU 273 74 38 = (342228, 52871699, 16480429, 9811207099) := groupStats_273_74_38
private def ivs_g14_5_11 : List AQInterval := [⟨0, 255, 3, 1404928, 1768163, 0, 0, 0⟩, ⟨11, 232, 2, 1768164, 4103966, 51704551330, 51015595085, 0⟩, ⟨11, 208, 1, 4103967, 6560000, 0, 0, 0⟩]
private def mask_g14_5_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (487620, 81851790, 27245832, 16398538050)
  | 11 => (342228, 52871699, 16480429, 9811207099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_11 : checkProfileCanon true 11 14 5 ivs_g14_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_11) (mask := mask_g14_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_11_0.symm | inr hi => subst hi; exact hst_g14_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_12_11 : statsWU 272 74 38 = (340784, 52477487, 16409426, 9703587223) := groupStats_272_74_38
private def ivs_g14_5_12 : List AQInterval := [⟨11, 232, 2, 1535999, 3747762, 71913248060, 70907489885, 0⟩, ⟨11, 206, 1, 3747763, 6560000, 132416522875, 132284306553, 0⟩]
private def mask_g14_5_12 (i : Nat) : Bool := (i == 11)
private def pSt_g14_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340784, 52477487, 16409426, 9703587223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_12 : checkProfileCanon true 12 14 5 ivs_g14_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_12) (mask := mask_g14_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_13_11 : statsWU 271 74 38 = (339340, 52084719, 16338423, 9596754327) := groupStats_271_74_38
private def ivs_g14_5_13 : List AQInterval := [⟨11, 234, 2, 1667070, 4033249, 57000043506, 56369149429, 0⟩, ⟨11, 208, 1, 4033250, 6560000, 91469272278, 91348647558, 0⟩]
private def mask_g14_5_13 (i : Nat) : Bool := (i == 11)
private def pSt_g14_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339340, 52084719, 16338423, 9596754327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_13 : checkProfileCanon true 13 14 5 ivs_g14_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_13) (mask := mask_g14_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_14_11 : statsWU 270 74 38 = (337896, 51693395, 16267420, 9490705523) := groupStats_270_74_38
private def ivs_g14_5_14 : List AQInterval := [⟨11, 237, 2, 1798141, 4248421, 49776264468, 49060177782, 0⟩, ⟨11, 209, 1, 4248422, 6560000, 70280517489, 70168402487, 0⟩]
private def mask_g14_5_14 (i : Nat) : Bool := (i == 11)
private def pSt_g14_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337896, 51693395, 16267420, 9490705523)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_14 : checkProfileCanon true 14 14 5 ivs_g14_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_14) (mask := mask_g14_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_14_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_15_11 : statsWU 269 74 38 = (336452, 51303515, 16196417, 9385437923) := groupStats_269_74_38
private def ivs_g14_5_15 : List AQInterval := [⟨11, 239, 2, 1929212, 4434637, 40199517257, 39646875730, 0⟩, ⟨11, 210, 1, 4434638, 6560000, 54647311082, 54539201525, 0⟩]
private def mask_g14_5_15 (i : Nat) : Bool := (i == 11)
private def pSt_g14_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336452, 51303515, 16196417, 9385437923)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_15 : checkProfileCanon true 15 14 5 ivs_g14_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_15) (mask := mask_g14_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_15_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_16_11 : statsWU 268 74 38 = (335008, 50915079, 16125414, 9280948639) := groupStats_268_74_38
private def ivs_g14_5_16 : List AQInterval := [⟨11, 241, 2, 2060283, 4597954, 31866961750, 31362295407, 0⟩, ⟨11, 211, 1, 4597955, 6560000, 44279685092, 44171673500, 0⟩]
private def mask_g14_5_16 (i : Nat) : Bool := (i == 11)
private def pSt_g14_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335008, 50915079, 16125414, 9280948639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_16 : checkProfileCanon true 16 14 5 ivs_g14_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_16) (mask := mask_g14_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_16_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_17_11 : statsWU 267 74 38 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_38
private def ivs_g14_5_17 : List AQInterval := [⟨11, 242, 2, 2191354, 4740926, 20735564983, 20272901958, 0⟩, ⟨11, 212, 1, 4740927, 6560000, 38513113362, 38402039875, 0⟩]
private def mask_g14_5_17 (i : Nat) : Bool := (i == 11)
private def pSt_g14_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_17 : checkProfileCanon true 17 14 5 ivs_g14_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_17) (mask := mask_g14_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_17_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_18_2 : statsWU 282 79 38 = (398853, 63891555, 20478991, 12259816569) := groupStats_282_79_38
private def ivs_g14_5_18 : List AQInterval := [⟨2, 249, 2, 2322425, 4168984, 137026725698, 135578666098, 0⟩, ⟨2, 273, 2, 4168985, 6510236, 0, 0, 0⟩, ⟨2, 275, 2, 6510237, 6560000, 0, 0, 0⟩]
private def mask_g14_5_18 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (398853, 63891555, 20478991, 12259816569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_18 : checkProfileCanon true 18 14 5 ivs_g14_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_18) (mask := mask_g14_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_18_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_19_2 : statsWU 281 79 38 = (397215, 63429639, 20393048, 12129556257) := groupStats_281_79_38
private def ivs_g14_5_19 : List AQInterval := [⟨2, 253, 2, 2453496, 4571643, 112400384581, 111256984061, 0⟩, ⟨2, 276, 2, 4571644, 6560000, 0, 0, 0⟩]
private def mask_g14_5_19 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397215, 63429639, 20393048, 12129556257)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_19 : checkProfileCanon true 19 14 5 ivs_g14_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_19) (mask := mask_g14_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_19_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_20_2 : statsWU 280 79 38 = (395577, 62969361, 20307105, 12000218139) := groupStats_280_79_38
private def ivs_g14_5_20 : List AQInterval := [⟨2, 256, 2, 2584567, 4829197, 95113491014, 94175895942, 0⟩, ⟨2, 277, 2, 4829198, 6560000, 0, 0, 0⟩]
private def mask_g14_5_20 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395577, 62969361, 20307105, 12000218139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_20 : checkProfileCanon true 20 14 5 ivs_g14_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_20) (mask := mask_g14_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_20_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_21_2 : statsWU 279 79 38 = (393939, 62510721, 20221162, 11871798939) := groupStats_279_79_38
private def ivs_g14_5_21 : List AQInterval := [⟨2, 258, 2, 2715638, 5030375, 76184193996, 75509101116, 0⟩, ⟨2, 278, 2, 5030376, 6560000, 0, 0, 0⟩]
private def mask_g14_5_21 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393939, 62510721, 20221162, 11871798939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_21 : checkProfileCanon true 21 14 5 ivs_g14_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_21) (mask := mask_g14_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_21_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_22_2 : statsWU 278 79 38 = (392301, 62053719, 20135219, 11744295381) := groupStats_278_79_38
private def ivs_g14_5_22 : List AQInterval := [⟨2, 260, 2, 2846709, 5205742, 59914549875, 59304845842, 0⟩, ⟨2, 280, 2, 5205743, 6560000, 0, 0, 0⟩]
private def mask_g14_5_22 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392301, 62053719, 20135219, 11744295381)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_22 : checkProfileCanon true 22 14 5 ivs_g14_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_22) (mask := mask_g14_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_22_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_23_2 : statsWU 277 79 38 = (390663, 61598355, 20049276, 11617704189) := groupStats_277_79_38
private def ivs_g14_5_23 : List AQInterval := [⟨2, 262, 2, 2977780, 5365812, 45184253672, 44630154681, 0⟩, ⟨2, 226, 1, 5365813, 6560000, 201751253351, 201571650203, 0⟩]
private def mask_g14_5_23 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390663, 61598355, 20049276, 11617704189)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_23 : checkProfileCanon true 23 14 5 ivs_g14_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_23) (mask := mask_g14_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_23_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_24_2 : statsWU 276 79 38 = (389025, 61144629, 19963333, 11492022087) := groupStats_276_79_38
private def ivs_g14_5_24 : List AQInterval := [⟨2, 264, 2, 3108851, 5509657, 31992096454, 31415026919, 0⟩, ⟨2, 227, 1, 5509658, 6560000, 181691498406, 181516442154, 0⟩]
private def mask_g14_5_24 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389025, 61144629, 19963333, 11492022087)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_24 : checkProfileCanon true 24 14 5 ivs_g14_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_24) (mask := mask_g14_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_24_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_25_2 : statsWU 275 79 38 = (387387, 60692541, 19877390, 11367245799) := groupStats_275_79_38
private def ivs_g14_5_25 : List AQInterval := [⟨2, 265, 2, 3239922, 5642452, 12770008865, 12306079083, 0⟩, ⟨2, 228, 1, 5642453, 6560000, 166371254237, 166194605570, 0⟩]
private def mask_g14_5_25 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387387, 60692541, 19877390, 11367245799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_25 : checkProfileCanon true 25 14 5 ivs_g14_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_25) (mask := mask_g14_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_25_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_26_2 : statsWU 274 79 38 = (385749, 60242091, 19791447, 11243372049) := groupStats_274_79_38
private def ivs_g14_5_26 : List AQInterval := [⟨2, 267, 2, 3370993, 5762871, 1929987461, 1467037867, 0⟩, ⟨2, 229, 1, 5762872, 6560000, 153890843624, 153711761694, 0⟩]
private def mask_g14_5_26 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385749, 60242091, 19791447, 11243372049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_26 : checkProfileCanon true 26 14 5 ivs_g14_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_26) (mask := mask_g14_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_26_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_27_2 : statsWU 273 79 38 = (384111, 59793279, 19705504, 11120397561) := groupStats_273_79_38
private def ivs_g14_5_27 : List AQInterval := [⟨2, 270, 2, 3502064, 5847777, 0, 0, 0⟩, ⟨2, 229, 1, 5847778, 6560000, 163094962863, 162901466774, 0⟩]
private def mask_g14_5_27 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384111, 59793279, 19705504, 11120397561)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_27 : checkProfileCanon true 27 14 5 ivs_g14_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_27) (mask := mask_g14_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_27_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_28_2 : statsWU 272 79 38 = (382473, 59346105, 19619561, 10998319059) := groupStats_272_79_38
private def ivs_g14_5_28 : List AQInterval := [⟨2, 272, 2, 3633135, 5832435, 0, 0, 0⟩, ⟨2, 230, 1, 5832436, 6560000, 182798170143, 182560609790, 0⟩]
private def mask_g14_5_28 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382473, 59346105, 19619561, 10998319059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_28 : checkProfileCanon true 28 14 5 ivs_g14_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_28) (mask := mask_g14_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_28_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_29_2 : statsWU 271 79 38 = (380835, 58900569, 19533618, 10877133267) := groupStats_271_79_38
private def ivs_g14_5_29 : List AQInterval := [⟨2, 274, 2, 3764206, 5723082, 0, 0, 0⟩, ⟨2, 233, 1, 5723083, 6560000, 213455325180, 213131824328, 0⟩]
private def mask_g14_5_29 (i : Nat) : Bool := (i == 2)
private def pSt_g14_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380835, 58900569, 19533618, 10877133267)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_29 : checkProfileCanon true 29 14 5 ivs_g14_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_29) (mask := mask_g14_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_2.symm)
    (by intro i hi; unfold mask_g14_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_29_2.symm)
    (by decide +kernel)

private theorem hst_g14_5_30_0 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) := groupStats_275_86_42
private def ivs_g14_5_30 : List AQInterval := [⟨0, 275, 2, 3895277, 6142027, 30501593128, 29801075569, 0⟩, ⟨0, 280, 2, 6142028, 6560000, 0, 0, 0⟩]
private def mask_g14_5_30 (i : Nat) : Bool := (i == 0)
private def pSt_g14_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450855, 71373765, 25144508, 13411197975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_30 : checkProfileCanon true 30 14 5 ivs_g14_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_30) (mask := mask_g14_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_0.symm)
    (by intro i hi; unfold mask_g14_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_30_0.symm)
    (by decide +kernel)

private theorem hst_g14_5_31_0 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) := groupStats_274_86_42
private def ivs_g14_5_31 : List AQInterval := [⟨0, 277, 2, 4026348, 6291966, 14122605865, 13508445403, 0⟩, ⟨0, 281, 2, 6291967, 6560000, 0, 0, 0⟩]
private def mask_g14_5_31 (i : Nat) : Bool := (i == 0)
private def pSt_g14_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448920, 70841640, 25033912, 13264863600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_31 : checkProfileCanon true 31 14 5 ivs_g14_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_31) (mask := mask_g14_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_0.symm)
    (by intro i hi; unfold mask_g14_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_31_0.symm)
    (by decide +kernel)

private theorem hst_g14_5_32_0 : statsWU 273 86 42 = (446985, 70311450, 24923316, 13119591540) := groupStats_273_86_42
private def ivs_g14_5_32 : List AQInterval := [⟨0, 279, 2, 4157419, 6418517, 0, 0, 0⟩, ⟨0, 282, 2, 6418518, 6560000, 0, 0, 0⟩]
private def mask_g14_5_32 (i : Nat) : Bool := (i == 0)
private def pSt_g14_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446985, 70311450, 24923316, 13119591540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_32 : checkProfileCanon true 32 14 5 ivs_g14_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_32) (mask := mask_g14_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_0.symm)
    (by intro i hi; unfold mask_g14_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_32_0.symm)
    (by decide +kernel)

private theorem hst_g14_5_33_0 : statsWU 272 86 42 = (445050, 69783195, 24812720, 12975377925) := groupStats_272_86_42
private def ivs_g14_5_33 : List AQInterval := [⟨0, 282, 2, 4288490, 6477195, 0, 0, 0⟩, ⟨0, 285, 2, 6477196, 6560000, 0, 0, 0⟩]
private def mask_g14_5_33 (i : Nat) : Bool := (i == 0)
private def pSt_g14_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445050, 69783195, 24812720, 12975377925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_33 : checkProfileCanon true 33 14 5 ivs_g14_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_33) (mask := mask_g14_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_0.symm)
    (by intro i hi; unfold mask_g14_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_33_0.symm)
    (by decide +kernel)

private theorem hst_g14_5_34_0 : statsWU 271 86 42 = (443115, 69256875, 24702124, 12832218885) := groupStats_271_86_42
private def ivs_g14_5_34 : List AQInterval := [⟨0, 285, 2, 4419561, 6444784, 0, 0, 0⟩, ⟨0, 237, 1, 6444785, 6560000, 241966714473, 241312035697, 0⟩]
private def mask_g14_5_34 (i : Nat) : Bool := (i == 0)
private def pSt_g14_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443115, 69256875, 24702124, 12832218885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_34 : checkProfileCanon true 34 14 5 ivs_g14_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_34) (mask := mask_g14_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_0.symm)
    (by intro i hi; unfold mask_g14_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_34_0.symm)
    (by decide +kernel)

private theorem hst_g14_5_35_0 : statsWU 270 86 42 = (441180, 68732490, 24591528, 12690110550) := groupStats_270_86_42
private theorem hst_g14_5_35_11 : statsWU 249 74 38 = (307572, 43809155, 14776357, 7439691243) := groupStats_249_74_38
private def ivs_g14_5_35 : List AQInterval := [⟨0, 283, 2, 4550632, 6193991, 0, 0, 0⟩, ⟨11, 220, 1, 6193992, 6560000, 65240406446, 64989673660, 0⟩]
private def mask_g14_5_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441180, 68732490, 24591528, 12690110550)
  | 11 => (307572, 43809155, 14776357, 7439691243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_35 : checkProfileCanon true 35 14 5 ivs_g14_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_35) (mask := mask_g14_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_11.symm)
    (by intro i hi; unfold mask_g14_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_35_0.symm | inr hi => subst hi; exact hst_g14_5_35_11.symm)
    (by decide +kernel)

private theorem hst_g14_5_36_0 : statsWU 269 86 42 = (439245, 68210040, 24480932, 12549049050) := groupStats_269_86_42
private theorem hst_g14_5_36_1 : statsWU 174 57 26 = (126576, 12752784, 4646898, 1520445024) := groupStats_174_57_26
private def ivs_g14_5_36 : List AQInterval := [⟨0, 279, 2, 4681703, 5695070, 0, 0, 0⟩, ⟨1, 176, 1, 5695071, 6560000, 0, 0, 0⟩]
private def mask_g14_5_36 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439245, 68210040, 24480932, 12549049050)
  | 1 => (126576, 12752784, 4646898, 1520445024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_36 : checkProfileCanon true 36 14 5 ivs_g14_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_36) (mask := mask_g14_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_1.symm)
    (by intro i hi; unfold mask_g14_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_36_0.symm | inr hi => subst hi; exact hst_g14_5_36_1.symm)
    (by decide +kernel)

private theorem hst_g14_5_37_0 : statsWU 268 86 42 = (437310, 67689525, 24370336, 12409030515) := groupStats_268_86_42
private theorem hst_g14_5_37_1 : statsWU 173 57 26 = (125712, 12602448, 4614318, 1494286560) := groupStats_173_57_26
private def ivs_g14_5_37 : List AQInterval := [⟨0, 281, 2, 4812774, 5413785, 0, 0, 0⟩, ⟨1, 177, 1, 5413786, 6560000, 4332406923, 4257033192, 0⟩]
private def mask_g14_5_37 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437310, 67689525, 24370336, 12409030515)
  | 1 => (125712, 12602448, 4614318, 1494286560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_37 : checkProfileCanon true 37 14 5 ivs_g14_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_37) (mask := mask_g14_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_1.symm)
    (by intro i hi; unfold mask_g14_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_37_0.symm | inr hi => subst hi; exact hst_g14_5_37_1.symm)
    (by decide +kernel)

private theorem hst_g14_5_38_0 : statsWU 267 86 42 = (435375, 67170945, 24259740, 12270051075) := groupStats_267_86_42
private theorem hst_g14_5_38_13 : statsWU 179 49 23 = (100764, 10217556, 3199492, 1244560464) := groupStats_179_49_23
private def ivs_g14_5_38 : List AQInterval := [⟨0, 283, 2, 4943845, 5327841, 0, 0, 0⟩, ⟨13, 182, 1, 5327842, 6560000, 0, 0, 0⟩]
private def mask_g14_5_38 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g14_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (435375, 67170945, 24259740, 12270051075)
  | 13 => (100764, 10217556, 3199492, 1244560464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_38 : checkProfileCanon true 38 14 5 ivs_g14_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_38) (mask := mask_g14_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_13.symm)
    (by intro i hi; unfold mask_g14_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_38_0.symm | inr hi => subst hi; exact hst_g14_5_38_13.symm)
    (by decide +kernel)

private theorem hst_g14_5_39_0 : statsWU 266 86 42 = (433440, 66654300, 24149144, 12132106860) := groupStats_266_86_42
private theorem hst_g14_5_39_13 : statsWU 178 49 23 = (100116, 10101564, 3178464, 1223797896) := groupStats_178_49_23
private def ivs_g14_5_39 : List AQInterval := [⟨0, 285, 2, 5074916, 5309595, 0, 0, 0⟩, ⟨13, 186, 1, 5309596, 6560000, 2917130398, 2845166766, 0⟩]
private def mask_g14_5_39 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g14_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (433440, 66654300, 24149144, 12132106860)
  | 13 => (100116, 10101564, 3178464, 1223797896)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_39 : checkProfileCanon true 39 14 5 ivs_g14_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_39) (mask := mask_g14_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_13.symm)
    (by intro i hi; unfold mask_g14_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_39_0.symm | inr hi => subst hi; exact hst_g14_5_39_13.symm)
    (by decide +kernel)

private theorem hst_g14_5_40_1 : statsWU 170 57 26 = (123120, 12156624, 4516578, 1417603104) := groupStats_170_57_26
private theorem hst_g14_5_40_39 : statsWU 263 98 49 = (537500, 83329375, 33987625, 15100549375) := groupStats_263_98_49
private def ivs_g14_5_40 : List AQInterval := [⟨39, 291, 2, 5205987, 6149630, 0, 0, 0⟩, ⟨1, 178, 1, 6149631, 6560000, 0, 0, 0⟩]
private def mask_g14_5_40 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (123120, 12156624, 4516578, 1417603104)
  | 39 => (537500, 83329375, 33987625, 15100549375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_40 : checkProfileCanon true 40 14 5 ivs_g14_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_40) (mask := mask_g14_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_1.symm | inr hi => subst hi; exact hpT_g14_5_39.symm)
    (by intro i hi; unfold mask_g14_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_40_1.symm | inr hi => subst hi; exact hst_g14_5_40_39.symm)
    (by decide +kernel)

private theorem hst_g14_5_41_1 : statsWU 169 57 26 = (122256, 12009744, 4483998, 1392633504) := groupStats_169_57_26
private theorem hst_g14_5_41_39 : statsWU 262 98 49 = (535000, 82671875, 33824700, 14927626875) := groupStats_262_98_49
private def ivs_g14_5_41 : List AQInterval := [⟨39, 291, 2, 5337058, 6099297, 0, 0, 0⟩, ⟨1, 178, 1, 6099298, 6560000, 0, 0, 0⟩]
private def mask_g14_5_41 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (122256, 12009744, 4483998, 1392633504)
  | 39 => (535000, 82671875, 33824700, 14927626875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_41 : checkProfileCanon true 41 14 5 ivs_g14_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_41) (mask := mask_g14_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_1.symm | inr hi => subst hi; exact hpT_g14_5_39.symm)
    (by intro i hi; unfold mask_g14_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_41_1.symm | inr hi => subst hi; exact hst_g14_5_41_39.symm)
    (by decide +kernel)

private theorem hst_g14_5_42_1 : statsWU 168 57 26 = (121392, 11863728, 4451418, 1367956800) := groupStats_168_57_26
private theorem hst_g14_5_42_39 : statsWU 261 98 49 = (532500, 82016875, 33661775, 14756016875) := groupStats_261_98_49
private def ivs_g14_5_42 : List AQInterval := [⟨39, 290, 2, 5468129, 6020826, 0, 0, 0⟩, ⟨1, 179, 1, 6020827, 6560000, 0, 0, 0⟩]
private def mask_g14_5_42 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (121392, 11863728, 4451418, 1367956800)
  | 39 => (532500, 82016875, 33661775, 14756016875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_42 : checkProfileCanon true 42 14 5 ivs_g14_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_42) (mask := mask_g14_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_1.symm | inr hi => subst hi; exact hpT_g14_5_39.symm)
    (by intro i hi; unfold mask_g14_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_42_1.symm | inr hi => subst hi; exact hst_g14_5_42_39.symm)
    (by decide +kernel)

private theorem hst_g14_5_43_1 : statsWU 167 57 26 = (120528, 11718576, 4418838, 1343571264) := groupStats_167_57_26
private theorem hst_g14_5_43_40 : statsWU 260 104 52 = (587081, 90927330, 39293670, 16356475538) := groupStats_260_104_52
private def ivs_g14_5_43 : List AQInterval := [⟨40, 295, 2, 5599200, 6396662, 0, 0, 0⟩, ⟨1, 179, 1, 6396663, 6560000, 0, 0, 0⟩]
private def mask_g14_5_43 (i : Nat) : Bool := (i == 1) || ((i == 40))
private def pSt_g14_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (120528, 11718576, 4418838, 1343571264)
  | 40 => (587081, 90927330, 39293670, 16356475538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_43 : checkProfileCanon true 43 14 5 ivs_g14_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_43) (mask := mask_g14_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_1.symm | inr hi => subst hi; exact hpT_g14_5_40.symm)
    (by intro i hi; unfold mask_g14_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_43_1.symm | inr hi => subst hi; exact hst_g14_5_43_40.symm)
    (by decide +kernel)

private theorem hst_g14_5_44_17 : statsWU 173 54 26 = (115101, 11458944, 4020156, 1355557266) := groupStats_173_54_26
private def ivs_g14_5_44 : List AQInterval := [⟨17, 190, 1, 5730271, 6560000, 8411988595, 8295127228, 0⟩]
private def mask_g14_5_44 (i : Nat) : Bool := (i == 17)
private def pSt_g14_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (115101, 11458944, 4020156, 1355557266)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_44 : checkProfileCanon true 44 14 5 ivs_g14_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_44) (mask := mask_g14_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_17.symm)
    (by intro i hi; unfold mask_g14_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_44_17.symm)
    (by decide +kernel)

private theorem hst_g14_5_45_1 : statsWU 165 57 26 = (118800, 11430864, 4353678, 1295666784) := groupStats_165_57_26
private def ivs_g14_5_45 : List AQInterval := [⟨1, 186, 1, 5861342, 6560000, 11058191271, 10759224341, 0⟩]
private def mask_g14_5_45 (i : Nat) : Bool := (i == 1)
private def pSt_g14_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (118800, 11430864, 4353678, 1295666784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_45 : checkProfileCanon true 45 14 5 ivs_g14_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_45) (mask := mask_g14_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_1.symm)
    (by intro i hi; unfold mask_g14_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_45_1.symm)
    (by decide +kernel)

private theorem hst_g14_5_46_1 : statsWU 164 57 26 = (117936, 11288304, 4321098, 1272144384) := groupStats_164_57_26
private def ivs_g14_5_46 : List AQInterval := [⟨1, 186, 1, 5992413, 6560000, 2253818302, 2166181999, 0⟩]
private def mask_g14_5_46 (i : Nat) : Bool := (i == 1)
private def pSt_g14_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (117936, 11288304, 4321098, 1272144384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_46 : checkProfileCanon true 46 14 5 ivs_g14_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_46) (mask := mask_g14_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_5_1.symm)
    (by intro i hi; unfold mask_g14_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_5_46_1.symm)
    (by decide +kernel)

theorem groupHi_14_5_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => exact ⟨ivs_g14_5_9, hpr_g14_5_9⟩
  | 10 => exact ⟨ivs_g14_5_10, hpr_g14_5_10⟩
  | 11 => exact ⟨ivs_g14_5_11, hpr_g14_5_11⟩
  | 12 => exact ⟨ivs_g14_5_12, hpr_g14_5_12⟩
  | 13 => exact ⟨ivs_g14_5_13, hpr_g14_5_13⟩
  | 14 => exact ⟨ivs_g14_5_14, hpr_g14_5_14⟩
  | 15 => exact ⟨ivs_g14_5_15, hpr_g14_5_15⟩
  | 16 => exact ⟨ivs_g14_5_16, hpr_g14_5_16⟩
  | 17 => exact ⟨ivs_g14_5_17, hpr_g14_5_17⟩
  | 18 => exact ⟨ivs_g14_5_18, hpr_g14_5_18⟩
  | 19 => exact ⟨ivs_g14_5_19, hpr_g14_5_19⟩
  | 20 => exact ⟨ivs_g14_5_20, hpr_g14_5_20⟩
  | 21 => exact ⟨ivs_g14_5_21, hpr_g14_5_21⟩
  | 22 => exact ⟨ivs_g14_5_22, hpr_g14_5_22⟩
  | 23 => exact ⟨ivs_g14_5_23, hpr_g14_5_23⟩
  | 24 => exact ⟨ivs_g14_5_24, hpr_g14_5_24⟩
  | 25 => exact ⟨ivs_g14_5_25, hpr_g14_5_25⟩
  | 26 => exact ⟨ivs_g14_5_26, hpr_g14_5_26⟩
  | 27 => exact ⟨ivs_g14_5_27, hpr_g14_5_27⟩
  | 28 => exact ⟨ivs_g14_5_28, hpr_g14_5_28⟩
  | 29 => exact ⟨ivs_g14_5_29, hpr_g14_5_29⟩
  | 30 => exact ⟨ivs_g14_5_30, hpr_g14_5_30⟩
  | 31 => exact ⟨ivs_g14_5_31, hpr_g14_5_31⟩
  | 32 => exact ⟨ivs_g14_5_32, hpr_g14_5_32⟩
  | 33 => exact ⟨ivs_g14_5_33, hpr_g14_5_33⟩
  | 34 => exact ⟨ivs_g14_5_34, hpr_g14_5_34⟩
  | 35 => exact ⟨ivs_g14_5_35, hpr_g14_5_35⟩
  | 36 => exact ⟨ivs_g14_5_36, hpr_g14_5_36⟩
  | 37 => exact ⟨ivs_g14_5_37, hpr_g14_5_37⟩
  | 38 => exact ⟨ivs_g14_5_38, hpr_g14_5_38⟩
  | 39 => exact ⟨ivs_g14_5_39, hpr_g14_5_39⟩
  | 40 => exact ⟨ivs_g14_5_40, hpr_g14_5_40⟩
  | 41 => exact ⟨ivs_g14_5_41, hpr_g14_5_41⟩
  | 42 => exact ⟨ivs_g14_5_42, hpr_g14_5_42⟩
  | 43 => exact ⟨ivs_g14_5_43, hpr_g14_5_43⟩
  | 44 => exact ⟨ivs_g14_5_44, hpr_g14_5_44⟩
  | 45 => exact ⟨ivs_g14_5_45, hpr_g14_5_45⟩
  | 46 => exact ⟨ivs_g14_5_46, hpr_g14_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
