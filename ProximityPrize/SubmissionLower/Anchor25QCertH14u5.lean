import ProximityPrize.SubmissionLower.AnchorRankGroup32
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
private abbrev pB_g14_5_26 := baseRank_98_49
private abbrev pT_g14_5_26 := tailRank_98_49
private theorem hpT_g14_5_26 : buildWUTables 98 49 = (pB_g14_5_26, pT_g14_5_26) := rank_eq_98_49
private abbrev pB_g14_5_35 := baseRank_71_35
private abbrev pT_g14_5_35 := tailRank_71_35
private theorem hpT_g14_5_35 : buildWUTables 71 35 = (pB_g14_5_35, pT_g14_5_35) := rank_eq_71_35
private def pTbl_g14_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 26 => (pB_g14_5_26, pT_g14_5_26)
  | 35 => (pB_g14_5_35, pT_g14_5_35)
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
private def ivs_g14_5_9 : List AQInterval := [⟨0, 251, 3, 1143083, 1836972, 0, 0, 0⟩, ⟨11, 233, 2, 1836973, 4221481, 56403326418, 56124718170, 0⟩, ⟨11, 232, 2, 4221482, 4677270, 0, 0, 0⟩, ⟨11, 210, 1, 4677271, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_10 : List AQInterval := [⟨0, 253, 3, 1274154, 1773763, 0, 0, 0⟩, ⟨11, 232, 2, 1773764, 4110008, 55685330391, 55408441947, 0⟩, ⟨11, 231, 2, 4110009, 4554823, 0, 0, 0⟩, ⟨11, 209, 1, 4554824, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_11 : List AQInterval := [⟨0, 255, 3, 1405225, 1758053, 0, 0, 0⟩, ⟨11, 232, 2, 1758054, 4050662, 55685330391, 55408441947, 0⟩, ⟨11, 232, 2, 4050663, 4585894, 0, 0, 0⟩, ⟨11, 208, 1, 4585895, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_12 : List AQInterval := [⟨11, 233, 2, 1536296, 3474752, 86741302819, 86447303675, 0⟩, ⟨11, 232, 2, 3474753, 4537337, 0, 0, 0⟩, ⟨11, 206, 1, 4537338, 6560000, 129879722712, 129743858196, 0⟩]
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
private def ivs_g14_5_13 : List AQInterval := [⟨11, 235, 2, 1667367, 3900912, 67989310635, 67702136715, 0⟩, ⟨11, 234, 2, 3900913, 4640697, 0, 0, 0⟩, ⟨11, 208, 1, 4640698, 6560000, 133335718664, 133197561076, 0⟩]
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
private def ivs_g14_5_14 : List AQInterval := [⟨11, 238, 2, 1798438, 4119218, 60087306720, 59800147092, 0⟩, ⟨11, 237, 2, 4119219, 4809436, 0, 0, 0⟩, ⟨11, 209, 1, 4809437, 6560000, 127559718664, 127422707612, 0⟩]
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
private def ivs_g14_5_15 : List AQInterval := [⟨11, 240, 2, 1929509, 4293530, 51423306720, 51137866896, 0⟩, ⟨11, 239, 2, 4293531, 4896626, 0, 0, 0⟩, ⟨11, 210, 1, 4896627, 6560000, 121783718664, 121647854148, 0⟩]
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
private def ivs_g14_5_16 : List AQInterval := [⟨11, 242, 2, 2060580, 4462560, 42759306720, 42475586700, 0⟩, ⟨11, 241, 2, 4462561, 4974513, 0, 0, 0⟩, ⟨11, 211, 1, 4974514, 6560000, 123511716640, 123374705588, 0⟩]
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
private def ivs_g14_5_17 : List AQInterval := [⟨11, 245, 2, 2191651, 4418413, 44943295060, 44654512496, 0⟩, ⟨11, 242, 2, 4418414, 4981641, 0, 0, 0⟩, ⟨11, 212, 1, 4981642, 6560000, 125239714616, 125101557028, 0⟩]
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
private theorem hst_g14_5_18_35 : statsWU 281 71 35 = (328338, 51811692, 15191016, 9874762242) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 71 35 = (47286, 2346540, 1934730, 126192570)) (by decide +kernel : tailPlate 71 35 = (1332, 62826)) (by decide +kernel)
private def ivs_g14_5_18 : List AQInterval := [⟨35, 256, 2, 2322722, 5819330, 0, 0, 0⟩, ⟨2, 285, 2, 5819331, 6560000, 0, 0, 0⟩]
private def mask_g14_5_18 (i : Nat) : Bool := (i == 2) || (((i == 35)))
private def pSt_g14_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (398853, 63891555, 20478991, 12259816569)
  | 35 => (328338, 51811692, 15191016, 9874762242)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_18 : checkProfileCanon true 18 14 5 ivs_g14_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_18) (mask := mask_g14_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_2.symm | inr hi => subst hi; exact hpT_g14_5_35.symm)
    (by intro i hi; unfold mask_g14_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_18_2.symm | inr hi => subst hi; exact hst_g14_5_18_35.symm)
    (by decide +kernel)

private theorem hst_g14_5_19_2 : statsWU 281 79 38 = (397215, 63429639, 20393048, 12129556257) := groupStats_281_79_38
private def ivs_g14_5_19 : List AQInterval := [⟨2, 254, 2, 2453793, 4237228, 146879188771, 146538908558, 0⟩, ⟨2, 253, 2, 4237229, 5228797, 0, 0, 0⟩, ⟨2, 276, 2, 5228798, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_20 : List AQInterval := [⟨2, 255, 2, 2584864, 4785964, 92008810607, 91684006645, 0⟩, ⟨2, 256, 2, 4785965, 5404894, 0, 0, 0⟩, ⟨2, 277, 2, 5404895, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_21 : List AQInterval := [⟨2, 259, 2, 2715935, 4878281, 98331993112, 97999459163, 0⟩, ⟨2, 258, 2, 4878282, 5496167, 0, 0, 0⟩, ⟨2, 278, 2, 5496168, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_22 : List AQInterval := [⟨2, 262, 2, 2847006, 5081178, 84229588771, 83897081024, 0⟩, ⟨2, 260, 2, 5081179, 5579925, 0, 0, 0⟩, ⟨2, 280, 2, 5579926, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_23 : List AQInterval := [⟨2, 264, 2, 2978077, 5248521, 68504788771, 68174231882, 0⟩, ⟨2, 262, 2, 5248522, 5655799, 0, 0, 0⟩, ⟨2, 226, 1, 5655800, 6560000, 233567666766, 233406395838, 0⟩]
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
private def ivs_g14_5_24 : List AQInterval := [⟨2, 265, 2, 3109148, 5383813, 51157593112, 50830911737, 0⟩, ⟨2, 264, 2, 5383814, 5722564, 0, 0, 0⟩, ⟨2, 227, 1, 5722565, 6560000, 236870064522, 236707493022, 0⟩]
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
private def ivs_g14_5_25 : List AQInterval := [⟨2, 268, 2, 3240219, 5330397, 55707980132, 55375581163, 0⟩, ⟨2, 265, 2, 5330398, 5721249, 0, 0, 0⟩, ⟨2, 228, 1, 5721250, 6560000, 240172462278, 240008590206, 0⟩]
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
private def ivs_g14_5_26 : List AQInterval := [⟨2, 266, 2, 3371290, 5711867, 0, 0, 0⟩, ⟨2, 267, 2, 5711868, 5766967, 0, 0, 0⟩, ⟨2, 229, 1, 5766968, 6560000, 229689262278, 229526690778, 0⟩]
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
private def ivs_g14_5_27 : List AQInterval := [⟨2, 269, 2, 3502361, 5793978, 0, 0, 0⟩, ⟨2, 229, 1, 5793979, 6560000, 229689262278, 229526690778, 0⟩]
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
private def ivs_g14_5_28 : List AQInterval := [⟨2, 272, 2, 3633432, 5821342, 0, 0, 0⟩, ⟨2, 230, 1, 5821343, 6560000, 232991660034, 232827787962, 0⟩]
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
private def ivs_g14_5_29 : List AQInterval := [⟨2, 273, 2, 3764503, 5704380, 0, 0, 0⟩, ⟨2, 233, 1, 5704381, 6560000, 256684451058, 256514076126, 0⟩]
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
private def ivs_g14_5_30 : List AQInterval := [⟨0, 277, 2, 3895574, 6039527, 55131866349, 54754366989, 0⟩, ⟨0, 275, 2, 6039528, 6320462, 0, 0, 0⟩, ⟨0, 280, 2, 6320463, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_31 : List AQInterval := [⟨0, 274, 2, 4026645, 6190989, 0, 0, 0⟩, ⟨0, 277, 2, 6190990, 6373029, 0, 0, 0⟩, ⟨0, 281, 2, 6373030, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_32 : List AQInterval := [⟨0, 278, 2, 4157716, 6355559, 0, 0, 0⟩, ⟨0, 282, 2, 6355560, 6559473, 0, 0, 0⟩, ⟨0, 283, 2, 6559474, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_33 : List AQInterval := [⟨0, 282, 2, 4288787, 6466756, 0, 0, 0⟩, ⟨0, 285, 2, 6466757, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_34 : List AQInterval := [⟨0, 284, 2, 4419858, 6411680, 0, 0, 0⟩, ⟨0, 238, 1, 6411681, 6560000, 272764403424, 272573122869, 0⟩]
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
private def ivs_g14_5_35 : List AQInterval := [⟨0, 282, 2, 4550929, 6160747, 0, 0, 0⟩, ⟨11, 220, 1, 6160748, 6560000, 86535712592, 86404434220, 0⟩]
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
private def ivs_g14_5_36 : List AQInterval := [⟨0, 279, 2, 4682000, 5633239, 0, 0, 0⟩, ⟨1, 176, 1, 5633240, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_37 : List AQInterval := [⟨0, 281, 2, 4813071, 5374697, 0, 0, 0⟩, ⟨1, 178, 1, 5374698, 6560000, 19983852454, 19922797427, 0⟩]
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
private def ivs_g14_5_38 : List AQInterval := [⟨0, 283, 2, 4944142, 5299005, 0, 0, 0⟩, ⟨13, 183, 1, 5299006, 6560000, 5471872110, 5420420910, 0⟩]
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
private theorem hst_g14_5_39_26 : statsWU 338 98 49 = (725000, 139766875, 46207000, 32176111875) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 98 49 = (122500, 8421875, 6942075, 626801875)) (by decide +kernel : tailPlate 98 49 = (2500, 162925)) (by decide +kernel)
private def ivs_g14_5_39 : List AQInterval := [⟨0, 285, 2, 5075213, 5286591, 0, 0, 0⟩, ⟨26, 321, 2, 5286592, 6560000, 163240159815, 162692299815, 0⟩]
private def mask_g14_5_39 (i : Nat) : Bool := (i == 0) || (((i == 26)))
private def pSt_g14_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (433440, 66654300, 24149144, 12132106860)
  | 26 => (725000, 139766875, 46207000, 32176111875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_5_39 : checkProfileCanon true 39 14 5 ivs_g14_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_5) (ySt := yStLit) (pSt := pSt_g14_5_39) (mask := mask_g14_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_5_0.symm | inr hi => subst hi; exact hpT_g14_5_26.symm)
    (by intro i hi; unfold mask_g14_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_5_39_0.symm | inr hi => subst hi; exact hst_g14_5_39_26.symm)
    (by decide +kernel)

private theorem hst_g14_5_40_1 : statsWU 170 57 26 = (123120, 12156624, 4516578, 1417603104) := groupStats_170_57_26
private theorem hst_g14_5_40_39 : statsWU 263 98 49 = (537500, 83329375, 33987625, 15100549375) := groupStats_263_98_49
private def ivs_g14_5_40 : List AQInterval := [⟨39, 291, 2, 5206284, 6123798, 0, 0, 0⟩, ⟨1, 178, 1, 6123799, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_41 : List AQInterval := [⟨39, 291, 2, 5337355, 6062106, 0, 0, 0⟩, ⟨1, 178, 1, 6062107, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_42 : List AQInterval := [⟨39, 290, 2, 5468426, 5977942, 0, 0, 0⟩, ⟨1, 179, 1, 5977943, 6560000, 646255051, 588630104, 0⟩]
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
private def ivs_g14_5_43 : List AQInterval := [⟨40, 294, 2, 5599497, 6349026, 0, 0, 0⟩, ⟨1, 179, 1, 6349027, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_5_44 : List AQInterval := [⟨17, 191, 1, 5730568, 6560000, 12233448072, 12171614925, 0⟩]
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
private def ivs_g14_5_45 : List AQInterval := [⟨1, 187, 1, 5861639, 6560000, 17625443486, 17561120752, 0⟩]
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
private def ivs_g14_5_46 : List AQInterval := [⟨1, 186, 1, 5992710, 6560000, 9609446025, 9547125759, 0⟩]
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
