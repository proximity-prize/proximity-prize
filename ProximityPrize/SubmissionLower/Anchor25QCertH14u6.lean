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
private abbrev pB_g14_6_26 := baseRank_98_48
private abbrev pT_g14_6_26 := tailRank_98_48
private theorem hpT_g14_6_26 : buildWUTables 98 48 = (pB_g14_6_26, pT_g14_6_26) := rank_eq_98_48
private def pTbl_g14_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 26 => (pB_g14_6_26, pT_g14_6_26)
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
private def ivs_g14_6_8 : List AQInterval := [⟨0, 249, 3, 1012012, 1870157, 0, 0, 0⟩, ⟨11, 233, 2, 1870158, 4386830, 46323334374, 46049885538, 0⟩, ⟨11, 232, 2, 4386831, 4720524, 0, 0, 0⟩, ⟨11, 210, 1, 4720525, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_9 : List AQInterval := [⟨0, 251, 3, 1143083, 1752243, 0, 0, 0⟩, ⟨11, 231, 2, 1752244, 4107982, 54987334374, 54712165734, 0⟩, ⟨11, 231, 2, 4107983, 4600322, 0, 0, 0⟩, ⟨11, 209, 1, 4600323, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_10 : List AQInterval := [⟨0, 253, 3, 1274154, 1712280, 0, 0, 0⟩, ⟨11, 230, 2, 1712281, 3991496, 54307338366, 54033889530, 0⟩, ⟨11, 231, 2, 3991497, 4554823, 0, 0, 0⟩, ⟨11, 208, 1, 4554824, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_11 : List AQInterval := [⟨0, 255, 3, 1405225, 1708074, 0, 0, 0⟩, ⟨11, 230, 2, 1708075, 3931687, 54307338366, 54033889530, 0⟩, ⟨11, 231, 2, 3931688, 4507438, 0, 0, 0⟩, ⟨11, 208, 1, 4507439, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_12 : List AQInterval := [⟨11, 233, 2, 1536296, 3474752, 86741302819, 86447303675, 0⟩, ⟨11, 232, 2, 3474753, 4537337, 0, 0, 0⟩, ⟨11, 206, 1, 4537338, 6560000, 129879722712, 129743858196, 0⟩]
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
private def ivs_g14_6_13 : List AQInterval := [⟨11, 235, 2, 1667367, 3900912, 67989310635, 67702136715, 0⟩, ⟨11, 234, 2, 3900913, 4640697, 0, 0, 0⟩, ⟨11, 208, 1, 4640698, 6560000, 133335718664, 133197561076, 0⟩]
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
private def ivs_g14_6_14 : List AQInterval := [⟨11, 238, 2, 1798438, 4119218, 60087306720, 59800147092, 0⟩, ⟨11, 237, 2, 4119219, 4809436, 0, 0, 0⟩, ⟨11, 209, 1, 4809437, 6560000, 127559718664, 127422707612, 0⟩]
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
private def ivs_g14_6_15 : List AQInterval := [⟨11, 240, 2, 1929509, 4293530, 51423306720, 51137866896, 0⟩, ⟨11, 239, 2, 4293531, 4896626, 0, 0, 0⟩, ⟨11, 210, 1, 4896627, 6560000, 121783718664, 121647854148, 0⟩]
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
private def ivs_g14_6_16 : List AQInterval := [⟨11, 242, 2, 2060580, 4462560, 42759306720, 42475586700, 0⟩, ⟨11, 241, 2, 4462561, 4974513, 0, 0, 0⟩, ⟨11, 211, 1, 4974514, 6560000, 123511716640, 123374705588, 0⟩]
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
private def ivs_g14_6_17 : List AQInterval := [⟨11, 245, 2, 2191651, 4418413, 44943295060, 44654512496, 0⟩, ⟨11, 242, 2, 4418414, 4981641, 0, 0, 0⟩, ⟨11, 212, 1, 4981642, 6560000, 125239714616, 125101557028, 0⟩]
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
private def ivs_g14_6_18 : List AQInterval := [⟨2, 252, 2, 2322722, 4018767, 155864788771, 155523393782, 0⟩, ⟨2, 251, 2, 4018768, 5084172, 0, 0, 0⟩, ⟨2, 226, 1, 5084173, 6560000, 271596460034, 271427798554, 0⟩]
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
private def ivs_g14_6_19 : List AQInterval := [⟨2, 253, 2, 2453793, 4594615, 101301610607, 100975653757, 0⟩, ⟨2, 254, 2, 4594616, 5264878, 0, 0, 0⟩, ⟨2, 277, 2, 5264879, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_20 : List AQInterval := [⟨2, 256, 2, 2584864, 4822406, 87180006215, 86854057702, 0⟩, ⟨2, 257, 2, 4822407, 5432145, 0, 0, 0⟩, ⟨2, 279, 2, 5432146, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_21 : List AQInterval := [⟨2, 260, 2, 2715935, 4896311, 93368788771, 93035147192, 0⟩, ⟨2, 259, 2, 4896312, 5518842, 0, 0, 0⟩, ⟨2, 225, 1, 5518843, 6560000, 240850866766, 240688692266, 0⟩]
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
private def ivs_g14_6_22 : List AQInterval := [⟨2, 262, 2, 2847006, 5066186, 77682388771, 77350693286, 0⟩, ⟨2, 261, 2, 5066187, 5597491, 0, 0, 0⟩, ⟨2, 226, 1, 5597492, 6560000, 230393266766, 230232389662, 0⟩]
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
private def ivs_g14_6_23 : List AQInterval := [⟨2, 264, 2, 2978077, 5230895, 61995988771, 61666239380, 0⟩, ⟨2, 263, 2, 5230896, 5665574, 0, 0, 0⟩, ⟨2, 227, 1, 5665575, 6560000, 233670064522, 233507890022, 0⟩]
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
private def ivs_g14_6_24 : List AQInterval := [⟨2, 266, 2, 3109148, 5390801, 46309588771, 45981785474, 0⟩, ⟨2, 264, 2, 5390802, 5666113, 0, 0, 0⟩, ⟨2, 227, 1, 5666114, 6560000, 233670064522, 233507890022, 0⟩]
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
private def ivs_g14_6_25 : List AQInterval := [⟨2, 263, 2, 3240219, 5543498, 0, 0, 0⟩, ⟨2, 266, 2, 5543499, 5714492, 0, 0, 0⟩, ⟨2, 228, 1, 5714493, 6560000, 236946862278, 236783390382, 0⟩]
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
private def ivs_g14_6_26 : List AQInterval := [⟨2, 267, 2, 3371290, 5696463, 0, 0, 0⟩, ⟨2, 229, 1, 5696464, 6560000, 240223660034, 240058890742, 0⟩]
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
private def ivs_g14_6_27 : List AQInterval := [⟨2, 270, 2, 3502361, 5752733, 0, 0, 0⟩, ⟨2, 229, 1, 5752734, 6560000, 226489262278, 226327087778, 0⟩]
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
private def ivs_g14_6_28 : List AQInterval := [⟨2, 273, 2, 3633432, 5725165, 0, 0, 0⟩, ⟨2, 231, 1, 5725166, 6560000, 246777255546, 246609891462, 0⟩]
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
private def ivs_g14_6_29 : List AQInterval := [⟨0, 275, 2, 3764503, 5857526, 68955866349, 68576651949, 0⟩, ⟨0, 273, 2, 5857527, 6220376, 0, 0, 0⟩, ⟨0, 279, 2, 6220377, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_30 : List AQInterval := [⟨0, 277, 2, 3895574, 6025864, 50408666349, 50031752961, 0⟩, ⟨0, 275, 2, 6025865, 6284158, 0, 0, 0⟩, ⟨0, 280, 2, 6284159, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_31 : List AQInterval := [⟨0, 275, 2, 4026645, 6215408, 0, 0, 0⟩, ⟨0, 277, 2, 6215409, 6331874, 0, 0, 0⟩, ⟨0, 282, 2, 6331875, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_32 : List AQInterval := [⟨0, 279, 2, 4157716, 6361236, 0, 0, 0⟩, ⟨0, 280, 2, 6361237, 6411065, 0, 0, 0⟩, ⟨0, 284, 2, 6411066, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_33 : List AQInterval := [⟨0, 282, 2, 4288787, 6401577, 0, 0, 0⟩, ⟨0, 237, 1, 6401578, 6560000, 266303606016, 266114156028, 0⟩]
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
private def ivs_g14_6_34 : List AQInterval := [⟨0, 284, 2, 4419858, 6298324, 0, 0, 0⟩, ⟨0, 240, 1, 6298325, 6560000, 278514798240, 278320746228, 0⟩]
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
private def ivs_g14_6_35 : List AQInterval := [⟨0, 280, 2, 4550929, 5977402, 0, 0, 0⟩, ⟨11, 222, 1, 5977403, 6560000, 97495706520, 97359842004, 0⟩]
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
private def ivs_g14_6_36 : List AQInterval := [⟨0, 279, 2, 4682000, 5460748, 0, 0, 0⟩, ⟨1, 176, 1, 5460749, 6560000, 0, 0, 0⟩]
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
private theorem hst_g14_6_37_13 : statsWU 180 49 22 = (100786, 10270190, 3190790, 1257733288) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 49 22 = (15778, 536774, 440174, 19832624)) (by decide +kernel : tailPlate 49 22 = (644, 20838)) (by decide +kernel)
private def ivs_g14_6_37 : List AQInterval := [⟨0, 281, 2, 4813071, 5289935, 0, 0, 0⟩, ⟨13, 180, 1, 5289936, 6560000, 569475242, 519875650, 0⟩]
private def mask_g14_6_37 (i : Nat) : Bool := (i == 0) || (((i == 13)))
private def pSt_g14_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436632, 67584097, 24312708, 12389750653)
  | 13 => (100786, 10270190, 3190790, 1257733288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_37 : checkProfileCanon true 37 14 6 ivs_g14_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_37) (mask := mask_g14_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_13.symm)
    (by intro i hi; unfold mask_g14_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_37_0.symm | inr hi => subst hi; exact hst_g14_6_37_13.symm)
    (by decide +kernel)

private theorem hst_g14_6_38_0 : statsWU 267 86 41 = (434700, 67066321, 24202367, 12250986685) := groupStats_267_86_41
private theorem hst_g14_6_38_13 : statsWU 179 49 22 = (100142, 10154270, 3169952, 1236867688) := groupStats_179_49_22
private def ivs_g14_6_38 : List AQInterval := [⟨0, 283, 2, 4944142, 5241652, 0, 0, 0⟩, ⟨13, 184, 1, 5241653, 6560000, 3692671066, 3641026130, 0⟩]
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
private theorem hst_g14_6_39_26 : statsWU 338 98 48 = (724710, 139710760, 46178580, 32163221230) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 98 48 = (122451, 8418298, 6937273, 626530954)) (by decide +kernel : tailPlate 98 48 = (2499, 162827)) (by decide +kernel)
private def ivs_g14_6_39 : List AQInterval := [⟨0, 285, 2, 5075213, 5241030, 0, 0, 0⟩, ⟨26, 322, 2, 5241031, 6560000, 165105653325, 164555036160, 0⟩]
private def mask_g14_6_39 (i : Nat) : Bool := (i == 0) || (((i == 26)))
private def pSt_g14_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (432768, 66550477, 24092026, 12113256337)
  | 26 => (724710, 139710760, 46178580, 32163221230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_39 : checkProfileCanon true 39 14 6 ivs_g14_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_39) (mask := mask_g14_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_6_0.symm | inr hi => subst hi; exact hpT_g14_6_26.symm)
    (by intro i hi; unfold mask_g14_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_6_39_0.symm | inr hi => subst hi; exact hst_g14_6_39_26.symm)
    (by decide +kernel)

private theorem hst_g14_6_40_1 : statsWU 170 57 25 = (122265, 12071774, 4469998, 1407734614) := groupStats_170_57_25
private theorem hst_g14_6_40_39 : statsWU 263 98 48 = (537285, 83295835, 33966555, 15094488955) := groupStats_263_98_48
private def ivs_g14_6_40 : List AQInterval := [⟨39, 291, 2, 5206284, 6105468, 0, 0, 0⟩, ⟨1, 178, 1, 6105469, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_41 : List AQInterval := [⟨39, 291, 2, 5337355, 6032191, 0, 0, 0⟩, ⟨1, 179, 1, 6032192, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_6_42 : List AQInterval := [⟨40, 291, 2, 5468426, 6283093, 0, 0, 0⟩, ⟨1, 179, 1, 6283094, 6560000, 0, 0, 0⟩]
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

private theorem hst_g14_6_43_26 : statsWU 334 98 48 = (714714, 136347106, 45527272, 31031339164) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 98 48 = (122451, 8418298, 6937273, 626530954)) (by decide +kernel : tailPlate 98 48 = (2499, 162827)) (by decide +kernel)
private def ivs_g14_6_43 : List AQInterval := [⟨26, 328, 2, 5599497, 6560000, 111887640345, 111337023180, 0⟩]
private def mask_g14_6_43 (i : Nat) : Bool := (i == 26)
private def pSt_g14_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 26 => (714714, 136347106, 45527272, 31031339164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_43 : checkProfileCanon true 43 14 6 ivs_g14_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_43) (mask := mask_g14_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g14_6_26.symm)
    (by intro i hi; unfold mask_g14_6_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g14_6_43_26.symm)
    (by decide +kernel)

private theorem hst_g14_6_44_26 : statsWU 333 98 48 = (712215, 135512440, 45364445, 30752560720) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 98 48 = (122451, 8418298, 6937273, 626530954)) (by decide +kernel : tailPlate 98 48 = (2499, 162827)) (by decide +kernel)
private def ivs_g14_6_44 : List AQInterval := [⟨26, 329, 2, 5730568, 6560000, 77021246835, 76476582288, 0⟩]
private def mask_g14_6_44 (i : Nat) : Bool := (i == 26)
private def pSt_g14_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 26 => (712215, 135512440, 45364445, 30752560720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_6_44 : checkProfileCanon true 44 14 6 ivs_g14_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_6) (ySt := yStLit) (pSt := pSt_g14_6_44) (mask := mask_g14_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_6_44 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g14_6_26.symm)
    (by intro i hi; unfold mask_g14_6_44 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g14_6_44_26.symm)
    (by decide +kernel)

private theorem hst_g14_6_45_1 : statsWU 165 57 25 = (117975, 11351054, 4308733, 1286645074) := groupStats_165_57_25
private def ivs_g14_6_45 : List AQInterval := [⟨1, 186, 1, 5861639, 6560000, 12819044753, 12755821312, 0⟩]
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
private def ivs_g14_6_46 : List AQInterval := [⟨1, 186, 1, 5992710, 6560000, 6115046025, 6053159283, 0⟩]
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
