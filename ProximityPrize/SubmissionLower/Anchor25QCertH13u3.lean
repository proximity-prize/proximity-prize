import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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

private abbrev pB_g13_3_0 := baseRank_87_44
private abbrev pT_g13_3_0 := tailRank_87_44
private theorem hpT_g13_3_0 : buildWUTables 87 44 = (pB_g13_3_0, pT_g13_3_0) := rank_eq_87_44
private abbrev pB_g13_3_1 := baseRank_58_28
private abbrev pT_g13_3_1 := tailRank_58_28
private theorem hpT_g13_3_1 : buildWUTables 58 28 = (pB_g13_3_1, pT_g13_3_1) := rank_eq_58_28
private abbrev pB_g13_3_2 := baseRank_80_40
private abbrev pT_g13_3_2 := tailRank_80_40
private theorem hpT_g13_3_2 : buildWUTables 80 40 = (pB_g13_3_2, pT_g13_3_2) := rank_eq_80_40
private abbrev pB_g13_3_9 := baseRank_58_29
private abbrev pT_g13_3_9 := tailRank_58_29
private theorem hpT_g13_3_9 : buildWUTables 58 29 = (pB_g13_3_9, pT_g13_3_9) := rank_eq_58_29
private abbrev pB_g13_3_11 := baseRank_75_40
private abbrev pT_g13_3_11 := tailRank_75_40
private theorem hpT_g13_3_11 : buildWUTables 75 40 = (pB_g13_3_11, pT_g13_3_11) := rank_eq_75_40
private abbrev pB_g13_3_14 := baseRank_66_33
private abbrev pT_g13_3_14 := tailRank_66_33
private theorem hpT_g13_3_14 : buildWUTables 66 33 = (pB_g13_3_14, pT_g13_3_14) := rank_eq_66_33
private abbrev pB_g13_3_15 := baseRank_53_27
private abbrev pT_g13_3_15 := tailRank_53_27
private theorem hpT_g13_3_15 : buildWUTables 53 27 = (pB_g13_3_15, pT_g13_3_15) := rank_eq_53_27
private abbrev pB_g13_3_23 := baseRank_66_36
private abbrev pT_g13_3_23 := tailRank_66_36
private theorem hpT_g13_3_23 : buildWUTables 66 36 = (pB_g13_3_23, pT_g13_3_23) := rank_eq_66_36
private abbrev pB_g13_3_32 := baseRank_86_44
private abbrev pT_g13_3_32 := tailRank_86_44
private theorem hpT_g13_3_32 : buildWUTables 86 44 = (pB_g13_3_32, pT_g13_3_32) := rank_eq_86_44
private def pTbl_g13_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 23 => (pB_g13_3_23, pT_g13_3_23)
  | 32 => (pB_g13_3_32, pT_g13_3_32)
  | 0 => (pB_g13_3_0, pT_g13_3_0)
  | 1 => (pB_g13_3_1, pT_g13_3_1)
  | 2 => (pB_g13_3_2, pT_g13_3_2)
  | 9 => (pB_g13_3_9, pT_g13_3_9)
  | 11 => (pB_g13_3_11, pT_g13_3_11)
  | 14 => (pB_g13_3_14, pT_g13_3_14)
  | 15 => (pB_g13_3_15, pT_g13_3_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_3_10_0 : statsWU 295 87 44 = (499950, 84289920, 28260540, 16949462970) := groupStats_295_87_44
private def ivs_g13_3_10 : List AQInterval := [⟨0, 260, 3, 1277477, 3102617, 0, 0, 0⟩, ⟨0, 261, 3, 3102618, 3135643, 0, 0, 0⟩, ⟨0, 260, 2, 3135644, 5844994, 169679111535, 169305340005, 0⟩, ⟨0, 259, 2, 5844995, 6371950, 0, 0, 0⟩, ⟨0, 262, 2, 6371951, 6560000, 0, 0, 0⟩]
private def mask_g13_3_10 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499950, 84289920, 28260540, 16949462970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_10 : checkProfileCanon true 10 13 3 ivs_g13_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_10) (mask := mask_g13_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_10_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_11_0 : statsWU 294 87 44 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_44
private def ivs_g13_3_11 : List AQInterval := [⟨0, 265, 3, 1408548, 3103985, 0, 0, 0⟩, ⟨0, 258, 2, 3103986, 5675153, 164261521722, 163892466552, 0⟩, ⟨0, 257, 2, 5675154, 6140730, 0, 0, 0⟩, ⟨0, 265, 2, 6140731, 6560000, 0, 0, 0⟩]
private def mask_g13_3_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497970, 83705820, 28146030, 16777153470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_11 : checkProfileCanon true 11 13 3 ivs_g13_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_11) (mask := mask_g13_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_12_0 : statsWU 293 87 44 = (495990, 83123700, 28031520, 16606010190) := groupStats_293_87_44
private def ivs_g13_3_12 : List AQInterval := [⟨0, 261, 3, 1539619, 2878998, 0, 0, 0⟩, ⟨0, 251, 2, 2878999, 4960205, 194392737078, 194026040088, 0⟩, ⟨0, 252, 2, 4960206, 5637115, 0, 0, 0⟩, ⟨0, 263, 2, 5637116, 6560000, 0, 0, 0⟩]
private def mask_g13_3_12 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495990, 83123700, 28031520, 16606010190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_12 : checkProfileCanon true 12 13 3 ivs_g13_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_12) (mask := mask_g13_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_12_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_13_0 : statsWU 292 87 44 = (494010, 82543560, 27917010, 16436029170) := groupStats_292_87_44
private theorem hst_g13_3_13_11 : statsWU 271 75 40 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_40
private def ivs_g13_3_13 : List AQInterval := [⟨0, 259, 3, 1670690, 2494634, 0, 0, 0⟩, ⟨11, 238, 2, 2494635, 4854792, 50545338366, 50272636287, 0⟩, ⟨11, 238, 2, 4854793, 5290375, 0, 0, 0⟩, ⟨11, 259, 2, 5290376, 6560000, 0, 0, 0⟩]
private def mask_g13_3_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494010, 82543560, 27917010, 16436029170)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_13 : checkProfileCanon true 13 13 3 ivs_g13_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_13) (mask := mask_g13_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_13_0.symm | inr hi => subst hi; exact hst_g13_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_14_0 : statsWU 291 87 44 = (492030, 81965400, 27802500, 16267206450) := groupStats_291_87_44
private theorem hst_g13_3_14_11 : statsWU 270 75 40 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_40
private def ivs_g13_3_14 : List AQInterval := [⟨0, 261, 3, 1801761, 2340989, 0, 0, 0⟩, ⟨11, 233, 2, 2340990, 4378752, 56807350389, 56538178434, 0⟩, ⟨11, 235, 2, 4378753, 5009341, 0, 0, 0⟩, ⟨11, 259, 2, 5009342, 6559882, 0, 0, 0⟩, ⟨11, 260, 2, 6559883, 6560000, 0, 0, 0⟩]
private def mask_g13_3_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492030, 81965400, 27802500, 16267206450)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_14 : checkProfileCanon true 14 13 3 ivs_g13_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_14) (mask := mask_g13_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_14_0.symm | inr hi => subst hi; exact hst_g13_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_15_0 : statsWU 290 87 44 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_44
private theorem hst_g13_3_15_11 : statsWU 269 75 40 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_40
private theorem hst_g13_3_15_23 : statsWU 274 66 36 = (279752, 42830667, 12041304, 7949614035) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 66 36 = (38148, 1757987, 1449811, 87819875)) (by decide +kernel : tailPlate 66 36 = (1156, 50677)) (by decide +kernel)
private def ivs_g13_3_15 : List AQInterval := [⟨0, 263, 3, 1932832, 2300252, 0, 0, 0⟩, ⟨23, 245, 2, 2300253, 5659683, 0, 0, 0⟩, ⟨11, 270, 2, 5659684, 6560000, 0, 0, 0⟩]
private def mask_g13_3_15 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 23))))
private def pSt_g13_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490050, 81389220, 27687990, 16099538070)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | 23 => (279752, 42830667, 12041304, 7949614035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_15 : checkProfileCanon true 15 13 3 ivs_g13_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_15) (mask := mask_g13_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_3_11.symm | inr hi => subst hi; exact hpT_g13_3_23.symm)
    (by intro i hi; unfold mask_g13_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_3_15_11.symm | inr hi => subst hi; exact hst_g13_3_15_23.symm)
    (by decide +kernel)

private theorem hst_g13_3_16_14 : statsWU 258 66 33 = (261256, 37901483, 11230472, 6635593459) := groupStats_258_66_33
private def ivs_g13_3_16 : List AQInterval := [⟨14, 236, 2, 2063903, 5216591, 38892246890, 38667837082, 0⟩, ⟨14, 233, 2, 5216592, 5608546, 0, 0, 0⟩, ⟨14, 208, 1, 5608547, 6560000, 0, 0, 0⟩]
private def mask_g13_3_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261256, 37901483, 11230472, 6635593459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_16 : checkProfileCanon true 16 13 3 ivs_g13_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_16) (mask := mask_g13_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_17_14 : statsWU 257 66 33 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_33
private def ivs_g13_3_17 : List AQInterval := [⟨14, 233, 2, 2194974, 5523352, 0, 0, 0⟩, ⟨14, 234, 2, 5523353, 5581578, 0, 0, 0⟩, ⟨14, 209, 1, 5581579, 6560000, 0, 0, 0⟩]
private def mask_g13_3_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260100, 37603235, 11179795, 6558645475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_17 : checkProfileCanon true 17 13 3 ivs_g13_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_17) (mask := mask_g13_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_18_14 : statsWU 256 66 33 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_33
private def ivs_g13_3_18 : List AQInterval := [⟨14, 236, 2, 2326045, 5597406, 0, 0, 0⟩, ⟨14, 209, 1, 5597407, 6560000, 0, 0, 0⟩]
private def mask_g13_3_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258944, 37306143, 11129118, 6482292831)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_18 : checkProfileCanon true 18 13 3 ivs_g13_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_18) (mask := mask_g13_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_19_11 : statsWU 265 75 40 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_40
private def ivs_g13_3_19 : List AQInterval := [⟨11, 241, 2, 2457116, 4221750, 74539310635, 74250836540, 0⟩, ⟨11, 240, 2, 4221751, 5154416, 0, 0, 0⟩, ⟨11, 211, 1, 5154417, 6560000, 130903718664, 130766043828, 0⟩]
private def mask_g13_3_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_19 : checkProfileCanon true 19 13 3 ivs_g13_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_19) (mask := mask_g13_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_20_11 : statsWU 264 75 40 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_40
private def ivs_g13_3_20 : List AQInterval := [⟨11, 240, 2, 2588187, 4665189, 41645338366, 41374402937, 0⟩, ⟨11, 242, 2, 4665190, 5250290, 0, 0, 0⟩, ⟨11, 212, 1, 5250291, 6560000, 124975718664, 124839220536, 0⟩]
private def mask_g13_3_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_20 : checkProfileCanon true 20 13 3 ivs_g13_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_20) (mask := mask_g13_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_21_11 : statsWU 263 75 40 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_40
private def ivs_g13_3_21 : List AQInterval := [⟨11, 246, 2, 2719258, 4866396, 47069314563, 46787852679, 0⟩, ⟨11, 245, 2, 4866397, 5407574, 0, 0, 0⟩, ⟨11, 213, 1, 5407575, 6560000, 119047718664, 118912397244, 0⟩]
private def mask_g13_3_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_21 : checkProfileCanon true 21 13 3 ivs_g13_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_21) (mask := mask_g13_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_22_11 : statsWU 262 75 40 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_40
private def ivs_g13_3_22 : List AQInterval := [⟨11, 248, 2, 2850329, 5038854, 38177314563, 37897617741, 0⟩, ⟨11, 247, 2, 5038855, 5484338, 0, 0, 0⟩, ⟨11, 214, 1, 5484339, 6560000, 120927716640, 120791218512, 0⟩]
private def mask_g13_3_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_22 : checkProfileCanon true 22 13 3 ivs_g13_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_22) (mask := mask_g13_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_23_11 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_40
private def ivs_g13_3_23 : List AQInterval := [⟨11, 250, 2, 2981400, 5206091, 29285314563, 29007382803, 0⟩, ⟨11, 249, 2, 5206092, 5552106, 0, 0, 0⟩, ⟨11, 215, 1, 5552107, 6560000, 114999716640, 114864395220, 0⟩]
private def mask_g13_3_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_23 : checkProfileCanon true 23 13 3 ivs_g13_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_23) (mask := mask_g13_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_24_11 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_40
private def ivs_g13_3_24 : List AQInterval := [⟨11, 252, 2, 3112471, 5368841, 20393314563, 20117147865, 0⟩, ⟨11, 251, 2, 5368842, 5608866, 0, 0, 0⟩, ⟨11, 216, 1, 5608867, 6560000, 116879714616, 116743216488, 0⟩]
private def mask_g13_3_24 (i : Nat) : Bool := (i == 11)
private def pSt_g13_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_24 : checkProfileCanon true 24 13 3 ivs_g13_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_24) (mask := mask_g13_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_25_2 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_40
private theorem hst_g13_3_25_11 : statsWU 259 75 40 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_40
private def ivs_g13_3_25 : List AQInterval := [⟨11, 251, 2, 3243542, 5536545, 0, 0, 0⟩, ⟨2, 271, 2, 5536546, 6560000, 0, 0, 0⟩]
private def mask_g13_3_25 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g13_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396716, 62247430, 20623000, 11663702550)
  | 11 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_25 : checkProfileCanon true 25 13 3 ivs_g13_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_25) (mask := mask_g13_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_2.symm | inr hi => subst hi; exact hpT_g13_3_11.symm)
    (by intro i hi; unfold mask_g13_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_25_2.symm | inr hi => subst hi; exact hst_g13_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g13_3_26_2 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g13_3_26 : List AQInterval := [⟨2, 262, 2, 3374613, 5013184, 125416797467, 125082632245, 0⟩, ⟨2, 261, 2, 5013185, 5861106, 0, 0, 0⟩, ⟨2, 272, 2, 5861107, 6560000, 0, 0, 0⟩]
private def mask_g13_3_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_26 : checkProfileCanon true 26 13 3 ivs_g13_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_26) (mask := mask_g13_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_27_2 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g13_3_27 : List AQInterval := [⟨2, 263, 2, 3505684, 5552633, 67852019423, 67533712366, 0⟩, ⟨2, 264, 2, 5552634, 6027732, 0, 0, 0⟩, ⟨2, 273, 2, 6027733, 6560000, 0, 0, 0⟩]
private def mask_g13_3_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_27 : checkProfileCanon true 27 13 3 ivs_g13_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_27) (mask := mask_g13_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_28_2 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g13_3_28 : List AQInterval := [⟨2, 268, 2, 3636755, 5681640, 77295197467, 76967002331, 0⟩, ⟨2, 267, 2, 5681641, 6180461, 0, 0, 0⟩, ⟨2, 274, 2, 6180462, 6560000, 0, 0, 0⟩]
private def mask_g13_3_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_28 : checkProfileCanon true 28 13 3 ivs_g13_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_28) (mask := mask_g13_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_29_2 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private def ivs_g13_3_29 : List AQInterval := [⟨2, 270, 2, 3767826, 5852497, 61157597467, 60831404402, 0⟩, ⟨2, 269, 2, 5852498, 6254687, 0, 0, 0⟩, ⟨2, 275, 2, 6254688, 6560000, 0, 0, 0⟩]
private def mask_g13_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_29 : checkProfileCanon true 29 13 3 ivs_g13_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_29) (mask := mask_g13_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_30_2 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private def ivs_g13_3_30 : List AQInterval := [⟨2, 272, 2, 3898897, 6017557, 45019997467, 44695806473, 0⟩, ⟨2, 270, 2, 6017558, 6256138, 0, 0, 0⟩, ⟨2, 276, 2, 6256139, 6560000, 0, 0, 0⟩]
private def mask_g13_3_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_30 : checkProfileCanon true 30 13 3 ivs_g13_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_30) (mask := mask_g13_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_31_2 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_40
private def ivs_g13_3_31 : List AQInterval := [⟨2, 270, 2, 4029968, 6189901, 0, 0, 0⟩, ⟨2, 272, 2, 6189902, 6308838, 0, 0, 0⟩, ⟨2, 277, 2, 6308839, 6560000, 0, 0, 0⟩]
private def mask_g13_3_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_31 : checkProfileCanon true 31 13 3 ivs_g13_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_31) (mask := mask_g13_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_32_2 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_40
private def ivs_g13_3_32 : List AQInterval := [⟨2, 273, 2, 4161039, 6291213, 0, 0, 0⟩, ⟨2, 275, 2, 6291214, 6397401, 0, 0, 0⟩, ⟨2, 279, 2, 6397402, 6560000, 0, 0, 0⟩]
private def mask_g13_3_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_32 : checkProfileCanon true 32 13 3 ivs_g13_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_32) (mask := mask_g13_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_33_2 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_40
private def ivs_g13_3_33 : List AQInterval := [⟨2, 277, 2, 4292110, 6402555, 0, 0, 0⟩, ⟨2, 282, 2, 6402556, 6557491, 0, 0, 0⟩, ⟨2, 283, 2, 6557492, 6560000, 0, 0, 0⟩]
private def mask_g13_3_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_33 : checkProfileCanon true 33 13 3 ivs_g13_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_33) (mask := mask_g13_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_34_2 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_40
private def ivs_g13_3_34 : List AQInterval := [⟨2, 279, 2, 4423181, 6351917, 0, 0, 0⟩, ⟨2, 234, 1, 6351918, 6560000, 233590057790, 233425220611, 0⟩]
private def mask_g13_3_34 (i : Nat) : Bool := (i == 2)
private def pSt_g13_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_34 : checkProfileCanon true 34 13 3 ivs_g13_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_34) (mask := mask_g13_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_2.symm)
    (by intro i hi; unfold mask_g13_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_34_2.symm)
    (by decide +kernel)

private theorem hst_g13_3_35_0 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_44
private def ivs_g13_3_35 : List AQInterval := [⟨0, 277, 2, 4554252, 6560000, 0, 0, 0⟩]
private def mask_g13_3_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_35 : checkProfileCanon true 35 13 3 ivs_g13_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_35) (mask := mask_g13_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_36_0 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_44
private def ivs_g13_3_36 : List AQInterval := [⟨0, 278, 2, 4685323, 6560000, 0, 0, 0⟩]
private def mask_g13_3_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_36 : checkProfileCanon true 36 13 3 ivs_g13_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_36) (mask := mask_g13_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_37_0 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_44
private def ivs_g13_3_37 : List AQInterval := [⟨0, 279, 2, 4816394, 6560000, 0, 0, 0⟩]
private def mask_g13_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_37 : checkProfileCanon true 37 13 3 ivs_g13_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_37) (mask := mask_g13_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_38_0 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_44
private def ivs_g13_3_38 : List AQInterval := [⟨0, 280, 2, 4947465, 6560000, 0, 0, 0⟩]
private def mask_g13_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_38 : checkProfileCanon true 38 13 3 ivs_g13_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_38) (mask := mask_g13_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_39_0 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_44
private def ivs_g13_3_39 : List AQInterval := [⟨0, 282, 2, 5078536, 6560000, 0, 0, 0⟩]
private def mask_g13_3_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_39 : checkProfileCanon true 39 13 3 ivs_g13_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_39) (mask := mask_g13_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_40_0 : statsWU 265 87 44 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_44
private def ivs_g13_3_40 : List AQInterval := [⟨0, 285, 2, 5209607, 6560000, 0, 0, 0⟩]
private def mask_g13_3_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_40 : checkProfileCanon true 40 13 3 ivs_g13_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_40) (mask := mask_g13_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_0.symm)
    (by intro i hi; unfold mask_g13_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_3_41_0 : statsWU 264 87 44 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_44
private theorem hst_g13_3_41_1 : statsWU 169 58 28 = (126759, 12481716, 4743327, 1448519144) := groupStats_169_58_28
private def ivs_g13_3_41 : List AQInterval := [⟨0, 286, 2, 5340678, 6069527, 0, 0, 0⟩, ⟨1, 177, 1, 6069528, 6560000, 13427057659, 13368882470, 0⟩]
private def mask_g13_3_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | 1 => (126759, 12481716, 4743327, 1448519144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_41 : checkProfileCanon true 41 13 3 ivs_g13_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_41) (mask := mask_g13_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_1.symm)
    (by intro i hi; unfold mask_g13_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_41_0.symm | inr hi => subst hi; exact hst_g13_3_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_3_42_0 : statsWU 263 87 44 = (436590, 66580800, 24596220, 11994362490) := groupStats_263_87_44
private theorem hst_g13_3_42_1 : statsWU 168 58 28 = (125860, 12329785, 4708730, 1422842805) := groupStats_168_58_28
private def ivs_g13_3_42 : List AQInterval := [⟨0, 288, 2, 5471749, 5896171, 0, 0, 0⟩, ⟨1, 179, 1, 5896172, 6560000, 23881453751, 23820430087, 0⟩]
private def mask_g13_3_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436590, 66580800, 24596220, 11994362490)
  | 1 => (125860, 12329785, 4708730, 1422842805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_42 : checkProfileCanon true 42 13 3 ivs_g13_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_42) (mask := mask_g13_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_0.symm | inr hi => subst hi; exact hpT_g13_3_1.symm)
    (by intro i hi; unfold mask_g13_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_42_0.symm | inr hi => subst hi; exact hst_g13_3_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_3_43_32 : statsWU 291 86 44 = (482064, 80192508, 26935458, 15908411596) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 86 44 = (83248, 5015692, 4134966, 327268700)) (by decide +kernel : tailPlate 86 44 = (1936, 110682)) (by decide +kernel)
private def ivs_g13_3_43 : List AQInterval := [⟨32, 304, 2, 5602820, 6560000, 0, 0, 0⟩]
private def mask_g13_3_43 (i : Nat) : Bool := (i == 32)
private def pSt_g13_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 32 => (482064, 80192508, 26935458, 15908411596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_43 : checkProfileCanon true 43 13 3 ivs_g13_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_43) (mask := mask_g13_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g13_3_32.symm)
    (by intro i hi; unfold mask_g13_3_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g13_3_43_32.symm)
    (by decide +kernel)

private theorem hst_g13_3_44_15 : statsWU 147 53 27 = (91854, 7920738, 3135006, 801767988) := groupStats_147_53_27
private def ivs_g13_3_44 : List AQInterval := [⟨15, 173, 1, 5733891, 6560000, 0, 0, 0⟩]
private def mask_g13_3_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91854, 7920738, 3135006, 801767988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_44 : checkProfileCanon true 44 13 3 ivs_g13_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_44) (mask := mask_g13_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_15.symm)
    (by intro i hi; unfold mask_g13_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_3_45_15 : statsWU 146 53 27 = (91098, 7809606, 3108420, 785431584) := groupStats_146_53_27
private def ivs_g13_3_45 : List AQInterval := [⟨15, 173, 1, 5864962, 6560000, 0, 0, 0⟩]
private def mask_g13_3_45 (i : Nat) : Bool := (i == 15)
private def pSt_g13_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91098, 7809606, 3108420, 785431584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_45 : checkProfileCanon true 45 13 3 ivs_g13_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_45) (mask := mask_g13_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_15.symm)
    (by intro i hi; unfold mask_g13_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_3_46_9 : statsWU 145 58 29 = (105300, 9093675, 3919785, 913284675) := groupStats_145_58_29
private def ivs_g13_3_46 : List AQInterval := [⟨9, 174, 1, 5996033, 6560000, 4892661328, 4837001531, 0⟩]
private def mask_g13_3_46 (i : Nat) : Bool := (i == 9)
private def pSt_g13_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (105300, 9093675, 3919785, 913284675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_46 : checkProfileCanon true 46 13 3 ivs_g13_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_46) (mask := mask_g13_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_9.symm)
    (by intro i hi; unfold mask_g13_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_46_9.symm)
    (by decide +kernel)

theorem groupHi_13_3_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 3 ivs = true := by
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
  | 9 => omega
  | 10 => exact ⟨ivs_g13_3_10, hpr_g13_3_10⟩
  | 11 => exact ⟨ivs_g13_3_11, hpr_g13_3_11⟩
  | 12 => exact ⟨ivs_g13_3_12, hpr_g13_3_12⟩
  | 13 => exact ⟨ivs_g13_3_13, hpr_g13_3_13⟩
  | 14 => exact ⟨ivs_g13_3_14, hpr_g13_3_14⟩
  | 15 => exact ⟨ivs_g13_3_15, hpr_g13_3_15⟩
  | 16 => exact ⟨ivs_g13_3_16, hpr_g13_3_16⟩
  | 17 => exact ⟨ivs_g13_3_17, hpr_g13_3_17⟩
  | 18 => exact ⟨ivs_g13_3_18, hpr_g13_3_18⟩
  | 19 => exact ⟨ivs_g13_3_19, hpr_g13_3_19⟩
  | 20 => exact ⟨ivs_g13_3_20, hpr_g13_3_20⟩
  | 21 => exact ⟨ivs_g13_3_21, hpr_g13_3_21⟩
  | 22 => exact ⟨ivs_g13_3_22, hpr_g13_3_22⟩
  | 23 => exact ⟨ivs_g13_3_23, hpr_g13_3_23⟩
  | 24 => exact ⟨ivs_g13_3_24, hpr_g13_3_24⟩
  | 25 => exact ⟨ivs_g13_3_25, hpr_g13_3_25⟩
  | 26 => exact ⟨ivs_g13_3_26, hpr_g13_3_26⟩
  | 27 => exact ⟨ivs_g13_3_27, hpr_g13_3_27⟩
  | 28 => exact ⟨ivs_g13_3_28, hpr_g13_3_28⟩
  | 29 => exact ⟨ivs_g13_3_29, hpr_g13_3_29⟩
  | 30 => exact ⟨ivs_g13_3_30, hpr_g13_3_30⟩
  | 31 => exact ⟨ivs_g13_3_31, hpr_g13_3_31⟩
  | 32 => exact ⟨ivs_g13_3_32, hpr_g13_3_32⟩
  | 33 => exact ⟨ivs_g13_3_33, hpr_g13_3_33⟩
  | 34 => exact ⟨ivs_g13_3_34, hpr_g13_3_34⟩
  | 35 => exact ⟨ivs_g13_3_35, hpr_g13_3_35⟩
  | 36 => exact ⟨ivs_g13_3_36, hpr_g13_3_36⟩
  | 37 => exact ⟨ivs_g13_3_37, hpr_g13_3_37⟩
  | 38 => exact ⟨ivs_g13_3_38, hpr_g13_3_38⟩
  | 39 => exact ⟨ivs_g13_3_39, hpr_g13_3_39⟩
  | 40 => exact ⟨ivs_g13_3_40, hpr_g13_3_40⟩
  | 41 => exact ⟨ivs_g13_3_41, hpr_g13_3_41⟩
  | 42 => exact ⟨ivs_g13_3_42, hpr_g13_3_42⟩
  | 43 => exact ⟨ivs_g13_3_43, hpr_g13_3_43⟩
  | 44 => exact ⟨ivs_g13_3_44, hpr_g13_3_44⟩
  | 45 => exact ⟨ivs_g13_3_45, hpr_g13_3_45⟩
  | 46 => exact ⟨ivs_g13_3_46, hpr_g13_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
