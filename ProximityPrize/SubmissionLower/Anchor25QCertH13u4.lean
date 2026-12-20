import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g13_4_0 := baseRank_87_43
private abbrev pT_g13_4_0 := tailRank_87_43
private theorem hpT_g13_4_0 : buildWUTables 87 43 = (pB_g13_4_0, pT_g13_4_0) := rank_eq_87_43
private abbrev pB_g13_4_1 := baseRank_58_27
private abbrev pT_g13_4_1 := tailRank_58_27
private theorem hpT_g13_4_1 : buildWUTables 58 27 = (pB_g13_4_1, pT_g13_4_1) := rank_eq_58_27
private abbrev pB_g13_4_2 := baseRank_80_39
private abbrev pT_g13_4_2 := tailRank_80_39
private theorem hpT_g13_4_2 : buildWUTables 80 39 = (pB_g13_4_2, pT_g13_4_2) := rank_eq_80_39
private abbrev pB_g13_4_9 := baseRank_58_28
private abbrev pT_g13_4_9 := tailRank_58_28
private theorem hpT_g13_4_9 : buildWUTables 58 28 = (pB_g13_4_9, pT_g13_4_9) := rank_eq_58_28
private abbrev pB_g13_4_11 := baseRank_75_39
private abbrev pT_g13_4_11 := tailRank_75_39
private theorem hpT_g13_4_11 : buildWUTables 75 39 = (pB_g13_4_11, pT_g13_4_11) := rank_eq_75_39
private abbrev pB_g13_4_14 := baseRank_66_32
private abbrev pT_g13_4_14 := tailRank_66_32
private theorem hpT_g13_4_14 : buildWUTables 66 32 = (pB_g13_4_14, pT_g13_4_14) := rank_eq_66_32
private abbrev pB_g13_4_15 := baseRank_53_26
private abbrev pT_g13_4_15 := tailRank_53_26
private theorem hpT_g13_4_15 : buildWUTables 53 26 = (pB_g13_4_15, pT_g13_4_15) := rank_eq_53_26
private abbrev pB_g13_4_23 := baseRank_66_35
private abbrev pT_g13_4_23 := tailRank_66_35
private theorem hpT_g13_4_23 : buildWUTables 66 35 = (pB_g13_4_23, pT_g13_4_23) := rank_eq_66_35
private def pTbl_g13_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 23 => (pB_g13_4_23, pT_g13_4_23)
  | 0 => (pB_g13_4_0, pT_g13_4_0)
  | 1 => (pB_g13_4_1, pT_g13_4_1)
  | 2 => (pB_g13_4_2, pT_g13_4_2)
  | 9 => (pB_g13_4_9, pT_g13_4_9)
  | 11 => (pB_g13_4_11, pT_g13_4_11)
  | 14 => (pB_g13_4_14, pT_g13_4_14)
  | 15 => (pB_g13_4_15, pT_g13_4_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_4_9_0 : statsWU 296 87 43 = (501930, 84876000, 28375050, 17122942650) := groupStats_296_87_43
private def ivs_g13_4_9 : List AQInterval := [⟨0, 260, 3, 1146406, 2907355, 45918566400, 45343730250, 0⟩, ⟨0, 258, 3, 2907356, 3096463, 0, 0, 0⟩, ⟨0, 260, 2, 3096464, 5789656, 194255101395, 193874255325, 0⟩, ⟨0, 257, 2, 5789657, 6271115, 0, 0, 0⟩, ⟨0, 266, 2, 6271116, 6560000, 0, 0, 0⟩]
private def mask_g13_4_9 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501930, 84876000, 28375050, 17122942650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_9 : checkProfileCanon true 9 13 4 ivs_g13_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_9) (mask := mask_g13_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_9_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_10_0 : statsWU 295 87 43 = (499950, 84289920, 28260540, 16949462970) := groupStats_295_87_43
private def ivs_g13_4_10 : List AQInterval := [⟨0, 260, 3, 1277477, 3102617, 0, 0, 0⟩, ⟨0, 261, 3, 3102618, 3135643, 0, 0, 0⟩, ⟨0, 260, 2, 3135644, 5844994, 169679111535, 169305340005, 0⟩, ⟨0, 259, 2, 5844995, 6371950, 0, 0, 0⟩, ⟨0, 262, 2, 6371951, 6560000, 0, 0, 0⟩]
private def mask_g13_4_10 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499950, 84289920, 28260540, 16949462970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_10 : checkProfileCanon true 10 13 4 ivs_g13_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_10) (mask := mask_g13_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_10_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_11_0 : statsWU 294 87 43 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_43
private def ivs_g13_4_11 : List AQInterval := [⟨0, 265, 3, 1408548, 3103985, 0, 0, 0⟩, ⟨0, 258, 2, 3103986, 5675153, 164261521722, 163892466552, 0⟩, ⟨0, 257, 2, 5675154, 6140730, 0, 0, 0⟩, ⟨0, 265, 2, 6140731, 6560000, 0, 0, 0⟩]
private def mask_g13_4_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497970, 83705820, 28146030, 16777153470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_11 : checkProfileCanon true 11 13 4 ivs_g13_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_11) (mask := mask_g13_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_12_0 : statsWU 293 87 43 = (495990, 83123700, 28031520, 16606010190) := groupStats_293_87_43
private def ivs_g13_4_12 : List AQInterval := [⟨0, 261, 3, 1539619, 2878998, 0, 0, 0⟩, ⟨0, 251, 2, 2878999, 4960205, 194392737078, 194026040088, 0⟩, ⟨0, 252, 2, 4960206, 5637115, 0, 0, 0⟩, ⟨0, 263, 2, 5637116, 6560000, 0, 0, 0⟩]
private def mask_g13_4_12 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495990, 83123700, 28031520, 16606010190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_12 : checkProfileCanon true 12 13 4 ivs_g13_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_12) (mask := mask_g13_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_12_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_13_0 : statsWU 292 87 43 = (494010, 82543560, 27917010, 16436029170) := groupStats_292_87_43
private theorem hst_g13_4_13_11 : statsWU 271 75 39 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_39
private def ivs_g13_4_13 : List AQInterval := [⟨0, 259, 3, 1670690, 2494634, 0, 0, 0⟩, ⟨11, 238, 2, 2494635, 4854792, 50545338366, 50272636287, 0⟩, ⟨11, 238, 2, 4854793, 5290375, 0, 0, 0⟩, ⟨11, 259, 2, 5290376, 6560000, 0, 0, 0⟩]
private def mask_g13_4_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494010, 82543560, 27917010, 16436029170)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_13 : checkProfileCanon true 13 13 4 ivs_g13_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_13) (mask := mask_g13_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_13_0.symm | inr hi => subst hi; exact hst_g13_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_14_0 : statsWU 291 87 43 = (492030, 81965400, 27802500, 16267206450) := groupStats_291_87_43
private theorem hst_g13_4_14_11 : statsWU 270 75 39 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_39
private def ivs_g13_4_14 : List AQInterval := [⟨0, 261, 3, 1801761, 2340989, 0, 0, 0⟩, ⟨11, 233, 2, 2340990, 4378752, 56807350389, 56538178434, 0⟩, ⟨11, 235, 2, 4378753, 5009341, 0, 0, 0⟩, ⟨11, 259, 2, 5009342, 6559882, 0, 0, 0⟩, ⟨11, 260, 2, 6559883, 6560000, 0, 0, 0⟩]
private def mask_g13_4_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492030, 81965400, 27802500, 16267206450)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_14 : checkProfileCanon true 14 13 4 ivs_g13_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_14) (mask := mask_g13_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_14_0.symm | inr hi => subst hi; exact hst_g13_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_15_0 : statsWU 290 87 43 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_43
private theorem hst_g13_4_15_11 : statsWU 269 75 39 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_39
private theorem hst_g13_4_15_23 : statsWU 274 66 35 = (279752, 42830667, 12041304, 7949614035) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 66 35 = (38148, 1757987, 1449811, 87819875)) (by decide +kernel : tailPlate 66 35 = (1156, 50677)) (by decide +kernel)
private def ivs_g13_4_15 : List AQInterval := [⟨0, 263, 3, 1932832, 2300252, 0, 0, 0⟩, ⟨23, 245, 2, 2300253, 5659683, 0, 0, 0⟩, ⟨11, 270, 2, 5659684, 6560000, 0, 0, 0⟩]
private def mask_g13_4_15 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 23))))
private def pSt_g13_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490050, 81389220, 27687990, 16099538070)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | 23 => (279752, 42830667, 12041304, 7949614035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_15 : checkProfileCanon true 15 13 4 ivs_g13_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_15) (mask := mask_g13_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_11.symm | inr hi => subst hi; exact hpT_g13_4_23.symm)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_15_11.symm | inr hi => subst hi; exact hst_g13_4_15_23.symm)
    (by decide +kernel)

private theorem hst_g13_4_16_14 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) := groupStats_258_66_32
private def ivs_g13_4_16 : List AQInterval := [⟨14, 236, 2, 2063903, 5206720, 37327446890, 37103231215, 0⟩, ⟨14, 233, 2, 5206721, 5584908, 0, 0, 0⟩, ⟨14, 208, 1, 5584909, 6560000, 0, 0, 0⟩]
private def mask_g13_4_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261030, 37868600, 11215556, 6629847070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_16 : checkProfileCanon true 16 13 4 ivs_g13_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_16) (mask := mask_g13_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_17_14 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) := groupStats_257_66_32
private def ivs_g13_4_17 : List AQInterval := [⟨14, 233, 2, 2194974, 5498190, 0, 0, 0⟩, ⟨14, 235, 2, 5498191, 5611738, 0, 0, 0⟩, ⟨14, 209, 1, 5611739, 6560000, 0, 0, 0⟩]
private def mask_g13_4_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259875, 37570610, 11164945, 6552965650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_17 : checkProfileCanon true 17 13 4 ivs_g13_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_17) (mask := mask_g13_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_18_14 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) := groupStats_256_66_32
private def ivs_g13_4_18 : List AQInterval := [⟨14, 237, 2, 2326045, 5619672, 0, 0, 0⟩, ⟨14, 209, 1, 5619673, 6560000, 0, 0, 0⟩]
private def mask_g13_4_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258720, 37273775, 11114334, 6476679055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_18 : checkProfileCanon true 18 13 4 ivs_g13_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_18) (mask := mask_g13_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_19_11 : statsWU 265 75 39 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_39
private def ivs_g13_4_19 : List AQInterval := [⟨11, 241, 2, 2457116, 4221750, 74539310635, 74250836540, 0⟩, ⟨11, 240, 2, 4221751, 5154416, 0, 0, 0⟩, ⟨11, 211, 1, 5154417, 6560000, 130903718664, 130766043828, 0⟩]
private def mask_g13_4_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_19 : checkProfileCanon true 19 13 4 ivs_g13_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_19) (mask := mask_g13_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_20_11 : statsWU 264 75 39 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_39
private def ivs_g13_4_20 : List AQInterval := [⟨11, 240, 2, 2588187, 4665189, 41645338366, 41374402937, 0⟩, ⟨11, 242, 2, 4665190, 5250290, 0, 0, 0⟩, ⟨11, 212, 1, 5250291, 6560000, 124975718664, 124839220536, 0⟩]
private def mask_g13_4_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_20 : checkProfileCanon true 20 13 4 ivs_g13_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_20) (mask := mask_g13_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_21_11 : statsWU 263 75 39 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_39
private def ivs_g13_4_21 : List AQInterval := [⟨11, 246, 2, 2719258, 4866396, 47069314563, 46787852679, 0⟩, ⟨11, 245, 2, 4866397, 5407574, 0, 0, 0⟩, ⟨11, 213, 1, 5407575, 6560000, 119047718664, 118912397244, 0⟩]
private def mask_g13_4_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_21 : checkProfileCanon true 21 13 4 ivs_g13_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_21) (mask := mask_g13_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_22_11 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_39
private def ivs_g13_4_22 : List AQInterval := [⟨11, 248, 2, 2850329, 5038854, 38177314563, 37897617741, 0⟩, ⟨11, 247, 2, 5038855, 5484338, 0, 0, 0⟩, ⟨11, 214, 1, 5484339, 6560000, 120927716640, 120791218512, 0⟩]
private def mask_g13_4_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_22 : checkProfileCanon true 22 13 4 ivs_g13_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_22) (mask := mask_g13_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_23_11 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_39
private def ivs_g13_4_23 : List AQInterval := [⟨11, 250, 2, 2981400, 5206091, 29285314563, 29007382803, 0⟩, ⟨11, 249, 2, 5206092, 5552106, 0, 0, 0⟩, ⟨11, 215, 1, 5552107, 6560000, 114999716640, 114864395220, 0⟩]
private def mask_g13_4_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_23 : checkProfileCanon true 23 13 4 ivs_g13_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_23) (mask := mask_g13_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_24_11 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_39
private def ivs_g13_4_24 : List AQInterval := [⟨11, 252, 2, 3112471, 5368841, 20393314563, 20117147865, 0⟩, ⟨11, 251, 2, 5368842, 5608866, 0, 0, 0⟩, ⟨11, 216, 1, 5608867, 6560000, 116879714616, 116743216488, 0⟩]
private def mask_g13_4_24 (i : Nat) : Bool := (i == 11)
private def pSt_g13_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_24 : checkProfileCanon true 24 13 4 ivs_g13_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_24) (mask := mask_g13_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_25_2 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private theorem hst_g13_4_25_11 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_39
private def ivs_g13_4_25 : List AQInterval := [⟨11, 251, 2, 3243542, 5536545, 0, 0, 0⟩, ⟨2, 278, 2, 5536546, 6560000, 0, 0, 0⟩]
private def mask_g13_4_25 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g13_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396480, 62210260, 20604120, 11656752940)
  | 11 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_25 : checkProfileCanon true 25 13 4 ivs_g13_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_25) (mask := mask_g13_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_25_2.symm | inr hi => subst hi; exact hst_g13_4_25_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_26_2 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g13_4_26 : List AQInterval := [⟨2, 259, 2, 3374613, 5259852, 78648828278, 78332697178, 0⟩, ⟨2, 262, 2, 5259853, 5925881, 0, 0, 0⟩, ⟨2, 272, 2, 5925882, 6560000, 0, 0, 0⟩]
private def mask_g13_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_26 : checkProfileCanon true 26 13 4 ivs_g13_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_26) (mask := mask_g13_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_27_2 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private def ivs_g13_4_27 : List AQInterval := [⟨2, 263, 2, 3505684, 5549191, 66325619423, 66007501735, 0⟩, ⟨2, 264, 2, 5549192, 6016983, 0, 0, 0⟩, ⟨2, 273, 2, 6016984, 6560000, 0, 0, 0⟩]
private def mask_g13_4_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_27 : checkProfileCanon true 27 13 4 ivs_g13_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_27) (mask := mask_g13_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_28_2 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g13_4_28 : List AQInterval := [⟨2, 268, 2, 3636755, 5677391, 75720797467, 75392797655, 0⟩, ⟨2, 267, 2, 5677392, 6168081, 0, 0, 0⟩, ⟨2, 274, 2, 6168082, 6560000, 0, 0, 0⟩]
private def mask_g13_4_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_28 : checkProfileCanon true 28 13 4 ivs_g13_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_28) (mask := mask_g13_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_29_2 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g13_4_29 : List AQInterval := [⟨2, 270, 2, 3767826, 5848130, 59592797467, 59266798535, 0⟩, ⟨2, 269, 2, 5848131, 6241053, 0, 0, 0⟩, ⟨2, 275, 2, 6241054, 6560000, 0, 0, 0⟩]
private def mask_g13_4_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_29 : checkProfileCanon true 29 13 4 ivs_g13_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_29) (mask := mask_g13_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_30_2 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g13_4_30 : List AQInterval := [⟨2, 272, 2, 3898897, 6012714, 43464797467, 43140799415, 0⟩, ⟨2, 270, 2, 6012715, 6242772, 0, 0, 0⟩, ⟨2, 276, 2, 6242773, 6560000, 0, 0, 0⟩]
private def mask_g13_4_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_30 : checkProfileCanon true 30 13 4 ivs_g13_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_30) (mask := mask_g13_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_31_2 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) := groupStats_269_80_39
private def ivs_g13_4_31 : List AQInterval := [⟨2, 270, 2, 4029968, 6175268, 0, 0, 0⟩, ⟨2, 272, 2, 6175269, 6293564, 0, 0, 0⟩, ⟨2, 278, 2, 6293565, 6560000, 0, 0, 0⟩]
private def mask_g13_4_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386400, 59463460, 20068320, 10908220540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_31 : checkProfileCanon true 31 13 4 ivs_g13_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_31) (mask := mask_g13_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_32_2 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) := groupStats_268_80_39
private def ivs_g13_4_32 : List AQInterval := [⟨2, 274, 2, 4161039, 6327688, 0, 0, 0⟩, ⟨2, 275, 2, 6327689, 6378744, 0, 0, 0⟩, ⟨2, 279, 2, 6378745, 6558270, 0, 0, 0⟩, ⟨2, 280, 2, 6558271, 6560000, 0, 0, 0⟩]
private def mask_g13_4_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384720, 59011540, 19979020, 10786654060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_32 : checkProfileCanon true 32 13 4 ivs_g13_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_32) (mask := mask_g13_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_33_2 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) := groupStats_267_80_39
private def ivs_g13_4_33 : List AQInterval := [⟨2, 277, 2, 4292110, 6379661, 0, 0, 0⟩, ⟨2, 232, 1, 6379662, 6560000, 225657262278, 225495190998, 0⟩]
private def mask_g13_4_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383040, 58561300, 19889720, 10665989740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_33 : checkProfileCanon true 33 13 4 ivs_g13_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_33) (mask := mask_g13_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_34_2 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) := groupStats_266_80_39
private def ivs_g13_4_34 : List AQInterval := [⟨2, 279, 2, 4423181, 6315493, 0, 0, 0⟩, ⟨2, 234, 1, 6315494, 6560000, 232799657790, 232634918670, 0⟩]
private def mask_g13_4_34 (i : Nat) : Bool := (i == 2)
private def pSt_g13_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381360, 58112740, 19800420, 10546224220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_34 : checkProfileCanon true 34 13 4 ivs_g13_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_34) (mask := mask_g13_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_34_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_35_0 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_43
private def ivs_g13_4_35 : List AQInterval := [⟨0, 277, 2, 4554252, 6560000, 0, 0, 0⟩]
private def mask_g13_4_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_35 : checkProfileCanon true 35 13 4 ivs_g13_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_35) (mask := mask_g13_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_36_0 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_43
private def ivs_g13_4_36 : List AQInterval := [⟨0, 278, 2, 4685323, 6560000, 0, 0, 0⟩]
private def mask_g13_4_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_36 : checkProfileCanon true 36 13 4 ivs_g13_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_36) (mask := mask_g13_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_37_0 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_43
private def ivs_g13_4_37 : List AQInterval := [⟨0, 279, 2, 4816394, 6560000, 0, 0, 0⟩]
private def mask_g13_4_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_37 : checkProfileCanon true 37 13 4 ivs_g13_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_37) (mask := mask_g13_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_38_0 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_43
private def ivs_g13_4_38 : List AQInterval := [⟨0, 280, 2, 4947465, 6560000, 0, 0, 0⟩]
private def mask_g13_4_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_38 : checkProfileCanon true 38 13 4 ivs_g13_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_38) (mask := mask_g13_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_39_0 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_43
private def ivs_g13_4_39 : List AQInterval := [⟨0, 282, 2, 5078536, 6560000, 0, 0, 0⟩]
private def mask_g13_4_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_39 : checkProfileCanon true 39 13 4 ivs_g13_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_39) (mask := mask_g13_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_40_0 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_43
private def ivs_g13_4_40 : List AQInterval := [⟨0, 285, 2, 5209607, 6560000, 0, 0, 0⟩]
private def mask_g13_4_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_40 : checkProfileCanon true 40 13 4 ivs_g13_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_40) (mask := mask_g13_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_41_0 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_43
private theorem hst_g13_4_41_1 : statsWU 169 58 27 = (126336, 12439840, 4719218, 1443672608) := groupStats_169_58_27
private def ivs_g13_4_41 : List AQInterval := [⟨0, 286, 2, 5340678, 6069527, 0, 0, 0⟩, ⟨1, 177, 1, 6069528, 6560000, 11862257659, 11804276603, 0⟩]
private def mask_g13_4_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | 1 => (126336, 12439840, 4719218, 1443672608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_41 : checkProfileCanon true 41 13 4 ivs_g13_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_41) (mask := mask_g13_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_1.symm)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_41_0.symm | inr hi => subst hi; exact hst_g13_4_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_4_42_0 : statsWU 263 87 43 = (436590, 66580800, 24596220, 11994362490) := groupStats_263_87_43
private theorem hst_g13_4_42_1 : statsWU 168 58 27 = (125440, 12288416, 4684792, 1418081952) := groupStats_168_58_27
private def ivs_g13_4_42 : List AQInterval := [⟨0, 288, 2, 5471749, 5896171, 0, 0, 0⟩, ⟨1, 179, 1, 5896172, 6560000, 22239853751, 22179033748, 0⟩]
private def mask_g13_4_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436590, 66580800, 24596220, 11994362490)
  | 1 => (125440, 12288416, 4684792, 1418081952)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_42 : checkProfileCanon true 42 13 4 ivs_g13_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_42) (mask := mask_g13_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_1.symm)
    (by intro i hi; unfold mask_g13_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_42_0.symm | inr hi => subst hi; exact hst_g13_4_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_4_43_0 : statsWU 262 87 43 = (434610, 66060060, 24481710, 11857407870) := groupStats_262_87_43
private theorem hst_g13_4_43_15 : statsWU 148 53 26 = (92610, 8032626, 3161592, 818327412) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 53 26 = (20034, 738738, 609336, 29559348)) (by decide +kernel : tailPlate 53 26 = (756, 26586)) (by decide +kernel)
private def ivs_g13_4_43 : List AQInterval := [⟨0, 290, 2, 5602820, 5848307, 0, 0, 0⟩, ⟨15, 170, 1, 5848308, 6560000, 0, 0, 0⟩]
private def mask_g13_4_43 (i : Nat) : Bool := (i == 0) || (((i == 15)))
private def pSt_g13_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (434610, 66060060, 24481710, 11857407870)
  | 15 => (92610, 8032626, 3161592, 818327412)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_43 : checkProfileCanon true 43 13 4 ivs_g13_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_43) (mask := mask_g13_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_15.symm)
    (by intro i hi; unfold mask_g13_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_43_0.symm | inr hi => subst hi; exact hst_g13_4_43_15.symm)
    (by decide +kernel)

private theorem hst_g13_4_44_15 : statsWU 147 53 26 = (91854, 7920738, 3135006, 801767988) := groupStats_147_53_26
private def ivs_g13_4_44 : List AQInterval := [⟨15, 173, 1, 5733891, 6560000, 0, 0, 0⟩]
private def mask_g13_4_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91854, 7920738, 3135006, 801767988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_44 : checkProfileCanon true 44 13 4 ivs_g13_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_44) (mask := mask_g13_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_15.symm)
    (by intro i hi; unfold mask_g13_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_4_45_15 : statsWU 146 53 26 = (91098, 7809606, 3108420, 785431584) := groupStats_146_53_26
private def ivs_g13_4_45 : List AQInterval := [⟨15, 173, 1, 5864962, 6560000, 0, 0, 0⟩]
private def mask_g13_4_45 (i : Nat) : Bool := (i == 15)
private def pSt_g13_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91098, 7809606, 3108420, 785431584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_45 : checkProfileCanon true 45 13 4 ivs_g13_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_45) (mask := mask_g13_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_15.symm)
    (by intro i hi; unfold mask_g13_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_4_46_9 : statsWU 145 58 28 = (105183, 9083496, 3912999, 912265644) := groupStats_145_58_28
private def ivs_g13_4_46 : List AQInterval := [⟨9, 174, 1, 5996033, 6560000, 4390261328, 4334663860, 0⟩]
private def mask_g13_4_46 (i : Nat) : Bool := (i == 9)
private def pSt_g13_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (105183, 9083496, 3912999, 912265644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_46 : checkProfileCanon true 46 13 4 ivs_g13_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_46) (mask := mask_g13_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_9.symm)
    (by intro i hi; unfold mask_g13_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_46_9.symm)
    (by decide +kernel)

theorem groupHi_13_4_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 4 ivs = true := by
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
  | 9 => exact ⟨ivs_g13_4_9, hpr_g13_4_9⟩
  | 10 => exact ⟨ivs_g13_4_10, hpr_g13_4_10⟩
  | 11 => exact ⟨ivs_g13_4_11, hpr_g13_4_11⟩
  | 12 => exact ⟨ivs_g13_4_12, hpr_g13_4_12⟩
  | 13 => exact ⟨ivs_g13_4_13, hpr_g13_4_13⟩
  | 14 => exact ⟨ivs_g13_4_14, hpr_g13_4_14⟩
  | 15 => exact ⟨ivs_g13_4_15, hpr_g13_4_15⟩
  | 16 => exact ⟨ivs_g13_4_16, hpr_g13_4_16⟩
  | 17 => exact ⟨ivs_g13_4_17, hpr_g13_4_17⟩
  | 18 => exact ⟨ivs_g13_4_18, hpr_g13_4_18⟩
  | 19 => exact ⟨ivs_g13_4_19, hpr_g13_4_19⟩
  | 20 => exact ⟨ivs_g13_4_20, hpr_g13_4_20⟩
  | 21 => exact ⟨ivs_g13_4_21, hpr_g13_4_21⟩
  | 22 => exact ⟨ivs_g13_4_22, hpr_g13_4_22⟩
  | 23 => exact ⟨ivs_g13_4_23, hpr_g13_4_23⟩
  | 24 => exact ⟨ivs_g13_4_24, hpr_g13_4_24⟩
  | 25 => exact ⟨ivs_g13_4_25, hpr_g13_4_25⟩
  | 26 => exact ⟨ivs_g13_4_26, hpr_g13_4_26⟩
  | 27 => exact ⟨ivs_g13_4_27, hpr_g13_4_27⟩
  | 28 => exact ⟨ivs_g13_4_28, hpr_g13_4_28⟩
  | 29 => exact ⟨ivs_g13_4_29, hpr_g13_4_29⟩
  | 30 => exact ⟨ivs_g13_4_30, hpr_g13_4_30⟩
  | 31 => exact ⟨ivs_g13_4_31, hpr_g13_4_31⟩
  | 32 => exact ⟨ivs_g13_4_32, hpr_g13_4_32⟩
  | 33 => exact ⟨ivs_g13_4_33, hpr_g13_4_33⟩
  | 34 => exact ⟨ivs_g13_4_34, hpr_g13_4_34⟩
  | 35 => exact ⟨ivs_g13_4_35, hpr_g13_4_35⟩
  | 36 => exact ⟨ivs_g13_4_36, hpr_g13_4_36⟩
  | 37 => exact ⟨ivs_g13_4_37, hpr_g13_4_37⟩
  | 38 => exact ⟨ivs_g13_4_38, hpr_g13_4_38⟩
  | 39 => exact ⟨ivs_g13_4_39, hpr_g13_4_39⟩
  | 40 => exact ⟨ivs_g13_4_40, hpr_g13_4_40⟩
  | 41 => exact ⟨ivs_g13_4_41, hpr_g13_4_41⟩
  | 42 => exact ⟨ivs_g13_4_42, hpr_g13_4_42⟩
  | 43 => exact ⟨ivs_g13_4_43, hpr_g13_4_43⟩
  | 44 => exact ⟨ivs_g13_4_44, hpr_g13_4_44⟩
  | 45 => exact ⟨ivs_g13_4_45, hpr_g13_4_45⟩
  | 46 => exact ⟨ivs_g13_4_46, hpr_g13_4_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
