import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g13_2_0 := baseRank_87_45
private abbrev pT_g13_2_0 := tailRank_87_45
private theorem hpT_g13_2_0 : buildWUTables 87 45 = (pB_g13_2_0, pT_g13_2_0) := rank_eq_87_45
private abbrev pB_g13_2_1 := baseRank_58_29
private abbrev pT_g13_2_1 := tailRank_58_29
private theorem hpT_g13_2_1 : buildWUTables 58 29 = (pB_g13_2_1, pT_g13_2_1) := rank_eq_58_29
private abbrev pB_g13_2_2 := baseRank_80_41
private abbrev pT_g13_2_2 := tailRank_80_41
private theorem hpT_g13_2_2 : buildWUTables 80 41 = (pB_g13_2_2, pT_g13_2_2) := rank_eq_80_41
private abbrev pB_g13_2_9 := baseRank_58_30
private abbrev pT_g13_2_9 := tailRank_58_30
private theorem hpT_g13_2_9 : buildWUTables 58 30 = (pB_g13_2_9, pT_g13_2_9) := rank_eq_58_30
private abbrev pB_g13_2_11 := baseRank_75_41
private abbrev pT_g13_2_11 := tailRank_75_41
private theorem hpT_g13_2_11 : buildWUTables 75 41 = (pB_g13_2_11, pT_g13_2_11) := rank_eq_75_41
private abbrev pB_g13_2_14 := baseRank_66_34
private abbrev pT_g13_2_14 := tailRank_66_34
private theorem hpT_g13_2_14 : buildWUTables 66 34 = (pB_g13_2_14, pT_g13_2_14) := rank_eq_66_34
private abbrev pB_g13_2_15 := baseRank_53_28
private abbrev pT_g13_2_15 := tailRank_53_28
private theorem hpT_g13_2_15 : buildWUTables 53 28 = (pB_g13_2_15, pT_g13_2_15) := rank_eq_53_28
private abbrev pB_g13_2_23 := baseRank_66_37
private abbrev pT_g13_2_23 := tailRank_66_37
private theorem hpT_g13_2_23 : buildWUTables 66 37 = (pB_g13_2_23, pT_g13_2_23) := rank_eq_66_37
private abbrev pB_g13_2_32 := baseRank_86_45
private abbrev pT_g13_2_32 := tailRank_86_45
private theorem hpT_g13_2_32 : buildWUTables 86 45 = (pB_g13_2_32, pT_g13_2_32) := rank_eq_86_45
private def pTbl_g13_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 23 => (pB_g13_2_23, pT_g13_2_23)
  | 32 => (pB_g13_2_32, pT_g13_2_32)
  | 0 => (pB_g13_2_0, pT_g13_2_0)
  | 1 => (pB_g13_2_1, pT_g13_2_1)
  | 2 => (pB_g13_2_2, pT_g13_2_2)
  | 9 => (pB_g13_2_9, pT_g13_2_9)
  | 11 => (pB_g13_2_11, pT_g13_2_11)
  | 14 => (pB_g13_2_14, pT_g13_2_14)
  | 15 => (pB_g13_2_15, pT_g13_2_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_2_11_0 : statsWU 294 87 45 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_45
private def ivs_g13_2_11 : List AQInterval := [⟨0, 265, 3, 1408548, 3103985, 0, 0, 0⟩, ⟨0, 258, 2, 3103986, 5675153, 164261521722, 163892466552, 0⟩, ⟨0, 257, 2, 5675154, 6140730, 0, 0, 0⟩, ⟨0, 265, 2, 6140731, 6560000, 0, 0, 0⟩]
private def mask_g13_2_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497970, 83705820, 28146030, 16777153470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_11 : checkProfileCanon true 11 13 2 ivs_g13_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_11) (mask := mask_g13_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_12_0 : statsWU 293 87 45 = (495990, 83123700, 28031520, 16606010190) := groupStats_293_87_45
private def ivs_g13_2_12 : List AQInterval := [⟨0, 261, 3, 1539619, 2878998, 0, 0, 0⟩, ⟨0, 251, 2, 2878999, 4960205, 194392737078, 194026040088, 0⟩, ⟨0, 252, 2, 4960206, 5637115, 0, 0, 0⟩, ⟨0, 263, 2, 5637116, 6560000, 0, 0, 0⟩]
private def mask_g13_2_12 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495990, 83123700, 28031520, 16606010190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_12 : checkProfileCanon true 12 13 2 ivs_g13_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_12) (mask := mask_g13_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_12_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_13_0 : statsWU 292 87 45 = (494010, 82543560, 27917010, 16436029170) := groupStats_292_87_45
private theorem hst_g13_2_13_11 : statsWU 271 75 41 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_41
private def ivs_g13_2_13 : List AQInterval := [⟨0, 259, 3, 1670690, 2494634, 0, 0, 0⟩, ⟨11, 238, 2, 2494635, 4854792, 50545338366, 50272636287, 0⟩, ⟨11, 238, 2, 4854793, 5290375, 0, 0, 0⟩, ⟨11, 259, 2, 5290376, 6560000, 0, 0, 0⟩]
private def mask_g13_2_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494010, 82543560, 27917010, 16436029170)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_13 : checkProfileCanon true 13 13 2 ivs_g13_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_13) (mask := mask_g13_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_0.symm | inr hi => subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_13_0.symm | inr hi => subst hi; exact hst_g13_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_14_0 : statsWU 291 87 45 = (492030, 81965400, 27802500, 16267206450) := groupStats_291_87_45
private theorem hst_g13_2_14_11 : statsWU 270 75 41 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_41
private def ivs_g13_2_14 : List AQInterval := [⟨0, 261, 3, 1801761, 2340989, 0, 0, 0⟩, ⟨11, 233, 2, 2340990, 4378752, 56807350389, 56538178434, 0⟩, ⟨11, 235, 2, 4378753, 5009341, 0, 0, 0⟩, ⟨11, 259, 2, 5009342, 6559882, 0, 0, 0⟩, ⟨11, 260, 2, 6559883, 6560000, 0, 0, 0⟩]
private def mask_g13_2_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492030, 81965400, 27802500, 16267206450)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_14 : checkProfileCanon true 14 13 2 ivs_g13_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_14) (mask := mask_g13_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_0.symm | inr hi => subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_14_0.symm | inr hi => subst hi; exact hst_g13_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_15_0 : statsWU 290 87 45 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_45
private theorem hst_g13_2_15_11 : statsWU 269 75 41 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_41
private theorem hst_g13_2_15_23 : statsWU 274 66 37 = (279752, 42830667, 12041304, 7949614035) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 66 37 = (38148, 1757987, 1449811, 87819875)) (by decide +kernel : tailPlate 66 37 = (1156, 50677)) (by decide +kernel)
private def ivs_g13_2_15 : List AQInterval := [⟨0, 263, 3, 1932832, 2300252, 0, 0, 0⟩, ⟨23, 245, 2, 2300253, 5659683, 0, 0, 0⟩, ⟨11, 270, 2, 5659684, 6560000, 0, 0, 0⟩]
private def mask_g13_2_15 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 23))))
private def pSt_g13_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490050, 81389220, 27687990, 16099538070)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | 23 => (279752, 42830667, 12041304, 7949614035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_15 : checkProfileCanon true 15 13 2 ivs_g13_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_15) (mask := mask_g13_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_2_11.symm | inr hi => subst hi; exact hpT_g13_2_23.symm)
    (by intro i hi; unfold mask_g13_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_2_15_11.symm | inr hi => subst hi; exact hst_g13_2_15_23.symm)
    (by decide +kernel)

private theorem hst_g13_2_16_14 : statsWU 258 66 34 = (261256, 37901483, 11230472, 6635593459) := groupStats_258_66_34
private def ivs_g13_2_16 : List AQInterval := [⟨14, 236, 2, 2063903, 5216591, 38892246890, 38667837082, 0⟩, ⟨14, 233, 2, 5216592, 5608546, 0, 0, 0⟩, ⟨14, 208, 1, 5608547, 6560000, 0, 0, 0⟩]
private def mask_g13_2_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261256, 37901483, 11230472, 6635593459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_16 : checkProfileCanon true 16 13 2 ivs_g13_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_16) (mask := mask_g13_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_17_14 : statsWU 257 66 34 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_34
private def ivs_g13_2_17 : List AQInterval := [⟨14, 233, 2, 2194974, 5523352, 0, 0, 0⟩, ⟨14, 234, 2, 5523353, 5581578, 0, 0, 0⟩, ⟨14, 209, 1, 5581579, 6560000, 0, 0, 0⟩]
private def mask_g13_2_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260100, 37603235, 11179795, 6558645475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_17 : checkProfileCanon true 17 13 2 ivs_g13_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_17) (mask := mask_g13_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_18_14 : statsWU 256 66 34 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_34
private def ivs_g13_2_18 : List AQInterval := [⟨14, 236, 2, 2326045, 5597406, 0, 0, 0⟩, ⟨14, 209, 1, 5597407, 6560000, 0, 0, 0⟩]
private def mask_g13_2_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258944, 37306143, 11129118, 6482292831)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_18 : checkProfileCanon true 18 13 2 ivs_g13_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_18) (mask := mask_g13_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_19_11 : statsWU 265 75 41 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_41
private def ivs_g13_2_19 : List AQInterval := [⟨11, 241, 2, 2457116, 4221750, 74539310635, 74250836540, 0⟩, ⟨11, 240, 2, 4221751, 5154416, 0, 0, 0⟩, ⟨11, 211, 1, 5154417, 6560000, 130903718664, 130766043828, 0⟩]
private def mask_g13_2_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_19 : checkProfileCanon true 19 13 2 ivs_g13_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_19) (mask := mask_g13_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_20_11 : statsWU 264 75 41 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_41
private def ivs_g13_2_20 : List AQInterval := [⟨11, 240, 2, 2588187, 4665189, 41645338366, 41374402937, 0⟩, ⟨11, 242, 2, 4665190, 5250290, 0, 0, 0⟩, ⟨11, 212, 1, 5250291, 6560000, 124975718664, 124839220536, 0⟩]
private def mask_g13_2_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_20 : checkProfileCanon true 20 13 2 ivs_g13_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_20) (mask := mask_g13_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_21_11 : statsWU 263 75 41 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_41
private def ivs_g13_2_21 : List AQInterval := [⟨11, 246, 2, 2719258, 4866396, 47069314563, 46787852679, 0⟩, ⟨11, 245, 2, 4866397, 5407574, 0, 0, 0⟩, ⟨11, 213, 1, 5407575, 6560000, 119047718664, 118912397244, 0⟩]
private def mask_g13_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_21 : checkProfileCanon true 21 13 2 ivs_g13_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_21) (mask := mask_g13_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_22_11 : statsWU 262 75 41 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_41
private def ivs_g13_2_22 : List AQInterval := [⟨11, 248, 2, 2850329, 5038854, 38177314563, 37897617741, 0⟩, ⟨11, 247, 2, 5038855, 5484338, 0, 0, 0⟩, ⟨11, 214, 1, 5484339, 6560000, 120927716640, 120791218512, 0⟩]
private def mask_g13_2_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_22 : checkProfileCanon true 22 13 2 ivs_g13_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_22) (mask := mask_g13_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_23_11 : statsWU 261 75 41 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_41
private def ivs_g13_2_23 : List AQInterval := [⟨11, 250, 2, 2981400, 5206091, 29285314563, 29007382803, 0⟩, ⟨11, 249, 2, 5206092, 5552106, 0, 0, 0⟩, ⟨11, 215, 1, 5552107, 6560000, 114999716640, 114864395220, 0⟩]
private def mask_g13_2_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_23 : checkProfileCanon true 23 13 2 ivs_g13_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_23) (mask := mask_g13_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_24_11 : statsWU 260 75 41 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_41
private def ivs_g13_2_24 : List AQInterval := [⟨11, 252, 2, 3112471, 5368841, 20393314563, 20117147865, 0⟩, ⟨11, 251, 2, 5368842, 5608866, 0, 0, 0⟩, ⟨11, 216, 1, 5608867, 6560000, 116879714616, 116743216488, 0⟩]
private def mask_g13_2_24 (i : Nat) : Bool := (i == 11)
private def pSt_g13_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_24 : checkProfileCanon true 24 13 2 ivs_g13_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_24) (mask := mask_g13_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_25_2 : statsWU 275 80 41 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_41
private theorem hst_g13_2_25_11 : statsWU 259 75 41 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_41
private def ivs_g13_2_25 : List AQInterval := [⟨11, 251, 2, 3243542, 5536545, 0, 0, 0⟩, ⟨2, 271, 2, 5536546, 6560000, 0, 0, 0⟩]
private def mask_g13_2_25 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g13_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396716, 62247430, 20623000, 11663702550)
  | 11 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_25 : checkProfileCanon true 25 13 2 ivs_g13_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_25) (mask := mask_g13_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_2.symm | inr hi => subst hi; exact hpT_g13_2_11.symm)
    (by intro i hi; unfold mask_g13_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_25_2.symm | inr hi => subst hi; exact hst_g13_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g13_2_26_2 : statsWU 274 80 41 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_41
private def ivs_g13_2_26 : List AQInterval := [⟨2, 262, 2, 3374613, 5013184, 125416797467, 125082632245, 0⟩, ⟨2, 261, 2, 5013185, 5861106, 0, 0, 0⟩, ⟨2, 272, 2, 5861107, 6560000, 0, 0, 0⟩]
private def mask_g13_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_26 : checkProfileCanon true 26 13 2 ivs_g13_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_26) (mask := mask_g13_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_27_2 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g13_2_27 : List AQInterval := [⟨2, 263, 2, 3505684, 5552633, 67852019423, 67533712366, 0⟩, ⟨2, 264, 2, 5552634, 6027732, 0, 0, 0⟩, ⟨2, 273, 2, 6027733, 6560000, 0, 0, 0⟩]
private def mask_g13_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_27 : checkProfileCanon true 27 13 2 ivs_g13_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_27) (mask := mask_g13_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_28_2 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_41
private def ivs_g13_2_28 : List AQInterval := [⟨2, 268, 2, 3636755, 5681640, 77295197467, 76967002331, 0⟩, ⟨2, 267, 2, 5681641, 6180461, 0, 0, 0⟩, ⟨2, 274, 2, 6180462, 6560000, 0, 0, 0⟩]
private def mask_g13_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_28 : checkProfileCanon true 28 13 2 ivs_g13_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_28) (mask := mask_g13_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_29_2 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_41
private def ivs_g13_2_29 : List AQInterval := [⟨2, 270, 2, 3767826, 5852497, 61157597467, 60831404402, 0⟩, ⟨2, 269, 2, 5852498, 6254687, 0, 0, 0⟩, ⟨2, 275, 2, 6254688, 6560000, 0, 0, 0⟩]
private def mask_g13_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_29 : checkProfileCanon true 29 13 2 ivs_g13_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_29) (mask := mask_g13_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_30_2 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_41
private def ivs_g13_2_30 : List AQInterval := [⟨2, 272, 2, 3898897, 6017557, 45019997467, 44695806473, 0⟩, ⟨2, 270, 2, 6017558, 6256138, 0, 0, 0⟩, ⟨2, 276, 2, 6256139, 6560000, 0, 0, 0⟩]
private def mask_g13_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_30 : checkProfileCanon true 30 13 2 ivs_g13_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_30) (mask := mask_g13_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_31_2 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_41
private def ivs_g13_2_31 : List AQInterval := [⟨2, 270, 2, 4029968, 6189901, 0, 0, 0⟩, ⟨2, 272, 2, 6189902, 6308838, 0, 0, 0⟩, ⟨2, 277, 2, 6308839, 6560000, 0, 0, 0⟩]
private def mask_g13_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_31 : checkProfileCanon true 31 13 2 ivs_g13_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_31) (mask := mask_g13_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_32_2 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_41
private def ivs_g13_2_32 : List AQInterval := [⟨2, 273, 2, 4161039, 6291213, 0, 0, 0⟩, ⟨2, 275, 2, 6291214, 6397401, 0, 0, 0⟩, ⟨2, 279, 2, 6397402, 6560000, 0, 0, 0⟩]
private def mask_g13_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_32 : checkProfileCanon true 32 13 2 ivs_g13_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_32) (mask := mask_g13_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_33_2 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_41
private def ivs_g13_2_33 : List AQInterval := [⟨2, 277, 2, 4292110, 6402555, 0, 0, 0⟩, ⟨2, 282, 2, 6402556, 6557491, 0, 0, 0⟩, ⟨2, 283, 2, 6557492, 6560000, 0, 0, 0⟩]
private def mask_g13_2_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_33 : checkProfileCanon true 33 13 2 ivs_g13_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_33) (mask := mask_g13_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_34_2 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_41
private def ivs_g13_2_34 : List AQInterval := [⟨2, 279, 2, 4423181, 6351917, 0, 0, 0⟩, ⟨2, 234, 1, 6351918, 6560000, 233590057790, 233425220611, 0⟩]
private def mask_g13_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g13_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_34 : checkProfileCanon true 34 13 2 ivs_g13_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_34) (mask := mask_g13_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_2.symm)
    (by intro i hi; unfold mask_g13_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g13_2_35_0 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_45
private def ivs_g13_2_35 : List AQInterval := [⟨0, 277, 2, 4554252, 6560000, 0, 0, 0⟩]
private def mask_g13_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_35 : checkProfileCanon true 35 13 2 ivs_g13_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_35) (mask := mask_g13_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_36_0 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_45
private def ivs_g13_2_36 : List AQInterval := [⟨0, 278, 2, 4685323, 6560000, 0, 0, 0⟩]
private def mask_g13_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_36 : checkProfileCanon true 36 13 2 ivs_g13_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_36) (mask := mask_g13_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_37_0 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_45
private def ivs_g13_2_37 : List AQInterval := [⟨0, 279, 2, 4816394, 6560000, 0, 0, 0⟩]
private def mask_g13_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_37 : checkProfileCanon true 37 13 2 ivs_g13_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_37) (mask := mask_g13_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_38_0 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_45
private def ivs_g13_2_38 : List AQInterval := [⟨0, 280, 2, 4947465, 6560000, 0, 0, 0⟩]
private def mask_g13_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_38 : checkProfileCanon true 38 13 2 ivs_g13_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_38) (mask := mask_g13_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_39_0 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_45
private def ivs_g13_2_39 : List AQInterval := [⟨0, 282, 2, 5078536, 6560000, 0, 0, 0⟩]
private def mask_g13_2_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_39 : checkProfileCanon true 39 13 2 ivs_g13_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_39) (mask := mask_g13_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_40_0 : statsWU 265 87 45 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_45
private def ivs_g13_2_40 : List AQInterval := [⟨0, 285, 2, 5209607, 6560000, 0, 0, 0⟩]
private def mask_g13_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_40 : checkProfileCanon true 40 13 2 ivs_g13_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_40) (mask := mask_g13_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_0.symm)
    (by intro i hi; unfold mask_g13_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_2_41_0 : statsWU 264 87 45 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_45
private theorem hst_g13_2_41_1 : statsWU 169 58 29 = (126900, 12495675, 4751505, 1450134675) := groupStats_169_58_29
private def ivs_g13_2_41 : List AQInterval := [⟨0, 286, 2, 5340678, 6069527, 0, 0, 0⟩, ⟨1, 177, 1, 6069528, 6560000, 13948657659, 13890417759, 0⟩]
private def mask_g13_2_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | 1 => (126900, 12495675, 4751505, 1450134675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_41 : checkProfileCanon true 41 13 2 ivs_g13_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_41) (mask := mask_g13_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_0.symm | inr hi => subst hi; exact hpT_g13_2_1.symm)
    (by intro i hi; unfold mask_g13_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_41_0.symm | inr hi => subst hi; exact hst_g13_2_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_2_42_0 : statsWU 263 87 45 = (436590, 66580800, 24596220, 11994362490) := groupStats_263_87_45
private theorem hst_g13_2_42_1 : statsWU 168 58 29 = (126000, 12343575, 4716850, 1424429775) := groupStats_168_58_29
private def ivs_g13_2_42 : List AQInterval := [⟨0, 288, 2, 5471749, 5896171, 0, 0, 0⟩, ⟨1, 179, 1, 5896172, 6560000, 24428653751, 24367562200, 0⟩]
private def mask_g13_2_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436590, 66580800, 24596220, 11994362490)
  | 1 => (126000, 12343575, 4716850, 1424429775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_42 : checkProfileCanon true 42 13 2 ivs_g13_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_42) (mask := mask_g13_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_0.symm | inr hi => subst hi; exact hpT_g13_2_1.symm)
    (by intro i hi; unfold mask_g13_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_42_0.symm | inr hi => subst hi; exact hst_g13_2_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_2_43_32 : statsWU 291 86 45 = (482064, 80192508, 26935458, 15908411596) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 86 45 = (83248, 5015692, 4134966, 327268700)) (by decide +kernel : tailPlate 86 45 = (1936, 110682)) (by decide +kernel)
private def ivs_g13_2_43 : List AQInterval := [⟨32, 304, 2, 5602820, 6560000, 0, 0, 0⟩]
private def mask_g13_2_43 (i : Nat) : Bool := (i == 32)
private def pSt_g13_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 32 => (482064, 80192508, 26935458, 15908411596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_43 : checkProfileCanon true 43 13 2 ivs_g13_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_43) (mask := mask_g13_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g13_2_32.symm)
    (by intro i hi; unfold mask_g13_2_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g13_2_43_32.symm)
    (by decide +kernel)

private theorem hst_g13_2_44_15 : statsWU 147 53 28 = (91854, 7920738, 3135006, 801767988) := groupStats_147_53_28
private def ivs_g13_2_44 : List AQInterval := [⟨15, 173, 1, 5733891, 6560000, 0, 0, 0⟩]
private def mask_g13_2_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91854, 7920738, 3135006, 801767988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_44 : checkProfileCanon true 44 13 2 ivs_g13_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_44) (mask := mask_g13_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_15.symm)
    (by intro i hi; unfold mask_g13_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_2_45_15 : statsWU 146 53 28 = (91098, 7809606, 3108420, 785431584) := groupStats_146_53_28
private def ivs_g13_2_45 : List AQInterval := [⟨15, 173, 1, 5864962, 6560000, 0, 0, 0⟩]
private def mask_g13_2_45 (i : Nat) : Bool := (i == 15)
private def pSt_g13_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91098, 7809606, 3108420, 785431584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_45 : checkProfileCanon true 45 13 2 ivs_g13_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_45) (mask := mask_g13_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_15.symm)
    (by intro i hi; unfold mask_g13_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_2_46_9 : statsWU 145 58 30 = (105300, 9093675, 3919785, 913284675) := groupStats_145_58_30
private def ivs_g13_2_46 : List AQInterval := [⟨9, 174, 1, 5996033, 6560000, 4892661328, 4837001531, 0⟩]
private def mask_g13_2_46 (i : Nat) : Bool := (i == 9)
private def pSt_g13_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (105300, 9093675, 3919785, 913284675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_46 : checkProfileCanon true 46 13 2 ivs_g13_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_46) (mask := mask_g13_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_9.symm)
    (by intro i hi; unfold mask_g13_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_46_9.symm)
    (by decide +kernel)

theorem groupHi_13_2_ok (d : Nat) (hd1 : 11 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 2 ivs = true := by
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
  | 10 => omega
  | 11 => exact ⟨ivs_g13_2_11, hpr_g13_2_11⟩
  | 12 => exact ⟨ivs_g13_2_12, hpr_g13_2_12⟩
  | 13 => exact ⟨ivs_g13_2_13, hpr_g13_2_13⟩
  | 14 => exact ⟨ivs_g13_2_14, hpr_g13_2_14⟩
  | 15 => exact ⟨ivs_g13_2_15, hpr_g13_2_15⟩
  | 16 => exact ⟨ivs_g13_2_16, hpr_g13_2_16⟩
  | 17 => exact ⟨ivs_g13_2_17, hpr_g13_2_17⟩
  | 18 => exact ⟨ivs_g13_2_18, hpr_g13_2_18⟩
  | 19 => exact ⟨ivs_g13_2_19, hpr_g13_2_19⟩
  | 20 => exact ⟨ivs_g13_2_20, hpr_g13_2_20⟩
  | 21 => exact ⟨ivs_g13_2_21, hpr_g13_2_21⟩
  | 22 => exact ⟨ivs_g13_2_22, hpr_g13_2_22⟩
  | 23 => exact ⟨ivs_g13_2_23, hpr_g13_2_23⟩
  | 24 => exact ⟨ivs_g13_2_24, hpr_g13_2_24⟩
  | 25 => exact ⟨ivs_g13_2_25, hpr_g13_2_25⟩
  | 26 => exact ⟨ivs_g13_2_26, hpr_g13_2_26⟩
  | 27 => exact ⟨ivs_g13_2_27, hpr_g13_2_27⟩
  | 28 => exact ⟨ivs_g13_2_28, hpr_g13_2_28⟩
  | 29 => exact ⟨ivs_g13_2_29, hpr_g13_2_29⟩
  | 30 => exact ⟨ivs_g13_2_30, hpr_g13_2_30⟩
  | 31 => exact ⟨ivs_g13_2_31, hpr_g13_2_31⟩
  | 32 => exact ⟨ivs_g13_2_32, hpr_g13_2_32⟩
  | 33 => exact ⟨ivs_g13_2_33, hpr_g13_2_33⟩
  | 34 => exact ⟨ivs_g13_2_34, hpr_g13_2_34⟩
  | 35 => exact ⟨ivs_g13_2_35, hpr_g13_2_35⟩
  | 36 => exact ⟨ivs_g13_2_36, hpr_g13_2_36⟩
  | 37 => exact ⟨ivs_g13_2_37, hpr_g13_2_37⟩
  | 38 => exact ⟨ivs_g13_2_38, hpr_g13_2_38⟩
  | 39 => exact ⟨ivs_g13_2_39, hpr_g13_2_39⟩
  | 40 => exact ⟨ivs_g13_2_40, hpr_g13_2_40⟩
  | 41 => exact ⟨ivs_g13_2_41, hpr_g13_2_41⟩
  | 42 => exact ⟨ivs_g13_2_42, hpr_g13_2_42⟩
  | 43 => exact ⟨ivs_g13_2_43, hpr_g13_2_43⟩
  | 44 => exact ⟨ivs_g13_2_44, hpr_g13_2_44⟩
  | 45 => exact ⟨ivs_g13_2_45, hpr_g13_2_45⟩
  | 46 => exact ⟨ivs_g13_2_46, hpr_g13_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
